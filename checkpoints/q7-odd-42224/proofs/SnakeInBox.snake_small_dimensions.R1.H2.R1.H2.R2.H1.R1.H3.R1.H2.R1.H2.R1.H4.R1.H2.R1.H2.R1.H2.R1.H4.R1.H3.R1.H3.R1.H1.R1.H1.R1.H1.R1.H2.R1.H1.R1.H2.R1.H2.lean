import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2459268 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 17046683727) (lf 286725) (lf 286725)) (lf 3691307031) (lf 8265136760400524181660) (lf 69827176546398)) (node (lf 14027071633) (lf 98531217785703672605851654) (lf 130307497435301) (lf 3244349)) (node (lf 14966579351) (lf 647239) (lf 59930565189677) (lf 11543085080)) (node (lf 129205167038635) (lf 9076770979996205891734) (lf 141303419363565) (lf 17046683702))) (node (node (node (lf 319495) (lf 125359358771296) (lf 319495) (lf 319495)) (lf 68723839311917) (lf 123710025195735) (lf 141304291786976)) (node (lf 1286293) (lf 468414498119122952) (lf 9076870068535266394310) (lf 3260747)) (node (lf 53330676293657) (lf 101553901283135817486237712) (lf 132507057873069) (lf 17046683672)) (node (lf 3984766962290204688396) (lf 8255168603) (lf 67076786634802) (lf 13422362688))) (node (node (node (lf 112711552966797) (lf 139654083887216) (lf 112711552966797) (lf 112711552966797)) (lf 8523276335) (lf 53332488618016) (lf 3195149)) (node (lf 12550643867) (lf 12175328519692063703106) (lf 66528037642313) (lf 3211615)) (node (lf 1351717) (lf 1745107) (lf 9298226494919463764140) (lf 138548935098396)) (node (lf 385063) (lf 68725718605853) (lf 8389615675) (lf 15033172035))) (node (node (lf 1695919) (lf 55530236715013) (lf 7181492323) (lf 3326235)) (node (lf 720662262378037388) (lf 6241755149) (lf 7449960547) (lf 11543085063)) (node (lf 1368229) (lf 990910679573217476) (lf 132507192058031) (lf 138550008840236)) (node (lf 11215908654132681342992) (lf 139103322218715) (lf 68726792364093) (lf 14227767375)))) (node (node (node (node (lf 872488965) (lf 125358553464916) (lf 872488965) (lf 872488965)) (lf 8254890043) (lf 1826911) (lf 9445881521099734106334)) (node (lf 1269909) (lf 126457663258823) (lf 1062975421309026468) (lf 3277119)) (node (lf 53328528793629) (lf 1695943) (lf 62129722662957) (lf 548888)) (node (lf 59926672416811) (lf 119311441764553) (lf 9445818464107210014928) (lf 12482895930))) (node (node (node (lf 40133852274697) (lf 138553498501216) (lf 40133852274697) (lf 40133852274697)) (lf 11658900736126696767516) (lf 140202833862815) (lf 3195139)) (node (lf 30238650343447) (lf 128107668906183) (lf 9076870068535266164902) (lf 3211601)) (node (lf 87046201075363972919820304) (lf 132506252353737) (lf 139104396091621) (lf 10469507100)) (node (lf 95119232770189) (lf 14967087323) (lf 2056419) (lf 14362001472))) (node (node (lf 253969) (lf 4362575921) (lf 141302345474265) (lf 3211535)) (node (lf 120409073901723) (lf 1794255) (lf 132506789404873) (lf 3342687)) (node (lf 1417381) (lf 1744981) (lf 69826572574827) (lf 11543248940)) (node (lf 16040468655) (lf 68725987057741) (lf 17114833147) (lf 983107))) (node (node (lf 2214731789) (lf 97926681079912863791333380) (lf 15772459235) (lf 3326245)) (node (lf 990879889489035404) (lf 14832771277) (lf 16040960235) (lf 548871)) (node (lf 1908901) (lf 990910679573102740) (lf 9372026984762365821102) (lf 548918)) (node (lf 11879686289) (lf 139103053766813) (lf 563017030879117372) (lf 15033172047)))) (node (node (node (node (lf 2483134469) (lf 138552693194836) (lf 2483134469) (lf 2483134469)) (lf 137451504222362) (lf 69825498701911) (lf 1153061708850118878)) (node (lf 115459056910484) (lf 40136939708425) (lf 61029808365639) (lf 3227973)) (node (lf 18143888220177) (lf 53331750395977) (lf 68726792429645) (lf 14227767320)) (node (lf 26941055082509) (lf 119311374647496) (lf 9445818464106941382832) (lf 123157785346106))) (node (node (node (lf 24740957888517) (lf 138553766936676) (lf 24740957888517) (lf 24740957888517)) (lf 4362559519) (lf 9371954918371161129118) (lf 3293443)) (node (lf 17593863946260) (lf 8560226109437932765320) (lf 66527500755045) (lf 3227987)) (node (lf 123156108132496) (lf 8265082710607389065360) (lf 139104396091565) (lf 13892812828)) (node (lf 792728653582860428) (lf 14967070875) (lf 17114783975) (lf 16107044928))) (node (node (lf 647199) (lf 565315) (lf 9445746397716005191840) (lf 3326223)) (node (lf 33537319477275) (lf 1679437) (lf 16175145189) (lf 3285391)) (node (lf 1368103) (lf 50583239802948) (lf 69826572574767) (lf 13892943916)) (node (lf 1450033) (lf 51132995575837) (lf 17114816747) (lf 13893173320))) (node (node (lf 5435957257) (lf 125908377247941) (lf 59930162274341) (lf 3309863)) (node (lf 253975) (lf 15906480325) (lf 16040943843) (lf 14362001415)) (node (lf 1044931881714614408) (lf 51682885648406) (lf 62129856716849) (lf 14227767350)) (node (lf 3959873587) (lf 139103322218701) (lf 140754468946156) (lf 15435874383)))) (node (node (node (node (lf 4630814725) (lf 131955757547606) (lf 4630814725) (lf 4630814725)) (lf 68723839311931) (lf 69825364418591) (lf 141304358904033)) (node (lf 46730922074117) (lf 57729259970569) (lf 468430992672604198) (lf 3342663)) (node (lf 53328528777233) (lf 53331750363153) (lf 110016382146554406048989228) (lf 15435874328)) (node (lf 59927477723173) (lf 6376104027) (lf 1007667) (lf 12483231802))) (node (node (node (lf 9887797121271134789636) (lf 138553901154406) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 8523358263) (lf 53332622934096) (lf 3211529)) (node (lf 1269787) (lf 745549) (lf 66527500755017) (lf 3195229)) (node (lf 2886000675) (lf 6107619411) (lf 139104127393965) (lf 125354795368476)) (node (lf 1062946280693858444) (lf 68725987057755) (lf 2056315) (lf 13422362691))) (node (node (lf 1433745) (lf 1613893) (lf 1859683) (lf 3277079)) (node (lf 3394471143134332141580) (lf 6241755205) (lf 7449976939) (lf 3187075)) (node (lf 10847144907794593103878) (lf 50583239688212) (lf 110621361574202983892762670) (lf 125355869110316)) (node (lf 35737416605713) (lf 105181121531399715726917660) (lf 16846119099) (lf 125357748158536))) (node (node (lf 2951695242168969035784) (lf 125358554316997) (lf 486444291670442020) (lf 3178801)) (node (lf 10805829783) (lf 15906480269) (lf 62129722712165) (lf 983047)) (node (lf 10994736874783114616866) (lf 122610110881943) (lf 508967238280806448) (lf 15435874358)) (node (lf 1343636) (lf 121510330736797) (lf 2089087) (lf 983119))))) (node (node (node (node (node (lf 286727) (lf 17047347326) (lf 286727) (lf 286727)) (lf 30239925518358) (lf 9298167940976811344028) (lf 141304358985967)) (node (lf 14027202705) (lf 98531217821735768159698950) (lf 1062977070778040516) (lf 3277117)) (node (lf 1318945) (lf 778319) (lf 68726792478765) (lf 442392)) (node (lf 128654538801323) (lf 9076798002144061472918) (lf 132507192107217) (lf 12482773050))) (node (node (node (lf 581639) (lf 126458870415456) (lf 581639) (lf 581639)) (lf 68723839311901) (lf 140202833862875) (lf 141304157569248)) (node (lf 1745045) (lf 468418346611146760) (lf 9076870068535266394278) (lf 3293515)) (node (lf 53330676293649) (lf 123709085556937) (lf 139104127639781) (lf 94568469331996)) (node (lf 3984766960640735870988) (lf 6376087579) (lf 2056439) (lf 647232))) (node (node (node (lf 112160656195725) (lf 16912449656) (lf 112160656195725) (lf 112160656195725)) (lf 8523276319) (lf 141302345490653) (lf 3260685)) (node (lf 14698127515) (lf 1695949) (lf 132506789404901) (lf 3244383)) (node (lf 55528357404707) (lf 14698602707) (lf 9298240007367613317292) (lf 139648446742556)) (node (lf 7449468967) (lf 53332555767885) (lf 8523833451) (lf 15301640259))) (node (node (lf 113261375897744) (lf 55531042086981) (lf 6913024035) (lf 3178785)) (node (lf 990879889489084564) (lf 7315496973) (lf 8255299691) (lf 442375)) (node (lf 1450151) (lf 990910679573217428) (lf 140203907735727) (lf 139649520484396)) (node (lf 11216124826914795126800) (lf 123709890977949) (lf 68727664902236) (lf 14228774996)))) (node (node (node (node (lf 1409359877) (lf 126458065109076) (lf 1409359877) (lf 1409359877)) (lf 12550750362) (lf 53332690034775) (lf 1153061709118619886)) (node (lf 1728661) (lf 126458200178887) (lf 1062977070777794724) (lf 3350935)) (node (lf 35736342749209) (lf 1827023) (lf 68727060930637) (lf 13422362648)) (node (lf 33538124898341) (lf 123709622509769) (lf 9445818464107210014896) (lf 13893058618))) (node (node (node (lf 9740205138888510980100) (lf 139653010145376) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11658900734477227884572) (lf 140202699612375) (lf 3227907)) (node (lf 47830836387863) (lf 114912455598217) (lf 9076870067985174806694) (lf 3244369)) (node (lf 123705863954589) (lf 123709085524113) (lf 132507057823949) (lf 10469531676)) (node (lf 130303739125925) (lf 14832853203) (lf 2056403) (lf 15033172032))) (node (node (lf 385041) (lf 4362575905) (lf 141302345441441) (lf 3244303)) (node (lf 14698373275) (lf 1925327) (lf 16175145191) (lf 3309933)) (node (lf 15369347237) (lf 51132995624981) (lf 62129856929839) (lf 11543273516)) (node (lf 11745452199) (lf 53332555702301) (lf 16980599019) (lf 16912449603))) (node (node (lf 5435957261) (lf 117111747322053) (lf 15772475619) (lf 3211559)) (node (lf 270367) (lf 15906513101) (lf 15906726115) (lf 13422362631)) (node (lf 1450121) (lf 1761367) (lf 9372022478413690945710) (lf 13422362678)) (node (lf 16174686381) (lf 123709890928845) (lf 68726725247036) (lf 15034081376)))) (node (node (node (node (lf 4630618117) (lf 139652204838996) (lf 4630618117) (lf 4630618117)) (lf 137451504222362) (lf 53332690001951) (lf 1148555360443678942)) (node (lf 1220629) (lf 44535120453641) (lf 61029808136231) (lf 3211591)) (node (lf 35736342732825) (lf 62128917192781) (lf 68726792429613) (lf 14362001432)) (node (lf 59926672416805) (lf 123159866687688) (lf 9445818463007429755056) (lf 125356808634426))) (node (node (node (lf 42334217805837) (lf 139653278580836) (lf 42334217805837) (lf 42334217805837)) (lf 8523358267) (lf 1843297) (lf 3326211)) (node (lf 13745371906056) (lf 8560262142083443769480) (lf 57731273498697) (lf 3277139)) (node (lf 2617548835) (lf 1728595) (lf 132507057627309) (lf 116558702215196)) (node (lf 1062946280693907620) (lf 9224371956933029675162) (lf 17114783959) (lf 983104))) (node (node (lf 647215) (lf 581699) (lf 9445746397716005126304) (lf 3227925)) (node (lf 2213753419977885646860) (lf 5436448837) (lf 15638241481) (lf 3309935)) (node (lf 56628540137507) (lf 50583239802900) (lf 69826438324327) (lf 116559775957036)) (node (lf 35737416622125) (lf 68725718556701) (lf 17114816731) (lf 116561655005256))) (node (node (lf 3288604689) (lf 116561924391109) (lf 486445941139456068) (lf 3195179)) (node (lf 6375596055) (lf 13758931085) (lf 16040943787) (lf 15033171975)) (node (lf 1400875) (lf 47834259308566) (lf 62129722499121) (lf 14362001462)) (node (lf 3691405347) (lf 123709890863261) (lf 140754468946140) (lf 15436734566)))) (node (node (node (node (lf 2508919334607006007301) (lf 14362280022) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 68723570860077) (lf 105784551419033653416149022) (lf 141304224686305)) (node (lf 46731190509573) (lf 57729796874249) (lf 495452590436827174) (lf 3162443)) (node (lf 53330676293661) (lf 62127843385361) (lf 110016824881924623630434348) (lf 16107044888)) (node (lf 59926403915789) (lf 6241869907) (lf 811091) (lf 138550948364346))) (node (node (node (lf 95118293082253) (lf 139653412798566) (lf 95118293082253) (lf 95118293082253)) (lf 8523358255) (lf 436900847076114464) (lf 3227913)) (node (lf 1270046982769180699) (lf 745551) (lf 66528037642341) (lf 3244381)) (node (lf 3422871587) (lf 12470404365078758056002) (lf 9298240007368016167084) (lf 126454307012636)) (node (lf 3288719399) (lf 53332555816989) (lf 8523849851) (lf 1695811))) (node (node (lf 1695889) (lf 46734412161093) (lf 6913040483) (lf 3326231)) (node (lf 3394471141484863324172) (lf 7315497029) (lf 7315742819) (lf 3219847)) (node (lf 10847144912193109417990) (lf 119311307530437) (lf 132507192090855) (lf 126455380754476)) (node (lf 62126769446957) (lf 105181121517887267174711324) (lf 2072701) (lf 131954818023496))) (node (node (lf 10805715085) (lf 1630279) (lf 486445941139210276) (lf 3211569)) (node (lf 14966595743) (lf 8707854109071898083468) (lf 68727060930667) (lf 16912449543)) (node (lf 10994736881380318609451) (lf 9076798002144061571270) (lf 508967238012370992) (lf 16107044918)) (node (lf 3691405351) (lf 139103053717661) (lf 8523833455) (lf 1695864))))) (node (node (node (node (node (lf 548899) (lf 117661971955796) (lf 548899) (lf 548899)) (lf 1531963) (lf 9298167940976811278492) (lf 141304358887647)) (node (lf 7674638256168252833928) (lf 127008023060679) (lf 1062977070778040484) (lf 3326269)) (node (lf 18144022470681) (lf 909391) (lf 68727060930661) (lf 12482723864)) (node (lf 128655344124075) (lf 9076798001593970114710) (lf 141303419363505) (lf 12482797626))) (node (node (node (lf 1122313) (lf 131956428636256) (lf 1122313) (lf 1122313)) (lf 68723570745373) (lf 123710025195679) (lf 3162371)) (node (lf 14295474325) (lf 114912455614661) (lf 8781695141208057757862) (lf 3342667)) (node (lf 87045020344130017658339344) (lf 132506252353741) (lf 130307900350637) (lf 10469425180)) (node (lf 3984766962290204639244) (lf 6107586587) (lf 2023651) (lf 1695808))) (node (node (node (lf 112161729937549) (lf 17046683768) (lf 112161729937549) (lf 112161729937549)) (lf 11732417493144888000542) (lf 141302345490649) (lf 3326221)) (node (lf 120409073885339) (lf 1794253) (lf 128108608659657) (lf 3277151)) (node (lf 55528357404677) (lf 1761491) (lf 1957999) (lf 11543167020)) (node (lf 909359) (lf 68725987057749) (lf 8523833435) (lf 15435874371))) (node (node (lf 1187857) (lf 55531042021381) (lf 7181459491) (lf 3178789)) (node (lf 990879889489084556) (lf 3984911095072614285324) (lf 7449960491) (lf 12482723847)) (node (lf 1908903) (lf 972894631594852500) (lf 140203773485287) (lf 12482723894)) (node (lf 132503030849709) (lf 139103053766869) (lf 68727664902204) (lf 14362001487)))) (node (node (node (node (lf 4630585349) (lf 131955623329876) (lf 4630585349) (lf 4630585349)) (lf 16778748074) (lf 69825498701915) (lf 1153061709118619870)) (node (lf 1269911) (lf 1646665) (lf 1892455) (lf 3178821)) (node (lf 53328528793625) (lf 1958095) (lf 68727060930605) (lf 647192)) (node (lf 59926403964965) (lf 123709622493385) (lf 8892402629997261095088) (lf 116560715481146))) (node (node (node (lf 13490069641) (lf 131956697071716) (lf 13490069641) (lf 13490069641)) (lf 4362559543) (lf 140202699579551) (lf 3252619)) (node (lf 47832447000599) (lf 8560262142083443769540) (lf 1908841) (lf 3342673)) (node (lf 123705863938193) (lf 132505178546321) (lf 132507057823917) (lf 109961632350236)) (node (lf 130303739125901) (lf 16846135515) (lf 1859795) (lf 15301640256))) (node (node (lf 647185) (lf 4362477601) (lf 9445746397716005191888) (lf 3260687)) (node (lf 1286173) (lf 1925339) (lf 15638257865) (lf 3211631)) (node (lf 1876133) (lf 46734814781461) (lf 69826572574823) (lf 109962706092076)) (node (lf 16040452267) (lf 68725987057693) (lf 16980599003) (lf 17046683715))) (node (node (lf 2214731785) (lf 125907840344261) (lf 128658297356515) (lf 3227943)) (node (lf 2080595991) (lf 14027432077) (lf 16846266603) (lf 1695751)) (node (lf 1908913) (lf 47834326425623) (lf 1974385) (lf 647222)) (node (lf 132503030833297) (lf 139103322218709) (lf 141304224653533) (lf 15301640271)))) (node (node (node (node (lf 2483200005) (lf 123159664394326) (lf 2483200005) (lf 2483200005)) (lf 35738222026797) (lf 69825498701855) (lf 141304359002353)) (node (lf 15944596496389) (lf 57729796874309) (lf 495453140528414790) (lf 3227975)) (node (lf 53328528777241) (lf 53331750395921) (lf 59930162339885) (lf 15033171992)) (node (lf 59927477755949) (lf 123159866671304) (lf 1007715) (lf 126456320278586))) (node (node (node (lf 9887797112474236461060) (lf 131956831289446) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 4362526767) (lf 53332690051153) (lf 3350935)) (node (lf 17593863946248) (lf 8560262142083443753096) (lf 66528037642343) (lf 3293523)) (node (lf 2885984291) (lf 5839167571) (lf 139104127590605) (lf 117658213859356)) (node (lf 1062946280693907596) (lf 1810525) (lf 16577781975) (lf 16912449600))) (node (node (lf 9961593105864873607174) (lf 680003) (lf 9445746397715736690848) (lf 3211543)) (node (lf 3394345040695296950284) (lf 6241787981) (lf 16175145161) (lf 3342703)) (node (lf 56628540203047) (lf 46734747664404) (lf 110620845065368920025317422) (lf 117659287601196)) (node (lf 62125695688749) (lf 68725718491165) (lf 17114816699) (lf 117661166649416))) (node (node (lf 5436088337) (lf 125358017413317) (lf 486445941139456036) (lf 3309867)) (node (lf 778271) (lf 15906611405) (lf 15772442795) (lf 15301640199)) (node (lf 58826892337187) (lf 51682885550102) (lf 508967238281003088) (lf 15033172022)) (node (lf 3959840803) (lf 139103322218653) (lf 139105000063196) (lf 16107044943)))) (node (node (node (node (lf 73735) (lf 138552827412566) (lf 73735) (lf 73735)) (lf 68723570860061) (lf 105785658228184424664121374) (lf 1157564759124345056)) (node (lf 1243008891927830532) (lf 468418346611163204) (lf 131407143526599) (lf 3195211)) (node (lf 35736342700049) (lf 62128917192721) (lf 132507057873125) (lf 983064)) (node (lf 3984766962290204688420) (lf 8255152219) (lf 811059) (lf 139650460008506))) (node (node (node (lf 112710479126669) (lf 16107110512) (lf 112710479126669) (lf 112710479126669)) (lf 8523358239) (lf 53332622934048) (lf 3326217)) (node (lf 1270064576834289691) (lf 876623) (lf 62129454227529) (lf 3277149)) (node (lf 6644097059) (lf 14430150867) (lf 8855504637150434525356) (lf 131951865233436)) (node (lf 401455) (lf 68725718605909) (lf 8389615723) (lf 14227767363))) (node (node (lf 1433759) (lf 55530505183301) (lf 7181475939) (lf 3195163)) (node (lf 3394471143134332092428) (lf 5167947789) (lf 8255283307) (lf 196615)) (node (lf 15503581351) (lf 117112149942421) (lf 140203907735787) (lf 131952938975276)) (node (lf 62125695672337) (lf 105181121531399715324264476) (lf 68727732019293) (lf 13422755912))) (node (node (lf 14026940557) (lf 56630687899719) (lf 130307497681093) (lf 3326257)) (node (lf 10671579287) (lf 1695823) (lf 62129722712109) (lf 17046683655)) (node (lf 10994736881380318601250) (lf 8191327264458147414166) (lf 508966138500743216) (lf 983094)) (node (lf 3691405335) (lf 139103053652125) (lf 8523833439) (lf 16912449615))))) (node (node (node (node (node (lf 1161964990027055108) (lf 123159530176596) (lf 1161964990027055108) (lf 1161964990027055108)) (lf 4094124083) (lf 9298167940976408625308) (lf 140204578824415)) (node (lf 1237141) (lf 117661570236615) (lf 1044961022799544484) (lf 3211583)) (node (lf 35736342749213) (lf 1712335) (lf 62129722662989) (lf 524312)) (node (lf 1417261) (lf 123709622509781) (lf 141303419347177) (lf 109963645616186))) (node (node (node (lf 40133852209157) (lf 15033368672) (lf 40133852209157) (lf 40133852209157)) (lf 11658630518499585654812) (lf 140202833862871) (lf 3187075)) (node (lf 1237015) (lf 119310502125765) (lf 9076843046387410583718) (lf 3178833)) (node (lf 87046200935750735069642768) (lf 132505178579089) (lf 139104127639725) (lf 102265050841116)) (node (lf 130304007577771) (lf 4501428942933745877018) (lf 2023635) (lf 14227767360))) (node (node (node (lf 139271) (lf 139654889193596) (lf 139271) (lf 139271)) (lf 11732696716321784971294) (lf 141302345490641) (lf 3162383)) (node (lf 12550660251) (lf 1925325) (lf 15638257893) (lf 3318163)) (node (lf 1315075282931302404) (lf 1794259) (lf 62129856929895) (lf 102266124582956)) (node (lf 11879702699) (lf 53332555767837) (lf 8523833403) (lf 16107044931))) (node (node (lf 1140957193) (lf 97926090784102505085681668) (lf 15504023779) (lf 3227941)) (node (lf 990878240020267148) (lf 14027432133) (lf 4501501009324950700074) (lf 524295)) (node (lf 1450149) (lf 990909030104334484) (lf 8855513644349823500462) (lf 524342)) (node (lf 16174686383) (lf 121510733455517) (lf 68727664771132) (lf 14362992726)))) (node (node (node (node (lf 1409392645) (lf 14228062292) (lf 1409392645) (lf 1409392645)) (lf 16778748058) (lf 53332690034719) (lf 1153061709118554334)) (node (lf 1728667) (lf 44535120453701) (lf 61029942616135) (lf 3195205)) (node (lf 53330676293663) (lf 1712209) (lf 62129722466349) (lf 1695768)) (node (lf 33538393350181) (lf 123159866687700) (lf 9445818464107209818288) (lf 117660227125306))) (node (node (node (lf 1155085) (lf 15301804132) (lf 1155085) (lf 1155085)) (lf 4362559535) (lf 8265145767599913156766) (lf 3285391)) (node (lf 10256777044239291965446) (lf 7969930299079227113608) (lf 62129454243941) (lf 3195219)) (node (lf 88521290514576) (lf 132506252353681) (lf 139104396091597) (lf 10469629980)) (node (lf 130303739076749) (lf 14832853147) (lf 137455464104146) (lf 15435874368))) (node (node (lf 253959) (lf 35738154827808) (lf 8302034753247350751392) (lf 3293455)) (node (lf 18143888236565) (lf 128657491869900) (lf 132506789388489) (lf 3244399)) (node (lf 15369347237) (lf 51132995510293) (lf 62129856897071) (lf 11543371820)) (node (lf 16040452263) (lf 68725718556749) (lf 16980598971) (lf 13422420040))) (node (node (lf 3288473609) (lf 125908377215173) (lf 1876069) (lf 3260711)) (node (lf 253979) (lf 14832738501) (lf 15906726059) (lf 14227767303)) (node (lf 1908873) (lf 51682885648454) (lf 62129856946257) (lf 1695798)) (node (lf 16174686353) (lf 123709890928797) (lf 1153060609606910172) (lf 15302516836)))) (node (node (node (node (lf 4630683653) (lf 125358687682646) (lf 4630683653) (lf 4630683653)) (lf 35738222026781) (lf 69825364451415) (lf 141304359002337)) (node (lf 46731190542357) (lf 44535120437257) (lf 495453140528414758) (lf 3260743)) (node (lf 35736342732817) (lf 62128917192777) (lf 68726792233005) (lf 15301640216)) (node (lf 33538124849165) (lf 1794139) (lf 1007699) (lf 131953878499386))) (node (node (node (lf 9887797121270329483268) (lf 15436021862) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4362526751) (lf 53332555735073) (lf 3178761)) (node (lf 17593863929864) (lf 647245) (lf 62129454243913) (lf 3178845)) (node (lf 3422855203) (lf 6107603027) (lf 139104127590573) (lf 123155772080156)) (node (lf 1062944631225090188) (lf 53332555817045) (lf 139654554501334) (lf 17046683712))) (node (node (lf 1302673) (lf 811075) (lf 9445746396616225063072) (lf 3227927)) (node (lf 3394471143134332141588) (lf 7315529805) (lf 1925227) (lf 3252619)) (node (lf 10846928735012479320070) (lf 414377900465750036) (lf 110621361578709332567638062) (lf 123156845821996)) (node (lf 62126769446959) (lf 105180088500219139439820828) (lf 16846250171) (lf 123158724870216))) (node (node (lf 5436219409) (lf 125358554284229) (lf 468429893160960036) (lf 3326251)) (node (lf 10805829787) (lf 14832738445) (lf 1941613) (lf 16107044871)) (node (lf 10994520702001000833058) (lf 122610110881991) (lf 508967238281003056) (lf 15301640246)) (node (lf 1351829) (lf 139103053717709) (lf 140754468831452) (lf 16107823216)))) (node (node (node (node (lf 188423) (lf 139652339056726) (lf 188423) (lf 188423)) (lf 35738221912093) (lf 105785658223678075989245982) (lf 141304291885280)) (node (lf 1243039678521843716) (lf 360328107062231048) (lf 127008828350631) (lf 3244363)) (node (lf 53328528744465) (lf 101553310987325458780586000) (lf 139104396091627) (lf 16912449560)) (node (lf 3984712917445207425036) (lf 6376087635) (lf 679987) (lf 548928))) (node (node (node (lf 112711552868493) (lf 138554572243056) (lf 112711552868493) (lf 112711552868493)) (lf 8523309111) (lf 53332622835744) (lf 3178765)) (node (lf 102815008792731) (lf 876635) (lf 66527500738633) (lf 3162463)) (node (lf 3615787041520735256611) (lf 14698586323) (lf 9298240007368015970476) (lf 10469965852)) (node (lf 7449485359) (lf 51133398294557) (lf 8389615707) (lf 14362001475))) (node (node (lf 1695903) (lf 55531042054213) (lf 6778806307) (lf 3277083)) (node (lf 121506572181645) (lf 7315628109) (lf 7315742763) (lf 10469212167)) (node (lf 15436464295) (lf 121510599237829) (lf 140203907735783) (lf 11543707692)) (node (lf 62126769446929) (lf 123709890978005) (lf 68727732019261) (lf 138551887888456))) (node (node (lf 10805715081) (lf 98530627489893313900199942) (lf 130307766132933) (lf 3195197)) (node (lf 14966579355) (lf 663631) (lf 68726792478821) (lf 10469212184)) (node (lf 102816082665643) (lf 9076798002144061571222) (lf 132507192107241) (lf 16912449590)) (node (lf 30239992635415) (lf 9298167940976811344076) (lf 8523735135) (lf 16913129596))))))
set_option maxRecDepth 524288 in
private def p2459268 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18c4003488d935e22324bfc01f12fd118e12b846292e3087c4b843b18bb20ec249dc221127521ee00e887a910b1e2c44241b78a4e06da48dc4b11235055e010815682b300840ac415b8042056a19dc2550675155e182855686430bfc190426984a209a22aac3050aa915661828558883f0c0c20f441b8606106a20ec3030839099e128826680570074015428380460a0a140c023050109fe011827e863f0bfc18f40af803e02ba4cec30d13390cc6183833093bf072c0af4567861a159a218c30b086115a61868568885f0c2c217456b861a15aa4cdc1cd13352776195806293b726042f349d9884e11424ebc5b5050a1282344c335015a0dc2326c64d00a9091634482448c5318a400349d58812184a4e9c3c50bc507b62138329071611320f2c1ed03ca018a4e8c3ad075218320dac2f505ee06d24e7c78b00c527362eb89cb830208324e4c5bb0bc5271e17482f50b1d2716296848a9387175c4e0c4ef041926fe1a683508cc7198c02a49bd8b66184a092c055024a198e32386d90cc51156296814b091505be0b782ae87070c2c183845486fb0df42d38382937716d414283828d131a2402a464d8da219324cac55f124626521ffc2f507fd26e61d683af041d26de16182c907fd22164428726936b13242af85909367009415949b1866a0d421a6c59b069a11da446c5910b260bd427482ce87570eac1d4837a8c231514446460f8c22168c30749af861a0c1c2c849ad8bce26ae2cb835093530cd41b949a78a26143441649a5862e15f2203c4cf0905100e20382c50805268e2dd85e69343119c4ca499f814e10241bf499d88ce11a42b5499b89e6060a4ccc0c101c5265e19c840b06dd189636c8625000d1a4636b86908c771b5c31d49958b62157c25049938b4614bc2f7499186ce0da419e8392931f17044c6c3cd0bcd1a9635282c0931713a42c8498989ee17d24c3c33d07120d8a4c2c4f30b19260e10c886288c71184231885e9303165c1a9497f815218b24abc25f12ad25f612c84f7091125ee13e849890b7078442d805492f3045422049778146204a4bac0a306c525ce0ed824e8c93192402a497183b6259a4b7c27d12db116c24a496b80aa1a9c36c864692d3044c12749678236093a4b2c33506a525664ac879c92c7053c0fc4961898612124afc317088125762e485cf0f3a256e3db8959845a1e0234fc69f0581255e22d847292ab097c25e847a92a704840584951878e25324a7c4770b360d524a6c25f06b1252e12c83589293131c24246a18d7a18be160862f0d41251e02081b8928b16ac135838906c1250e284819e928317a449fc59508e906de0c081b690cf17dc2f885cb10cd24f623385b5050a1314253493b8a1a218a49cc01f0042080a470c4750b2a179246fc8df0be20bbc470492f87ca24ba49bc055048e1a2632686d10d1124d628285e4926709c41b0493181460d9a497c33f06cd24b6233826f098a121a495c55b08d61282494c2210bc9079e0f38062924f1474492c4690905248e2d4860a924313542c9491f8b960b3a48ec51f0d3714bc16746278c4e1a6c160491b88b611d248cc1df122f0c742be49158516133414343b1841e0ec430949138b761792488c1cd0419237e2fb85f30a3e14bc46f490f89b21384239490d866a0dc2150c2a100e20a72485c80d0c36201a484c56303ce164245dc61b1175241e199837e920b16642f34903876a0d9a480c26f090523fe2a6857491fb0a141c248fb811207e247cc14d11e123de29c82ce8d3b1a7416048f5829a07e2479c14911e302840fc48ef842a1e6a476c82904421d5a475c61711d3109c2d9860c91cf08e4471820e91cb0fec19e836291c7173c2ea884691c3172c46fc5cd059d2376233848291b7053c29b848491b3053413785290915235e294848491ab13dc469c3b50bdd23460f585310b25233e226845701f604ba466c2f105de17ba465c5c90bdd1a5e368869691930a142da8380918f16ec462c5130bc9230e2d28484918309bc24348bf88b612c423b41b1836206cc17c8042917b173420048bb8a6217c245cc33f06c522de1378488916b0cd41aa48b3844617aa458c427115f16cc1bf48ad878e0d6232ec6db0cb922ae3a481eb0f6122a629b85f08ce71b6c3394425884a0eca453c0a303f1229619482b29147185c3d5466f8da219ba443c523110d153e2a785471143015416086490db61a721adc5ad06b6121a44fc3ef06c522761fd85f291370cf41c048998112083a44bc3c7023610f244ac4f508d9224e2e785ae912315342bb488f882210f2446c4090c01222e19e837e91130fec2fa48878a6a0b3a442c3f307c60b3a441c2210f41220619e837a90ff0d041b1487d87a6179a43dc0550056191c36c863690f302940fc4877892e16741014651876a17aa31ac0550c6a194243ac3cd087921ce12c835490e314b40a7848490df06140da486d868e16ba435c55d08da16ba316c00700aa18a436d86488c57001c316862a90d30f941fb82ce90cf0f841f882ce90cb024c0fc48638b821792430c32f03de164242fc2c10d4a18ce00386350c65217602a81e310b7191c36c867890b304b4095806290af02b41b9485587d20ff4167415582aa153c24b485386260f2c22048518776102c21e484f8ef212d43bd484d84de0d82425c77709761dea424c22d0f31) (q (ReplayFast.packedGroup 6 0x2cc61738272965f02b413e8b2d86e6167c1014b2b82422c9a594c45908e52c9e1e2843c964b02b413e89a8913f029444f4b23812602da590c0b3163f0264314431b8636228258ec2d311412c6e58b8b198b7e179a58bc24f046e08d409188a0962b104c20588a0962716542394b1184fa0dca587c3b506c52c3657f8472961708ec11e88a0961309641b34b0789f62c1a0ebc1d713c62284583c5bd0bc92c162a88549114112de18b84b711fd2c0e08a8874960302bc05a496d895e15344b6496f8a9a25ba57fc5950bc5248e2d8855f0c32248c2554afd8bea16a42424afb862e10fa57cc08707012bde323863f00692bc62e18af095eb0cd41b74a2f84721d9227cc4f9145d2bce19e836095e317144504aef814e0df2576c59b09292bae23585ae95d30f941b14ae78b8a18024f9c31d13e507262c98589039215aa572c5090aed2b8e2e68ae187ca17ca47bc8f70e8d2b6e3c58adb0a3e14bc4348add059d247e3c585f70be20fa41fe891e92a3025c4a84adf8b9617c2433c78b10cd2b762e685f295b717c42fb85cb10d12b660aa897e95af0cf42d748698f1621a256ac2ef0915221e3c58ad50b9a172c44382cf07e217da56ac5f30be20f8444348cd919a09d2443c78b110d2b4e4ae8a6a89030d9c24085f495a3134446b400f8746036406b800f006d2b3e3b285c10efd072e0e58182959b030410741e783de079a06ec0d701ba03bc565c0370c8219224f3c27f0d2a1a7a4cfc0b1133e10f24eec45108ae10a44ee46b58d6a0bbc4f34ac98672217a563c1f30c512b16133868f0c712b0e1378487158316b41b24abf8822180255ec4730b360d4255dc3bd0bcd138627085a08a9f15f42bb831d0626153a55cc09306a92ade1e989a2956b0f142f34ab38a8a180254ac7e915292ac623388708cb7196c3644aaf81261782556c5c1043a21f2555c14f09112aa622e8472954f15742e88608954b0c14180845908ce12543f84aa38d3e117c3154aa18dbe1cac4504a9f8d3a296228cc519153b0b043654a9b866e0d4254cc6fd0f9a228254bc6f70f8e228254ac6f30f822282549c11d049d2a4608680a901691a8635083d6951f0f3c28585e2951b01d42be4a8b85fe0c0c21c4a8984aa09441a84a8792721b8a542c2ff060a15d22f0c4f70bc2252c2444a8388ce13142424a81943228fc4504a7f8e9e1b843a588a094fb1fb43e186f5114129ee1a185ae94f3044c4b94a77805202da47ec5b511f929d62a3849494e704540584a71923628a42ac4a6f8ffe0b3a536c7e3059d29ae29485ee94d3172c2e689f48d37298c34d4a6793ea14bc3d84a658a6214e45304a638a5214d4530c7f7059d1a6e41687ef0d351afe29886be94bf0ca42294a5d8eba14a43ac49f993f21d2252dc121049d296612182410c91295e0868a5581e202c2518c119088128262be8a09063a19220f8ca3103e21da2529c3b70879294600f801d0169228e45187b6949f2934420861b1055293630b86151049292e17f83050af5292616a82d306b1291e36985588d7f14dc41641f583ea1afc1344a4585fe0c0c21f4a4389c2136c2bb46b786a60b641aa43d9946e191c32686b70d8a106c19a88b506a60b641ec4a41946e106a51fc25504a20d5251ec7e90c361fd251dc7b70c2a1ec251cc5370be928de19b839906a528d619b83b7081a0e9a094c663025128ce18283030c0128c612a82570b4128262be857706262822517c5070d3d28b60508740945715343004a2989f2117423a4a27814e02c2512c337076e0d4a203c26d080d288e22c84749443009405b4a1f8b96148c2fa4a1d8e461d5c3aa8a1b866a283a50cc01f003a02ca50bc23b047a18c250ac3210c4e1a9a509c12102261cda508c76f059d283e04b83c706a528361db83c30d49282e18c831113f928262a4869c940f119c2be857b09ee151424184a104b2281613d829c940718c434a82809403116c24c49ff8a6217da4fec40d082a22824fdc7510d361d724fcc5f30b9a17dc4fbc5390a4e27d63d282ce91ef1e2c47b49558a1225524f9c313114123de2f985f70b96173447b49f1881218324f7c1db0af927b64f48723042a1c9a4f5c487090a0bc413949e9842e087c3a345658b62159425049e78b560d8a4f2c7c10fd21bcc31649e383ae13ec450432f865e18642c949e18c6a1b224e6c9cd059d24562eb820e8db70df41bf85b505111b6623485ae8daf0bcc1b346d185ea0bc41b346c78bb2032c1074425867e176406483df08491afe22f85a08d7317ac2f283c107aa16f434f46b58b560d92252c4a50b4a12a2359c7e303020b3a345c30912290a2e184828a850f0c24143428986120a22141c30105050a06180828084ff0c0413f428384a60a0a140c253050109fe129827e8d0b1a2c342467d8d1619f233bc68b0ced19a634586688cc31a2c330465b8d16196a322c68b0c8918f6345863c86771b1c19d42c18d8e0b0202ac6c700a9001e36380068c871b4432146a38dae1a8a336c6d70cd9199e36b86668caf1b5c32b46538dae194a34ac6d70d29192e36d864a8d3b1b6c34e46298db618a2358c6db0d711a3e36d868e8cff1b6c33f46418db61902323c6d90c8d1abe36c86be86771ad419d46a38d620cea327c6b30675192e357833a85831a8c16040558c9e0152323c64700a918c63258054800f) (ReplayFast.packedGroup 6 0x6140f584f703621e2c2e085e504321e920d8c14900b606c45e9c0c1041526be0ec867882cb1fdc0b289af0ffe185458dc8030f4a08e43b749af8f4a1d4427b87bb0dda0bf41108b1a861308dc58b8235035b07644504165835a1fdc0b28163135d06b63fb81ad0ffe0c243a84b63845a2d1430943098f4a088418484f70f761bb417e8b1b8bd6244c2f28b3f100616fc30c87eb0ede08dc1e48b1b0d3a074c0ec8648861313dc3d2822106160c345eb41ad8fee06b43f9818505920b2c34d830907ff0ffc3b74587845a1dba1ffc78b045a1e92184c4f70ff6173c22d84b1042223ec0a08474830b0b2403082cb030a298c0c141ad89960c220c2c0610596060c5e987f70b0e06120d5c8a70fc506160d389af035a06ac0c288a70a5a1f8c3f784f712ae1f445b187e30ffe13dc16482cb05860ffc30c844b0892200c5ea89c907a62d721ffc70f0fc61ffc27b82c900be016c16582c30fd60ffc09889d317aa165c5078b5c8b0f1ffc3fb852d0fde06ac5e984f70b0e1e943fb830b061a13543e889570fc62f445ebc9130c1e200a5e9c76f0fe606145e9880304721e925eac0c101c92f4e185830d0baa16c43094bd185920b2c161822310f22d720c2c061059606125e7c3170ae92f3619a8856979714144e44bc98b9e22725e3c50508f52f162f882f50be52f0e42288270c3220f2022c0e301ce01ec0224bc18a6e17342fa4adb95b617d25dfc3f5177b25742f942eb8b220bac2c54bbb897e2ee612f8b52976f0f141ac4bb58a3e17da5d9c55d0c1d2ec60e28600975f01543694bad8a3a12125d5c5d9174f03141074aab8a3e17c24a2c23904661d942e7877f0bae176450885ab128a0ed41e283cd0ee21c941358aaa928b2514208812108792aae0528366928b08e411987650b9e1dfc2eb85d9142217e42d48ba7128a2eac3bb826d1346272411084f715561d125d5c23904661d942eb85d91422173c3bf85f9174e251409082d10eda1b8c3b4823d0476272427f843d088210344fe8b018d3a01c432a8b00928b0ed41e289450ee12ea63268659015d2e9e40f82390ee52e9628883c90bd5198e295851d14dd049e3318126974717543cc46b58d6a2d6a5d0c5330a4229ba5cfc5ad09052e5e1f285ee96ff025c5cb49e784a6279a5a2c5d50ba2174c5cd430986120c342524543878a268a29dc53b058e150a0ebc1df03ad2a7e5198a9e8ae30bfc2b84679849219e21ecc30307b118462da86108a9f292c2a741bf948a06fa58ac25116fd282e1818a0a960b0c1458249dd86062c521c1c38313b927f618189fc93cf0c0c4f34ac984462de2312c2510c492a8612a8ac89533200454c4a978fea2a5a4c7c72f154125be10e898e895f12bc4b748678a66219a4cac5b113292aee2df8aba92af12cc4ab4a658b662d124b0c46712c128d62e28a34880f14ac20349fb94c627ea45ec4c91179130e29484c294c7149c5324a5d8a46298a35fc6bf14b915962358564973b1d441674b9b8f160b3a5ccc7fb059d2d6e2eb8b5a94eb0cdc31986990d4a09fc53a4b9787a60d4a5cac181042129ce0568a729727165c2f24b918c6a1b2420e457390060b3a2b8c5730ae12e3e407833d10352bb6576837285530e14154837e93cf104420689e6971b14240ea8576924b09bc26989249717148c2f8487388b2166c4398486940312cc5004b8984ea0d9a5c3c34106cd2e1618c812308812e0e18c843e97030304073497b8966116c4bd4b7f84ba098442f4b7d8b7618025bdc27d09292de61e685ea96ef14344894611850a275c308837a96eb028439c4b738b9e083a46bc14d11ad2dc61da85f296df08844634b6d85620bc413c4b6b8f52076c3aa4b698f4e076c3a94b678f5e076c3ad4b6588b612bc23a4b6385860c1c18489f384f20ab22b8c9f30ae2139a46fc52911be17c42d4848896c3108c2e9860c96bf16ec4c64b5d8e620b3a48ec7fb123912a62da84cd050a12a25adc5cf0bb229ba5acc5d30b6629ea1a3c34701120eca5abc9810bc52d562de84ff0bc92d4e1aa8b518b3611ca5a6c59d08e92c661dd840d08792bf618b8438954711745514adb8b560d9a558c3c1163128be1dd840d0871189631289478d1a099a46ec15102e106fe0de8441087a01dc07a8630837706fc0dd84968987130c46e491f89862ac2468c52f0be922f62ad846b13ad21a62ad846b09450ba62568799169a1e6c3c188690f2612ec3cb878b05d214c4297851f13da0b3c42a85cd145e17ca42ac78b10a90ba63cb82e9145e17da433c1eb128d0ba63cb886705d20ff44f68afd11a1219e3cb8afd15b6247c2f8886711792bf63cb8a2f8c2a28bc3ce48698f062d343cd84ad10d21e5c3cc84b50f2a119c256814d11b623c44f648698a5205345688afd091611a41da886904b207e43c6809306b12d3e0a788f0969b1e0c11087471697088c4798726969301bc5a3c0710af9268626189a096272c4c2f24b45884e18643044b1b967e2d142f385eb0b7a145c58d4b4587720f2458b4b438abe16c43054b4180e201b421f49e389aa164233cc235046e18d4323867913c60ee41e481d70d4a078c59fc5bd0a0617924f1c6470cf2179c2f585bd0b7e278c450851703c5027e329809e967b0a5c2394b3b83be278e28589e2967309f41ba4b378d82107259ac3b907921a72599c3b51611))) (q (ReplayFast.packedGroup 6 0x2dc625835897f7024c510ca2102e11eee5f6874b08f32fb42fa875909ee2a8c23c45c78bb616e42e38bed0e95171e2e385c30b8a08ac34286a4880f2fec50f85a90b56168c2e687bb099e101c4388b9c8f770e543a687d5123e1eea627c359002618f2626c23d0472048411d843d0882257c208831d142e195c05780b50162002c43d4c4b801a18f24c2c51f1309312611c870280f7023403d4c4781421bfa44ec63513fa1ab444e41c18382125a622c5350be918f61ac8441016e01c45248297064200ac31e86ac98870ff41f489f49883173c2f941ad967e06b261fcb4101690c9e193858c983b173c60e4beb8d22099a261ca6b17d6130a61ec5f3178a26e42004c3b84a62fc40574c3987860c4c2204c378a3e0b3a61acaf111422c1422e84e698670ff4618c5390be930be19a85a0985b173c5664b17846e2cfc0d68b16985330a44d44c2b83b2093a614c69305012c462348b1095d30cfc57441b7898e121a021c527030206dc0d981e90085235e26588d6984f12f4284831713dd235e23388d6937f12fc4df4c2588222bf2611c339074d308645f87ae980f0f346034c1f8ec208643a34a9d85ae2a7260ec5f3178a17c41f48c1b8a3e29b260cc51f13f52e560608b95059d305e5518476953b2a7428d4a3187ca28c2262c4c511b7119c46d4c078446268a0ddc10f0375049e03a81268ca714dc5ec407380e6301a04ec653013930562d085fb092d304e3b88c118a861dfa607c23904661d92606c25f117d02461a28090966b2cfc2f38b350c91302e26a832d05652ade1118ab68e630f943984c0981e20dc2603c077087d294e2068a52980b1b342ab4c0188223002601c6290cd6055a600c543078a2ffe125843c97fb094c12a87bf08220dba5fdc5f50be614a43104bf98e7609f43964bf7803e008c1ba4bf58cae285a5c1c2190b822ad208cc11917052fce21e830b076e1a725f8c41115e9280e1808a0297df007c01189a90de12fae1778bea97db17cc2fa85310c4126fe12f89bf12992fae13984c297d31b4429e4aeb8b962baa472c0a511c902460608090807b00f40744be7817e018a3f7c6150fdd2f962e9842b0c252f8e2ea8acc97c31d7c29985211731001e00386d281071624041858a97bf0fac5cc47ef934214a42618287054a1fba5eec6d910b11a2e2a284090c1d12ae2178612894712ac34584a2919b0f7c4664bcf89822f3a5b1c3e907fa2842588c52309112a362958b98854f0d8c153836694cf18542f94a3187ee0b3a3edca31105a12fc3ed4a31898212ec3ec49cd8692018416143e784b20f9a071c5d310b2121a03dc0e301ce03e403d813091bf0fdc1f28572919b0fac167489d864210e242cc271059d200e2f98bc507ca2e623fdc55f14c91fce30b8619107d1fbe2af84c90b111f9e3d8851f14cd1f462b180628f770a241bd43838a7e0e0a3d2c95d11391e2e40383f50e651dbe41583f50e851d46233814b090d1cc61fb89f48e1f1b2420f46ed90ae107a02dc05b11bd079e02d81e6859f016c167458780b627320f2c05b03c9018e02d80628a7f016c42c43ff80b626e416743f9919a0d821f3c98908e50c6e35f87610a5a20fa185c43d05aa10fa161c8110e820fe41f38a6e80c30fec1f283f716b9016e1ff80610ea2016c1618b5b029222640fc406180b60b0c5ad818700c10bf609089728597048c0d5c1df049d069e18e8a3080b7016c3d2416d8522125202fc50513a5016e3fd816d0ede016c3f7805f0a0a1eec37682fd097617942ca85bd0b7e11cc2f582d9046a08dc0eb88a1151a093a0b6c22104461d44479873080b72d8c18585a500be176c2b687bb0dda0bf416582c30ede053402d87510a7e14340ed8485095a131c26985e50fe61f442ca85bd0b7e093c2f5857d02aa03ac16a831a80b7016c2c3878a80b71c3c3b7814d061616940b6805b09ee179448981ab0b2e200c12c85b10b66121c3f987e709a602b458887d082db168c0b681a7118506ae0fc80931226200c2d987e7116a06aa185c30b0edd2d8e11082230ea22d3c398430b84720c2c401405b80b60b0c0dc88f100852c6e13e836e95a3142c2f547ff8a161fde1ea85ea8fd714342f241a7834e0832186c3b513110c1e27b819e85930e642f34165829a2b4202fc70f05921ffc186830702ca1fdc02f858d16361fac0f58b630f492f6e11289a296c71d440e881210442093a58dc30d060e05943fb805f0b12186458d430b86160b0c1868b6297b3173c2f8405f80be1ffc164c2c90f492f4630a85f085931fdc164876e936f02243f1c14903f10db60a488a685930c2c186823910061854307406180c20b2c0c1820c80bf1e9402f87eb0ede0b2411c880285931fdc185830d0c32183a02fc7a506da017a0ddc1230c69017e3fb84330bb612b4164805f00b60b2c16184d1099613543f787f30fa21dbc0dd82210432088c3a88b9b16ba05245e887e3136e0f144a68093018204c407141bb88b61eec37682fd16aa08dc5ec83b907922c5c352869d03761b0436686350aae048c03b8495087e09f420f4bd9846e2d5422d87bb0dda0bf42f585e7170a14442df88a103762c5a5ebc3c51743097c4d6436d88661e942ed81650fee0c1c18685f90c3e163c1b684d10fdd0db65b781eb0ea106c61b68498830b097c23d41658fee05941648a631742) (q (ReplayFast.packedGroup 6 0x2ddc3b685cf041a05cc5b980b9047a025c51f8113016e294411d81f7066a259435b83b5077e17d427b898903be09240ed86490c82004a4c4c76d0ada25a410f874511b61ddc4258b47186907de2838b77005e2e040fb4891931215da0fbc5cf04721c940fb83f503b622442fa4b8184722e041b58c4916ee025c51f8113016e294411d802f0866141c2b6823d16e602e43b6884f0ef2153406d857b00e20b8a06dc23d1892025c51f811314a208ec017843303be092406d4b819892044c04b80b714a208ec283823d16e602e45c081df0492076c06980d700120f4401b863f0eda191a5c0c5070b9e08346248b77012e044c017824f043e22442fa83b507e20f844b282cf03021d52448c56d09ee213c448877896ef08e43be4b178c7600aa283c56d09bd0d5e131850706ad236e26388da94eb0cd453a41ad83a606b20fbc1f70e49006e04a801a862b12fc0c2401d803a0c5244eca8b113906b611081ac953b088458b401b84c2006a34bca4517e5049e17f81268ca7194c34b42c785fe2a72021c2c700850c5603383149547095c5514b5b979230720dbc467036d280e0118a0296a300b46054a678b92299a3a8c4c70ea12c061f48bc0916b16cc5f2431b88de0c6a331c5290cc5004e19a88b50d6e034c0098036874f0fc443e42e38c9a1b145808a410c020e9c58283d114920354171857c81b719343628b01148218041d38b0507a2036c1ac43a7866e0efc1d342dd822e093a06dc2dd01b52c062cb8b0089bf137c1514b018d6e2bc2572c113012e02c226fc4df14a708e43bd44df89be2adc506c23905ef1d140a482f694172c1c370874b14fe075c549419f879e067a4f6c53117b1101e0858406938f14d45ce46978b9e195434b487193da26744e385f310e217c24e3c5cb0b9a2d724cec3f10a7217da47dcc0f0b9e2dcc10685f30be22f141d784ef1421229628f887d87c20b3a438c5270f770f845ae46978be217cc5e2852307c22d7410f8b9c8cab0fd462041f797561c943a282f703ee19545c0804100611a0e09c81588d031da434e466f84a2095c239465996b62e9c537441b8d92106a32bcb810082083c2ec80308cab0f8c1f98031972a175c167401b80620514013801a86af2d441ab464383b62b92139c32504e5171e18782ae8a87135445244df84422dda23cc22310f91196129825709290e9619a8b1a80730e9405e402f805e00e2203c11d0c910a7e0a081f8805f303c017829f047205043bf88fb16e50a7e0178141053e088c183c23905ef23c4392429f8472176c608402f8bf20d24017401f803e2ea2149c14f0a5a21c42c681b302fe26720e3c52d0b2500be017861f0472071c3bf82211825071e11c87030242294415183c50b76048411d823d0472150c4e98a3317fe30045448c4d0bfe0a4c1e281c68527048422082d7061e294c54484f7047608f411c851909ae136c26f829300e22e1405b80b50126026405786550cb21a3c58f866f0d2e09a413f83510b3e04fc0ad848d092a12b40e4875d12c620b2149ca89024208ec11e8239142e191c32486570cda1a9c0578321016a254c14b829b05262c7c14f8350854708e43bf41c794a611040e3851109fe2c020e3c3c50b76294c0cf88a1036b13fc2f1419f8a22178a098c1b505ee271c0e6886e80bb0ff4622402f805e00e611c8774805f31240908a510072067c1e183c7076a08ec11e8121148a00bc12481d90c8e18fc09880b7062a0172098c099006a017660785cf041a17d40b984f7034500be1e383b5030e048412782a3005e024c05b8067038e02844f6402f8472303c03281870b9e071c10685f5005e270c0c1805d026203a439242a3824229141e183c7076a08ec11e8307016e0a8c18ac00915ed0c1e11e823b0c8e18fc1da8099006a0a8e60781c78b9e08342fa8173060d067e01c8c49030e0484528823b047a08cc11c8a89148a294c21e8441082217fc18782a3170a0c540ec807100d6093c05b80b5013202bc32a86590d1e1a7458f866f0d2e135c0ba846504fe067c27b850104d20d442cf813f038e12540ad41c7895a0ba42e785f1041a18844cd8183038e1632151c121087a17fc2088441148a2a2411d823d0472285c32486570cda02bc4a980b501322c7c43d829714160a4c14d835102ea119414fc4950b3e056c09f403984662fd41e380390f3230b439f403984662fd41da88f70c4215b41db83c3078e31240908a51047608f411c85db148a314401c807700e601bc2048411016e02d40498099069e02bc32c86970506101c3f1874b0e8e173c23c4283853e0a8c25c82828073176c6248121046608f411d8a5117ea0f1c1da88f70c4215b45228c510472093c11586810cae00e405880b7168210440574039878e176c11586830c861a0432b86950d0a0ed452283c30b8e23dc31083b714a202641a78039141a10fc03c8409082200a42038c1705d2173c3dd4a0d886a01c418c8601016a30ec0578a0d17e2154c1404c518c9a2174341822b049d23de2f985cf11ed305e6288bed0b9e1e4c3c28c1698a31d2c60b875897eb31240908a510bb608f411c8121148a10f4220841118a2025c05880b7015e01c45fa4c51824210f42088441047a08cc11c8c5100e201dc05a824f015e08ac33f865498a30484522823b047a08cc32686830456093c626885c9897) (ReplayFast.packedGroup 6 0x18ac563841d009e16fc2d04005805e00140818113024200440fb8035005e0014081811302420044024817b0e490126008800502420474085802f046a2aec024836b0d122fbc5c84049957600bc0818113024207dc08e810b02da05ec509872b0dbe1cd40f188e90e7218644b1873d012601220bdc1f7159905b655d802f02f6011c5054011800a0474085802f002217542eb85d90dfa1f342b982d10f0208d43248abb167e1a72008c0050242004455d8b3f048e05b408980da80230014089802f006a08340b98005049a04740898acd14261cac39a88e90c321cf455d8b3f048e1434352864500210a563df86f11141091e1e7813c83ef17542eb85d910561d8c3a1857307e601045ea4035959a1d0a008c1a1033a004401a41cb89e6072a025c04b038a15e42bb8295063d05b601782370d1202b420e89a90d82094c34e415b978623a440d413d8a2e17aa027c13d040500161a5824f000a00bc0ed81d905b6081455d8b3f0936179c2f585950a2e144c0c98189048e26b402780f104a202d405882c10d3e002c0fb86710da61a44134815b0aae0a640b6449b89b62cfc55d8205079e091c07880f5121a0f1424d44db8baa1e0224dc187041a266c3c0877b0eea29943b940dd8f821f343df80dd0f8d091e12389370dd21a1a16dc23714a22aec59f849b135a2a242f582db0359126e0ec86350d92076c01783c5079e2a5420e8a99035a2a5c34485d501ba1efa002c00508e311e42cb8b7e800b00141a5c1bd049d078e55d8b5503c62282141c5110bd501265838047150100160028a55000a093c52880b7147e2aec037885d008e075a002c02f000a01220fbcabb120a04fc42f4049908a010e5f1873e800b00140278049046e03c407a804283532f8c3924043813200bc127890d164e024c02181a903c70f3c13189ac8353024c0218abb0352078c282834f0bd5010e021874483c72a8c28284bb08e506a60f1867b02f6010c5aa868082f71d8c3ab875d0eaa175406ec61911d1010e4b18776800b010c1278a511576191c3328099012621740028047879e2b42002c1d7141600144b1814703ed010e017824f03a2077c0378077016a2aec032804701ba26b454485eb05b6010a06ec065008e024c1e780430fc61d2a023c0930b7a17942f384f709b60d2c2d081fd03521d12021c0470132081434e86a50d0e1b0436686770c66091c2ab817b040202b40f9841f164e010c4d685e70bd6165428c8471027d010e023869d0d2601941a7834b050609fc02185e50b721654107820d093603740bf8be70e861cdc39e873b0ff61cd206ec7630eae1d743aa899b14c9010e28c85dd15461682017c239005e1dfc06e802f063608ec11e82390086268c59f8b6f077a0f3c26f811d150229f404988f489bf093c52887690359037606e8a0c835305240dc81b3035205fc5f38724863728cc2dd87fc81bb00bc55b82a2817b0f4435b803901ad00de323863f0c9a197c06e8037077e02f4069402f805e004c11c877b0c3623ea105c61b0b9e17c42f98bc50caa1eea021c02f0026010c10f820b0636173c26f875d0c3617cc2f883e11831137e45d8a528637085c4f487970c3622ec4ce85cb0b9a2e6a105c04304460a8a021c02f0026010c105873d0e4e08643a0861b10e10c1e04987e285f3172c2e682ce8417004c017804304160be4119879685f30fd430d85f30bee2ed42e6852f13f608545cd4211805a0212105c04311e60e9a021c02f0026010c2e7820b0e7a186c600420b985a010e18380430e820884391404381820a8c1838043041608442a082f9005e088418d42118bae084218dc0a101ce0f8c1f989151739082e110830709be00bc05081f90d8e082c107899b0bae2e740b48167064a1632183c149060d06a60d4820a84e703040508656835306a40fc40438086137c00982730226088c10f8097016e0c6c3b0802509a205340f5891f02e2277c0d9427384e60a4e1d38963145a0864050872684e7137c01785f90692194c35f814f09a207ac4e28293065209ca35fc22111f21c8a329c14d145a07e21d3cc1f044223ba021c46f005e004c329814d110e033410b821f0f2e1afc3ae8a6b00860e9a443c013005e194c47c873c8ca7186c3298233110d1ba6374869c85c71c7c1718223188d141e2e683e10a0d3036136852a9817172c1674a9b877a2a6a433c14910cd30062f88bc50be61eee28f87ba97ff255c0c98c0c97eb0e244ba490197fe0e34267890117ea14745a34bff871a16b42348b4710992fd61a0884c97e7134c0a680a315852fc61a0897486c30d84135c26b059d2f962d6897496a30ca45a888ce80f701ec0484999814a2662108c4ef042114ae295848a97bf145c28186a48db3175c36c44838a56120a5e0c46109292eb611087449753227c39e4ba786720dc25cac39906720dba5c0c46917592d1e1ef8bde94d7173c2fa49bb8b9e28e2283c61b14d50b8e11089630e0103b625c84b10fb1008e01180210931007e076801e8027004c607425791e61d120fbc25104ae1f0c25d84768027004c28385cf0472036e5668724802731245bb8ae5014e025c51f8113016e294411d81f70a0e173c01784330ada08e411e8b73041a02e43b680130ee6036c127821f0e8a236c0bf884b05c6019401480630ed603fc4c4c38b1375004e11c85071892)))) (q (q (ReplayFast.packedGroup 6 0xb2c17e8a5b0e8e052443280550cea193436286310c7602dc512834b083e05dc57d80010055009e0af8027000a093401f88150ee608d411b820d02e604843f286f1005e093c0ef8b6b029207e4049834a807f057c013803f017b2f8c509403f82be00fc002824d16e602e401382b1012e0a6c04b87e90de61dd411a8237049e076c0ef864d0cbe02dc06980bd001200da158c20d02e62dcc04682b1035200bc11a8237060e036c12781db03be0d2c04981f902920244391434b8c9a1b1451280b7147e107c21f8afb10f600341aa85970b3615c2158cbe30e6d00fe0138005049a00144148121041a15b441485b30c461834305824f081210ac21684f3039a07440ed8a6f00c6159c3b0803f02922bec21f81b90fbe0c3c17884cd005a0a141584027800a0934013803d903a185c5e285f10be60834277887c804f001412688e90c2e16cc2138613041a083c27981cd004e024c04b8741017e00f432c4027800a09344748617084e083c046856d0b66184c10684f3039a159c4c4877f000a1f7c0138113071d009e11b8235000a1ff437d824f12e602dc0ef8761004e19340a4865f03f228b405e803685370f1c06b426d849a1e6c30a860d0c1610ac2ae8bc51735057e002829302be20fc3bd8797046a08dc5b9882504da025c5f1873c84db048412787f50f8e1bdc01780b7144a01bc32686490d8a107c44b843d0d2e1cf41da84d7018a29ac136869a82bf001414d85b3049a0d2c3cd87890dca18540af860b012e157439388550be50d2e002829b0526093418380db02be025c2d98005071e185430585f3178a0d2a1c7cbe30e810c1e379812114a10a6e126881d0f1e18545338bc50be226e461b415f800a0a4c12685b302be1e443cd81210c2a18343058409085615745cd852f11a610f20afc00506920a6c51f815e853716cc3bf86150c1a182c5338bc5085615745b1840082bf08dc11a8005060e057c136c26d0786098c1ac426d824200bc12780b7144a01bc32686471142217436286a70a02107c21f832105362ee20afc005060e04842d9834904da057c41886150c16299c1a5c55d07fd057e0a6815f0c2a016a0afc4d117020014537824f116a07442b1855f02be2882136c5b304da20c430a8bc484db0b140a684d10cc62584242848b0b5a09b41ca8289144e0e02183c5b31052185414ac60d0c162f14215855d059d0a4e12687f311d2207440c8bc50be22294533424d8b9217543cd42198abe184a108c0eb14a907de07880f5121907962df85bd0421013e58f8ac7009e1682023c7e505290016017800512b207940fb8219045e08c4116876d0ed21b8c02341f783ca001437287890f0a1d9411a823703ee2d2c02341e5800a0bec0f2824d000a0a4c2dc85db168a1e4455a8223074e219c39341e5800a079417dc79705ef08b43bd41e5849a17442e985b9000a186417d8219045e08c41168a110eda1da437182d1064a2ab43928abb0bca0bdc0bd84f70852181c3a281e50b1d0bee30c85b90eca2d1423c872705f61e3c344840905ed0bee30c842705ef0c941f9860f08a6158c29f424d800a00bc126895885b701bc59142778c32183430584290fa109361268277052708b45c1877484ef093400285db0dca1e243c287650f2208d411b8121078a1104595840904ee088c17482af0b660a4c311860c855f0c3c1a4838f0f1e0cd405689b110ae02d412c828f04f60094157878685271c9c1d38409046e1e14372802f06d616cc30686130b0216142a2855f0ac61574149879510de1e4c020845b1736125c1cb820102a6107c4a98b1f0d8109de09083c50882296c55d85e7135a01dc2de8b1c849b09345f78277043217041178231045a2ab455d85e703e21db41e782f702f72cfc0d6817a84ef09345f780050f121e143b2878f046a08dc056847104ee1e5c02381f704960a6618380b084ef1c9c34484090c32183430785b10ac615743ca8885164a1e1c52f812b025a273a126c5b311d2109c30c86130a8a093410c822f046208b43b687690dc6011c3bd424d800a1b943cb87890f0a1d9411a8237008e092417485770bbe09da023c047049909de0028235046e07dc0a4847911e21c9a126cabb160e08460eb817a83ef1e143c486e50bb60e9c3a38abb160e011c0ed817b952622820b6c799045a1df2024c1e704210016024800481b71fa4063c1211489012601788010baa2b34107872f0172044c111809707a6035a01ec53f00c60fcc01e4005805e00141118221009217543b188f30e8501260028223005e00d40028223159a1c945668049078a10cc002822304960d2406385b30b621cd41c7828b066a02b44d8825906e602d42208bf9004a171a063c237046a0014106822304422b34391817f009210cc1a485db08061b7c10783c50496022406380cb0b0e258c03182d1007e019431a86ad164e1104204830f0c261834311856d0b020c8417d828d04ed01260028221044600bc02485d503ee20ac3b187430a7e05fc5e94049800a088c0178035000a088c06d8005041a083c1108223049609240178235046e0234566872b0dbe1c8c39b818102fe012439a8335015a031c03180650c9a1b14486841d1536004400680b4809316cc21388e90c261cfc30c85450ace1cf44c4872d098215dc282873912c6053c2338aae8023193431886490d8a) (q (ReplayFast.packedGroup 6 0xf84013c9c30ae5007e037887a803b14bc5ae4001803e00f4000802702be092c02783350086283c61c8a4503ee10cc1248727005e2574106817316e60dac3928235015a022405a81f9003a05040a4814d143a250c39c404f809e081410b87370c2e21c2027c02f12ba013c39b8ae5015a1dd2027c6170be617c45e283b507c2259404b872713862d72021c0430866036c0af84da808700bc4ae8a4d0be6010c0af84db07c2082c07b4027805e000400f895d007a0cd41b5824b02da07dc5f7826d148a0a4c2b68c39004e16c40e58209040e08bc11681f10b421de44278461061a013c32441cb804e16c4000801f007a00bc4ae8293049609b4522836b17de07dc5f182e90eca1e541868235015a2c9432380b1016a18dc04c802a804f007c01e802f12ba05b4149826d004e0dac0e68001049600f461c856d148a0dac5f781f7003e0cd4017895d0492072c1048215040e08bc11681f10b421d140ef830d0c92290c02741cb83961d920e6cb73017e07320e5c03d000200bc00f802706d62574125824917c61a2417481cb086a0aba149c02f004e0a4c116829508e10a4e017802706d6257414a8478839b2eac0e6426d805e009c12bcbe30f2208b43ba416d97c605b20d7c1af0186039a115c31d0881072e2bd843f0a8a27520bbc333141d00f612b8001007a057e10b80af845a1c9201ec257005e0014000801f007a257412580af0f1e1e4439387890dca1d9417485b3012e08d411b826d0f2e289444b830d052502be000801f005e001401e825704962dcc05c80af0de21f9440a877306aa1cd2057c001003e00bc002803d04ae057c3ba8725012e2b9444b8a57144a02bc32d841e82bf000400f802f000a00f412b824905622dcc0e5824b01720d244ae8c3d0c2a057c0bb8a4b14a208d411b849d061a192431a867f0d9208ac04b8897144a107a24ec757136e2dca0bbc2491496092c528802f12ba087c3928737046a08dc18686350daa02240fc8141029a1ce42848a710c85057e528802f12ba057c0bb873d0fea0d5611a8237141e025c1e38897066e02dc06a841f00ce27820e5c5b3069200bc4ae8c3d0c2a2dcc05c820d049612b41aa84b5098212ec24e89b70e9a1d6c0e58758893b061c10f873b0e5a1ce40e5c285127a119c0e584a086ab00bc4ae81770e7a025c1e38c4f01a90ac63cc8b730e7e087c4db875e84af00041588215045a095a0e6c1cd09550ac615885b317c61e3a158c0050002007c5f1878f05d209b41588796861b0c7448c830d08810ac6017895d014207e40a08149029a1d1c3c98345007f142451185ae807b257430b88eb177e00f439a82170f1d007e00f8005007e0c1c126429393c2107a01fc001000a2074158803f0e82137410f8761042e1e6c106817f0302083c04b87fd0df6092c124802f0efe023411a8237016e137c1498829078e289444b8441083e01c44f04293903a16cc3098545052618642b389890fbe13042bd829706aa0ccc2d7849d0709137e2048427112e20a226ec5b3000a23a430688290812225a201c09301610f660c3899a807f001401f4307845a1dfa01fc3ff0efd0006000803f0805036e19a8615149a283c39e40438c1617cc4e88bc5008617c2027c9dd0d2d010e27482ce807f010c01f8617052a137c066830703560dac5f781f7066a00140178235015a036c34489a90c9218d412986c907b2048461c8953016a277404c804f10f613742718bce87b302b419a83d9083a02641d0804e89bf0cd41b58a13049e076c50e84df0eea283c39244df815a0a620e6c20d175613cc0e6818318660b3a14ac615066a29343bd8a0f045a1cf45f18796807f00bc4ae836b007e0a542d88471045a02b426d85f308f22f142f883e90ada2434204860f09d2159c4888b9a89b700bc4ae8335069230f43c88a0f0e4d11e62f985f107d2298c23c87970a3e215223cc5f307d22dcc10680bf085e266c3074471805e257419a877502422dc4507843d0e4a102423c860e852b00bc4ae860d0c161024344802f12ba1dd423c88970e4900fe017895d177e00fc2d882950ada11c411680ad0d122b9420487270c1e083424dc4f3039a159a238c02f12ba1c9404b8b7112c90a5601f802f177e257407b820b07c217ca105c22d005e25741058797041a2f142f884ef0529082e056822d08e2082c3448b9b08122eca105cae5041503de1b585b10516169c1a487250ef6025c238849b07c2141c21183b30bde183c2c1857f0ac6114c22680f70722018c0168b6c89371dec508851f11960ed44b2447187e2264a01fc02f12ba18343058b6108121a2401f404388e21df4116879915ca010a01fcbc5007d11e62f985f109d22d8a238c0ad0ef9100e00f8000835704740d5401f800a1dfc116879b015a007a1ffc22d17c61e6a158c0051085007e572838e80030004116801f0ee5009e30b8bbe803f009c000822d045e007c158434b866e0d4a00fc02f12ba23ac3ba876d0696007c39241df909e236c425401f812e04844b380b103be007c14d434b91d60c1e3ba812112e6095a158c22d02bd0a5652e8a630a7905de47585b3149a0a54412415f805e257447585b30ef61dd430a81210c1a2dc4204843c807f17c42748a10804f000411680050efd00060af8005049a009c3cd878f11d61d943c881210dca1e240178235046e) (ReplayFast.packedGroup 6 0x192400f8ac7051a080c1438151124607b441c406f82b60c0418183748023077c02184330bf2085c00880050e8a1d743aa80ad035601bc11a874f0e961b8412782370c9a1b1404f89350bca1d6459d814d156221e43914005886617e40c48113000a1dec392850d17c62b3c2f24005823a042c0898103086617e41168207046a082c0024189831225cc3bd4189846a093c0ed81d9046e1bdc3e387f503122062103c7970f0a1b943c481db040d085e1d3822101c7088c2ea8acd0e4500462b680110dc21d3c3a28755015a011c037c10302261c8c1f78999045a1d1a023c0b5049e01bc11a823710b900462198001002217040238113045a1da43b687730e4a038c143876b167e179c2f285130a2e1ddc35089a1172a09f43bc40478b8208b43b486e30eda093c0ec81d30462179431a84f70a262f7c3bb8397029a13445c088590915004600881030226042c08e80470eca082c3924047886617e4023823504161e3c3c286e50f120622105c3ef13310626056815b8c9a18d4362809f0bce17945ef813f86720e641b8409f8b2e16fc20e8370808f08d4002c6df167e011c15c851717260012008cb3f0bf20044371876d0eca1dcc5f18725049e07440ec81d3126e03c407a8211016a0dc400580250b3e165c2cd85e70bca0f54289819303122a843bb813f029a134446e40118002056c3c786e50f1202b412781d903a602c405a82370022002c31880cd013d056e5f18c2b002308d411b8b3f086617e400884f70a26145c0238ab114fa05342688b811186122c5b08858808f1cd44c780ad0b7e0ce41648370802317942f585990b2e16fc543800507aa011c0568373016202d41b882530602002c00840058e6a1cbc056864d000a0dc2021c387067a227c02188cd0ba223a2021c387084e0cf4457815b089a03e402141df800220440ef877100021d4c3de86ef0fc207c44038619101a2da4103c93b0442081a104c2311669077e004800110221d4c11087bd0dde1f843b881f103be2da449d820792e6042c11a84070ce604d20efc0010ee2077c0fbc22d0f19077e00088070ee220443a9822103be2cfc0fb811317c61cca0fbc001100a02b440687bd0dde1f842fc824f016202d40ec81d3046e002c3248635003e2b1c36a828d0406155c14381511246202c13e84b915d907c61108121135e093a0efc5d511d1073659d87f682db052c588415b870e2762004c00900020db440740e389aa0ca41c683ef03bd01fe42c8482808702040974009801205b43af873f0086087c03f82fd104d01fe000880f0b92185c1f685f280871724000880f107a18545558802801305b43af873f001200a610f8a788013210c03f882f0ebe144c0b6873f043e2de4004401b828618aa004c83d0e7e1df4000880f0bf2209c5e180e3001220dc2af8861003626541438329071a233c5a385d11685006e213804280131cfc07185f91786209c41e8001101e123400d87dd06520e34004828b16a2150c1ef816b111900262d9842700122a9c5a3401b803608b45d1802881c720f411684cb09aa1e6441b87dd0baa006c014c001104e07342fc81130f921fe437c8235046e056c59781530c5a00a405a407f82da0004407875f0e7e087c421877d0f921fe437c814d01c613dc28685030a2e20f403f84d11702122c42c8397061107b60a9862a81c71d7c10f811312e61d7c10f8b7900ff0004407814d107a13445c080e30bf2209c5e1807e81c716a4071407f8002203c48087dd029a13445c08b470efa07340f8883703da16942d988c3090e206c42c827d1092108c212860f03ce158c2c1806308a601fc0b88151165907b626881ec83e326843fd828683cb0b5435041a594b60b2c33c4135967e14342f585e503ca0b840d081a5026a05f20f6c60b16c209dc2ae81ef151a0cba0efc9090705073640780a7015a206c5c783871161072e1e38c4a833b017450f82ce82bf074c00f40f7864e018a06dcbad0efd035e1a1842b06fd03261968920809f0e1415482888087157c307403d866a2dfa01bc2cf0a3e209201ac523059d00be25f825f177223541ac402788c6125c272813e801318640f640058d8a1072000c0090496092401780050002211c01380350bda13dc4ae88010dfa211401b8743042e025c10f879d0ec62dcc10689c314722fb4298853902fe20cc21988410ae612ec06480b100c603c40328b53177215f42bb8263063e07144b54037800200bc002884712ba1e041168acd0f3900260138043012e044c000802f000a211c40086fd0f0208b411a8237049e1e745b980b9016e034c01e829b00de0b840048a4f12e600da021c001005e0014423803512ba1d0c27b88010dfa1e041168235046e1e745d5820d138605cc2b982d100ba14e429788330ec621040ed81ab033a06840a28af6806b00bc0008005108e257401a8043086617d4000802f076a092c002884712ba200437e83490f0208b411a82370f3a2dcc4dc80b9159a1d0c2008097043e035416880b700ce002456540438bea20ac02183e107e2085c10f85730f3a272c3b140438ede17d201ac001005e0014423895d0f0208b43ce8b7314d602e41da8035007b044c04b80d6804f00bc0008781045a1e74002884712ba0d2401e8b73187a03145e280270be100f601780010f0208b43ce8005108e25742f98bc50be2))) (q (ReplayFast.packedGroup 6 0xb262d9860a85630f1c4bc42af8442144c58942a9814a0a6e405829580021c620f2c50d160e17942f5857d0b7e10dc0f24209897209f4104429388f62ccc4e4427995fe11d213bc4671291091e59f824715761a7a136c2f304f1095e1e6820482df05bc1564255846a08dc0ebcb0715621ffc45081d705b909364fb874884972ba4167400980122112118c3670da209d2117c3d30bc508662048b38842f29a41fe872884171ca428f8c42841302b4576868b06e9081e2088688840b14340f6c2250bd506d62de81b4839b025c0e3c3d313b506ae34886aa8353175c2d741a586da1c020c4c5b515ad060e43c86fe82f717ac1e4869e82bb151c5e0415b823604fe10f824e827314d416740f7897e1e82071c2c5059a14f206dc601037a2bc205ec4d1038d011e0908223079a268c52d81bd14a225bc55885eb0bce2c0c2208a4505ae165c2de80f500ee2284326893704a61b14376401190f2011c008871e808f02f400f870104422f8c02340bd80221c0a023c01f0e021c5c05e870480230014023801081af1eb43da87490f0602f62898862813f144c4704091874e1ed43a4821b0f0502365aa8b3f0eb101ee61087ac80df09f425c8498808f00243bf807b000220441a0814d106205243b08141008e1fcc25d8509045a11d412684590b5d011e023883900f60004408814d106205243b086230ada157c0c4806e808f053441881490ec205040008047102101ee0a6883102921d840a08001102216c43bf8839008f246c28487f300f620a40908761049e074c0ec86fb0f961ff411b83ff008e19243188741103a02b45398095158e18ac0a98202808f1dfc023876100f61dfc19e85b31062188c2b6806f0c0621aa03dc761043e056a023c33d0b661d8400080470c4615b42af808d106201bc1d3821f0baa1d0451685af08d60b0c03d406f9052048437d87cb0ffa093c07181d300de0ed411b8647045a0ffc353824d0e82184c1dd83cb01461024184843f0a020c8414684bf13220964554408d829a119c4b08b590cc501be21e822d081209343094047867a0e1c44f87f300521d02021c21f12e5001600881df003e036c3a281a90c3200143bd833d070e076c44f89690e49007e008801f0086085c3aa80ad0e9e1b842fc81a5046e10cc30c875d035608d4583864d0d8a027c2f285e70a1604fc53f4043803e00440ef85f9044201bc30c8004803f085c0ef833d0b66004400f86e10e961d3c02186230eae15b4090824f008e08b433c80a70e8e01cc2ea8409115e0e141c480f680870cf430c83870eba08dc11a8043113e1c8a021cb0703561d3c3a586e102262ac412781cd14fd007e0ef8011003e188c00f80430242095c5094043845a002459f8237046a038c2b6801f067a16cc2fc824f14a2074402185d50b5e042c05e83890272035c07b8091011a0de4109861309ea158c0c140f78b660ddc10c8288812308b45288043046a0cf42d9838508121814215842d01ee2c0c0488a4503e1024639580a5012103de2d9822d14a2010c2ea833d0b5e11640bd82070996159425280a3059e057436880f682f7125c1008153016a02c400589e482731f5c09ac7b90f9e07c206bc4b9097e081c23388210f861fb40f840bd8b66175419e85af017a029c04680b10426024c27a83631582266c17788b5059d02f62fc856d01c608d411b8b3f14a2042c2d985d5067a16bc22c889b017a09ec103828901ae1252085c305175e155a06bcbf30012294410584b1148a1f0c0f840bd8b66035c44d833d0baa16bc265849f10d22f9405182cf05de2b0200fc619070e0cf421388af014e08dc11a80e3113e007c089873d0e5e1cac36f86490ce608b40ed8134803f08dc11a80e314a225cc05a80b10f8e1fd45d4800b0c9218d45588ac70c5205ec5ef8203027204cc01981a28023077c00880bd0ec21dfc41481890242042c40e80ad12e620fc37d87cb0ffa038c12781d3046e02d4058864900162b1c00f8203051a18a414381531072132c4ca410b92e620fc2d9822d049a182c306855d08560b3c2d9833d0b5e13c42af846d029a134408540bd802202f43a280db03531dd452d81d303b204843b686e30ed206a43b28acf041106a63b686e30bf2081449b80f510ea06a205ec0110bf202f410b81a580de07b4370874b0e9e06943ab41ed80de1b843a787550eae02b4090804680df08dc11a80e300de04845228a5103e2094c12a811d90ae1efa037c7c10de62054056806e81c7047461540bd802207b42d980e3045a08bc05e81210f2102f605e822f844225cc528824f0f8e1fd44d7882483db00440f6420b867a16cc2ea85af17e6208428985eb076a2f920f6c1df0b6607b4071c7570416038c1d3420b8e9e1d2c3708a5b045a19e43a380730baa27c20f6c1ed0242284c1168be30f2107b611a8221067a16cc1278a5103b208b411b80430baa182c2d785450abe1164103820b016a02c400581ed10ee119424a8153060218b2105c5b30baa0cf42d784590c16151410081ed092d081e41187c50fe207c20f6c5d50b66182c2ae860d08560b3c2af833d0b5e12b4236814d02172f7429540438f221e143c481f0802300443bf876103be010c0858189874e087c1c7410b8216044c0adc3ff0e81042e40e80ad0df61f2c3fe8973049e02d4058883f03b2074c00582370c62) (q (ReplayFast.packedGroup 6 0x9a45e285f10be613dc1f282cf0a3e1812134c603100217242ee87cf0c2a161c3fa856709ee09a42fa44c38c0620042ee87cf057a0aec15b805300a201343f0856514fa181c30a87a30fea130c2608a4a8c0f0af40268053056e0aec02885dd0f9e1f842b28a7d0c0620042e486070be1159618082ff097e1592303c4f7095618162b387f48c071db411c87a28987076c261874e8bbb17743d1841d100208e43b645dd8c061e8c2ef87e10bba2ba41a08365094a09aa301c5df01461f822efc7a300021c322eec38d018f031c38645d787c20b3a1b0c3ed0be509a61da8a8a81af045413440198a0a0062025c1bd0095024604880d6858b088417e40218042300a03fc2c500fd015e1c683608093015c0244579871a15e222ac4d108a9171e1f6878a886710cc30e45b78866187a1cac433072910162198404880310cc200439388660e4a2dac4330c41113e2198622866310cc1984431886610c2217c433085d0046227801088a7114c008445188a20042226c44d0021115e22b8010825704ac0084421884200421f1c3e300210f861f0801087bf0f7c0084387870e0042225c44b00210e2e1c5801086570cac008432986520042223c447002110a621480108847108c0084427884e0042221c44300210c96192801087d70fac00843f387e600421f8c3f100210c8e19180108b63186400843ef87de0042096c12d00210fd61fa8010888b11140084449889200421f6c3ed002116ae30d80108b0f185c008438d871a00422c2c2f515a915fe28f852f059d15ee0d787e08af316ac2e585cd06c115c6203828506ed15ae0a5801e8ac31584386456789822a1218dc31b100112ce18082ff0966159612f829c8abf0dbc2cd855e8ac300043f0455f86020c1424a454396d2203229dc441087a01dc4ee417b96aa05ea041c5ff087900de203828515f100463d587150002201c1b687150f5600dc2ed808300221eac3ab8037044214ec410814d003e09c627b8912802300dc2ed87ab0e2a1d5c11080111042231c041c0051055004638a87ab0002201c00880370bb605342688b810a8620ac30f855f09ee122c0e4826f04e20cc402c82a90105157e3d580370eae156e11089128a871c543d580370a7f176c002453b806e1d5c5b787aa893708941e9849a89e30dec3078289064d00463d58011104a1d5c27887148023150c412853f029a14ec40380370eae14342ed87ab0022244c4154543806e176c47687aa83570b4c13381ab063d14fe3ba8825006e14fc3f487c10de609543d5453f8e6e14ec43c88068a771c5400087aa803312ec2f2859508e611d42f587ff0d7200641e98bea8a570f5409e4483871e120a28cc3410db1141e0e2855686b70bac167435584de2b0c1ad836686870b342d7413f864e182201bc7ab0e2a0004403803706da1d5a01bc0370f561c540ed813f030e1eac38a8001100e20a405283fb0eea08b43c88a6b06aa0d0a278c7371426010a09fc737142604fa272c3ff06f1137e1c4842c806f1c543d58001100e1dd4414823912ba2094414882b149e299c2f88bc507ca00da26ec19508f5136e1c48af286c328c41b042a7854e09645948376899b061c29d44cb87ee0f9453044c984ee107220ac41501d610f2263c38906f5126e4c085e8891b123444a4277891a126a00fc277003d06260c4801e80f7123403d404f891a013a262c92b003d130e46d801e836f06dc00f44ab8986007a254c8d7003d129e262801e894b2bac00f44a38fde007a250c751003d127e251801e893b23f400f44838c22007a240c4a9003d11e648f801e839312340e4447193ae007a236c8bd003d11ae434801e88cf2a0c00f4461940e007a21bc9b5003d10d6496801e885b232400f4285850a007a215c561003d10962ad801e883b16c400f44078b6a007a1ffc4cb003d0e9e263801e871f133400f43838992007a1bfc48d13bd0de6252801e86ef129c00f432f8942007a193c55f003d0b76235801e859b119c00f428b891a0a2a154c48d0ad50a26246828885370ef41a54295823e30fa125c91b003211ca086c0a9021a02c20d7c001189104262e082cc81b70c5c5178c2508220f2c21f811902122c1406d857a803f1ebc14d82dd003e20e43d78779055231040d788230c2e0a520d7c7af035e048438c41af85ba007c41c82a914d606bc3d7824b0a7214bc41a8b67049d092e00f883905ba0aa45358327059e028c19f8a6b1882173c0fc824b125e12043f1853d08da09d430a8893071216da154c2dd003e20e42e783e507ee0b3c19385f101460aa2193c9c305b90aa600f883903f20fb441187af07f61cec08d81af0ef205243ad8973106a185414ac239107506be00f88390f5e0a540d783fb064e1cea0d7c29505ba007c41c87af14d60cbc39d82a9035e0d561a086d0835f0b7400f8839052a0cbc39d8a6b0b9e06bc3d782a906870304022432f852a1ebc193c21f06da1d6a00fc7af05361ebc2ed87790e3208e441d836d003d09561118254861b0f142f542ef85be1102174c61511950b763d78779045a1e5214ac80b052a1eba0d7c8390e760fec2938c33035e0b3a16ac5bf0772178a166c21b0fd506be05281af10f10b2e054810501610ac61e9821d134509a61e38097016e02c44568a25087a0ac414b80710152003416982690d1a1abc3238241083d) (ReplayFast.packedGroup 6 0x9c639982710caa1d4c38887a70a86087c4b442718caa072440987a70c6a0b2429481390be107263d381c904661e320e4c271059212a426785f9072a05345c0848b03920b9c3638a6c89530e5416482710bf20534268848b17022cc40e4427185921e9c32a87530a5220441108270872b0e54388413f884604fa1cac2c9095219541ca881303be1e9a1cac2c9095220440a6801f09ee1e9c3138912859319543a982c90bb61e9c1ca863510250e565b7880885931e9c16488110412195c2e48a67027e17c41d4863e84131e9c32985f90e220b2432a81df12ba13240908209061e110421f83b5081217bc2c1860e8413203c38884c902420b2440484b1072a08243e984d508b6164c2c884f70a8a246c24b814102a205c401280b504021dc2264c6530bf21c4432a81df12ba0b242b6862e872b194c38882090fa60b2432a875303a2079c3d381df072a093c081812102260ca421485c708a50e5610a821f0c6e1e32104c2090f4d086e10d886284130824402828d0512203c40484b108b60b242b686550e22132440886450cee0ed41ca862f0be2048427b8b3d08810e56388856d0be218bc31f839502420ea457780b48cef173c607895c89931d4c2ed8b6f000a204a1c0c08701160e02104c7710992203c3b882090e21197e0a2826108ed15e6258845b0442144c23985e516aa16fc2bd42c9901e202432f878d0ee20b24264c81304721e9a164c80d097619543a985090af21e9c40685d50caa1d4c0ed815b0aee1ccc264820f0a8a2eac07f82c9085d15e640685d50ee212ec32a87530a12150c2be85770a8a12ec32a87530a121bbc307860b0bba102420e880508b6246c12585470e2211cc0a180ad05a615e41b84467842a0bf20a7c14f08cd19ce0f589208cc7109c1bd46558caa1e3432fc771045a1e9a1d5c407050a0eaa32dc09301a5196605680b089931754306820d0992183a32bc64d102519564db86530baa083a329c8130f4e193611c87708c931ccc12a87708c8f08d42634645902217cc40885cd0bee18fe2978c1a8c5f203448585f10be62f1428f862e8c63161c318463b8a26246a31bcb5b0e65130e26a84c28bbb16cc2ee463583be1c42318c5c70be518be1f08a6c8c5b29ac36388f90801189e11084790ea5188e19f83df109915ce46f88d10ae504fe20e813e8c43011436b80e6833b04e40ce4269880e0cf4134461f84ce1a4418141e5958a00aa0c4cbe5031105ee110824f01d614342bb81e5038a075a094c545065d01b60368128809b01340bd4019809a006206dc04d01b50956026825481af013406b41e5809a0792123c04d048d13e602684f88c3b013450a41d7809a075a013c04d004d057e026815e83e301340f8461b809a2f7a30cc04d10bd078e02681e28c2f013458541ad809a06b2308c04d10b90c2602683088c0f013454e4605809a2bc2301c04d154506ee02681ba848b01341224125809a04922efc04d14e91676026885a8af7013458a4579809a2a822b5c04d15b1159e0268a08825301340944565809a285a2b0c04d14b1131e02688a08913013435042c1809a0b02236c04d0c4d118e026862e886b013434e4421809a1a921bec04d0c690c6e026864880ab013402a4305809a191a181c04d0d3d0c06026863085ff013423142bd809a25fa15dc04d126d0ade026887a83ff2ddc3d9413992ba04e42e781af0f0608fc3b34139827225742e7878d04661e9a09cc5cb0b9a21642d4814d02721222037c59d03fe01ba07cc70100021d22063c41f00af013436186c10d2a1a7413f815c80a70a141c582ac809b01342ef87e0809b031c026405187122f94203828508da0eac135404d81f2180c40085b10fea1fe415e82bb056e014c028804d060a0bfc02b8a7d06fa15d455284f70636053445b87ce80af015c3fe830505fe141425d857481f303e418084270c062002180c3030602108218dc14d060a0c0417f8aa5053a25f42ba40f981f210d4259831b098e0b3a18dc0f900ae2ecc18d455f829a2e02263c33f07be25d2259c32507d6113221ac30306020e1c210c7e50e1a0dd4056876c81f3015c3fe87f501f210d43f28421060a0bfc2ba84f70a1a1d3c2af856a886b1fb402b87fd0fea1414542842186fa1fb425d87f886fb0df425a87f886fb0df43e784c10ff10df60a6843481f3015c3fe8303060a03e45be880084d30a14263408188a2020422640f98b660e1c19e860d0ba2174c16783eb12e9015e3fc87a3018e15942b387f5147a015c1f686050af620042d98427154d015e06387a30aca03e421388010af6031c2b280f90842159c51e87f50ac209a419e8af304b2015c3e784b906f9015e02b85790a3e17ba1bec30105fe0a7207cc0c70ace28f43fa85610aca09a4228844d01020ca4144837d01f212cc472812e8967031c2b387f5147a158422683290f9e09a43d182bd05760adc0298051009a1f842598a7d0af62b4a2b0c7a3018e15941c385608c0b031c2ebc3f10bad159e06385650ace20042e485b30b0e1776213860c8acf1e8c063856500261f8419e83ed070e25d2063c0c70f4515963fc8269057a0aec15b805300a201342b287e10ace12b425c84b509621f3c3fa88d914f9159e3f2855f04d11596180830315ea1f922afc3030602157a261c3290b2509a63fc8603100217242ee87cf0986))))) (q (q (q (ReplayFast.packedGroup 6 0x3641d183be89e7116c0118a01092a070c4fe855702161b3420784348137145428084bf04be2a2404d439582560e52271c1dd122d01de2a6827f0d321a5427188ff0aee01dc121837c89c713f428789e715ce0c0a0cec50f0ae9030e2e58b8a808b04e41fd8a1f00ba02940ce8045018621621c9c36707260da20cec3fb125e06721c9c33d07250b762d482dd0be22f1429e400f801e1d22217c11512bd03fe07f842e89c316fc1dc85e68673141425d8b12801f003c3b083390e89124e03b861c867308e419c447d867a0e1c1b143398a321d8a168c38d0c4508ae27184e081f3048c115400f81f21d4c2ac800f0eba1d1430a82390ec5003e3a985550e8e173c00782d10bea1b1c19c42d18e0215641da83e507da0fdc2f68121173a257c492874c801f1d4c2ac84f30bda159c2b6853d05e2124c2b787010e8a1d7c3ac82350ada1d4c27985670a7a0b442ac85ed08fa13dc25d86e1047208dc3b1858712320c6c1be86410d1e1b542b98aa9092229fc2bb8249001d15ce1338017001a02da2b7c1130e01159e279855513861d1a279c5550e8e1b843a587450b9e22243918a6b07ca0fdc5ce84d707da046c11a85590ada16d41da820d09e61104429843d063a277420489bd0ea915662aa87470b9e17c42aa87470b9e15645e289c3173915662aa87470b9e2b822aac22d0e891466002870089b309044fe447f836a178c288842088fb11f43a2870108fe1d1c47b85cf0bea0a3426c8755015a14643b18a670b0e1d2429e839302420bc420183688a331d1411c874889b311f43a3847f0b9e17d4146833d014608c223fc47f068224c2249cb87014a1c8a23fc85908fa1b1c3a3447d8e8a08b43a4412989ee11fc23e81290ae912462398aa908b61562247c5bd0b7e0c0a219c577086615d221bc305128d10ce03b859c87f30e1c57943e78b6210da1c8c4950932070c0ab433f89a2169c19f8b9f0a3221621bcc259170d0dbe1f6838d17e106a616e81a886d7096445f43398a46271a055c27d172a0dcc58d843501562cda196c3ed07f10126196804881fb03f41d942e1870e0622007c3bb001e10f201ac53500690b7e35b8a37052b10d459b4229870e0cf42d98662840f134c1aa41fd83b2074c18041c988a61144194839083630e341948456823308e439440db86521622068c4110472036c06887b516fa046438341a383061c4208cc411015a0a5408c8374824b27243da4119882207f4120824314060dbc24784930361034608c80db0482090c11c87b508222fdc1b58bfd01a22df208cc12503460a3406d823908220dac2fc86e70f3e1ed42db87290e0e0e4c056820703920dc408c80a506662c3a0d1c23901b610445be87b4824b17e406d8433024a08e43d84125984a08fc11c878304721ca42088afb01b608e43da8103076a0f144cc82708233090412182390822272421e8075087213640928311015a2e9c26340d18b7610441e6887516be04644e4843901a213641888c23098d01d603a843c81b70f9c20880ad06ea09ec0fe820302a212441b88597157e15141bc84ad0482090c5fb829500aa1b4c33885610cfe280c19c859b06d62ff42ed823f0472056434181330aaa309406d8b0505be0b842b38229034616722aac4ad0aaa136423a83a707fe20b2248c41107ce02b40fe837106ea080c2cb8493157d07f62cf81fd06e106c60d8820286df10442cd849106dd06c60d88c14892316542488abe87cf08e438343d18a5217d2035c06900d610fa03ac075087101ce208807280db02c403680b285b70af4590831a84eb134c46041ab814625d41b3838d04e9002e3db81ab0b8e002c2ed85b707a2204c3c083ef045a0b6c3ce41ab80160f4440987430ade0db43b140438a2617aa005c8470ae60f4440983ed0e421edc3c0800b0206044c3a189990c35002e42385c70ae6293c1e8881307da1edc3c0822d0f3a238c0058833029a28e443c876300861d0a005c84707a2204c2b983ed0e421e042e387b7108a0f9c40f8a4f045a1e7453584f7015a12ec0588093016a1f8c0fc8b4900161d8c0a081db13de11ec14b81aa87cf0f4440983e7029a229a1f3c3d11026211c42285c7106615cc1f68a4f070e12ec4ae818915e6116c1f345738e42171c42383d110261edc09085b512b61e74471820d0ae629ac1da859111be11040fc84f3061e05a40b3858c8ae70f44409851f0d8e15ca308c14d04de0b3424345c78f021edc2e3822d0f3a310442382db87a2204c16d8743014a1f8c1a080c10c410b6e3c087210f6e1f3437e8113044615bc12a824f046e08d43b1861105b61f8a2e3c7b70f0216442e3861b845a1e722e3c3d110261c843f187630b8e211c4718bc911be0fb42f887430242147c02188408b8f0f4440987810e421f3437e81f10ade0fbc3a1459187a225da2b7c7810e42087c089824f046e08d40ec86fd06fa1f3459f8ab10c361fdc54c43d18e4200043db42a1897614145a9429d84fa116c12f83a5135225ec24a895705420a7407981c3121e15bc08542b589aa0ca415a43bf8a2a14042c8434d897e097c2398bb908f62aa42cd845f002a0d4431983bf07a2108204dc35106b20cdc04d834d0b23050c30c4583886a3012264c3ed0bdd12a611182210e662d3c3a941ab88f606ac2be42c989722dea138c2c911f209c21cac12d00c5) (q (ReplayFast.packedGroup 6 0x20b4449891b12ce16cc28a881903a614ea041c2a503ea1ec442081bb0ef6000440680450e7a044c4e180830b4e16cc40c80ad07620a6417d43b1854a1ec43bd88410b66206405680450e7a044c0a68301880607e217dc53d0162024c36840838b9e083413b808307620cf452e848d11250a9652987b083eb0bec3d841bb8b92161c1b0880d00021c6a022c71b0f8e1bdc3d88001101a02943bd8045037620fc0f8840e837730b40fa87b0808b1c6c000880d07de06ec41f836f008a07d61168796808b02943f18a6b008a0d0411841bb8e36000440680a50fc621e4007853f029a088442089a7122505fe07a8294819f0a9400740bb82fe003a03ac337081a171415c86010aa228d420a81bb144a0d4457e8075087a0c04347865d002e033c31581f501750c7e37f80ad0e69078618f80ff86fa1ab2041c20f041a09dc1d880ff0c2501de22d854d12da0554041827f00ee1a6434a867d09f215d42bb831d03c10e8e248846512ba17c42f985d70e0e270c1d187048923161c390846598921c1a21cc38308e1067e13189ab033d104e051840f8fc6003a1d1c22d0e050e864ff800e873f14b40074391871a0fb45c4434387da17d219dc41d0b920d0a196c0ad163e30a2192cb01001d053e0a7800e85f3000438b42bf8e26000440242a5827222a20a5c14b001d068e0a081a2853b14342bb428f89822692119c41318110826110824f046e06b20e2c221061a145c28184e1061104f611084e1046a181c1e4813c83830fb457985b3084e161c44082a5089906ee5d880750635066609c84aa832f02643014157879e180a09dc4910aed048e03a8bb11139014e194838300a5023622d825f04c6177a035c4f704b22b6a010c45b00d600844bd84bf049e02340a181930cde0e8a046c4bf049e0744035808d0276116c13e84950036246c31d88bf09ee09640ab8123032d055e03584bf011a04ec00d815701460fb45c341978a8a163c192877f05f213220abc4bf08b6008c4b9883f0a2623840a18578827712fc22d80230036061c3de813b1026055c2c385b1102220342a1817a82af11bc104413b803611bc25788c7101a20442d58208811b116c01181af053901ae0358bff049d01ae00d828d049e076c035808d1032201409d881f118e08cc40e878f0b56173c1b0413b8036061c2d8813b06c2001440e413b8baa17243c7881d0a26086a046c1db00360a341448187011a16cc213810f101a077c2d885c90bb9043e1c38880811b076c03c800b00360a3446382330ee21d94144877b070e043c04681238b561dfa087c5a30d6a226c0498a26811b0cf41c3846f065a1dfa03cc239001501ae38187110e2601ac38d8239067a1c842d984270b6213c2035c711070e1c4a026c5010a2a10d2010c4bf0cbd006e03c81d3009a046c25f819904c209741288c2708b601ac00d823d046e03d421f828f14021254010891b0a0210d436685068043050c010406b897e116c10082bf00d5006e22d84bf00460664128826100f2074c0ec830104ba131c280801b123501e60ad804c80d70a3c24a404d897e013422d81c0809b066412e825f04a2116c25f802300d6125424b828f0522013433581230882080408783db0d7a118c280891b0286055c09d8195032e01e4046831a8277048c127823703b20c6a087c51304422384303814302ad013625f819908b601ac24a828f092e0134130825d04be0944011810f037619c40e285a1027618a2100c201088107161cf833a837712fc22d80230332094412f825d009a01ac24a828f021e125c13083910b420e7c325410f8d62071421a85bd0b860f6c2208439021e06ec387439f873e0e6c21c439182762b1c0ab41c587420e7421c4083881a2b9a035cc270332094412e808304be01ac1c8812103890e460cc8c27057f12fc23282bf08b6008c279866d081e042c2ff85fb047210f421f839b051e1684500813b0721103e25f845b081e023421e843f073a0e6c14785a102762802279c6cf0aca155a232cb85063208061cc843e8247043c091831a83370df4387406b984e12fc0cc825104ba020c12f845b0046066c2808c27097e116c011819904a2097c12e80830336154c02682611236050c035802304a218a2035c0230cd61b04100841f063601ac0ec812306322d0403c4201821e023611b8391051e03d421f4083830e11bc2898b6f04420b540468582809b066412e825108b612fc011827d12f612544cb81c30106144c3038221123601340a1866d0721020e25f8c2708b6008c0cc825104be097413e8495132e25ec0e180830a02246c0a182610402104c31481c306362e141ed83bf8c561aea100c27d06ea08040104083886a118c21086cd0d7a06ec2ab83db010506560ca818f12350e8e13e8495038600820cdc43508c61b3435e855707b62e1430b419988b612fc011847708e605140a1819b033218a41d14351876e0d420e2c703047207121d1c123021e008c0e0831a838b1c6c38f87110e421bfc30a87a4838307140e0419988b612fc23984770332064c127419b8a2613dc61387c70f96066c1da82e914d6002c1198784833712fc22d825108ee05040cd8a890e5621e43de419b897e2e14280845b0046309c08d821f088210f40cd825308ca28040e180f50bfe042a0cdc5150a02116c25f802309e60a3c23b81450336) (ReplayFast.packedGroup 6 0xe44251813d0b61066602a83a703320b3418e814b13d50c76326800b07d20c720ccc80f0fa61934005841d00aa0e9c0cc8045062e130423081db029611e400e801e83330154326800b072204ec30a819884e7193400585d507ad015640782730c9a002c09d8055008a19341f7800a80ab09cc02a831d8c9a002c09dc1df0e2101563888273101214240ed84bb0c9a002c37782710b0e04844f78771062e0c741898237046a0c1402a868d0da615cc09d435d81760832139c71104e60d721f7c61504e10fa62c3827086bb20441eb864d0016172444c840e84e70fa41eb85db04e2113c326800b0baa08341f78bab04e60d721f7c0450f7a1bbc324427387e609ca1f4c2710c9a002c2d8804707c3128400243d78f1a08b43b842d18b62002a03fc2d1071a09bc2678927059e01fc2d683e0876f0e2419e838304d20a142168409014e10fc05a830f136508a6194822907ae1632190c427001501d61db807481d303a400240ff81fe0c821f3c3e900090f861f5893287bb21e400243db89961ed21dfc5ab077e0f8456e43d79566002a1dfc3bf059e14bc2d585d70bed0efe2d5851f15bd0e7622e850108e90e6e1f083f113e90c7e26487a086330afc3d4413d8ee2204437787bd02790ba63b3877100261dea052c0a500090b6618c84d8813f2ac459f85130086027c2f283d5028a165430f847285a708dc1278ab10a5606b204dc09b069908a619483e6827f04fc00541e593f20fc41f08a69049a17c20ebc235046e075a0e0cb49056d04a615b80b2815f0fbc002400f8922003a00ec259140a04a2002c729000a1d0c11c8724800b146405787390e52007402187410b92001427b850917a21cf2002c4f90e661ca405787390a32007439f81c10086001400d872d08b612c4395847508e6051412c81e5139a135c16982b90e6a0e2411442d382421bfa15cc441087a0b4c205861e845313e4399833d0b660d9404986ff0242267a0f2c73f015e1ce4002845b09621ca40e0847304b213e4399851900361cb426d87250e7e07043948519015e1ce4002801b08b612c423a814508e6007427c86ff063e048405a844105a601c40f241c1803a146405787390e5213e402187410b9218c2021c221008500761da801d038208a428c873f015e1ce4002845b096213e439586df08ea11cc125814305b20efc1eb42298a321cfc0578739000a116c258872909f21cac00d847508e6051416c82670c3e1a4435d83db04422cfa0e0c519015e1ce428482e90e79007600e873d07361d0427c8733015e1ce439480050e7e14641da82b9067a070400d8bf50e590706114838703820a221cdc729000a1cfc28c84f90e561b7c03c401d873a0e5c1da85190e520ba400e89290e81007630a801c85d31464057873909ee144c174874085730e6c00280af0e72116c39f839905720ed428c84b109f21b7c39a8b1b07ba0ee43a0846b09ee1424174873c88d711d42398145028618921eec39d05720e5c1da85190e7e02bc39c800508b612c439484f90e561b7c235873d0a12246c03c814507ba1aec5f5847288d7146405787390e5216c400e87410442231200ec8cb0a3e00720bdc2d9091104661be86c8815f23d427c80a30e6501e625a806183b605ea01fc4f506e5001628c8729007e1c9408c86ff07fe13e439980a303f205840a6846b0e7201843a0800516de1d0a030c4f90e6601845338078807f13e439987290e7a146405787270a361d042e780a303f20504256814d0e4a0d0439c8119007d146e0ed84f90e561b7c256817a8a3313e4209873289bf0cf426f44ad89f21ccc39f84ad0976130439c86110e59143e0a08bc68233107408c874289fb015452344f98e52000437f44c382fa130a27ac0f3052913ce1138685084110062698585137210021d0c51b05821b2a007c1bb0be2172c2e683a1059e05f400744f181e6107a265c71f00022042264c70b00021f4a1a1c5f3178a030c1f089f485f31d9c3b880010e05061e0c38808811b0994046409984ca02644a742dd86860b3a0c3c2f90f59038e0c380e28263061c16e400f8262003a257cb4f001d09ce139800e895730c400744a78ce6003a250c8f3001d12464f6800e83bf061c0ef44798942003a22ac4a7001d02f605e800e800b061c0024091830e02420b6c16d001d100e22a800e876326ec00740318062003a1c8c479001d0db64b1800e86c7061c5b5435d8d66003a01dc03b001d06060c0800e8687149c007433b8a4a003a170c1870a810a660c3853c8083010400741f58a72003a0d9c1b3001d06e60dc800e83d7148400741e98a66003a0ddc531001d06de29b800e831b07a4007417d83d6003a0a4c149001d020e0c6821b02f901163d8877b0e3600044068045107e0a640dd40458f6207d42e7871b0106011439e8001022620343bd81b707da0d0c17088190cb2024c17dc341054b0fb40fc83630da205341c841b7854a1c6c0fa8001101a020c2da841d06da06dc1a084a50996028c5f48a6a836f0cec0a681b706ba07e2152c1f50e36000440685cf188217c44e184ca8107020c38d429986da0012041c7b1010620fc000880d01461f8c3bd8005037708e44204083854a21040fa87b1008a1cf40898001101a20f40dd85cf0f8e1bdc106808314d60ed426584d7030213d400780a3043e07e40a0814d0682))) (q (ReplayFast.packedGroup 6 0x8d41258413002e08a40af883109a6028c1aa8585040e03341d783a904260f64005415f8242057c0ad83dc82bf00040ec81fd0d2204040a18145057a057c05a41019236040445f4229829a0d042d7848d0419005e09080010b4e094440e80ad05ca05040a680a31062246c45f80b10a02096400b890304510b96090830080670c440194007800e133216ec3070f350a8e4c1850505ed09d63ed8045105e12f43ee4271864a0b3a124c31d06a108f63cd822d0f69081e103827508d2273211dc0c1041d08ae2f882e50bed0176535822b00b9063e11885f48173063c26e405d8b9e01745ec8ae305b90136151804d181e01ce0608b72809b08e403982a3029e1dac60787770dc61da43818b73022602e4209821f0052093c02281d9077e2c6402681410322196c0fc404d847a08ec18d804d16ee12fc1ce847b04ba185a039c2a300e609c40a782f505fe303c1248b730182056c20942ff96ee12c422d8023047a08ec11c8c0f16e61da43818121049e030458c80a3081e07e40ec81410636013448d42f584721dda039c271029e1194146812114a208e44a28c0f16e6096c20987730822223c21f830b076a17cc2fa83e90afe15b403980c484e30dbc0a7407382b601cc0e9823d01fd096e1c48189075609a2115c1bb07d107b61c483b706d60d92079c0a501e5040628a857281e70e34057887e800f0efc00380ed05461ed2076c00709ee0ed44e44031800200c2003c427000d01be11085ea800f001c19482d10861001e17a80070a3a0b3c21180ed084e001c1cf82d109ee0ed41df8397075a0f8c09f82e103da1bec3e587df0efe20744b28335136209f400b8b1b04b60bfc4d482c901e601bc115829481db0bd4003851d059e0b441ef8270800f109c17a80ed0202001c40487d905a20b8440b8429074a10241a140ed85a2108c17a839101da0c7408083ee87230efc00382f508aa07ac211844f05a2040421382e10faa0ed43e9896509ee0e44230888312811186049829e88ab108c003844f05a20bd4080842705c21f543e983b512ca024c27b82cf027e0a7c48d444f800e0b44227825f04e1113e27b83b5157a09c21c8c7df1062204425f825f15790b8619082510721001e1ef82f5000e07ac167403f8b2e16f42df803e800f02bc1df84f7076a001c0f68830800f02bc1df82f505c2135c27684e9000e08941da84f70bd500fe13e825d007e2c6a003c2d1084613dc1df856d0df61f2c3ef83ef0512116c087881d12f60b2448d81330386155c0a28006821f0c84128810e88530b441f7442385ea108c5cc84ed138210a2218c343066e0fea214c79909ee0ed41df884308462f843d982210b8217a2211c3df0846203a213c4e90b020bd427b83b5077e0b3c1ef83e304e20f6c2138707012e2d5a213c4f7076a22ca092c46500020492211c71d00021eca20ec14f02490fbe16f835082030ae413982ce81fb040407e4037871200da134c4df07de09a2172c3f715c6302a019c515079600cc12e82e480fb01f4198440b8636131c0268aa8880b12ec32144018f5a097c3d98505097e1b9c150819f153611ec23980150c050e0e18e84e4804f0cf41c382510642009c36d40db8706036a1fec3df11710ec62528730806f0cf426f8269006e040457483b087df04041d8437b86f61ea213dc3ef04f50cae2a28342850b0ed44fc4085805a0cac01d8084808301040dc41cd844a073213dc3e713e9057613d8285179a1ea2055c27d02ba02aa1fdc1e713c50c9e2a2831d08b60b22097c32700c503ee19481b109aa113407d807903ce262c13540cd819a1012070c0cd025d0016070800481cb039400240e781ce0012095c12b000904b6096800487eb0fd400243f387e600121f1c3e3000900ee01d800481bf037c00243f187f60012050c0a100090106020800487df0ff400240c5818a001205fc0bf00090306060800487d317e42da43d78bf216da1d8c5f908610aa62fc82a8872b17e42b4400b8c26002a1c8c60900150db6306800a86a3182c00543438c1e002a19bc42900150c9e2b1800a864b1574005431d864e002a17ec61500150b7e20e800a8573174c00542738ba2002a128c5b30015092e2ea800a804f0e2444540038006009a114c251057108561c1822882f328fc16f406d943201b2041c08302f107de22d824a83df04e41a1419f879e067a0efc2510c3d075e19b835083570d040d5400996ee00220d7c4d10abd02f60be80bc819307bc0644199899e30320a7c1af0061052e01887a6827b1ed409dc3bf0089023e1ca8004811718ac0fe40798846002a02ec3f7095501562c3800a80631dc40fb8031102201e402a8711008e022c25780048063193400582710c2a011402a85d500f20174018814b076200141da811b12be10043e9405d8c9a002c1388615008a175403c805503b6056c002805d011e2eac536408f8a4618b2018c32500ba00c2045c64d03be002a03cc80f01160154326800b0f7a1bbc13885b10b0e011440884a900f212bc00281d70ee1022e13980550c9a002c04782cd083a16bc045836c811f1934005805504e604f409d82cd083a16bc0478b72827b066402a878d027a01140a7881108aa0854326800b04e2161c17e8710829f04f4022878d00aa066425485c10bca042427b814e827b09c40cc8055059a193400583270872) (q (ReplayFast.packedGroup 6 0x2bc05280eb008a0b4407687df071a0a0c26a832906d20c9407d858881db00a4017804b00c2032405780a508fa03ac02282d1103a0c9c0fc816702d20bac0d540eb814a142425d80e183f205041bc847a8193104c0174061809600640348029005e0d242098513044201840898973008a0b4401380c9051a0e3406e84b10cde027a06ec32905a20c7406d83fb000e0cdc22640c9808a0b440898221050e093c0e881d303b208dc5288b3f0bca0b4c08585b90b2a1ee406e82c900a9018601780f3005e0064014804b082602bc052847d0442144c1a482870bca16642dc8a8700c20b4404184b10706058c02a40838442144c2f285bf00862cfc337817b055d01860148513008a09d4337806080d31c0c38f8029009600bc00c80690192020a04fc221013d032611085130dba1c242f582730bca0b4c1e085bd022e041c323408386921c2436e8061008a0b4405780a50106021619481b1050604ac19283fa81070884289870b097e068c470406189760182034c1a5005d015609f82df063a0ffc262835a80970064004c0090e3900fe052840e805f00640a58001005200fc13b802f0092132402583210716000413b82210a261b74384870300aa011416883290ca2113202ac2210a26000425d825512e608d411b812713dd012e00c8029029600fc01782bf000209dc02482210a261b743848703033e08d41238b5515760824160869502fe03ac33a8af5035a078c14080690c7606840a18082809312fc12f82ae807f0064014814b0002012416880450e3a000436e870904ee1c0c12a803e8093052c00086dd0e1209dc381802f007e088c1e98255174217ac02284c909ee130a01fc00104ee1c243818149007e0114116817d0e0a018c096803b009206e426484f7017d00fe00082770e1215b428282a3017e1c142648063025a0634042402f80021c72016c22507a617aa00cc70701da00a43b3802f025e00b402a82d10f6a0064022402d805a25741b0802e805b04bc01787670e0e03b401487b500321ec4013816f071a1354194803f0362113419b80e1005a08a4064403f81da0fac1ef82e48033089428987b30f3e12ec00c8339126a09cc2f582590b3216fc2de893f091e0ed41fc8435028619b43d486a9007e057c0258158825f05e402a812e82f300bc0578bbd025d05be3d480ad0f661e8414383270686102419b807906ea079c13e81ea825f03b4054c0910103092c11d402f82961c1c0768029015204bc3da805500521c1c04b876701da0b2c1df895d005e1e840b787a9015a0cd43448965016210240bc83b50206135c2f7808108a505be4ae825106420db2097c0970a26126a054c02901da1c1c3d98767029600bc3cf86e7025e015416887b5008a144c25d819f0122061c1da83bd032e0964132834f01521ea40568689042201b414a854b171902a63d984bb0f420c841c58207002205bc081815d016202dc22d815501520702103c32104a2092c1878575039315140054187833e144c55e8279036a178c13281430b7e1862097c2b5005203b43838767029600bc3d087b50a26081c3d481870f62135419482a105e60724095812d025e0fea179c0ed07c60fcc172c00713ea0c942c441878a2615b410d86890f0610240c342a188121a22103c2a104361e0a017c7b30dce055c3da895d00aa00bc04b820682af097c25f851315360c5455e8473028a055a15ac95d040d0a86190825104960db20f5c2df07fe0c7426282eb13e903b607681e98f6a01540f240ed8826052c1f083d3005203b416882a1008903b60a583e107a600a415a87b105c21e8419484c301da07ac0f4870713ea025c03c8965089a0e2c3d442e187a6097c383809706b10ad60a583e107a600a4150c707053b025c14e419789761414150819708e502fe12f84bf157a2a6c1e780be8533257402a836085070e341fe82cf04d60fac1b4427387aa0a0a07ec24b05b902061918298804f0c84013833d070e12cc13982cf05720f7c07e845101020382139c273064a0b82152c0b106a6029c483429d8a0a2d5a10ec21d0f0509de1d1871e847308e42f5420787ea17ca05fc25f097e2eec23d84731552005422f846d0cca051a031c207017e018a11ccb0d0bc606d413185bf0b8213ca114c0fb0569084e056827d0a0e2bb20fac4eb09d211c2020c1f50081083e2e68b96805300a43d641238b760ee42068122830f092c1a1820d06da09dc16f40d780da03ac0584039955a00e206ac4b50a9a0a72033ca1b01ad001601d8004807316ec1e98097139213ec28582cb05360d4c54f84210222198405b803900ce03520afc0ad0405039e1ba8aed08120caa014c18702be039c10f8717022625cc073871702260bd4014815f043e1f0c37a882d0eee08b43c9820f05a620c2107c2fd188100a601483ed1062057c07387170226087c3e186f505a61dda014c15f01ce1c5c0238831009a25741f283f7059e00a417e8aaa805300a441640e7830e1c5c5ba815f0682039c418804d12ba0fc42fa85f306ce0bc415282fd053220b42778467041a1e4a073c7170eee061c5ba815f0f861bd40f8822d015e1e4c1b381ab01820bcc07340058182001205fc24b017d081e125835c82bf104c0c3400f85fa003a05fc0bf041d048e20a8122819b045421e40178fbe1f2c37d871f09961dfc16e8239046e) (ReplayFast.packedGroup 6 0x10fc10080f5098d002e00d82df097e087c08d896703a60764019866f15921bec38f82dd0efe092c11b800b081210f421f83bb0612102c1ce8261007d011e3ef80470e15010e0228017003200240148027000a087c08d895d05fa012400d80430dd61324385824f09ee0d240c985ef02020ed434881be8093012c0224043803613241a48048802f0064013800512e20a3400c80090052009c002821f0236011402180550a2a144c28086fb0f961c7c2658017063a028c028881d010225a41dd81d303b2277430e843e80ab0a3410f811b00aa052c037831d0146014404183cd0df61c7c40e896903b21dfc11b80ad14e607f405a8095162d020e10f8b7901030b7c08d843d081203f4005406f80aa0a340378017851a005a02ac349000202041ed4043808a1354146821f0236257417e80430296012c024824f09ee074410785ef0b160fdc138404b85fa257402a4049843e046c22d84b11236093c0a2819103a6076402483b50796008c23985ef04ce0964297851f0d1a0274182809301de034a024c4b108b6087c08d891b028605140c880d9004619bc077808a80870bf44ae821f023600041e387090dba093c22081d1061e01542c984b109ee021201fc143052e0af405a402f8146052a013c0050052009c0178043007e142425d804902960fc405280e08093009c021803f0e0e00bc00280190052012416f876709761424271804b00cb050404d4063856e0b6a025c4bb0a121e7c5a6895508ea02643d0845908be0e3c0ae8377065e05442a28203171a0af2024c4bb0a121c1c3cf86e708b611d44ab8143028a138c3b381550ad6012458f8639063600ac5484049821a04a2021c029005e009c002801900860114010850900920fc4052804b03f227bc0a0816902c20c5c48d83410ed60b7c032404b8692076c2848237184e101448c857d0626012c052829f169a28a454380828097116c0fb8235004610dc2394049808601140ed85090296000438486dd0e0608dc4f78317099210142a2804905be02840fc814102c211d42408459093d01265b2854f02822194512404392ba0bf42f98bc50be20f9c61b402f804e257400287b3009615b438e800102960fc405285f50efa038c1a08367046209ac277820d1091009e00280190052018c0138045005e010c3bf82dd0182239a021c5130122010c14682f906920124037c4b10442144c31d85e500de05142df85bd0792077c1574049814a0c7402887030242088410d824f03a6076437187730bca0aec2cb823280870124052876b009212fc02182af076a09641c940498296012426440918442144c186814b014a024404f80a9130e0ed403740a98442144c2708ba516aa17942cc859712720c24129811d0e11014619e8389087201441b2409f8e161bac09a40918442144c25f88e10bca05042cc8183127219bc0f8402f81520012013c02900c6001400c85090976009c048871f0996119c052879b03f205041a08b65005d024625d81db0a1215b4048822111c203b40a0812103050246110814b14b6020638486dd038a0be2013c063005212ec00c80050a121ed404080a50122092c0fc81410682009a040c79f0dce00a425d814b078a061a031c00500521ecc42185130442218c0408798802b00243d94005800a018c00a8149114e0be204ec92f059d005600a801907c208d42098089829600041e38149112e069c36e81f9012625941a5823703350056002801500c7003c022401580c60052032c2a706cd018e3d98029097600643cf87070ece0f8408a83c712a2025c5398a0f059630e4066834b0f4202c43d48333018e10240ae80a704a20e12006c2631579001600680050077000400ac4130295001638f800d003200a404484130e3a052c00284f709fe14440a4804502fa2e0c00a80650e0a06e401d806280cb0f14544811b0446259c22084e1092500561e28a8904be2f5c4df894d03ae088c00a809d0605001638e814b078a1c240cf80bf17060b542f581b50e0a088c031800500ca040c30e84408113003400c80290dba1c2404481490306095438140898dba1c24282814b078a067c16a81b501f210d43818237046a0c6a006c7b50e0e104c00c814b01120f8408a8097078a02dc31e800d176d026e05081f881130f14014829d0a0a1ecc25d879f0471021610f811b12ce074c0ec809b157a098c44b844101ea03fa041c23509f901a62f88ae30fcd01862f985f107ce0932025c95d009617cc2f883e7123a011202ac2df0491012e17e883c804f009c23a403f92ba1ec451d85f3041617c2017c24b05be0d240d4802705862c2423b402788b2116c16f85ae800b018c0508004804b03a404480e4804300a425d8044803300bc14c80250efe00fc034802f0052006402582230226009420980ed05a2009c1a48021051a0e3406e84b10ed2027a010c2d10a26044c1118287049e086c0e881d303b229442f282bb0b72165c07a80f100aa0dc401087d4807f0094025802f06920064014803f00c2011404182d1014a02bc0424083810612fc3b54061805212ec041403f807e00ba012c019009601a4014802f00c20324075821f022603b41688027103a02b407d838d09aa0ca406e828b0566009405a40fb903a02b407682d10fbe0c9c11e824b06a20d0c10c82de81db25cc02240eb819200bc030804b0052)))) (q (q (ReplayFast.packedGroup 6 0x10ca010c0050006005c0a784650292052c1e985db0052049415884f70a0a1e0c02288ab05c206e40d9803d0f4209b405d81810f520ca426a80530552163200cc2230439005e00284128023002c1e280030b760114014814f000a1e7c008825f17ae0b843b381d708fe08fc34282268023000c0a784650bb60f5c373879f0f421d9c1e2800300522724008819f09fe047c09184350ac100461e28003000a272422084f7061e129a005c14b0006053c00288ab008a000c3da8465037605240dc802b008229a40fc80df0be9001e001814f0f65001600180050b76001c005856d004200a42848011002e272449a83b5044a02945c381f904b2143a00bc005000e000c0a5814f0801004600b8003000a16ec00380290a1200642ad87a1139224d41c683b5044a004200cc00308ca005c00285bb000e002c01485090296053c01686e70f4227240cf83bd0066065c1a7801908ca0be406b80a7015a1ea41c580250b5a10b200cc003000a16ec0058029000e24d40ca80d4802f000c00285bb000e002c2b68021005214244e9814b002e0a3c01789c9126a02941da8b8704b202e200bc0050052001c28480030b76274c0a58465058a00bc3d080a513920ed44c387a901a21d9a002c003009a00143da801702961d9c11f80a3003100ce0038003001615b40108033005100661f6878305f629aa00bc00b0052001c2b68021002e14240c2846117750016001804d0f6a002c003856d07d200a42848017096e04c401083170afa1b9c3cf800502961d9c0688363067a101c4498026802f000c0268767000601343da87a1002e00641b7814a803300a40058007000615b4010801704ee01343d086e70f3e142400c815d007e1ea434480ad083217fc4d482410aee0774501403f8716101c01f8141070207e201fc0070006002c2b680210052142423a893f08b2009200bc017000601343b340338aa22e3200bc0030016034402680070ada008401487b50f3e1b9c3d087a908ca01dc01b814b002e006c0324005800e000c2b6800b00420c5c01485090aea15240c28075000a050c0a28618804b0e2c1a284828033002c0038003005215b401085090a9a116c48d81f702aa15dc0a181dd0486018a00bc00b0052001c284856d0042000c337807509c6001449f8a29153d003623881f50ae2073c1ca4007808a00a400c800303fe001c00680250f42005c01480190a26000c25f814b014a07e40a08341052500960018b6f0051003600181ff000e003400c802900021b9c0ab87a0800f00640018029000e005e11288c6800f005c00380f302950046052887e800f006400185bb0052144c117800d0002005c008838b0f520cd4003844b000600642ed80290a260d24019803f0dce1e7c14685bb05f2009420e80ad082e10641e78373050209042ff869300da10d4196845d02ea139a01fc3b50249004600b80190bb600a428980030b7600340198010804b00041a482f90d121ea4029826d0049004626a800100060d24194841d05f20ed40ae89f3055a0acc178816b0b1a08542158409011e0042003c033001a005c0008329007e001c22b8453071610243d486890ecd001e019800d000200642ed8017000e0fcc1f180db084a27d201fc329011e04ac21583fa80670034001802900021b9c3cf81ff003216ec289845b118e246c4e4818b028605141de83cf0012186200cc0170006013409e4017808a005c00c802f844a2d7c0014019800601343b38003009a1ed401f814b002e010c08a800b01a21ea419e8019080e0edc11f87830b9e06a439880a3031d0066001811500522c6406887a90dce1e7c0a5845b096200bc02387a1006607e40a0807b073a00642bd8303076a07cc351843d0bfa1682023c33d053e07b2021c003009a1c1a01fc017001a00ae04b81150395005e01580170296002c00180a50052144c4e483b5170e2dbc12c876701a207e43d48141130e03dc23d402b800600a400b85130b76274a00cc029123601ac00c4017800601343da80170ecd009e11f878280330a7c03d4017800608fc0398782801b1194001400b83fe000a004c55309cd00161e185150019000e00c8029000a009c00480030f42002c00b802b12ba1ecc383811505be0c5c28484bf087e15d420481c8802f1e8418b87b30052142425f86e708b6246c0a184730aea151c3838115040215ea005c0090052001401380030f42006400587b50e0e25440a5804505fa257403440038012009c00280190052000c00b802b84ae1ed200bc01705be1ecc25d8509051a1b9c4ae8707022a00ac0a5803f0f52214c428876714e611ac04a8602807f0cf41c483b1031100ae38380170037025c1e381151436033405887a90812029c0bb849c802f1ecc146879f0dce1c1c22d84bb0a12045448d814308e6214c235808d141d000e0148009004e001400c80030092005a001c009003200a401380050006005e3da800b8a2608945bc40038012011417e895d000601a40a54003801200a40028027051a1c1c00c8097078e1b9c3d984b1022a1e7c50d88ad0ece098c13280b705960d4c512859f001618a421a814302a6000a005c6390d8200ac20f8071087500260138005003225c400b80190012009c002821f023600a40228043008e006c1ff831d001613dc28a85130a021bec3e5896703a2074c0ec858d061e) (q (ReplayFast.packedGroup 6 0x1400482d100e60a243d0810f0f521d9c02087b280130014005870700121ec402d800100361ecc3d8879f044a0f344b7898d09c2017c00b87830b7216f42f58b0309ee145c20480230092019421a801100961b3414487a101961d9c25c83b304260d7c1bd400b87c21ec4383805304b2104c0a58097115a0d641e9813c800b11940108015004a0014089821f01d900163b38001000a00843d8854d004a07fc25a80070296119400a8097005200741ed80170dce1e7c165800b063e2c9401b803f0b2a0554302400b800215340ff84b50052018c146800b008e055401389810c0a0ed40ee8890804f00042a681ff096a125c01381fb185d001623280070296005437380050ecd0096232803b00421ec400a84650826052c04b802b07b6018c03685f5004a01aa015c6e70f3e00e43b3402587d20ed42eb835904b201ba00ac465002e00541ee8030802b008402283e108ca00240a5801d07b6018c00a83e907ea0ba42fa823f006a1e0c0628b72803b00040ff86e70a9a16ec01780d50066042430081bd03ba10641228b2500390086003814f0ada008409e8465029600341e98bdb07a6025c4a580528043001c01083db029e052c232856d00be00ac031827b00c100862ed83d7000e052c232801700be00840e6809a804300042b6801b0042014c0be80550b160b9c154802500b205c4155833080b71ed4031805f0e620182020c001097209f405680e6804b0094000403f800215343008a410482046201bc11114ed00ce000850d0b76035451589c903aa077407a839906fa106a017c5bb0a1a274a014ca490339009e00084b51456084451b8057148100960e782a8803f13dc011401d8002143425a85bb0a9a035454785750482090c0ee81e0802b018c03485f280270f4c5ab803f038d000600a805b003e000416f806310da00d2000c001002a001c1df82e90276052c0098027003e1b1c01a4015802a001c1ed4015800e00540a5801f00ba016c00b802f05e2096400683d313620c6400e82cf006e08944d6401d80b60b7c15c8a7a802b001c03a800d000e007c27b814b07a62722006c0170135000600a801d001a0b7c00382f9000e016c00b805d005e096400f80330052018c0a58025000208b4382889303f20ccc55c402580b621b44fa401d80ba005c003814b00b60f6c017802504b213dc1e289ab13a5003603380070296016c02e8041002e007c01782e9008a034400987a9080e00343d084c1003901a6034827a80cf001c0338075829e1ed2033c007029616ec4e984f7003f005c00f400d80b60e3c006401b8036011200ec31700390016002806680070664001407380fe000a00ec01d000501c60f7800280df05b4001406d836e000a035c0cf000500d601a800280d3030c0014065867e000a031c139000501861e8800280bf06bc001405d874e000a00fc01f0005016e166800280ab02f400140538806000a028cbf30005013617180028097216400140499186000a023c8730005010e02d800280830594001403f8bc2000a01bc33b000500ce2918002805f121c001402d899e000a014c5350005009624280028047122c0014021873e000a00dc4d1000500662948002802f0534001401184de000a005c4d30005001e051800680130294003c8f5000500162378003800607fc003879f0009001e00b8003005a301c0264005800a001c0a540058052000c00b84650ece090c00580050dce052400c84b1001215b401283e909ee08aa004c0290962116c00281490006005c3b380d10f521ec445580110376246c0fb8473036605cc1bf801b0f42097401085c30011008601484b108b6005c016811500062c640688007000a0c0c23186670c9e051c09b81331829006e00281490052005c016811509aa2fec02340198006005c3b380d10f5211940168005006e1e8400c856d085e0fa41424019802e00143d888ab03760ffc0dc81b300320bb403e4019800a005c00189850031004600180170bb6001400884d700331cc411f805d0f05004600b802d022a000c58c800507420b1c177400b8f6a005c0018029005a001c2dd83cd02961b9c2328767022a034422085e713921ea416b801909fe002c581801105b21e82005c0290962000c22d8017004600b41e6800b0b760454220887516320b6423f866906061a4400b802d022a00a422d8007000a000c4f3861d0ae612640388477026602dc04a81468023005c001825b0bb209a2005c003179600a2003c0170692004400580210006001c0148017097615b40088349029e00143cf86e70f6a0ba41f480d1005e25443d08077003500be4fc821700c100860018349029e1c1a003c349000d004600185bb0692005c014805f0021005e0018017029e1ecc010802d800a0f82010c017000611940a78005004204f43da856d03ca0ba40168449088a00bc3c185cf14d6103c1a3824c805f08fc001402d802e052c04b8003005215b4002814f05d2079425d86e70f3e00b41da839b088625941a5898106b20d5c26b87a9153e097c21a81110d260a9413f896d080d00b600b814b012e000c014856d029e0ba416586e70f3e00b43d0834d09ee29ac013402d800615b400b8005029e0ba40a5802903ca12ec373823f0f06173c535840f09ee09345a98259004a0e3c0ae82ad088e0d1a012c005000600a422d854d02aa) (ReplayFast.packedGroup 3 0x25c0a48009000a0f4c01e801306b22d5c18c85a50b5a096427b840f0642008c043804e801700144518070801300043d98003096a1c1c3cf8005000e052c0068115012e286c42983c712be2894058805709e20332001c0010f621ecc38386e70f3e001400580090296004409e800d012e0f4c001831f051212e44b2831909360944190803706b20a6c1a985170a060ccc2cd8435070a029c05980b10522041424a849903860c6a001c7070296025c002805f002e000c16782b900f2005427b849a802b00b4168804906d900463d88707001600240a5800d039a1ed400c80970036005c01182591159002600087b10e0e))) (q (ReplayFast.packedGroup 2 0x96400f4003800e0f8400080310bb601340a581c70126103a000c7070002052c008800d012e000c3da80090015000e11281c680030044006800900061c1c002800b0f6a089428685e50bd6165c1ea801300021ecc25a879f05121e8408780ab0f51004e1c680508023002400281e900021c1c209814b001a) (q (ReplayFast.packedGroup 1 0x1c6c17e80428013001c0008031000609dc00283db05f2003c38d823501120f82001c0030002001c01885db009a052c00b800d07a608144d685eb0036) (ReplayFast.packedGroup 0 0x1c0008031000a000c13b83db001200340ad81db002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2459268 : (runProg 6 (evenMask 217) (s2459268,get4 s2459268 0) p2459268).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h31 h44 h58 h59 h64 h73 h84 h90 h92 h94 h122 h188
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := Z300
  have u71 := Z301
  have u9 := (R u73 Z387 73)
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u92 (R u90 (R u84 Z1422 84) 90) 92)
  have u96 := (R u92 (R u90 (R u84 Z1431 84) 90) 92)
  have u76 := (R u92 (R u90 (R u84 Z1434 84) 90) 92)
  have u124 := (R u92 (R u90 (R u84 Z1435 84) 90) 92)
  have u95 := (R u31 Z1553 31)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u89 := (R u121 (R u90 (R u73 Z1271 73) 90) 121)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2459268 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4130,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u31 Z1358 31),Z2377,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u71 Z369 71),Z1788,Z2586,Z3601⟩,⟨(R u71 Z749 71),(R u37 (R u7 Z1971 7) 37),Z2760,(R Z3941 u76 76)⟩,⟨Z1058,Z2220,Z2887,(R Z4049 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4147,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1515,Z2409,(R (R Z3315 u96 96) u124 124)⟩,⟨(R u90 (R u73 Z472 73) 90),(R (R Z1842 u44 44) u164 164),Z2641,Z3666⟩,⟨Z777,Z2034,Z2783,(R Z3959 u76 76)⟩,⟨(R Z1100 u150 150),(R u37 Z2290 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4067 u96 96)⟩⟩,⟨⟨⟨Z293,Z4164,Z293,Z293⟩,(R u31 Z1571 31),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3373⟩,⟨(R u73 Z631 73),(R u37 (R Z1888 u5 5) 37),Z2664,Z3752⟩,⟨Z864,(R u121 (R u73 Z2100 73) 121),Z2804,Z3978⟩,⟨(R u31 (R u7 Z1146 7) 31),Z2339,(R u57 Z3112 57),Z4089⟩⟩,⟨⟨(R u71 Z332 71),Z1728,(R u57 Z2499 57),Z3449⟩,⟨(R Z699 u94 94),(R u37 Z1914 37),(R u37 Z2712 37),Z3901⟩,⟨(R u92 (R u84 Z998 84) 92),(R Z2164 u122 122),Z2839,Z4015⟩,⟨(R Z1203 u20 20),Z2358,Z3178,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4134,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u31 Z1451 31),Z2382,Z3258⟩,⟨(R u73 (R u65 Z418 65) 73),(R (R Z1814 u67 67) u97 97),(R Z2592 u122 122),Z3610⟩,⟨Z762,(R u101 (R u71 Z1997 71) 101),Z2766,(R Z3946 u76 76)⟩,⟨Z1080,Z2251,Z2906,Z4054⟩⟩,⟨⟨⟨Z159,Z4151,Z159,Z159⟩,(R Z1523 u26 26),Z2418,Z3319⟩,⟨Z499,Z1852,Z2645,Z3690⟩,⟨Z782,Z2054,Z2790,(R Z3965 u96 96)⟩,⟨Z1108,(R u101 Z2304 101),(R u121 Z2939 121),(R Z4071 u96 96)⟩⟩,⟨⟨(R u7 Z304 7),(R u31 Z1608 31),Z2473,Z3384⟩,⟨Z641,(R u101 Z1895 101),Z2679,Z3757⟩,⟨(R u90 (R u84 Z901 84) 90),Z2117,Z2808,(R Z4002 u96 96)⟩,⟨(R u71 Z1165 71),Z2343,(R u121 Z3132 121),(R Z4097 u124 124)⟩⟩,⟨⟨(R u7 Z336 7),Z1735,(R u121 Z2519 121),Z3496⟩,⟨(R Z704 u94 94),(R u101 Z1933 101),(R u101 Z2729 101),Z3911⟩,⟨(R u92 (R u84 Z1011 84) 92),(R Z2169 u122 122),Z2856,(R Z4036 u91 91)⟩,⟨(R u84 Z1220 84),Z2365,(R (R Z3183 u58 58) u190 190),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4138,(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R Z1498 u89 89) u94 94),Z2388,(R Z3262 u95 95)⟩,⟨(R (R u73 Z436 73) u89 89),Z1822,Z2606,Z3635⟩,⟨Z769,Z2022,Z2770,(R Z3951 u76 76)⟩,⟨Z1088,(R (R Z2273 u76 76) u124 124),Z2910,Z4058⟩⟩,⟨⟨⟨Z264,Z4156,Z264,Z264⟩,(R u31 Z1556 31),Z2432,Z3325⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1867,Z2649,Z3701⟩,⟨(R (R Z809 u76 76) u96 96),Z2059,Z2794,Z3970⟩,⟨(R Z1123 u94 94),(R u101 Z2317 101),(R u121 Z3036 121),(R Z4075 u96 96)⟩⟩,⟨⟨(R u7 Z315 7),(R u37 (R u1 Z1666 1) 37),Z2484,Z3390⟩,⟨Z655,Z1905,(R u84 Z2686 84),Z3823⟩,⟨Z917,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2815,Z4007⟩,⟨Z1182,Z2347,(R u121 Z3142 121),Z4104⟩⟩,⟨⟨(R u7 Z341 7),Z1755,Z2560,Z3505⟩,⟨(R u31 (R u7 Z722 7) 31),(R u101 Z1937 101),(R u101 Z2738 101),Z3923⟩,⟨(R u84 Z1019 84),(R (R (R Z2193 u44 44) u59 59) u171 171),Z2869,(R Z4041 u91 91)⟩,⟨(R u57 Z1248 57),Z2369,(R (R Z3206 u94 94) u122 122),Z4122⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4143,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1504,Z2401,Z3298⟩,⟨Z455,Z1834,(R (R Z2618 u59 59) u179 179),Z3651⟩,⟨Z773,Z2029,Z2776,(R Z3955 u76 76)⟩,⟨Z1094,(R u37 Z2278 37),(R u57 Z2925 57),(R Z4062 u124 124)⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4160,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u31 Z1560 31),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3352⟩,⟨Z599,(R u37 Z1875 37),Z2655,Z3743⟩,⟨(R u1 Z823 1),(R u57 Z2076 57),Z2799,Z3974⟩,⟨(R Z1128 u94 94),Z2332,Z3105,Z4079⟩⟩,⟨⟨(R u71 Z321 71),Z1712,Z2488,Z3427⟩,⟨(R Z676 u142 142),(R u37 Z1910 37),(R u37 Z2703 37),Z3866⟩,⟨(R Z940 u20 20),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2832,Z4011⟩,⟨Z1196,Z2353,(R u121 Z3150 121),Z4108⟩⟩,⟨⟨(R Z360 u136 136),(R (R Z1763 u66 66) u97 97),(R (R Z2566 u58 58) u178 178),Z3545⟩,⟨(R u71 Z736 71),(R u101 Z1941 101),Z2754,(R Z3933 u124 124)⟩,⟨(R Z1046 u5 5),Z2203,(R (R Z2883 u64 64) u184 184),(R Z4045 u91 91)⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),Z2373,Z3211,(R Z4126 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4131,(R u1 Z10 1),(R u1 Z10 1)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2378,Z3239⟩,⟨(R u71 Z370 71),Z1791,(R Z2588 u122 122),Z3602⟩,⟨Z758,(R u37 (R u7 Z1973 7) 37),Z2762,(R (R Z3943 u76 76) u91 91)⟩,⟨(R (R Z1072 u69 69) u81 81),Z2221,Z2888,(R Z4050 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4148,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1516,Z2411,(R (R Z3316 u96 96) u124 124)⟩,⟨(R u90 (R u73 Z476 73) 90),(R (R Z1844 u44 44) u164 164),Z2642,Z3668⟩,⟨Z778,Z2048,Z2784,Z3961⟩,⟨(R Z1101 u150 150),(R u37 Z2291 37),(R u121 Z2935 121),(R Z4068 u96 96)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z4165 u124 124),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u31 Z1572 31),Z2464,Z3376⟩,⟨(R u73 Z632 73),(R u101 Z1889 101),Z2674,Z3753⟩,⟨Z871,(R u121 Z2102 121),Z2805,Z3979⟩,⟨(R u7 Z1148 7),Z2340,(R u57 Z3116 57),Z4091⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z1729,(R u57 Z2503 57),Z3469⟩,⟨(R Z701 u94 94),(R u37 Z1915 37),(R u37 Z2714 37),(R Z3905 u91 91)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R Z2166 u122 122),Z2841,Z4016⟩,⟨(R Z1205 u20 20),Z2359,(R (R (R Z3179 u58 58) u64 64) u190 190),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4135,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R (R Z1494 u89 89) u94 94) u95 95),Z2383,(R Z3259 u95 95)⟩,⟨(R u73 (R u65 Z422 65) 73),(R (R Z1817 u67 67) u97 97),(R Z2593 u122 122),Z3613⟩,⟨Z764,(R u101 (R u71 Z1999 71) 101),Z2767,(R Z3948 u76 76)⟩,⟨Z1081,Z2254,Z2907,Z4055⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4152,(R Z164 u20 20),(R Z164 u20 20)⟩,(R Z1525 u26 26),Z2420,Z3321⟩,⟨Z500,Z1857,Z2646,Z3691⟩,⟨Z788,Z2055,Z2791,Z3966⟩,⟨Z1109,(R u101 Z2307 101),(R u121 Z2940 121),(R Z4072 u96 96)⟩⟩,⟨⟨(R u7 Z305 7),(R u31 Z1609 31),Z2480,Z3385⟩,⟨(R u73 Z644 73),(R u101 Z1896 101),(R u84 Z2680 84),Z3816⟩,⟨(R u84 Z903 84),Z2124,Z2810,Z4003⟩,⟨(R u71 Z1167 71),Z2344,(R u121 Z3136 121),Z4099⟩⟩,⟨⟨(R u7 Z338 7),Z1749,(R u121 Z2525 121),Z3500⟩,⟨(R u31 (R u7 Z713 7) 31),(R u101 Z1934 101),(R u101 Z2732 101),Z3915⟩,⟨(R u92 (R u84 Z1013 84) 92),Z2170,Z2858,(R Z4038 u91 91)⟩,⟨(R u84 Z1221 84),Z2366,(R (R (R Z3184 u58 58) u64 64) u190 190),Z4119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4139,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z1499 u89 89) u95 95),Z2389,(R Z3263 u95 95)⟩,⟨Z440,Z1825,Z2613,Z3644⟩,⟨Z770,Z2025,Z2771,(R Z3952 u76 76)⟩,⟨Z1089,(R (R Z2274 u76 76) u124 124),Z2911,Z4059⟩⟩,⟨⟨⟨Z267,Z4157,Z267,Z267⟩,(R u31 Z1557 31),Z2435,Z3327⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1869,Z2650,Z3703⟩,⟨(R u1 Z814 1),Z2064,Z2795,Z3971⟩,⟨(R Z1124 u94 94),Z2325,(R u121 Z3037 121),(R (R Z4076 u96 96) u124 124)⟩⟩,⟨⟨(R u7 Z316 7),(R u37 (R u1 Z1672 1) 37),Z2485,Z3415⟩,⟨(R Z673 u142 142),(R u37 Z1906 37),(R u84 Z2689 84),Z3824⟩,⟨Z932,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2817,Z4008⟩,⟨Z1184,Z2348,(R u121 Z3143 121),Z4105⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z1760 u66 66) u97 97),(R (R Z2562 u58 58) u178 178),Z3519⟩,⟨(R u7 Z723 7),(R u101 Z1938 101),(R u101 Z2742 101),Z3925⟩,⟨Z1023,(R (R (R Z2194 u44 44) u59 59) u171 171),Z2875,(R Z4042 u91 91)⟩,⟨(R u57 Z1250 57),Z2370,(R (R Z3207 u94 94) u122 122),Z4123⟩⟩⟩,⟨⟨⟨⟨(R Z61 u130 130),(R Z4144 u124 124),(R Z61 u130 130),(R Z61 u130 130)⟩,Z1509,Z2404,Z3304⟩,⟨Z458,Z1837,(R (R Z2620 u59 59) u179 179),Z3661⟩,⟨Z774,Z2030,Z2777,(R Z3956 u76 76)⟩,⟨Z1095,(R u37 Z2281 37),(R u57 Z2926 57),Z4063⟩⟩,⟨⟨⟨Z287,Z4161,Z287,Z287⟩,(R u31 Z1562 31),(R (R Z2457 u44 44) u176 176),Z3353⟩,⟨(R (R Z620 u5 5) u9 9),(R u37 Z1879 37),Z2658,Z3745⟩,⟨(R u1 Z825 1),(R Z2086 u9 9),Z2801,Z3975⟩,⟨(R u7 Z1135 7),Z2333,(R u57 Z3106 57),Z4082⟩⟩,⟨⟨(R u71 Z322 71),Z1723,(R u57 Z2490 57),Z3430⟩,⟨(R Z677 u142 142),(R u37 Z1911 37),(R u37 Z2706 37),Z3868⟩,⟨(R Z942 u20 20),Z2145,Z2833,Z4012⟩,⟨Z1197,Z2354,Z3158,Z4110⟩⟩,⟨⟨(R u71 Z362 71),Z1765,(R (R Z2567 u58 58) u178 178),Z3546⟩,⟨(R u71 Z740 71),Z1957,Z2755,Z3935⟩,⟨(R Z1047 u5 5),Z2217,(R (R Z2884 u64 64) u184 184),(R Z4046 u91 91)⟩,⟨(R u31 Z1352 31),Z2374,(R u31 Z3226 31),(R Z4127 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4132,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1447,Z2379,Z3245⟩,⟨Z386,Z1799,(R Z2589 u122 122),Z3604⟩,⟨Z759,(R u37 (R u7 Z1974 7) 37),Z2764,(R Z3944 u76 76)⟩,⟨(R (R Z1075 u69 69) u81 81),Z2222,Z2894,Z4051⟩⟩,⟨⟨⟨Z141,Z4149,Z141,Z141⟩,Z1520,Z2412,Z3317⟩,⟨(R u90 Z485 90),Z1845,Z2643,Z3670⟩,⟨Z779,Z2051,Z2786,(R Z3963 u91 91)⟩,⟨(R Z1102 u150 150),(R u37 Z2294 37),(R u121 Z2936 121),(R Z4069 u96 96)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z4166 u124 124),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u31 Z1574 31),Z2467,Z3380⟩,⟨Z635,(R u101 Z1891 101),Z2676,Z3754⟩,⟨Z883,(R u121 (R u73 Z2106 73) 121),Z2806,(R Z4000 u91 91)⟩,⟨(R u31 (R u7 Z1149 7) 31),Z2341,(R u57 Z3117 57),Z4093⟩⟩,⟨⟨Z334,Z1732,(R u57 Z2506 57),Z3488⟩,⟨(R Z702 u94 94),(R Z1931 u166 166),(R u37 Z2716 37),Z3907⟩,⟨(R u92 (R u84 Z1005 84) 92),(R Z2167 u122 122),Z2843,(R Z4034 u91 91)⟩,⟨Z1212,Z2361,(R (R (R Z3180 u58 58) u64 64) u190 190),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4136,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R (R Z1495 u89 89) u94 94) u95 95),Z2385,(R Z3260 u95 95)⟩,⟨(R u73 (R u65 Z424 65) 73),Z1818,Z2594,Z3632⟩,⟨Z765,(R u101 (R u71 Z2000 71) 101),Z2768,(R Z3949 u76 76)⟩,⟨Z1083,Z2260,Z2908,Z4056⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4154,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u31 Z1554 31),Z2427,Z3322⟩,⟨Z503,Z1865,Z2647,Z3696⟩,⟨Z799,Z2056,Z2792,Z3968⟩,⟨Z1112,(R u101 Z2310 101),(R u121 Z2942 121),(R Z4073 u96 96)⟩⟩,⟨⟨(R u7 Z306 7),(R u31 Z1614 31),Z2482,Z3386⟩,⟨Z652,(R u101 Z1901 101),(R u84 Z2683 84),Z3820⟩,⟨(R u90 (R u84 Z905 84) 90),Z2126,Z2811,Z4005⟩,⟨(R u71 Z1171 71),Z2345,(R u121 Z3137 121),Z4101⟩⟩,⟨⟨(R u7 Z339 7),Z1750,(R (R Z2537 u81 81) u97 97),Z3501⟩,⟨(R u7 Z716 7),(R u101 Z1935 101),(R u101 Z2734 101),Z3918⟩,⟨(R u92 (R u84 Z1014 84) 92),Z2185,Z2859,(R Z4039 u91 91)⟩,⟨Z1224,Z2367,Z3198,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4140,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1502,Z2392,Z3292⟩,⟨Z451,Z1830,(R (R Z2615 u59 59) u179 179),Z3645⟩,⟨Z771,Z2026,Z2772,(R Z3953 u76 76)⟩,⟨Z1091,(R (R Z2275 u76 76) u124 124),(R u57 Z2923 57),Z4060⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4158,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u31 Z1558 31),Z2437,Z3328⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1870,Z2652,Z3704⟩,⟨(R u1 Z817 1),(R u57 Z2067 57),Z2796,Z3972⟩,⟨(R Z1126 u94 94),Z2329,(R u121 Z3039 121),(R Z4077 u96 96)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u37 (R u1 Z1677 1) 37),Z2486,Z3424⟩,⟨(R Z674 u142 142),(R u37 Z1907 37),(R u84 Z2692 84),Z3825⟩,⟨Z935,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2829,Z4009⟩,⟨Z1186,Z2349,(R u121 Z3144 121),Z4106⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z1761 u66 66) u97 97),(R (R Z2563 u58 58) u178 178),Z3524⟩,⟨(R u31 (R u7 Z725 7) 31),(R u101 Z1939 101),(R u101 Z2745 101),Z3927⟩,⟨Z1030,(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z2880 u64 64) u184 184),(R Z4043 u91 91)⟩,⟨(R u57 Z1253 57),Z2371,(R (R Z3209 u94 94) u122 122),Z4124⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4145,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1510,Z2406,(R Z3311 u124 124)⟩,⟨(R (R Z461 u9 9) u26 26),(R (R Z1839 u44 44) u164 164),Z2632,Z3663⟩,⟨Z775,Z2031,Z2780,(R (R Z3957 u76 76) u124 124)⟩,⟨(R Z1098 u150 150),(R u37 Z2284 37),(R u57 Z2927 57),Z4064⟩⟩,⟨⟨⟨Z288,(R Z4162 u124 124),Z288,Z288⟩,(R u31 Z1563 31),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3359⟩,⟨(R (R Z625 u5 5) u9 9),(R u37 Z1880 37),Z2659,Z3746⟩,⟨(R u1 Z827 1),(R u121 Z2093 121),Z2802,Z3976⟩,⟨(R u31 (R u7 Z1137 7) 31),Z2335,(R u57 Z3110 57),Z4085⟩⟩,⟨⟨(R u71 Z330 71),Z1724,(R u57 Z2493 57),Z3443⟩,⟨(R Z678 u142 142),(R u37 Z1912 37),(R u37 Z2708 37),(R Z3895 u76 76)⟩,⟨(R u84 Z950 84),Z2152,Z2834,Z4013⟩,⟨Z1198,Z2355,Z3166,(R Z4111 u124 124)⟩⟩,⟨⟨(R u71 Z364 71),Z1773,Z2573,Z3551⟩,⟨(R u71 Z742 71),Z1958,Z2757,Z3937⟩,⟨(R Z1049 u5 5),Z2218,(R (R Z2885 u64 64) u184 184),(R (R Z4047 u91 91) u124 124)⟩,⟨(R u31 Z1353 31),Z2375,(R u31 Z3227 31),Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),Z4133,(R (R (R u1 Z18 1) u5 5) u9 9),(R (R (R u1 Z18 1) u5 5) u9 9)⟩,(R u31 Z1448 31),Z2381,Z3251⟩,⟨(R u73 (R u65 Z415 65) 73),(R (R Z1813 u67 67) u97 97),(R Z2591 u122 122),Z3608⟩,⟨Z761,(R u101 (R u71 Z1988 71) 101),Z2765,(R (R Z3945 u76 76) u96 96)⟩,⟨Z1076,Z2250,Z2896,Z4053⟩⟩,⟨⟨⟨Z156,(R Z4150 u124 124),Z156,Z156⟩,(R Z1521 u26 26),Z2414,Z3318⟩,⟨Z493,Z1846,Z2644,Z3689⟩,⟨Z780,Z2053,Z2788,Z3964⟩,⟨Z1106,(R Z2299 u173 173),(R u121 Z2937 121),(R Z4070 u96 96)⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4167,(R u7 Z303 7),(R u7 Z303 7)⟩,(R u31 Z1579 31),Z2469,Z3382⟩,⟨(R u73 Z637 73),(R u101 Z1892 101),(R u84 Z2677 84),Z3756⟩,⟨(R (R Z885 u20 20) u26 26),(R u121 (R u73 Z2109 73) 121),Z2807,Z4001⟩,⟨(R u71 Z1158 71),Z2342,(R u57 Z3118 57),Z4095⟩⟩,⟨⟨(R u7 Z335 7),Z1734,(R u121 Z2516 121),Z3491⟩,⟨(R Z703 u94 94),(R u101 Z1932 101),(R Z2722 u181 181),(R Z3909 u96 96)⟩,⟨(R u92 (R u84 Z1007 84) 92),(R Z2168 u122 122),Z2855,(R (R Z4035 u91 91) u96 96)⟩,⟨(R u84 Z1215 84),Z2362,(R (R (R Z3181 u58 58) u64 64) u190 190),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z4137 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R (R Z1496 u89 89) u94 94) u95 95),Z2386,(R Z3261 u95 95)⟩,⟨(R u73 (R u65 Z431 65) 73),Z1819,Z2600,Z3633⟩,⟨Z768,Z2011,Z2769,(R Z3950 u76 76)⟩,⟨Z1087,(R (R Z2272 u76 76) u124 124),Z2909,Z4057⟩⟩,⟨⟨⟨Z247,(R Z4155 u124 124),Z247,Z247⟩,(R u31 Z1555 31),Z2430,Z3324⟩,⟨(R Z519 u9 9),Z1866,Z2648,Z3699⟩,⟨(R (R Z805 u76 76) u96 96),Z2057,Z2793,Z3969⟩,⟨Z1121,(R u101 Z2311 101),(R (R u121 (R Z2945 u89 89) 121) u122 122),(R Z4074 u96 96)⟩⟩,⟨⟨(R u7 Z311 7),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2483,Z3388⟩,⟨Z653,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2685,Z3821⟩,⟨(R u90 Z908 90),Z2135,Z2813,Z4006⟩,⟨(R u71 Z1174 71),Z2346,(R u121 Z3138 121),Z4103⟩⟩,⟨⟨(R u7 Z340 7),Z1752,Z2541,Z3503⟩,⟨(R u31 (R u7 Z719 7) 31),(R u101 Z1936 101),(R u101 Z2736 101),Z3921⟩,⟨(R u92 (R u84 Z1016 84) 92),(R (R (R Z2191 u44 44) u59 59) u171 171),Z2862,(R Z4040 u91 91)⟩,⟨(R u84 Z1227 84),Z2368,(R Z3205 u122 122),Z4121⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4141,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1503,Z2394,Z3293⟩,⟨Z453,Z1831,(R (R Z2616 u59 59) u179 179),Z3647⟩,⟨Z772,Z2028,Z2773,(R Z3954 u76 76)⟩,⟨Z1093,Z2276,(R u57 Z2924 57),Z4061⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4159 u124 124),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u31 Z1559 31),Z2450,Z3351⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u37 Z1873 37),Z2653,Z3742⟩,⟨(R u1 Z819 1),(R u57 Z2070 57),Z2797,Z3973⟩,⟨(R Z1127 u94 94),Z2330,(R (R Z3050 u91 91) u124 124),(R Z4078 u96 96)⟩⟩,⟨⟨(R u71 Z320 71),(R u37 (R u1 Z1678 1) 37),Z2487,Z3425⟩,⟨(R Z675 u142 142),(R u37 Z1908 37),Z2700,Z3854⟩,⟨(R Z938 u20 20),(R (R Z2142 u58 58) u170 170),Z2830,Z4010⟩,⟨Z1191,Z2351,(R u121 Z3149 121),Z4107⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z1762 u66 66) u97 97),(R (R Z2565 u58 58) u178 178),Z3525⟩,⟨(R u71 Z733 71),(R u101 Z1940 101),Z2753,Z3931⟩,⟨(R Z1044 u5 5),Z2201,(R (R Z2881 u64 64) u184 184),(R Z4044 u91 91)⟩,⟨(R u92 (R u90 Z1328 90) 92),Z2372,(R (R Z3210 u94 94) u122 122),Z4125⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4146,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1514,Z2408,(R (R Z3313 u96 96) u124 124)⟩,⟨(R (R Z465 u9 9) u26 26),(R (R Z1840 u44 44) u164 164),Z2636,Z3665⟩,⟨Z776,Z2033,Z2781,(R Z3958 u76 76)⟩,⟨(R Z1099 u150 150),(R u37 Z2287 37),(R u57 Z2928 57),(R Z4065 u96 96)⟩⟩,⟨⟨⟨Z289,Z4163,Z289,Z289⟩,(R u31 Z1566 31),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3372⟩,⟨Z628,(R u37 Z1885 37),Z2661,Z3750⟩,⟨(R Z833 u145 145),(R u121 Z2096 121),Z2803,(R Z3977 u124 124)⟩,⟨(R u7 Z1139 7),Z2336,(R u57 Z3111 57),Z4087⟩⟩,⟨⟨(R u71 Z331 71),Z1726,(R u57 Z2497 57),Z3446⟩,⟨Z696,(R u37 Z1913 37),(R u37 Z2710 37),Z3897⟩,⟨(R (R (R Z969 u67 67) u81 81) u91 91),Z2154,Z2837,(R Z4014 u124 124)⟩,⟨Z1202,Z2356,Z3167,Z4112⟩⟩,⟨⟨(R u71 Z365 71),Z1787,Z2579,Z3599⟩,⟨(R u71 Z746 71),(R u37 (R u7 Z1962 7) 37),Z2758,(R Z3939 u76 76)⟩,⟨Z1051,Z2219,Z2886,(R Z4048 u91 91)⟩,⟨Z1355,Z2376,(R u31 Z3231 31),Z4129⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2459268 ok2459268)
