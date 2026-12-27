import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2486810 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3244315) (lf 286725) (lf 286725)) (node (lf 123708011454621) (lf 125359358771296) (lf 123708011454621) (lf 123708011454621)) (lf 105015911309471) (lf 123710025212065)) (node (node (lf 95118293049477) (lf 3375445) (lf 95118293049477) (lf 95118293049477)) (lf 1044936279761125512) (lf 44535120453701) (lf 7449976939)) (node (node (lf 7822230220957683957892) (lf 3383707) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 35737416622125) (lf 53331750363153) (lf 132507192107241)) (node (node (lf 10478164980977407000588) (lf 16107602032) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 16711622837) (lf 9150593986187843240088) (lf 140754603065534))) (node (node (node (lf 2483200005) (lf 3375405) (lf 2483200005) (lf 2483200005)) (node (lf 11476983971) (lf 17047683198) (lf 11476983971) (lf 11476983971)) (lf 1441187619047604256) (lf 7181492323)) (node (node (lf 1140957193) (lf 3277151) (lf 1140957193) (lf 1140957193)) (lf 1053937981860438178) (lf 8560262142083443769540) (lf 62129722662989)) (node (node (lf 100615985488019) (lf 15033171975) (lf 100615985488019) (lf 100615985488019)) (lf 11879686289) (lf 5704933395) (lf 811091)) (node (node (lf 1302559) (lf 117660629778496) (lf 1302559) (lf 1302559)) (lf 104466155389082) (lf 53332555816989) (lf 141303956250849))) (node (node (node (lf 581639) (lf 3522875) (lf 581639) (lf 581639)) (lf 15369281669) (lf 811075) (lf 13208364209366475784230)) (node (node (lf 7674638256168252833928) (lf 3408231) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 130304812884139) (lf 1679437) (lf 1957999)) (node (node (lf 88520954929301) (lf 12080873500) (lf 88520954929301) (lf 88520954929301)) (lf 12416622757) (lf 1540282755446358038) (lf 16712016089)) (node (node (lf 12819095707) (lf 2031683) (lf 12819095707) (lf 12819095707)) (lf 9298023808194401632412) (lf 1826911) (lf 3350935))) (node (node (node (lf 110511187435657) (lf 3375433) (lf 110511187435657) (lf 110511187435657)) (lf 15503646887) (lf 125907571875973) (lf 15638257893)) (node (node (lf 46731190542357) (lf 3391859) (lf 46731190542357) (lf 46731190542357)) (lf 4228243499) (lf 14832738445) (lf 140203773452463)) (node (node (lf 50031738724379) (lf 123156845821996) (lf 50031738724379) (lf 50031738724379)) (lf 101167352037526) (lf 136904298930391) (lf 208915598884956)) (node (node (lf 35736342700049) (lf 2031695) (lf 35736342700049) (lf 35736342700049)) (lf 69823216705583) (lf 140202833862815) (lf 3211535)))) (node (node (node (node (lf 1597573) (lf 3522845) (lf 1597573) (lf 1597573)) (node (lf 123708011454609) (lf 126459138850916) (lf 123708011454609) (lf 123708011454609)) (lf 140200551833775) (lf 123709890961617)) (node (node (lf 918828892453707908) (lf 3490133) (lf 918828892453707908) (lf 918828892453707908)) (lf 32438747504683) (lf 57729796874309) (lf 7181459499)) (node (node (lf 47832447000599) (lf 3506559) (lf 47832447000599) (lf 47832447000599)) (lf 62126769446957) (lf 132506252353741) (lf 141303419363505)) (node (node (lf 86322065875085) (lf 12214362166) (lf 86322065875085) (lf 86322065875085)) (lf 16711622809) (lf 6241869907) (lf 141304359002361))) (node (node (node (lf 10000343173) (lf 3522861) (lf 10000343173) (lf 10000343173)) (lf 55528357404677) (lf 141300197744825) (lf 13134568226422340206660)) (node (node (lf 5436088337) (lf 3408225) (lf 5436088337) (lf 5436088337)) (lf 26941055131685) (lf 8560262142083443769480) (lf 68726792429645)) (node (node (lf 7895918115861830975622) (lf 2031623) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 132503030833297) (lf 1744981) (lf 2072825)) (node (node (lf 6375612447) (lf 131954281152576) (lf 6375612447) (lf 6375612447)) (lf 103916399665325) (lf 53332555767837) (lf 9482770506747171700960))) (node (node (node (lf 1630343) (lf 3375425) (lf 1630343) (lf 1630343)) (lf 1368103) (lf 46734412161093) (lf 131407143297191)) (node (node (lf 1812127763) (lf 3359083) (lf 1812127763) (lf 1812127763)) (lf 6936768500368374268044) (lf 5436448781) (lf 62129856897071)) (node (node (lf 119307817394327) (lf 109961632350236) (lf 119307817394327) (lf 119307817394327)) (lf 846777897163456660) (lf 119311441649815) (lf 1153058409375531192)) (node (node (lf 14966841503) (lf 17047249022) (lf 14966841503) (lf 14966841503)) (lf 35738356244535) (lf 53332690001951) (lf 3449251))) (node (node (node (lf 1155085) (lf 3490121) (lf 1155085) (lf 1155085)) (lf 8486322024707295297670) (lf 8412670170696942895236) (lf 136904835915977)) (node (node (lf 86321931657363) (lf 3252619) (lf 86321931657363) (lf 86321931657363)) (lf 7449600047) (lf 647239) (lf 1974385)) (node (node (lf 102815008792731) (lf 12483723322) (lf 102815008792731) (lf 102815008792731)) (lf 12416639157) (lf 136903762043033) (lf 2089087)) (node (node (lf 87046200935750735069642768) (lf 125358553464916) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 96111964126363120197550110) (lf 9371954918371161129118) (lf 3326223)))) (node (node (node (node (lf 1597587) (lf 3522851) (lf 1597587) (lf 1597587)) (node (lf 2885984291) (lf 139653278580836) (lf 2885984291) (lf 2885984291)) (lf 9371810785588483047582) (lf 8302034753247350751392)) (node (node (lf 9961593105864873607174) (lf 3424599) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 10994736874783114616866) (lf 12101532530700077023300) (lf 16040943787)) (node (node (lf 84023517438318590189256710) (lf 1474695) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11216124826914795126800) (lf 123709085524113) (lf 9445818464107210014896)) (node (node (lf 121506572181645) (lf 16644489270) (lf 121506572181645) (lf 121506572181645)) (lf 11585104751532957843482) (lf 104576584825608357357961242) (lf 141304358969537))) (node (node (node (lf 13221601413) (lf 3359031) (lf 13221601413) (lf 13221601413)) (lf 12148056227) (lf 9445602264933595545776) (lf 13134568226422339960868)) (node (node (lf 11879456909) (lf 3539297) (lf 11879456909) (lf 11879456909)) (lf 59926672416781) (lf 12175328519692063703106) (lf 132507057873125)) (node (node (lf 18143619768341) (lf 17046757502) (lf 18143619768341) (lf 18143619768341)) (lf 132504104607889) (lf 1531274456545771540) (lf 2072805)) (node (node (lf 4228112407) (lf 13423370312) (lf 4228112407) (lf 4228112407)) (lf 106115557138605) (lf 68725718556749) (lf 3187075))) (node (node (node (lf 40133852274697) (lf 3506497) (lf 40133852274697) (lf 40133852274697)) (lf 10846928735012479320070) (lf 55531042086981) (lf 127558852591782)) (node (node (lf 10403094675) (lf 3309935) (lf 10403094675) (lf 10403094675)) (lf 8707709974640019669132) (lf 7315496973) (lf 110620845065368920025317422)) (node (node (lf 6789122479188201341064) (lf 126454307012636) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1396146124410372118) (lf 122060287959190) (lf 8389615675)) (node (node (lf 35736342749209) (lf 126457259802696) (lf 35736342749209) (lf 35736342749209)) (lf 35738356211759) (lf 105784551419033653416149022) (lf 3178761))) (node (node (node (lf 42334217805837) (lf 3260747) (lf 42334217805837) (lf 42334217805837)) (lf 11879637129) (lf 98530627489893313900199942) (lf 16712016101)) (node (node (lf 86321931657349) (lf 3375485) (lf 86321931657349) (lf 86321931657349)) (lf 16040468655) (lf 1695943) (lf 62129856913457)) (node (node (lf 120409073868947) (lf 13423247432) (lf 120409073868947) (lf 120409073868947)) (lf 106115288719513) (lf 119311307448473) (lf 1720444884831944766)) (node (node (lf 106113677910169) (lf 138552693194836) (lf 106113677910169) (lf 106113677910169)) (lf 106115691405471) (lf 53332690051105) (lf 3227927)))) (node (node (node (node (lf 872488965) (lf 3260711) (lf 872488965) (lf 872488965)) (node (lf 6644129827) (lf 16644964464) (lf 6644129827) (lf 6644129827)) (lf 1441187619047604256) (lf 9445746396616225063072)) (node (node (lf 1433759) (lf 3490139) (lf 1433759) (lf 1433759)) (lf 129205167038635) (lf 128107668906183) (lf 68726792478821)) (node (node (lf 118207768879251) (lf 13422878792) (lf 118207768879251) (lf 118207768879251)) (lf 12953460911) (lf 8265082710607389065360) (lf 9445818463007429755056)) (node (node (lf 8117414157133615939732) (lf 13087801408) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 104466222637226) (lf 122060556427418) (lf 141304224751857))) (node (node (node (lf 7231862348606289805445) (lf 3522871) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11611185285) (lf 9445602263833815416992) (lf 13208364209916567371846)) (node (node (lf 14026940553) (lf 3457381) (lf 14026940553) (lf 14026940553)) (lf 11068532857727317475340) (lf 1794243) (lf 130307497500845)) (node (node (lf 1261025489527685140) (lf 109961363914776) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 3691405331) (lf 14564368533) (lf 1876149)) (node (node (lf 10805829783) (lf 15033172035) (lf 10805829783) (lf 10805829783)) (lf 139101174472877) (lf 123709890977949) (lf 3260675))) (node (node (node (lf 9731907717) (lf 3227973) (lf 9731907717) (lf 9731907717)) (lf 12282290339) (lf 97926090784102505085681668) (lf 62129454243941)) (node (node (lf 15944596496403) (lf 3441009) (lf 15944596496403) (lf 15944596496403)) (lf 3288719399) (lf 14832738501) (lf 140203907735783)) (node (node (lf 7969822190145161560200) (lf 139648446742556) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105015642742935) (lf 123709622509781) (lf 8255266875)) (node (node (lf 53328528777241) (lf 139651399532616) (lf 53328528777241) (lf 53328528777241)) (lf 69823350956063) (lf 123710025195735) (lf 3195149))) (node (node (node (lf 95117487743109) (lf 3211601) (lf 95117487743109) (lf 95117487743109)) (lf 12416589961) (lf 7896134315035445444742) (lf 16175145161)) (node (node (lf 117108257235077) (lf 3473789) (lf 117108257235077) (lf 117108257235077)) (lf 12819226791) (lf 53331750395977) (lf 13577312605488510992432)) (node (node (lf 1286173) (lf 14362771542) (lf 1286173) (lf 1286173)) (lf 136901614297241) (lf 136904298930329) (lf 141304358887615)) (node (node (lf 106113677893785) (lf 131955757547606) (lf 106113677893785) (lf 106113677893785)) (lf 140200686117047) (lf 1585320401457250336) (lf 3424537))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3277083) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 106113677861009) (lf 131956428636256) (lf 106113677861009) (lf 106113677861009)) (lf 140200551866551) (lf 123710025179345)) (node (node (lf 112711552835717) (lf 3391829) (lf 112711552835717) (lf 112711552835717)) (lf 1044936280432230536) (lf 40136939708425) (lf 7315742763)) (node (node (lf 1237015) (lf 3408255) (lf 1237015) (lf 1237015)) (lf 62125695688749) (lf 62128917192721) (lf 132507192107185)) (node (node (lf 10478164982626875768844) (lf 2031796) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 12953526425) (lf 9150562459341049888920) (lf 140754602934462))) (node (node (node (lf 4630683653) (lf 3391789) (lf 4630683653) (lf 4630683653)) (node (lf 93469629776035) (lf 139654889193596) (lf 93469629776035) (lf 93469629776035)) (lf 175926222913568) (lf 6913024035)) (node (node (lf 5435957261) (lf 3318163) (lf 5435957261) (lf 5435957261)) (lf 1053944579064430763) (lf 7969930299079227113608) (lf 62129722662957)) (node (node (lf 118209782145171) (lf 15436144742) (lf 118209782145171) (lf 118209782145171)) (lf 16174686381) (lf 6107619411) (lf 811059)) (node (node (lf 2214846491) (lf 123158187999296) (lf 2214846491) (lf 2214846491)) (lf 106115557187765) (lf 68725718605909) (lf 141303956250817))) (node (node (node (lf 1122439) (lf 3277119) (lf 1122439) (lf 1122439)) (lf 99517413499013) (lf 1614019) (lf 131407277777095)) (node (node (lf 1204243) (lf 3424615) (lf 1204243) (lf 1204243)) (lf 130303739125901) (lf 5436448837) (lf 62129856929895)) (node (node (lf 84122774184073) (lf 100066027552796) (lf 84122774184073) (lf 84122774184073)) (lf 103915996881045) (lf 1540278906820018198) (lf 16711884985)) (node (node (lf 14966579355) (lf 2031811) (lf 14966579355) (lf 14966579355)) (lf 9298010295745849426076) (lf 53332690034775) (lf 3391749))) (node (node (node (lf 13490069641) (lf 3408201) (lf 13490069641) (lf 13490069641)) (lf 127005338427555) (lf 125907840311429) (lf 136905372803303)) (node (node (lf 46730922074117) (lf 3424627) (lf 46730922074117) (lf 46730922074117)) (lf 7449468971) (lf 15906480269) (lf 8855513644349823500462)) (node (node (lf 10404368998033204142098) (lf 16644407340) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 855785096552431766) (lf 123709622509721) (lf 1711436586065690716)) (node (node (lf 53328528744465) (lf 2031823) (lf 53328528744465) (lf 53328528744465)) (lf 69823216705567) (lf 140202699612375) (lf 3244303)))) (node (node (node (node (lf 1204359) (lf 3178785) (lf 1204359) (lf 1204359)) (node (lf 8265006124671624773776) (lf 131956697071716) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 140200551833759) (lf 123709890896033)) (node (node (lf 253969) (lf 3539285) (lf 253969) (lf 253969)) (lf 32438613270563) (lf 44535120437257) (lf 109412288176133265261609002)) (node (node (lf 47832446984211) (lf 3539327) (lf 47832446984211) (lf 47832446984211)) (lf 62125695672337) (lf 123709085556881) (lf 141303419347177)) (node (node (lf 121506572230805) (lf 109963377180726) (lf 121506572230805) (lf 121506572230805)) (lf 1531963) (lf 6241869851) (lf 141304359002305))) (node (node (node (lf 11074084997) (lf 3178801) (lf 11074084997) (lf 11074084997)) (lf 1315075282931302404) (lf 141300197744817) (lf 13134568226422340206628)) (node (node (lf 5436219409) (lf 3440993) (lf 5436219409) (lf 5436219409)) (lf 59926672416811) (lf 8560262142083443753096) (lf 68726792429613)) (node (node (lf 7896026205551489900678) (lf 2031751) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12953460881) (lf 51132995624981) (lf 2040037)) (node (node (lf 2080595991) (lf 16644571200) (lf 2080595991) (lf 2080595991)) (lf 103916399665309) (lf 68725987057741) (lf 9482770506747171569856))) (node (node (node (lf 1122313) (lf 3408193) (lf 1122313) (lf 1122313)) (lf 30239724199971) (lf 55530505183301) (lf 130857454854342)) (node (node (lf 5570224147) (lf 3457387) (lf 5570224147) (lf 5570224147)) (lf 8707709976289488486564) (lf 6241755205) (lf 69826572574767)) (node (node (lf 119307280507017) (lf 116558702215196) (lf 119307280507017) (lf 119307280507017)) (lf 1499191) (lf 122609976533143) (lf 8523849851)) (node (node (lf 1318945) (lf 116561655005256) (lf 1318945) (lf 1318945)) (lf 35738356244527) (lf 69825498701855) (lf 3514795))) (node (node (node (lf 24740152582149) (lf 3162443) (lf 24740152582149) (lf 24740152582149)) (lf 11879637157) (lf 8412670172895966150788) (lf 16712016103)) (node (node (lf 99516071190675) (lf 3449251) (lf 99516071190675) (lf 99516071190675)) (lf 11879702699) (lf 778319) (lf 62129856946257)) (node (node (lf 102814874558611) (lf 12886376512) (lf 102814874558611) (lf 102814874558611)) (lf 101717107974297) (lf 136904298930389) (lf 69826438225983)) (node (node (lf 88521357631641) (lf 126458065109076) (lf 88521357631641) (lf 88521357631641)) (lf 96114251522628260181950494) (lf 9371950412022486253726) (lf 3358995)))) (node (node (node (node (lf 1597603) (lf 3227941) (lf 1597603) (lf 1597603)) (node (lf 6644080675) (lf 131956831289446) (lf 6644080675) (lf 6644080675)) (lf 9371806279240076607646) (lf 9445746397716005191840)) (node (node (lf 1302673) (lf 3473751) (lf 1302673) (lf 1302673)) (lf 102816082665643) (lf 12101424440460528091144) (lf 130857723322538)) (node (node (lf 84023517546408279781031942) (lf 12214255623) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11879702701) (lf 132505178546321) (lf 8892402629997261095088)) (node (node (lf 121508719730837) (lf 138550679928886) (lf 121508719730837) (lf 121508719730837)) (lf 11585104749883086422042) (lf 14967087323) (lf 141304358904033))) (node (node (node (lf 11074183301) (lf 3408183) (lf 11074183301) (lf 11074183301)) (lf 15369281699) (lf 9445602264933595545760) (lf 1062977070777794724)) (node (node (lf 14026940557) (lf 3375461) (lf 14026940557) (lf 14026940557)) (lf 11068262641749675245580) (lf 1679555) (lf 132507057873069)) (node (node (lf 18143619768329) (lf 85772107743256) (lf 18143619768329) (lf 18143619768329)) (lf 8855301943827497320592) (lf 1531270608053633044) (lf 2072789)) (node (node (lf 6375596055) (lf 14228676692) (lf 6375596055) (lf 6375596055)) (lf 106115557138589) (lf 51132995575837) (lf 3195139))) (node (node (node (lf 9739988966106397196292) (lf 3522881) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 10847144907794593103878) (lf 46734412128261) (lf 1071984270166769830)) (node (node (lf 10403111059) (lf 3342703) (lf 10403111059) (lf 10403111059)) (lf 8707709976289488437388) (lf 100344827939109294114897932) (lf 110621361578709332567638062)) (node (node (lf 7969822190145161576596) (lf 131951865233436) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1396149973036613654) (lf 118761685827734) (lf 8523833451)) (node (node (lf 53330676293663) (lf 131954818023496) (lf 53330676293663) (lf 53330676293663)) (lf 35738356211743) (lf 105785658228184424664121374) (lf 3227913))) (node (node (node (lf 9887797112474236461060) (lf 3342667) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 15637815463) (lf 98531217785703672605851654) (lf 15638241481)) (node (node (lf 99516339658901) (lf 3391869) (lf 99516339658901) (lf 99516339658901)) (lf 11745452199) (lf 1827023) (lf 62129856716849)) (node (node (lf 981871590655615122) (lf 1474639) (lf 981871590655615122) (lf 981871590655615122)) (lf 136902151184567) (lf 136903762026649) (lf 1720444884026638398)) (node (node (lf 123705863954585) (lf 139652204838996) (lf 123705863954585) (lf 123705863954585)) (lf 140200686117051) (lf 1585320401457348688) (lf 3277079)))) (node (node (node (node (lf 2483101701) (lf 3326247) (lf 2483101701) (lf 2483101701)) (node (lf 87650737709102135901454371) (lf 138554572243056) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 175926223028272) (lf 6913040483)) (node (node (lf 1695903) (lf 3162463) (lf 1695903) (lf 1695903)) (lf 102816082649251) (lf 119310502125705) (lf 59930565189677)) (node (node (lf 100615985504407) (lf 14228185172) (lf 100615985504407) (lf 100615985504407)) (lf 16174686383) (lf 8855446076609906966672) (lf 1007715)) (node (node (lf 8117414157133615939724) (lf 109964048269376) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 104466222637210) (lf 1810525) (lf 141304224751809))) (node (node (node (lf 73735) (lf 3359035) (lf 73735) (lf 73735)) (lf 15369347237) (lf 565315) (lf 13208364209916567371814)) (node (node (lf 11879587985) (lf 3506533) (lf 11879587985) (lf 11879587985)) (lf 11068532859376786243596) (lf 1925315) (lf 9298240007368016167116)) (node (node (lf 1261021641035644936) (lf 16644243480) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 3959840803) (lf 1761367) (lf 1745077)) (node (node (lf 12819112095) (lf 15436636262) (lf 12819112095) (lf 12819112095)) (lf 139101174472861) (lf 123709890863261) (lf 3285391))) (node (node (node (lf 10268778629) (lf 3211591) (lf 10268778629) (lf 10268778629)) (lf 15503515811) (lf 97926681079912863791333380) (lf 57731273498697)) (node (node (lf 46730922074131) (lf 3457393) (lf 46730922074131) (lf 46730922074131)) (lf 4228259887) (lf 15906480325) (lf 132507192058031)) (node (node (lf 1269787) (lf 12081004588) (lf 1269787) (lf 1269787)) (lf 855785096552431766) (lf 136903762043093) (lf 2072701)) (node (node (lf 35736342732817) (lf 14362001487) (lf 35736342732817) (lf 35736342732817)) (lf 34638576148527) (lf 140202833862875) (lf 3244301))) (node (node (node (lf 95118293082253) (lf 3244369) (lf 95118293082253) (lf 95118293082253)) (lf 828759099600830600) (lf 8486430125394151096454) (lf 16712016073)) (node (node (lf 117110136316053) (lf 3506557) (lf 117110136316053) (lf 117110136316053)) (lf 16040452263) (lf 62127843418185) (lf 13577312605488510795824)) (node (node (lf 18143888187405) (lf 15033860192) (lf 18143888187405) (lf 18143888187405)) (lf 12953526453) (lf 136903761928345) (lf 141304358756543)) (node (node (lf 123705863938201) (lf 16644751446) (lf 123705863938201) (lf 123705863938201)) (lf 140200686117039) (lf 1585320401323032608) (lf 3490073))))) (node (node (node (node (node (lf 1204357) (lf 3326235) (lf 1204357) (lf 1204357)) (node (lf 123705863905425) (lf 16644833376) (lf 123705863905425) (lf 123705863905425)) (lf 140200551866543) (lf 123710025179297)) (node (node (lf 112711552966797) (lf 3424597) (lf 112711552966797) (lf 112711552966797)) (lf 1044936280432214152) (lf 57729796874311) (lf 7449960547)) (node (node (lf 30238247673875) (lf 3441023) (lf 30238247673875) (lf 30238247673875)) (lf 62126769446959) (lf 101553310987325458780586000) (lf 141303419363561)) (node (node (lf 88521223397525) (lf 16912908412) (lf 88521223397525) (lf 88521223397525)) (lf 16711688377) (lf 9150593986187708924056) (lf 1153061708313116862))) (node (node (node (lf 4630814725) (lf 3440941) (lf 4630814725) (lf 4630814725)) (lf 1351717) (lf 106115691421873) (lf 7181459491)) (node (node (lf 3288473609) (lf 3342687) (lf 3288473609) (lf 3288473609)) (lf 1053944579064422562) (lf 8560226109437932765320) (lf 68727060930637)) (node (node (lf 118209782210711) (lf 16107044871) (lf 118209782210711) (lf 118209782210711)) (lf 106114751766673) (lf 5839151123) (lf 679987)) (node (node (lf 2214846487) (lf 125357211287616) (lf 2214846487) (lf 2214846487)) (lf 106115557187757) (lf 53332555767885) (lf 141303956119745))) (node (node (node (lf 1237127) (lf 3326271) (lf 1237127) (lf 1237127)) (lf 125905692565637) (lf 1630403) (lf 131407277777063)) (node (node (lf 1543675923) (lf 3457383) (lf 1543675923) (lf 1543675923)) (lf 103915460010125) (lf 6241787981) (lf 69826572574827)) (node (node (lf 119307280507029) (lf 105563585773596) (lf 119307280507029) (lf 119307280507029)) (lf 12685058213) (lf 1540282755446259734) (lf 141303956185305)) (node (node (lf 12819095703) (lf 16913031292) (lf 12819095703) (lf 12819095703)) (lf 9298023808193998979228) (lf 69825498701915) (lf 3416479))) (node (node (node (lf 13490135177) (lf 3424585) (lf 13490135177) (lf 13490135177)) (lf 127005875298467) (lf 8412670172896167502018) (lf 132506789404873)) (node (node (lf 46731190509573) (lf 3506547) (lf 46731190509573) (lf 46731190509573)) (lf 4228243495) (lf 8707854109071898083468) (lf 9372026984762365821102)) (node (node (lf 10404369013426501148690) (lf 139649520484396) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 104465886920854) (lf 136903762043081) (lf 208915598770268)) (node (node (lf 53330676293657) (lf 117661971955796) (lf 53330676293657) (lf 53330676293657)) (lf 69823216672815) (lf 140202699579551) (lf 3260687)))) (node (node (node (node (lf 1335431) (lf 3359011) (lf 1335431) (lf 1335431)) (node (lf 1335331) (lf 16644866148) (lf 1335331) (lf 1335331)) (lf 7084410014100092207262) (lf 123709622460577)) (node (node (lf 385041) (lf 3359063) (lf 385041) (lf 385041)) (lf 58826892337187) (lf 57729259970569) (lf 16040960235)) (node (node (lf 47832447049751) (lf 10201653272) (lf 47832447049751) (lf 47832447049751)) (lf 62126769446929) (lf 132505178579089) (lf 141303419117745)) (node (node (lf 88521223348365) (lf 116560447045686) (lf 88521223348365) (lf 88521223348365)) (lf 11585104751532957909034) (lf 6376087579) (lf 141304358969585))) (node (node (node (lf 13221568645) (lf 3211569) (lf 13221568645) (lf 13221568645)) (lf 1315106069256880132) (lf 141300197744801) (lf 13134550210374361710628)) (node (node (lf 9731940489) (lf 3490145) (lf 9731940489) (lf 9731940489)) (lf 26941055082509) (lf 745549) (lf 59930162339885)) (node (node (lf 7896026205551422750854) (lf 16912539772) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 16174817457) (lf 51132995510293) (lf 2040021)) (node (node (lf 4228112411) (lf 138551351017536) (lf 4228112411) (lf 4228112411)) (lf 103916399599773) (lf 53332555702301) (lf 9482770506746634698944))) (node (node (node (lf 13745036271621) (lf 3440961) (lf 13745036271621) (lf 13745036271621)) (lf 56628540137507) (lf 55531042054213) (lf 130857454854310)) (node (node (lf 82814444134824463330082835) (lf 3211631) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8707655931444491223180) (lf 7315497029) (lf 69826438324327)) (node (node (lf 88520954912905) (lf 117658213859356) (lf 88520954912905) (lf 88520954912905)) (lf 1396149973036711974) (lf 122060287959238) (lf 8389615723)) (node (node (lf 18144022470681) (lf 117661166649416) (lf 18144022470681) (lf 18144022470681)) (lf 35738356244511) (lf 69825364451415) (lf 3522821))) (node (node (node (lf 24740957921293) (lf 3195211) (lf 24740957921293) (lf 24740957921293)) (lf 11208532105) (lf 1630279) (lf 15638257865)) (node (node (lf 117108257235091) (lf 3187075) (lf 117108257235091) (lf 117108257235091)) (lf 11879702695) (lf 909391) (lf 62129856946225)) (node (node (lf 120409073885339) (lf 1474627) (lf 120409073885339) (lf 120409073885339)) (lf 136901614297269) (lf 123709622493337) (lf 1720444884832075870)) (node (node (lf 106113677910173) (lf 131955623329876) (lf 106113677910173) (lf 106113677910173)) (lf 106115691405495) (lf 1843297) (lf 3195157)))) (node (node (node (node (lf 873787397950718084) (lf 3309861) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 2886000675) (lf 16644882534) (lf 2886000675) (lf 2886000675)) (lf 1581121) (lf 9445746397716005126304)) (node (node (lf 1433745) (lf 3490135) (lf 1433745) (lf 1433745)) (lf 102815948431523) (lf 12101532526851584983048) (lf 1941613)) (node (node (lf 87421443301523) (lf 12214919222) (lf 87421443301523) (lf 87421443301523)) (lf 106114751783085) (lf 132506252353681) (lf 9445818464107209818288)) (node (node (lf 6936696433977169445004) (lf 117660227125306) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 94905178124557991190806554) (lf 14832853147) (lf 141304358904001))) (node (node (node (lf 13221666949) (lf 3424567) (lf 13221666949) (lf 13221666949)) (lf 99517413499043) (lf 9445602264933595480224) (lf 1892455)) (node (node (lf 10805715081) (lf 3391845) (lf 10805715081) (lf 10805715081)) (lf 11068532859376786292772) (lf 1794253) (lf 132507057823949)) (node (node (lf 18143619751945) (lf 12080840728) (lf 18143619751945) (lf 18143619751945)) (lf 3959873587) (lf 12544200348022960848916) (lf 2072757)) (node (node (lf 6375858207) (lf 14362001475) (lf 6375858207) (lf 6375858207)) (lf 139101174472885) (lf 68725718556701) (lf 3227907))) (node (node (node (lf 9740205138888510980100) (lf 3547567) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 10847144912193109417990) (lf 55530505150469) (lf 130857387475110)) (node (node (lf 84672462880915) (lf 3375473) (lf 84672462880915) (lf 84672462880915)) (lf 1433647) (lf 14027432133) (lf 132507192090855)) (node (node (lf 7969822186296669536392) (lf 16644276252) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11437260579116744491030) (lf 999917878962077846) (lf 8523833435)) (node (node (lf 18143888220177) (lf 16644636744) (lf 18143888220177) (lf 18143888220177)) (lf 69823350956087) (lf 105785658228184424395685918) (lf 3326217))) (node (node (node (lf 9887797121270329483268) (lf 3457357) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12416508041) (lf 98531217821735768159698950) (lf 136905372803273)) (node (node (lf 117108525703317) (lf 3416479) (lf 117108525703317) (lf 117108525703317)) (lf 12819226795) (lf 1958095) (lf 62129722499121)) (node (node (lf 981886983952629915) (lf 1695924) (lf 981886983952629915) (lf 981886983952629915)) (lf 12416639129) (lf 136904298930377) (lf 14093884496544365527102)) (node (node (lf 123708011454623) (lf 125358687682646) (lf 123708011454623) (lf 123708011454623)) (lf 106115691372719) (lf 12986944728738600452128) (lf 3375385)))) (node (node (node (node (lf 2483134469) (lf 3244331) (lf 2483134469) (lf 2483134469)) (node (lf 11208532131) (lf 139654083887216) (lf 11208532131) (lf 11208532131)) (lf 175926223028256) (lf 7181475939)) (node (node (lf 927837191354318982) (lf 3211615) (lf 927837191354318982) (lf 927837191354318982)) (lf 129205167022243) (lf 128107132035269) (lf 68726792478765)) (node (node (lf 118208171548823) (lf 14362001415) (lf 118208171548823) (lf 118208171548823)) (lf 132504104607919) (lf 5839167571) (lf 1007699)) (node (node (lf 8117414155484147122316) (lf 13893107776) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 855787295844155546) (lf 53332555817045) (lf 141304224686273))) (node (node (node (lf 188423) (lf 3391803) (lf 188423) (lf 188423)) (lf 12148056197) (lf 581699) (lf 13208337187768711561254)) (node (node (lf 14027071633) (lf 3539301) (lf 14027071633) (lf 14027071633)) (lf 103915728511147) (lf 1925339) (lf 9298240007368015970476)) (node (node (lf 1261025489527685128) (lf 138548666662936) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 3959840787) (lf 1540282755446358086) (lf 1135043460841767092)) (node (node (lf 14966595743) (lf 16107044931) (lf 14966595743) (lf 14966595743)) (lf 103915996946589) (lf 9298167940976811344076) (lf 3293443))) (node (node (node (lf 13490004101) (lf 3227975) (lf 13490004101) (lf 13490004101)) (lf 12282355879) (lf 112713432342661) (lf 62129454243913)) (node (node (lf 46731190509587) (lf 3482023) (lf 46731190509587) (lf 46731190509587)) (lf 7449485359) (lf 13758931085) (lf 140203907735727)) (node (node (lf 32437673631771) (lf 116559775957036) (lf 32437673631771) (lf 32437673631771)) (lf 104465954168998) (lf 119311441764505) (lf 1711436586065690716)) (node (node (lf 53328528777233) (lf 15033172047) (lf 53328528777233) (lf 53328528777233)) (lf 34638576148511) (lf 140202833862871) (lf 3326221))) (node (node (node (lf 112710479126669) (lf 3342673) (lf 112710479126669) (lf 112710479126669)) (lf 1044936280432230564) (lf 8486466157489704943750) (lf 9150666052579048063176)) (node (node (lf 99516339626117) (lf 3539325) (lf 99516339626117) (lf 99516339626117)) (lf 16040583343) (lf 62128917192781) (lf 13577312605488242360368)) (node (node (lf 10478164982626875818004) (lf 15302295652) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 106115288703129) (lf 9150593986187843240136) (lf 140203773386943)) (node (node (lf 106113677893777) (lf 138552827412566) (lf 106113677893777) (lf 106113677893777)) (lf 140200686117023) (lf 123710025212121) (lf 3522841))))) (node (node (node (node (node (lf 1335429) (lf 3391773) (lf 1335429) (lf 1335429)) (node (lf 123708011454617) (lf 138553498501216) (lf 123708011454617) (lf 123708011454617)) (lf 140200551866527) (lf 141302345490593)) (node (node (lf 918820095555379332) (lf 3473749) (lf 918820095555379332) (lf 918820095555379332)) (lf 1400875) (lf 57729259986953) (lf 7449960491)) (node (node (lf 30238650343447) (lf 3473791) (lf 30238650343447) (lf 30238650343447)) (lf 35737416605713) (lf 101553901283135817486237712) (lf 141303419363537)) (node (node (lf 103914654638235) (lf 17047126142) (lf 103914654638235) (lf 103914654638235)) (lf 136902151184537) (lf 6376104027) (lf 140203706269886))) (node (node (node (lf 78582687194285503361908741) (lf 3457325) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 55528357404707) (lf 141300197744829) (lf 1876069)) (node (node (lf 3288604689) (lf 3375457) (lf 3288604689) (lf 3288604689)) (lf 1417261) (lf 8560262138234951729288) (lf 68727060930605)) (node (node (lf 6715326495144419672198) (lf 16107233392) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 132504104607917) (lf 102157552558725185994768402) (lf 1666398938913718322)) (node (node (lf 4228128799) (lf 126456722931776) (lf 4228128799) (lf 4228128799)) (lf 106115557187741) (lf 68725987057749) (lf 141303419248833))) (node (node (node (lf 1368199) (lf 3350935) (lf 1368199) (lf 1368199)) (lf 8412526040113556504708) (lf 1613893) (lf 128108608413863)) (node (node (lf 1812111379) (lf 3506535) (lf 1812111379) (lf 1812111379)) (lf 130304812884133) (lf 7315529805) (lf 69826572574823)) (node (node (lf 88520954929289) (lf 10469531676) (lf 88520954929289) (lf 88520954929289)) (lf 12148056213) (lf 122610110881991) (lf 141303956054201)) (node (node (lf 14966579351) (lf 17046683715) (lf 14966579351) (lf 14966579351)) (lf 1564735) (lf 69825498701911) (lf 3424517))) (node (node (node (lf 7379382255801213173892) (lf 3457353) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 127005875364007) (lf 8412634141899923931268) (lf 16175145191)) (node (node (lf 10182728842672787832836) (lf 3539315) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 7449468967) (lf 663631) (lf 9372022478413690945710)) (node (node (lf 87421711769747) (lf 12215287862) (lf 87421711769747) (lf 87421711769747)) (lf 106115288719541) (lf 119311441666201) (lf 17249050861)) (node (node (lf 53330676293649) (lf 123159530176596) (lf 53330676293649) (lf 53330676293649)) (lf 69823216672799) (lf 8265145767599913156766) (lf 3293455)))) (node (node (node (node (lf 1335443) (lf 3457315) (lf 1335443) (lf 1335443)) (node (lf 2617548835) (lf 138553766936676) (lf 2617548835) (lf 2617548835)) (lf 9371810785588751483038) (lf 9445746397716005191888)) (node (node (lf 253959) (lf 3408215) (lf 253959) (lf 253959)) (lf 58827831877675) (lf 57729796874249) (lf 15906726059)) (node (node (lf 84022336846697872777953286) (lf 1474567) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 11215908654132681342992) (lf 132506252353737) (lf 9445818464107210014928)) (node (node (lf 103914386137229) (lf 117659958689846) (lf 103914386137229) (lf 103914386137229)) (lf 11585104751532957909018) (lf 6107586587) (lf 141304358969569))) (node (node (node (lf 10000375941) (lf 3309873) (lf 10000375941) (lf 10000375941)) (lf 11611185315) (lf 7121298999747529801888) (lf 13134568224772871192612)) (node (node (lf 10805715085) (lf 3514795) (lf 10805715085) (lf 10805715085)) (lf 59926672416805) (lf 876635) (lf 68726792233005)) (node (node (lf 1253401) (lf 17046683655) (lf 1253401) (lf 1253401)) (lf 16174686353) (lf 1531274456545771588) (lf 2039989)) (node (node (lf 6375596059) (lf 139650862661696) (lf 6375596059) (lf 6375596059)) (lf 139100906021021) (lf 68725987057693) (lf 9482761497348356702400))) (node (node (node (lf 40133852209157) (lf 3473729) (lf 40133852209157) (lf 40133852209157)) (lf 56628540203047) (lf 55530236715013) (lf 1071984270166769830)) (node (node (lf 10134659219) (lf 3285391) (lf 10134659219) (lf 10134659219)) (lf 8707709976289488486540) (lf 5167947789) (lf 69826438291503)) (node (node (lf 119309428072601) (lf 123155772080156) (lf 119309428072601) (lf 119309428072601)) (lf 1396149973036711958) (lf 999917878962077846) (lf 8389615707)) (node (node (lf 35736342749213) (lf 125357748158536) (lf 35736342749213) (lf 35736342749213)) (lf 69823350956091) (lf 69825364418591) (lf 3547567))) (node (node (node (lf 24740957888517) (lf 3244363) (lf 24740957888517) (lf 24740957888517)) (lf 15637733541) (lf 56630687899719) (lf 16175145189)) (node (node (lf 99516339626131) (lf 3219847) (lf 99516339626131) (lf 99516339626131)) (lf 12819243183) (lf 1712335) (lf 62129856913489)) (node (node (lf 120409073901723) (lf 1597620) (lf 120409073901723) (lf 120409073901723)) (lf 12953526455) (lf 136903762026697) (lf 1720444884832075838)) (node (node (lf 123705863954589) (lf 16644735060) (lf 123705863954589) (lf 123705863954589)) (lf 106115691405487) (lf 53332690051153) (lf 3211543)))) (node (node (node (node (lf 1089541) (lf 3227943) (lf 1089541) (lf 1089541)) (node (lf 6644097059) (lf 138553901154406) (lf 6644097059) (lf 6644097059)) (lf 35738356162593) (lf 9445746397715736690848)) (node (node (lf 1302663) (lf 3539287) (lf 1302663) (lf 1302663)) (lf 129204227498147) (lf 12101532530700077006856) (lf 68727060930667)) (node (node (lf 100615582834835) (lf 12886007872) (lf 100615582834835) (lf 100615582834835)) (lf 132503030849709) (lf 8855446076609906966728) (lf 9445818464106941382832)) (node (node (lf 8117288054694580748428) (lf 16644522042) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 105015911211163) (lf 14967070875) (lf 141304358772929))) (node (node (node (lf 13221798021) (lf 3506487) (lf 13221798021) (lf 13221798021)) (lf 12148121765) (lf 9445602264933327044768) (lf 61029808136231)) (node (node (lf 11879456905) (lf 3424613) (lf 11879456905) (lf 11879456905)) (lf 11068532859376786292748) (lf 1925325) (lf 132507057627309)) (node (node (lf 10330320810210796666888) (lf 13087473688) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 3691405347) (lf 1531274456545656852) (lf 1876181)) (node (node (lf 10805829787) (lf 14362894422) (lf 10805829787) (lf 10805829787)) (lf 106115557073053) (lf 123709890978005) (lf 3252619))) (node (node (node (lf 84122371432581) (lf 3178821) (lf 84122371432581) (lf 84122371432581)) (lf 11745419427) (lf 55531042021381) (lf 1908841)) (node (node (lf 1220629) (lf 3408241) (lf 1220629) (lf 1220629)) (lf 3288719403) (lf 15906513101) (lf 140203907735787)) (node (node (lf 7969822190145161576584) (lf 138548935098396) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105015777091735) (lf 122060220711062) (lf 8523833403)) (node (node (lf 35736342732825) (lf 138551887888456) (lf 35736342732825) (lf 35736342732825)) (lf 69823350956079) (lf 105785658223678075989245982) (lf 3178765))) (node (node (node (lf 86321394720901) (lf 3178833) (lf 86321394720901) (lf 86321394720901)) (lf 11879620745) (lf 127008023060679) (lf 16712081641)) (node (node (lf 99516071190661) (lf 3441021) (lf 99516071190661) (lf 99516071190661)) (lf 16040452267) (lf 1712209) (lf 13577312605488510992464)) (node (node (lf 981886983952621714) (lf 14228553812) (lf 981886983952621714) (lf 981886983952621714)) (lf 16711622839) (lf 123709622395033) (lf 141304358887647)) (node (node (lf 88521223381137) (lf 126458199326806) (lf 88521223381137) (lf 88521223381137)) (lf 106115691372703) (lf 1585320401457348640) (lf 3408153)))) (node (node (node (node (lf 4630618117) (lf 3309867) (lf 4630618117) (lf 4630618117)) (node (lf 11476967587) (lf 16913465468) (lf 11476967587) (lf 11476967587)) (lf 1441187619047604256) (lf 6778806307)) (node (node (lf 1187857) (lf 3244383) (lf 1187857) (lf 1187857)) (lf 837765199746654370) (lf 128107668906181) (lf 68727060930661)) (node (node (lf 118209782161559) (lf 14362402902) (lf 118209782161559) (lf 118209782161559)) (lf 12953460909) (lf 6107603027) (lf 1007667)) (node (node (lf 8117414157133615890572) (lf 116561118134336) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 103366643761306) (lf 68725987057755) (lf 141304224555201))) (node (node (node (lf 319495) (lf 3440955) (lf 319495) (lf 319495)) (lf 15369412773) (lf 680003) (lf 13208364209916567142438)) (node (node (lf 14027202705) (lf 3359079) (lf 14027202705) (lf 14027202705)) (lf 130303739125925) (lf 1053962173398220994) (lf 9298226494919463764140)) (node (node (lf 1261025489527668744) (lf 94568469331996) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 12685090997) (lf 12617996332616565440534) (lf 17249018041)) (node (node (lf 10671579287) (lf 16107724912) (lf 10671579287) (lf 10671579287)) (lf 9298023808194401697948) (lf 9298154428528259072156) (lf 3326211))) (node (node (node (lf 10268844169) (lf 3342663) (lf 10268844169) (lf 10268844169)) (lf 15503581351) (lf 117111478853765) (lf 62129454227529)) (node (node (lf 15944596496389) (lf 3359091) (lf 15944596496389) (lf 15944596496389)) (lf 3154468903) (lf 15906611405) (lf 140203773485287)) (node (node (lf 32437539397651) (lf 117659287601196) (lf 32437539397651) (lf 32437539397651)) (lf 104465954168982) (lf 123709622509769) (lf 208915598884972)) (node (node (lf 53330676293661) (lf 16107044943) (lf 53330676293661) (lf 53330676293661)) (lf 69823216705591) (lf 123710025162911) (lf 3162383))) (node (node (node (lf 112711552868493) (lf 3227987) (lf 112711552868493) (lf 112711552868493)) (lf 1044931881714614408) (lf 1646665) (lf 1925227)) (node (node (lf 7822122132367603810436) (lf 3359103) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1450033) (lf 62128917192777) (lf 13577312604388730732592)) (node (node (lf 10478164982626875817996) (lf 15436513382) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 12416622745) (lf 8265118743802991411352) (lf 140754603065566)) (node (node (lf 123705863938193) (lf 139652339056726) (lf 123705863938193) (lf 123705863938193)) (lf 105015911309487) (lf 123710025212113) (lf 3195163))))))
set_option maxRecDepth 524288 in
private def p2486810 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f9e33b87990e912f963a88be38b5e1d825f0c37b069121ce43984b097bf14745e24bdd86e60d7a5edc72f130d0db61b6835e97b3154424d855697ab2f5412e836097af09741ae4bd5813a06ec1af4bd38b4e14743a88bd1978a2d043b04bcf87660d225e6c8b90c552f2e28e844d15c314cc5708628979315ec33d8bc780ca129a5e2c5a70a61294e5298bae978719d42ba8748978311dc3254bbf8e3a14c25dec107020a29325ddc24906c129a62268a6897731d8c5dbcb410a612ed645b8628975b19dc3388bad14392ece3af8bb195361bfa5d7c109069d2eb634f8a10975711bc31e4ba984b22a9a51bc325062a0272187c30f146e02425d3c8b90c512e960ec85fa95db18e4360871495bb1d7445ccaed11711fee56e87fa8ffb1a7c3af47f991d61fe23e7c7cf0ff91f863f08090974711bc5d0c61b0c712e7e048887711da1f7a418c1d701c220c2175c2eb05452e76130835c973713fc2fd4b99849211b43284b9782460d82437c86f09612a0e0eb841c91072a0c4414b958a3a14ba534c61b0c51237e30d851d0a6629a4440890111bd2e4e08f85529723079409c4b8f8b8217d25c6c44d15992e2e2d48b89889a14da5c3c11f06bd2e16081837706bd2e0e08f8b8186ea0d7a0a3c14704f521c612c835c8f7712c43dd887096ff02141694b7d85e608841524a7983e629e25bdc11f06c12dde18486a716ed2de658b875e96ef1d441e4875f16eb297420d4b73807a00fc1a8488d920222325b8c3ed07351656068859502e52d76101832b16b92dbe04883eb10871f94467884296db02ec04e4b6b8daa192a2ecc5d90a992da608d809c96cf0f5420d4a7f94fe20ea5b2ca5111e12d8e18d809c96c319e438c4b5f86620c7404e4b5d870610da435c51301391ec63d8886b09612d6e36385c70ee52d661a7834d0216093c1268a4c96af140c37f4b5588fa19b423c4b538736165c3c34b518e961d7a5a7c51d0a812d361248261142a2d2e30d863a96931d5c1c64b478e3e1dc25a2c2fb05e20a0a5a1c75107921d8452e841e968323dc442c8eb11092cfe18f8b22967b0f7c1a74b3b8e3e1d8259cc16908020e6a594c29316512cde17c828295d70dec5754b358a3e168c29a4b3388ee155a598c16b01a92cbe43684b0965b0cd41e4838e96570ea41cd4b2987fe0e62593c405080e0272592c5dd0f052c8e117827a87e30fbc1f84b218b8e1dc2582c1b707360e7c0dd8b04963f1cd450f4b1d88060d7a58dc25d07fe0d6a58cc3890cf62c1a58bc771162b23fc4784b1387f60ff404e421d850608741424b118b4e17ea587c3ed06bd2c3614a82ca96170c6c1414b09864608ec1424b078af61d22582c2f501392c0e1198280900f23d44034b018d2a1c4a57fc23706460a1257ec40b06bd2bee130828095f311dc2a94af78e961aac3af4af594aa18f2579c3c707412bc63a8876095df1c743b048278576209c3af4aed91ba23e2575c31f046e0a12574c25906c12b9e1fc878095cb0054571c443088a129a1f8c3f101392b8645c88dd110d2b6612e8ad895bf09641ad4add915e23ea56dc2ef0376027256cc3f506b52b5e18c825d050520263e78808904f23e446e882695ab0c6404e4ad391ae22d647a88b495a30a14141821d048d2b3e1f9839a8f8b1f1445485fa89ab12a425384d508d51f263e488aa959b14742994acb8b6a1d8a564c4770ca11ffe47787fe904723d44114a9d953a220a563c31f046e0dec13d4ac58ae203b40aa49b393660052561c50f09512b061c4837f13052afe2bd857113dd2af61c48383135528c64d88919146122de47588b695771f244428536957325ac4c28ab78f36260a55ac57b0ace27ea559c32d0e2d2066467881895631db4557c8ff114d2ab60e1817295570f7c3b84831869e04e441889010fe92aa604884b10fc223bc4364aa786ba0d840e28128954b29742114aa390a222b645788ac954317dc54fc8f3153b23d44544a9b94b6235a54cc8ff11a9230e47588c2952f045c1af48398f9e20e254ac5a903be17da47fc90111fd2a4e46188eb12092a460df80d3024d2a3e2e0876c951b241441ac8eb10692a2e130865095131504543c905150b23ac4484a8391ea1fda540c7270ec2237c53fc90111e129f62da876094f708941424a79840a0272520c3f9148129de46f872694eb14742da85308fa3024402a87df11da1f42539c07b05a51fa642f87c181221f043f44a718b5e17da49cc05f127129be110826894830e0c1fe832d013a017c5204a6d865e017c1414a6b94ca2752534c51d0e4d299e2b489cc8f971f2c4444a658e5e25c2531c6770e31297e0f28a5e94c3297420e4a5f883a1d8452ec84b14b723d44794a598a2a185252bc37b0861295645988bf920222fa529c84914a324044184a4f830605f4037815f02ba293600180910f6623bc3f04a4b830605f403a815f0fb61ede00187b58f6e1ed2524c8dd1171214e3e78852948f23d44414a45800612c43da88e910dd290e25e85be94830a0c142821d04d128fe3a8875e947b145419787168f7f000c3e087be947720c41a74a3981220c4451bc7df11da20aa51ac1ff03de0272519c6dd0f0128c6118823d002928be3338261050528b63978980897712ec00a4a2b8e460d32514c1090a85289e12786c90c75289627e85ad0bf516862d085c30bed) (q (ReplayFast.packedGroup 6 0x2443f2881f10060a440b18394937717142e58aa8936f0a2c31187e29367148408280cc9363148429849998026004400488ae92df004c0088009118924de546876e926303f407788c8925b1a1c04888d10da1249e27e8aa8924717043c1491f80260044464491b8512293248cc729122f1cbc4c247e989d21fa423a490d8b5e077c0be4901837e034c09648f5875a01ec16448ef937227744908a4c91db14543c9861891d70c1434b8aa891d314543c9871891cf0eb453948e58f822292470c0d107350b0e20183a0857f0b0c15f803891bb23741cd4315874a0c5419288e091c7187453b48e187e202740b4839c91bb05c425c409b87f6290204bc097013500564938014919f24b446748cb921a232a464c92b1191231648b88c4915f244445748db923626ca451c91f1145226e491889a913324c444c48479232211a278c4f116a911160248444897f011c537447d89e211f223cc4f108f111ee278847a88eb13a423a447389d211ca238c4e908e111d621e847488e710f42394471887a11c2009c013097d002600484be8023004425f4015937e0052467c9c50029232e49b80149193270c00a48c593320052457c96f0029228e4db8014913726ec00a489993920052423c9b1002912e625c8014888b111400a44b389660052221c4430029211642388449037211c40d4805908e20123eec8470fb91f5642387d48123228c04840039146000a3dcc8cf0f71149e4748526902f23a440b481391d2204a3f8c8e90fe12176474885c912b23bc59747b391de1eca3f6c8ef0fd91f6647787d88f9b23b43e6485591da226a10dc8550435009e42a802690532154414480d91d620323e1c8eb0f85219647588648fd723d43f547bd91ea1ef241ec8f510791646457859090ff22bc44a4869915e21a23f3c8dd0fcd134e46e84d28fbf23743ef487591ba236a433c8dd1189204646e88668d17240434547e392021f8a066c90101991c9e4728726901f239c393480d91c61c9a3f5c8e10e4d1a2e464868a8fcf232c345459191321642293c87f0a4d134e43a84d28437204410d47e3901a086a3efc80f043503363f580cc81231f9c04847cd8fbe02423e3c7e30121009e3e680268f871f1c01347bd8f86009a001c7bd00051ee63dc8002960b308c6164ae3807a2ef2258c4ed0961026e04d8b0489ab2b8c26a47d180761f42602c67918092d562228b54967b0cd459e4b098cde2c2256bc36f15ad094601f8250821f00f40874253807e094a12ac03f04a9149e21f85268da713b4369450789ce141a22dc43b08b51b4627686d08baf13ac2eb45d189d617422e9c4eb0ba5116621d845880ab00ec02a40538076014a23ac04108e911ce020847288e30104238450589ce14122eac4eb0ba9044e01e8112822300f408846db8cce1b6a5e1c4030f0d14663d08bc280cf010c03344ef89de146228dc4ef0a35145e277851682530114094412d808a04b2093c045024d04ae022812a94df0bcc53746e389ea1b8a134c04704d117a627985e888cb110c23244678886119a234c44308d11b9627a86e48bd713cc2f545e789e6179a23ec44508f911e622284788dcf13d4373447b888a11ea5f8c2f7181916560218bf08317062c2ca4a91808a2a42643c3f90f2a10da5a5c6c7169532165df8760990717743094bc78a3a04242a0484388ee2f1a3f2c7e501210fa642183e88f671ecc0014c8180b209ea420c855108120ee480883a95b702ec56d4c7f82460d7a63ec16b073529de4808a76862f0ca418b809c98f7040c124835098f30a4c1cc4c77852a0e6263ac4470a5d21b614b822290030c8404e47b582c6000c3da8800896312c4368886d11de2332639c5770a1e1842638c397059131be02d815698db017c612815909c200bc0444c6b8b821532634c12506bd319e2ee8786982f0dd460b4c658a3a318e5db876098c3047c2a74c5f813a3176022804706b5316e1d68c4e98b31e4c3c04c57813e2aa262ac05f02a1314e0b9839a98a3173c2e68aa89017202c04844818be6120429e480b8fbe23b44054c4f85320e6251dc901147531363a587608aab11dc2aa4843908602423f2c8cf0fc9312e2e38bfc987301ec0ca4c2d985a30e2235c44308d5312633286d90e2d16fe0bc85be988f01ec622c0630181310e1c18438988311dc2a64c3f8e3a1d7261ec1190aa130ee28e85308ca713d4278865298731c5c38c84df0d1a12fa61bc033020130d60e2809c951f1b045474c3381ae30c6032815887eb0fdc1fa809c985f17742a64c2d888611142504c2b86562b52614c40908160272613c11f02ad309602f80c0948712dc5214c1588163052611c4f509de1c5a610c761183f1c742974c1d8a3a150a60dc6ab0d4e282a60cc25f0dc2193260bc35d04ba027460ac11b06bd304e1308362982309841b04c0f820617042a84c0d8d220a82605c22f052a0b22604c22f04b6301e14a82228db7097c36d864c980b0cbc601c0630505300629185c30a792ffe47b875c97fb1d2c3b8485991d221625fdc5a70ec92fe6130864d0ef20d725fbc06505052fd608185428fa723a43e94bf38af619ec03284aa9113222445788fb0ec92b6636c864a912317dc3e4c7c9112123ce1b78ad88f8b1f144794bf1816a00a40a6806697df15842a84bed97b628825f5c72b14212fa63a487290f59) (ReplayFast.packedGroup 6 0xc8c5bf4dcf86fe0d226e6c1ed013921ae6248dc910d5372e2ee87930efd372636c877f03921e026e3c4f70e2d371633c87169b87018c2524c3f94b6291c61f852e8f8b1f143b24dc1962a1dba415c24905011a961e883d30f821f3441586a50b3e16ac6c38873062236fe3a6869d0ebd1a963e6882b0ec21d943a6874f0d4a2aa435783109b7b07942114dbb89061f426dcc8a10bad326632c8c989b6f1a7c5a84db591722d42577ca5b148e169c5778bc49b67025403348eb861a1a9635288ea9b6307946d7c5a70bed36b63928542955f1dc455785f69b571dbc54683529b5304242378c1c95a71a7c5694da781b6038c3d94da58b462aa24e4c9c9092d368e06c87b6993329043638c989b43072c68f4c8d8c5232342484ba78eca1c845d34d9f8cee1e8c3a448358d4a1d922f8c74b106620d452d89050ec217c45fe4d9d9182366e523852e9b33072c2174d718d8e35c23e4c7c90be5365e2e485c31551365643388869b2722fc68dc5c11a3536462d78bb09b1f1cbc4b44a3783fa07b41fa8a3697632ec43b24d8d8cd62a2a6c5c71b0eb9362605e84a29b0b19dc3a446978d2e36126c3c30511d62aa46c2c74d0ebd1b1636586c515512f4628e85a717a1360e3a58aa195421d826c0c02900660a026bfc02d006e0a026bec1d914e135ee3bc8d7985fa103a6bbc84b1aeb296c3b24d738d3e197c5d94d71948235be549863e9adb22b4240852e953f1d7454f85f28f931f2429e4ba18cb21b1c5d04b4b8cb22d2a5d1c6c7174535ae45c87649ad32d441ea8a609acf128c22386289acb1b6432a4d639a7215126b0c90314b62d4251bca370861357e2a9854d038e033c0934d5d8de6249c3a9876e9a9720dc41a887f120a352a2fccaa30bf12a261ae8361078e040c54487729ab711f42b2847a9ab31f343eb80729aaf0564067812c953b2a742974d558a3a14f26a9c4910c7222fc430476d8eaa1db2493c503124d354605f82849a9f04245d787250a813536390862e9a97150438e8b209a931a8c37c4d478c72231c461887f120a14f467cc71d1a2d2b561c28d4519f20fd40f68ad5086135160fe8d43865610e26a0c51d0a6214f469fca47111d34f60eb8531110604e2606c541181a04e25d4c369175134ee0ec81389a7321fc46347898f121e0268dcd1b0efd34de40688f69a6b21d44274bb78b6a2edc6754d3386121a9c20f8a5d0ebd34c628e85210c7a1ecc42d847085e70bcc6984d0b975e342c5e34d3184420a825b1c32f16c530be2b08c2e95a72b4c3144d2f82fa060c0d680750fb21f82696c1b9024d34ae28784aa9a531c7c3b74b6986e20fd41ae835f04ce2da2693c36b06c1148e29185251489349614e82229a470cdc19c87b29a4322445e34d1f954a1d9254cc76d15321bda68ecb5115372a6c37c4d1b8d8218e268cca4911f21d7a68bc5c70ed934563af8a9b0ded324e44688ff0a7a324c3b64abb81c216d455d8cea9a270c9c1d884389a2318a4390852e9a1f1e8428785750c3120161c780c90d070e341c7868302c620144394d0d8a3e168c679876099071e3c2b08c829a1721fc41b4ab1956217ca684c941076e256a683c12315f134162d38d0395761d72680cceb153e33f267fc50303c62c420e6c15d039a05f267ec4ff03b22c4267dc5a70a3a171c5e28541026217da67cc37307ea10ca67bc9710cd225fa67ac885116e18c431482250e420d2406b853294bf169c52f43dd87ba0f6c3e34abb957623da679c8f7110a14ba539c32514e506ce0d281b30bed068e1e681a3083933c646686d099df0cec30f87ea99db0cf429087ea99d71d4453e41a383460e3a66ac335020e3352674c7210c79339e36b877e90df21bc30f87b699bb33742174ce587be1dba671c51f0a5d249649289bd155133860f0842299730ecc1d8893e835706ac1c74b738b621a943ae443b887e10ec297491396e6244a64acc9519722aa266fc6c30c71337653983f499b707843e34cd9899621ca66bc1d108390a46343829099ab0f741a74cd386ce0fe41ae4cd187f20d7a5cfc6f90dfe0b9c5cf8504999f17043b84ccd8a121852665c50f0c293326081835e998f0f9c1f287e083bb07742fd4cc583be10722cec59d0bed330e01e803b0279330627384ed0df9131626284c30a6d32fe27384eb0bf132f644a84cb8a62132c2994cbb898617ea65cc43f087614ca65bc1d1079a107265ac1d1036604e2659c51f0b0e14c2658c1a703521dc2657c4ed09d61db264ec7570b963272656c75707c21b2c3b74cab8a66115c3d94ca9830614dc03484470071329e360864c994b090c1a448198eae0f2419a841d1092294441d88ff167a0d345a4838f19461dc43b78105020e0b9c10a858d02c6094c40c880299470f3c5974ca18d8e1db264fc51f0b3a14c264ec3e30ee1326e22384e499332a6437c4c9786e610e421983f7146d26762a4836092df26744b74c95807a00ec09d4c9388da1b043254c9187ae0f643e34c8f8a0e1ec443b4c8d916a218a645c8bd0c5932263ab83cf164126664ba8998985b0d741b081c51847033c0944c0d911a1fd2569cad30df12ef607085a90a612d563ab8b20965f1d5c5204a6f8eda2a1c29e4a4d889a18b2520c6c70edd27763e3885d08e5272643288d8938b186c31e49c390ca24124dfc6690c99247e004891e903f))) (q (q (ReplayFast.packedGroup 6 0x34363a78d0c936f0cec4db49b3867226ca640c321190129a632d8a689c2f19cc7264e038ce639126e9c7951c41126e1bb849a9ab70e247014ad98cc62b62539c3b714e51fa602087e8812f024c04b4d099c6a385a65cc6651ba5247e65c8d088c8f278c48f4047808e191a66fc0491ab513c602484f088fb012423e447b809211ea4cbcd8f132d0e563a8828b0729217e28f85210f7e217c439847119bd203e5d78839101d34f62da8d3c9d6f0bd42084eb58c361474237844d0c7a36566ca853290d311bc28e861b0cb6113431688b31176223443487cb0a86125429981030096035c0aa4eb384922712758cd9b10c53abe6ee812c9d5b0a641cf412b838a04aa69dc1091a753aae2d787649d5319dc3d087489d4f024c02f812d02ad38be3e088a50ba530de4b88e8512f1290e4e78e8513e91bd637a8c3691bb1b8c23d85110c2e183c0ff8a428c57186c32d862a82e305c40078005097a2374717839e99bb0edc66e4ea58e62287a751ca1504c216aa750c9e3125619cc7498e9f8656340274ec92b00c6016423d8e7d11913a6e1f6835c9d331ccc50f4c818472320224cc5570932154274bce5704fa08bc4644ac984c219b45644a999d0e35141fa46c58d8219522d5c6610ca1167e3a5869f0b56167c3628a989d2b1a9c50748c3918624145974aa79cc62a9a23cc04908f13a4e1fa8c6901393a4612e83ff06b93a3e39489d695ab1e6c1dd8ad49d1b0cac745c05905093a26395897c9d0f10c421983191b993a1632e86c714dd3a0e0708b8a962b2c545974e8184b619324e2c65b138939fe2e08aae999f333c2ab4e7d8246155a526c65b0c362932280c50103ce17ea5d5c65b0c362eaa73dc361038a0d7273cc1c90aad26766c682610092267423c4e77889a11bc32d861b191939d65238b8a9ce71c4438b84d7017a13ba738c44d1a2139be20187808e4f21fc3934e6d887210c41fd8dcc9cd714742da80e1177118163028603018139a643f88ba9ccf0f1c3c14d118ec623dc44288b71a21151e56c86d908f2151c3bf45998b7216626b5c5a71ad629a23e2c5af03be1f12610ca4714b63082732c751044a3962731c045008e0d82730c4ff03b216bc3e24e5f97f20b0a72ec25d08120d7272dc71b0e3a18f469c85429cb31a7c68c8e1e9caf09f401582829cab0c8402c8e5384720a12674cce90a8539462ba878f0e912d9619a875106aa2d943ae4e4f8e5a25da726c05d08c21292725c6a716a12fe60698bf89af70984326835d06c207146bd4c998d8e1a7c32c8c990df20f1c46a835d117e39261248e0a951f11dc5e08a8f0a99391e1eb86cf0edd391602e82410509390e23584db0e3132663a5869f1931390632c869f1a39222607085b5111214c271fc0e10b6a318a71ec4db08d51e664f8879913d938de28e85c71c6e1b1c1248a889c771cac4d24db58d3e36d470f4e39874e37342174e378d8e382c67c88c3020624141af83c716b526b64d687a30f36286a4d6c9a90f3226b271ac7a10f4a26a2719c9a10f4627e2718c90314b61d72717c2f5054138b60218047050538ae6d88e29914e389e4468b4e9c4b147407085b50d562ee2711c3f906ba10dc12e8dcc9c430fec5194e1f8d3e2a7a70eccc70fc2172c3b84a9f8c36196431546ed8e96171c70e8d170de61bb454f4e1d9206242452d88ad0eba1bd42f94e1b8e5e24d2709c69f0e96384a70ccc9311e1385e4d187a3140538564cf87a313d9384e707875c89eb0fd427a4e09877a0d2227ace09013913ce27a84f30efd384604e8b13086e06f43c146e78d1a1b9a707c6c711e222fc7054cf98b8e1b1c70588c7118621fc4828cf90a81383619a83df06a9382e30d86590c753826090835e9c0f1cb439789768d071a0c5a84e038cf6380603282849a03018c1424c37924e1bcc3454bf9837e04a24a2c5db0f05194e13283608c8f191c23d402d805a11aa24dc66b04c2194c396872f151619341b0835d00920bf40e2809d1266126c08b811f00be11e4141857b15b630dc0ac493384fa02dc140449b8cd60984397872b15160d7432682fd0ca601241b081c5013a126c3a48bf9078e1cb43948d011b1e0fb44998321181209f4141802b00c61114091847892670f1470086e50f4230147018933129e252c4a2895912ae38163a58a5e9c0725ec4c3895b12fa25dc49a8971130a1aac22680e10e963412700c4bd0d220e7c0698172893701241b0854909362a9c1408283000a003c19082469a030e2c130835d0cd6193417e8653151601241b081c5013a1cbc3968d7b082a1e943d1842b0506018c4a0897b12ee2ae449a89711a0226026ffc74b1bfb16bc5504be38e962f8a24dc49b08f1351e54e85f294df11bc2e38d470e361c845374b6d836e2db26fdc71d199e16626fcc2f505f2088a6fbc0110026111445185dd0aae15342b181269beb03442cc4df3977e1d726f8c74d0d321d7a6f7c5331bdb1c843144deb849209ea437c11706c1187630e886e9bd30e0c195831907ea02741b1c11b06c5379e08b8ac4979b2f3457b4de58e3e1d7a6f1c6e107f61e0257dc37515f537861ba811b02ad377e36c864c9bbb05640dc81549bb70b6c2fd85f7015606d43e34dd985ba0b6431d4dd786ea0d726eac66715b10a9616982c90d660a926e6c1fd1b99374e36a8bc09ba30cb41bd827c96ff) (ReplayFast.packedGroup 6 0xdd41b08f551cc639b40a28ef29ae7073c0ed87c696ab171c6aa49dd89d2277254ec03d0082307448e4a8983a617da4ebc73b0af9257607580f71191255e2e3851d0152255c4eb8a0f03be16a42268a9d0bed20062e38b55150e2d3a2d5c5c71912240c4848a5b10fe2d3c4f8895d15ee27a22cfc2611e822a242ae857113f611e44ea85ab0b3e1bb613086670ca1167e5068a051442171c4d589291382278450c84ff0cbe3a643a58d730d3e0c343768b510b3e23c41ec880095130dd41308b7b1e8227bc5028f4113f6147451085c706ea09847938a889ebb1d2c6324d6d8a3a240c4848a4710fe35b27aac1491ea93d6e07480f1119d3d6607480f111453d5e07480f111b5053e0a78f5583ee29e2402c231047a23220d5c1ab100900ae015803709493d4e36c8f0a9ea304645984f4b9e961e0a7a7c39907360a4c0b4809c98eb166c63a4c1386ea304a6f4c2611bd13d3675b86469e97179404e4f4984060fd44054f4784c237a41414f4580b6056255ec93b082a2af27a1c05f02ad07c610181f101393d067618d8c961f047c58746b392c61adc35986468d631ad435886469e7f04640aa4f3d848208cc4644f3b871215a43a44f3982a6056408e805f01393cde1e8830508353cd60fb809c94071e343c78a029b9b00246e64f338eee1532798c1f702a23cbe07880e911913cb65b18a2e9e570dd41b04f2186ea3c82794c6e11e152c8e640832116462322793c6c11e153c9613286509e47027460b8c689e43398c60b8bd4960709645814f1f848201dc01c4f1d90aa1f5a78dc05702b13c66030809c95372a6c3af4f178cd615a41c4874908ee01947658707095131be02d8c6f02aa2b6c019827a86f309841bc4f15896e11ac5f94f138cd619ec23d4f1184c219ac1bb8d8d17d21b6c02484791cf6301404e4f0f99e63132786cc7f11913c2e32a84f10c993c2639b8a0c9e0f1b7c32a4f05836a2dba54cc3bb153139be3608e6e9e07100c1b24f018e6e26a26efc6671bbd3bfe2af86168e2b13dc38a413b81ae04ea77ec6d91b9531062af8c409dc7169c7714efb808a01242a94ef9982e1e0c3c085e51da31b7404e4af988f6153213ac47715f219442a681c7024e09d400284d498530edc4ae4a37946e30a2749c249078e0d6a743c3091b7917e60f285f9083908ae1158e869cdb08ac76840b7845602da615c22b185538e61158e6c862b08ac18a4cdd84563372177c22b05dd37de1158e3896db08ac5b64de9845637a256ac22b15a937361158df689eb08ac27a4d3d84563a4a54cc22b1531325e1158d3c946f08ac51b486b845621aa62fc22b1b9930a61158c9696d308ac5b44b6384562d8a004c22b001100461158010802708ac00943f584560fd256dc22b15b5305e1158c28964f08ac5934b1384562c4a5eac22b182d2d7e1158c5e862f08ac18b4a7984562f5251ac22b16bd1ae61158a7887e308ac1f8409b8456026a04ec22b0139118e1158a34848b1ae412284630c653bde52486289dc73b8c5e24ef5817202fc1414ef38162067a778c46108853bbe39689f0933b0ddc4ce4d4b8b8e352a4f1c817192125d60f3830d0845077628181dc902b147463a422b93c625d2001c003102a08aa68ec6c71a39278e39789e29ddb11bc29e4eeb841e0d420cec0fd01020672774c6a70ebd3b9e226869f1dcb14bc771cb410eb93b8608185449dbf296c3b04e458472391276ec23717c13aee19a8eba9db7040c1a94af58c3611bc57a8a6895bb169c56e8a689db30c1c5544ed786ee09f252ecb6714ba2d4276ac8f716a1290e61b897a941328245218a009da71cac5074e87874e35141f88e869da339ec748809c9d9f169c68f4ecd8836297457b4ecb8cd22f02635c1b102712e8628e8a28935f22fc47f8ba1194211b463542f185e21b921bcc37916f50bbe1d682ef18ed26a65068a190d3e287a400c8ff18950bbe00689a905de26bc0e088009d9328746258a1a935f0a541d6839e93530a5400683ad045e23d41cf8df9038202724d1c9a31352266c4d78e85134d3b1e4c08a4112fd0c56177831508213b1634f86309d8715a42bd84789d83258c3c789649d7f24bc3c789209d7b2884502879314313aee1ef834c9363036c4d84eb98e5e264275bc71709ae1c42750c5a70a6d3936196842e9c8b02041694e358d5639c2711ca4714b637ca710c385087130d60b6839a816f010c21c843305de02dc61a41138fca1fcc089499d933a1d22632c5b518c9384673d835d04460bd4207480b86e20d7a0f4c80b03d1329e1cd8eb7073d1b561248ca68d270a6435986d50d25376e2bc83891d51361e34783a098ab0e0c62a4d5d89ce35725cfc03f173d237604a88dc9a7b0dbc7114d31887e34c24efc0e11a7926ce00689de8903036c4d94171801605c2054c5a70e961d8447888ff1a2e223428e85c70a7a23dc442852f11f622b42408b2105d22d3c0d884ed007a17dc2f980a90f8e217423984c30f9a21dc363850699830c346c346f589ce1bd25cfccc1173d237602488dc9b2f0dbc7504d318e4234c2279c4f31c2132fe65f8dda9ad7196c6b54a37876e28da493c4e7124d31462758d96975313ac62849bb89d626ea27ac00b09e92a661b78a9893bf003c5d44523887e148a492c9df12492f567318bd4872b0cec1ca4ba38cb22e8a5bfc6b716fd)) (q (ReplayFast.packedGroup 6 0x1d4a484c65b13a9110e502800b06ea11ec5c98e6300a6110c39c8a0913f6171c48489eb13a2284c28e844d09fe351c2d38a16921324244e58e3713a524267428a1888870dd43cc8443112316ac40282848f3303ac08b81548b570dd45b1832f023629e46f04443942a19bc32b8a0d13f6171c4ea837508861e6406b80eb1122040c08d88cf16c616aa448c3751a4e2ba41248eb511b51e661ba8ddd02aa2d8c0818117119e16ae124827b044a21a47aa444381ee08f46ee815516c6040c492827a80a725ac00589830886014c4bd444386ea398c4e48f1080a7260c005897f0e5a110c025805b00be019423d8b9300a62242221c3751306398c005872b0b5611f42218b190cf62f245f484d5095200dc3868d5a888725dc4bc83750e5625f44bf89710f32224443486770886089408d8f64900300d426a45ab86ea1cac08f8b9302ae3c4c23d8a790aa2024c05d80bd0bd20a145f984b5006e11aa029c00b13360dd44c18e630e56014c0818117023602747488d8f079e16ac5f48a090cae24244fb89e5139a27e422684ff1946270c24b45ab9d22363c1e7875704ba1cac5f3867706363b5c4d188010b5608bc46d49a393ee27d44f289cd114627f41178add0d56257a029c37515d2014c44dca7902a5014e0748f5900a6226a484c5c71912200448489eb10fe268a4a8c677134d110e1ba895108fa055457480f11eb2226c2218bc900a527261308375023e2e4c5cb8c1315d231bc222499b86ea167c074899a934f2d8c14149a59256283433984a716063bc24d1cb4f0a8a11bc4e547c98cf21f224d0c0f91191267e03283750ce62c0c25484a708c22b9408b8157017a29e24cdc375023e167c5c98ae901e211124a8c11701d205524a4c9d513de3db44cb47998f3225fa423ce85108d249612488ce91ab22347708e92919f2eac2378d62918b25444a98e8512911f2628984a88ca70dac08f859f0aa6194c3aac0eb0ea703dc22246fd8e8227ec2e3836b13de1bf44aa81df0b5214742fb88a7111a23fc2a0810306be1cd41e38c4b143d1d061b5811f0b3e194c4ae46fd86d603cc6c1859f13f518b6398897c8b3f047c0aa8153016a29e22cec5c50b39002e0058bdb001628822aec525018a150a1d7c22f04f60c4c190809c80171574397800b12f5053e28e844d1b2a2e8a005c55d0e5e15741ba859f00160514574896b12fe15cc2bd856916362244029c5c701ae3d5c07880e9108e11bc6a087290b4e3d6a005c55d0ae615ec2b483750b3e002c0818045022e046c0a58053134e26844cd89a3133e171c237867716c62d3c10e8283050a224c46282490482219c4e289a480a715742cf8053148625fa029c55d0ae615a42cf805313d627dc3948f6080a7002c0a5811b022e0114081855d0ae615ec1ba859f00a6171c0a789cb1d0a11bc4f685450cee2d8c449821d05060a1443388db049209045d589e8829f171c0a581490236045c02281030af615a41ba8b4f111e224c5428a4710ce241464489971d2202740a7887106ba092431680a91d1e14747428bab0dfa005450d8a09075e01dc78f8c75033d1bf65b182850e52233c1208a0e8c5b195c33886771412186c71b863d08de274a0a7c11b008a0dd408185c7169e2a144828c89132e3a4404e809f112e214c28e814b0af60f1c1ac8b2116b61dcc3a987550d9e1d0414182ff16c63b244e983af08de3a6420f859b03a61f2427c892480a7052c08d8117008a15ec2b483751ebe1d040a788711146005c4e6891d13b60dd4097835d17aa092404f8e5500ee18b4142803905fe2d8c46a844713f2324432e84ff0d8e1f4c37e8053139118b64af89cd044a09044fa861b0cb6113431688b711ee2bdc39489fc91ab0bfc5b189f90cba13fc36386fd11aa22fc47f863b0e3629020a7c04506b20a0c5b18f68801715742b9857b0ad20dd42cf800b134e26844cd899f08de2d54449886706c209244e28e3a801715742cf814f12fe002c521c5730af615a4448c97912e225dc4a085c71121255e74289ec80170dd41b0825d00163cd404e816782ce03523cccc371301053e1ba8ae90b3e22bc02d897f06ea05440a7855d15d20d84731835f15b622bc3cc874105091e662b9857b0ad209041378b1b12fa290c2e381cb12ae272c4f6894b0cb629bc6ff86c10f3239ca4abc72912ad2c6e2b48978829f167c4bf855d1636363c1ba8ae90ae615ec2b4814f00b6228c46d88471edb3224237890910fe2d520a7c375029d3dae7428014941328245054f69948627e27b3c25d04f52c6e1ba8f3516362e042008e63013915762ae8a049ecb2d8c1424e9391fe3a4a2aec9ab1306157408f8f6393f61cd439d8a1f015227ba7aac231047a236a73cc231047a228a2aec9830b3e157455f8ab51b071cd44ebc0a9143d157623d89d70aba39e44f7895503be16a439a8557143e17046c14a178e6a285a73cc0f31cf13a4e44688bf0a7a1c7439087711d2618f279ac05f03ee05420a7c14f02a107ae0f58f349de703a47794ccf8e3a333a4ddc6cd137539e608f83751cc60d7c1b08f5505f2054402f8e790139224623781df0b5222445aa4f618152285a7afc9fb0ae62792087c7f3021d3c660218f189873002c0b58c3901393d0617e8f0a9bfb077c6fe4dc78d820bfc6e34f278ede1dcc3a585c713f93bce07888ae9d33) (ReplayFast.packedGroup 6 0xf641eb83d5078e07943a58c4d154226444f08a0d11e223f447d876b06ba0d7c45f88530f9e22b40818dbd0bf604f4055801b0fa2123c5a6490d8e5e10543b4800b1275131e3b48415121a1fbc39784c6822700f40894b8b85b20b746d54b478e961c5c38c86c10d2a38c43b74a87950e2d1a263c9850b4e1d2c005893517160f1c1ea83cf07b20f5c4b38d8f06ee1cac1af835d1d2221c44be824904c225fc70989810cee131c76f88a8898f1ba40f2897312da243c4888db10b8e25e4634812316c60274457809f00b2131c142824112f92e2e4c2874b0016297c49a4b018e96212442588ff14b61dbc3ae86c116012d7e177893093af0964708490d80161fbc4c18b8b078e0f541e783d907ae243449d81e51252287c3a585a7189a2a844c889e11382275c4cb88fd11f617041b48c6910a622b4748835f06ba21c45af84231d0e048c130809f1d3a0bfc50c8805098e0a145d1c66f141924361e783d5078e24ec50f8963132e264411b83a906d20d2406b835f10e22cac081893102b62e444aa890d100e1fda5c5c93b1c0a287a263c7c110fa169c3a5859d0bf6131c55485070d322d6e226864f8c9e1d72263c6a9098e2ffa5acc28705692d5673d8b6304f528ee38f8a3a963700646ac44c78986131c5324ac988ee2b243288b3312ce092476d4b0d85ca18ea56ecdbf1db12abe2da87529547148453b4a898cd62672537c4510a6d27de2d284fd0bf5263e6fd85308017002c5f6491781e63822462cbeb144120be07580f7113111ce60e885b08e51eb63558d688017002c3d5ca050ee71cbc4bd46fd88a6039429a46d59a462d62021c0430edd0be630d8a768017002c39d800b030f1cb44c14111918a2532005c00b018b381c4f7400b818a002c3f940378daa1dba005c0c5006e1fbc005811116321eb448c85a7015231344788a5111fe17c41ea8bfd0b821fb41c4857b0cf601943978c3d12223c5c2a88103023a2d8c4a88d5b043a092425f88af04d23834019823905f2363c0ac83c5030e0e82088c0c50fde29bc1ea8111131e245a088c5690e5624643a585a7189a23c447b8a5111fe22145fe876f0b821b04088866b0cee1cbc76341118e5e15442a6897112fa040c23d844d0c9a14bc124872506a903163f7800b1356287c4c883d513ee02a40624037822200dc3f9464f94ca23da01bc7ef0222002c3d58a6f07aa24643a585a70c9e077c6fe8be309d617142e588f111fa23dc47d88ff10a62214456872b0ede107c21d85fb05fe02ac16e84f70de61cbc48789810cee00dc153882e806f0e2437e80651ab612ac01b8ad08dfb169c442843b0e96243c4ad897112fa38745c5844d0d5603740728a65044e1eca327c7ef022224642d3874b00161eac53783d507121bf43f685c70a3a193c6258aaf1206072c3978a4712e230cc5e246fd822214ec48c8a6f018b04bc06244ed8e5e256a062c5a7189a23ec456877311ee221421d83d50e9623c447f876f09da23f44298a510ca62d9c37e82dd018a1f843928d23178a008c2974a6f801617c2532c8b7110a3534297498f81521fb23d5c57b0ad21eac1ea89190fda193c53247ed8e5e25e23d5c9930152263a2f8c72f12cd04463f7800b0f5626ac53789910be20f540ef85a9022201944f089c11252287c4c18ac10e9637f45f185c10b8a172c47888fd11f623fc42988ad0ede107c2fd82dd105e2c843f689fb187a2012537ca6f132226ac088856713ad04460888ac1143e260c4ea82370e722f8c1a48a0d11ee035c4428b8a82230f540ef85a91582260c50f89d512c61d2c088873917c6286450688f111fa23dc22686ab11fe214c67a87c50ede107c32b8dc694df26ac2f8c9910be2275a521c237069117c62f88a179582260c11b834901e62552509c2ef115d17c64aa8983158203cc1a48983047e14ec1ea812f1252287c4b18805141a169c44d86ab15ee3b344cb8d6911e223dc183833503a617c447f88850189275e4eb89fa8fe71cbc4b547ef8e52039a3f6c2ff06120a1433c8a18818b0d34062834e8ee7172c54446fd83ce108405585fa82230c245cd8aa3083d039e39a8982818b13b406285310e3a27443b787f305ce1f92062c4ed018a04443f787f30fda1f9407382e700461bf2276c4ed09d61dca4e4c39913920e7a504ca5111fe0d3c6078bfc93ef077c2d787528c67118431944918cbe1134758849093a314742908110939b220429749c9838205ca4e1c0f71949153e08e854e934f1d5c75d8a8d0ee1268e0b58ead002120be05580911aba20bc188499b846a2c324a4c3070841249626a8037094d1b1647f8a5108ee15540818353069e092438f86c50edd226e0748f508ea7298462646fd983e1dba329c03d007e0d4a327c5c70b4e35b462545ab910e1c6c77b444385de2cc446440438d820924327400b80162f6c021405390d22842021ca210017014c39789ab00a60dd400584430086017c39d85ab0ca609845ea8e7b1e8202722d5c44300be014c1ba800b0b5603ac08b889a8b57002c221806508f62e4c502806500be016c021837513f628544a488c904b239b2221c05300161cec2218a050e761bf2221c44300160dd402987991cc61d4c23e899f0b5628144fd8a15141a27bc1ba8e3701521cd450d45ab933e0dd433c85ab09aa08f4142475386ea047c2cf8b9315d2)))) (q (q (ReplayFast.packedGroup 6 0x25e4021846908f1010e084864b00861b0449b8a8c89630f543a583171092212c52888ff14b630841a9876f1be216c4258431787aa1d2c5b3841d17162072178c6ab0d0207446b442798e5e0bc44bf41ef825a07bc00587a10e5e259c36283d51b8e25043a586771bb60c5c75482790c12143c5828849109623fc52d876f16a21b0434a870e8c13259c1ea863500161da420a847b12e215342a986091776177c5488d8f12b60eb46534279921e25b431a800b0a5225e423e80a712e2143c2508ac304f201747214317921e25b400585750ac225c4053897883df1b143a586770016376c3d0852906ee1cbc28c8ea912e215842268bbb12f235244ad8941064607bc32d844d12f211bc28e881f10c212544248317026a107240fc46f111a2fd44e2431792f21d2c2268d4912822eec4ad865b0c36002c3b4841518662e345e5824911161a541ae8e7b185a214c38882fd062e103a362c00b1bb6386a178c6770f420ddc28c899c825b1cbc4c0872f12fa1cbc4c2869f05e204b4397897f103e1b12564c44d0cbe37bc31480db01c61872546c51d02120d4c5cc8542903f19ac3a5837704c20d7432683c70d8235843b742f18e5e207a096c72f130a1cbc40f897f0e5e10542948769001624d41c482f112ce0f543358973121e25b434f874b0bda1d7c52e88f103520c1452888ff1a661dbc5fe89710d8217045648065025a193240fc9e313091bc60e8881e8d8b278c34f874b00162d4447888fd11ee23fc4298865151a1dbc5fe841b083a1b2c37886f30b820c340e88a8512fe2234487896712e227742ba86c5174225e2546c3d512cd278e32c86c70d3e1d2c5a88db5183e3454478830d060a139c45f88ff16961dbc01f820f07aa278a542c44d1b0604d424b4905844a329240ec1e11471015e02b80c08d0304241ea874b1d9a2bdc5c5830711e21f1c5288817175e0d4c19b8252814f0f543a58da9112e223c542885314b6241420d841d16a231345fe876f1c8e029c3408d5c8c1315342a985c102062ff45468b3c88d3147428785751222198c3a587a11c7e25042318d0f0c2e166c2e08e190ec10a463db87b5103a0e441718290862f0eb420d841d05fe072c6ff859b0c122d1a0f7c9110f420f1c1e78d8f075a316c61a89990d6e14242dd80850e32139418b846902d207bc01a81988087225c5428839120a010c1a944b185ce12c2582c41d160a072c2dc8d0e960b143c2ba86750f42106c20e82ff03962c146874397872e0652708c1d701c21fec53e4cdb83a2336a704c38d1c0b085412941a98e9623c447e88ff10a61dbc5fe841b083a1b2c0d4830d03d137fe177819f033202040b588ae9bf705ac4d181989b4b141437d4b738e962dcc1ea8b671e6e10743b08697061a07446d24ded8a621c8431d49a38b7216ec4d147fb8ff604e26e3c1d7155d36ae2dd819e93c7278c1284c8b80de08a402780271915365633c8b631a02097413e41678242059a680c67916c6340404e4d8d90e23c32652c65f1949360e34f844d0ebe23dc44288b71bdd34ce32f869f089a29f42da88f7194a221445b86290e42187c29a80e501ba000c3db8d731a6535e63a58d189adb07ec0798158878b13dc5f9412d8af219ac39789110e961ca420a824904be096c35c815902ae3bcc0818901019e2504457812d14fa00cc0e288f1078a294470689689ac737b429a42ed8e5e24ea08ec67900ca15dc140828505da2d8c35c811d02ad352628e8d1897772bdc35588f7116e29a24dfc05f02b10de61848d4885e3398c13085791bb61cac1bc8d8d093619ac23c81fb160e01944df81591af60a0c1788d811cda02fc78a49c5917e2eec4e24d5d8b622ea26a6c7551a8e0984731835d06c239ec08b8f0b05fa027439789d5100a19b44994d478e5e2852121c243046a232269cc5770d72054c0ac811b1e31319623f800b0eaa11e46328d278e563a8a632c7550e5e28545068261089a0d741b08e7b022e2c7c40289fb0a3a1da420a874b1a3231944aa8349075635e47854c6581ae03cc63289549a3316d46798a7c994b113434f8d191d891d562b1811f0b3e329457487548b6716cc228852e9293076c4a44ca58ac62e4a651c563023e167c574895c958719e456148919256275450c857700ca19e43cc8890942f0ef450b4c918ac63182644c75f11ee22dc5348a0c98eb08dc48b4c6f8b622252629c51d1dd930de2d187609867196c75a4c1f8d8e3902609c69f14d10f16142839b07420af41e24c0f897a314a31fc46f183a34e431f4bff8b1e14840b244b9952e31741a480f301ee0d7c1ae839b0732046c11084b902e52b761808adc97d31d2c41e8a5b16920aac3af4a018e5e28123b9c7391401002e0058a0500161dca40fc1e10fc100de52888ff006e3aea0d5c84914a220ec0d58b3c898f1a1c2c6881e8017131c4c1800b1231243619a8996898f002c1ecc72f163d002e1ec8769082a1d2c005893514be0f644c183d907aa259c1bb83d9130610543b4800b07b224d43a58a5f07b2169c2638225078e0f3c1ea896912ce0d741af82491d2221c4130897f0e5625f470989810cee24345f3c0a912f124364888c6902462d8c04e8e8b115d0f6648683d91c092d36498895487b30f641ea876b87020da44c843d98e96131c397890d07b2297a247c96316be25521ecc7390b4e) (q (ReplayFast.packedGroup 6 0x23c447e8a51107623fc4298ebb16921dbc5b382d9125904760218061132224ec4c1800b15ea04744aa84b908d2099a0b2c04300c2264449d898315ea0dfc0b241a58b72191a0b2c38b008627844e089291276002c2f682650c6a05944aa80f3075607ec39c8349141a0e044b186ab1d9a2bdc6b48307060223c40f48a5111fe06920b2c74b001617b42218aaf0b6a29f40e781db11e223f447b88ff10a62024442876f0ee22d9c16e87e501221f84450880311a21b4425786850ba2147454083391a4605940728535003e0602132c0431276110c50c800b142a04744aa80f3075607ec39c8349141a099423e838112c62eec4ea80650aee2b0a1c0c8650485099644d8804823b1d2c02189e1138224ac494893b088628640058aaf0b6a29f40e781db11e223f447b8a5111fe214c442876f0ee2391c5b386cd0b8209944fd8563147230f4402811d04cf0ffc4ea42658fc2147432986fd17510186021893b1306018413280e7070109961b58443008628640058769082a18d463289d50cca09941ae8e7b0de6103a132c36b12560994133895d1a710e06021893b1306002c1c0875513f50e060218a15143e01844cb87571276260c1b5844300160e0444884b907ff2eec23a438180862a5c49d40618086260c58f80431276260c1b5892b0886286400587690a520e0420083ff0d72018431a8c650e72275433285771e3234e43a08d2b01ee11ac25a84d90bd631ca030c043125624ec0058af513060e041ff836b142a01844aa80f31a721ce44ea8a0d177612e2030c04312760e041ff892b0802027400586b900c227ec3a58443151901863a5836b0086002c08f856302ae167c03080f308f625546488a7d0b822c5a1c0c74b0086002c221836b170e27ec546838095eb0f3c4cb83d5078e010c4c1893b13222bd41c0c95507560e0257ac04307aa264449d8735143e1d2c1e3836b170e27ec54bc44300162a3628e836b112234642268474927b27f408f893c810b24ac0b58c7d073e0bd414c84630822066c43281c9010a37d43234a8586d22e7250bc369182128261b4835e93c7294447f8d29175d27762af847a93af1a7c77385b1159127460918b3090bf386c49d41a5834a32c438f834e90870cd43ab8e091d75114e22985368b23147c2c846a188a21a846b144b98972258a221c6e90885113e28e885e8143037c227403b8076028236ac66d10850c561d683148ca7194c36a444f889e322a4e2ce6316a9269e1b78f4693470eb46ff475586d61d524cec3df134d02860508b1a8c3b110430e499b875a30e249bc65b15e921961d68dfa89271cbc24943af801a0eba421c567108521861d689a2903b01044ee47c980c61f223ccc36b0f3120661d4899a8fe30dc4587419d877a06723d0c20318a91d4e0798ef28e1f0ec476e462d8e6a18b2365c05f04f51b1602281250139110e221804301cd1a4e691834e898f075c07081388887041422144698aee11a2221c043143d04160218105143110861d686c4842b32d46598c9482f707841868420820b05ec3498dc70c12010c3b48415138224a44f0898312c6255411b83bd0886265c3658991066a20640e881e1098e294441d81051d7608545a444c7909223c45b94105866a1d2c528883b11fe2cf41c78b4917fa1dbc6568105098d1b2e1b4834913ae24c2221c6930c12010c4b1898302f6371c4aa83bd046e24ac09787690016123c0d4827506d228344d486c5062a1b2c32b8659142a110c231825f0de70bf43264443877a06640cf8a910102110a365c04313060da44c882750d962832296c52d02710c56177892b0b7216ec4d1864711920a64040839f0592070418a46c585de24ac61a839918fa0a4c14c88c908c61b1432346cb8e96010c3af89e314ba35a447888f7142a294444688ff10ca1dbc36086f3150a27543368bc1151a27ea362c0811b551a4e1ea83c70086260c4c88369173a28544f184758e7228320d4c9550756258c2478a4282f7010c00585ed02f611d40d4468186fe31d2304c30916ea392a0d4c92913c224ec0d484b91c96258a25cc955142e260a23ac74b008616d453e875311e223f40ed81cf14a223fc4298caf14821dbc20d86cb0612285449489831276258c3e387f1102e11d44c88493132e2cf475d833513a2094c10b8a80892708dc1bf83a9181225741a4447586fe002c6328d4c88d301946b643d786ea31745ea417b87ae0f541e783c70086002c4e0892913c2260c49d899713220da465189fb0a3a0e041d483ab12c625541848e4b0d4e16d447e8d1f105235cc2da874b1af2318c01180dd02f61edc4138211056d0e061b484b9152e201213cc0e300aa04f213ac739130507be2d886a90eb9010e3958729008504ce1c483811269010e021872f12f9010e0218918825b14745c6881f1101010e09686c50cee002c6ed852903de09e4397896712fe010c2b08ea904ea002c13c872f12e2113436285610a7624444b383d51b8e25044bf86db08c625cc487896d0e9619dc3d086e908d2256c191813311fe28243b78bfd066a1b042e08d8f1d6e184c34985b9133104ce2268d0d07aa002c424886111e210746268df103a2166c2d888950962186442d813309ee11d4249446987aa2bdc3558ecd11e223dc6b48301141222143788725066e369c299404380160f5436d874b0cee) (ReplayFast.packedGroup 6 0x132e4da84b98f1e2c92258c74f0b461642257c0a709962aa213ac275091f1cbc2474469872a2cec3f18a4488870cdc69188ef057f27044e389b5057e26f21a0c929125e248475f8b2512390afe3c68b2484eb09d439784430352258c4aa832118fa0d041778c3507322324473829900b20afc26d864688bb296c1ca8a470ec21d94610843b0e9a13343dd444384ea1cbc49589631e9e25521eac79316490f3e2d88834872b1d3c61b431792da2aa217cc33b05162d2212bc25704450bc61b48d9483df0dfc33c81ee85bb25fc23b897885af168c67142678e6a26020f7c06515fd07a64ca83ab129902461a6834f049e09345714085851e1b343f340418abe20c408489fa8017099c4c1873504ce260c39d800a805b0964464400b84ce260c39c826713de002c133898304ce27bc2218a190122143c5068a1f00820b7429d855f05e200b44c88dc712aa07bc4b18085046e0ef44cb8b7f03d2285423b8cb90bb2191a0f4c33504ce110c50c89630646024433c80411b8e1d2c4f089c10c3607a4424884b1602294441d8a5b19da168c2d88cd50d0507a619a80410e96099c4f0892916ce107465b81e103d228e448582d710820e320f7c04108861d2c13389e1125227043d68af71d9a0c040e881e10de223c447e88f70f8223fc429888511a61dbc0f784af0b46147c368861b15020cdc6918da7062d00b617880910abe14ec13389ef088628642878a0d008200b450a861b1b8e255433c836905f2265c1ca8963046e0c8c1de827d0692096449843958e96099c4f089291382010457b8ecd060223f4429841d03de1bc42d1851f08010c5e22b8b3485f30da449583ab167211a41a38d9485e3024413389ef0886286449583c707aa26441b48d8d18d208f46ca402d88ee341c3328f25094212a4464845d00590b761338a1f08862784494804113f60be44c883d502120b740428997066a2cf46858a510b9e212418b42dd808204241ea826713c224a457b82f111e229444f182dd0c6e0d4a17cc26708862864048850f008204bc1b489b3079e371c4aa893108d20be44b183bd14850be64cb82670082371c0488443143219e44fd851d0e96278449489c1082a2bdc766830111e223f447b82ff060e20ec47f8853110a2ff43b7841d196e173436086f10f820e5438b87ff1af6058c50a833d05f111a61b4892b1d220eac59c8349013a2014602816b18fa0d6406a43cf84ce01043a5812f078e0f3c1af899702062fe4708839b075625521cac51d07220e541478da719b110066318a810676369a148c1090b8e0a421ffcb3902510c5613a8941075a256a13ac3ab075224fa048c2750122260a148cd4b175e2a1c6a740918e6a024213ac729012107be3a58a5f083a106c0e881e106021f943e088a1033a17445bc41e99482391c51c40918122099c13a41ab8eca0676357869d10e5029e2d1851f18c50246133809100160472048c267141a17b40488997014e04764f781058e76260a053c267143e0f3c3a589d513c224a44e080410886113455d8d0d033a2644053810503a207840d58a5d16ce1aa434c8849155223fc723811c8357110c1e7874b052204744788af703de37c451c87bb05b222842e8899c820b0cd41e7874b1ad2107435481aa814f11346868abb08860f3c08480a7020a0bc465b84b0833b099c4c1819d0a760da41338a1f13aa01042268abb12aa34342218a19079e2784494812f03d232dc20e841b03c20bfc1488a1504c2199c2348a2f1cae36ca148c4430e96186c32d8bbb1472391c5498dd883d31d2c4f089c100822124425884d11fe296c3fc8bfd15ee07bc6f889630f7608dc1de88a10692174406b8cb4833b0da41338a1f13aa01042268abb12aa34342218a19079e278449489c1025e27ec28e8f0f0b36041465b841d0836072c0f082ff033a285450b82610cce28bc5fc8c2d1cae019c0568196833b110c3a5865b177611bc51c86cf05b207a2082c51d0e962124425883b11fe291c52d8cef17fa1dbc5668af70b9e036c07182908123099c4ea83ff130626442f68a1f141a02440b2808592c60ea411b899107aa010450f8769082a04146e3832312aa123c1778421010a0c54464819d010231c2048c3d500821d2c4f0892915ee1eb43048ecd11e207440f0830111fe02443f28bfd0ede2344450840105e21b4425785d088032eec0b243ff84ce28344c18267143e275420083ff02ca0da47488041088628642348a151776371c0d4446986d2285c130866702461b14207c80512650ffe13389d513f611e40b28369143e04141ff86ed142910061b48267143e27541e38a85142a282408181650e9601045dd8e1103510ffe3a5844d177635240d44397872e23d2042c86101090b9e310863885bb0424528888d05b9099e396826685bb36b45d742678e5e010c4bb42658d562f32087c0ed134101863dc810e80830104030898283d335bc3b741db81f200520d1c0f91e350186030804102cb1cec4f7404180c2381a01fc041007e18f2030c0431306018458f411d866a294441d88ff1d762d243b782e70d0e210c368881b11a50186021893b13060dfc0b28997008601844c883350e962784494893b1306002c2f68af5023a076c25c8739141a1aac7668af71ad20c1c1808be911e207a4425883b0345076e19a874b08862abc53e81cf03b6))) (q (q (ReplayFast.packedGroup 6 0xa1c0668001072a36fc1e7889480030cdc00086a711e223f447b8a511052221415b82b51ab2083c2d884cf06a204c429b413986820a9c34386090d720e6c1cc821302b60a1c10680cd033a0e5425888fa819b02341ca8dbf18de1d92046c8f111fa120441487b7056e007415a408b97e21e0201ec08d05d2369200fc08d05d21bec37c84890a0900362e883c7001a03842da801f0a3a30ec4448c630b9e222c44286af0e9e00f408181b10212214c47b808f15ba108a00fc00d0b6a03842e8838b01162bbc2c885cf109606d401e8423060e007c1ea408b801a16d407084d10ba20c1c00685b507160f1c0058341003e0f540d885ce803f0b6c2da80e111fa20240be8183035a0ac43f087ff17fe2222006c5d1078e002c097801f08462124425888d1046296c1ca8dbf019a00343538ecf027214ec0d5808b075625644a7894312aa0db43c781030f0617045a7408b87160f1c1cd839917f20a1c04782b7056a21cc00e808a8357002c1e98bc70212174c60e889d087a225209cc00b027106864e089b90996271a09cc4231096208c1e3818b07320a1c15b82b5003a0e2c09c860910e6022e3ee8845011601ca09cc4231096208c1e3818b109e21d41e883d30271062e1c583ab03d225644a784b912a904e61a08399050e0adc15a801d1ab2028c37d872f0d822884068ca0518ce27ea066c5b10d5e347a045c08d01160faa047c9c106da262202acebd164a27ea006c5d1003e108c4258a5b1b7e0e5442888ad109a1fe45238849111a0a9c1e3800b0d0e003466180550b4e3b3c5778daf136210ec0ce80e30b821efc1cc820d17e21e1c35c40558a76296c1ca83c7001604bc02a83d3178e04242e98c1d113a228421e88950b621172006c01f0846212c52d839510a222b42e882a7078e002c097800d0076169c6d7845d036a36e201dc6b9140201543418ebd1649003600f84231096296c1ca8851115a002c1e9800d0b4e36bc22e8db8801b0f4c1e8800b0d0e174400f84231096296c6df8395148e208c4268849054e0f1c1a086b9057e0e6c1cc815b050e1204109820d001a347c3b081ab0d5e1c7452280e300d614d401282b2801b0f1c3438399054e1ae4109829b001a0e6c3fc859b0886027c04e8169036e253c4a68c8312a9007e2e882a707160f1c005812f06120c1c16d803b003e14ec02a85a702720f540d881b51c550156343839b07322fe435c821f019a08847818eb8803f00ec2e882db060e0c2417f82a70716002c00f80d102720e546df87610eca0f5438d86af055e023c0d881b51b62164445388b11152036c07188bf0f9e291c610813d0876067444a87d51036233402a86d3091a120c31c82ab04aa11a209cc8fd11f61f3c4568cc31e0a36ba068c68707160f1c294812f06821ae4500839b07322dbc10f81a10362035c0c580d1019a001c006829b053a03fc04e816d03120614009850b0182012c09b87f7148e296c3b087650e3a1a5464d8534819b2fc42298b4c803f1a1c16d82a707160f1c2cd85a70b4616c41a086b9057e2dbc0d081b1043e12b45008dbf0736034406b8399050e056c17f82a70a5204bc09c87f50fee208c523801f0d2a0abc15885d917e20bdc3488007001a083404e80ff186a06240c280130a1613940608447009614cc3de85211489007e6df80d70ebe1c7c38e80cd0a66194c00f80250571194e522820d0e5e2d32256c2a70d72087c06b87fa843f1a1c1cc8213043e1dac1a442138d0e19941cc403b8ba20b6c183830905fe002c1e9868507aa23c447e88f7111a1f3c442803b0a3a042461d85430a5e04f40718dba807700ec34383c704260e621eac3950ca61abc3b24213850e0a9c1e388fd11ee23ec3e78829110a22b4661843b1b5e17ec3e087e10b8213dc45285d7095a327c3a7851f01c6369c6ac8d23041a2fc41ea8a8104260ae20d5c3c7068200ec15f87c1072a06aa343c3ab0e5e25521eac6950f0e28745108bad0e2500ee47d83c706820f5415f87c1073622940ad85d50962067401d445394061e0210bc21706a100ee35c83c707aa0e6415f834111ee221447e803b08a61a1a35cc72f1441114e07184528d0f23c41e383d50736056c240839906821f8415f82a70f660834332cbf10a5500ee14387e110521f3c153803b01c6369c6ac820d0cca0ae2342c3d30ba20b6c18383090016169c2d185b10ca623c447e88f7111a1f3c4148443178e330c71744438b4e0f1c1a083d508860e6c0ad848088871f043f085b10b46169c1e383d5057e0e64439819d0e9a110c01d468394062c9201dc287054e04e409f803b0572006c571820d0ccb089c5f888c50a571cbc75e87808887038c2958da70886189440646538c122b7431bc72f1251182639789c08bb31aac2ec8c590ee5176639c8c1a857f0afc4dc43d587160eac0f4895912a60f544a745d1878e09d42e8884b0bb20b6c21145d18b6a03840058a4715de30ec2e845d9814a09d22e8c5b5100e05f40ad8b2b12ca25844af8ec1164902962da80e1014a1346211884b148e296c5df8a7c814b173c01e85b501c2134447e88f70f9e2024442813f030614dc0528019099e34ba268c5cf007a16d40708a7d0eca2efc44587cf101204fc0c180a50032134469745cf9c221c744ef4275878e09d22c8caef115236ba26cc3951be22aa42d886a90ec9) (ReplayFast.packedGroup 6 0x256c18a8377173a2ca462786e2843f260410f82558846212c52d87fd1d11087e4c0830d06ee1cac10f897d11e222fc109cb9d06ba39244bf40d180020f1c4c184b912f21e3c3c185c10f02251429486d70db226644bf80d10396075c4a085bb0357343c4b88c53111e22d40d586950d6a29a44be41ab93061e3c3c08911128a1b5c4cc89410b7604bc10940d180020f1c4c184b912f21e3c0068781128a1b5c4cc8911034214543c180d10ea2265c0d5821782060ddc58e41ab8b82173c5a78941112e07fc2dd807d10a61f3c30c8423027a0bfc025860481a3260c3c787810db225fc4a286d7133224440d084b912f214743c185c10a5204bc71f894103fe16ec687897118a6223c52d875f0d2a084a006c001001a0f244b3400d800200344b383d307a2260c1e381ab0e9e1d3410b89810e9e1d344b9890f12da25ec0f285a7124e17ec45888a910a6296c1e780d0842f1e343c187810dba17044888973121e25b44bd81e50b4e36c469088a912f2296c61085e50eca02742668c56835706ac000800d12ce0f444c18997078e25cc4bd81e50b4e2a843b085c111fa23ec733878710a622b46de8e870bf62e6c17f895b014a13dc4b88941062a19ec1778c7d115e020402e823905920a1413f82930e8e09a432484a8841f190431d848708e106ae000800d078e26044c1897b0f1a07942d3892315410036006820f0002259c3a7874d00020f1c1e883d3035503463a7874d01a106ae4c18973121e25b425c878f12f21e0c08485c1169e07a444b83cf1982214c44a81aa842b369c69182170fd5083e006800112ce00041e383d107a6083c3c78982841f2c943c185c103d21a5c1e783950ebe25e45e3889710a625cc487896d112a23ac0d5c6f1084500360d5871f0e9a1d3c10a879300020f1c3c089450dae259c12a8793078e1e0c2e08b2500020f441e98911041e003212ac4c1133100360068bc7112e20e44898973062d00364ed800c845b2d8c53141ab800206ac1e88966835700040d583d312cd06ae0d58214843f25cc487896d09b225f210ac001130106ae1e38001025e002c29481ab14fa1d843af859b0d2a2444109c7930f021b5c3c185e1128a06845b1821311d219dc32342138f261e0c2f081a116c6084c474867712a9084e28487930f021b743c185e1164a06845b1846311d201f4476818b0cee160a0d5c3c70f262c943c185c111e2223454e81ab03d224545b7820f813e06820f4c8f1111a2f1c4bc41ad88c616ec52c41ab89d235544ed41a18f261e0c3c085e11da103465548cc119c10006000800b0d7103363238a09007724ac04e812f02062fe461189df12aa118c2dd807d032d0006000899707920f341e583c70075028e0708bd080771cbc4cb8751001624a44f08991007625540eb80e119d616d447e88f711f6202444288ad030605f461d806902c2033450285910bf6175c05188e4819b27ec49585ed00aa033406886e9046e2a141b48e5d1e461b8c190868d0d220b3201dc991132e1d443ad8415025e00ec50281e50b4e2a843b085c111e223dc3c18787111a22143d787070e0a1c2436c86dd142a14a41b481a106be27ec2c0847d020614742a1852f08de111c25089d4834324ac1b48d8d1e4608f4745403b9322265c097803b034203be1de8179026208dc1b480ef069106861de808e807705e44f0892913821d440058529025e258c06689fb0a3a068435383090ebe00ec55241a18bda24ac75e8a190f061e044a286dd0dae17842318647013a14242dd807d0c32160c0c5cb63188903364b185ed0a76034402a86c10d4e0c243af88f910ea1be45428a150cb211d201dc7510ebe23dc44288fd1052078437887d902720adc01d80cc82731d44147828b1b4e12ba098c80513660da45a68348811f023c091c1231411023e4028369069203f46c6400180021cbc4f0408d8b2e2ab2039c72f119100f65e18b53155900364da891d1551000600681d7000209d201dc5b1099e14ba000c2a7001a105c0f281e103a2075c1c583c7001604bc000803b0d4e023429d851d0c6e2dbc00e83951b7e0f3c00f89471312023c1d58c7d07fd007e17082e910e61ec43dd87dd10ee228406685d31042208c44688d70a7a1bec37c84850079007617082e90a3a1a9c47888fd11ee23e44468829110a21d415b82b50df61be400e84c900e61f5c3ec885510f2007c01e8d0d159a12142e981310a7d023609783c7054e00ec353838b0682062c0d08b6f07360e64170815b0d7202341ca8dbf079e1d7c44a87b10e3a21e43eb80cd104a208c44288d7003e14cc06d80e3148a08345f8872f01a1033615b82b5003a01ca046c2e105d21a9c47888fd11ee23e447d8829110a22dc43a82b7056a1bec00e84c900e61f6c3eb87d91026215443c85d5007a12c456487b1045a1d34312868a80030f1c006841707a20004084853b03ae07840e886870c120e6c1cc815b050e0234357869d02720e5406641398212147429d83d103ca078447888fd11ee294444687cf110a2f1c54e81ab042a1bc43a785a301c6369c69182171501023630481e103a202341ca8dbf0eca16c4066c6371551023647888fd14a222344148a9d056e0ad466d86f1003a02346918eea8003002c0eb81e503c207441a08cdb0de20d043e087e51142175409c86a7031606841cd839902b6)) (q (ReplayFast.packedGroup 6 0x11ec4ea855714d232240818a3b1165010639a872f079601041578a0680831cbc39a8a1f0e5e3bf413c87930dd214ec4c8809100810f2e0288a1e855f2814028c051132109e63c98dcb164a1b7413c855f055e3bec231895484f31b742ee87930a7611ec2ab8045038a027413c8954872b259c4bd805113090e463fb8a470717038453a436d84220e321a8c51316c10d0644184c684ab2814070800104aa212c66242b595b602d4141420f813a305c37087808343305c0d040558aa20d5c1ac8c04809f013c2ab40198032292a027c9dd0aa101064fd8991132e0cd42da8a19138227842f680e103ae0004005841500aa372c77e86dd142a010420685310376220444582af14a21f3c4ea804f027d024604889fb020f147408489de812316d450c89c113c224ac49480e103ae000429d8b251b963bf42038b270d8228545b1809f0082277c29881071102222c52888bf10a61f3c4048419027e060c15a8a390032093c0488a2b041e348c42d42b58b6a0384298888114a2027c4e089e1062e2ee438f806f012101062ee80010e4a0ad4418847b020601042a843178d2a1aac5d188e8856b00043928557020620c20c5c92b056a176c2f0809d16c614544768583056e19e40c586d711d2138c32343158b4a29ba186c1bb08190ac64c1800112e625b44bd81e50b4e297c20e874d0e9e1d4442588511b1e296c5778c21115a100c3b280e3099a36c42fd87b10b82215c3c1878d13021a7c27f845a855f1e4c28785dd1dfd09fe2e08c5283d300040058f3708361f0413388a503d2174c3a782ae80a30ac413f404f80a2013c048427f800209fc27384eb0bf10bde201835c84331d4428e853b02120cd41a78d0b101e20cc41b84eb088220f4523887f071a0e3c54e821885c30c24353841b1092212c5288a5b1bca2eba16dcda7195504e63a880010ebe23c447e88f71076214c442841d083632dc0f083010de21ffc09c838d07221c8c0b185a308010a7614e8a1e857f29843af429d8002002c4f089c1125225544c883ab077a265c4b18751066a297c14e851d1a162ebc419883d148e0e341c7828f051616340d782be853b00044cb875114be2814005899116ee3af450c8955082a27ec16d85dd12560a7216dc0010ea2297c502800b00a90b662dc8a5885ab195c51e42198b1a06bc3448219057f174c44e8da719790ae65af8420856f19e451e42b59996160c30942b3883a106c0e88266855f0ac400088fd055e214c0bd42b18002079452f841d0e3e294a157c1090002002c47888fd14a2214c5d78353083a106c19b81d105b21bc43e08da7114a029c2e942ab80022124478841b196e099a14ecdcb0dae0bf4206846303820a742cc864684ff0004005827e853b16ec666427f83ca169c52f841d0e3e1d3c424884b10a2294422e88ad069e22846d881070bad09e62318a590b7206b436b8dcc84cf0f3c1ca8cc084ab287c5778a04843f30cc4e94213842625fa10bc69105ee1b8a089c51f0a61029605289848003044c4c180011231044e39a8001014b1cbc50f401d8b5205f2006c267143500060058001130e029428e801d00020f1c4b9890f12da25ec0f285a7001a1d441e583cd17a22a843b080db01c6170447b88fb0f062214456852f0bf6130c10b878d13022e6c67f87c70fc221643db845b0c3e1002006c001003a25ec052853b001a0f1c4b48113130626042d381e5025e0ddc1af810317f2173c1cd831506121a9c68f4113801a000400e897b014a0f1c4c1878d0f0617046d888a7111a2e145a740a5800200744bd85a703ca25e44878973001a0d2c10b821f130202943a883cb079a1d8447e88f711f6214c3e78885115a36f44ba89b1197e2e6c08987d304f22e42052c997000200744bc8217043e26044bd85a703ca25cc00683c7001609542e081b50f0e0294211884b14b611741ca8db884ab169c0f28db10b2222c445480d701c2214c52d89411b7a3a1c3b289d105fe256c18a86951c8a284a10fc001122200341e3878d0f061e0477c85e30bca1b5c4cc850d00020f1c3c687830b8200744bd8db11152296c2d3800112221d9434a822c842f00044c142138f1e0ddc0688a8883630ddc72e41a7834e31aa0d5cb8d1a7e314a068c67b1ca1007e4c18945122212e43c18781034225e42e086d90dae25fc23e8999003e250407085b51a8211bc4b885750f91007e4c184b912f224440d0852902f216ec0ff81aa803b00044c1896d121e25cc2f6800d06960f1c005812f097225e428e80d1130206c40e581d703a2078420b82130e9a1d3c3a8899716de0b5410b801d0d4e0f3c00f42138362105c0f081d103ae072c00080d113020f1c4c1878f001a1e0436084b912f217b4005812f04260b541e58997042e0074774421792221e3c3c185e1013a250425c894512b60c546278c7d133204a428585bb163a1d0c30c421383c20744000896d121e25cc10983950d2e0f3c5544213800200341e388f1117e0ddc395821312f906c600080d1078e260c25c8979001a1e3c3c185c10f0206c43a88997014a108c424888d042e2d3a052c001130225cc1e382db0612029413a41b1800203444c083c713061e3c00687810d8206c410f82db04a906c600083c7130612e44bc851d1c7e0344006878f0f0617043c083cd0362265c13a84231c4e212213ac9810612) (ReplayFast.packedGroup 6 0x41e1308d6481df17046be40d186120de474a86f8819b03340008e06819b000408e409188a23142047c25d08120d9202acd010d75014602c823900710006000800b1442002c5ed40458d5635aa020c58515f100ee3978474803f1a7c32f8bcb0e36360a000c00100330f6402240018eb6006400080510eb61cbc39c813a8003006402085ed003e25e44c1890f12e625b44c0872b12fa00ec4b38213003e01042f68979121e25cc4b680191302260c395897d0076259c28e869f1112023c3c780010c36196454f862908ae01544cb84030f021b0413a86f91a6a106a01dc001021209e420e817b03a207a200fc0190eb60104000812f0e5e1ce450c89fb141a26a428e888912aa007c01d8a850806265c3a887fd11fa214c20d830901de258a01dc72f12aa1ce4506804113f624ac2f6875b0002002c4c8829d05c208640848963132e09e45af82b9164e106c0ff807b05fe0e041cb401f8e5e00643ad8739135201044fd851d111225544e0892913c228640478a0d025e285430d8659153e18a422b803b003e01564448751055629dc19e833b0272000a01dc72f0e7228344e0892913c2023c53489d50cb2186c314804113f614744448955125617b4000800b13220b8410c810912c6265c0d28b5f08422c9c0e585110642311a00cc75b003200ec028c2b1072900ee020875b000204bc3978a0504aa297c02889550ea2007e4cb8403075631f4098401980821e4c00c89831222007c56c8dc908f2143c5b18c48803f00644c1872b12fa01044bc8793003e2444000800b12fe015407089410076259c0d0840b0a2a1474488879306ee08b4068869512e201f6534881f116500ee4c185ed0432265c4888b2703fe145420284070f2619dc1168a3d0d1a1df40d6803a80ab00644bf804113061cac4be897900aa259c1bb80d1025a25c202ac01913061cac4be804112f21e4c00f896d12e6244448785ed0002002c083821900aa25044cb85c1164e101467381ad03fe00ee16c899880330064333872f026a26443c980190db224ac51e81a080331cbc49581351322068404a8793003203844aa803b19ce024201dc72f003203844aa8041125604d44c881a10e7228343c9812f0bb600ec3be8403132e1d4416a81ff0126025449587930a5203bc4b18b6303160adc18b859b1ce2275201dc72f12560684070895503fe035c049809513f614742f686e9001614ac36b8647007601f42dd835f067e067a00cc72f0e72283450a861b008224ac09a89910342025404f89fb0a3a27044948793019a339c3c18091080625544cb81d70b6a0e2c3a88bb91102222c35586a914ee1f3c404833b027e00640c140cd8e5e0104495813513220684049809513f614742ed81e10dae1df406641e18e5e01044fd8739141a28542e081ab13aa24ac09a899103421e4c15b413580821cbc4fd85ed0002002c0838219021225544cb81350b822f1c44b883906a609240f08f53142907863978929008227ec000810712aa002c2f68219132e04d42e08d0b066e1ce4506851d178e223c52389c106720b6c4168109112e20e41a98a5b10a61e4c49585e1009207fc04a809f0e3e27843748529025e015407187b7049e336c5b1818b0832166c18883170ec504d6495879319ce1dfc3c186dd01222c9a02ac1090a3a00045e38d0b181a225c4478339066e20e452382db06a6093c378404f8c5a3b4c50f4049813a2c9c51940418082246402a40459232260a020c041009e01143ad80410a7614a42ee80550e5612e4617878f0ac22fbc0e280490efe0bf404e88dd0c6a3104321874906ae243c4b9896d12ce26044be89710d3e04d202ac041130501160228054824f154466f855680ab0104027c2b10eb60e52022c0410a5204bc3c985dd1dfa372c59286dd009e07144c18045013a1cac61785610a2a11ec30b85190cea2b6c05a8357095623a409384db000a11aa020c7350e5e287c39c872f0e6a0154020813b800226a450281e50b4e35dc20e40418bba1cbc02a87390e6a24a44f089c1141a26a450c808f0082285462089d5089a197c68686290e361c843fe8b4113ad01063978055125227844e08a19011e1ce439a89a9141a17742f6804114d227542af854d0aa211b408186590c3624a44f089c1011e18a422b8451153e089453481a503a2078409d88491096213c45f8a5b10ea099c5cf863c8277173c4aa89c113c224a4000841b06120c1413387d112c623f41b483bd0f9e04ec1a441a580021074425884d14b61fe42968764811f000445e88b710a623dc15940558e5e015402087350002281412a8a5f12aa1d444cb84030756023a02ac0410e721cbc50687930bba339c6e586dd12563be404889550b6a3bf459281a50abe01520d2c0e108f627542ab844d02060d0429b40919256118c0d681a514b101063978735079628143978735143e177402087390e5e1cd429d80910c6a310449489e1138228344d489911432275409ac001089a197c68682af1096218c20e8f3702f607443f484d9092a23dc47c8135149222146f742af948e22d452d83cf15910246020872f0bba1ce439a8001125227844e08a0d1352264450a8a190cb2186c048855f0aa2040c13c841d08363cdc0e886f104ce23c447b8a51116e1a4c22b862884f321244258a5114b60d3c38f87fc81231cbc50a8739141a))))) (q (q (q (ReplayFast.packedGroup 6 0xe94109466d88ee357a335c3750cd3045c58e46678cf23802166cb7d0599086e30d86ab0ea216d43338d111c6a2ee43b1851f1182115c47e8d310516089c10d466794b6291c2da8df28ccb08c412d84631ba1198e12d850c8cc3001c0078be10e7603fa151c3350545195610189be857b0e8c15e44fb865a0af225cc5450971139e02f828486d70dac3d083f506bd0e461ba810709ce019423c437186e20e421e9c3f916ba0f5a181c46f0cba1a9c3a58b510d8e34744788d1506060c2c45f88d509f60f4a329c26106de3014328c3f509d1193622688de8423084400142d588ee0b52325c41b0efd0ae617c82b88c930fc41cd464589d2017c1fa464387ea10da320c38308560d8c29f463786ea0984170463582360272261cd931101110e47f8565135e110c261463384be0272316c46f183a39a45344625911a22fc674429b935a2f1468442578536095a1f3c00f052a0bbc4e4405587ce0152304c3e715310e461f3839082930f9c0a4432587ce0c921c0c3e707010c761f3831c86ef0f9c1bb436787ce0d9a020c3e7008108561f3821483d70f9c0f541e187ce078215ec3e705790ad61f382b480930f9c024420f87ce083a178c3e705e118161f38d008bf30f9c4cf45f387ce2542275c3e709d5178e1f38f2283e30f9c0f845d987ce3ce2273c3e709cd13661f384d884570f9c11545d587ce38e22e9c3e719b917461f38df68b9f0f9c5b645ab87ce2b5225fc3e7097d16961f38d3c89e70f9c279459987ce325a25cc3e7097116461f38c5e891b0f9c246458d87ce2d8a2c1c3e715c912ee1f384ba89670f9c25943f587ce0fd22c0c3e715b515561f38c168aa70f9c593454787ce2c4a2a2c3e714690fc61f383f081370f9c04d409d87ce027229fc3e7185514ce2e58cb10bed14b600088db0e7622ba09bc04b026d14ae33c85131b85147e38f872517710fbe2d3865f089a1a7c5d383ee8a330e8c4cb43658c6a0d92020c6350081085e31a821686533754194417b82f60ca2170c2e1065114366ef8328824f18d4093420f841e0ca2083c107065100de01b83288a172dac194449389260ca2282ce81065113be5428328822318d408844eb9bd20ca2274cb9d0651139e796832889cb3c1c19444dd8daa0ca226cc9a7065113467858328899f3b2c19444cd8aaa0ca2265ca89065113265998328898f18d474e44c3951e0ca2260cde3065112fe2a383288937126c19444b990d60ca2258cbc1065112be57d8328895b372419444a195b20ca224acc93065112365b4832889131b6c194448798320ca2242ca8b0651098e131832884bf097c19444838c920ca212dc25b065111de23b832889031914194447d8dc20ca223dc6df06510986130832888d3190c194409b8c6a026a231c66706511176330832888b719ac19444538cda0ca2221c6690651110631a84be887b18d437142698c6a09a221dc6550651108e326832888431944194441d8c960ca220dc6d90651105e31a847c881718d433e44098c6a11ea200ca2f06510ffe331832887df11342d38ee707d716ac29743e792221cbc49543e587462b3a1f0c5a302250f563ca878287a707a45d443d191721ff21e7c0d7003d0f2e3a88ee88723019408f8f4907210eae33d8748874f171c44688ff0a82312c08183c710150e5e2d38af0872b017c790414983e2052447943918ace309a192c43908660c941f8438186e628da053c74f014d0de65288354863b0e9c1bb81fd18be0fc418e4377886610e419883f086cf2c4c7a543658a26025433c87170dce0d421abc5a70be6308445443299a8e25fa02bc32900ad0d063ab8aaa867f16d471a41d583aa060a18ec31d08610cde0ae838e811b16a45d24055887210cc1fb8c2a80830d7c3628c69185610bc104887118fe2dc41cc8c0f02e6023415084b500820154169408b811602343c1431786ea09643658f2086230dd408b8f351e410c161c78a7f0ebd0b9e3c8878285c71a7c32f862885c30194336828085b71fcc4d542d98ce618ca018c03109ba11aa16ac1190aa50b1e2d78274857b10e4218820307e10ae63ab838f169205740af891a856f19d458342b38e521cb41c384151c2a27b458c832d0cee376c4e58e2d0e923cec1598ec313ca0adc75b87170e2213bc34a8ef500be09241428225058e1cac4f486bf05722dac4f542b99756295431542b7870e2c6419686771bb638b415989e71e761b0415b83870cee0cb47168dd30db207c404d8436856f27c44f98f271206296c3958be316a227a44a586ab18510ace218843903e20bf473941418282033c69642b18d5a0aec2678630855f1d5c67242ab8b6a1d7447d80e10f9614da151c75114ed0a763a88e3485230e6c15e83a0842b2c9c024878303860e6a0ebc39103ad078e2d3874b0b8e147414881091a422f1c1f383e503c6225c44787e11072291c5e280e3042909e669b876284eb1a9c3b24267948e296c64242558a261c5a116c2a3044508662e3854484270fbc63c41ff8d562d6a0f4c6c305cd07960ef842283c30d746028c1683af038469d41d187c20e34171876e835b12d425e86be834b00140078115048e03ac0a8410d8a8214f4086881c834309641d7418b9d5e05520bdc25f1e5104ee11f866f050904e61b3835c826b0f4c66b413187a20c0420d408b81160b0a096ca5b17c9) (q (ReplayFast.packedGroup 6 0x283c71b8eee83b7024431f824904b2097431a81f10caa1cc43a584eb03b602a425d41db81ae10543d181db1c2a147414d83a7110113ae048863f0492096412e863503e2195439885c708021ba47428ca10bda241c395886709d601946ad87459bc214fa398c401082a27ec7ac87910f3638cc362872b129a27fc4fe89f50b5e384a32ac375023e3d0c2d246418c4a055a31ac1f106ea195431a81528c7f0dd4320827b0c4b017c24fc3f507ad08663658a1881230dd410c80650122190413d409184322afc55a851d080215ec49489c10aee01940a483750492097412c86250206045c08d81451192181429f809d1c063a3450c809f141a127c67c8039144201dc03c878b12aa258c50f85a9058e23c447b888d117e22142a08e0b0a5e1b0c36480908c4b09641ba842b82a2099e4ae8982843310041ba84090c7e08641e383f507f20fb4215805f132e09ec142825906b21d1479887a11442255406b810f09761d5c2d4857d0c4a287c1338c631206333a312c79d0e61086631f840106ea2e1c3f482491702040c08d814b0a7e0a143a289d50afa086450f879d0e6e102a10cc53f050a195c3a289fb08de18944788e5b0eb61f9c463887f043228843af87951e011f9e29f82850e8a27ec5d58f088c7f10041ba85790ac61ae4365856d0d5e27544fd8a21143227bc50f846f0e96197436387e70fd20924664863e8fd30dd4320835b029609ea3f3c40106ea0f1c1fa842b1ae2017c6f547318e62102a3f2c9f913fe2d2c4fa44eb93a6273c5a589d889b3164c2f344bb821e27ba246cabf132e27ec5e98a1e88030dd413084eb0802123413d44018802123602f848c880313ac200826106ea123404a84d909de0dac118823d16f60fe425d44d989b2116c4c144bb89761b9426847e3944225544ea899713de27ec3ab85c70b5213fc55847e186ea09ec0a3805f0c8507ce10281f301391f7610285110c2d1f6e18383010de517ae1d680e918fa154c202840703ee266a0edc0ed03b5142625a85090c2a07242f545258aee30c2085c525021615023ecc3831c991f5e39d87728fab0c640f847b980421ee23e9c0650ae205623e8c6cb040e10da3d2c36f0d5e01543d281f50a7e10c21d7c36f065a0ebc3658430875f1b2c3d2414387621c3c11b837b0cc20964574814302360eba3e6c5790e91124628e846f09211f261b782611d351f1e060871909c60222059c0b3015a1292192c6c506491f061b7835e8b4b0fd45eb85a4876f1b2c1db47bf8d561d92133c5b504cd1ef63658d128dd713dc3758d668f77097c58547b98d5a1a6c113874086d703ac08b836a82cf045c0748f3502ce0272078c0f101d222623d8c5dd0f5f15842a647ad87e20e62273c58d09ce02723d5c1f50bbe185a3d4c67b0aea1d223d3c37b086210cc04b853e8a47148c2a047a587ea082402a479f82be05843a0479786f610c421981f50a7d0bd616982cb015e06ec17a479384c22dea3c7c4b5097a1aea3b9c72f13dd1dc60fa820901391dae28784a88c1b145430b43b78a2a18343214381876e0e0217ac2f501391b6633c86d88e271c643bc87128eab163438b42918d06101c3c381c305210c961d28325086208241f8474d8aea158423c45e98b2e17a20bec15f01b205f236dc6c108390ae636d82b883c71b6c0f147478db6323a0cec6db03391d0636d8a448e471b6c66d461d8db618721f4c6db07d1113e36d844e861f1b6c18746a58db61a92291c6db0a450f7636d83dc8e3f1b6c663471d8db62aa2388c6db10e51c2636d87c08e0f1b6c3f046fd8db61f32379c6db0f8d1bc636d8ae28ddb1b6c52745d39a4e09845cb847883371444251417785de174c21783f707ea01ec16482970d7612d426f817703351b9e2ee85630a9911c61958e9f12720a120f4c5d70db6227c44e885d112a11c40f446db8db62782371c369046209644388e7b07ea14fc031827a8dc3096c14046df8c2602f430746db8e5e25ca36cc50f0e311b5e248872119191b5612d869c8da715dc1038618860b1d4418241d18eae074201ec4030079051e1c1814688030e0c200468586e61a1232ac3830ca90b562b382d480ab0dbc02a45ed8bda1ea22bec5ed0af916162f68584841717b410545bd8bda16f22bfc5ed0afd1b462f687ae8a3717b428d45178bda145a2f4c5ed0bd1179e2f685e68c2f185c3d546118c221eaa30ac6150f55184e30987aa8c1f183c3d546198c321eaa102c2050f55082610487aa83e707cc3d541f583ea1eaa2dcc5b90f5516de2db87aa840f081c3d545598ab21eaa2b1c5630f55157e2af87aa8aef15dc3d546038c061eaa305c60b0f55183630687aa8a2b14543d545118a221eaa287c50f0f55180630087aa8bff17fc3d545df8bbe1eaa303c6070f5517862f087aa8bb7176c3d545dd8bba1eaa284c5090f5516ee2dd87aa83f707ec3d545fd8bfa1eaa365c7a70f5515b62b687aa8af315e43d546c58f4a1eaa35cc7970f5515862b087aa8ad715ac3d5420184021eaa35ac78f0f551abe3cf87aa8d3b11dc21045758aea1eaa34bc3ff0f1a128476187488d2714fc21b46898bf617dc0558c50806f0f7c01b46858f220fe421b468386420c4c04e464586423c820a3c1f104ba051c47944018c8a100233ec8870e3629241714535889a14d439082e28cdf0c7c1d88a568427) (ReplayFast.packedGroup 6 0x16c0f885c1029600cc2b4823b02ea0dd408f8ae90016288458e8555132e3cc44aa80190ea237f2019c14b1726052c0198375023e2ba42228c3d043e167c0a6879916f6098420481f102ea002c4c18b190ef6261a019c14b172607c410f858106ea052c2cf814d00660a1407b8f131305087e0f8814b023e0dd40ab806500be2dec12e8261043e027211dc1f10296047c1ba856316f60974130820314f20274087821f83921024630420380be08140ab41f19706052a0bac00d02ea25aa0edc07f08c905d6006872f1355059e1ba859f0ac6047c0b380d51cfa07042cb85e9163a05d20d5c9410ea63cd20c7c00508ce379c235407f896e136c03f82cc829f196430d869f0ea20f44314405181ee01e4028414b8fda27ea0a4c4790909051e70180bf1c2d04461898f6681eb085c3c340f180b6394a074c5150815014e52d83ca802b31b430c400d80a603a400a897100a603a400a800d06d628c2074c00d080201941b8867b0e5a1cac2bd8417124902461fa83f906b230145108e371431014e006805303b502260f8815080a70dac4c1401586ea005408f88f301e22ba40f8815702a215a41334015801a024408b81db0122014c0a58149023614fc08b847f001a10041ba85790d0a03d40448241046600541d388a281130dd4048811b00a605240a580f5080214fc34285790ae6040c006822501d20224088810188de30747348a4c81eb14fc3d185f306b210da074c091022e003473c8978811328447428a0a80a718940298203093d014e048811b0a7e045c23f800d08020dd40ac803300a60fd404e842f028e2b5c1a1821f029e1a1443880e90201014e006837502b200cc048811b0a7e045c23f8401043e014c464814f0439014e0d5821f001a0dd40ac80d70122046c29f8225080204bc3958685011203d407985ab031e27fc02989f2831f25f411d818f0b8e27e2044c091023614fc0068033022e11fc0808237046212cc0444101801a00cc04881170e5a040211dce851b6a27f2044c5170112309210fc3751b3e0034048811703b720144c141ab86ea0564048811b0a7e045c0a383f906b20a0c0d583af0d9619dc28a8b230c32064c63641ab801a00cc06b8091022e11fc1128401025e053c362872d0e56015439781010e52064c30985c1031e27fc4f981ab1421063e4be818f1b6a27e40d589ec831f24f40d589f0829f2324119840a828f00341ba81590066046c29f8117044a10041e987d10d5e1ae43628a19143e28844648db504662832048c37511e607c40788157001a23cc0f8837501e2054406b84010122270449489fb19a228840a3856d13de053c1ad824904d630cc3e88437141a2864357823b143e0c0c4b1414f812227ec0a3856d13de0dd400688f303e203c40a88cd11442035c200818f1432053c506823f1305063e1fa832b001a23cc0f8837501e2054401983af0d960edc61282c5031e087a0a3c09106ea23cc0f880f102a211fc29c857c812303c42b980910af103c6006837504da017c1fa835a812323cc0f880f106ea10040a880d701220cb439586770e5e381c39482830492051c4ff8c331421051e4bc8c330152283a048c0f106ea10041b0824901222794088c95713e503c61fc8bdc8123035c1ba8ae9080202444ff8c3317d50246200847f001a00cc07481110b52035c048846f0b8e3502074c0f11eb203a47b5411182222562048c00d0066228c1b58978801b10041ba81db028e0d8c1248259085602440ab815101ae003414d82b306ca3d644fd8f5f129a15e439587e513ea39d4460436586ea10ac0a3809102ae0034159829b02a2035c1b182590492076c20087f10b4a15a42b18b87132e288425d8a191e620f1c59786c70cba255448189070b52291c4338dec85672ad453389d485370dd40a3836304b210ac0488151065a0a1433b8266843f02242708508801b02441ba814706c610ac0a88157001a15e412c826681230d8c0a3809106ea017c1388642821f01942bb8156801b10042158091028e01540ed83750536043c0328b1902ae15c410f8437065a28744f680a90019087e1fa842506ca2862087c29b0a7610ac1b182490122051c02a840106ea043c2388491078e0fd4212805f0f42055c14280d70afa19dc159821f141512462158b8088e310ac0a383750e5615f4320410f821e0d8a215c36304ba024423843638122051c02a83750fc214fc2128362821f0244396814706ea097412c810f0856016c0a8847182360d645ae809c88570a6c0a3809106ea28644648117065a1e84321429b83b60244200837505361cb43958b19085627cc4ec8a1109fe0fbc2488a230b5218244ac442b9d0a272c71b89ce874f211c44c429b828e02441ba83a7086e0a6c1fa43a7828e14fc08d837501220154212835b04e205446f08adf0a76043c1d3857c828f1f540a343d386ea1d1421b43a780ca0dd40a484370a7e046c56f842a853710040ed8a211d0a2754032809106ea04bc101832b16ba11c413d83590ce6055c5068e37157d076e1e98091812218fc12e82590c6a076c3c8826683b7024431f825904ba18d40ed882f130d076e048863f0492096412e863503e2195439880d703b61b1435784bb1e5e287c7ae895483b7076c39a8ab683b7024431f824904b2097431a81f10caa1cc4200841506ea076c50f89ad0e56))) (q (q (ReplayFast.packedGroup 6 0xc402d84af0cae098400689ab00162884019853b06ea1cd417b8a1f09a2265c3a886c1153501fe0738a1e80ef00cc29d8051007200344d5807f011614a42be8077011e039203bc05b001a26ac1ba807702b1022e00689ab13de1cec018407f840a014401c89d500b61ba400689ab06ea01fc0ac81510ada040c4f7803100661ce439a8a0d135218b203fc00d00ee26aa01cc05b001a26ac0058a21006614ec1ba8637082e00e42bb8f21040a066c01ac03502b100e600689ab00162884790800d135600cc29d8637082e016c4b1830906ea051c50686a30c36196403f89ef011e03a401c807781ee00c201cc08f00b6001c00286e9001a26ac0058a2106ea054401c8077016209ec1ac89830e6a0d241e086d1011503a628e8447006a18a40a888b3117622dc081888d0f9623642a0852f0bde1bfa047c6590c3600344d5805b000e258c18486e9001628841ba81f7015e260c4ae873500720d2450f83c10da2111c7378ad280ff15c422f8d89034501461ba80e900fe232411c808f01da014450c40ed8646199a028c0ed01d2232411c808f0c6e0dd400689ab0016288479089830e6a270c0288a1f0752111c0a7899681db00cc29d80e9119208e40478637082e016c1ba8a0d134a19cc0a38e17161215dc122851a811f00344d5808f01cb283439c8030811f275411c805b001a26ac0058a2106ea00cc31380e5011e2c7417b84031e42040c12482611caa233c20585c10f061c145e140e581da0dd408881eb12aa00cc4f7851d089a039413d824904c22eac4608a47130614bc39a85b5143d039600689ab00161914510408f8c4e03b4074800d1356002c51086450e760dd402d8239022207ac13d80f104c2102c7908079054a1ccc1df407f81da00344d5800b14420dd401981170cd621bc0478f21132e092413081eb040a255403f89d501ca1cdc5068bab0e6623040968a1e81cb00cc29d8375001a26ac0058a2110de09840768f21040a275408b808f03d62554190805f039627bc2be851d0b52055406b80430a6228344428b0911562e6c50c407f801a26ac03f8237006101fe00689ab001628843358f2101da02f403f8117011e07ac4aa820506ea017c56289ef0b5200cc28e89970a7621bc130832115fa030c153892913820a1430286731432283430d80e7143e12343a880e51cb22a0419d800280ff00cc29d837510de098420b832100be128c25485f9031e09bc03f40ed81d200344d5800b14420dd407681171e42017c0a880eb006103a600689ab001628841ba839501d103b646480ed119208e402d800d1356002c51083751e422c8c190818713861ce402883a90e76076a0c3c00d006226aa076c00d1356002c5108f2106ea00344d5832100f23954612849d00a200c2074c00f04b22c8c79040c1836e0352021c869186608946f5403180660dd4076821f12fa061c4bb823b03e2017c102803101d2080c0ac80430182035c12482610f5230cc4b840e981da06aa060c05f06ea024c0d08683040a045c02188af04c2395403c80e9018100c607681f1040a017c049823b043e061c0058987006625dc28e897d0a760dd412089810722163428a84170c360304018852b12e2196c237801504ce054408185430c5a224c34a886715d9099e019837501ae05140178c3315d222bc124886e802b081402f80c102b200540c88618848300cc076821f12fa061c4bb81f1040a017c11d8375130615e439487a902b226141e789708477002c4c380ed0d6a260a074c51101d108ce12c8223138a085a0f8cf21029906ae2bc898282eb01942bb876a82370dd411989331e4103b601189828087046c08b837500be32040d088ae80471cb4011811b06ea25dc4c18043130e07c402d821f12fa03b41ac85550be626040d589710af619ec6c082b502b103b610f81f100b625dc4c18043130e008c08d810306ea05d4130849b08b63604076417592fa00cc4bb853b06ea105c11d897108de30740ba88931302219c75985f282eb113430d865907de13fc0ba423b86ea15ec33d83d7095224946a8421f8e56260a0f8c9771306010c4c38023022e0dd44578f2100be07c43388b0283e3008c08b88af04b20dd408d898312ee010c4c38f2100be17cc4c0803310e214ec4be81ab12e215ec58c867b09aa1de420b850483570fbc48c40ed8046045c1ba8871115e03b40fb83d681db03b46eb4175930a354c360878881db0dd402d815912ee008c081824904c2260c019857b12e211bc60e889310ce2eac74440618b822a52011cb811e56098412c803306ea053458e855512d206ac0768977004601820b3c7b701ca1bb2011c96d121e1c6c31186210046186c02740f982c2057438e40238b5214740ef8397023e2f446fe88fb004603742e188ad19761d02030c3751e5609640a68555035603b44bb85a90066147402f8b1d12d2098429d8417121e25b4097834b130603e44b8846f0e5226143a88397023e2a045e88dfd11e2008c19d888d183a0cf42e48060823f33cc1cb40f98af62f24395867b10020552076c3751e5609640a6855500be03b445780f9023d03b61ba814d0aaa017c076811f82aa15cc4c1403386ea052c0198567023e10243c9411f829600cc2b481f106ea047c5cb825d02ce03ac4c1414d8016261a08fc14b023e00cc2b4837515d223240a5811f0aae) (ReplayFast.packedGroup 6 0x23dc47d88bf1012221445680bb01ae2d3408981d91afa33f400e8a25035e07a205dc8f7110a23f44048bcf12aa03840ec8ca8816f00b44c180210e6a287c1b78cd1002a24ec4fd8c23016e265c3a8803b06de1ff472c88f7044a221439d8bcf13de0e2c4aa40b79cbe2c72048c6b9012102b636580918ee210da047c5590a99022e7078db680f738fc4aa40398072260a03bcb15079501461e383f9165e2882027c6b90d9628846da8a1880730594016836f007220145cb89fb047e2834112802119a6288409c836107ea040c08089d5180a024450c8db5008b287c1da87a4807300b46698a2106de00ac00a827d0e6a09ec32b8a1f0e9600e439d89ef008a1c3c5e789630076255409c833f07ea018c4ea40458e760dbc498802901fe2e5c6164039805a00ac0108015000e0dbc13d873504fa334c3718067016a02b401c8963008a0ecc4aa873912c6275450f8a210e96195c506833f02c901164ea8735143e0dbc39c86611a8a1cec506840b0d9601144f74039801e1cd41b783b102861ce46a282d30e1605da015c015127600ac01c89d500420054073853f06de013c5108e7b0a7e0fdc1b7887106560c6427a88c9002e287c18f8963065a0bfc135827300a228346688a190cb21a9c1fb89291382040c09281c7037e27ec07a878305861ae44cb875107962a6c5d98e5911e21b24361850309fa089c4468c510a4501461fb836f10e213d4464805d1b2e118416c841706be12940e384d70f06146c35c404f8a7e013c1fb87c0809f287c1968a190d8e0c7c4b186a70a7e0fdc1b782ff024204940df8417009e096413588c91932283470b82d909ee1bec46b8a5b09ae1af46c383cb132d013e0928121154d00e64c18021005a0cb450c853f07ee0c7c4b1836f08fe31a44fd803904e209ac39d89ef0e7201da021c7511cd500e61b78e7a805b0054015893a8043005449d8021005703344d54021805600844ea402b86de098422984e906de0fdc1fa853f1805008623f802b141a0414010402b86de0984274845d0ba60fd479e89328043005449d89ef004200ac4b187c9132e0dbc4c184ef07f228843ab802d01ae03844aa80e7179e241450f402d930600b445b88f71b6e0062016c44d0cbe1a8c6f788850e6a23dc6db8a1e80570dbc32886e90056114c4ea845d063e0dbc130893b012a32041b0835d07f200b45cb88c9164608bc43680b5015a02e411186e50876152c2a48039058202dc3b386bb0bda137c30840398dd229cc16989550772109c50f89a91cc2185a016c7c9132e0dbc130835d07f228843ab83c7012a1ba4015845d08a6134436086e50d221a340168a1f1352370451f402d863e1ccc1dc82cf0f4a01ec3f1402b863e0dbc1308e9705062e5c1ae83f500c611e421040219432118c130898306d239ec2c6827d100a2e5c01089ab0016288408381e108f100862318653029100560168a19002a0984231808a802b014400689ab005a28640058a21006614ec1ba8417009e00544ea80650cf2022c12e80210056024c790402b8cf21634302809d00562b42010c02d143200544ea867901160974019853b082e013c00689ab001628841ba8c1505e21cec2c6809d100a08f4289852b022e38f4389835e802b01440168015143200cc29d804f141a258c00689ab001628841ba8929138211fc2378021049209745d588c1118e22d443f8c01130630542c6809d0e76017c4f7857d008624dc526855d0f7100861ba800d1356002c510886f005a2864790805f0072271200aca19006614ec20b804f141a00344d5800b14420dd475e805313aa0084790836100be0cbc28a8103138a0054112856d020227ba045c00d1356002c510837514da3c82029c67902e900861248a0d0066258c00689ab001628841ba8929138211bc5d588c1118e291c45a887f1e420cbc28a80150ada27bc28e8937089a2e345268c530d5a1a6c297855d0042089c2c38740809f00344d5800b14420dd4790805f065e04ec018402b8a2600aa016c00d1356002c5108375005a013c3348038809f01444b1800d1356265c016800b14420dd40198f2100be014c007811710de0d7c7988261078e25540458a0d011e0814101856d02a227bc06b804e811f255418481df083e212c52d82c71d49022e00781171e6225544378249018600144b18225061224a44e086270d461964123895d02a2072c102841f1092212c42888bf136e208c45a88ad1c160aec15885a10d8601bc3a04053801a26ac0168039900a00c2016c051001a26ac0058a21006614ec1ba80391cba00b4029826105c221bc23c808f1191014e00689ab00a60394018404f809e14745db405381762834019802d132e022c4b1800d1356002c510837504b22ba408d81030ce627542378c1d111e014c02740bb806614ec20b8963001a26ac016808b0a3a002c5108f2100be1ba41ba86270d46186c32c8077130603945748317017e02ec06b81450946111c57040bb9e420c5c05d825900be024c019853b06ea149439a822304661b44175877f01d312f42f340e5805a00344d5800b14420dd4464895d06220d2439a83c0805b00344d5800b14420dd4334802d05ed023e272822c807300344d5800b144200e4790407793aa1ba4506840b0d4620ac49b4039801a26ac03b80330a76014401c847912c6349c50686a30612)) (q (ReplayFast.packedGroup 6 0x25e4237851d1b3a18e208bc0191c0e0fbc4c085a70016261c065844d12d2047c28e89790cee3cea02bc0191c0e002c4c3811709ee0fbc4c085a7019611340978c2111522a542fb89410396015c02286ab1ad604cc34b405785de0eb42f588af042a020402b4117889a0d5a065ce070032032c35a83ef1301032e3d1878d029a25aa05bc12f026501062d780ca804725c433d804112d6002c4c380b70d6a381c0008935022e008c4b340358952135425380bd0069045e00c872b12fa01044b5800b130e02dc3c689810d3e381c35a85a70e7e000449a8971069601943b2811711ee23ec44288ad024e0494096897905ba3ccc267412d8a3a14bc2fd84470789049e032800f0daa062c4bc80d717bd04960e581df02b21d4c4a041178cb2186c032869f0eca23dc45b8e1f0c520894223828517e60bfc27b8bb08197077c68f40b7808225ac7038001126a2c644b8404180821e8c0284041870a0102055c7b30e3d01064c0841512e202ac3c88ab90d8a261c3a580b719ee1cb4395897712fa169c34f875d11e2110c0208978816f02ac3c88987082a2ae43a586c513021b1c3958e0712fa169c34f875d11e223fc4d78d1712f102ae1d5897081371d0c025856080ef0e14025c0191c0e1cac4be83ef13021e8c23f872d00a219dc01b80770afe012c25f40778032381c395897d07de26043d1847f065a014433b8037097e374c04d8b5d09e500de00c89870e96381c395897d07de26043d185a7089a11fc3968415121e0e14196805100ee00dc49a857f0696132c2d2861b0cb6027c05b8381128207640708e831576220444580ab117e1f3c08b81a707d102de71a8044806f1cb400c8e070e5625f41f789810f46014423f80770afe24d44c3874b0cee169c2268967189a308447888f71066240c4428e8312820c744b48341006e2cf42e08103024d02ae3a58881110a23fc47b88ab0ede1d742fd86c10d2a1c5203bc019130e381c395897d07de260433b87a31e762f9a025c72b12fa381c3c889350e8615842b285a712e2196c1f789811ba60d9c1988077128207640708e831116221c3e78a49027e29340258a7a80ef1cac4be8e070f2205e418e85d512d20a7448f403f8d3e1d4420a861b0cb201dc3fe88f111f222fc47f8875130e1b1c3b78cad007e0f8c03d408b8d8a02da03bc6590c361a7c3a889870d8e01dc1328c1f0116345448782e507be0f8c11380ab01960942091c61b089a1144227412187be01da08dc5c50ed9045e1748b0c8227132c2f8411186162d5a086c0211321041e19583f0820b0e8c3d341018b2e070c2f340f598a20432076c0fb06fe1f4a065c8170de5030e20d8786817f14fc13b81a480f71be403d86f681770ce455140b7840210e2051c6cb086610c40fa85448123118c38b40858d961b6203dc0ab061d016629f809080ab114c36a4051870a3612027c3f905cd01162768962808314742e38494807b032c0848526807301bc0368335057100b61e383df0a3210ba015c02b071e162c2c78278805720fc41d880d11e216243b14021804200ac016803904ba260c01e8a2100a21dc40208225046e09b4137823f047a2834022836f009e36d421b805514320fd41d985150f8d0106016803904ba014401e8a21130609641248021002a24ec39a8a1f00b227ec020899700f61ce41d78a0d0116286203dc735143e0dbc02c89fb0b4a024c04f8a210e961cec4f7892913820ec41d9896312aa03842da8ceb11e223f447b88f9107623fc40488b7039a01ec5068d9713aa38fc55d80a70e4a1c8422481d10e121c740ce808480f7022c3558a1914d20bc44ea405994421cd450f874b0e7627bc28e8059076601ea02cca210e6a287c3a5873b13de1ce41d78be1135239ac5a64051807a28844c18f6300fe00f45108041132e1d5c4c1802d06de169404f8021007209641248015127624a44e08051044a08dc11f880512c62834061812315ee186c35583c711e223dc47f89b7116e32745fe876f0c5e171436786cd0de61c7422a87b680a30dbc2d280930e7627bc2d38c4d11e223fc02c88c91b1a0f1c0288bfd1432170417884091cf901662d38c4d11f622b447b888511e223fc45f883b0eae027c49489c100b23a3405d865701ae2d346318d7d011a1c9439084c503a226ec31d4041930600b41b785a5007209740158021002a0fb41d185d102461ce439d8735085e20140578040807b260c01c825904ba0924016836f0056008400a893b0ed20fe439a8091143e028c07a80b70a76048c6c6880500b23a3439d865713de03b43ca8777143202fc4cb83a30ba200f41f240bf817e0e5a076c3f90e6a287c39d89ef06de02443b489290cde10c42cc8963074625544cb829f01c203b410d813b141902de05180f50b82024c016898306de3344081802b007209741fc809100421cd4124801513f62fe461185e707ca1c3c25e8b7d016e28646438795016a04ec50681ad119e0d444ea40a3805a260c1fc8735143e00ac1b7803904ba02446688015127602742f181b9037e27ec21783e50e760ecc4cb89ef12aa1d4405140f5805a0fe41ea8093005a260c01083f90e6a00ac1b7803904ba02443b48259002a24ec50c80f5016e14ec0918d8d098e2014746865701db287c39d89ef14320dbc05f8397132e03961d18398817f169c4e088f111fa) (ReplayFast.packedGroup 6 0xc8c022412d846e0112094c3bd0089049e1d88044823f28b450c410787460dfc15e81070f4d045e40c80448227124c02240e991862d2a06dc27b04fa019420540cb85920112056c79f0725026e0ab80cf02b1022e103837d01071ef4022407d8e1221f203cc7270a7900fe287803e80ef04246d3847280b30f7c3ba4057878e0f7c21883a5132d014660388c8805f20641d2824305a60b2c01788c905260d2404180790852191c04e816f165500be121881905a600bc464404f8a1e1b4a024c74b0d561d8a021c21d04d100163978004807f07cc30b4037800a260a011c33507be2d2200dc5a70eb9001600289870032381c00d8971004615945f385748037006c49a8005130e0064395897d1c0e002c4b5847f006e1b14021803f1302014433b832d01361d344bc804912820e2c4408a51009e044c2448421021202b412483c706a5013e446851d1b52207c4b340499c0e00144c3800b12d600dc362803f1302014404d89790a3a006c1968043126a11fc00c872b12fa243c0bc822b0402022c4b48437123e0f1c355804912ce01f408940498a3a11343a58335175e203c68588330b9a291c61f8057171900fe0218005130e002c4b580370d8a381c00d89350e5625f4226847f00321d2c487869f055625041158969007e044c22d874901361d344bc842100b2042412488331c19010e002898700160e144b54037800a261c005803712d5006e3958005130e002c024896a800b001449a80430e56006a021c005126a013c2bc87290085013e4b8857b0045010e7278043130226141f78e88809711bc44688bf1a36314a024c01b009215ec03b8970800b012c002802300ee013c4bc80050046012c3c880431302177439689770f06151c10486df0c2e166c27b872b00321ec44be846d0cbe113434f86d6809f381c0258385000a012c3c8804f08b61d22027c04f12ce001401180431302243c6d4888f0e5625f402c8018809f0014011804b0f22010c4c0837307f21cac00c874906ba2b9c4be869f049224dc24040058e56012c027896707f200142b089790aea25c42b589770f22010c4c0890f12fa246402c888f099609fc3c1404f800a15844bc857512e215ac4bb80431302243c395897d12320164419804e80b3113428e8a47116a2e3429782d705c6015e07180db0b621872027c0050ac225e42ba89710ad625dc0218981009e36a4447872b116a304c4be404f809600142b089790212032c3c8845b070a1e0c24385e100b1001608b89710ade15944bb89790a3a013c67b800512ce015c2368a29111e296c4bb804313021cac4be80190d3e047c2d38d8a80af1cac4b3897712fa015c67b804313021a7c2d3810900961e44210824901d217043c183c707e62d944b440e98b4e2f1c6ba888e800b25e44bb851d00961e44097804313020dcc1fc8bdd0e561e0c00c8bf9038e25f41ae84c115ce1a7c10785e709b204a46118483096a0014444846b128202cc2c88196809f045c4b8856512f215bc4bb804b0f22010c395897d0e52186c4c2811f12ce06c41fc804f15ce2f7421e81c701d1047e02583850a3a1e440eb8941045625a41cb8751066a34da08bc0770095032e1e383f3069e0cd44b440438f1a010c395801b126a014402540438086015e39489848087381c021897100ae25ac08b8529023e032c021805712d61d0c29d857f065a374c056411f808625c402b811f12d5032e021897100ae25ac0658935023f01dc2bc40cb9c0e015c4b583f912ce0fcc4b483350ea20f1c395804312e2032c4be810b022f026c4bc410b8c36147440740438f1a1d0c395897d00ae25ac065861b0ade159415b86750aea25dc4bc89350e52006428e8dd3021613cc28987190e2e010c3c183c707f20fcc4b389690ea20cd440740438d2a024c4bc877d0bce10dc21881ad03fa0e944a0804312d1042e02b832d12d5032e3c683ff1ba612b425c84be80af1d0c3c6810b0196015c23c84a080af1e343a180cb12e2042c4bc872b12fa186c237865b019a006470389350a3a11342bc81170b4e015c261852e819715bc15b80ca8217156c2b480cb92ee000449a40b7864e0112025c0cd12d501262bc801a80630e94022401b80360124018896a8093003400dc97d0046259c00c8e07003625ac1c3804b0d8a1d24024845b12fa260434f82070d8a0e1c23f840914d222cc45b88f7016e1d2c3a88987132e0fcc3c184370bc214fa05bc61b0d3e1b141c380b712d20cd453b851d12f21ec401f40b784562b2c4a0404992ce006c4b583870046012c36280508037008c703844d0032002c4c380cb003625a402489810cee02da024c14f08b602da00dc11f0046002c4c380cb1c0e113400c80491302042c4bc81250036166c2da85c10c2607ec4a0410b8016261c011847f0bba1ec43bf840908d202de05b8748803704942da894103f604942da89410b62168c2cd869f0cbe1134487861909ee006c5c680d71346011418486ff1766235c38d88b505c5006e34f865f1102221c44688111492042c24b82e30c62006c30e41258a3a1134297867d1dcd0126703802308fe04942e085dd0bc225e423c80490a3a128428a82051dda1864447859b1b3504963c184050aa607cc306411f8046002c4c380cb1c0e113400c847f07de169c4c0811700ae1704325877f0cb6102430d86c10a9a)))) (q (q (q (ReplayFast.packedGroup 6 0x80a0c2c185040506360c682028327064c10141fd83fa080a0fbc1f7040507e60fc820284df0eec10142698766080a079c0f3040505b60b6820283130624101416982d2080a0b5c16b0405099e3b485ec84cb1da420942638ed21b92130c78717d909763bf8bec84b31e0c5f642558f022fb2111c78517d9084e2f08bec84231ae45f641f58d6a2fb20f7c47b17d907ae2028bec83c3101c5f641d587fa2fb20e1c3fb17d907062f28bec837f11f45f641b987e62fb20dbc3f917d906be36e8bec8353106c5f641a38ef22fb20c7c77717d906062018bec82f71e545f641778f162fb20b7c79117d9058e37786ea805f1cbc017402b8e9e00aa05fc0bf02a9022e2d4808a80b70cd402d403f8aee00fa0abc72f03510056096801482470cbc09140f786fe03da042c32d0109053e2bb87dc8277118c3dd41398b0207ba099c0050d6504a600286b0822f1cbc0dc411385be3812003c72f000d03c6560845317ed03ae1e683368197001449440c38bb62fb205bc005138102c64028be0809f08e4027408b81c207640c1405b87920d3202bcd370ebd01462ee8bec807700145064035865a1b2c116402583a2058c1c74017866a00e40ea82b8802b049c0aa80ca801f27ec02a847708a62574032837f156a13746ee8035042618cc6bf400786fe00544c889291382012c50c8735143e001c0078129024e04ec10189ab132e0f2419a803b0ea21a7c0a78e590ffa0c1401288f102be20ec1b68002801f005c075800e802f1cd450f81eb0e7627bc00a8991000e012c50c8929138206e446481b70692083439c820301ae00ec4d485b50cb2186c3b288f111ee22fc44288b70d422a7c29a8629004a113c151899702ae07a40d78017073e12f40b7878f1bf210f420881f5022d005e0f481550f1e045a007c12d0691001e003895d03621d6c003895d0096286400a899102c226ac5f6873b0e7200ec4f789a9038604b40898203132e16d419a83c9001e0c14464815b01aa046408a89fb02f6078404e812500be27542298284801f00544c883c90ea2005c025800712ba286449489c119d623c447e883b10a62cb41c6815f001e275423a82111949003e02d845301e20bfc0f0841f1bba077c2bb4007827206dc1018735143e012c00389970ea200544c883350e761ce44f789a90b6a1d8c478883b001e049c4d5818f071a0a1c111400f82720d2406b803b0e6a287c09c81b70406012c00389970ea21cec4f785b50e7226a43b188f7110a286445b853513aa088c09c804b000e05dc5be82e0800f04e439a8007001e04ec39c815700a2098c0f4839f02de1e3c058809c80971ce450680c30e6a04e450f81b70406012c06b80fb13de04cc4d58665011602dc02b81bf13a9015e2da8b89110e221452488f714d22f9434a80568267030c39a8a1f027206dc101804b01f627bc2da80d70e72283400a8991125227040058bed037e04cc33189d5081206044cb83350ea2095432686e713f5060609d8157022e068c1cf869500d2056c5348181101222f20c7c3c70792265c09d81ae8097030c09c81b704061ce45068735143e0d24093813b0e7605844d5899713de2fb400a8991037e012c33140c3837e257406181b11355030e39a8a1f00162fb44ae8739141a00544c881c3025a04cc10183490e7604ec4f7899700961434194846304be11e40c780f100be232404e81190bca03540e080c2809716d40058bed13aa24a44e084090cb6095411c86e7009627ea12ac65b0c361d4422685b503be0e5c6b58d0d168623c447d86990d5220ec45f88ad0e222cb46ec850102ba1c220cfc19f040509464cb87510af62afc28e824b002a2642125c3351019010e1be804280fb01f428342478b4e0062122c0310731028e1d180a28487062c0aa8b7d019509060aa842e84770e143494239800a1ba436581611d7908de5eb8770846b28344fd8e7713a908ce145828f0e81088e12d8222845f07cc2b185d8845b081c62140f9871a0e3c14480f882c3002c4d541478ea220fc47b838d071e1d8c144816102ba051a0ffc5a703fd07ee0fd820284570aa42e586f4843f11dc36d421b80be026c75341b592020e7a03dc1b500f507c61c281f0842b20a45ac42018402080a091c67904a9028e36581230145084e229806500aa0b542c140f781ee3d12107c75911c5080e002895483e305540f8419d84961f7a0b1c1630ffe1c1a0a3c7090339048e1f8820906ed010e1d184fa8027010c14140098026002206ec52101ba14c2008c457024500260088009040502c608b80b1028d080e29688ca8097147430d844d0096273202bc117132d011602b804480a30144022402f805e011205fc2a7017d03c6078804483eb0a4402241f1864a01120f7c2f5008907ae4e1804483d30f9c02241e18d0601120edc66f0089075e1098044834b0a9c0d241c79d5a01120e1c681008906fe0f780448373090c02241b7922e01120d8c70f008906be63b804482e30a9c0b841ad965601120d5c2a705e5069e68980448347302c02241a1854e2fc20cdcb3f0089065e5758044831f2bfc022418b958e01120c3c299008905de14b804482eb0a9c35f4081810201120abc2950089055618f8044829b0a9c1994149854e0a820a3c2d100890516165804482870a9c1e1413f8d6e011209dc3a9008904e611a80448267) (ReplayFast.packedGroup 6 0x3b94355812680a3015c00f40478422014201ec03b003e012c002829d0422053c4ea81d50a7e08b402f83830372265c3a881c30ac608bc10286df01ae047c4d4859b03261d8c47b8885116e14d425d89ef043a03ec01e8143008e066a02bc21103aa14fc028c29f006d012e01d801f0096015c002805100f2030c3a889fb01a2389408e40d1803e084c29f8211040210d41348036818708444cb8105006d01e600f80570422076c01b4057803e06e44cb83c7009601442e0814b000a043419a8d0b0239012e109801f0422015c025820710bd015e00f8051042601e414e81b9132e1d44029821110be082401d86ab0a7e0e0c1168057012215b42bc89ef13f6275428e844d1dca16d4134873c81230e0c10d4079842206dc11b804a80a7001c01b404b8a7e08ec55e8436807f0f1c0dc890d175d001e3978007127500ce397810c803f09e43f782db018a0b140628277003e158c028853b006607d416d803b143e00dc560803f13aa003c032804b00a6047c15a82050575014e2da803b0c361aac184865904ea2ec447888fd11ee23e445f8853116e21d431480d108a21b040b1826108da0f1c31e841f1292073c5cf404b83f603cc292403f8a7600cc2b1805108fe00fc08f82b5040a012c12c82ab035e06a40da840c807f01442b1844d0d5630f40fa83090cbe014c13d803e80a70f1c18488050ac601e42da827511fa23dc4298885116e107c29a81cb01ae014a03cc8050ac607ec079805381ee08bc6fc88c8807f2a6c38d8ad2803f007c0028020803f029401d801f023e001415a8991006e2b0403c85b5012229ac287803f00a6082c20b81a8812327ec23f82b1012211e432b865b0426030c0d4850b0b1a3d3203cc9fb0a3a00ec35581fb01e614944ea8479021e01e4048859b0c2a13dc11a81a681230ac432d81a680f3170410986030bfa16341608997066a1d44048861b08de01e2048c1a90121043e0a981030c5a0af200fc2db00761aac184803715821cbc4fd8991003e16d43df812511e223f447b89d5117e214c45b8065021e05340e581f3083e0f1c1648657168a0982164c03b0f7e23e443a80d104f71b04130414d80ca15dc39786e90d56149404d805712ba3a9c4028099029a09ec142824904b6195c278861b1c16058c5d8410f8426368402bc0650aee355c087401f8a3a1cbc49486e900761aac0fd80f30a4a2754094844d0562007c686859b0b620b044cb83350ea20f241828ca500ae031c114861c85831a1c1a4819902d6201213bc2c905b506d620481b4840b081430640098a1e002436c41f583ea0b04789827685930b0c06282c58002217a161c007006d0b061c487cc85770aec155c05100960aac12c42bd88c606a420e42bb80a2012c12c82fd061a10340e2810e857303cc6e742b783f603cc1bf8524856b07d475e42b18a3a1aac22683eb1c6900fe04c803e85570bf4153c1e10139079642688f703ca331418386a4840707ac10142a58d8a0e143d44237836e0dbc11b40098012183a01fc213007d0a660b4853e852f0cb414f429382f60df413481f9086610e40ea854484bb19240b4809c84ab138c043424f8412350a11fc32b053908e60d48260811f0a7404741b58ac6084c2a741a7835209720c0c4f9052505d61ed83dd1b461bb2094c11f141a197c4ea40c983520952047c1a902f6095202dc16b0735012e028825c807b0144047400989be1fbc00282390012191c346868f009600dc0ba803d0302097430085fd00a21cec00289ef0b7e0a8434380f3036a0dfc0a9403d932e032428786950b361fbc0028a1f001204a4506817513561d443b188fd10a623c4528804b09be191c34682391252008433c82990416264438b861b0132084c19a83c900b60bfc151803f00560d3c127841910be0a8401e872281931a542cd87ef000a287c0048129141a04cc0ba89ab0ea21d8c47b88b711e220ec528804b09be191c346867f047224a44e089d500420a644c8865b0c3618ac19a83c9165a18a4113822900560d3c064844b0e8105d601b80090472137c3f7837b052d012e002804a80130014004804b82c2020c02580368013164c11c825d001200da041c083006d012e3eb8739009600140ba8909141905d634a859b0fde001450f8a0d13aa1d2c738404b88c6012a041c0090535012e39d86cb0012137c3f7837b065a0a7c38b85bf0c1612f40ba81a68013012c1bd804b06fe1a3426f80088097137c34687ef02ea1c0c346870109be1fbc025823f05f6020c004c0090b6e1dcc150c00510be00044d5423f847e09f2025c0050095020e3b8808282eb1ce40ba423f847e05d40964297865a0a5c14fc20104d210e214ec1d50386027214dc6790a1e1b2c559429988c6097412a85ff03921d5214bc73b0b7d0026004896e852b287c4fd885f0e9639aa149c6ad0b5a01c422584d283a30f7c41d88ff03a2008c17c82af051e1ecc6784291870607e421c427f8ace105a0c0c18104a901ee36388f111f222fc47f8875144e328403d8a4084f31cec01b41c782d6071a125c8f116a101de28e824b0c3e01da13bc0510f5d082e2c68dc4840706bc12a417982f2082a0a1c179028503fe0bc80fe810f05e4043417382f205ca0cac195040506660cc820284e716ec10142718b72080a0f6c1ed040506460c882028103020410140fd81fa)) (q (ReplayFast.packedGroup 6 0xf84750808b062a0734535845700da017c11980570d821a2c1ed871c80bf0cb40bd867902461c5c14e84f7171e088a023c269086210e40fe829c808709a415c40418076007c0008041006e1fbc021811f001a011c02f806102de287c1f7816480c313fc32c86a30c36041c4cb833500c20f641f78751058e16bc3b98e591766345454088f111f21cb4113822905521b0c21f883b030224a4056406186fa07e41348433047e10e202fc72f13a9010e002817b0526010c5358a1f0b5e265c35587510ec623dc45b8a690fad011e086898b13261cb41f7898c808300ec023811f0cb21a8c00f80010082017c1c1800d0c3626444e08929006e039c50f82c711e223dc45f88b7153e18a411282270e7627bc00882a3132e06e407283a3042e11041cd80db04c214fc0e08100808f00040328383001a0cb433c8091000205ec19683830862199c1a280368083011c006838300ca07e4020811f00be287c01b826901da00cc15c8e65132d017e0b78b18808f07e41c1817704de10cc11f829080830cb40bd8679012210da00ec103026d004e0088bbc80030b6c01b800100be007c01d87ef0026007435183090e5e1ba409489d5143e13fc6c8401d83be047c00280b714d6043450f86ab1d5616bc47e88f711f6214c3e788b7115a007442f8a830f8a35f42808131078e170411c861b0cb618ac31480a1044e122c378813c803b001450f810d14d6032c05b811f06fe1f5c3558eab11f622b447b88b711fa2024478883b0b5e077c2268a69018629c453284630352265c2e0822504c207840f584e680271fbc01b8001003e017c01d8013003a1a8c184872f0082287a00ec47f03be047c00280b70196217c150810d143e1aac75585af008201a40f288fd11f223ec1808307132e22dc4298809115a2a0c09a83c70de61c1c00e81a9008d007642c861b003a05fc0c1815b01be03641d08d230f6e0a1c113824d0fbd00760378071055a11643174013806e1f5c02f80130612007c01d86a30dd21fbc01b800103be1cbc50f86d11d5623f447d8853115a107c1e3806104b1004e01b87d7003e00ec02f87ef000a287c35580011d5623ec45688f7110a23f4404885311e2223441d85af021a047c33c80cb016e019423f803703be14a400e80c3132e01cc00981a9001e147454a87c500f216cc2e08261078e107c4a4830100f9004e08f867900ca0dfc009858d0e1a377404f88151569004e0028021023e19e4032837f0cce0a0c0098091100a110404a8099074205e4069815080e700dc02f8001003e077c05b80cb000a04343f78a1f007616bc3558eab11e220ec47e88090186265c032811f0cf2214c00e802106fe02740398349100a080c009858d012e069204ec1a9019204ec09182a680e700dc02f8001003e077c05b80cb000a04343f78a1f007616bc3558eab11e220ec47e88090186265c032811f0cf2214c00e802106fe027418d858d00e603046ee84410ace0e8448085cf02a102760028021023e19e4032837f01220272061c75116860cd41e4838d165a03ac18083070516057c0b387da803b287c2d78021021a0dfc0ef80d712ba0074118821d02b60a0417f825b08822d0c20f8af3132d03060e281bb02a1027e255827f094901ce33c806506fe01cc1408115100902762d4867900ca00841bf866700260d0c4028095013206bc0bc820b0446026c0a884f70b822ad40818e290be9024659b801280e70dfc02f80650cf20a0c140858d0686201406081a480031fbc01b800105421f5a034c3c90ea20afa000c03b003e017c00080370e760b6c00280b70196287c086803701e60dfc08f80c50b4e1efc47888f711f6294441d8885115a01a4343899707920cd43a8838d05120a3c0398a6b00ca19e40488b4305fe0a14402809d13f60acc79f409d972a11443444091932e0cd41e4837f0396079c0e9815902a21bcc15982510206205c30d811306a901ce2d387bf11e220ec19a875107920e3414586ab060a23dc442844d171207fc68680c704520aa43da81d3168501a60028a1f0b4e1efc4788a51021a00dc079837f0d56047c1a48225100a00cc4cb83c9066a1d4418281ff02b629ac06a80650cf2040c08a858d050609241aa403386fe03cc1a48805046205c40b5839b073e07840f58149013a12dc0fb85bd0581000601b8033006e1cec01b82db018a0004176803b018a00dc16d805f06121a8c00f837f01e601a4343899707920cd43978a1f125228fc2d383ef0ea223c447b8b4313aa294441d81cb03ce074c032838d02b20544144828b0566040c379825106aa205c30d825280d3017c16d803706fe03cc01d80c506121a8c00f8349044a08f41188073132e0f2419a872f143e169c3a883051686209c0ad81cb00d20652039c349044a00640398bfb02d623f410a839e80f306cc2e48b4e80bf0b6c066805280971d9468888f70e362ed2023c0ef04c1007e3f7801f014900f607085b5089a340a00fc03d003e012c1088258807b00ec00f83c70372075414e853f007a027c4cb8005021a24a44e0821100a2093c0238037024e059402bc6ab066a1d4407085b5028e1d8c44288f110760e341478a6f01f101461bd8036807b007c0dc89970ea20a7410481d50a7e00ec02580050042084449d8383045a053c4ea803d13f602442b689ef0a3a113402885b5006e) (ReplayFast.packedGroup 6 0x46000800b05b60dec13480030e9604844cb801111fe29041e3802d05320e6a008c03b00060004351824a801b001413c800100160b6c01b82690076000c35180190e9627bc00d88fb115a23dc44288f111fe2234374875b04ce24a44e0810d06f60024229800d127633ec4fd847700aa2d345f08421096209ac3608011055e265a006c00100160b6c1bd826903f203cc0218291017e02c2004c00111f221d447b88b711e223fc45f80030e9600ec35186c70c36196470f8ca1144e1be437b811b0455000e08f8037000a05940018a6b001a000400c874b00761aac01e801e8007001408e80030a1e004c365800d025e001400080190e9600ec355875b006e007c2da82950ec6157c3d588f10a8a23fc086800906f60a6c2e080a30d8201644cb401f8006004c01b86cb06f60a5a006c013000a24ec01b800502ca000c00f8a6b006e00d4134800500320df410380010e9600ec355844d0b6a012447b88b714d21994012800d13f500964ae856302a603dc08c88c8803f013c0418084802700040028160801b14747724003823e001401b810d02ca000401d8019001a2bdc47d88ad11ee221447e880911e223fc47c85af0006217c0ec874b0d56032c05b80e1111200f4045808d0b3a26c4299851f062a1c84037806d0a0e1d1c43d88770f6e1bf4113828d0339003601b800100160b6c13480190e9600ec35580050006217c06580b7021a0dec39d89ef048e006c0f188f111fa23dc47d89fb107623fc44288b7115a14cc4d8800d0cca118c5a68349044a193c0ff8489088e275425884770d8214ac157825d132d003600282690e7627bc1968021021a00ec355861b14d2275433c800d002620140b5839b0c92018c04840138cf209a400283491ba23a7c5a682210f59004621c843103fa0fc2006c0010e9600ec3558997066a0f7c182802b05f200943da822908ae038c026806b004d000e08f8005021a001401b8165000a00dc000800b05b61fbc0528003007616bc3a5876111e20034332895d11ee2214355837d019602dc29480a9001e29ac0ff844d1dca037411282290e4a0d240e88518801b0cb401d86ab000a0df40b28001000a00ec0548d6b13f60acc4ea867900ca199c10e880512ba3cfa001c00100160b6c01b837d04d207e40798349044a0064000874b00761aac002837d001a0cb439d87d9021a00b44f7801b03fe23c44ea88ff0cf201945908091001d00060198001002200dc093872f00321d6c00f803b0e760dec0aa81b1002627bc06b817b0b4e28644d48e23115233fc00181d913ee00fc4cb81b901ca06b44708241030e00bc04b878f02e500fe2d38e23115235f43a88be51576029c73588fd08ae20240e6808b0bae3c7403a40038e5e0fbc4ea85a701ae24a44e08157169a265c10687510eba341477188f708ae147429088b713f6000c70f8054806700440294013825a05541bd812703b610e40dc829d027202bc05a80150d1e090a008c7ef006e004400f803b0026047c019803f0d461cbc50f893b058e398447e88f711f627543e78885115a114c0b2801d9cc227540ec85af01c22c441c58daf0a6e13dc4fd85c1088e11dc264801d094900fe0198013023e00dc00087ef008205bc0868a1f02ca007c16388f7110a0004006803706f6004401d852907de00fc4ea8997001e01940dc83a3073614ec28e890102022f1413080d7037e0222020c0330026047c01b80010fde1cbc083810d143e265c0b2803f803e0b1c47d88ad11ee2214478888d10760cd43a885af007624a44e08037002214a41f789d5001e14740ee85b3041e03d41ed80f88067004c01b80010fde004400f803b008e05bc019893b023e011c0b7810d04d21cec4f78a1f0b4e0fbc4ea803f08a60dec020850504c22d342e08be10962108c4fd826b1b323482020c11f008e05bc086873b13de287c2d383ef13aa00fc22981bf03de063c020804702de09a41bd80e500b606ac207825c80831cec4f78a1f07de275408689291382265c3a883cb066a23c447b8a51111a01044fd807717a10106229810d08ee155c63d8420807f114c023816f143e09a4351837b078e06e414e842d0346265c74f85050ea20f2c19a8305044a2d3432788f102b6111c5288195016600fc23b89fa8067000401b804702de1fbc50f803b0026047c00f82690e7627bc1f789d5021a0dec00881f901e60ae40198065016205444cb80bf02060f2c19a80f1085e23c412483c706f1004e01b800106f600440bd81a908c60cb438b808f017a02e421c8345050900463f780370082000400f803b00be186c08f86a30cb20044025816f138224a449d8a1f058e23c447b88bf110a22dc70f8629044e004c0b2404b80c20044176872f03b21964351861b138224a450f810d058e16bc3a8833511e223f447c8e59117e202443a82270452289c0be811102ea1ecc182815d0e0d00461bd8269008e05bc4e08929143e043439d89ef0b4e00444cb81b9073605a40b5853f0162061421740118cb21a8c30d83cb0ea20cd402588f11cb229dc45f82270021011e134837b008e0cac29f829d03da10ca02fc00102f600dc02f8061932e06e4082405f8fde001450f801f000200dc0bd837b065a011c020885f021a00ec30d81650b5e076435587510ec623f4404817d11f622b447b888511e2032c05b80e1007a))) (q (q (ReplayFast.packedGroup 5 0x14421c40078d8a055471040058002002c16d8003000e07c40868019000e00141a585b500021d2c13c800b05b6000c018803b12760554070803706f6075c051800f0ee2047c735875d005a27ec47888f711fe221445b8a410a6a007c4ea4007932e006401b85b500021d5c01d800b05b6000c3978007025a049c0868155001e1d8c01e88f113aa294441d8ebb00460924143818b002a051402e806304a9003e000800b05b6000c01d86950d3e00340074011800200ec12480e904b5003e096815506f6049c0ed813908710036362821880130014000800b05b6000c0aa80190e961d6c004803b138224a44f7810d004224ec0f189fb001e1ba434f83ef001a099c00d89d511e211dc47f8037024e06c41bd80d7087201147718141199d003e4948001138227bc004893b003204340f189fb0b4e002c16d800302aa1d2c08f800f08c600dc09381b1025a0dec3328dd1032e2d3412f802903b203fc06780110b0a16542a8802d1cfd00463028bd9037a0724217400f925200044e089ef001224ec00c810d03c627ec010800b05b6000c007847f0812161401b8d5f0361003e08f89ef0032169c010810d0002002c16d800302aa1d2c4ea8679006e049c0d8812d06f637440cb80d71d3e110402e8015028a1a54099813f0036388c04388f7120606340c48191110a00b44c7400d8076186c000874b00061a7c32c807b003500261618003806e1cbc13c803b000600244ea89ef003200043a586e902520cfc00c80130076000c00489d513de000401b844d0dd204a400582db0d4609a467a8ed48013001413c800d00fe27bc000874b000600ec3fe88f111fe24a44e0800b05b604340108013001200dc0078453002224ec71289fb0abe015423b8017132e0e8c00e83c7004a14fc2ef84cd09622a440d0839c804b002c16d83a3078e1e5c01686070a9900763a5821f0edd005e07085b500021d2c001803b0ffa23f440488f1107623dc1ef801700ae00e41148457009a1f0a008c453040e15dc03280f70136232440286e0801f00043a5800300761ff447888ff0c36396460f8a410176089c114830b0155002608689ef00fe00043a58003007600343fe88fb115a23dc44288fd0f9e24a44e086a301520024229801d006e003c49d400d8002002c16d800d054a09e400840138002002c02882da8023000400582db006e09a400682010032000c374810d00420adc1bd893b0022114c0098997003e0094058816b01aa04ac1cd4025969a0d1c12d850504ae3494131401f88a6157c23b866d0d3a0d24136892480270004001874b07960f7c4788a5111fe1dbc3608423096209244fd81091c19) (ReplayFast.packedGroup 2 0x9c43238187038e091408b84290691003601b8997066a00041ef800b05b6003c006834b127600643a580050402000c48f803b02aa06c41bd812d01fa2d342178df9002209940c5827d012607140e480670932114c08589fa8027067c0cc808102d605b40f488c8801f000400582db000a0804001891f02aa)) (q (ReplayFast.packedGroup 1 0x1ce413c800904f2031400182c30002002c16d8003000a247c1008007021a00643ad82790006000400582db000a003c006873d0402247c247801304e6) (ReplayFast.packedGroup 0 0x6e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2486810 : (runProg 6 (evenMask 217) (s2486810,get4 s2486810 0) p2486810).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h44 h58 h59 h60 h64 h84 h122
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2486810 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3445,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z800,Z4147,Z800,Z800⟩,Z1591,Z2465⟩,⟨⟨Z290,Z3707,Z290,Z290⟩,(R u84 Z1020 84),Z1819,(R u37 Z2703 37)⟩,⟨⟨Z491,Z3881,Z491,Z491⟩,Z1184,Z2029,Z2886⟩,⟨⟨(R Z677 u30 30),(R Z4030 u26 26),(R Z677 u30 30),(R Z677 u30 30)⟩,(R u84 Z1435 84),Z2272,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3527,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z849 65),(R Z4166 u60 60),(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R Z1631 u28 28) u64 64),(R u57 Z2499 57)⟩,⟨⟨(R u7 Z335 7),Z3754,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1072 u69 69),Z1865,Z2765⟩,⟨⟨Z531,Z3925,Z531,Z531⟩,(R u84 Z1220 84),(R u57 Z2074 57),(R u57 Z2926 57)⟩,⟨⟨Z705,Z4071,Z705,Z705⟩,(R (R Z1499 u89 89) u125 125),Z2333,Z3307⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3596,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u84 Z906 84),(R u37 (R u1 Z1678 1) 37),(R Z2620 u59 59)⟩,⟨⟨Z386,Z3786,Z386,Z386⟩,Z1111,Z1905,Z2806⟩,⟨⟨Z573,(R Z3962 u26 26),Z573,Z573⟩,(R u122 Z1329 122),(R (R Z2193 u44 44) u59 59),(R u122 Z3092 122)⟩,⟨⟨(R u71 Z745 71),(R Z4097 u60 60),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1550,Z2382,Z3328⟩⟩,⟨⟨⟨Z185,Z3652,Z185,Z185⟩,(R u84 Z952 84),Z1754,(R u84 Z2677 84)⟩,⟨⟨Z453,Z3835,Z453,Z453⟩,(R u7 Z1143 7),(R u101 Z1940 101),Z2850⟩,⟨⟨Z609,Z4010,Z609,Z609⟩,(R (R Z1391 u89 89) u123 123),Z2255,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z775,(R Z4126 u60 60),Z775,Z775⟩,Z1568,Z2418,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3458,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z804,Z4153,Z804,Z804⟩,Z1597,Z2472⟩,⟨⟨(R Z298 u69 69),Z3713,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1025,Z1830,(R u37 Z2719 37)⟩,⟨⟨Z503,Z3885,Z503,Z503⟩,Z1197,Z2051,Z2894⟩,⟨⟨Z683,Z4036,Z683,Z683⟩,(R u84 Z1440 84),(R u37 Z2281 37),Z3291⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3534,(R u65 Z63 65),(R u65 Z63 65)⟩,Z883,Z1639,(R Z2562 u58 58)⟩,⟨⟨(R u7 Z343 7),Z3759,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1077,Z1869,Z2770⟩,⟨⟨Z541,(R Z3933 u60 60),Z541,Z541⟩,Z1224,Z2117,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R u7 Z714 7),Z4075,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1531,Z2342,Z3311⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3614,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z917,Z1723,Z2639⟩,⟨⟨(R u1 Z398 1),Z3801,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1123,(R u37 Z1909 37),Z2813⟩,⟨⟨Z579,Z3968,Z579,Z579⟩,(R Z1335 u89 89),Z2205,(R Z3103 u123 123)⟩,⟨⟨(R u71 Z751 71),Z4102,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1554,Z2389,Z3333⟩⟩,⟨⟨⟨Z247,Z3658,Z247,Z247⟩,Z969,Z1762,Z2681⟩,⟨⟨Z467,Z3854,Z467,Z467⟩,(R u7 Z1149 7),(R u37 (R u7 Z1971 7) 37),Z2859⟩,⟨⟨Z628,(R Z4018 u26 26),Z628,Z628⟩,(R u84 Z1422 84),Z2259,Z3211⟩,⟨⟨Z780,Z4134,Z780,Z780⟩,Z1574,Z2432,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3486,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z817 1),Z4157,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1604,Z2483⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3719,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1046 u5 5),(R Z1839 u44 44),(R u101 Z2742 101)⟩,⟨⟨Z515,(R Z3904 u26 26),Z515,Z515⟩,(R Z1205 u20 20),Z2055,Z2907⟩,⟨⟨Z696,(R Z4047 u60 60),Z696,Z696⟩,(R Z1471 u30 30),Z2299,Z3297⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3572,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z892 84),Z1654,(R Z2567 u58 58)⟩,⟨⟨(R u71 Z363 71),Z3764,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1092,(R u37 (R Z1888 u5 5) 37),Z2780⟩,⟨⟨Z547,Z3938,Z547,Z547⟩,Z1228,(R (R Z2140 u44 44) u58 58),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R u7 Z722 7),Z4080,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1537,Z2346,Z3318⟩⟩,⟨⟨⟨Z159,Z3618,Z159,Z159⟩,(R Z938 u20 20),Z1729,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u65 Z418 65),Z3824,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1127,(R u37 Z1915 37),Z2829⟩,⟨⟨Z593,Z3975,Z593,Z593⟩,(R (R Z1365 u28 28) u59 59),(R (R Z2219 u105 105) u123 123),(R u57 Z3112 57)⟩,⟨⟨Z764,Z4109,Z764,Z764⟩,Z1558,Z2404,Z3351⟩⟩,⟨⟨⟨Z267,Z3666,Z267,Z267⟩,(R u84 Z1002 84),Z1787,(R u84 Z2688 84)⟩,⟨⟨Z477,Z3873,Z477,Z477⟩,(R u71 Z1165 71),(R u101 (R u71 Z1997 71) 101),Z2866⟩,⟨⟨Z644,(R Z4022 u26 26),Z644,Z644⟩,Z1426,Z2264,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z790,Z4138,Z790,Z790⟩,Z1582,Z2439,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3503,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z830 1),(R Z4162 u60 60),(R u1 Z830 1),(R u1 Z830 1)⟩,(R (R Z1627 u28 28) u30 30),Z2487⟩,⟨⟨(R u71 Z330 71),Z3739,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1058,Z1852,Z2758⟩,⟨⟨Z523,Z3916,Z523,Z523⟩,(R u84 Z1213 84),Z2059,Z2911⟩,⟨⟨Z701,Z4066,Z701,Z701⟩,(R (R Z1495 u89 89) u125 125),(R (R Z2325 u105 105) u125 125),Z3301⟩⟩,⟨⟨⟨Z87,Z3579,Z87,Z87⟩,(R u84 Z902 84),Z1658,(R Z2615 u59 59)⟩,⟨⟨(R u71 Z367 71),Z3780,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1101 u30 30),(R u101 Z1898 101),Z2798⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z3948,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R u57 Z1251 57),(R u122 Z2159 122),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨(R u71 Z736 71),Z4089,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1541,Z2359,Z3323⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3635,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u84 Z945 84),Z1734,Z2648⟩,⟨⟨Z441,Z3828,Z441,Z441⟩,(R u7 Z1135 7),(R u101 Z1936 101),Z2837⟩,⟨⟨Z598,Z3979,Z598,Z598⟩,Z1384,Z2250,(R u57 Z3123 57)⟩,⟨⟨Z771,Z4113,Z771,Z771⟩,Z1563,Z2409,Z3373⟩⟩,⟨⟨⟨Z285,Z3690,Z285,Z285⟩,(R u84 Z1013 84),Z1813,(R u84 Z2692 84)⟩,⟨⟨Z481,Z3877,Z481,Z481⟩,(R u71 Z1172 71),Z2022,(R Z2881 u64 64)⟩,⟨⟨Z652,(R Z4026 u26 26),Z652,Z652⟩,Z1430,Z2268,Z3246⟩,⟨⟨Z796,Z4143,Z796,Z796⟩,Z1586,(R (R Z2460 u44 44) u64 64),Z3434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3446,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z801,Z4149,Z801,Z801⟩,Z1592,Z2466⟩,⟨⟨Z292,Z3708,Z292,Z292⟩,(R u84 Z1021 84),Z1822,(R u37 Z2710 37)⟩,⟨⟨Z493,Z3882,Z493,Z493⟩,Z1186,Z2031,Z2889⟩,⟨⟨(R Z678 u30 30),(R (R Z4031 u26 26) u60 60),(R Z678 u30 30),(R Z678 u30 30)⟩,(R u84 Z1437 84),Z2273,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3528,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z859 u89 89) u113 113),Z4167,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u57 Z2503 57)⟩,⟨⟨(R u7 Z338 7),Z3756,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1073 u69 69),Z1866,Z2766⟩,⟨⟨Z535,Z3930,Z535,Z535⟩,(R u84 Z1221 84),(R u57 Z2076 57),(R u57 Z2927 57)⟩,⟨⟨(R u7 Z707 7),Z4072,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1527,Z2335,Z3308⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3610,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z907,(R u101 (R u65 Z1692 65) 101),Z2626⟩,⟨⟨Z387,Z3787,Z387,Z387⟩,Z1112,(R u37 Z1906 37),Z2807⟩,⟨⟨Z574,Z3963,Z574,Z574⟩,Z1331,(R (R Z2194 u44 44) u59 59),(R u122 Z3094 122)⟩,⟨⟨(R u71 Z746 71),(R Z4098 u60 60),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1551,Z2383,Z3330⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3653,(R u84 Z186 84),(R u84 Z186 84)⟩,Z956,Z1757,Z2678⟩,⟨⟨Z455,Z3837,Z455,Z455⟩,(R u7 Z1145 7),(R u101 Z1941 101),Z2855⟩,⟨⟨(R Z621 u5 5),(R Z4014 u60 60),(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1392 u123 123),Z2256,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z776,(R Z4127 u60 60),Z776,Z776⟩,Z1569,Z2420,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3469,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z808,Z4154,Z808,Z808⟩,Z1598,Z2476⟩,⟨⟨(R u7 Z304 7),Z3715,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1028,Z1831,Z2722⟩,⟨⟨Z509,Z3886,Z509,Z509⟩,Z1198,Z2052,Z2896⟩,⟨⟨Z685,Z4038,Z685,Z685⟩,Z1447,(R u37 Z2285 37),Z3294⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3545,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z885 u20 20) u26 26),Z1641,(R Z2563 u58 58)⟩,⟨⟨(R u7 Z344 7),Z3760,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1080,Z1870,Z2771⟩,⟨⟨Z544,(R Z3934 u60 60),Z544,Z544⟩,(R u84 Z1225 84),Z2124,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨(R u7 Z716 7),(R Z4076 u60 60),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1532,Z2343,Z3313⟩⟩,⟨⟨⟨Z141,Z3615,Z141,Z141⟩,Z928,Z1724,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u1 Z402 1),Z3806,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1124,(R u37 Z1910 37),Z2815⟩,⟨⟨Z581,Z3971,Z581,Z581⟩,Z1341,Z2214,(R u57 Z3106 57)⟩,⟨⟨Z758,Z4105,Z758,Z758⟩,Z1555,Z2392,Z3337⟩⟩,⟨⟨⟨Z259,Z3661,Z259,Z259⟩,(R u84 Z997 84),Z1763,(R u84 Z2682 84)⟩,⟨⟨Z469,Z3861,Z469,Z469⟩,(R u71 Z1158 71),(R u37 (R u7 Z1973 7) 37),Z2862⟩,⟨⟨Z631,(R Z4019 u26 26),Z631,Z631⟩,Z1423,Z2261,Z3231⟩,⟨⟨Z785,Z4135,Z785,Z785⟩,Z1579,Z2434,Z3401⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3491,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z821 1),Z4158,(R u1 Z821 1),(R u1 Z821 1)⟩,Z1605,Z2484⟩,⟨⟨(R u71 Z320 71),Z3721,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1051,(R Z1840 u44 44),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z519,Z3905,Z519,Z519⟩,(R u84 Z1209 84),Z2056,Z2908⟩,⟨⟨Z697,Z4048,Z697,Z697⟩,(R Z1472 u30 30),(R u101 Z2304 101),Z3298⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3574,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u84 Z894 84),Z1655,(R Z2590 u113 113)⟩,⟨⟨(R u71 Z364 71),Z3775,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1097 u30 30),(R u101 Z1890 101),Z2783⟩,⟨⟨Z551,Z3939,Z551,Z551⟩,Z1232,(R (R Z2141 u44 44) u58 58),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R u7 Z723 7),Z4086,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1538,Z2347,Z3319⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3619,(R Z162 u20 20),(R Z162 u20 20)⟩,(R Z940 u20 20),Z1730,(R Z2645 u123 123)⟩,⟨⟨(R u65 Z424 65),Z3825,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1128,Z1931,Z2830⟩,⟨⟨Z595,Z3976,Z595,Z595⟩,(R (R Z1366 u28 28) u59 59),(R (R Z2220 u105 105) u123 123),(R u57 Z3116 57)⟩,⟨⟨Z768,Z4110,Z768,Z768⟩,Z1559,Z2406,Z3353⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3670,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u84 Z1003 84),Z1788,(R u84 Z2689 84)⟩,⟨⟨Z478,Z3874,Z478,Z478⟩,(R u71 Z1167 71),(R u101 (R u71 Z1999 71) 101),Z2869⟩,⟨⟨(R Z647 u69 69),(R Z4023 u26 26),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1427,Z2265,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z791,Z4139,Z791,Z791⟩,Z1583,(R (R Z2456 u44 44) u64 64),Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3506,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z833,Z4163,Z833,Z833⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u57 Z2490 57)⟩,⟨⟨(R u71 Z331 71),Z3750,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1060,Z1853,Z2760⟩,⟨⟨Z525,Z3922,Z525,Z525⟩,(R u84 Z1215 84),Z2061,(R u57 Z2923 57)⟩,⟨⟨Z702,Z4067,Z702,Z702⟩,(R (R Z1496 u89 89) u125 125),Z2329,Z3303⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3589,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u84 Z903 84),(R u37 (R u1 Z1666 1) 37),(R Z2616 u59 59)⟩,⟨⟨(R u71 Z368 71),Z3782,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1102 u30 30),(R u101 Z1899 101),Z2800⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z3957 u60 60),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R u57 Z1253 57),Z2170,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨(R u71 Z739 71),Z4094,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1542,Z2370,Z3324⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3644,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u84 Z947 84),Z1735,Z2650⟩,⟨⟨Z444,Z3829,Z444,Z444⟩,(R u7 Z1137 7),(R u101 Z1937 101),Z2839⟩,⟨⟨Z599,(R Z3999 u26 26),Z599,Z599⟩,(R Z1388 u89 89),Z2252,Z3158⟩,⟨⟨Z772,Z4116,Z772,Z772⟩,Z1564,Z2411,Z3375⟩⟩,⟨⟨⟨Z287,Z3691,Z287,Z287⟩,(R u84 Z1017 84),Z1814,(R u84 Z2693 84)⟩,⟨⟨Z482,Z3878,Z482,Z482⟩,(R u71 Z1174 71),Z2023,(R Z2883 u64 64)⟩,⟨⟨Z663,(R Z4027 u26 26),Z663,Z663⟩,(R u84 Z1431 84),Z2269,Z3247⟩,⟨⟨Z797,(R Z4144 u60 60),Z797,Z797⟩,Z1588,(R (R Z2461 u44 44) u64 64),Z3437⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3449,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z802,(R Z4150 u60 60),Z802,Z802⟩,Z1594,Z2468⟩,⟨⟨Z293,Z3710,Z293,Z293⟩,(R u84 Z1022 84),Z1824,(R u37 Z2712 37)⟩,⟨⟨Z496,Z3883,Z496,Z496⟩,Z1191,Z2033,Z2890⟩,⟨⟨Z679,(R Z4032 u26 26),Z679,Z679⟩,(R u84 Z1438 84),Z2275,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3530,(R u1 Z45 1),(R u1 Z45 1)⟩,Z864,Z1634,(R u57 Z2506 57)⟩,⟨⟨(R u7 Z340 7),Z3757,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1075 u69 69),Z1867,Z2767⟩,⟨⟨Z538,Z3931,Z538,Z538⟩,Z1222,(R u57 Z2080 57),(R u57 Z2928 57)⟩,⟨⟨(R u7 Z710 7),Z4073,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1528,Z2340,Z3309⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3612,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z909,(R u101 (R u65 Z1698 65) 101),Z2627⟩,⟨⟨(R u1 Z389 1),Z3789,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1119,(R u37 Z1907 37),Z2808⟩,⟨⟨Z576,Z3965,Z576,Z576⟩,(R u122 Z1332 122),(R (R Z2195 u44 44) u59 59),Z3095⟩,⟨⟨(R u71 Z748 71),Z4100,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1552,Z2385,Z3331⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3654,(R u84 Z187 84),(R u84 Z187 84)⟩,Z958,Z1759,Z2679⟩,⟨⟨Z458,Z3840,Z458,Z458⟩,(R u7 Z1146 7),Z1957,Z2856⟩,⟨⟨(R Z625 u5 5),Z4016,(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R Z1393 u89 89) u123 123),Z2257,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z777,Z4132,Z777,Z777⟩,Z1571,Z2427,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3477,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z811,(R Z4155 u60 60),Z811,Z811⟩,Z1600,Z2479⟩,⟨⟨(R u7 Z305 7),Z3716,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1030,Z1834,(R u101 Z2729 101)⟩,⟨⟨Z512,Z3896,Z512,Z512⟩,Z1202,Z2053,Z2905⟩,⟨⟨Z689,Z4041,Z689,Z689⟩,(R Z1469 u30 30),(R u37 Z2291 37),Z3295⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3546,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z888 u20 20) u26 26),Z1642,(R Z2565 u58 58)⟩,⟨⟨(R u71 Z361 71),Z3762,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1088,(R u37 Z1875 37),Z2772⟩,⟨⟨Z545,Z3936,Z545,Z545⟩,(R u84 Z1226 84),Z2135,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨(R u7 Z719 7),Z4077,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1534,Z2344,Z3314⟩⟩,⟨⟨⟨Z152,Z3616,Z152,Z152⟩,Z932,Z1726,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z410,Z3820,Z410,Z410⟩,Z1125,(R u37 Z1911 37),Z2817⟩,⟨⟨Z583,Z3972,Z583,Z583⟩,(R (R Z1363 u28 28) u59 59),(R (R Z2217 u105 105) u123 123),(R u57 Z3110 57)⟩,⟨⟨Z759,Z4106,Z759,Z759⟩,Z1556,Z2394,Z3338⟩⟩,⟨⟨⟨Z261,Z3663,Z261,Z261⟩,(R u84 Z999 84),Z1765,(R u84 Z2683 84)⟩,⟨⟨Z470,Z3866,Z470,Z470⟩,(R u71 Z1161 71),(R u37 (R u7 Z1974 7) 37),Z2863⟩,⟨⟨Z635,(R Z4020 u26 26),Z635,Z635⟩,Z1424,Z2262,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z787,Z4136,Z787,Z787⟩,Z1580,Z2435,Z3413⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3495,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u1 Z823 1),(R Z4159 u60 60),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1606,Z2485⟩,⟨⟨(R u71 Z321 71),Z3722,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1054,(R Z1842 u44 44),Z2753⟩,⟨⟨Z520,Z3906,Z520,Z520⟩,Z1210,Z2057,Z2909⟩,⟨⟨Z699,Z4057,Z699,Z699⟩,Z1473,(R u101 Z2311 101),Z3299⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3575,(R u65 Z70 65),(R u65 Z70 65)⟩,Z895,Z1656,Z2594⟩,⟨⟨(R u71 Z365 71),Z3776,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1098 u30 30),(R u101 Z1891 101),Z2791⟩,⟨⟨Z557,(R Z3942 u26 26),Z557,Z557⟩,(R u57 Z1248 57),(R Z2142 u58 58),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R u7 Z725 7),Z4087,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1539,Z2348,Z3321⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3620,(R Z164 u20 20),(R Z164 u20 20)⟩,(R Z942 u20 20),Z1731,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3826,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1129,(R u101 Z1932 101),Z2833⟩,⟨⟨Z596,(R Z3977 u60 60),Z596,Z596⟩,(R Z1367 u59 59),(R Z2221 u123 123),(R u57 Z3117 57)⟩,⟨⟨Z769,(R Z4111 u60 60),Z769,Z769⟩,Z1560,Z2407,Z3359⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3675,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u84 Z1004 84),Z1791,Z2690⟩,⟨⟨Z479,Z3875,Z479,Z479⟩,(R u71 Z1169 71),(R u101 (R u71 Z2000 71) 101),Z2875⟩,⟨⟨(R Z649 u69 69),(R Z4024 u26 26),(R Z649 u69 69),(R Z649 u69 69)⟩,(R u84 Z1428 84),Z2266,(R Z3237 u59 59)⟩,⟨⟨Z794,Z4141,Z794,Z794⟩,Z1584,(R Z2457 u44 44),Z3432⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3521,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z840 65),Z4164,(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u57 Z2493 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3752,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1067,Z1856,Z2762⟩,⟨⟨Z526,Z3923,Z526,Z526⟩,Z1217,(R u57 Z2067 57),(R u57 Z2924 57)⟩,⟨⟨Z703,Z4069,Z703,Z703⟩,(R Z1497 u125 125),Z2330,Z3305⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3591,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u84 Z904 84),(R u37 (R u1 Z1672 1) 37),(R Z2618 u59 59)⟩,⟨⟨(R u71 Z369 71),Z3783,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1104,(R u101 Z1901 101),Z2803⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z3958,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R u57 Z1254 57),(R (R Z2191 u44 44) u59 59),(R u122 Z2998 122)⟩,⟨⟨(R u71 Z740 71),Z4095,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1543,Z2376,Z3325⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3645,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u84 Z948 84),Z1751,Z2653⟩,⟨⟨Z447,Z3830,Z447,Z447⟩,(R u7 Z1139 7),(R u101 Z1938 101),Z2841⟩,⟨⟨Z602,Z4008,Z602,Z602⟩,(R (R Z1389 u89 89) u123 123),Z2253,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z773,Z4118,Z773,Z773⟩,Z1565,Z2414,Z3380⟩⟩,⟨⟨⟨Z288,Z3696,Z288,Z288⟩,(R u84 Z1018 84),Z1817,Z2694⟩,⟨⟨Z483,Z3879,Z483,Z483⟩,(R u71 Z1175 71),Z2025,(R Z2884 u64 64)⟩,⟨⟨(R Z675 u30 30),(R Z4028 u26 26),(R Z675 u30 30),(R Z675 u30 30)⟩,Z1432,Z2270,Z3257⟩,⟨⟨Z798,Z4145,Z798,Z798⟩,Z1589,Z2462,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3452,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z803,Z4151,Z803,Z803⟩,Z1595,Z2471⟩,⟨⟨(R Z295 u69 69),Z3712,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1023,Z1828,(R u37 Z2716 37)⟩,⟨⟨Z499,Z3884,Z499,Z499⟩,Z1196,Z2034,Z2893⟩,⟨⟨Z681,(R Z4033 u26 26),Z681,Z681⟩,Z1439,(R u37 Z2278 37),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨Z61,Z3531,Z61,Z61⟩,Z871,Z1636,Z2541⟩,⟨⟨(R u7 Z342 7),Z3758,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1076,Z1868,Z2768⟩,⟨⟨Z540,Z3932,Z540,Z540⟩,Z1223,Z2086,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u7 Z713 7),Z4074,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1529,Z2341,Z3310⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3613,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z915,Z1712,Z2630⟩,⟨⟨(R u1 Z392 1),Z3791,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1120,(R u37 Z1908 37),Z2811⟩,⟨⟨Z577,Z3966,Z577,Z577⟩,(R u122 Z1334 122),Z2201,Z3097⟩,⟨⟨(R u71 Z749 71),Z4101,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1553,Z2388,Z3332⟩⟩,⟨⟨⟨Z189,Z3656,Z189,Z189⟩,Z961,Z1761,(R u84 Z2680 84)⟩,⟨⟨(R Z461 u26 26),Z3841,(R Z461 u26 26),(R Z461 u26 26)⟩,(R u7 Z1148 7),(R u37 (R u7 Z1962 7) 37),Z2858⟩,⟨⟨Z626,(R Z4017 u26 26),Z626,Z626⟩,Z1421,Z2258,(R u122 Z3195 122)⟩,⟨⟨Z778,Z4133,Z778,Z778⟩,Z1572,Z2430,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3483,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z814 1),Z4156,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1603,Z2482⟩,⟨⟨(R u7 Z311 7),Z3718,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1032,Z1837,(R u101 Z2736 101)⟩,⟨⟨Z514,(R Z3903 u26 26),Z514,Z514⟩,(R Z1203 u20 20),Z2054,Z2906⟩,⟨⟨Z695,Z4042,Z695,Z695⟩,(R Z1470 u30 30),(R u37 Z2294 37),Z3296⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3550,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z891 84),Z1653,(R Z2566 u58 58)⟩,⟨⟨(R u71 Z362 71),Z3763,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1089,(R u37 Z1885 37),Z2773⟩,⟨⟨Z546,Z3937,Z546,Z546⟩,(R u84 Z1227 84),(R (R Z2138 u44 44) u58 58),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R u7 Z720 7),Z4078,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1536,Z2345,Z3316⟩⟩,⟨⟨⟨Z156,Z3617,Z156,Z156⟩,Z935,Z1728,(R Z2643 u113 113)⟩,⟨⟨(R u65 Z415 65),Z3823,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1126,(R u37 Z1912 37),Z2824⟩,⟨⟨Z591,Z3973,Z591,Z591⟩,(R (R Z1364 u28 28) u59 59),(R Z2218 u105 105),(R u57 Z3111 57)⟩,⟨⟨Z761,Z4108,Z761,Z761⟩,Z1557,Z2401,Z3339⟩⟩,⟨⟨⟨Z264,Z3665,Z264,Z264⟩,(R u84 Z1000 84),Z1773,(R u84 Z2686 84)⟩,⟨⟨Z472,Z3868,Z472,Z472⟩,(R u71 Z1163 71),(R u101 (R u71 Z1988 71) 101),Z2865⟩,⟨⟨Z641,(R Z4021 u26 26),Z641,Z641⟩,(R u84 Z1425 84),Z2263,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z788,(R Z4137 u60 60),Z788,Z788⟩,Z1581,Z2437,Z3424⟩⟩⟩,⟨⟨⟨⟨Z35,Z3501,Z35,Z35⟩,⟨(R u1 Z827 1),Z4160,(R u1 Z827 1),(R u1 Z827 1)⟩,Z1614,Z2486⟩,⟨⟨(R u71 Z327 71),Z3724,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1056,(R Z1844 u44 44),Z2755⟩,⟨⟨Z522,Z3910,Z522,Z522⟩,Z1212,Z2058,Z2910⟩,⟨⟨Z700,(R Z4062 u60 60),Z700,Z700⟩,Z1487,(R u101 Z2317 101),Z3300⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3578,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z901 84),Z1657,Z2613⟩,⟨⟨(R u71 Z366 71),Z3778,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1100 u30 30),(R u101 Z1892 101),Z2795⟩,⟨⟨(R Z567 u28 28),Z3947,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u57 Z1250 57),(R (R Z2143 u44 44) u58 58),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨(R u71 Z733 71),Z4088,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1540,Z2356,Z3322⟩⟩,⟨⟨⟨Z178,Z3632,Z178,Z178⟩,(R u84 Z944 84),Z1732,Z2647⟩,⟨⟨Z440,Z3827,Z440,Z440⟩,(R u7 Z1132 7),(R u101 Z1934 101),Z2834⟩,⟨⟨Z597,Z3978,Z597,Z597⟩,Z1373,(R (R Z2222 u105 105) u123 123),(R u57 Z3118 57)⟩,⟨⟨Z770,Z4112,Z770,Z770⟩,Z1562,Z2408,Z3372⟩⟩,⟨⟨⟨Z284,Z3689,Z284,Z284⟩,(R u84 Z1008 84),Z1799,(R u84 Z2691 84)⟩,⟨⟨Z480,Z3876,Z480,Z480⟩,(R u71 Z1171 71),Z2011,(R Z2880 u64 64)⟩,⟨⟨(R Z651 u69 69),(R Z4025 u26 26),(R Z651 u69 69),(R Z651 u69 69)⟩,(R u84 Z1429 84),Z2267,Z3245⟩,⟨⟨Z795,Z4142,Z795,Z795⟩,Z1585,(R (R Z2458 u44 44) u64 64),Z3433⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3524,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z843 65),(R Z4165 u60 60),(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R Z1630 u30 30) u64 64),(R u57 Z2497 57)⟩,⟨⟨Z334,Z3753,Z334,Z334⟩,(R Z1070 u69 69),Z1858,Z2764⟩,⟨⟨Z529,Z3924,Z529,Z529⟩,(R u84 Z1219 84),(R u57 Z2070 57),(R u57 Z2925 57)⟩,⟨⟨Z704,Z4070,Z704,Z704⟩,(R (R Z1498 u89 89) u125 125),Z2332,Z3306⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3593,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u84 Z905 84),(R u37 (R u1 Z1677 1) 37),(R Z2619 u59 59)⟩,⟨⟨(R u71 Z370 71),Z3784,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1109,(R u101 (R Z1904 u69 69) 101),Z2804⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z3961,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R u122 Z1327 122),(R Z2192 u44 44),(R u122 Z3091 122)⟩,⟨⟨(R u71 Z742 71),Z4096,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1549,Z2380,Z3327⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3651,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u84 Z950 84),Z1753,Z2659⟩,⟨⟨Z451,Z3833,Z451,Z451⟩,(R u7 Z1141 7),(R u101 Z1939 101),Z2843⟩,⟨⟨Z605,Z4009,Z605,Z605⟩,(R (R Z1390 u89 89) u123 123),Z2254,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z774,Z4124,Z774,Z774⟩,Z1566,Z2415,Z3382⟩⟩,⟨⟨⟨Z289,Z3701,Z289,Z289⟩,(R u84 Z1019 84),Z1818,Z2700⟩,⟨⟨Z488,Z3880,Z488,Z488⟩,Z1182,Z2028,(R Z2885 u64 64)⟩,⟨⟨(R Z676 u30 30),(R Z4029 u26 26),(R Z676 u30 30),(R Z676 u30 30)⟩,(R u84 Z1434 84),Z2271,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z799,Z4146,Z799,Z799⟩,Z1590,Z2463,Z3443⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2486810 ok2486810)
