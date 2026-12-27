import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3506559) (lf 286725) (lf 286725)) (lf 10920940892388331929608) (lf 62128917192777) (lf 13577312605488242360368)) (node (node (lf 82209907429036952849055752) (lf 126455112319016) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 62125695639569) (lf 1810525) (lf 139104060407996)) (node (node (lf 972865490711134344) (lf 116561118134336) (lf 972865490711134344) (lf 972865490711134344)) (lf 104466222637226) (lf 1013430876934635680) (lf 3227943)) (node (node (lf 1008911880453030032) (lf 139654889193596) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 125908377215173) (lf 13355992209000642732074) (lf 3473751))) (node (node (node (lf 188423) (lf 13422362631) (lf 188423) (lf 188423)) (lf 102816082665643) (lf 6107603027) (lf 1007699)) (node (node (lf 3556941843) (lf 126455380754476) (lf 3556941843) (lf 3556941843)) (lf 132504104607913) (lf 8389369933) (lf 3195139)) (node (node (lf 6241394701) (lf 13422420040) (lf 6241394701) (lf 6241394701)) (lf 1135011022429913260) (lf 57731273252903) (lf 3391797)) (node (lf 29140078370853) (lf 12101532530700077023300) (lf 132507057873069) (lf 3424615))) (node (node (node (lf 79791760605864921497911300) (lf 16912449543) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8707709976289488486564) (lf 118761551593620) (lf 206716307161192)) (node (node (lf 1237015) (lf 131953475846196) (lf 1237015) (lf 1237015)) (lf 1387137825643986964) (lf 8523620447) (lf 3326221)) (node (node (lf 12819095707) (lf 16107823216) (lf 12819095707) (lf 12819095707)) (lf 140200551833759) (lf 66527500755017) (lf 3375425)) (node (lf 1368103) (lf 128657491869900) (lf 1957999) (lf 3457393))) (node (node (node (lf 1187975) (lf 131951596797976) (lf 1187975) (lf 1187975)) (lf 16040583343) (lf 123709622395033) (lf 8523833435)) (node (node (lf 1261021641035644936) (lf 138550679928886) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 11437512780695877238806) (lf 12986944728738600452128) (lf 3490073)) (node (node (lf 6509830161) (lf 138553498501216) (lf 6509830161) (lf 6509830161)) (lf 106115624304816) (lf 136905372803301) (lf 3162443)) (node (lf 127005875364007) (lf 15906611405) (lf 140203907735727) (lf 3506553)))) (node (node (node (node (lf 872488965) (lf 11274616839) (lf 872488965) (lf 872488965)) (lf 128104984289447) (lf 101553901283135817486237712) (lf 132507192107185)) (node (node (lf 11879587985) (lf 139649252048936) (lf 11879587985) (lf 11879587985)) (lf 106114751783085) (lf 68725718605909) (lf 14093884496544902529118)) (node (node (lf 3959676955) (lf 131954281152576) (lf 3959676955) (lf 3959676955)) (lf 106115557187765) (lf 1925351) (lf 3424553)) (node (lf 2886000675) (lf 1630279) (lf 16040943787) (lf 3244383))) (node (node (node (lf 1237127) (lf 14227767303) (lf 1237127) (lf 1237127)) (lf 1417261) (lf 1744981) (lf 8523817079)) (node (node (lf 3556974613) (lf 139649520484396) (lf 3556974613) (lf 3556974613)) (lf 8855234388183685070992) (lf 123709890928845) (lf 3326211)) (node (node (lf 1279072873855746060) (lf 126457259802696) (lf 1279072873855746060) (lf 1279072873855746060)) (lf 140200686117051) (lf 13208400242012188368934) (lf 3522869)) (node (lf 10773096719422698307588) (lf 128107668906181) (lf 132507057823949) (lf 3359083))) (node (node (node (lf 110512261243017) (lf 94568200896536) (lf 110512261243017) (lf 110512261243017)) (lf 3288719399) (lf 7986733079) (lf 25233924200)) (node (node (lf 30238650343447) (lf 102266795671606) (lf 30238650343447) (lf 30238650343447)) (lf 1387137825643986964) (lf 8523603999) (lf 3260687)) (node (node (lf 14966841503) (lf 16913129596) (lf 14966841503) (lf 14966841503)) (lf 9371806279240076607646) (lf 66528037642281) (lf 3506497)) (node (lf 56628003282983) (lf 7315529805) (lf 69826572574823) (lf 3359091))) (node (node (node (lf 1433735) (lf 94569274638376) (lf 1433735) (lf 1433735)) (lf 62125695688749) (lf 1008925627771322520) (lf 2072701)) (node (node (lf 84122774184073) (lf 13893058618) (lf 84122774184073) (lf 84122774184073)) (lf 12752183462) (lf 123710025212113) (lf 3326235)) (node (node (lf 53330676293657) (lf 16644866168) (lf 53330676293657) (lf 53330676293657)) (lf 106115489988768) (lf 136904835899561) (lf 3342667)) (node (lf 8486322024707295297670) (lf 647239) (lf 8855513644349823500462) (lf 3375485)))) (node (node (node (node (lf 2483134469) (lf 12080021511) (lf 2483134469) (lf 2483134469)) (lf 1044928033423917192) (lf 132506252353737) (lf 1085498367919587504)) (node (node (lf 1543675923) (lf 105564659515436) (lf 1543675923) (lf 1543675923)) (lf 132504104607919) (lf 68725987057749) (lf 1720444884563640414)) (node (node (lf 12483543195) (lf 13422362691) (lf 12483543195) (lf 12483543195)) (lf 139100906021045) (lf 15906709733) (lf 3195179)) (node (lf 1351843) (lf 1035941177416278150) (lf 68726792478765) (lf 3408225))) (node (node (node (lf 22541666164741) (lf 1867783) (lf 22541666164741) (lf 22541666164741)) (lf 59926672416781) (lf 12544200348022960848916) (lf 8523800679)) (node (node (lf 3556941829) (lf 12080144436) (lf 3556941829) (lf 3556941829)) (lf 3557187619) (lf 1008927827197329612) (lf 3449251)) (node (node (lf 6375612447) (lf 139651399532616) (lf 6375612447) (lf 6375612447)) (lf 140200686117039) (lf 15638257831) (lf 3473719)) (node (lf 99517413499043) (lf 8560262138234951729288) (lf 132507057627309) (lf 3309933))) (node (node (node (lf 1155085) (lf 105563317338136) (lf 1155085) (lf 1155085)) (lf 7449468967) (lf 1540295950055555094) (lf 16712007896)) (node (node (lf 3691241495) (lf 12214460470) (lf 3691241495) (lf 3691241495)) (lf 12617949348) (lf 140202833862815) (lf 3490067)) (node (node (lf 4362346527) (lf 131955623329876) (lf 4362346527) (lf 4362346527)) (lf 21475368992) (lf 136904835916005) (lf 3211591)) (node (lf 88858040197222780681601030) (lf 7315628109) (lf 69826438324271) (lf 3506547))) (node (node (node (lf 1140957193) (lf 105564391079976) (lf 1140957193) (lf 1140957193)) (lf 35737416605737) (lf 6376104027) (lf 1711436586065690716)) (node (node (lf 119307280507017) (lf 126456320278586) (lf 119307280507017) (lf 119307280507017)) (lf 104465886920854) (lf 123709890961569) (lf 3490077)) (node (node (lf 123708011454623) (lf 136354877866086) (lf 123708011454623) (lf 123708011454623)) (lf 1613893) (lf 132506789159081) (lf 3375445)) (node (lf 26940786663433) (lf 1695943) (lf 62129856946281) (lf 3473789)))) (node (node (node (node (lf 4630814725) (lf 12483354682) (lf 4630814725) (lf 4630814725)) (lf 32438613270563) (lf 8265082710607389065360) (lf 1085497268139327664)) (node (node (lf 82814444134824463330082835) (lf 13892943916) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 106114751766673) (lf 8389402717) (lf 17114579134)) (node (node (lf 6241394715) (lf 15435874371) (lf 6241394715) (lf 6241394715)) (lf 139101174472877) (lf 130307497435301) (lf 3522861)) (node (lf 1351717) (lf 57729796874311) (lf 13429734148749316948012) (lf 3514795))) (node (node (node (lf 40133852274697) (lf 16107044871) (lf 40133852274697) (lf 40133852274697)) (lf 130303739125925) (lf 121510330671253) (lf 7986798647)) (node (node (lf 117110136316053) (lf 116560312827956) (lf 117110136316053) (lf 117110136316053)) (lf 3691405331) (lf 1135030266232471756) (lf 3383707)) (node (node (lf 10805829783) (lf 1867855) (lf 10805829783) (lf 10805829783)) (lf 140200551866551) (lf 1908841) (lf 3391803)) (node (lf 125906229469349) (lf 12175328519692063703106) (lf 9298240007368016167084) (lf 3342703))) (node (node (node (lf 9887797121270329483268) (lf 116558433779736) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11745452199) (lf 136903762026697) (lf 8389615723)) (node (node (lf 100066162565254) (lf 15302311990) (lf 100066162565254) (lf 100066162565254)) (lf 1499191) (lf 53332690051153) (lf 3375385)) (node (node (lf 2214797329) (lf 15302656096) (lf 2214797329) (lf 2214797329)) (lf 106115691421873) (lf 132506789404841) (lf 3424585)) (node (lf 100617059377319) (lf 14832771277) (lf 132507192090855) (lf 3408249))) (node (node (node (lf 5435957257) (lf 13892911144) (lf 5435957257) (lf 5435957257)) (lf 62126769446957) (lf 14967087323) (lf 16980476124)) (node (node (lf 720660063086346376) (lf 12885450816) (lf 720660063086346376) (lf 720660063086346376)) (lf 1414197357163462682) (lf 8302034753247350751392) (lf 3391779)) (node (node (lf 123708011454609) (lf 138554572243056) (lf 123708011454609) (lf 123708011454609)) (lf 46734412128261) (lf 1925227) (lf 3539285)) (node (lf 10920688686960707141640) (lf 53331750395977) (lf 62129722695729) (lf 3383707))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3539327) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10920940892388331913224) (lf 53331750363153) (lf 13577312604388730732592)) (node (node (lf 10805715081) (lf 131952670539816) (lf 10805715081) (lf 10805715081)) (lf 62126769446929) (lf 53332555817045) (lf 139104060407996)) (node (node (lf 972865490711117960) (lf 123158187999296) (lf 972865490711117960) (lf 972865490711117960)) (lf 104466222637210) (lf 1892581) (lf 3309863)) (node (lf 1335331) (lf 125908377247941) (lf 16040960235) (lf 3490135))) (node (node (node (lf 319495) (lf 13422878792) (lf 319495) (lf 319495)) (lf 102815948431523) (lf 5704933395) (lf 1007667)) (node (node (lf 5704425491) (lf 131952938975276) (lf 5704425491) (lf 5704425491)) (lf 132503030800529) (lf 123709890978005) (lf 3227907)) (node (node (lf 1279039888104259596) (lf 116561655005256) (lf 1279039888104259596) (lf 1279039888104259596)) (lf 106115691405495) (lf 65428391780391) (lf 3424565)) (node (lf 24741763391493) (lf 12101532526851584983048) (lf 139104127639781) (lf 3457383))) (node (node (node (lf 92919001391241) (lf 16912539772) (lf 92919001391241) (lf 92919001391241)) (lf 8707655931444491223180) (lf 120960574849172) (lf 25233924214)) (node (node (lf 17044108140563) (lf 136351522422836) (lf 17044108140563) (lf 17044108140563)) (lf 169328347856932) (lf 6510338079) (lf 3162383)) (node (node (lf 14966579355) (lf 16643981391) (lf 14966579355) (lf 14966579355)) (lf 7084410014100092207262) (lf 66527500754985) (lf 3408193)) (node (lf 30239321546787) (lf 1679437) (lf 62129856929895) (lf 3482023))) (node (node (node (lf 1302673) (lf 136349643374616) (lf 1302673) (lf 1302673)) (lf 1450033) (lf 136904298930329) (lf 8523833403)) (node (node (lf 1261025489527685128) (lf 139650191573046) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1396180759362191382) (lf 1585320401457250336) (lf 3522841)) (node (node (lf 6510092321) (lf 139653010145376) (lf 6510092321) (lf 6510092321)) (lf 106115624304800) (lf 132506789388489) (lf 3195211)) (node (lf 6715398561535624495238) (lf 14832738445) (lf 140203773485287) (lf 3539321)))) (node (node (node (node (lf 1409359877) (lf 11275395112) (lf 1409359877) (lf 1409359877)) (lf 792726454291169416) (lf 123709085556937) (lf 132507192074417)) (node (node (lf 14027071633) (lf 98967589650476) (lf 14027071633) (lf 14027071633)) (lf 132503030849709) (lf 6241869909) (lf 1720444884832141422)) (node (node (lf 3959644179) (lf 136352327729216) (lf 3959644179) (lf 3959644179)) (lf 106115557187757) (lf 1892515) (lf 3457321)) (node (lf 10699336765825203077155) (lf 6912811079) (lf 1941613) (lf 3318163))) (node (node (node (lf 1368199) (lf 14228185172) (lf 1368199) (lf 1368199)) (lf 26941055131685) (lf 1531274456545771588) (lf 8121147495)) (node (node (lf 5704458261) (lf 100067638165556) (lf 5704458261) (lf 5704458261)) (lf 8855301943827363070096) (lf 139103322218709) (lf 3350935)) (node (node (lf 1302559) (lf 131954818023496) (lf 1302559) (lf 1302559)) (lf 106115691372719) (lf 13208400238713586106406) (lf 3359031)) (node (lf 95119098552483) (lf 8560262142083443769540) (lf 132507057823917) (lf 3441003))) (node (node (node (lf 756688309946753158) (lf 98966247473176) (lf 756688309946753158) (lf 756688309946753158)) (lf 7449485359) (lf 1540295950055653446) (lf 16712007896)) (node (node (lf 2080579607) (lf 105565330604086) (lf 2080579607) (lf 2080579607)) (lf 169328347742228) (lf 105785658228184424664121374) (lf 3293455)) (node (node (lf 8191210140627843104918) (lf 123159530176596) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1581121) (lf 62129453998121) (lf 3522881)) (node (lf 56628540153895) (lf 5436448781) (lf 62129856897071) (lf 3391859))) (node (node (node (lf 1433759) (lf 98967321215016) (lf 1433759) (lf 1433759)) (lf 35737416622121) (lf 1117012018828214424) (lf 1711436586065690716)) (node (node (lf 119307280507029) (lf 116560715481146) (lf 119307280507029) (lf 119307280507029)) (lf 12752183446) (lf 123710025212065) (lf 3375389)) (node (node (lf 53330676293649) (lf 16913301628) (lf 53330676293649) (lf 53330676293649)) (lf 565315) (lf 128108474212521) (lf 3440973)) (node (lf 1384489) (lf 778319) (lf 9372026984762365821102) (lf 3391869)))) (node (node (node (node (lf 4630618117) (lf 12080701492) (lf 4630618117) (lf 4630618117)) (lf 1044931881915957384) (lf 132505178546321) (lf 8892402629997261095088)) (node (node (lf 1812111379) (lf 11543273516) (lf 1812111379) (lf 1812111379)) (lf 106114751766697) (lf 6510321749) (lf 140203773386943)) (node (node (lf 14631026843) (lf 14227767363) (lf 14631026843) (lf 14631026843)) (lf 139100906021037) (lf 15638241477) (lf 3309867)) (node (lf 11476983971) (lf 126457663250566) (lf 68727060930637) (lf 3440993))) (node (node (node (lf 40133852209157) (lf 1867911) (lf 40133852209157) (lf 40133852209157)) (lf 11068532859376786292772) (lf 1531274456545656852) (lf 1040503)) (node (node (lf 5704425477) (lf 109963242962996) (lf 5704425477) (lf 5704425477)) (lf 3557187603) (lf 1135030266232520916) (lf 3482023)) (node (node (lf 6375596055) (lf 14227767375) (lf 6375596055) (lf 6375596055)) (lf 140200686117023) (lf 131407277777063) (lf 3506487)) (node (lf 125906229436579) (lf 8560262142083443769480) (lf 139104127590605) (lf 3211631))) (node (node (node (lf 3020038157) (lf 10201096216) (lf 3020038157) (lf 3020038157)) (lf 11879702699) (lf 123709622493385) (lf 16712007896)) (node (node (lf 84022336846697872777953286) (lf 13893025846) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12617949332) (lf 1008928926708908190) (lf 3522835)) (node (node (lf 6509830175) (lf 136353669906516) (lf 6509830175) (lf 6509830175)) (lf 175926222913568) (lf 128108608659625) (lf 3227975)) (node (lf 88859811084653856798556166) (lf 7315496973) (lf 69826438291503) (lf 3539315))) (node (node (node (lf 3288473613) (lf 11274838056) (lf 3288473613) (lf 3288473613)) (lf 26941055115281) (lf 6376087579) (lf 1711436586065690716)) (node (node (lf 88520954912905) (lf 131953878499386) (lf 88520954912905) (lf 88520954912905)) (lf 1531963) (lf 123709890896033) (lf 3522845)) (node (node (lf 106113677861009) (lf 138553901154406) (lf 106113677861009) (lf 106113677861009)) (lf 46734412161093) (lf 136904835670185) (lf 3391829)) (node (lf 57727649128487) (lf 1827023) (lf 62129856946225) (lf 3506557)))) (node (node (node (node (lf 78582687194285503361908741) (lf 12885426183) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 58827831877675) (lf 8855378520966094717072) (lf 1007735)) (node (node (lf 1220629) (lf 116559775957036) (lf 1220629) (lf 1220629)) (lf 132504104607917) (lf 68725718556749) (lf 140203706269886)) (node (node (lf 6241345557) (lf 16107044931) (lf 6241345557) (lf 6241345557)) (lf 139100905971885) (lf 1062977070777794724) (lf 3178801)) (node (lf 24741763391523) (lf 44535120453641) (lf 13429788191944845393964) (lf 3539297))) (node (node (node (lf 40134926016521) (lf 16107233392) (lf 40134926016521) (lf 40134926016521)) (lf 130304812916909) (lf 120960776315076) (lf 974903)) (node (node (lf 12080840853) (lf 123157382692916) (lf 12080840853) (lf 12080840853)) (lf 3959840803) (lf 1826911) (lf 3178761)) (node (node (lf 12819112095) (lf 1867983) (lf 12819112095) (lf 12819112095)) (lf 140200551866543) (lf 66528037642343) (lf 3440955)) (node (lf 125906229502117) (lf 1794253) (lf 8855504637150434525356) (lf 3375473))) (node (node (node (lf 13691617421) (lf 123155503644696) (lf 13691617421) (lf 13691617421)) (lf 16040452267) (lf 119311307448473) (lf 8389615707)) (node (node (lf 1253401) (lf 126456051843126) (lf 1253401) (lf 1253401)) (lf 1396146124410372118) (lf 53332690051105) (lf 3408153)) (node (node (lf 4362346521) (lf 126458870415456) (lf 4362346521) (lf 4362346521)) (lf 106115691421857) (lf 136904835915977) (lf 3457353)) (node (lf 127005338443943) (lf 15906513101) (lf 140203907735787) (lf 3424633))) (node (node (node (lf 3288604689) (lf 116559507521576) (lf 3288604689) (lf 3288604689)) (lf 62125695672337) (lf 14832853147) (lf 16980476092)) (node (node (lf 7969714099905612644488) (lf 109964048269376) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1414197357163397146) (lf 1013431976714764448) (lf 3178789)) (node (node (lf 864779649745617040) (lf 139654083887216) (lf 864779649745617040) (lf 864779649745617040)) (lf 11953868503918561476612) (lf 7449976939) (lf 3359063)) (node (lf 10920940892388331929636) (lf 62127843418185) (lf 13577312605488510992464) (lf 3408255))))) (node (node (node (node (node (lf 1335431) (lf 10200743943) (lf 1335431) (lf 1335431)) (lf 128104447402149) (lf 62127843385361) (lf 132507192107241)) (node (node (lf 11879456905) (lf 136350717116456) (lf 11879456905) (lf 11879456905)) (lf 91882494582086001678942224) (lf 68725987057755) (lf 2089087)) (node (node (lf 1269787) (lf 15302393920) (lf 1269787) (lf 1269787)) (lf 103366643761306) (lf 1925349) (lf 3326247)) (node (lf 2617548835) (lf 125358017413317) (lf 1941739) (lf 3539287))) (node (node (node (lf 581639) (lf 1105999) (lf 581639) (lf 581639)) (lf 129205167038635) (lf 745555) (lf 679987)) (node (node (lf 46732801122323) (lf 136350985551916) (lf 46732801122323) (lf 46732801122323)) (lf 132504104607889) (lf 139103322218715) (lf 3252619)) (node (node (lf 1279072873855795220) (lf 123158724870216) (lf 1279072873855795220) (lf 1279072873855795220)) (lf 106115691405487) (lf 61029808136231) (lf 3473717)) (node (lf 29139809902597) (lf 12101532530700077023240) (lf 139104127639725) (lf 3506535))) (node (node (node (lf 110511187435657) (lf 17046757502) (lf 110511187435657) (lf 110511187435657)) (lf 1433647) (lf 990910679573102740) (lf 206716307161192)) (node (node (lf 30238247673875) (lf 138550545711156) (lf 30238247673875) (lf 30238247673875)) (lf 169328347856916) (lf 69825498701855) (lf 3211535)) (node (node (lf 12819095703) (lf 16644694136) (lf 12819095703) (lf 12819095703)) (lf 9371810785588751548590) (lf 57731273269289) (lf 3440961)) (node (lf 56627600613411) (lf 5436448837) (lf 69826572574827) (lf 3506545))) (node (node (node (lf 1433745) (lf 138548666662936) (lf 1433745) (lf 1433745)) (lf 26941189365801) (lf 136903761928345) (lf 8255266875)) (node (node (lf 1261025489527668744) (lf 105565599039546) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 105015642742935) (lf 1585320401323032608) (lf 3244315)) (node (node (lf 35736342700049) (lf 15436906598) (lf 35736342700049) (lf 35736342700049)) (lf 869299194305052832) (lf 132506789388457) (lf 3244363)) (node (lf 8486285992611741450374) (lf 15906480269) (lf 140203773485231) (lf 3187075)))) (node (node (node (node (lf 2483101701) (lf 11543085063) (lf 2483101701) (lf 2483101701)) (lf 1044931881915957412) (lf 132506252353741) (lf 132506789224625)) (node (node (lf 14027202705) (lf 100067101294636) (lf 14027202705) (lf 14027202705)) (lf 106114751783081) (lf 8389369947) (lf 1720444884832141406)) (node (node (lf 6107389979) (lf 138551351017536) (lf 6107389979) (lf 6107389979)) (lf 139101174472891) (lf 1925283) (lf 3506473)) (node (lf 11208532131) (lf 98531217785703672605851654) (lf 68727060930667) (lf 3342687))) (node (node (node (lf 1630343) (lf 15033171975) (lf 1630343) (lf 1630343)) (lf 59926672416811) (lf 1531274456545771540) (lf 991351)) (node (node (lf 29138736029701) (lf 102266661453876) (lf 29138736029701) (lf 29138736029701)) (lf 3691421747) (lf 139103322218701) (lf 3391749)) (node (node (lf 2214846491) (lf 136352864600136) (lf 2214846491) (lf 2214846491)) (lf 106115691372703) (lf 108203214782563847118569510) (lf 3408183)) (node (lf 99517145063587) (lf 7969930299079227113608) (lf 139104396091597) (lf 3457387))) (node (node (node (lf 900803498022609030) (lf 100065759117336) (lf 900803498022609030) (lf 900803498022609030)) (lf 3154468903) (lf 1540295950055653398) (lf 2040040)) (node (node (lf 3691192343) (lf 12214362166) (lf 3691192343) (lf 3691192343)) (lf 103915996881045) (lf 140202833862875) (lf 3326223)) (node (node (lf 1318945) (lf 15302557780) (lf 1318945) (lf 1318945)) (lf 175926222913568) (lf 66527500509225) (lf 3547567)) (node (lf 56628540137507) (lf 6241755205) (lf 69826572574767) (lf 3424627))) (node (node (node (lf 927837191354318982) (lf 100066832859176) (lf 927837191354318982) (lf 927837191354318982)) (lf 62125695688745) (lf 1117015867454455960) (lf 208915598884972)) (node (node (lf 88520954929289) (lf 123157785346106) (lf 88520954929289) (lf 88520954929289)) (lf 12282282134) (lf 123710025179297) (lf 3391773)) (node (node (lf 106113677910169) (lf 17047519358) (lf 106113677910169) (lf 106113677910169)) (lf 581699) (lf 136905372803273) (lf 3178833)) (node (lf 26940786663461) (lf 909391) (lf 9372022478413690945710) (lf 3416479)))) (node (node (node (node (lf 2483200005) (lf 12214255623) (lf 2483200005) (lf 2483200005)) (lf 1044931881915941000) (lf 132506252353681) (lf 1085498367919390896)) (node (node (lf 3422724115) (lf 109962706092076) (lf 3422724115) (lf 3422724115)) (lf 97318390276241) (lf 68725987057741) (lf 17114710238)) (node (node (lf 2214813717) (lf 15033172035) (lf 2214813717) (lf 2214813717)) (lf 106115557138605) (lf 130307766132901) (lf 3391789)) (node (lf 1368227) (lf 1646665) (lf 68727060930605) (lf 3473761))) (node (node (node (lf 40134925950981) (lf 15435874311) (lf 40134925950981) (lf 40134925950981)) (lf 11068532857727317475340) (lf 121510599237829) (lf 8523800631)) (node (node (lf 5704687637) (lf 12080242740) (lf 5704687637) (lf 5704687637)) (lf 3959873587) (lf 1135030266232520908) (lf 3514795)) (node (node (lf 10551960966121102983190) (lf 14228774996) (lf 10551960966121102983190) (lf 10551960966121102983190)) (lf 105015911309487) (lf 131407143297191) (lf 3522871)) (node (lf 99517413531813) (lf 8560262142083443753096) (lf 139104127590573) (lf 3285391))) (node (node (node (lf 3020005381) (lf 109961363914776) (lf 3020005381) (lf 3020005381)) (lf 12819243183) (lf 136904298930389) (lf 16712007896)) (node (node (lf 100615985504407) (lf 116560447045686) (lf 100615985504407) (lf 100615985504407)) (lf 12148048020) (lf 1144036915530023070) (lf 3211543)) (node (node (lf 35736342749209) (lf 138552693194836) (lf 35736342749209) (lf 35736342749209)) (lf 175926222913568) (lf 136905372803303) (lf 3293511)) (node (lf 88859811120685952352403462) (lf 100344827939109294114897932) (lf 110620845065368920025317422) (lf 3252619))) (node (node (node (lf 2214731785) (lf 109962437656616) (lf 2214731785) (lf 2214731785)) (lf 62125695672361) (lf 8255135771) (lf 208915598770268)) (node (node (lf 119307817394325) (lf 136351925076026) (lf 119307817394325) (lf 119307817394325)) (lf 1414162721943142426) (lf 123709622460577) (lf 3490079)) (node (node (lf 123705863905425) (lf 139653412798566) (lf 123705863905425) (lf 123705863905425)) (lf 42336097181701) (lf 8855486620552901755048) (lf 3424597)) (node (lf 57727649128485) (lf 1958095) (lf 62129856913457) (lf 3539325)))) (node (node (node (node (lf 1105927) (lf 12886007872) (lf 1105927) (lf 1105927)) (lf 10994520702001000833058) (lf 8855446076609906966672) (lf 974931)) (node (node (lf 1677893651) (lf 123156845821996) (lf 1677893651) (lf 1677893651)) (lf 132503030833297) (lf 6241820749) (lf 3162371)) (node (node (lf 6241345549) (lf 16643981379) (lf 6241345549) (lf 6241345549)) (lf 864795044787683500) (lf 1892455) (lf 3309873)) (node (lf 29139809902627) (lf 44535120437257) (lf 132507057873125) (lf 3359079))) (node (node (node (lf 40134926082057) (lf 16643981319) (lf 40134926082057) (lf 40134926082057)) (lf 130304812884133) (lf 990910679573102740) (lf 2039929)) (node (node (lf 14228324501) (lf 15302295604) (lf 14228324501) (lf 14228324501)) (lf 3959840787) (lf 6510338139) (lf 3211529)) (node (node (lf 14966595743) (lf 15435874383) (lf 14966595743) (lf 14966595743)) (lf 140200551866527) (lf 62129454243913) (lf 3522875)) (node (lf 1026915284316102818) (lf 1925325) (lf 9298226494919463764140) (lf 3408241))) (node (node (node (lf 385041) (lf 15302066200) (lf 385041) (lf 385041)) (lf 12819226791) (lf 136903762026649) (lf 8389615675)) (node (node (lf 10330320810210796666888) (lf 131953610063926) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1396180759362289702) (lf 1585320401457348688) (lf 3424537)) (node (node (lf 6509830169) (lf 131956428636256) (lf 6509830169) (lf 6509830169)) (lf 106115557105825) (lf 136904835915945) (lf 3490121)) (node (lf 127005875314855) (lf 14832738501) (lf 140203907735783) (lf 3449251))) (node (node (node (lf 5436088337) (lf 123156577386536) (lf 5436088337) (lf 5436088337)) (lf 35737416572945) (lf 14967070875) (lf 16980345020)) (node (node (lf 972865490711134356) (lf 12885549120) (lf 972865490711134356) (lf 972865490711134356)) (lf 11585104749883086422042) (lf 1013431976714698912) (lf 3309861)) (node (node (lf 1008911880453079192) (lf 138555109113976) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 117111747322053) (lf 7315742763) (lf 3408215)) (node (lf 89464347790445215167578120) (lf 62128917192781) (lf 13577312605488510992432) (lf 3441023))))) (node (node (node (node (node (lf 1327238) (lf 10201653272) (lf 1327238) (lf 1327238)) (lf 97318121824393) (lf 62128917192721) (lf 132507192107217)) (node (node (lf 14026940553) (lf 138549740404776) (lf 14026940553) (lf 14026940553)) (lf 97318524526761) (lf 6510321755) (lf 69827243663455)) (node (node (lf 2080595987) (lf 126456722931776) (lf 2080595987) (lf 2080595987)) (lf 104466155389082) (lf 1876131) (lf 3408169)) (node (lf 2885984291) (lf 125358554316997) (lf 15906726059) (lf 3359067))) (node (node (node (lf 1122439) (lf 1695879) (lf 1122439) (lf 1122439)) (lf 1053937981860438178) (lf 679955) (lf 1666398940255895602)) (node (node (lf 1677893637) (lf 138550008840236) (lf 1677893637) (lf 1677893637)) (lf 8855301943827497320616) (lf 139103053766869) (lf 3293443)) (node (node (lf 1279072873453092876) (lf 15302459464) (lf 1279072873453092876) (lf 1279072873453092876)) (lf 106115691405471) (lf 13208400242012188368966) (lf 3506485)) (node (lf 29140078338053) (lf 12101532530700077006856) (lf 139104396091621) (lf 3539303))) (node (node (node (lf 110512261177481) (lf 92369177608216) (lf 110512261177481) (lf 110512261177481)) (lf 3288719403) (lf 6375923735) (lf 206716307161192)) (node (node (lf 1677910035) (lf 139650057355316) (lf 1677910035) (lf 1677910035)) (lf 1387137825643986964) (lf 8523604059) (lf 3244303)) (node (node (lf 14966579351) (lf 16912449615) (lf 14966579351) (lf 14966579351)) (lf 9371810785588751548574) (lf 66528037642313) (lf 3473729)) (node (lf 30239724216359) (lf 6241787981) (lf 62129856929839) (lf 3539313))) (node (node (node (lf 1302663) (lf 139648178307096) (lf 1302663) (lf 1302663)) (lf 35737416622125) (lf 1117015867454554312) (lf 8255135803)) (node (node (lf 88520954929301) (lf 109963645616186) (lf 88520954929301) (lf 88520954929301)) (lf 104465886920854) (lf 123710025212121) (lf 3277083)) (node (node (lf 53328528744465) (lf 16107995248) (lf 53328528744465) (lf 53328528744465)) (lf 106115624206496) (lf 136904835899593) (lf 3293515)) (node (lf 8486322024707362447494) (lf 663631) (lf 140203773452463) (lf 3219847)))) (node (node (node (node (lf 4630585349) (lf 11543830572) (lf 4630585349) (lf 4630585349)) (lf 8560081976655523119240) (lf 132505178579089) (lf 1085498367919587536)) (node (node (lf 7674638256168252833928) (lf 102266124582956) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030849705) (lf 53332555767885) (lf 1720444884832075870)) (node (node (lf 10404369013426501148690) (lf 139650862661696) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 103916399665325) (lf 128658297356450) (lf 3522857)) (node (lf 11476967587) (lf 113263121064070) (lf 62129722712109) (lf 3375457))) (node (node (node (lf 1122313) (lf 15033491552) (lf 1122313) (lf 1122313)) (lf 59926403964965) (lf 1531270608053633044) (lf 8121147447)) (node (node (lf 46732801155093) (lf 105565196386356) (lf 46732801155093) (lf 46732801155093)) (lf 3959857203) (lf 139103053717709) (lf 3416479)) (node (node (lf 2214846487) (lf 138551887888456) (lf 2214846487) (lf 2214846487)) (lf 140200686117047) (lf 13208400242012120989734) (lf 3424567)) (node (lf 125905424130211) (lf 8560226109437932765320) (lf 139104396091565) (lf 3195245))) (node (node (node (lf 900812294115631238) (lf 102264782405656) (lf 900812294115631238) (lf 900812294115631238)) (lf 7449468971) (lf 1540295949250248726) (lf 2040024)) (node (node (lf 3691175955) (lf 109963377180726) (lf 3691175955) (lf 3691175955)) (lf 103366241058964) (lf 123710025195679) (lf 3490065)) (node (node (lf 2214846489) (lf 126458065109076) (lf 2214846489) (lf 2214846489)) (lf 21475369008) (lf 132506789404901) (lf 3195205)) (node (lf 56628540203047) (lf 7315497029) (lf 69826438324327) (lf 3473779))) (node (node (node (lf 1187857) (lf 102265856147496) (lf 1187857) (lf 1187857)) (lf 62126769446959) (lf 1794139) (lf 208915598884956)) (node (node (lf 119307817394327) (lf 15302344762) (lf 119307817394327) (lf 119307817394327)) (lf 104465886920854) (lf 123709890961617) (lf 3440925)) (node (node (lf 123705863954585) (lf 131956831289446) (lf 123705863954585) (lf 123705863954585)) (lf 680003) (lf 136905372803241) (lf 3211601)) (node (lf 57727112241189) (lf 1712335) (lf 1974385) (lf 3441021)))) (node (node (node (node (lf 4630683653) (lf 12214919222) (lf 4630683653) (lf 4630683653)) (lf 32438747504683) (lf 8855446076609906966728) (lf 1085498367650955440)) (node (node (lf 1812127763) (lf 11543371820) (lf 1812127763) (lf 1812127763)) (lf 132503030833321) (lf 6510321741) (lf 17114710206)) (node (node (lf 2214813709) (lf 1867843) (lf 2214813709) (lf 2214813709)) (lf 139101174472885) (lf 128108474179749) (lf 3457325)) (node (lf 1400995) (lf 44535120453701) (lf 68726792233005) (lf 3490145))) (node (node (node (lf 22541666230281) (lf 15436144742) (lf 22541666230281) (lf 22541666230281)) (lf 11068532859376786243596) (lf 121510599237781) (lf 974951)) (node (node (lf 46732801122309) (lf 13893009460) (lf 46732801122309) (lf 46732801122309)) (lf 3691405347) (lf 1135028616763703500) (lf 3547567)) (node (node (lf 10805829787) (lf 15033172047) (lf 10805829787) (lf 10805829787)) (lf 105015911309471) (lf 1071984270166769830) (lf 3359035)) (node (lf 125905692598437) (lf 876635) (lf 139104127393965) (lf 3309935))) (node (node (node (lf 5167751181) (lf 10201194520) (lf 5167751181) (lf 5167751181)) (lf 16040468655) (lf 123709622493337) (lf 8523849851)) (node (node (lf 86871620378758) (lf 123157516910646) (lf 86871620378758) (lf 86871620378758)) (lf 103366241058964) (lf 1843297) (lf 3277079)) (node (node (lf 53330676293663) (lf 139652204838996) (lf 53330676293663) (lf 53330676293663)) (lf 175926222913568) (lf 132506789404873) (lf 3375433)) (node (lf 100616656707747) (lf 14027432133) (lf 110621361574202983892762670) (lf 3375481))) (node (node (node (lf 3288473609) (lf 11274936360) (lf 3288473609) (lf 3288473609)) (lf 35737416605713) (lf 104576584825608357357961242) (lf 139104127525053)) (node (node (lf 119307280490633) (lf 138550948364346) (lf 119307280490633) (lf 119307280490633)) (lf 1414197357163462698) (lf 1013431976714764496) (lf 3522847)) (node (node (lf 123708011454617) (lf 136355548954736) (lf 123708011454617) (lf 123708011454617)) (lf 46734143692805) (lf 9150634525732254580904) (lf 3490133)) (node (lf 57727112224777) (lf 1712209) (lf 62129856716849) (lf 3359103)))) (node (node (node (node (lf 73735) (lf 1105987) (lf 73735) (lf 73735)) (lf 10994736874783114616866) (lf 696403) (lf 974899)) (node (node (lf 29138736029715) (lf 15302230060) (lf 29138736029715) (lf 29138736029715)) (lf 106114751733905) (lf 8389369941) (lf 3187075)) (node (node (lf 6241394709) (lf 16912449603) (lf 6241394709) (lf 6241394709)) (lf 1135012671898730668) (lf 61029942616103) (lf 3375413)) (node (lf 29140078338083) (lf 57729259970569) (lf 139104396091627) (lf 3408231))) (node (node (node (lf 79790579942186610048679940) (lf 16644104312) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 130304812884109) (lf 120960776315028) (lf 206716307161192)) (node (node (lf 14228553877) (lf 126455917625396) (lf 14228553877) (lf 14228553877)) (lf 1482805) (lf 69825498701915) (lf 3244301)) (node (node (lf 10671579287) (lf 16107044943) (lf 10671579287) (lf 10671579287)) (lf 140200551833775) (lf 62129454243881) (lf 3350935)) (node (lf 1026919682631049378) (lf 1925339) (lf 9298240007367613317292) (lf 3441009))) (node (node (node (lf 9961593105864873607174) (lf 126454038577176) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040452263) (lf 136904298930377) (lf 8523833451)) (node (node (lf 1261025489527685140) (lf 136351656640566) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1396180759362289686) (lf 1585320401457348640) (lf 3473689)) (node (node (lf 4362346513) (lf 136354475212896) (lf 4362346513) (lf 4362346513)) (lf 869299194305052832) (lf 128108608430249) (lf 3539273)) (node (lf 100617059360931) (lf 15906480325) (lf 132507192058031) (lf 3473785))) (node (node (node (lf 5436219409) (lf 15302197288) (lf 5436219409) (lf 5436219409)) (lf 62126769446953) (lf 122060556427418) (lf 139104060407996)) (node (node (lf 972861642219094152) (lf 13893107776) (lf 972861642219094152) (lf 972861642219094152)) (lf 105016045559963) (lf 1013431976446263456) (lf 3211559)) (node (node (lf 1008911880453079184) (lf 139654620758136) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 125907840344261) (lf 7449960491) (lf 3424599)) (node (lf 10920940888539839889416) (lf 53331750395921) (lf 13577312605488510795824) (lf 3473791))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c625d1c5c90bf52e862c58680973f1d8c1dc4b9d866a0c025cdc58b0cf11bc635a86f0973306e416a4b9786760cf40364b958c3a190a5c9c9050b4e2422357c6af0e412e4630f86429673116c59c4b0f864a2c3a5c7c4c10d192e360ec833505cd2e2e2b58968971315b43254b87870211125c2c57315492e0e5a3838697031d145bfc6b10fb62dea357c6af0fb22dea5bec41108c214025bdc62f0c852de652887e896ef0cc4199806c96eb084c0c6821494f729ec3ce4b7386460baa5b8c7ef0ce90906111824096df0ce41754b6d94520b220d7c1af04212dae18c867c96d314ec5b3c87f16cb140c44043dd87ba0e1a5b1c31b16c306c416b4b5f83622ab25aeca0702511bb63f686ec96b72ae41654b5986361a0e2d7868296af162c3094b558a762d4e56a885c96a306540034b4f8b16120433c4b4d8c5a190a5a5c1b5052e08525a4c5a7138719e428289c2968f0f7c1ee8678968b06d45564b4391462d062d38678967f25e459ec5b50cf12cee2ee86969673118456d894a966f16bc33c4b35859627564ea872096672bf41d883b306fe1072598c99d05a92cbe3178aea965b127c595c65d0cdd2ca62188b278c4219ba58ccb1915c92c96109802b133a0852591c32f05d52c8635787d90c852c7e22c8650963b02f416a4b1b903a27ac4824b1987660ec41be841c962f18bc1568a17058d2c560bb846302012c4e19786969623075c0034b0f864e01b2586c02b000d2c2e0ec8b0096131e643f94b0784aa2c1609d806c9607075c1764b0186560b9a57fc6b30e492bf61f783f107651bce35b86f28e2f1f0c38b4afb901e27ac44f4af9851a01b257bc8bd102627aa0dfc215042606340df4af5835a0b42579c6af0f221392578c3290d312bbe2328aed8ae61942575c35515d31d14573c6b10fb6190a572c3b307620f5c1c34ae389ca2b86358879295bf12640944acd8b6a2b3256ec17701f52b6e20f842e95b311945514ad78b5e19ea56ac50310bd2b4e4ee835495a31ac43ed8640942b0d543a5ca150e952b3e28188be959b0c6433d4acb8bba219a38ac7ed0e292b2641d8006958f20744ce4ac5907e001a530ca610ee52b0e14981b504152b060da82d4957f204c0034abd90fe202c4f54abb8b6a19ea55cc9a50e852ade4078006956b227c41981ab000d1c463f387109567217440389ea8c8f14e43234ab1862a0b42557c9c50fb12ab618d82d0940f281c3764aab90ba212c432831b155316d43404aa788ca1952552c45f0ca12a8e2b386549543119422d8952953f14ec3204a9d905624d40364a9b903a001a54cc819000d2a5e0dc82d0952b24140bb895895270c5c33e4a918ad606e41084a8f8542185a546ca59069d28e62d18a38951715443254a898ad21952543ca510f1d2a160a1811295070f741c24a81886e19f253fc19105a129f60c6800694f71fe43dd4a7981be1cae39587f90db129de02f83b90d8a1f9c3b14a7585d20bb40a280d694e70d444f882de94e315843254a6f8b4e19ea536c5610c9929ae2a8864c94d31d243cbc7990f2d299e22e865094cb137c531c7eb14c31fb43c84a5f94021ef252ec5fd0d1229443dd4a5b83760b4252cc7f70d1528d61aa87f7946a1fda3d0c7dd0f41295e18b82d28e6b1adc39a4a558926058c26f4a5382c60d4a528c7f90fed293e3d087dd0ff929363ee87da94971e742944a498a5227d43eb4a478982137a522c2711487056c1ab4a418ffa1cbe3ee872e947f113451ec7fd14771f743bf4a398b660f0251bc58b0cf528d63fc874094671adc3944a318e4228be3f686da945b0cbc34c4a2b8c4e19bc3e487f90fd128a65068726944f127c3374a25833208524dbc32f136d288e1f1805a94431f243134a1f854205b41b3404180be010436187e50d751b3624086748d57017c35586cc943b126426f4a1b83420b0a50cc04310a9285e3948a158c8a1adc3f149b786660a840368043136d284e20f8626942305a41a84a0f936a1fba506c6b50eed282e15782c49413280c1a84a078fda1d0a502c16906a219bc501c74314031fb43f549ff93a619324fec45d0c9d27a60dc89e893f7105427e49f993de1f5a4fbc16313c127d63fc879c93e718e413881cb069a0b744f8c74113df1fe439549ed924e208c4f5c507000d27a62b282a3042a021c30c49e78366001a4f2c1910a1d278e2b7864c93c319144efc35113bb1f6c4edc7dd0e892766094812500aa042c08489d78006017c35087e70d89275635787430699274e2b089268d7f0abc15688e70672233a352c129024a016408586bf0d47000c35286a293a319144e7c7d90d5e1c8416249cd855e0b0a4e5c2ad0585272615682c4938f1adc3a549c58fda1dca4e1c4a5095a0f024e0c06300ca0d0a4dfc00307721a8c3ea8764937b12ac33c49bb862e19ea4dcc3bf096d26de1098215031a07a24dac6b10e4526ce32e866c8a33146410a49b1882a0a8c30b46a980061aac35449af8cda26b632089ab8fd61fb43ec49a98e560b7a4d3c7d9134b1fb439049a380f6268602f82850d861f9438d499f8bc21a5a4cec1ad000d266e2ac81dd042526660e58528932f18ec066844e932b03442618993889a189416f499187fa125c272498f890e12f426f498d91b614ec46e498b870210ea4c4c965130f14ec4b34985914a25dc4c1c279069d) (ReplayFast.packedGroup 6 0x2d3269fc62d139d33e624f8cf89a7b153432246af855a1abc1624d3b855a18bc3218d398d721f5a69bc29d051601b2510c71f068f1fe45104345868e01ac1a24763877217543b187e70f6534d652887d69a671ca4322477388f21a62394c7e30fb21d343f687290ee62bfe57f82c49a63283c1654c43988619ba323c7d90c8d1e763fc879d0a4d344632b8d11177134be014802b05cd20664748818975b01240814723975a1c8a696c5db0d2d349632b8d25177134ae1ec83e10c2934a606a82ec953f18ac54f44b98c5a12e2693c6451a4b26ac3394d238a8e18fa690c4c9098e29da68fc1c104250e5e26e83970895347628188369a3706dc28d434980ca018c1a44d198c861f6468bc7ed0ee632e22f1c5e30d2d326e05a8c9a9a2b17043004d13816a282a688c9ab0cdd343e2e4852c9a1b19046548b689a17195c3374d059a0a23c2684c8a10f6b140c44f46c98f6a1b22683c4470a55341628188ee9a07170429b4d018332083a67fc2ad17c92eb65d68b2a99fb11ec1814cfb8b62185267cc0b5192533de05a84811925284e3eb87c98ff21f245094cf58c5e0ab405a89ce99e7177430b4a4b8ff2292a557c41f155e190a112c225060133c6163870b03f533be05a8b718c5e19043f1874d0e5227223edc4810c821f6c3ee8b7099db0dc404d843099d7140c43f4ce989023262673c8d90a06236a672c837000d324632b8c9099c7185c30c83e10b060f02259c177096533864b78cdf8a06259a66ec53b0a8e24a266dc50310b93366024810099af03042264cd58a062412669c32d065601b2668c62f055a30c2667c1a110fd3336015802d0a6d332e1568a1a999333242a685411101332643a85431251331e405854d1045331605a8c2295f30a7c57c4a23944632f2661c33f068201b264acc95120933063bd87d6997f2c8433a4cbd8086023a65dc0b50eef0b1439387990eee32e620f842c93730ef44dc4cb78682328a65ac3f507de185a584c777161219d2659c7db0fb21f743f687ef0ee619bc310842a9963107c2274caf8b2a259a656c029000d32ae28188d8991f10043014721991e286c39087230fda1f743ec87ef0c86186c3374ca98a921902653c50312b512e65908b2a896712e41dd84b2994b0ba40ec806d194703541754ca192b6327e2818958993b07741764c9b99220b1264cc6570c52325e590866e903320640364c958a06241a649cc8f139e0b1430d8c918e462eb43374c8f8c3e2c845994c8d8a0614142f64c8b8b12089a644c0470425321e21284bd0895321632b868c990718b431f4c81819a038263fc1dd15c301241094aaf955e10aa3bfc4df15c21dfa471c9750c72238a579c63b11c51fae57987ea98fb020c079804c98f70b14514ca29085919562b7865498f3271c1a84c778c861f643f68773016a2bfc4e74c758cba31ce24c866e8ed31da41dc4c71987631be4f8835098db160c30b4c6b861e0b5a634cbeb01c5319e37080e498cb0ab41704c6398aa02a4370c6e10f321c9c1624c61908a27ac4b64c5f894e11fa582c2ed05d609745824b2196421faa62ec9df0c85316e0ec82e898b331443ba866e98af15944b64c5581520392571cae30fb5314e232857300920ec2628c4910859313e15a834d189b27c461d4c4b8ada2a92624c6210859311e06480c513ad2bfe312842c8e172bfc3854c458ce6310e3ba842c988315a44b64c3f8cda30f652f860294eb075c53a4c3b819a18ec16f4c39871614aa61bc299051201b236ec6dd0fba1e4c60b46e38fba1b7235bc6b70dc51b16362805e986b28c40724c3381720b4a618cbdf0c8926a64d38be68d731ae431d80cd135130be3a2872f17c930b62ad864a9857119432746b38d661c2a614c9f90c89309e0ee82e8984b058c569cad30c91308e3168c21883e1914557842c8e131f743844c1f8156303260eca6909c9306e10189db86aa276c3844c19880205a41d3835513b61d6260bc40109c91d963b283b8982b056c1a84a2f945e1dca609c4db01bd30460b480de981f09fc1ab4c0d82ba3022605c3710865302601e80e4980f118c3274c058c92269c4e64c038c5630062a08644939f273c3214bff85421862076c0ed04152ff62b8861897f7075c1744bf9939e19225fbc1c10a552fd60e382dc97e700f432480e10fc22fc63cc86e097df0bb40608bed81be2fae1a68be993b61b725f3c2af14352f9631c81cb05b92f8e2a9820c97c3008401182e0951b188c30f8a8c97bf269c1614445895611542224bdd815e0b2a3bdc7f90ef52f6e191830297b311ec0894bd782e60a7c1b34bd5811201b21c1c38308752f4e2ed8bd18b3e183a5e7c6290c852f3606a806c9797133434a4bc9829a0d425e3c9ef0fd10a3e147806c978b142c0034bc38bba1a525e0c2a5052201b25dfc3310d2d2ef62cf8bbb8b5a0f025dcc6290c811d86044825700d91a7e34f876107712ede2e48bb589821a3a5d9c2df05ba033c0e781cd13ad2ec614184070c052ebe32b866c975b1f743f741818c6a172429f899882fb05f4031818080eb01dc03a83549757107c2264691815e0b14312842e8d1f1a4430d868e9753198c17b4ba78c3e188c3464b298a9a19223bac7ef0d6b1f743ba46b18e461c9c35886b50fde1ddc5944ba58c6a0b7a5cec22306012cce311866e844308845ce4b199666)) (q (ReplayFast.packedGroup 6 0x306601e827f0a9630626c3c50312d536162bf8d8380be1edc2ea4d818ac225aa6bfc1b105a135f637c86de9aeb0fec1d34d7387fa29da0c5c57f0007000c389821e8037062c00d4c4d989a2aaa6b8c5550c9935460b48c0e982327bc5f24aab84e20d3a00dc2d900351b760ae84930dba307a0c5caab0316354447b49f3856a31c20c5cd51031511d65af8ac4831722b40c1c31b0cf9006e00d886b10de21b44438183152621c20c1cd51108d006e0c189f300362294453888b109222346ba80ab0316305422f8745113a1b8c0668c108037060c4f9801b1156237c470884d1aee0206055827102b60d5c3a18745138a1b8c072803d119e117c46b84931971006e0c189f308ea2194427884b10c635cc15a8271069e1d044f78be510be1cdc65187490f2e1d0c376877b10ae2014429801b08be216c2498163132a18ec27284df05be0b7425d84c1019e070c43386950bba218420386a713b202cc351401b856a09c41a7874113de1cdc65187490e86215c402885310aa18ec16f82dd01a2033c0e1867900361a8c353815f0101006e059805506ee00d40d1801a810300ec0298081080a21842d3885c9ad3198c1a3447593e611d46b18d689adf071c6b74d639afa3594420891f128e02ac6b1845f12c2124c0ae863b019a35c26becd65056a358c22f80cd015635f40ae8d7f01bd35c66b880de9ac70ad40558d63125e00f406680e11aff1ae436c4d7d92062a4c45d4d7b82b6313a6bccc4d069d060e0c18d6a9aef2a4c4654d75952622426b9ca9310a135c615a86d90db627bc39b86ed05ba328c09481c300a627626b7c1c3152135b618b88bc9ad7193c6b4c90b12fa2a4c4614d6781c21cac3b04d6591ca23dc54988ac9ac702ac0668d610db2038401e88fb152622ca6b0c2b50d71357e38487be830727cc0c1888d11be21b442682711abb056c1ab87450dc602ac072803d119e2a8c46c4d5b8c6a198c3464d598ab6159c4b24183830635644428aa310fd35666ac8849109e218c13882b5069e1d044f78be5185a217a6acc475111e354615a8c4d182911d60ad80ab04e20d5c3a286e3019a037a0c1cd5110d221bc43b880910e621d44238c150156056c3a087430e8a1cdc4e286e301be0394019803908ea060c3d14475818a02ac15a86a91522085c17a82f708ea1884332842d093a1da26a8c18b1aa2218a0c5c0ab02b6062a6abc03d06ae2fa4072418b86a21d043a1874513de1cdc37180df01ca00c401e80371222248444a88e719460ad454881c3033608640c54d519092213c13882b5069e1d044f78be514ae217a671c5550c95295e545885c93e723ac45c895511aa226c43d8859056a02f43d68a571202056c4f9850b129d32d631a82dc99470ad40e3821705ba186c17b4c8d90ee21cc4eb4c47922a24dc41689d697e709bc2c68a76973f105430c478d8d561e321f8c3f10f0e275a4dbc4cd08fd20ae0d581d705da0ba406a833500da010c14a820a8ff30c8c185835f194630da3f6c2ad0faa0b143f3c9a50e591f9615882b30d451f7633a866d091a128432c87648fab0ab416f47d3855a0b723e8c331136d1f3e2a68bf28f9b18ec6a847cb905e001a3e1c843000d1f0640380068f5f205c00347ad9056001a3d5c833000d1ea642280068f47202c00347999046001a3c5c82707811e1e41280068e7f007400343f1903e001a1c9c3f107250e3e1f8838e87230fc41c8438d87d20db41c647058e7e1c12374c73f0dd11b0639f86c087731e2c1dc405f8f16017a001c78b00051d563c587548e031f5438047538faa1d4a3c1c7e7173d1a863f386a08e9f1f9c3d7474d8fce1d3a356c7e50d5904d63a6813481331d3404c470f8e9a1c3a38cc74d0e311b4e3ee86d28eb31f743ac46d18fda1b420c5c7ed0315006e3f6801a8e731fb439c46c78f321b1a361c7990d8502063cc80808ed71e643c1475d8f321d72365c7c30d951d9e3e187c08eb71f0c3d146f98f861d6a367c7f90d9d11de3fc84768c4f1f3c31346f78fa2189a37ac7d30c4d1b4e3e686268da31f2c31345818f561602367c7a90b011b2e3d6858088ef1e1c23b43d58ed60f521dcc7670771062e37c818a826b1bdc09a46c78dea04d204cc6d301311b0e368809881031b3c040405f8d96017a356c6c300bd1a9e363805e80371ab400d40038d4e000a5d9c63717652e9665a8ce29523008462349958c7626523b1c3ed0ec5010600f80408ec30ad45d245eb80922a420eac02303a9074601181d081a7008406941d38046074a204c3e7081117561f685d48baf0fb42eb44cb87d6132a1bdc36b06f500fe00f803e871b00941c643f587ea323220dc3f50ec1013e013804e8097009c025404d804e01321f7c3ef083510661f78418883b0fbc20e441787de105a06bc02901ad036601480d883cf00ac0f341e5805607922f4c3f50bd1078e01581e283d300ac0f444d587ea17aa1f9c3f309a9134e1f984d28bdb0fd42f64c8b84b6322a63ec02718f93556624866e9aa70cbc1b34d51883e033422646c98d92017a64dc49f1935353e15982b1034a1a8a6a6c0af1415352e06682e08d431a840014d498a92259a6a3c65d164219b239ec74d0e792c1e1578bf88e6f1fe439b408981122c1a6a2c2af1a7d350e32b8629164219aa37dc4cd0d311a7600181a90d3a1f9437d4d418fb2) (ReplayFast.packedGroup 6 0x367c2378b3d0a461bd413a889e8deb367c057846f167a148c5d882cb0e4a1acc3938bb11ad22834493864f08be290c4ac4523967a19342a8852304c609d4448888f111a22841578d8f06ce1c7c1978a510de9148e32685510ace14e4057852303422244447888d112a2284157803d1b1e1c7c393872514a22fc435980e1040203040e082ef065e1bd66d488a88a4719342a885670a7202bc29188e71ad21b0e38389a50595148e05782af1b1e33c4393872514661acc38b87671ad2080c44a8921122224a401880371736008c1578237046617f402b80c30a46199c21086f4818702bc1578219042e086c3b287690d461aac211810b01861b0a5a4c8ff07812cf659e867d06322412237c0af1b8a11bc5a48dc91aba02bc6e48bb11b2a2f726e6c56d12cd372629c85610ace23cc451892b141609c40d0803d1b912d265a48dcd0cf135de6bb8a0a9b9b16bc4b34b49815e15842b388f312560abc01e8b3782b6319a237cb4908de09c444f815b166e02bc505872717e2283460486790c9616bc495845f14862572237cb4908de23ba5d8c1a1113d2d265a48271167a2d0a5a4c0af176205a423788e911e62d244764dcb8042007c0704dc59b9637144774dcb84fe02bc0ad8bb09b931c2c1014dc584fe11be057846e9763370459e8bb09b8327545054db782d235de55c83509acb1d04528868e9763223c4e9c1a1166911be6ca8a0a8103006c23780810eb2230234fc4090d3e1db23accb4111790206040864d0cfa0c5c4848561120902066cf80810c9e193433e831b13a6117c5d885610eb23576138889e9763228c138875982b61d624e9c46902b615b44ae88a304e223d620f8db706ad1d6629c83570e8a1b8c3848dbf007a274c49540818cfa0c6c4468271010111be00d8d9f08de35746b288af11ea222c327864d04ea14e46bb845f116600f43ac8bb1117d1d6620f87591b822e6c2fe4dc18b82172458988c69aef11a42b388bc9acb11bc33e8317120a35943264759871618dc3dd87bf0ef61d642258d63074935766bb88aa88df367c13f846f119222b4327864d0a72172c3a18745138a1b8c3848dbf007a239c22f88ed1487107c6d745cb84fe290a237cd9f04fe35746e088131b861d043a2874714a21c243b3846f1176172c22f88b3071e00f42a582011b8a231c33c858b0bfa170434a84cd117a371e2d985a3116d37160e086631b4618cc45f868b0b8214dc5d8c5511179172e32585010a720fdc5cd860288df370c3a387670e8229443bd8dad118e19e445e858b116a22c4408827f0b66168c45b846f0a0622fc29f86370bfa180c5d885c10b96170c1fe86950ed212ec35580cb1755370e13f834e916f22dc1e04dc184fe19341a787450e1214e40ad80ab17de07040fd8199163936fe10182010332070416a82ed013636f606080e09b77160c2f44db985d20bb40a280d69abb09fc455867d06362234040c0811ab9234e46983c09b6f1d0c6dac9c51b5d36ce3bd86d88f8b1e5c3e24db183662a6a6d7c0ab092610b26d6c663058d36ae33182c712b136a633181169b4f294408b4da590c22d0442e4da38cc636861a787f7022d367e3268d9990ba359628886789ac712ec1fb84fc983b30741a94b8f8b8a1e0a163c633171d045e31885c90d15006e00d811712aa219447b897d056a36641634c138a0625ca53fc6a70ea60e3235cc0cd083e1c7c393877b17e228343e68c1308590b1e48688c50c9e0b1c18a8d63114d0b1e4628a7f0f85045e00d811711ca23ac4278d6516d6223c0d082ad015e1ae416341178036045c6cf890a8d070c643414d9f856a2dac4528a9311862f9c38f89ef17ca36764b88d8b8a0625a26b5c03702ce03926b4c03d0a96080a565c50312e127665b18ac4822f006c08b8acb13b131362d38958959731345654ca384e6014c11b4c4d856a31345b5889b03420b043968c3a8583269405482c0913322645dd88a2989b0ad435c8d8e95970ad44808d8f0e3e27bc5f2890714d6241252bc423085927664ec8a57152622e44458d630c9d295e4ec89011122358c6b549d9830623d65b588ae822f2144549884b16d6212415a885914361c943598727141a1c7c39b89ef10ae2014429880717ca328c42f80b5022e2764249885b1596068442b880510a609d452b845f10aa18ec20f854b0fda1f4c217820301a223d24ecc7270de21c7c39b812502520424086805300ae1aac4ec87690432199417b411796d621240d082b514361c7c4f7872517ca217c05a873719461acc3938a0d100e045c42d8c4d15972184671855508be0e3c31d841f0fa607046b48acb0a6d31360d08857100a214c13a8a5708be215431d841f0a961fb43e9842f040604bc47ac0cf03860ddc01d89d6822f1c7c4f782b517ca217c39b8b6b1092328c42b880510a605840a986ab0cf2162c08b82751b15045e39287170e3e1cdc11982370436045c02b82f90cce1da200dc01b12a6218c47a8c4d1b3702bc50589a50e8630526c6c68312ed313600d88f5056a218c6c68c4d1149363600d897d08ea230a00dcd8d0035366605786b91415365e1388d95934a1d0c1a74d938e860d4259bcb3711e536361568d8d0d72364605482c49b1f02bc16246b98d721c7a6c6c2ad10b202d4162871f134a27bc3a18be5069e217c13f8d8b9ae221826c4cd8712e5))) (q (q (ReplayFast.packedGroup 6 0x127c64c4e458fde1ad42154e25926e3892721c5031c83141c6724e3f86c60da414c8b769c7b34d43464133825e04cc26f412d825a0d422bec57d05ed38ee46c85070f5d1e1e3c389389c73094412581fa825b04b417c4e3784961d8a5fac2b517e938d615a80c905bd38ce2ed86948f0f141c3c34e3189fa13ec208846a9c5f09c45c94e2d91de141c54c4ab183762ac2714c6c50f63067435045998b320ee43d84e019c0225622e8c5d10d15389e41c891b14ed3896416891514ed388628387a89c07141c5644e018a0e1f2a6ffc49b0b2619aa6fac1bb03662ada6f9c36f06d610aa6dacbe11029017649c8917106229da00dc01b00ba21bc6da888716d2220c5a0887e9baf277c5e74dc784f221a26dac87b108e221c32487e3138e28cc60a8871152635344354da58b86149a5ddc3691bae0d8a5cdcaab13ba2f3a5c9c16906a9291619782e880bb01746e9494992920f0202ec01b00ba23ac52285491735291642c867d0c921f8c4e38a33148a22e45a1c2af1b21291618b831b1202291444d494189761a3249ac503129d23a649a83c080bb006c02e884f0cfa23a42a48da491d319243f189c71466217433c85b510922f9c42583171556214202ec01b00ba23a44798b4111dd23a647485490c921f8c519867d128222b47128bdd11ca06846ff88ef111e23b471089c29283152418b831b11ca38a471348ff959e22f2082c61d0209080e1398202912300dc0ac80e48e2b16bc2db81f68c3b169c2d981f792820f02082c96712762eea02ec0ab00ba041433c8d4503ed0ff62d78e02846f18b45d541f79182169c45e411d9a9a22f2082c67d0cf20c5c18d8105172619e4211858b02b60ff41ab8aeb0e821d0c3a2861f0c36187439b8715138a1b8c21680e503ee08dc08e82f88847228c2d3889e87fb09c45a1889e84671d0c30e8db4820b19e433e83170c921f8c4e38c151725017608280ab0c52152432487d714a2198c6f985110fb227143f186b700ba372c6fa86c51c0237cc346868b0842171420f83fc820b02ac2a486490fbe1d9c3f18a33138e1f5c3bd82330cfa353408288c7084619e238cc0c105d5108e6a688bb0b16108c4578319111609d430185fd07ee170427e8b130e3104162a486490fc628cc3f087970de619e46a688bd02ba04146e3471989761f3445544238b1609fc6a6860311760fdc27e84cd1556222c2db85a5116d08ce2a486490fb2271470087e30d6e372c3ef87670e1e1c643eb877b0cfa19e418b831b0b1638a430185fd07ce0fdc2e08e2d1c16382447f881d121e240c44884fd097618b43e68bab15b6308c06388cb0196108c2458697198601bc2e3819b043208ca716c3170c921f843cb8e27121e057424984df1c5712ec34a4e2984ea09fc4484e2782b62b4a712c31917ba06844474e238fca1d925d0cba10bf938862da88ee9c3f05842724b8f8c062e3c20386c49c3b0abc17c4e1b82c60d4270cc6291c2f152470ac27f1c271904708c7e31c1f271c1a745c78d421a8c36285c70ec9120e24184de9c1b008400f80e29c170f1c1e284329c1315243248e078fc638164e38dc29c0716d44b3474f97e21d241a8459b87ce0fac27144238062006410143fd80fa1e0a0eac3fd091e137203ec42d079a10ba02ec6290c861f8c35b803701ca01f403d805d0fb2271470087d71b961f7c3b3870f0a92180c1008601040615ec2e481850846189415a82bd085e075400c86a10dfd108e0c28e0113de198c2118e030e9e1a8400c81a308660f442cd4e038dfe30ec0ea4e0186de0dac2174dff82d237f62a4827f15a537ee135834e9beb198c0988df501bd37e613e816506a937de0aa813301bd10862108471085911de2108483097e11da6fac66302661a32098c1310d1937ce1f683eb0d1137c61b783469bdf198c262868c971f180c2fe83fd171d144633185cd0d15108e21183468037006c4438511110921e643c83c09bdb02bc06687ec9bd71ffc3ad85269bd30d1c3b84de787620eac043804a9bcb02bc6bb45118c9a19e4288887e9bc7192c2b0887e9bc31d0c5084ddf94da21fa6eec3190de9006e00d8dd29bb736b46ecc7f706a1375e1968bc09bab29b44b54dcf84c609d46e783689ba725ac28387c29ba3117c6164dcf862a229a6e6c45f154537262a58c8e8037006c0c14dc58ece1c926cfc5c90c621a226cac0c101bd357621084830859328e160867894bb14fc2e48a5c9487064456242c18b4e25a20c1c08112d104160558493024a137c08284bb08fd02062838ac48037006c04088eb10b223540c188b9055e290c480864d05822dae4a8870794da2532160c8b9129a2dac44d82750342159c4918d6905821c1a521c8eb10b2290c5cdc9511682253259ecab90585290e45c827f0a4702a40ad8dc088df253c0ffc5031299060e326818312a215844a6418390b2060c44d864d0a7219f418b82751202056c1ab87450dc61c246df803d1246159c4a640818036367c040846f0a462cf432681ff03422ec42b088a283ff07fc479856111dd07fe1578d8f0e4e1c945f886b3148637341578d8f0e4e2fc439286b3148614e40578927007a07fc07088e711b1290e29c80af0ac2159c46e892b007a07fc07088e78382030417640c383422f7439287170e4e328c11b823300ae015406146f586d20d8c1968c368a47) (ReplayFast.packedGroup 6 0x120433f49ab977226ac5d74f5996660b0a63bc49318ed3d5e0ee820e97231d0c3a289a5149a2e441624f5581aa04027a9c103027203fa7a8c7010d4d3d3e12582490a513d3605082c49e9716bc18e4f4985420832783c59f0cf50dee197836306c23c1c20d400f801e0dea7a3c5dd0d2a052434b4f458c56150c3204f438c4630ea7a0c0ab18451fae3f586749e7f1d045084f3d8cb216443364f3b8eca06143514b27940227142488b2718a13ce664287f714212fce141859317e53cde0e381c313ad3cd62ad84688da31b443cf4e6b8c7203341c58f35089e18941708e6b0a553cd631c8f139e261e020f1c55503c5293e08b8181949e0602799ccfb0d89393e22f84110766012c04180851c9e13fc798c4791749078e2ee8b3b0a6e142c12e81e29e5f18942274f2d8d1a2a1c26f4f2b8c7203341c58cb09e53122453b4f278e8a0d3a792ccfb05c13c8e311866c9e43026c06e41ed855a271c519873503da0d3a78fc55d0ca13c7632d866e9e37125478cc5930ce93c5e337866d07a212143b241ed85ba07b41614ed584fa3b52617cc2f0b9209fc5464f1593ea14b2789c75b0a553c4626184bd14ed396e25d8e5a8a670cbc589853305d130f613a8c3c9e1f02a40ad8c35986a0b2a786c2cb058602b43f24f0b88b22e22784c60b16253c1e09c82ea9e0b15a43264c3d987a19d2781c5950ce93c062488a29815e28a43fa87ef14661ad457f4a29815e2ccc3378d8f0c4228a277fcbf705d93bf636281a5033a0acc3504efb8ae62c7a77bc58d1ded3be61378bf314ee3bde32c866c9deb17342e28a769a9f0b2c6a782c498b3107c2488c5894cb29943374ef386a22fa40714a6394c619ba5d1c4010a7a2e8a778c15d14393bbe2ae85369ddb026c16a4eeb94a21a22755ceab0f213ba604880d29dcf14f41c583a4872f1e5c1cb842a9dcb19ac53184dc9dc717247304ee19d0a114276fc40109c529e653c87d49dbb16dc3404edb9d6a28425c7c5c90a4d1efe3a287930f7e1ff41aa868f058e055c0b585cd0b8a198453b8b8f1ae60f4426e4ec58e661cbc3b587fd1d8929a653484e2947f0bb40608a3f0d1d39d63a0835494c30d5473a85fe83ab123c1b981d514c210aa769c65f1da53b6620f844a9daf2e9c16e4ed582d60d5a769c66114ed383e70788029da3129c21f4ecf8cc21a226b9c4071ae53b360668c3b0c4a1132765c5af1d930c6c33d4ec784e20d3212bc6190c1e095c2f64c0d815230321fac6190c1e095c1fa4ec5889a18841634ec38fee2e4a760c6e101bd1ae615686b89d2b160c74a4ebf8aba193253dca7b0c013af634a84bb09c63aee53483549d7310042a586009d6f058c05a83571d6b2ae41624eb3894e19f2758c45918593abe2dd8ead87c219f2755c9c5085929ee53d85269d5332e4753c4810cf928c61658a3118193a962e086948f4b149c3d287a10ed61ff422586211cb11ae605786b89d47124c750c41f085a3a8422546b98d72363a750c9c50ef93a7e0e58cf09d3b1dac3934d4b8396352a74dc4550c953a6650687329d2f2ae46c74e9584c217a2385c70b1ad13a4e05a82ca9d2316941e04e8f827a0fca517c15b085a28bc06f4c2f84fe30bc1a74e8d88aa193a745c1b305a1355e0b4827f1aad3a262268db301bd3a1e0ae80de881f0e2c2074e858ed61e92741c4ab0cf91e5637c87949d0309fc6b44a83950610fa73fcb470709396e72d86949cfb27d42954e7b83720b3a338c67114be17fa73cc15706a139de04d814d020539d63b387469ce7097412f8696851f0a8c1474e718c9615542b68390838b07144438e298ad225aa6e7c1b5061e0b426c0c7410e8a1d1c4fa86e30ece149c072839b0c011a464d289c50d21358e1b883ac8e1b393437186dd8e8a172a0e2c6dd0a7225ac2a8856712e624bc0e28bf10eba28343b5803d015630240a68637083e0e2c65c83a5089612046b141c592d6159c497803d0aa225cc6c08979015614e43a487270e1a172c48681c501c2030406688e11a9a2dcc47b41c5928e247c42081c49a1f069471441c58db6271435b80ab0c6e32e424581c48e1b1c344b58567125e00f42a889731b0225e405585391a1e24340ad827f040207040e58bef11c1343e46287a512d6159c497855112e636044bc85390c6e0e2c6e786d90ef632c406080cd1a1e23826e7c70d12d6159c4978d8112f202ac29c8dce9cdf051c06b4d0f85d60bb419781c11a1e26026e7c03d181203840a68dcf019a36fc47047538ea61d9236ec96b12c215842b3856912f224bc36e88869cdb10441da4e6b8eb61cc2734c3850875399e311868a979b334c17482eb03c22f3267dc2b705721a82207c5450c72072c29587a70f4a1cd43b58be50c4a112a14ec29d081e33ea732c0b918d5398e19c8d2c8bcb179434b4e61975e297c2fe47758cde171e3ba8cb8838b0e2c01e875f0f0a1e9c1d183a5196214ac293837706e6101406380cb038a171a72fc6e30f2539762a2838b0c6e0e941fb860f1cb717042934e598c6613043444e578cda283c1614e5581c60394060809b05da0b540e0819903f11c8e3918d4c9ca70a6c18a83689ca318dc5674e4f8822117c28046e98dd21da2726c0ab02b6302261fc59504ea30fa71fc3151c7d392e3b587329c9304240a78124940b12445024a41856a2f945208da89c8f)) (q (ReplayFast.packedGroup 6 0x334e4138cd28113209c0444cc3904e330a5cbc827172d2dde4138b76994b209c6524d37904e34da582c82716092f064138bc09387209c4e14b0f904e2c3a3e8c8270fa101b6413806ca0f709bc1a74d9597e2365283cc4a7095e251273fce7f087541de043808d042541d62ae855b10e9324664882c2a0e7068445050718c623672837c9b50e8a370a836c63115953ad630f80a91d6a172a835c3fd114e16ac4bc506987fa19ea5c3c459170d0f1e26f83c709c536364be8d8d1149419e4b8856f12dd3e8e7d18f2aa0cb15745334ec589823b1270fc1691bb22eda365c53d071639c22e2c5c50d95101e2038e1e946f28dc2fe504b84f2412a831c38b089541860c289d6a0b3197482c505f8b2641762508674a0b7348417050598b2a19b20c7c18f0605415e509863e9feb3fd416550559fca1f9405282c4a0a705a475dc27f1d763b7a828c4811a15413e20f84c11d5541362e4853f04ea412e2ca8e60847308e416b4c1d88023072824cb930e8227bc3bd8b1885530aa41b4504786262aea49dc15d18c5209e41389eb127541163f18642a0870684165504186220b4a635c1bb18d5145e131834e8753110c21f851707520e1281fc1cb05b540f624c8c98996b0ad465a503b861a19ea81cc32306c540de28381e4a06b06540f250338c5626ba818c27714ed40be1568cb49e9315940dc8f48a05b0c4457a502b869e280c5d74c29856a30a465a502992ca0c944ac50279f623f1c036502588be0e3a811c8831a9225da80fd01f204325d45dc8970a03f3d142e4897ea03b2534057885ca0372ae44e442e39faa24aa16dc2e30c3e0b6a80cccf71201296632b8a591b8507f6128824b03f9357e6af85fc9be737cc05286a0a02f29448085015918209fc435501390fa09fc4ae50118cae0b1a807c0cd02d229e631d8a78a01b17bc800887ea0170ab461d50099206242447d890f1f82241a748c5b71d213ff643e88751ffa2202803c8c1022e22fa802c2c711ad400e43f89650a7e259a800c9670a96249a59ac0a902b62cd2756cead0cf53ffe30d866c9ffb220c7e088889ff719f433c85b506393fe64d28a0116660b127fbc4a7095e234a7fac0b10fc928c60548a309fe711644c54ff1815e10b2117c2af0fae1f8c3ec87371466280417e82c3045e19b27f7c1a70fc933ce2a78cf29fdb00dc0714feb86d20d8c1528b769fd3127c3ba4fe79f422f127f2c1a5033a1a8a7f1c5a90b3a25227f0c72b05bd3f7e5d38be493b7276c1004fb78c6a1f5279bc5b10b42252265dc49319753cce2538678945f02ac5174d7d807235f2415c00510552abe3168aae8b7f124432b866f0fd216e652882c6855716e41de85be854f0a9c03282aa8f7f13043df4ef985063be26c0c53d1b013c4600f8f329deb18cc7db4d7387da3bd21f3c3e71ae53b361f58f10932718ec4c94d2180463cda58cc63b1d99266631c899894bb18c452e473f87d634821f8c73f07e12bf657e8b189ce318dc3ce4e27927e389a646c80919192c167d08b0494eb001453a4e4f8ada393a4dbc02d1ce111de33084769133128c4db4715913218762d287148847168c30e43fd87fa108a4a2c94507810e4e0168392872300b41c84e6d88c239b20c9c19303c93cce01b80311e6528be24f8a2e9fbb11e41f94d7d8806059c1d28d7d01c53d4e7a980d89fb7099c53b4fd98b4a19ea743c0cd1d0d1ec616282c301621ec2637cc6f0fa53f5e188867c9fab072c2a28e6a9fa73f0445943259f82249a113c3d707dd063e1928305031e089a7e8c38b0f393dd614f8f749f9f075c5624fcd838229227e5c513087504fe191813e871f00b41c74fc986460ba27e3c1d9066a0ba27e2c4c11dbd04fe186813e9f87140c45e4fc18a7a17243d24b7996f236a27dfca010ce53ef67d080069f673dbc7d94fbb880605ac2724fb98806138a7dbc4c11f6b0b1c310844a9f6701341084fb185da05141744faf8cae1a2237bc3390d2d170e3b586f68b03170c10d85809f5b107c24f80ab18893eae34c869504c217a41de83bf0b0612c433c4fa98682035a588cb1105d93e9e1758e6f0d3138ae29384510b8238aa770c6390716033477085269f3f10047cf4fa58d2e1a540a484d29f473a1429347eb8932058c3f546cd94021b32541ca8308813e86014802b05d93e7e0ae84990fd52fde4fa8bf6962300ac588413f85d604fc5ed41398272035a51fc633147d3e7631885d30d153e6e1ed841c9d57058c2498eaa9f3319747164ac7958e0b427cbcaf50f953e561688f93835a2ada584c0ab093e2c242164f918156127c6214f8f862238b451aca351b593e3616881ad0f5d3e2e0d687ca87bf0f7c1c34f89920209e444d4f87920e09e44504f85920a09e444f4f65941a1fbc7b24f83804e00ac1094f8186460d824cfc331133d335e25d8cd69d573aac26f4f7f96ea07a27bec4931e593dee5008b2c9ef3160c2f64f77809208527bac04704293dce0b48c08827f04fc06b4033815a00cc072404f809e04027b8c49f19713dbe106808504213db624c8a649ed7195c63947a5871618cc26087a49c7b18a45eace3d179d28e64a28a38826f04dc5ea4bbd928a2ef27b4c1a110d93d9e3c580069ecb31243354f6397be19227b0c487097e137a7afc40109b90bbe06a82ee9ebb12640548c929e3b123478e4f5b8b16) (ReplayFast.packedGroup 6 0x2544875889b0b5e42248a14d8d82c62a8449684c121d636348a1cddb1c59363633488a506263632892c163092602d46c98aff934a271457f42598c460b1a0c9c30105d209640c94fb5898244921b7c36d06de13042254cc5a10a450c457890f10e2240c48385430c861f5c3bd8a5109823ed42498cc49f6b240422d88fb07163ed28a3c663055e0d1a8a2c7d70ef608da8a1d13f1176258c49b8915105a21f45e787e3138e28cc88e911f228337ec891513f93ba190a89ec1631bad44ee26087d714a21dec5269117058e3bd4347865f0cc20fa43df8163226944e6010802508a1055e1f4836d083e13043ec89c50fae29445db82c70d1e197c33085d302ae44d289bc1631d8d443e2a1910ea26b0fa43f087970fc6271c1aa83c7226609ac1c5876282af055c0b58ed30d9201f436b8ee8a2670d541e384e304fa1a7a867c027219d1efe13f85490f7d44c67d08b30a25f3c7479e8ec70ed205440af86aaa25b0b4c18d8aab113922a676388a89edb058c7b650efa1de221a895ca511b5a23ba894c493224f02d465c5017a02e1f5a28bc1dd0092157c28b8212a24b190c3eb8a510f621a327dcc1611f711ec688e86430fc628cc3eb877b0c4618844e787b1089a1b54774512386a244860a8815f0d4d447e7f28ff4a23b0acc05089cea2370c4c55447558eaa1c0a88cc4c11db129fe1f48a7ea22f29443bd836d1de9445601080251961444e3f087970fae29443bd84c1058e3bd455784dd0cbe19841c683c50ea5444681e88869feb3fd416149dd93ba386a887c2711849414e33e84a720a544366d688f6a21736b4447510994a236b2883c5ef07f9441615788eea207055c26f5101a1c20b5251ac31b062222947168271146943fe16a90fd83662b1287dc4c121d143e62608dad147a2eaa87bc5bf12d5439e26090e6a1eb195c7f450e982c643a2879d0d312a943c643d90d38982434a877c5bf10f52ae655c89cc872f107c3fd8801138a1dac1cb50eb898243ac55550ed9c361fdc6d64d8d86a21d243cb84df1dbe12046c650eb8e821d0c52889a5174e286a874c6571ed9439e461895321a7107c86950e58e820d3a4e9c27113a5438e05a86571936189462140958cae124433787f514661fa452882c30596025415880b70d421b142628c84a1c306b456250df8c36281286ecaf51589436e3198956a1b318cc49850d7889218cc46350d3816a3aaa829c4af0a120f02224c62d08912c0629981e11601187e5ba8ac48893112486084491b1514ce0b9816d00d9112630f8449180e187c2998449214641bc326832f1f420bac58982e90d32035412f84d300da0efc0b985e91e120d9a224c44921a614ce82985030a66193286ac63312f5432e3198962a14318cc4c050998b5216744a25093811a1062844c3130cf5421628190b09f9f3f3c1765027851e266a66dc50d1289187e8138cdb0c3d0e461c8865299b73afc85041af83ae06ba30fc61f0892336c60390d299b7187c6038cda8c3f432c84990850892434c84389fd0c9a4264841861f0ac2422413f8eb6a1a718dc42f50cb8c9a154486589fd12b2187c868ccbb1299433e022806c91c7238c318863511b52bce3198af2872315742b98390a19b15ec71b4d0383820e24681506d92d241b44bf4e459c8a342a66dc44919b5432e224885ca14718cc85150c98df62512863c4a51681431604d843ca18742ec32450c18c5a18dc4b850bf9c82259285ec4af078142ee85b8966a1730ce417850b78a8e249a85ac37d0781298e30d8a63182d42b625690ac9d233a4433f50b38a9a249a858c50b0f5511263168448a15f12bc856c5b30cf11126224896908920202855c67d1d5a129c4a250a9882217742ab860ea14f169c4e150a59f4227aa5efcbdf1651426e2a685491255425e25784a70a0a2512813c6371b3924ee2f0806c8893193c319893b212e428c224909320de409c84c80af065e426c30f8d8f0e4e2fc48418f05210e00f438c80e09277425c49d90a19e0a420a49dd0a1212e421c01e861f1275428632790972142135c32680db08d2159c84150a188b2423a84bc64d089229ac82989050a6714cc846437b86f62c4a829ca6b2141112684b90830892425c813861f1e0a29b484c908720a6422284dd09b211d425e326855d14d621fc32684490aaa29ac4ac8e8d212e259a813ce8d210911268138f050892420a813c449210611243268a6d0ace409a83ac92f15762252813c169210e423c81390889d6b169443c44498c9a155453589670c9a05a475a90750152187c162872717e21e5c06f84491dbd428e31b8974a14318cc4b6509f92b618e446b509d84f22e4a84dc45f2109426631b894ea12f253430f9052a12b18e446c50938c6e241a848c63b10d9318e01e8c62a11f18dc494508d8c7623627b3c4350a3606442828f66a117129c73f50898c6e25ba843c6371101421631b895aa10718dc4b25081895639fa83fc03d18cd29a60b48a6906a141f646e863912dd41be31d863711b536de6678bb110d136466db8d90a0a741bc6c7502784fe00f4634844920a531ce30d8c72904f209c8134af9904e2be2748c8271d213fae4138fea826f209c09b46f5904e1bd271fc8271c7d2f364138bcc851f209c1474bbb904e2eea6eec8271bb930de4138c369057209c41543c1904e0f023fcc8270ff1)))) (q (q (q (ReplayFast.packedGroup 6 0x2d4751477f916622e4260877e8dcb3f4c4604353917a434c4a642379b5a0e2c400876b2231048e7e08ac881d740a44b3407388ee0d4c039823701d6048a11bc3530c8e11da091cf8b05a901ce1a9890312be20b448a8937210a256c23b88bb0c861f5c3f187d90ef629444e38a330de6271432380c101aa03c4498845b129608dc26384c9016a447450589cf05962ce431182b100323e743518c470dca4484087835700e6048a498c95f1176190c3eb89f50ef620bc49285410716113c73886250b9214ac4ae81c1051e082c0cc8c308daf447432187e314661f5c52889f5059630c4058862305623e7429586a10dfe074230fca510c3d191e58187ca86a711dc1a986d70c8e03ac49846478dae242c1a984771542116c0248901083e2b4c04d8a9b0926075c0d6842d042227143234ad388b6240402484c101f2053424984df15ce1e4a550c467147702e4498cb9912091b5e1a984770dae00a40758b308fff24c416a879f835a1eb238ec7d70c851b5e23b913f1f9d1b564b58eab03723bb2297c7e10f2e29521dcca510ef632143cf892e86a713041a9890b210a241c23b83b9018203c4297890108b62e4447d452f921608dc3bd87d70a5d187e3bd8ad308950ee61a983b88a5f18fc29c8905035e2a6a1dcc47716062a6a1a9c47703d6421430f913f1186250c48e883d12e22a8449683530182041e1c584c108a228ec3fe810686a71304886908512e22a84496883d123a250c23b82d901b6034c09a8e2c81a7058c260838b0cc636b41578f2d100620043ff8497090e271c39e876b0f2e1d6c1a982f908a23ee4084809701a504d60b184c107162e341dc880310021ffc4e3876b0f2e1d6c2288c8708963ee427183c7084e0fdc1a98fc112ee0e2c41f883d123a250c16c80db04c6034c095806d008614bc2e081348a5f0e2c3d2852f0a72347a069c0d30daa1b5c3c186c90b9e092429743b982c63f044bb84c107161a3c77a85c10f0a1e043bd89c70eb61e3c1a984e304c60fdc09aceff0a720b04309410782c613047e0838b08a21e143bd878f1ec23ee426f83c71466271c3468ba70d1e0d4c32f85d3077229dc3b2871d026a041c142811b0592067c0d386a298a3058c6ec838b1dea058c63c8784972315041c5863f19821142588c54121d52b4e310868c93cf0e2c2a0852a930322cc4bac38b0a8243ac31f87d70ef63bd2454d0eb1b591e7e1c58ef48c3f11dc842879f1152030401480d512ea25c42608bab14761ff430f8bb712ed187e0248571051e187a4bac8a9018224c632184c12289231e5c8834e91532c4423b48898d0e14a23cfc42908cd11de842879f08ee258c4448975118e119422e893112ae107c2a2838b115226044f3809b01d631441768bf70ee122a622e8957121e058c249890f08ba255c20f8889108a279c04d842d000e1de45af89c71151279e42282d513ce25b2463d08508ee25d4444897f0a86243c4fb896288ef421456988c715a61e7c23b89010172331666282d49b63243424c8d10998b36c44824477a10a2b4c481890710e2150c31f87e10f2e1f644e287d714a21dec47c88fd05b2036c24984c1083e08dc26f84dd085a10ac0998ee9022a0f1436a84770f06197c3464ad39c021e7c8428ad311023e3c442846508ba21d443d84c1083e0e2c2258a3b0ffa36b47168cc521dd3e3e8428ad30f3e3e3c43d845b0172332416984c121d636b4437831121d2221a875cad10ff93e3e569842921de2b4c3cf81630926130420f84df1d561e3c04d8a5105a636b4188886e95a71e7c8428ad308ba43ac8a184c11f1e43a44aa4f8f8636226c0b182711f1d43ae23290eb098216fc4b9892f0eff0e2c0b184930efe4462875ccc51c5a3df633184c102c63df2569c79f210a43ac88584c115a64436874897c95a713045e787d70fc61f843bd8a51138e1e5c1b791391bf639e456980b905a6058c7638a1d114e0c3c8864ad3929e255449985431f5e32642e78495090a29dc13e816b15a5442e8858953017228d60b18a3505a5442e8a682d306360c44887845b19921924612cc250fae09c4528910aa29b02e43d68b5f221f253c887889aa2870b4c16880b901d61eb40c682eca1d742148758d8d09820b6406d8bcf0fae1dec88c9115046e1f5c528901102ae25ca875c79f2286058c260841f146a43aa8a1c6430fae1f8c52889c722860c6c18891372215450e20f84c121d70b4c7dec09b1d55331618882d305a203ac176818d1f791e7e8428cc50f3e231e4858465201229b4482479f998a42143cf88bb12be258c22e894b118e2584871c49f21c5231e4af895b118e38b48758a6d12b1288651089cca1d725748098da2918f21f44ad8465124a15141c5845d1296256405a841f10fa256c875889d06262b5c554895d202612042e48a8d18f51e7e66290850f3e230c46388bf08ca3f4c4608a6d11791e7e662879f228625fc4c0845d12ae02d465d862318b1450e8a1914908ba452e87d8954a29343ec4be5143885243ce2df90f29b1b16fc4be479f998a42146c6897f08ca1174498879f12ad449671688e7855e32ea3cfc88912ea15141c58493016a2bfc3cf877d0a56239c65850eb84e2068455587410e8a1dec3848cb111ce07ea6c6ccc5210a363444284651bbe3ff26c6ccc5210a449455081631b1a11744a789231f82) (ReplayFast.packedGroup 6 0x1514496482781a6235c43e895f0c861f5c65087ff93ea27bc0e58543046e341c81f45158a2a19ea36bc4c109220e5c808464785ba0b7c0678d2087d32f3c3eb877b14a2445c88c82c707d20e3432f866122261d442478782885f38f45d3868f0cbe36d41f68d82874706c43d54353838e1d8a151c741046f27bc5288fde8447149434741578c8613043eb89ef0ef6294489c82c71dea2e9c3108be5089a055c46a41b383661e8a091cdfb1a1d034e630807380e6088c06981af02462bb45448f1f126219420d7c353035d048e11b8cd5046e242c4818223120e048c024897511f508de069822300e60a8c0138353178a08da1a9c04901720b540dc8a82846f088c15180d306a625640248043004e0e8c4b88237158a075c41343a389820e8c4a7810712450e8e1d18ce503ae2c0c41380c121f223c21d1c41f0982041c3cc8fbd160603043ff4353804e27aa151c0d3044601cc0d78fe7024506be05c80ff05aa00a44ce4123824601cc1118fa1072639c41518959035e13044b4894d12ce262420f85c9153e3f3451f42a39ce215c457241238446048c4af895b129624942a0838b0c7e1f5c3bd8cb10182191a091c07304463e8406982a301d6141c09142a386a62c9414782a301aa2c147aa43538aca25942b2896912ea249a069c22300e6034c544890500e6088c0698f1f1512256411180d300e62a241a98a671df624c2091c799024633921a9c22301a601cc544835281a7034c64f80d31176256c4af8903105a245449b822303d601cc217894b07260e8c49280491a3e25621e2d089062616dc2d2867d094e0f021d1cbcf0fc21d743eb89f5223a0b642a0838b020e1b5c2638c41005e0e8c1d283c50032149c29585cf1e7531061c58541179e1f8c4e387d70ef63104060844f0c4a2fe473b835098831f8c4e38bc9020110be5e787d9138a1f8c51989c70fae294405a89cf0596188c3128f9d085e00643f2912281a7034c620890b19aa243432b8073120e3dac24c87e90fe629443cb8393098216fc6cf84dd020e240448483f711f62e644824c4181a644f44be865718820b1a069c0d31216335411189070982041c47d881d1ce22412083c5410716041a069cfe701a538164a68c771179347e1c0856b0761260601380fe835f25942b581af19c904d62b88d1e820f381431f40d384463e840698e71171e25a2069c22301a6230c4c088be81a70b6406d8107171e250c48e883d12e224b40698e2c820f07ac5c78943123a20f44b8892d020e030409a4e71809215ac0d780069c0b187c3eb4237925a254c11b8e2c8dcb1b9445f4cc1998222826f7c49f18421fd46854a21855e28826ecc4a7095e2ae26d8c0b91505365e189888a9b270d443a0874314a226945d382c29b1b38143e34d1f88260eca111c0730c9e088a662c27f1b45330644a8fc11145088e66082231941330666082231929330689f82231b39321e2608a548a17142c283896498f31f8c3204c4784fa05ac5754223844624dc48a882d10fa240c4af8c8718f223b462388bb01721f2c4a58f450fc61f644e38a0115562cb444e8b5f12c131e6111890312be321c04d887d0a8631e445d80b91296308c240849f1fae2582643c87d105a245449b8c8711da198c62388bb1e8a1f5c3f187d914a2271c5008f9d0d1a1a2c896834f098e13242e7896104fa342c2508e24990f21f42a1882d122a24dc63c88bb2082258432b86410fae1f8c3ec8a51138e28047ce89af1a160f44897889d061e0b4a63cc82d122a24dc623cf4518631f8c610c9c7146628d68a087b1a23e0acc7a64223844621c44858543146a1ec404d80b91202124c6104ae789323fe251ac223121621c451a8cc5188e22ba51ac223121621c42a18a35208236c251ac223121621c43d8c8af103623e447e82d901b61ec2111c22317390cde87e8968844728d4573809b01722e3c4a1891d107a22144618ac502c6088c4be84991ed63fe43fa874314660d5c6fd8e79066d2e661c0856307552b9e0398b8f146a10a46184a35946a026c5c7904f12a52b4e18882d0946b28d45cc8ae7126620a44898ad312a9309680b8642973336344a94a3598f2321c5cc8885146a230a5ccc51d17320b4c18d8c25221e21ea612cc251efa21ba612c543184a190a643d0411186410445c886b1e8a14be260852e98f30afc5c790e698a3282c4724c479e8a23943eb8a511bde206c47c82d901b63ed2181c30317b210fa3d8cf450fc21e5c3f18a330fae29443bd911d223e0b1c26086210cbe19843d8844d0eca125c0994b9da1da38b219bc2cb058a09f477e42239186026c4e988a504460c4c5ce8305066e2f6433e4c418ff628047b54c3182c60d443a4879712a6058c2608c5109be24b4240843d070225a25ccc86b115a150c5c8cdad1a6a19225c7c16313bf277c5a64ad38cae13045a68c990fae1f8c3f08495090a29444e387971f3a3ebc73c85cf14ee05ac5694b8d979203ea59cc1a11b2e0b2a598cff91b252b9e260852f0c852b4e271807f06a92ae628283c0890712fc241490f95fe1d0a369c6d30e751e7655c835088ef17243ce407388ee01cc4878ad301e231044b681af0f51258e4d6866e921f01cc4878963227e25fa0d5c1ab04160a1c14a806c95a72c0c3d44aa18a7a2e3a039c07308ee4214232864d0ad224c62b780ea9003)) (q (ReplayFast.packedGroup 6 0x241448586430fae1dec88c856b098229444f787d30d1e21c42928906891f0ab4233899d0092123c5e78943123a130458280d1019e275c4f7877b14a22c9481791190d1e157c57649d78e3e1d044e489cb069e02dc0cf827704ce275a592c4c113de1dec5288871205e44643478aed8a4a25c2247c2ad133a1f5c3f18a67222e271c2b8848f130624fa533c7d70fc627bc4e38a33205e0d3c4e581c104c63402111ca3f114a2f3c3eb89ef205e22945e787d714a21dec23383950982446411183e8947f034c71d49d9968a22aa413c3111f19123e3f189c71cf21f5c528834f06a2099c13b86a70d8a209c24784db1da61a32413c7d9138a1f8c5198729016e37cc051c7e5033e0b0a00bc01712b2209c00b887d01a6235c05189d91516256c0c0ca3f03012766538895c904f005c41344e189c23d1240ac38112091efe2a28c38802f005c58d47638136273a270c9f919fd005e576801682830c040a08304802f034c00b8a6722921efc61288e0802f276400b887710e6202444283ff82c60a8e2608b4d1c7a1f5c3f086230c42197c33089ef0ef629443cb82dd132a112c34784e303db094429283e6802f27640f6801701462e3c46184c1102a0a8c0b180b9098220f448e8943102a1d043a489ef0f2e10fc528848120f20b1c3478ba709c215e433082df05ba03440e383e787ce17543b187b907fe1aaa40acaab102927660f6801701a621b445580b901a6237c5a687d70fc629444e38dad119223646359137111923468498610902b229405c89d883df0c4471641ed83da44fc44241ed81a620540b181ed06a231bc3f18743039626944e581ef0c8236723ffcf450ffe1f5a40ac8df102a23344688c311699292e2e48a4a960b3b143ea487193de1dec52888709607124c0b18f2d0c422c0a2e6c68f0d1a19846b941d58d1e1a342e6862103aa3b4a52bc0a514ad005e5768016828305040894aed8146193a527c27f0b9235941aa4a3f947e293c3118be4947f1cbc3fe87310eb6072c29f8889022d06062e481810d1d21c63e991191a061a3a38ac59f0e291e4e32b84910cde1fd44e38dfb14661a9c82a8094802f1e4c00b8870946b072c65a49f18492092c73382dc920716d412087a28f2744fc3c98968848306c41204793a27e020236bc9531186191e05a839ba0360d421bac27706a907f6282887882a701e427240a381a6028c22e845b02a6245446b887d1206257c492854d0c921f5c3f187d914a21ffc4e38a0102ae07f4263837512c2195c5d7868b19320d3c1e8857b04fe38da1bac903122a24dc416895f0c921f8c4e38a33146a22ec555889d12b60c6c8294353894e42f20fec8d70a9a19243f0875d0fae1ffc528877b13de245449b89930d1a2e9c34780d10cbe198416e864704a210bc712803506ea35d20a9c0a308b61174069815311fa23e440d88cb10e2242c47d854d0c921f5c3f0879709823ee4528877b13de264c1638ba70d1e0d4c06882dd04a2125c76941538146117422d80d302a621dc439880910da221443a84c102c638f432186230fae1f8c3f089ef0ef6271c3cb82dd132a0d547dc83c704923b4a0a9c0d30146117422d815302c60e6c0b184c1081e1b5c6c584c11bfa2ca471e87d70c42197c330877b14a2445c0fe46d791e225c441a913b0c910e6e4888921125a130457641fd889644d4347415382c6237c40a88cd11a2233c260854d16522e443f187e11192271c5198797146a137c50e88ab09023f5c47040a381a6054c481887d11ae252c4168915126e07f44b0849f0a5e342c87a815f02a21fa43fa80b3014627bc4e3864722820adc35141fd91ae07f445d887d07363282215cb5f000d0e6e0e5842b07362562215c311063623b444e8aab13e232d21cdcc2f073329bc4ae41fd90fa235c4a580b513921c7c4ac89ef0a0633fc4ad415784fa057c1aa415382ae21c4480801708ca23ec260842b115e1304249881b11f223f436b839702a624346d682c70d1e1dc43bc86b511ca1dec3878793062244645d584dd1f720b4409983f907320e6c0cc81fd1da510ae47d890110020e2c64a41538dae243420f84c109260e5c6d688e5225210b451f88ae802f242c06989010c861f843cb87d9138a1f5c52889ef0926232c47c88fd0982107c55784df174e10b400b816102a6191a1a9ca5113de1a3411b8ba70d1e13747af865f0cc20b741fc835282af055c43d849302c610ac23290f110ea21ac260841f0dae3cb44438b038cc63aac7168a3f81364102215c1631bae22120abc0d302ae11942158a3f15cb386c5728748941302d44e4442b82c6233446a88cf0926130420f84df1e5a1e3c3cd87910cbe19843bd8a51138e271488c868f06aa10ac1c5827f06e638da297ca091a15055e2978157128624744a9849302c6130420f8a551e5a1e3c3cd862313de1dec4e38eab132a0d54059827d0c8d055e06980db0982119c1ca8157122624cc0b18aed9bfa190c71e87e30fc2197c33089c70f2e44ca010c02100460b6a297c0d311be23542978bce95cb1e5c6434a67a22222123dfc4c1179e1f5c52689ef0ef6294488b87ff2272265480882c71dea2e9c34789470cbe198416e87bf038e10bc0b59134947f248c260840f08dd26760108ec517c125d6858896487470e8c44f49318cae37fc6b9415782ae0fa2478ccc912e2) (ReplayFast.packedGroup 6 0x257413c8da31c5a0c447cb401b90fa02ac0ad871b04e20d343a286e318122494241831111da198c0ad887d04e20d343a186ed0e82294441689150cd2006c3458481073a3924094864d021a014c02b856d1ae6257238dc89d0636120e05e82d28867071c7884409812a257c0ff815387222f3a04ac1ff02d202ac2498e1b02a61d243cb816908120252217c1691ad609f45f541538e8a1d24371879702a60392204c4c5085e3cb43c889c51891025627284830e821d0c3a28a51138a1b8c70683eb01ca10cc6248e0b06d602521cec357140e049204ac39d012a102236ad0e105ad17462828968881310243b7876d0f061ab432f85d0891f15a42da8d1a87d301fc57b41818302217a0ffc08d00fe212c04683e910b501fe03f8b1a812b1a2c247868c80ff02340ff807f10b2252c04a89548b733cf4818452f90f611be782894c812b195c49989131052284479c87410e8612fc52889a514021a2c5d78d0b0af60f443b487651e1a02542cc819f034e1aa43f2809f1db50de60d08598812b195c08b846e80ff07fc1bc807f012a25841cbc15b050b127c297409583fe0de42dc807f811a216c43284911a161fcc3cb87ef0d6a1fd44e387e914a2195c402885310ae321434584c50daa07ac1a78a5700fe092c04a86c50d5a1c6c1cb82848dab124468587e914a2321426287f30f2e1fd44e3880510a6215c4238dfb00fe1b523c9c9a51ff20b142448e228dab02540d2879286f307fc1bc808d0daa16e44b0881510fa3c144ac481594b225642e48ca68dab216c1ccc5bf10c907fe1bc808d073221644a5816903fe254436a8e2d0cc60d443a0874914a21e5c34585c1129a15842d3860f07ee13943bfc48116811b564a5816901521b54189889b13a6278c43d46d594de25320ffc399011a0de44a58859015205a40ff887b1c361d0c4d2874114a23afc36a82c483ff07fc4a784c1149d1d8e4f7900a8dab188c08b894e87330de404690d310b60e6436a895d0efe0c4c0ad88ed1a9a198c157871f136a1cdc3a28ba905f20d34084810b0ec6091c4168915126e09f43538fe5083e28823bfc85b0daa257444e815b015e274c3b1c9e310f91b5e4da874513050e6686986d707322562372cd8f1fde2f7236bc08d21a6216c36ac15b06a21d043a18a51134a363c3118117194116e60b480af06a23b6c3a086230b71123e2628d7286f30de44af89530926123a323c74114a22e9a247c08d06f2218c4af8953015e2bfc6f04379811a0de442d84418c860e463f189c718290de604686430fc6271c63b8a1110b10a8e00a87d501220a8a046c08d18c100ee01d8d2082d7067c35086c502d609dc59742a3869e0d443e9807b049241820f7c379016610c20f6ccfb176502360468e0083ab36a44018a3301a702d416240bf817e03f2046c01703aa07b451d81ed115e07b40ea801701a607bc22e90650caa0e44046900883df07b40ea848f054607bc47d88150881123e06988cb12160ab43b142a383aa116c0f688fb03df07b448580d31196190c3f087970fc628cc3eb8a5113de0ab440d88f911fa273c161801509821f4c3ea868f030a033c06882510d423ee436241ed83aa27f40f6913f229107b60ea801701a607b40f7845d20ca19541c8808d035e1b920f7c2a303aa005c0f781ae854707b457b41ef83da075400b80d308b6123c0b1864702c643b41a8874113de294488b802107d60a8c0f790dc8c8f230c40888b1116a0a8a247c8df1156233c41388c91b5a2c4467341ed83aa005c06981ed08ba419432a8391011a0ffc0b18e1b18de1d043a18749004627bc52889a50f2e3edc26082c7019e197c3308d93139206140588a5107d6445c1e389be87ff236c46e8fc1119d023622e80490ae6314c1d9837d011907b651f82ad227e26744a1891d09822c1406881631c3631bc3a087490ef629443cb82c71dea1a3c4c784e30cbe07b21cbc1a7033e1a820eac397120207548a5439783aa0e5c0ea83ff0b7e005c462841f09821b521ffc1d521e50e5e2df890c84470ab464d41d58446005c0ea83970446005c0ea8a8912990e5e2328923072e3f04237439793c62542111c3970445023620e8065011a3dfc83b42238446005c0ea8a8912090e5e111801703aa11944f18cd52011088e51f801703aa058c32382230caa3c7c1f488c1072e22fa111c1630c8e088c1f4c4c116050e5e5db8a87190d088e232877f11fd075651f81d51202254c499891310520ffa0eac223002e07541f488af158e0c4424988e50cc6130487c8dad1e5a03041cb814d19b223ea1f4c1d518ee242a0eaca3f07d2005c06981d506222e720ead0dd092607541b58aae87d328fc06983e9118622c40eacbcf0fae29444f784c103aa3b5a1f4ca3f07d21b5a217c4c522050fa651f80d3179e1f5c4f7902f222e07565e787d714a20fac4f780210ef6130415183e9132a4464347816b071609440ea842e80ff05ac1aa807f09c9088e00b8223091e240445c856b062243b4475456b95ea1eb2247cae516350fa65e787d714a21dec4f784c107d244643478ba70a4a0b72111c48f044615ac48586430fc628cc48285b5016a4224628456b947e0afc36b801708ce012451f8871179e15ac53346d782c61b5a438c2bf1c090fae1f683eb0d1d088e111848f920244f44a94223947e005c111848f08ce))) (q (q (ReplayFast.packedGroup 6 0x8e64f18966840b3afc0a041558036055445e8141170a301c326892710ba14e41c584770e3e363c311893282ab172400d815502822e14493838b0a7a301c42e82051f462362102c34b0c9a2d141028f851b4638b210ec5af2111081656982051b7105962c2850e82ab05044f189670472050400d821d1c5a198c4b58831122e22f415786cf1bca35340aa81650e3e26d439b8a510fde0be43458c8508e624c2367c85d03aa1b3a10ec23902820bcc4b58831122e24e445e882d01b602bc10e89650f4223644e489b50e8a1fbc438421d815e195c2e4811710061fec4e38a011ff20d3c10e8350905b195c0a0801b10ba118c78f882d12c90dde1568d8e8473259c11c814106ee38b44b589751272245c41889cf1b510dde1a58dcf12d6227c7c2876e8473050400d82391c5a259c0a0801b06ee2174367c96508c63c7a1bbcda90ff62804596896a84732e146e78a051e3e259c4b289270b9214f44b5904b113d050600d83770472429c11c814106ee006c367886b10f223f4533cd9b1c5923f60a0801b06ee08e4367886b10f202bc441904710d2056c13c83571b9a21d428188810b92360243ccc07108d1b3e43c8e2d1106140c367888090f30c4433e867b1d5a12942d188788d9f368c13c88690a5b0c6c55d4239828221fa0c0cd4d17ba38b46db8313211223f42d2867d094a21e20a0c01b0302373400d8141150e060422f8c2d01b62bb44b386cf12c905061bb801b03022a1c06d8aed08520504716801b08be30b44b28cc512cd0506296867d0cf63ab42528a67116e281c0a080bd04712a1e00d81811b9a2a82533c229140f16ec2c381408a5b0c4445e418180360ddc0c08a670a5a281c853850312561b3c4944a07924e14b60c0801b06ee299c057803d140e429c563852d062636dc7874a07807a02bc5038a87158f38b41578b36950f411c01e8e4d1e1e1b8c0d087450b96228a533c18100360ddc54385151166429c38688c08a2b429c2818a67125224ac13f8da31c5a14543264a8783022a1c493801b06ee22f4296831b113e056c726827117d52a1e4938181140f1c344b348fd895a3b72429cbe91829213613f8a86830323f40c0801b06ee429c42e47c7862214b633d867d1d5a167c25283c08303006c1bb8181140e301c00d850310c2215442f854b04fe215c42988050b92270c2c585fd18421f1a0c0c52d1542140c47e81808a2b2b4c1888514830321840c0884c916f222c84485b70b4a19f425288b68a5b006c1bb8c070a5a212a1bbc377158e3752576c45f136e393a572c657083e3e42565cfd511b12b1e1cb8ac694af295c3a24ac786ee29b4550ca0700352a1e7938a578dc61c246df437794ae361c1bb4a5786ee295c66f4a6782b61d3c7264a5b85ee29660c481d294af0ddc3488cea947f00f410046cf8b9209fc1a78a8d1d2d08766ff848904de05545f982830d8a1c4413c8ef90f061fa43fa86cf146608741588d8e947b00643f249cf90061fec4e38a0110e3195c6ff834f20f60d443378ef705060554794482d822e21c43fd4793825e0a8a3b7c59520551a4613f86570f4e0d3a1bbc01b0ede20b4404887310ee221c44188810cae273c435887f1b9a21d41bb87fb022d0dde514849b015e1a441bb8792939f220c2e486570036273c33687e914a236a4716887f1b9a102443a88690a7a412a416c76f147a25cc4b7865710591e4e5008ef70f2528f63b78a3d072e25e251ec76f003628fc4b58dcd0e1a24ba416c5cb0f4f280c513476f905a1dbc43590e3110d075615781d48edf28f4416801b14ae2194420891f128e23144bc897308c619442b3892f18421e9c3b74a57905a295c41a893d123237bc45f4a57905a28fc41c893f123637bc4604a3f8b92296251ec87f12d620b445e8831122e24e46f74a3b8cae288613f8da0905b006c503882d11fa211a416c8fd1059213e66284091c5920b6432886110be09fc29f8cc50b92213c4168e60940f193c502c46310b9275e0eb820c939f220c32b887f0b2a21a42048e2d16f2289a4cecbbd128a24de256867887bf01242b884111cda0f7c1c383bd04ad1a1e02181028c3f27d4343861e926717246f58116922b25c46e68928920f118c5444901803624046038aca9203006c603896891fb301c00d48fb822e34d454f437582be0dd247cc67d0cf612945de405d8a8218fc3eb89f5020e0e2c02e86878d0e149a02ec4c9098e150431f87d714a21f644e287e3138e1a2c7ce85cf11f2017416a48f9835a1eaa02ec41f013601f43d5896b00ba2d7c0af8375113d23b620f906291cb18fc465c7d910e3280451347a183ba36e2298c4890cdd14b6296885f1b7214c4326452d9036006c327845f10aa0e2c28e864d0a7217bc2ba852d05da030465887810eb61dba296c5c9071614740e0871b0a5a03043d082eb0ffa09746d481e5109e0c44745482d88121654424481b90c22056536885c8edf0e2c550476d8b2a3b8a38dc38b19623a1429641b3837206ca1ccc399090706d47c94399873221a200dc01b1c01014e5438ede80371a141a5842900a6006a204c30f14b50e660d887a280a71a141a5842900a60e621f4cdcf1f290e7651e8ba68037006c6e94399803602341cc41ff8b822d5a04ac56512d1014e32b8a04803702340ff83e9012a10240be801b168a3afc4f1889d12b6) (ReplayFast.packedGroup 6 0x62404b857f021a074c37f87010e221a843c19121043e015424e80b3025106a61cc81410bde04c44c2834f06a20754461831b03510e660a080190732237a00fc01f0e8a293432183e8891300642f787a087d3007c3a189a50032050446f8a090282006446f85ef0262230c18881a9073330bc6ce401f803217bc00f80b5069e0d440ea839910061ff45198a4d13921e821ccc0b501a617d434586231a7d034e05a801901a62ee43f18a331392339a0eac15104de0a0c05a80190282237c41e891d1286272438f872714a228340ea85f509121a2a0eaca5103aa367200fc0190bde04c40a0834f04c609fc13c88490352151c3fe8a4d0c820e641f4801e8a8f17bc09882791092151c2dc83e9003e2ee43eb81d511fd16e641388aa8a8f17bc098827904fe098c1ccc86b10d223b443f41d593de17242dc41a9910a43744614019835217bc00c81d50e821d145288a4d0c8638b46d4890083ab06a41cc85ef00320d2c1a7826304f2075440085390a76151c37e85f7036e0854281804919b920065dc87d70fc629445198801016a0b145058623022e3412400cbb90fae294413c85ef026220045a288ad0cc63f0c8034801911e36a468441d58bde04c400c834f04f20e640a08e2d114a2d1446181d51b390e662f7801910020e641a78745149a34321ccc5ef026209fc1cc886f0e3e26943318a510fb21a2c2fa8640873317bc13f827910de21a41cc8d1320290e661cc8aac9003050444285ef003238b43318a21120206a60d4814110c617bc0988bb91c0e20120b5c1a702d508be32e822e8b03112440043ed8b1e16020f6c02103d90f9e1f683e691e3112422047bf8c6e1efa476c3131205231e31a8c288e3718dc38d48b78c62292a23bc63108ed225e224911c8b0319942c048938c6644620d5c0050355222631d8dec8fdb11243f6487988923942438c63711d900960128a7e826b011c09a4241861e090242bc44918ed1f5622487d48fa711243e9482b889232a2406c1eb11e11ed61ca900c8b5f16bc79b45178b4e3f8a159d025136d007e29d88fe8033006409881410696007c0d4880d0a760acc05a8517118e151c29d853904c63e0c2fb882b000d1bf629c898918fe42ea2fbc2631f0e31fc44a451784f2231a159c1eb0c861f8c4e3834f04f2215c47f41a982822d54431401f8282007c2a48b68803f1e4c442401982620acc00f814100360d2c40686410fae1f8c3ec87e10ef629444e38a33138a1d741f5834f04f221c405a82c50c46045c34585f70f6a0c4c88a8a33016a0b1415886250596271c1a88151069e09bc141827903d6017c89086fd0352003428b80191125145e48b89651112145c1d389268f6b1ed47c3487183d6212442b88b690930c446cb480d9092437446180b5101a21c2424c3110626230c45280b5101b260c23ac7410e8629444d282c50c4621e200fc131101a050442484750c821f5c3f187d914a2271c519870f138a0fac1a78351003e09fc137887310d2448442b9015016a2224162887f0c4a224e55484810861215e1cc8ad288eb1a1444288a504fe0d3c3a18745134a293423a88c3016a0b144b48a8d0a06407a424c14104f221241a78745149a19045218ad2901b0504188831310922294434888b112e224c40689309093050413c834f0e8a29343208885118602d459c42b385662016423814110c619043f189c710ae201416c834f06a209e4141826f02a221243538933168a212a159c1411c2a218a052c0a500470acc162401f803e008c404827f0a920802499c701016a19043eb87e314660b1415881d114962d4a498c549184231e247ecaf50f5522267fa8a3d05891e4e29f8d9c89131884244469199f60b7a244c07d1da504c62448131028211044be45eb82b602ac06f4131891225e409885eb1189187e3eb87e313de271c5198fb706a227243c989ca8bd705044be8d8901a7172429d86410fae1f8c5288a330d16188c06945b988ee1a2c348868e826304c4244897910ca05044be8b4d0fae36242dc8a510d1e1a2c4fa897d0a76187c444838b038224bc2f5896a8d23188c22382de8b73210c2e48bc512e512260a0869112ee246c49f8839026207ac32187d91402342c244849b0cae190c3eb87e314a2271c642868b069e0d44264824b0b72268a465c28700d921e608b8d9c8f431e843204871914a20ac56247a1995626323b7c2790edd1a4632b81410d0a289c3f487f50fde29444e38a4d022e1a2c1a785f50c82362c81045f19a5e3292098c13112f2221c0a08e1712f904c63d08131123624fc44188391bdd04c60a08691101221cc43b88851642195c5d78d0b1bfe12242f8834f06a23be42fc90eb026117c63a0874514a2293434585f10c811e863d08d890f4233843d0869116cd213e7088ca8905b2aac2cc47a18f42050441688871082247c4a3897d12f2231429f827f1e8a17243eb87e30fbe29444e387671b5218042fe88f7079210244538ec70b1e05440af8dfb1da629dc2638d9e905b1e840a08657105a220c4bb88cb1e8920b62e48141105a2214435853b2096190443487d7081229446d4886e905b172432b81410a7e412c41686411b4e1f5a416c8c3109e22923d0c96b12ce195c510887e8d9f0ab461d8e4b1e5505562da89c2828305047828154840b15a40dc8fb282ab0504102896502aa)) (q (ReplayFast.packedGroup 6 0x5a42608ebb12a11e5643d87c712a2056c13f8c688edb0c4439fc2d11f4229f46dc46ff8dfe11243188ace8e2311542558fcb0c951bfe0a0887b1172411c44d86fd82b61b9e05489d28d97330444e4285a1ae0a122fac27f02b60d5c3a286e312b202a47b9454790fa149e22a90808a23067c35481ec88e32ebc68583d108e243321dcc5c90d9507b62cb85910ed1045e08b808112d2045e1ba811703da12244b08c1309821a1485083b91e7d07b608b84890a4e14440f689548a4f045c4438117091224bc288895508aa29c44bc8c130a9609fc1c5847721c914463428399a142050208bc4891e0a045a1cbcfa114ea001a08bc11709120dd41cc85470a060e5a1ccc39921f621f21ccc5030d0a428c2888925007a056c77980c105d60bb412e9036872f1a145798511034b249446b8fd512b504c62bd8526822f12241cb81ed072e1224098850308aa29c41ba8117110624ac49f891b107200f40d2411786ea045c440893d123220d41cc42e38a7a14fc43a4131872e12240f68130840303342fa41178cae045a0f6c455151104c61cb848906ea07b471682010cae0b8c36e888316ca045e098811685c7140c36e82e311b625bc15a827f1af10b8e66282e28dbb115453842e385c62372100d0a5091107b61cb848906ea07b422a8a71040117d64f7877b0be9080628186570d0a238c100888311021724098868a84030804495896f1faa2372369c1cb1cd5080632b8a211c8107b61cb848908aa29c40f6886b1182140c32b8a21117d07b61ba845514e2194454584090a7208040f681c105da0304369892b114600f40ad8aab04e2306c3a281990dc63c8416a46d38cae28843b788a084031b4c44141ed88120dd4100803d122a24ac0f688948403102410088a302b609c44ed420184fe080438486dc8da7220443482790ed91b2687d894a872f12241cb83748bef3c347f2809f1a9d06960ad80a91e1e319c07281a50bed0e5e7828a6d072e21ec1cb865712a2288449a41d583aa22e21cdc15b01520e6a2fbc6e30fca1d148a045d582b602a45ad8350891325ac2ea84888beb3cbc61d45d586ea18cc746851112b116e627187950749151e3428af310fa14462608f388913111c3428475850a35c48514447850a18c46708431803225321f4c68521b6006486a43b78ae20a3c5ba41df83be0b9a1bac375002e02021ccc657089230843fa8803175e19bc78e868b07a215ec3b287b1136a1d146e1882c86eb005c4b441af8a0a252201dced1088a2d1c75a89bc806b00d401d40978fce33fa00bc1af13fa06bc04b8016850b05044a6409788921a141a58374802f005c04b88b8835f005c1428847035e0e6219bc4770e810a1642581af050a2194224814110b221746ec885d14e221841db885b15aa11240a0885904fe17246c68eb9066d0ede224814110b212ac6cc864a850b06bc42e850310ba29c41428860866f3fcc42a42859476217a0d7c84b0892050442c885d035e08de5368860835f115442d828515a901ce33e84af094e3c1c1e04017866e025c11b833713fa025c19b801711aa1a141a5863506e9005e04b86850696005c19b83b712a622140d7845720da01ca1dbc097066e005c4fe8685069621ec75f894f0c620234483894c87332a2442e4375980e0232142c4591f82215200bc33703d61a141a582850c66005a142c337012e0a146038953017243fa142c337050a025c4b4846306ea02e44b28dd115050dd67f3894e866f2d4c142c0970d0a0d2c3188ab3011a301c11bc95301720cdc16a41ef8f5a141c4a641ed84e214fc3b641a98a82249a04bc633012d034e0d4874106ea0d441a7815104ce1aac02f87b90e0607b440187350e7a034a0f6c68b0baa15fc5d4841f0da506a615a89ef0e6e294465a8ba90d1609442bf80d30baa1c143dc4127824e0ad432b8019050a289c0a8815f0fd21fd44f7873714a2271c65a8ba90d160d3c1248d84824f195c142849f144e05440af87e90fde27bc52882370d6a1a2c7ce85cf0351004e32b8019050a127c513815102be1fa43fa87ef14a2271c37986b50d160d3c12586c900be1b1437387b70baa0edc20f8a2b057233ec08780b30862004c09341a98d8a107c0f681ef0e7d025e0a08182803300640ad8dd7035200640558097073211240a08475182a00621ccc8c3028218c475f88be835300640ad8097035223c46fe886a8353025c34281a90e8626940ea8019012e02ac4618885058a25a43118503144225c20c4c3130311075686b81408353006404b815b0bde06a40a08449202a0d5a0d4c5cb110906260ad85cb1b8e0d5a04bc0970c52110400c41318fee305205ecfe10bd5025e00c80970262221406d8429017a4402098c1310c52025c83841319c2e04c404b8d8a8263025c4b880190a7e09fc0ad80ab06aa2fb45278741088e11da04bc6330281006600c868515e600643428fe72145015686783ac803f188c16f401980aa2ba400f835120f638b404b801900aa04c43eb8b4c826327bc39b8a5100420fac89087011b52034e15a866314b632d204bce1900a9006602a801f003217bc098848911921f5c3f1866314a2271c345834f04fe09e42fa886d111a034c4ec4055803e00640a088df1c5a20f448e8943056a198c1cc81a90e821d0c4f7873714a21bb465a876105ee0be42888da90d16) (ReplayFast.packedGroup 6 0x12e66d8ac48077012c01d8080809725a401dc04b1d7e00ec0258efb03aa1a148518141170a15ac03f404b80a633ac02985030076012c785896706ea0cdc0b480530a3a00ec1ca827f17261d043a4877b14a21e5c1f5891709823bd416383c7071a197c08b433780a60cdc64f4053866e00ec0258f0b06ea036c1c9805307d221f44408e1f11050fa64ac896706ea09fc5c9874114a22edc4b241178cc21d4a039c4c1022d014e22c83fe80970dd40258073066e0754342848900fe0fa4579814111aa1304824827f04e2014c32343e982d201cc06d82d105a6026c6dc8399085e06340f28d7107d2191c0a0827f1052244c5c98bed09821d043a480cb14a21e5c4c885cc866f012c0ea8e83066d10c606d80ba87ff159c1c08de6873336e4035825d01ae0baa0eac03b03aa15cc32641d58076075422c8aa30076075422c864b07fe00ec21883990ada21fc1ba8169098a0c4c6db84470dce228a1ffc8bd0076075422c8399088a0dd4188831b0ca238b42b6855b07fe10d43f2895a83ab11142ea807f8d0a0d2c86b807f03a91756222848906ea0e6418884c58fca38b2244c6850f6d01ce039887a873300ec0258573098a2c7c1cc4431888a2562025c431091213144bc8399007611642b3837501b6012a262c4c5091200ec2c3c4591545012e02585030725012e1c08b990762104c025454b8e821d0c4f78a01166630ea262c44506ea131436445278dc6383228acf6b015234c21ccc68507322552262c6850282437c8654431807610c4247c5670c9910c601d843108eb1164327444784fe2cd2222c03b086f117c3274435998a371c6d1439d84520c7a0eac68503a90cde01d8dcd0076312c223428591f225da075c663021213145d382f8807703ac01d8080822f03347628c3b073a2c62075c96900770a1401d811706ea03ac21b84351c5a278c19b43b98736235a19bc3370a06056c1a890ed07721d0221ac5690a0619444f184350d961114495895d12de28441c587410ef6294477a444593061d043a48a510f2e0ee40b484c1176e3b7c49443b9924a0ee44ad4435891e10d488d4437807603ac2b48e9b050903ae01d843713c63afc0754437850a149c08b43d786222a048204305815229e2142c03b1e0a00ec4f1894d003205043188ebf12dd06963cf8ad28313161c18240738032050444186311ae22202029cad7113500ee08b83750076014c7168663031218cc0a0887b00e61b7443e816909821dfc7964073831218cc0a0887b110601cc22a8a8b110226f46d185b51b8d0626342834b034a435c0a0818907ae0a142d38dd90cf10a1614283378fca2572142c6631b8633143a08a51058e329a0c4c1a5214e1c4434290d7028206220d2ca6d034a0a141ff8337086d0ffe876895c866f06943fb42858f2a1db20d2d0a70a2a3a340c4c6470a0633144a7405380a618cc0a0887b031201cc5a084af094e07f2039c68500e50626319814110f621d4741845509562a2c5a0888111060e2c1718337031101ce2818ffc80a7014c37f80731166411c0d2407380e600f41428b410902056c1a887450e921b8c3cb80e50152291c45d4285850a23042ea81a111460c4c834428580e617d40ad827f007a0d543a286e318a901ce22a84ab137a411c5458b4100e622cc0d2c6fd112901ce2c5866900e6230437e906a80e7152c13f834f0e8a1d1c38487671d0217f42e49073117d014e06d831114de014c039892b124a130439f827f2092233a039ca6f00a6036c39f8503034a0ffc3d08fd512dd014e74185150cfa3ab433d84a50b4623a201dc11706ea01cc71689270d0a014c86b8141007621ec3fe84d70a8d00ee01d815b050a0d421ebc68500fe22e201dc03d00761a1402990d7028225340ad8663088a0d4201dc03b12ce0f5c43e8401098229a21ebcdc3050b1d045288daa80771a1402990d70282198c142886b10f6220c22a84ab07ae053427d84bb0d1a200c4e38a331306282c434809b00750f5e22a8d770f3a026c01d8db6850b1a1402990d7007a0a144b384ab08aa198c13f83d7029a13ec25d8e0f0d190a16342828480a711d40298e8d21da249221bc27f1d1a24947618dac80a711d43dc8053086e1ff643e87e582d2376a21bc03d02b610dc8768ef3019a235a21bc15b0c9a14e43f28271086e43b444e44378c9e0c6c5ac843705a5014e3dc87fd110621f42608dad02d2014a3fec7b90fef00f4331815b0fee0d5463487410e8a294437187091caa033480247f7a1da404a3f2ca5706a91ee62938474888b12ac22a87410e8a2944371868d01ca12ec04d84f7088a10341c243d7895611541aa87410e8a2944371868d01ca12ec04d84fb09ee11141eb808b07dd11d623a876c8f6f432c0a0894a8f2b0fa4323814110f61e544a5476d8d0a43640a089228c8f0fa40a0895088eb1a1423a83e9028221ec4a89001007a09fc6bd884d11a90d4e0548c3480e71db40398353117a1edc2a384c10152386c3238eda8f6f1ee456b87b68f730c4c3dbcbb10ba90d4e3b680730a4e249c4b3835310fd17d63ca88ba86a709fc0ad83550e921e5c2fa8fc5117501ce3b6831100e60c443b68ead0cf619f42538a070b4a0d4a3d0c6851ffa06943cac16909823aea3b6c685050a036c342876d15e6050443d88d512463f54066803d129e1e54234894b19c6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a54302846b01060aea0bdc48906960acc033817b03e238cc71884a50f1507c624484cd0f16167c3f284e90cf104d611882d7108625e4062815b0c5a0acc03184150b5204d4679896a826b056c062823105ae25e431688430566018c2d48415015625cc1c9849b03e20f0c65c8c230ef214e42a185410de6185c443892f02521a4c023813500a21464278808e878702ac16b841502b618b403185a903e20f0c20f84810916127428c86930b5e185c1a685390e95146620a862d0852036c34a8e3109ee1814041846b075e0dc456d89c50fb219142a188870a3225aa2d7c06f0c5a247c4a38841099a1b9c4a485af019615e47ed88a683e3105416b862d0156056c21480db173e185429c85c10d26191461187d70fc612044fa89c70d6e13dc1a680e508d615c40f888868b53210c131828f069a221c3a286fd15a1126e316841f0156056c24d43c38b5225aa16bc15b18ba186c3d04231818a25dc11882d7099a2f0c1e142d7818a02ac0ad8bbd133a0b5c33c85db082a120430a82630c8f0d341e9cd170e850f0e1c9883f0852036c25290c7099a1bec33c8e310d2a330c3028607010613dc23582bb97060eba118c15b12fa127c055897719721de44e3834d04c6107c41f80c50462177434b8339198638b420a865d0c2a162c622423182b625f424f80ab12ee32e43bc86f302521adc0728009138e0d3403b841f0ee2247441e80c521820f0c3238e2d0cba311411883d30575191e731833921910f0e860815b12fa127c0558cb90ef21bcc09486b701ca00244e3834d00ee107c3b8891d107a0f0c3238e2d0cba311411882bb868e0aec352464792fa107c51780c116de03160ad87a7018a277c0afc0ab11be1d4c087c0cd0c7602f42f582b50db638b44e283111d5103160ad80c518ba186c31787a111c103160ad88df128624744be849f06a21e843a087430c46186c32c865b0cba27bc3768a0105be191c0af80c9018a1ba408747a782b6277c3d347e58bb6167c5e986150a72098c50a47cd8a1213341e0478982b61e223dcc6450fae27d44cc47a789ae237c3d382850ea60c44066863b1c5a0ad405e47a791be1e9c4be47b7869a2fa472647a7883e033451747a18f4e0d423cfc3390be918ce19c86328f3b0ab415788c88bff17fc3cac5c11d791e3615a816918e11e265c08350820b108c082859f12cd1e062c283c08d7f18ec100434382760d0a178cd8f0d7e0bc23bfce2d06721a6466b82f085af20fc159ccc305ad076e15981e30ade17746668b3b1dde26c40ed8b971e8e0d0a3b9c8891175132e6fb878909950e7e057871f0e4e1dec4fa8bf1141a21c40728adb084200e41cf84cb1e9e1e323b6c743134a1d043bd837711663cac45f47539186222446f473f917e222446d47198ada19321efc64d0c9e15b42344399873207921e3c1eb0566078c46d838b20de12ec2668ed90f020f7c37c875b11a623642ce83c68e2b0ce4174471184f216541a787410e8627bc5008f2318751bfe2b487aa8dfb15342a1892f12e625ac85485dd1796145a373c41509761334349844d0ef61f5c3228539098a183a099c13305bd1b764be8b2712bd1b2e5a88db88d930abc63d4651818217aa323c15b01560492319c6991cde2dba020c07704e2010230fc5ad07810a16142895e8a631934327857308d10bc629882f08beb1a5c33e87730bab3ab433d8583078116262c4825b0bd1173606d8fa68ad742b44b445319ce640d2262c51712d5126e34c84bb0e323a22244c5ad126d111e34c84bb14a911164af8dfd10f910d65ca8dae83e307c4294442f801201021ffd1151b66372a1f5cf0511790fa605787cd1d3a27221efc7810df21d6c46c85a9078f158472e437591ba278c43642d78d321a5c268893a843311f454241ff813632e20eac49b0b2e19d20afc49b1e31054e32d85308283054c01d4127857608645d4401b835a0b5a00cc0130032380c093801b0025049e0a0884313d6004a08bc50d0781006e853801a81a7195c3fa8803175e07fc34540b7814602dc0d382ca8147028c351405d8ae2045a009c94d0032259c02e88d90036034c44f8013028225ac765815f1179004e00c89671272245c418885d002625ac76588bd0076308440180190c52187c5048641136a42cc3a281d4802700ec31487ff024e004a069c05d11b200ec0698cf51179034e00d803b10ba017446c837510fe05044b5801912ce24e441886850f8e23bc069851d078e0f7c6018926878f0ad4331803b0c52284a1bacb9b0075034e01d80190c52198c15a80d282bf02d44e4871f136a27bc528874502bd092e05a8d3e82bf00ec1f580210c520d3c1a8815f02a227c44d041419c8e00ea074cbcf0075017601d8629028200641ba86430fc628cc4e387d714a224e448b883100ba22f405a8e93058a0d3c1a8862302be0544345824b22423fbc4d0405d8d0a00ec314801b0282217400c896706ea21fc32187e3138e19a41a7826301d225941ef805d124d03a68988c9d01d2266a1bac03b0c52190c3f18939122e20c44e38c21155622f419bc89f16be1eaa0eac34f04e21044230834f06a2098c0a68b7d09fe129425d868f0b821c5430a41418076391c4b5408d816a351200dc03b0c521a141a5808d0036216208bc049169502060c68db880ff02ec768405384fe09e44428b451149) (ReplayFast.packedGroup 6 0x14c46a8b410ad223743258e9b04f2116446b8b93119e05a43a384010ece17fa0c6cebd0902170433c858b14c1060645988bf07161afa0bdc3511c5a35843a0415f92aa25847148e9a82ab27cc46c414191aa235c74d856911b104d625d85c11dc1043e45c88bb1182115432a40c589a6175434a40538282014c4b680530282388205eca030ce9014e029815b0852036c05e810f026a031429886331c5a0554533901511e9055645d901305e1031605e80530852036c062864f1e6a1932062c053021e02f421480db1f4e14c41a080c4826b036c2148053017a0f7a087c0bd0156056c087815509260d443a1874515fe1b8c74388aa821f02f4055815b02f6043c249813482ab1dcc46b411d82b623843a78e86821f235c0878960817b014c06d80bd02aa047475f8dd10c6638b42818232823b055405e815b01b6063415382c102be18cc7168967030209fc1a6811d0e85060620f80ab02b6202443b887310d6421c0c082bb0d91057e0f882a7031a014c0af81c515490b06153818d083e055405e80530156056c1a580db1b9a057c3198e2d05ae0b0449588b304fe0bc64ea8d4c858302ac0ad870d05810b5e43586c909023fea160c8c111060abc83f415f8156056c0af82c102f624ba160c70d1c9a25e436d89c503b50a9e0c6841f02aa02f402984d70156056c06d8f05170a18cc71682a712222084490892b1166423c3648d4d05770abc245849d0e3e1c9c4da834717e21d1433285eb069a1e0c065828304de1b12153c0ab02b6050445e84491a9a0ffc38f8727136a259449c877b17e21d14438834d1bee0e7a0c6c155017a014c06d89e3189606343198e2d0467249c43f8e4d0db604764d2811c831b014c6258155017a429c029856110f2278c20f80ab031a08cc459892f145e076c060877914660bc2119c5ef02b6393401e86d90db61b7c37189f5138a1be43a2834d04e2076c4b9906b1cb9076e0558f70831b107c4358887093e2bfc364877d0efd0556029864f0c9a117c0aa8551124e014c0aa8ebf1ae219342a889670e1a21fa0aac0bd00a6193429c864f08be10a406d815503e207147d38341031a031606b80c4831b3c145a28967124e02ac0ad834b1f0a420c4b2834d17de0e2c5fb874082ab014c05e842901b6278c0628fa91f4d031617582ed067e07940c68b1c817b02f40628cab0a0607da062c053017a10dc0ed80c520de02ac0ad83ff0e7e135c0a08233119a22ac46788dd11b205544468279069a1d043a187450ef626944e286e310e21b9421084ca8467056c3b6888903ee0d34460815504f2222a05ec0c5017a140c46c810f8156043a05ec1db018a014c83782331b9a02f446c4233818a076c837815b046602f4467886d11ba09fc3db40bd883e02ac0ad80cd017a3a2471684bb06221a5434c8e950cf508ce02980c520de3c1446c80bd1c5a08c6188902d02ca19ea0edc0c500a6076c85388d903ef222445e41db8696076c8378489189617bc3e38e2d017a0dd4467803d078e38cc46990c711b102f615a80cd01790316062805283e3056c055817a82bf05ec44340c58156056c326817b0389020e2098bfc80a7056c0418053018a0d4462e874503e218ac31786e3088a256c0fb88d6818b020c029815f018a30543a281f10dc620bc2f580c1046608c459d85dd1986327443e8e4d124a155c2098c4d0c1d08ce0418c1500a607c464f8232818b056c062895c8463057c0558c150e861d140f889c5149a256c31586450a72150c43e8959168208c424081b915fe22ea119c08300a6057c0558c150e861d144d289c5149a07c484f895b11ae19141bb85390a8622ec43e895903722574118cb410b4e146c2408c0a83e31d145268743138a10d20afc2d702b62584062c35104663172029c34b01b6020c0be80ab02b610a441f895f092603140af81f10bde0d443a187450e8e1d243768aff0dc61d9c3cb8129118617ac0728a5509ca01440298447018200bc25d83f719861a547d5808f0b82327444282a706361e4c51b41f19b16020c4af84930156056c323808312ee0314160897703e2107c0af8083018a257c249883f01b602ac33d82311c661a6419c8cc31c5a1b24461831b114a09c44428a7513d2143a118c47909a60d040a382ea83e3020c65180c482bf020c0af80c592be02ac36e87431c35020e0ad89df1b16031404181f10156056c20f8231067238b415d84810d92230c029864685770314118833f010607c42f7867905760f0c6dd8694878713342c2894485770314041856b03e108c62e680c483e3056c0f88e0905ae0d4462e88870e8a18ac371897303ef194464e41f18156056c4be817b893e04d61e98350810703141188135010607c40bd82bb094a14240fb42bb81060314118813503e205ec1e1833911e618b420f82d70156056c33e867905761a542c1842306362cfc11e823b118235341578c67134a00bc3ec86450a723d5c81144238a0616ea15dc62d09761334744861d084603044518c9d05750f0e37d85e303ed05ee09a808302f50aee4419023056709c450a41f1815605ec0f886790902129461181f70a0a26220f8c1f10d321a5419f8dba83e31334082417ba15a259a041c1350912020c2ee87cd0d29020e0628135091208c40ad842901b643041c9817b082a1f941e084a5218e133433c84f713f6)) (q (ReplayFast.packedGroup 6 0xbdc127868a83e30eec1df85ba83c70eec1df85bc839b113422580d1004906de24c8962836b1d0c3a28a01149a31cc32140ff9ea603fa0c6c029130105f679e889e82ab19bc09ac65d11dd047632e87d70fc61f6439b89c714020bdc096834f0cda091c11689a0818b02e422b8102817b18b44f340ad832e0864183408f84ce0d3a03bc01f02b6277a00fc07710fe01dc00f803900a621ec2da90af1e6607f203bc1830072007c1a580db05e208e405680bd1e0a3afc7468efb02fa056c0628e2d055e2564054808f09020b146338dc10e4e01dc13786f10f2e04a4724859b182e10ba047c5ef0cfa19e42db823b047a08fc20b8c67005e082c047802b03b2330c6dd8696818b0c4c3cf40bd830600e400f82f1015a0f1405e83b90f3a364205ec455137a10dc2da9080815b0bc41f581b50636193c54082ce80732af406280db023a02f401c8a750f86007c1148e2d0306036c53a813502d2055448b8a11015a149c3a241559df606dc2b48b0d1f6504d60c18e8d0f9500e601c80bd818a060c05e845502b6047409a88e111ae02a424c8b30826b0e6c08e40bd823a060c062801f0caa04d40c680bd077202a40aa40bd815202f20c6c4370c9615a45414155a01e236205ec15b036e15a428183930772055480788e111ba233c24c80bc82ab0e0468f851b0756011c7cd4135823a0afc218411d81b60e5c0628183003e047409a8e2d02aa3a340c6415581362b0209ac183018a007c6e788ab118a078c45d84990a96386a08ec183018a047409a81550306007c1148dcf06760cf44558811116a22c4409806d00de073445d81e39d3615a445e41cd819a18ec0b48bed01be1b6436d86df13de1dec1008a010ece30ec4c9899505b6188c15b84bd049226843538bf30e0219ac0e984d90a4214942fd411d9d1a04744b04135830604d40aac1551c59069624c8c1682ab056c7828154831b22ac3c688ba8303141445e41358306031400f8dcf115604d445d8e870dc60aea09ac8ab1d36115421b8f1f0a7222cc09a88be815b0abc32e83510e821d0c39b89a505ee0be450589cd030e024c056869c82f702a44e4415f9ede232c106412b98ea280c70d40bd982e3fe43c8401f803e02f440580db0d95043e0ca8db8817b060c062801f1e0a3a3477d864d0a72043c44f815b04f2256484e87470ece02f4493410f81b629d44f18ac8818b014c297818280832cac5078a0a80732dbc19c8bfb1959007e029804110f621b4434815b003e221c01c827902be0314160886a818b0c44741867d0bea129c19e80c4807321b40669091110a056c029887b11063c2c43a838f03c622041c586bf0db2037c071809b014e027401c810f02560a9c43f412b80a621ec442845510fa056c7858875019a0e2c35f86d901be02a443580e30072027405385391cd60f5c0e781cd1c5a323471a810909861b1c399410f91063c2c43a864b14e23b4429c85471cd6135c0e781cd191a04ac26184d31d4a3b8205ec4011a2a3af200fc04110d2056c43680bd0b2a007a05ec88510da014c43d88831e1621d41c781e311020e2c35f8741017a115470d887c817b378c4414041817a0104087815b034a05ec0c0888d11b214147fb81f08303056c0c082c1111506060ad827903021164118909d05ae1d2445987970802063460b41818c9615cc0c0423182b6115416088ba830309e40ad8f1f0582060473a417b9d7e193474682851df641bc29c817b111a233c46d88d704f20e2c200879514f506960ad8053069623547c4815f034a08c2178c05308dd0a161eb864e82bf313c716410f817a01040af8053021e235446e856f0caa0a9c46c410f850a043c17882d711790bc62b4864b054e230416bc0a9055a1b8474342a7a15e169c5a08f331ecd043e029810e850b056c0298231858222e20afc37513c63afc3268f0520fa419c29c8573046224ac71680cd07160ad461d87310e661d6c3b58e2a808302f445288df0082057c4af909d0e8a1b8c142820511850a160af895f213a1d14371827902b6237c7438c4f013638b418886d482bf09e4029895302be25a4255867d137a28e444c82ff0df5057e46f8d7b1c5901060ad88df00820b04461414181520334760404180a6254c4bb82d70282135c46f894301b6057c18882851c5a0a9c1ca804085af3c1c8554041819a18ec0ad8d7b056a099c16f873317e23a1c07180a70082130c08486c6854f0a9c25784a720f22ef45e985db11a10a1684b8b4082bf135c46f80db0a7215642b88971125a11b4066838b1afa39ac0e681cf09ae014c4a9891d128620f435f86d91d0e026c053809d1da21a8c5de86a70cf204ac83c84d31c6505060ad88df050a03340a08e2d06220c1446141418c76056c15a8a72817b060c11c8141017a229c470909d0e8a1b8c0af88c5040b02a4743415fa13a1d1437188e112d606e47768e86817b126405e888d093202f416b8499017a014c44d81690696036c77d889514c6305c7cf878f0f3627d44e3889f1726081428185f90be607042948f86817b165405e909c8283014c0af80530282014c388889b1d1a227200fc0cd003d0b5e1cd888a8473060c11c89e31c05043e1cd810e8583033418241358d2e04d434c42bb8e8a386a00fc3510e821d0c4f78a011ffe007c33642a788da39fa119c7650cb63c5a0f8c6790b16) (ReplayFast.packedGroup 6 0x20cc19381b305a901de222862f0c861f8c4e3802b004e00a418d880f069e0d445558263029a202c10582cd01f100360068843001619ec33e8ead094a136a006c005001a2a6c00584450c5e190c03a88230fb228043f189c7103e209400e8305144e127c65981530cea19641b988330b322a5c193880a80eb014c403802d004e207c412801d08c20c1424f883b196610446b1400d802a1f644e2800c802b2dec222400d802a201c0058177004e00a407c809b083e10b47b8800c802b107c222862f0c8602ac3ec89c503b610b4006cea71085002e002800b0f5a111431786430fc628cc0068a091025003600287cb088a18bc32187d9138a002c3d6849303fe00143e584450c5e190c3ec8a0100ea0c0c169400b888a003440982ad1a7e18bc32187e314660b0c00a8199013601e442180770fc21e5c3eb89f5031a002c22d8823000a1f2c0158027103e209400e8029112e027c4078a1b033e202c41986a901f2082c108814d054214e42a9898f107642fc4c8838b1b4a1da204fc3190cfa3ab426c4079888a003440982ad1a7e18bc32187e314660b0c00a819900ee1f6450087d713ea0634005845b104600143e5802b09323c7444b8675013e2adc03c819d030a202c05e883305262f8c41b4079888a18bc32187e314660ab41618d3f002a1f645008f1d112e126433a809f0fae27d440f801d00f21a7204fc81f104a00742884079813e12f203bc0050f96111400688130c5e190c3eb877b13de2a6c4ca87e31466271c156881f104a007469f82a3058501d600284890f950036222862f001a00143e5913f1535003600580b9031a116c41180050f961114317802b004e00a407c807506060d743f78a4d0c7e14e4663800d041d01d6619800a801b15340d988328017111431780050f82190c3f186b70f96002c04d8e8680170014222862f0f961f0432187e30d6e0334005815d01c5002e00287cb088a18bc3e086430fae1dec066863d031a11b4006844d0986265c4f787e300e61ea41ca87e10f2e271c61d900b05b60adc15c88130432202c0e7824900ee002c1f8816700ea01e4272881d09021264549884284930e343aa81d2839f11140e784bc8433111440f8825086501de222862f005600142a1853b0f561484405883b05c20ab44098f4900ee2a6a006c4450c5e190c3eb89ef0c4a30ea005c4450c5e190c3ec8a010fc61adc005800d01be2c5c0b48813106620741818e7a80e701cc222418d843211143178005031a1f0432187e30d6e1f2c04d8e870889086626584450c5e00140c687c10c861f843cb87e30d6e271c3eb877b13de1f2c40f8825003a033410c8169132a037c07184e5001601e416d869106aa09243624219800a06343e084450c5e190c3eb89ef103a08648058812843300140c687c1088a18bc32187d914021f2c181821900e62112181c00506120c5c54c8c7510850866030806900ce086454e8005088a18bc32187d914021f2c24d884300d2019c0308c7510320ca4181449b893620ca10cc005031a1f04222862f0c861f8c35b82190f95136e3c585a31065132e00287cb031a1f04222862f0c86132c04d84810fc61adc21f82190f59132e3f186b70fae1dec4f78445019a037c26d8992831b001426587ad0f961114317818d0136124c68c44cb899602e40c644cb888a204c15684cb1a7d136625384130f15132e04d818c897b20dc281883289370c5c33d867d1d5a168c253878a891300145c78a9a88e3202c237cf05106511ae41f8a6d1065111e0548d3e888b3e8440b44378a7640ca21ac30d069a0d8c14f8b0e88631f243f4442f84c217b2211c49f15fd10867fc87d88007198c0014417982e397c606441386323f621ffc791182d06960b181a487d709fc52943df8342334214cc36906c60a6458743d78b2a30f21e9c30d0cf90f1e1918300878b0d8c1b482a5161d020e20980650ae2185c7bc808285fb0abc17e41239daa048a1e1c4490c850c9e047912e860b1f6450087e3138e0c120e3c6430d9a1f62064c41108a62e62018c1591fd90096066862f112203243e780e1006200942278625084e416a012c38d004a1d440e38f24819303240a780de831f126464b418995a60c9c5ec8189031d0ee631789ae875712ac549439f86d20d8c1968af88033014c00c41b5836a386a08cc65d056a1f5c3f187d90e6e271c50082f906a2046433741f3856a18bc4e387350e7a0d3c1a882dd05ee04b4124807b03e63d4452c435382ba0d4a04fc1cb0f7d008e04f80228737188c4d741d58092157c10841a39e7a07540a987648337066c0d189be8733198c10d85c4872f1d8c3b8438f8892451a1bac4991e050d361b4836102e62c3a1a0c56d154d07f6564850712cd062e398875b0f7d024e18c8ad6800707f400a8ba905f21a2c2bf81870126000a048c1fd002a1d8465a8ba90d1602440c2818a860b417c11c42f186362bea08bc43b06fa045a0fdc1a103f50b5e2ee86f6854f15841538a708583151451f42bb96822412142c63500e50a062008c3e84db0a041368a76849f27145008d54848f11e41e0423f8826185a11dc657007618a43eb87e30fb229444e38a01190a1a2c1a78baf0be611c2098c66d0cde0f44098859884733c741a7835102a23be2118d13d007508b61cc8db8843302ac74342018076255c029886683fb))) (q (q (ReplayFast.packedGroup 6 0x135626a850382da027a26dc18d0d2913664d4864082b30394070815915210c060a8835081f3077407c82ed005e36f2129c30d06460c045ed80051f0204de129813689ab11341b0832b0911132e186834c89870e1c1b341fb84ea07ea151c0c10fa907560ee81d4802b005415144bd819a1d8224dc0c701c1123e14c834d02da10721cfc29f19790aae11482aa800b00141cf4435800a10d214cc00505310f1600283c488570014215434d800a0d320afc00502bd0ede00283b6876300141d8437b800a0dea244c0050a650e4e0028392871b00141c64471800a2be2237c0051fd504de002813688db001437a446b800a38fa193c005064d0a3e002828e889b00145dd4445800a377220ec005186d106e00287f8870f00146694089800a022215bc00519850aa60028b96850300145bb418b800a34da07ac0050835027e0028bc080f300145874075800a27aa036c005056d01a6002806c80cf127c33a40618fc61f645198a01139627243ee81a70142028a016c499197d00ae157802983422f7a003c005000d009e2f083310d35007624f80b500160b2439389b51ec9002e311862518890016002800b089a1bfc014400b800a1134005801d0f321164236401d8016001422689fd0055002e002802d0f8201840348067153a00743cc8027089a00143d184450c7612f41c5800b159229b43d5400b888a072c0058005153600ec3d4809f0f9601e4200827f02c6124c75e8c170b823c543c74027800a00b43e0801d0f321e8c03a87ab097a009c55f84450396062c3e94027889a00a4327844d0ac201a403082d3156203d4154401d889a00742328aa7004e159c1c340758502001403a87a28503111400282ad056a2afc1848e2c80eb01840348067153a001404f87cb00ea32ec55f4075813e00143e5807906120c5c18a8e2d0f862adc32e807505022b22039c65d18b100b600280730f321134247846e804f027c226801d00c200b40138653075a15b420e409f889a0014235845f08c61e64015c7c1013e1e8c01587aa88df00143d5446d95461eaa235c64f089b002c41f44338c5200ea217c51d085d020e28e8082885b14742c442d785ae42fa116c51d045907560ea90be881714746dd4405985a42fa0b2c51d02c90fc628e880c832714740c943b1978a42fa1d7cd71217d0eae61390be8727409c85f438d960242fa1bfc51d2005095e28e825686fb3ac485f43559d7e42fa193cbcd217d0c6e28e8cc883c3078485f43058a6a42fa181c5df217d0b6e2f390be859b176485f41dd83ba42fa15cc51d0ae90ade28e87d08493156485f42198aba42fa108c55f217d083e28e857683ff155c85f41e78a3a079a0f2c51d03c907a628e85e8839f14740f441b38a6e42fa0c6c5dd217d05fe28e89e482cf147428741538a1242fa097c51d072503ee28e85ec81f3266c85f40c98a9e42fa062c555217d02f653590be80e701cc405409f801611bc41f40298016193441f401d801620fc2388075001620fc00e8029013e3734419409f801620fc0028a9b017a201c23283bd00d20184016802715fa156c2f483bb013d02f6005883f00d2019c030802d004e014c54e837d08b20eb41ec843a8053001400e8a9b0052208c01e8075107609fc22280cd02b631a2014c00b003a01d441f806700c2009c0148807017a301c0bf8100817b002c1de83bb107e01a423188330a0617a404fc00500162a6c01d8fa50f51007603a801d017a201c419800b107e00a40138b15077a0eec0348a6b013d02f6005883f003a01d41de83bb00d201cc41188330a06373404fc5e91f4901ce419802b888a3f5468e401d80ea20ec005883f003a00ac41b8551106500ae005883f0056201c04f88230ace20ca015c00b107e111441985671faa208a00ec075107601a41de84d5088a00b401580050a6e42fc0398823003a027e422800b107e009c0028029162a3f043e540739066111401688450c6a002c41f8027000a0dfc1d783b1081611943e580730f8101e62a284bc80ef0e2c789889280eb002c235401d9faa1f02006c1a10a863342005c01d088a18bc00688130c861f8c51989c7055a002c034806700c2009c0148d3f1412026c0548a9d100e115c5c64025880a180200ec81d088a003440982ad001634fc04d806900ce01840138029016a02a454e880708ae2b7200ac12f06a10036030806900ce003454e800b003a201c22b80b9004e00a407d84450c5e005432187e3138e2f2200ec0150f12111200ac06100d2019c0068a9d0016207400a83ab1085005640e8445000a009c005806100d2019c0068a9d00ee1f0400a87d713de3d0c033806100d201d440c8005002a1f64500866f0cda01e455b8833004e00ac561880b088a0014005806100d2019c0068a9d00ee1f0406680150fc61adc3eb877b13de207c412801d18d6026c81f802480f311140028027001601840348067001a2a7403b87c1019a00543f186b7005a00ac2ca883b106603247a4882310161f3c01e811f01c501d622282b5002a1f5c4f78005004e002c030806900ce003454e807500ef05dc062407598761f02006c005001a01d440e801506120c5c3ec8a991ef6210a03ac00b088a18bc321800d00a6201c03b884300ea208c3ec8a0102a627143f189c7103e209400e8305144e3dc424f865901362abc33a83730b32) (ReplayFast.packedGroup 6 0x764080808308c6075c562809103b2081c00283b10a32089c1758359042a14e431b81d703820f32172c38b0c6e39f214fca490c7d081e11380910086081c2614107809211840804083876218dc0ec8091000a146414f810700922bbc080845b01060d9c150897b12a2107c2df89790b5e10d446088f306de44a2041c637070e0c8c1ac80831eea25ec4bb88f30a7222a2083c29f03b20244002810705ca0e241c383590086040410a84670ade259a1c4c1d905d50b960ec80911e0a119c1c44107820e089a0ecc22703b20b92113c091000a089c238835905dd041e4fe81d7020d0b9606a82e517ae01a2083cac50a32041c1d8429f8a320ec414f8f0515de0c944b6429f812214641d8829f044e0d9c0e081d7070e0f3c1d3429f8122001414f83590be10f3e29d8637079b18fc3eb88b70f5102460688090874f0ec428c897f1f8224b406d8b8b0b450e260808043070e17c21b7c663055e37a2083c799020e1ea21a1c47909a50c7624f824e844f082c04880430985021e21e8227010e040a16ec4ab0d010b1e1e783c907410ade79e81a70c35068e0ba816f00d1029632187e30fb228cc50080a503450aa6114831c850b1a5434c82b7055209841a1425188a6074e2088500839b0eec20684fd02920fca0d9c46117590586208860e81a30a3424440cf861a19f481d8cfd020900fe425886b115e151c46040358c2201245ba85288043012422d8102800318bc38e8285098218bc4f7877b14a200841b78993058e1a3c5d380d1019e1884330865f0b820b74321844b038209443f083890a4a1d743cb81b307ce14e426e81610bce017c0e686010d761c0c1e683a7006a00fc00081d282c313043178a51058e190c3f087970cc227bc010877b06de1a3c32f899301a22e9c16e82510c42112c29283e702c2138a28fc17706cd10ce3eb8a5113de00ec32b8433205e1a2c11d851f0029178e00286c502e211c41b041c388c6194a0acc1dd1f91038e0e181590bc60274071814f0bf11bee24481028deb112463246ed8152112424f8d328af715ec14a46e988222e9205bc57108220ed2052c0a5016d028e0d380a28dcf12ac33c45dd9bf6177214ac54105291b965268bb88b6716cc36a46e18cae18fc4b181b70fae120420a8a51128213f226dc4cd09b51b7625284ad11d1179612a85e48dab12b433c41078982041a366c57308be194a365c47106cd1b1e54f83b08d8b0e1c0bc80048d7f042c086861a8d7b0d841b1817108e11ab608c8b7a8d5705c40bc841d05020d82353c65d0a920ee2352c17102f201a2351cd350d111a7e2ff8c78876710441d944f5882a13d42614691882a1852343c62f023219022bec9ad18e9157e2b8855e86f315f41bc466f851e185a335c49919211996185829906c205e403c465187a215ec2cc46138606184a287c0630a1d191e05c80fc8c6b10442a9c17902e2154a2d4c4a31315045e08b800680b302a42d4400980120f2c02c4633899a0f02312c4550c9508ce3c38232802b1e1c00a41598f0e05620f9c78703e501863c3806082471e1c09141a38f0e068a136c78704d904c63c381308c3b1e1c34f411d8f0e047211cc7870471066e3c3819a83db1e1c0f6461b8f0e26fa01ac787006905ae3c3816a86f31e1c1bc46018f0e3b4a2ffc787184117ee3c391208bf31e1c69040c38f0e030a2fac78714ed16663c385988be71e1c3c145ed8f0e1da22f5c7870d5517a63c386c480bf1e1c02f45e78f0e1ab22f1c7871add177e3c387648bbb1e1c35345d98f0e1f722eac40d0a0117360bc83868b8b02bc38582c88b5f0c5c16845a984ea0684385904289ab135422645a3853e3dd450c82148b3705dc07e458989460f022bbc40d095213da2bac4150501022e27d808b09ed15b6256855a8ad712b433f456988c6193a2afc4110c31157605c84ab087d156e25283c08ab312ac33e45579d16001a2aac4f70a0204f40bc855380d2027c18186168aa311840bb85008a9f129416683c0820f18c408341cd8c7607322a5c45d021d14ce31b906289af15c4299439f82e60e7a233c4d708cd12d626b84b48963135c258446989ae11a220cc4d70831134e26b84d289ff13fc70044f989f2380227ec4fd1c0113ee27d8e0089ef13dc70045018a0238020bac1751c0105e60bc8e0082df05bc700417182e23802252c4a51c01128e2518e0089e313c4700417782ee3802276c4ed1c0111862308e0089e713cc70044ef89de380227ac4f51c01105620a8e008823104470044eb89d63802274c4e91c0113462688e00899f133c70044cd899a3802206c40d1c0112a62548e00895b12b470044e789ce380222bc4571c0112ae2558e0088c7118c700445588aa3802229c4531c010b361668bd08a8f0c34150834c88bf117c700453787a638b229ac6bd007d14ce1508ae08a6300ec630452f87f212542724259979e1f5c52880a904b234fa247c30b091d0a566008fd10fad0a1e2a181cb118d03b614a828700d1024624481d901da2c2a020c2af0cba1124595804119221fa44f7873714a2024200ac2ad089219046688bf90fae1f8c4f789c7002a0b7a294c25f039d149e2b88f768a3b05cc343446f88de0d840b9828083f3040407e802f01361b0c0fc4519865e2f5c2f845119abe07ea287c0d5009d14260f5801e837b0c5c16880810379)) (q (ReplayFast.packedGroup 6 0x2d8457d409381262bea0afc15f15f5017602e8afa8813102457d41ab83562bea236c46d15f511ae2358afa8b43399457d456784522ec220ec41d15f5154e3418afa8837106c57d45378452322a0c5c18b15f508961128afa8443088457d452b96c62bea265cb4b15f506fe11481be85170a2c57d428985122bea02dc22900b5122e2d28afa889f08a42de4427845216ea149c29315f5090e1218afa880b16dc57d432184520c821f7c5a115f50f662d88afa863f16d457d423d847a2bea189c31315f50c3e1878afa836306c457d4297852e2bea18ac31515f50bce5588afa8407107c1c586d10a5506ee179865d063e3fa40dd8eec806f00dc10141e183c21a920c9c32303250af619c83aa80c30184320424184822bea139c65d04450996082867a846b32bc6a3421b842242ea085ccaf175d026615e810b013a109c04c8785089d048623184ff09f60f641f740bd843623744b3897702422b6405e8f050c9a1dc449588830a72072c1c584048437242410d897712ce048456c877112561dec05e887109761304516897a803b32bc00e421b8ad225da090c12112ee014c11a412192ee242410d8979024208d643091290ad1086e24f9126824302a44bb8acd15f604843bc8a331e0a410c4414121a25225dc090892b029f117c327412192ee2b3457d80a915b632e41b984810cf2162c29b81211e0a220a090c2af091602a448d8839007a068450d80c318ce1c941328273029e048438b8e27043608d2068c0d10995151e2a1862f0a8e19022a5c0b916c6001a2a3c2b518221f5a299c1770a37394c57d44e58822158c30c44df8822118425580b904a213dc768816f07e5033e48280cf11dd11a614388ac82db162c2da84690bf903d618b836306c212240b680f5177d121e2448366853b0a745a044739402151a234c27515f5112e2e1844a879711a42a581e51b710d0e32686970d320bac3028147068619e2040c2d1010208b2045c4fb01160a1217ec41103fe154a08ec56d0cf101ee15a8b8106a20d3c03d811d16f50a7625284ad157109363948c02846f0a7457d421f8076081c5e741a596be2bea092c49902c604920c3c26304e21864094c5ab15f504967b684df0c421e3c3bd853281cb0394782884681cb08dc24c885102c609fc0948859024a1164072412982c60d5c3a18a0106ea2bec24c86750b162ccc3a48797138a3adc5968a27182e2bdc716862110aa06ec635856719da146a092c8511c361d243cb812510c229c442e4125834a2154551885c81cb307442a407193de1cdc3e9824d044d017e02f85f50e26121c0868667024a1bac3778737136a0bf41658187043d00260ae8bf10de21e5c0728129024a137c272807100120f2c23986008d1f1044347454f8d4618fa1d0c5c914a22ed2007c3a5001e0e82067c0cf12d50c2e256854e85370a6c18583648e0311e427f46ff92da00ec48246fd9e6213fa37dc4110aa112fe156866a87db165472b435383960ec218cc05310b903ae18c830d15f638b415781a112222084075885513fa0e2449140eb855e068413a85c9089202a40ae8353208633c401b871f0e4e26d40e4873714a21e5c1f680eb097e26442fa4511839624bc2e48a411c5a0c3481d90750b1609d428841cf96ea073a362c1690d891bd600f88468d8b09fc60e46c19c5a02ac2e38b2c8d7715247818a5f0b2a17f213bc34f04ee3cf42f58f1d03da41742f6468f834613fa264c62909922f52340c4911f7d11162228afa8cc318dc1c5877b13ea396c438465f827a0d9a27ace43080200f477384f50ebd196e14d8afa8c770c2c57d463580c605b40a3804e8c031b042f645f9a1122bea228c45109120cc4146836084ab0d8c1b48349028a095403445e786322bea228c36306d20ccc2384425968623ba1bdc37b18c100fe462803f1159032e1c5853308a2109406585f4897f12fc76745af8cc60be409386be805700ac47545a9934a1f645dc447d82a63abc33d40d181a210d2081c46102ee040a0c7c65d031d011605c80450df5050e23e814309a5168e32d8485192d1666255863504a1038e22985a881c302e4010401380a6004a053c7e30d6e03843eb89ef056a2fd417080a701c5021e0438500858f0b1c2cc459b8c5e150c3dc43c78822118427f417186c605c41b043a79fba14020b8c171013d04de5ed8137078d08460ee8211074d151e82f8f1d0f623bdc2ef44438892110c04d89d0804f009c35284fc8a5312bc33c410f821e001a292c4ab08a610fa28cc1cb0de913d64e38d5089c7115432744c39aa63c24326446782c6305a202c63b1cf90f9e22f840487c7115c2cd43cf8d4a0d9a1e6c2e702720d9a1d9c32106c10e9e196838708e232221c4d129016a2db217ac57105e90dbe3c889c522510bee2e0871a812305d404842f5809211841d942ef821a04242fa422785ea188c17d4101808605d408042078fc628cc4e387d70e6e0d4410381151415081e3318e1c800727340018a0a83b315044f64005800e06440024095865a0bba048ca230a01020e4b68fc112cd001604881d9040e040400285190106118c1758359042a0dbc1c48227012a25da1c4cc5712f5089e1b7822703ae2b241038091000a0ec428c81d90202020c1758359042a14e41c3863709ea15943708cbd12d6111402d83e303990dbe1038091044e) (ReplayFast.packedGroup 6 0x24e03b809310b9062651a872b183d05a66ea864f13c6377c06f8b1b00ee11640c485530cf2169c42e8927152605a20c4c45913c6377c2f780df163601dc253810514da21744938093812619ec18b816995ee04ae0d08a30824700e403b864d037a0712072c00f14da25b206fc00f0a6101de03a8076815b0c24056407793c60d0403b40c586a61f4a056c0df069a0a9403c407793fa02b41d78639018a003c2f78b6b12da249c43f8545039601da067caf7062e00e4334834b1c5a033c7eb818920750316007863d0dfe118c05682d9001e05dc32980c50246147c1b489fd01ca10541a484ff0a020c3423c89b9096e10bc69540e588c6194c091851f02ee04ac05682d901b2013a056c0ad08c60d0407286550ca6048c28f8169015a118c1a080e502ee195432981230a3e04ac0078415030f0e9c27f4169870e2362095c063028a013a091c177013e183431a84fe81cb003c31e86fe815b02b41d740df86c6140c1a640ad815a2bdc06f89fd0e0d037e06f800f12da0e2c260858081bf0d0449340ad93fa07bc00785311636236426a831700db43dc4b6400f80da2c6c0f08719001e02b44f18a6d075e193429c892710fe2bdc01c827102c6198473a40ad80ea025c0568719124e003c06f82ad11b20b5c5b787150dee151406081c105f5037e0368b1b03c2003c05680df193625ac10e8271143626d43a28a5281bf188c31080df001e07842498c7a81bf02d400740ad801e44940f0400f83de27f4007822c81030fbc1e0400f875e02b4716806d001e2c6c14c81e101ca04ac432400f815a0a6403689e3075e003c01c839d0101003e55989e300da2c6c31e8af70dea02b471682af03c2003c0d08b3d1c5d003e4f1806d163618f457b86f5075e02b471682990e3207840e485610252003c497803d01523dcc36c86df13ea1be472e400f855e112421485ef0cba003c39b8df114221d0c5008b2b1366125406f400f82d21b6438f87410eae1fa470689cd004639e46fc8b931bf62cac2f48123030e07d424a874d06da24441fb800e839307840368b1b13c618f457b86f5015a38b438c8169124e0abc63140df890a0abc3a189a506f22732065c77b019502b606f833905ae34b434c80ad01be278c19c82d70d321bdc2f0850703ca39bc85c40e580da2c6c38c863d0a121bd4536828081bf0a6438c81e100da2c6c31e80e502d214241d786f50632072401c8af70152090c36d8c0d01be033446741c9893218dc71787410e8627bc5008b330392352c46741c9893238bc3a18a010cea165c2c886370e8227bc5998db50e921e5c3a2870904e205a41608fbb143a072c0e488cd1d9903960f0806d01ca0a6614c89e30e3207841d7864f06860cfc1e542a79e6614a41e042998e3201b458d863d045a0a9c1d78281003e2172140c1bb124d08b6036822c848702a4573422d94da05fa0b3c86500a62552056c0ad02cd080e2b0856f10fd07862b4806d16362acc0e7c05309c607ba0ddcacb10b906c639a900a80db29b403682a505021a5c305864c8273073c109406d80da21744f1887f075e193438c8539124e04e436988d8812f278c43f406d868227f41d789270e0e11bc0dd83291c5a01b4197887f11b2072c2a28097056a425457b831712d61974101406d875e15bc0364097812e06c20ddc99f090d06c64e481b113fa282438341b1a03a21741d78fd51e16249a0d2c6b910b904e659181390985065e1578449068d059621c83dc826712945a44051856a04ca01cc05100720c540ca405185e600e658d8197085607f4536896b0f5600e40f781bb00a2026c0d881650349065e0cb842b1ba5065e0dd803903de014404d8197081206967cc8c58832f058c248805310ba193c232831d07fe249a072c0e510b906562d887aa82cb0c3c1684051845a01440ca82f102c906562d287aa82cb2c6c028816512d505fe14c894c81cb03944324165861e38b409581ba8073170c01c8b1b062a0b4201cc531076200e40bf85bb0a5a14ac0b2417f80720ec40dd82d50c9a37d40bf83bd077e12d41d440519bea0b5201cc63d000e06540cb850d0362026c4fe83b1037616c4327864d034a0c3c22c8db91c5a014425d80390cba3db201cc8e110ca24bc207803880a318f40dd86990d2a09840f489e30c16181412180510dea078418cc8e108d621920f0c16309322d7470d41bb89c6078458d856906320c3c71682f103c207bc029886503762172235cfd5125d0c660f084e30c9e16c40f784630f82014c54d4299863224120f0c1e1062a16f4235422d862a0b4a100c45f171107861008b1b062a0b4c0a78c61045a0bcc43f89270ad2138c0f0864e845b0c5424186bd05260da43528c7d04ba082a0f0cab303d6078418a803d0b62026c11682991c5a1ebc0668d66845b0bcc0f784f10d4a0a242da8a9312d6127c36041e1862a16c4236822d03c236e2100c63d09c6193c23182008c032c6c298c63d0a61170e0d880068a972b3457d429b8a962bea114c29b15f507c611481f0876708a41d9447d845211f2048c229012116f63558afa8b773b2457d45b79dba2bea296c52d15f516d63328afa843b087457d448f891e2bea076c0ed15f506f611481bc8b6335fc57d418984520622209c41315f50a6614c8afa885710ac57d41e38452078a0bec22902f916ae7488afa8b4b)))) (q (q (q (ReplayFast.packedGroup 6 0x3c2528b4102a2024c47888bc810b00ac2528093010a036c08e80bb087d039e2528678810b00ac0e684cf1566024c01384a516820604208818703460214075843f066a039c0ef8006830331845a08180839b009c630802b094a2d0427b84110303422c0254093812600ac25280271682318400781510c5211044824093805612945a080271566047422b84df012505d6124841105ea012430b8305042504760138c61005612945a0804a817f17fc3f18f4480570a74015408580963182015c02b010a0f042d6811c810b009c630859f0dce012e482801380262532015c00f005614e40428bbd017e0a8430c840d009502fe0078085177a00ac4428d9d0a72009c00783f112d210441fa4085805614e401385ef010a02fc18d808b020a10442828256817f390c042802b017e14e4185887f082242ca05fc085005602fc4a680270bde041443f867f21660c5c20882fd04061bec45e84fd0782073455984bb07e6051c1f482eb11b102fe29c84ab1682022c2cc90b310fd022e2a1887e810b0ec4150802b0a7217bc2a0810503261864493840d157100ae0138c610116167c0ba86291e0e0c340158ab30a0a02144dd88bc811b1f8c5198425117900ae045802b02a500fe4e489a7180500ae04581751e0e179c186859f13761b9c01f8005011a02fc0c08923005622e20c0c08b02ea00fc783830d0bce0014046859f137608740c040bf82ee167c4dd86e7004e1044230818701aa02fa10ec02718c218a405a8a17208502362cf86e7137621ac43d808d10dd00fe06d8f07061a167c37389bb007e22ac46a80b50f3a34fa01fc02718c2167c37389bb1e0e0c342f3821d0c520d2c33485ef044e08ac01f8663056a415a115c0b50f3a2742113c59f0dce14144a6421d843a089c45c88eb19961f9c51a422788d202d40d08b16843b07ac455879d1ed23d8a10bc17706d1080e20881ff0599064e150855e82eb022c00785d08117003c0458945095a328a087c5d50781022e045861f004e318431483c1095a15ac5a0830d062e043c5598085168235b2099c2f705f2085c177410f895a2d042a9840d004e05dc27e83f3039a051c17588bd0ace1e747b1408b8c3e26ec1e084ad168222f41e084ad1682187c2b5830d0aa61034045886f199e3012045cb41004e318415086190c2a0924217851f0c522acc042ca170849009e042810f0b5a18cc099808b004e15d434c4133821e16b4042855a821f021408e408b821e1b54045410f8b5a022e087808507821334252808a821f021408784cd0c3e043c2738678821f043c27786950c0e19e2087c699021e04cc482410f832602140878053156605d42b684fc821f064c042810f08ae05d436e84fc821f021408782a703dd043e0c980850b4e16b41e0810f02fe156417f8c5e821f043c4e04193810a15b414284fc826702145a085b3026502162ed86950b3e1b9c2ed800f09a2064c5e986150bca0a3c03480850406139c0a9812f0a0a083c1ee83ac8407167c33c41938b3e13a433c416d915e406448641518076242a086c585084d042604f851e80ef197439d87ef05ee0be43398217021a042403b408f8fc61f644e38a01011e0d440a8827681d715647a586e68107136c630406d8406003c630864f08ca118c036803903fa020c05e8e430b9208b410e8e590b2a1a043fd40bd924e25ac20084c10cae12442ca8ee48107193c2318c61001e180403681fd0072119418b80bd124e100404184c106aa21fc3da8275032638b4884878f0f763d7c7ad8602817b193c300806d062e118c630800f03fa11947218f050b920b8c33d822702da0e843dd406d8406318431e803b001e2bdc05e822b04062bdc327860108c611940078c6100da03ac4939001080213040c9912484670abc6678388832740ec1e9848f0b16120413a86030f8a1372075c60108c631842328e430a9609d429f866903d63f042608511119e03ac0c9867b1c5a162c3318a5c80db080c327846308ca31840368e430b7e0872116cc610cae0872036c64f08c601b4101422b8c9e118c232800f00ea249c43f808306a9033e2f38413019e156c33e42279f8221d210ecfc1125d080e630800f0c9e119422e8463124625447e083b08403003c0fe41f58bf60d5a0f2c7450fde078682f823883a713cc30b41c984d209ec11585e90212089a0dfc0490ae206fa0e2c2af0cba0fb20dec27f17261d0c4d28a010bee3bdc78d8232837709d42ca8dc8833b2694239419782c6274a0c4c45305fa074a067c4ad0b6d01960678170808b019402241798c5614ec0b4c2791c25048e0bb841a81f30a5c2af40e5833a0ac47b140df8bce1114244832b05120d82065c2af0b89027604e849a812f0a8407c4093824610ea03bc5eb03d9003e00780771029003e1d7809701be151401e8a6d122e20c40728631001e024c26087a50ba6173c1c5815d1de2032c2dc40df84061932065c3f90806032c3c7409381be024a091c385077610342bb8e8f0a01037e0078ae501c9033e03c81790789025e38c89fe8127138c383400f94da193c0498201124e17bc06f8b1b075e25ac04b807710ba07ac007896d08aa2dac0dd841f024604fc57b8e2d0cc635340cb871e812729b404b81691baa29b42f780df163601dc42e8b6b075e03940f58719124e024c883812b15ee033c091818911b1) (ReplayFast.packedGroup 6 0xf3c27582b305e50cbe013807503c5052e27f814b08ae11ec25b432b85760bea194c3e10f0104ee101806507c212040138429096e04ec04f836909660ca209dc171004e04ec28d855703c50ca62c5831f1a86219447088f7015612f474c8cb8863f003c2f7805e863b350c4b5405f92fa017c32b8fac86372b8c321423f84922ffa0d5c1ff047d02260eb845b009206ac10580d51eaa02241734319831a05860ff8160836306c43fa411382260c1a185c29505ed000e5198002821b3ab4086867a851f0acc17b413d882209442b884f7027a01fc1478c6d21690c160c6860e81f71a1407d43018d0a0d1217fc68507e50bf634a8c6085f71a6463042f78d2e3182179c69b18c10bbe2688c6085c70cec63042db867a318216bc33318c10b361988c6085830cfc63042bf85b6318215ec32918c10aee1978c608567178463042a78bb631820c6c18d18c10a8e3498c60852b0ce4630427d8c521b8205fc0bf00750486314854e818f003c0904099818e0262135c62d0af5073e31b8294837b118434741af8cae1a2a0d0c58f073104de1ae8136832f003c84c41878072060a08bd0b3030d006600c81ee802f18f400b4085893e02d450489b50d620dac0f2401f89260dbc233400980ea23c44b481bd069606bc0cb808511e200ec630805303de1b9c00481f1003e12ac0d08455039e1c943598e81022e249a0e7c8f10076318400f81af045a00220dec1af032e0d2c0428966832f23c401d8c61003e06bc00480a9032d06be03a81af039e23c401d8c61003e25a44188917001e06f44b341cf839e23c40c141af92d623c44be800f12f200ec02981ef18c2007c0d78371070224bc60c84550a26192a0d7c26b11e225f402981ef035e161c49741af80a607bc24088f112fa003c4bc803b18c2007c36284a9094606ba135c8f112fa003c4bc805303de00ec630801f04d6026c21d8ff308aa355c497426b80a607bc0078979170e10f449784f508a901fe2668c608013014c0f780db054e0024799831f156600ec630801f00120afc1fe89690b961d1437184e3181a249c22c807e801300241e084050a51002615182a7001238b202fc81b10c50026559848b0dce00ec630801f0152058c2bc8523141609fc13e826b0e4e26d43a2830100122474007891a80132fc470680a90012125c02f42a791e22aca151c313053a0f0424585f8853b12bc2db42998cc618a471c868a851b02c4050861a8007294439b82af0892000a142caf710ae07ba140c62b0a860aca13dc271109d09de1f5819d0e8503b67d880ec81c700ec31484330c85023607184530a0a02341e0424f920a058c4a6849912ce093c3a187d904ee303c43f4277809631840bf894d15de25a454f8b7b11b2316415e813480db259c0818669117a32bc13b896900da27f4577894d124e124420086750fe61e5c26e84bb15e20c8213bc00511b232bc2248831122e0974030425591fa22f4224834b152a001446c826902061a144b5806d12d210d412a810721762dc4320809b0fc60f8c5198a091299040e00288d9117a09a4342806d12d20ab4224865719362534081903d04ee42ec5b8864101361f5c1f189ef054509de15082168207001446c88bd04d20ab401089670542149c0cc866b042d00860248657000a236445e82ad0d0a326c4a6834b0bde040c0108a95091212fc1468a248043012400288d9055a008404d87ab058a2dd44da82930fde042a134c45118c109763d58257930e142a081c57312d2001446c804904ae026c081800118c1095e45e857312d214e40028b7111b108e6316818e81eb318424c865d01ea236415a8969001e27f44b38f03129a423421840f5800a0cbc5228cb710fe03d44b5865d09322c4c2e0825f09120d9c131809f12ce32bc35d867112d210046158926845b02a4821422b929a009c6a48cef1179089e1388b7f1e4d05d667c894c8273009c4b58657129a18a447240b391b2012c4a6841f0542089c42e80b3124e135c024857102ea097409c422791b2012c5bd8d3b0fae22f44f78065012502ce02582a1004e25ac4a68629042e02cc67c88bc8167009c4b586571062245c1848533093e23bc0aa8e4518860ad405987e906e61cdc52882f70b5e15fc345421d870e0d6420a8618818709d406142138ce62f1c51a4203889a17340b841df862a16c20e6c65703420fb20c3d0010303003c4b44105820a145c4bc417d816a108a079c549090233dc07980b519721de451990430cb641ac272411d83d6333c32b803b0c5217fc3fa880320a205f43368d0b1e3a0f442ef868d1fea12ec4da84f90e8a053476340f38a9a426c013892e80cb0c2403240eb815210845dc408d89520e0a015c9ef0125009e01584a5010a2a4c5a088bd005612940428027011a2d04630894d01d60f4c47740eb883e02d415782c501770e3c38f408d810a00ac2528b41011a1bec22b908a811b00ac252800f168202344b4409391de12f446c408d805612945a080851526009c630862915661564186808d0c8502160498085005612943ac4085817600ac08e86e7220e12945a080851566115c845843f000e094404d80f3029a05bc4e983b710fd02160138c61001e05440158085094a2d0469d88d8817700ac25282ba810b00ac2528b41004e3184025802b094a2d04482802718c2021422b8ab30056)) (q (ReplayFast.packedGroup 6 0x27741e14081917a087c477401b803625ac01d808100f21d145268231004e430a040c03b0c52020489f8026810300ec31490bb13ee0bc40098081012e0a741e0409789160b72040c013095600ec85d83bb1cd2115c3248391156501e670d834f004e09e40fe401b92d601e4118801a80bb0174003405f8002236200dc03b004e097401381fd00360c4417888ef04f2368c1d8401b8036004c05c8ab302b6017a00dc01b000d01e64b580791566025c3f189c71422025c3ef876710fe0204009803b004e0b746a489670b1609fc2fe85c90761025e01d8649011b022c1d8408180f22acc18882f1157a056c763874114a223bc3318dad004e259c51083b080f301e4040808d06222af40b18ec722561d02046cc3300250206009845b0ab901e614d801280cb115c541405f807618a44f0405d835a275a029c00b09fe185423c82ff0545013623c809f05fe0cc2021c00b0c21006628f832100f21054048400b8652002c046858b0902350c021800b0946006423c802712aa24340268177078d0136005808d0b1612046a180430946002c013896b00322434094808d004e24bc005862907c2120402688c5016a1ca469e88870542085c28f832100b601e420a839e8087128c046800b0b16120401385ef008601740298d43009a25ac0408e428087128c005808d0b161204013804300bb350c4aa4043801602342c58481004e014c02e886519ee212c02180c900ca085402f808b1a49017620883bf001602341f0858b0902009c0558d4300ba085444380970c2e196c2278c230a8603cc06488c4812f350c013856312d50176046800b0b1612046a1847b0c52009c02188c500ba098412d904514662d0c18388f680bb0234005858b0902350c0138043118a02ac1df80fb1972308c3bc83970d6e238404b831d01e6221a005c08d004e029409d82b3029611e425181bd001601740b3400b82760acc052814b08f206f4251808d004e010c0c6816d065607bc240800b11c223144328151883e0e5c7f8400b8c56162c2408cf71156212c06680ab1e82076c3b889ef0ef632c4290800a829704ec30486050dd2029209dc3390651041617982ef013d03de46c8227120903c616082f6814b0f84078859d07820ce4078808d004e17bc021818d010202942ce83e10782128c0f74081925e041404088c4814b02340c6862b008603c409480f71222208405240f7811a162c2a0862b0fb503c6046802701e225ac493894d01ee010c0c688bd180605f43ec40f781e22534493802712d603dc046862d0c8a1f5c3f1877b138e04ec43884bb05f904ee04683e10292020c43f83c107de2aac4828cf7019222f207bc08d035242cc0a4887e814b0294459408d801e060a040c4810946255405a824c80bf16741f0804300be013412382f280bf032402183e10b1612040138411042a017c2b181ef0c2e0a4425b8479037a0bcc18f8ce9157a21942a18f4080cb017c0f78411008601942b18617054a0d6409d82d680cb017c02182150192003c0408065011625a2040c3e1004e06e407b40658902162c0218215157a019400780c9004e020419e82cd011a349432b814b11bd02364be88e1050e23da040c05f07c2009c0dc405f811a128c1f0817101010136026853307c2009c19784b7066a16742c4404d8b161204007804d03de128c02f8d43032e25a202fc027009a07bc25184c4809b03242c58027001e17bc026805f0c62162c24083331e822192026c1510b3a03242c58481004e003c29c83f1009a350c2a0892e809b010c1f0800f110a0a840e9804c82a303240078151035225a20a8c0c90c62162c240802703020ccc4b540c982a2032401381c70b1612040078186838f0f840a98083078105c60138585089d0546078804307c2009c0b8861702a2196a0dcc1e3096d061e4b58d4312d105c607883e1004e13cc28d8151896e390c0f140f18b0a03c20a5c2131c59002e00582e080bb0634315858b038d014e559805300b903c61f0858880870f842c180270676010c07b80f1030d03de18a820281e304a407880f7017230cc11e82d481ef03dc09480270b16004c0c6896b0c56071a07bc129120903c62c183e101ed010e09486090b0618141f08027008603c40a5825f02a103c602181290b060f842c5848101e2054619e80f78782128c0bf40f18b82009c007826106060acc0788151062a05c2021c1290c12160c30285c107c2162c2408027001e060c021825f06060acc0a580f18116349407b40438c12160c30283e1004e068c02180f1029706e410640f18a66003c0c181290c0e1824302858b09021bf401385c108ae03c40c6887f0b36236207bc8870b362382021c533001e060c094858307c2162c24080270086079c1e0818d094603c6009805d9a862432021c1c1034614cc00781830252181c2c1860507c2009c0dc84cb00ba010c03480f7059e0c3c31680f109ce051c07e40f1804e181c2e083e109fe03c40a58301031a06a414f40f7817203dc38084b6867b1a9428d433b80ea113a0dcc1b9089e120a19cc47905f9013610a82a1004e146c22785650372013219ac027066a115c25b42d785ae0b3403443359b6212da10ac57108222a3a0b2c461009206cc0b280b6828b051406c414984920bf417b84e9029219ba026c617042a105402643338cae349a198c2bb06ce) (ReplayFast.packedGroup 6 0x217404e8177008a00dc01c8969009e236426a8387065a0d6420a805300bf115c23081170271014e0298500809f00bc482800710ba02740bb8045006e00e44b482d91c8e253422b81450c8d011601b800710ba00e44b4802f120a013c28f804500b7001402f40459ed61fbc526887f00b6001c42e803912d200bc48285bf19062534859845b0089013e0178905000e217414882a110fe0a9404f8037007225a431680ad11de016c02780c101aa051c46c81bd056a045c16f89f91771013e0178905000e21741488489054a0a8401c8969006e195c02786fb08c2120432380fd129a026c3ba404f90fe045c02784570271016e7b587ef149a001c42e803912d200bc4828001190623640458326806f00bc482800710ba02b4477803912d2245c418808f11b20ad401b887f0542024c16b806f02e6146c04e8415197a024422b8461129a249c24f805b00ee0f945268c03047d02760178905000e217405688ef007208e44b44093805e241404788d9006e21fc150800710ba02b4477803912d208e428f408f805e2414003885d015a23bc01c89690c5a0aec17580d5031e042201bc03912d200bc482800710ba02b447785470c5a00c404b85470cba0a940d58117077215f42c58690806317042cd818c805700e44b4802f120a261c6a490bb10fe08441d54007805e241403c8315061203b401b80070056162c2c88597007225a4477808f056a18bc32e89171062033404e80930e5a1ccc39c8bf1006204ca049c0cd11de0ad416c809305c2072c18c409d819a00e44b4862f122e249c08b8645007a1f8c05386b7006100ae477803912d218bc01c8d4712d1001e017890500f20c244778037007225a4317831510fe08d401b80ed005e241403c8309007225a41508007049200ac023c18d0c2e105404b402b85b22f3c01587d6800f00bc48282a1006e03b403c8309007225a404e82150ae2064c003858316ea06b4023820d04be0f3c07d82d6813b23bc15a89271a72300a02ec967195e10da01bc8d901da00bc4828079061223bc32e8315007225a448b883101ae18a402e8bcf1932391c6a387d70fc61204250848d129a162c2c88caf14a21adc38780c9020a249c01e809d03360a6401b84c90be90416208845304a213dc1ae84bb0c2a170409040c98a860624859405d91b2035c0768079007225a4017890510fe041429c80c90756261c150805c819314e401c8969005e24140648987043503260178905065a0e1c1ad83150cd2087420a80c903c60bfc27e410590fe00e44b4862911b200bc482830911de0c5448b8d110c7e12343ec8a0120b22ebc4b3858b03da0a842af8705124e04141ad827d070d0416017890510fe0a8401c89690c5218fc3eb873711b20eac1e7824505ca049c0e840d7805e241415d82eb01da036c08282ef01ad0416017832b120903d66a4854302da063408240ed805e241403c830911de197401c89690932057463a8a650fde12ec5268b7b11b20cac01c80bda07a25a2055c36106c60a24352408f92ce32bc3534079811e0b4201cc0bd0ad2217403c896b001e00e465784e30156253205ec07912d6003c4b38039017a21fc1ba87ef0fe21ad43b381bb124e30ac42e847503b6253205ec03900f225ac47e80bd13fa217427180dd801e32bc4b38f9f01a73bec49340bd80f225ac0178905061223bc32e800f007232bc4b3863d129a127c33987ef0d6a034c055885d185602f407a40d380f225ac2b481db10b902ae20f8b08811f06443d54079805e241418b800f021a00e2017c07912d200bc007896704f20d2c047885d02fe056c1ab87430e8e28043b384e302b600bc03c8969001e259c13c837512d6193c32684590a72249c6478b4f1839023e03c8969001e259c2b4808f02c61d243cb89fd03de193c2498c1708ca249a047c07912d200bc007896704f2294c2b44079811e2d343f189c700f200ba047c96b005e245c418862d011e190a017c13b0906059c01c8969029619a406988ef02be02ac16a809b0172001c42e81d702b603b4105802f05da030442980dc82bf034c477813b03d6052c01c8969122e20c429c815f030223620afc483000e075c7d8815e8303197403d8b8103c214ec0f987f481a7052c09d848302ce00e44b483b10b42001c315885d02b606d44f083510a72261c0d489c7052e104422980d30482002c09e843a82e31ab446c413b8276217401c896910fe0e447a289748277059c05c83a305a9020e0c6815301060bdc1e082db027505b60f585392166022c208818d0c2d059e0b388ef03de00e44b4814b093e12e20b3c7ab061e16c20a5c33712d5046648b816711b208ec08c88ef02a60bdc04182db05c6052a0b3c9170476054c17e808301e20bbc0a5c3c1027708dc03441298fde14e4372409785ae025a079c61b0d7e199c17c40c980160aaa055c96b0d0e2362052d0bb12d1025e0c682f681030aec17b401b85760d9a009c96b0036020445e8231004e07f401d8629004e42ec32087e3138e004c0048ab308ae12ac10388ef1306029400340818076006c3148013012e114c01384ab03fa020445e8007014a05a401d801308a6009c2558007014a261c6a4887f0192026c05540c98a4a004a055c00915661b5c4e482cb11b206640ea40a5862616ac768809b04ae2fe431188fb0a15025e00d88bd0076))) (q (q (ReplayFast.packedGroup 6 0x1c45e800910ba014443f8aef003e249a028c493000e22f405a800f12ce243c1f5404580fe0f0201cc007117a0004482800910ba15a44b44001800e22f401c804500a2000412c805b10b900060038045007222f4000885d00ca2364129805980b223ba032c045000221740038d3b117900060288007008a00e4000858b117a0014068879d11de09a42f3867700ca253403583b1054216b40df81a9070a110a035c005000e22f448b883112ce2d3469f88970fae1f8c3ef809b01621cdc51987670586067c35081c900d6012422d80fe80d7259c49390bb191d0196003803901a222f4002879d04960112028c0450072000400388bd004e0144186867711de015c42e80598152351202bc007117a00140bb88d900ae026c05a81b3129a115c043405796e21fb403b90ba80a3009c0678007117a011401c82550bc6236442e84490ab225341bb89a50fb218fc4c3847c809f0afc3524045807200044b4800f04020d5402881f100ae01144a6804f11b2193c22c89271f820cac04084d300d6102a027c007117a013c18688ef055e015c02c885d02ba0502027c03912d201144a6805706aa080402788d90c9e0dec22c8324809f001c45e82ad00ae016442e803912d201144a68001001e01440f88ead0782013c069404580ae0194186804480cb015c02c885d007225a41aa82010002162c00388bd00ca2364129864d06f623bc2b982af124e363c6e28ba280cb015c02c806480af014402c885d007225a41aa82010002162c00388bd0892245c41886cd124e02a41c584e3129a1b3c20f88d904a6193c47782af013201c433180790592069c0cf86a9011a131c02b85ed0342189a02bc49d00ae0dcc03e83fb0d6a0f52046c41f089501e620f80ba80e30cac15d84ed05de1b2a037c2bd05ed016601c896913fa15a40688045129900e600388bd089221fc028806f10ba00e404680538c8a1f8c519822c807321fc00388bd00de21740288ccf0002162c4b4800f12ce09d4029803911b2193c02c894d08b2249c6b480a90d8501663268539001e259c00388bd122e20c40578bdd0e4e1c9450686b31aba07ec0e08fc9018623ba01cc05300a225a40378039001e21fc00388bd06fe045c1be81a5129900e643f885d00ca25340078967000e22f4116812b0e4a249c359803906f9014e43f805112d2003c4b3827500de217400388bd199e014c46c864f08aa117c09f894d124e032c477405390fe01444b4800f12ce09d4037885d000e22f4667807100b2014a038c007117a0ab4007896710fe21744a6901d0b8a249c1f3837f1d3d01be00388bd00a221fc224806f011a01c418684d911dd01c643f806f011a001c45e8051089201c446c807902e60e1c32083610fc628cc5f3813711dd01e600388bd20720d8c47782bb0b522f9a038c00707be22f2037c007117a01446678969001e27f42b4894d00de2364327864d08ca0ae403c8071061a44141c4407981de0e32038c96900de23644fe894d0ad2014400388bd207208cc477406f90fe014400388bd19961c7c4f780c480a301442f38001091610141e08eb3129a19f4067847b00ca23645ed8045808a23ba032c007034a22f2028c007117a037c46c82ad0bce0004245840507823acc4a68cbb019d00e60e581fa8003001c45e84490072019481d841311de000443f8be7134a1f6404686408003001c45e903b11de0abc0328001006b111c42e4001800e22f403c903b11de0abc01c86790902104c37380650af2001446c805112ce0ec4150803501b607ac00383bd117a112448b8831000219147b182a70fc61f840cc81a7033e1854519875d0a4e0fdc4e48927083202841c5806f0d4214d41d24051800a236400388bd055e112448b8831169a351444b87d70fc61f8405889ef0e6e28cc3cb8051139a101c0cf86a10bd201c40798115132100d629c808b03520a84002803509ad01e64a68007117a40ec33c88ef09020abc05a894d000e1ddc45e40778182041a032c039077e0ef44b4867900ca27f4258856880cb001c45e8969007219e42408413001e259c1df83bd089221740548065129a12c40a7892700b221fc1aa853d0d9e32e41c58ea111b21dc425d84770655019642e8007117a25a481d88ef055e00e4373804f00a711d4493404f82ba001c45e80a9001e259c20983bf00b221fc1aa8fc10c9a3b0406080cd11b20aec19582e709a6082432f403980720f0402785291299013e01c83c1207623bc33c84ad008b001c47388bc807319ec0738007117a0c3447782af0cf2129c8684037800e34fc45e402f88da17340554007805e2414003896b062e01e2003c02f120a00dc4b3800700721f64500804506ea0c52022c195006e00e43ec8a01000e0dd44b34039807225a401b802b8d8e259a003c0070fb20112003c00710ba00ac05c894d093e1eac01b8967005e24145008f0303bd011601b8967007225a401789050c5a32a443f88fd062a001c42e802b0172253424f809b006e259c2e38f02805700bc482800710ba05dc01c8969006e259c31682d3062a0c2465788ef20b21fbc526802b11b21a9c43f81b31a46249a015c02f120a0b4c18a803712ce00e44b4830911de41643f78a4d0c5a00ac31f4037805e2414003885d013a05dc0228037007225a4027887f000a02cc05c80e100c9013e0178905000e) (ReplayFast.packedGroup 6 0x3400388bd013602a405a885d129a2a5422b83670a3a0b5a005c007117a002442e802512d2003448b8831004e253422b800b0052005429c802b00920bd405b812f082206341828149027900ae48b8007117a20c40128969002a06a44ba402980b6259a005c007117a002442e8027129a115c0068029005603e4024800b027a02da015c029124e00ac012896905ee17040e7818c805700944b48917106200044b5800d03d617bc03d88ef000e22f417180150a82020a014c007117a00044b5800d03d6245c418896703ca26d439789c913960284058869d030a1f4a013c007117a00944b4800119f225aa012c00d000e22f4009c00112d6112400984e3129a1b3424f80b5124e054465c885d0ee22a5423181c30ef60864438838b097632c406380c10201004e100800112d6001c45e883100120214028885c801b001c45e800112d6112448b883110fe009c00682bb002625a403e80f512ce0094014805310b900a626a8109064203545b94025922e001c45e800112d621fc0098969106201f44b38027001a0aec07a865b0a3e2174376894d003a114c20882fb005201fc15982a70d4a0f04254810e803b001c45e80a9122e00044b5883100fa259c22489271a7a1f8c51986b7084a30240a682288027001c45e84e3129a00044b5800f0026333c00e4013801a009c271894d083e001c45e80b5000225ac24f802f0c761b24477400d804e21fc000896b000e22f448b883111b2004c4b48cf9129a0094229807d12ce00c42088029001a10440ff816100161552014c65b0c2a002c1f783d9008a13da012c8d910fe001c45e801312d20ab4493802b10ba00a4012402b889205ec4d287d91a79009646c887f000225ac00388bd002625a467c894d08ae009c1a58a95122e20c403e89670062196c01584a31a56010c1e0820f02a5004e0078967000e22f446c802710fe00044b58917106206743de8013199e332c6578275038a26d447787ef00de019c2e0894d0bfa14e4312401390fe001c45e800f12ce20c448b800112d6067439688d9004e015442e8013004a2534027c37d019a1462012c00703ed004e000896b001e259c00388bd11b2009c02a885d02f626d43f78ef71e3a245c82f85f30f6617b443f8831033a1ef43968449124e045c03c894d0c4a0ae400988ef17ea38d42eb826d004a17aa009c63b00de013c0094079893e28a202ac00112d6001c45e89fd091e253413988ee804f21fc00388bd000225ac48b8831120a002442e802700f225a403e896700aa333c043811701161184208818d02c2002c28080f10345021e13884490c8228543f187d914662804821811f1eb101564188917000e22f4000896b00f225a403e896700122174224808700aa19040b6828b03160bbc0de405580f225a40438831122e001c45e800112d601f44b3800910ba1f5c3f187d901021cdc4e38a3302ae1ec40be894d025e015447782af0cba04b42ee40558822118414a830b05f60acc15382ef00fe42d402a40879062245c00388bd000225ac03e89670892249c85986410fc61f643f08a3314021d743d885d91e3a0204135838b058d0206000896b031a046203ec82b033a1f6203cc007117a00242b4885c804f241443f8007117a00044b589171062236403c8967001e25a407b802711de0054045816d0516020a03cc27f03ca06744da87430f6241ec0fa40778cba23bc038c29505d20704172406b8002042c4b54065800e22f4000896b122e20c4071890480c7001c45e88d9055a00044b5887f199e332c0e689a512ce1f64007896901ee324467c8bb9090203244a6404785420924023402b8a0213ec2ea841500fe00ac1e0405b82f20ec201cc007117a332c4d28d4080570a9c16b82f6804f00040b8896a803f0a4c1af40038fae000c3f14013857a0bec1b282ef083900060008905000e009c00f828500b619a4009802b12ce018c01c88d90552058c14a830b05f60634140887f17f6050c29b830680c73acc1324039803e016c0008905000e009c45e8917106200e413384490c86225c3f189c7146639e40b589ca8073009c0008905000e007c0b188bd08922baa015c001120a016c13c801f1c222d32013c05b000e22f400089050012217401389670072018c47782af005623640328d49216e14ec43f81d503321b5c16140658002241400388bd0072016c0138967089205a2031c669000224140098027000e22f4004885d00ca21fc01588d9052a0c2c2f883ab05f6018c216807f022500ae032887f00022414003803900b6009c4b388bd0012217448b8831002a14e485b853b08c201240a9802b129a1b9c0f88427216a0f6c1da402b800e22f450489a50fb200aa032c001120a001c01c805b004e259c45e844904f5016e000890500b62e3c00f405b8cd200044828013000e22f4004885d00b6253425584570ab21b9c189848b080a0f0403f847f09f605bc088405b804e259c003801f117a02d402d88ef160e14ec1d8405b80b621fc3348001120a004c013831300ca236414a830b044208940f483aa80cb001c45e80b50d5e007a02dc007117a02d4214802712ce19a400089050026007c2248ca91a9209fc11587df160e23643b388ef052a0c2c18982250b8215b45d0401f8002241400388bd001221744b48039003e01464fe894c803f003c4b38001120a)) (q (ReplayFast.packedGroup 6 0x25ac00388bd001630ac42e8f0108ea2532005c00f12ce21fc000896b0006126400388bd124e002c42e815d082d002e001800f12ce21fc08b800112d6126400388bd124e10041eb800913fa123c4a688ef016a01ca004c917000e22f4224800112d6000c43f8905106209dc4b3800f12d200241ca8163093200b462385a3192e0c6c32c83c90c3900264188917000e22f4000896b000609dc4b3800f12d2058c24c8449124e045c0db85a301ca324c18d865907f20a32001c00112d6002c32b800d0006004c00a8009000a005c0ac8323003201741508215079e097c1e64019864618ec00f8fc70d49005e00388bd001a004c004800510ba016400a40098026000c0068007117a2414004885d0092005c17a812f03ba34a41c94017802e2414005800112d61dbc4b34017800600340098007117a2414004885d001600ac02540158026000c36689688027002c000896b000e22f448b883110fe004c00a896900fa259c00b885d21c6253400c822d136a26943f787d91a162ee424080c88033000c00388bd000225ac005887f002a25a400b885d21c625342298917106201f44b384110026195c224865b004e13dc06484bb177226ac07587d7091a194477540178006245c00388bd000225ac43f801512d220c403e89670822004c1a5800d00162a5423086fb02ea13fc013804d04c6196c06a8095199e07040fc40158026000c006800b000225ac00388bd001e117c4b384e30ca625346ac849f0ad2413442e802f0e4618ec4774013800600044b5800b0cae001c45e8449122e20c4482804b001200ec05f85ff0026114c42e807d0fea200c29c8d49175e342c8288f1d0822162c08e86510d1212ec27c816f0346062c3094003801a002c000896b000e22f448b8831124e000c00a8905000a2174054801712d232645e788971a7e128424687e30fb20abc1588a330d6e280447782cb056e0c8c0f5863b0d3a007c0a68032802f001c45e800d00060054482800510ba02a4000896b0016195c2718fe912990056005800112d6001c45e8449122e20c401d80e91932225c3eb87e30fb212842468a51146628045d78017002a3cf42ef80a31fe900562f78014802f001c45e800b0012005c01240038016001c45e887f022e000c00d885d045a269400c87d9177225a200dc0031062245c00388bd000225ac005887f022e004c482800d152a15a44b4807d12ce135402f83210a1e0c8c08440039062245c00388bd001621fc08b8013120a0034001885d015200644b48bf9055e23bc191801c803300044b58007117a138c03c894c800720c448b8007117a002c43f811700262414006812311de15a44b480031771004e224869f00750036005800112d6001c45e88d900ca00340098019003621740bd89b50fde01ac5d7858b0325006e00c801300162364032834b000225ac0038a950042259c0b286fa8033236400388bd003625a401a800112d6006c46c8007117a002c32b8223129a0194006802900260a8408184570031006e006800b11b2001c45e800f0ad201ac0d8885c80270034031800a801b002c46c8065000e22f400680130d9a25a401a8293001600044b580070042259c55a85268027003446c8007117a004c00d80359a76217200dc8d9000e22f4000896b001600340098831122e0194081863b11de010424086570446253422b834b152a140427d8057081a12ec6ad880314660e1486289c88027001c45e801312d1003600588d900ca00044b58007117a245c418887f001a006c4b48cf900fa25344b3865b0822009c064855116e202a442e4027882212042518d0b02522e9200dc00b00ca00044b58657000e22f448b8831001e259c111819d00aa2534396804f10b90036003887f00162364000896b0cae22f422489171062045c0068969077201f45dc87d70fb229445008d0b1e3a005632881ae801b21fc493800700162364032800112d622f448b8831001e259c0ce80550db62174054803d1901002e006800b002a2414013801b08e20bbc19540278576316c3524015804e00544b4800b001a001c45e800910ba00d401b896705ea04bc4ba4037800225ac00388bd001221740bc81dd03aa06640e288ef052a0ba201ac0270016003400388bd0012217400a8969000225ac67c894d00572ad404487aa804f0054005800d0002001c45e8027120a001415d885d015200ac01a82a1079e3f1c1d9403592d200044b58007117a11240528caf073600da015c00b001a009c482800510ba001c45e80a90526006c2da814d0d4a10945858d950e4d009e493801512d2002c000896b000e22f422486430fae1f64500802712ea076403888ef02aa351408d822e804f002c00a8969000e00044b588bd0892249c32187d9140200942f78f1d0fae27d448b808103b20e2c0388135026100964b48007000225ac45e84490c861f6450087e3138e245c41881e112cd0056005800d0402138c366892706aa14f400388bd129a02d4000896b093e32e47f480770ee1002e46c8007117a00944b482ad006a236400a802700162414006800112d6001c0818a95020e0c8415e82fb05de036200ac0270016241400388bd004a25a4006892700520a840238015007d00a600388bd12d200044b58449122e20c465780a500c1009e00388bd004a25a40058905001a0a4c3578015920a) (q (ReplayFast.packedGroup 4 0x3c04011896915be0b144a680110562037434e4005801600044b58007117a000c00686570012001446c8223129a27f405e400d80160024000896b0006126400388bd001a25a4100800f11b2001442e815d04863c043c8894d182e034a006c00b0012000c000896b000e22f47ae885d0206004c0368321057a2f5c50f800d00d1004e003800112d622f400480031eba217408184490c76063c477400f8016000c000896b000e22f4007885d04861b6c102400f801e0024001800112d6001c0368054801700044b58003120a002c0da8968801b0b8c147400b800e22f40048003000225ac007800b1df6253405a824e8017000c0048201124e10044828163000225ac24c891710621fac60e83550b261634141826f1d9a0492004c00112d6000c004800b0179002643f800112d6000c24c8007117a002c4b48721001200044b58003000e22f400589691eba217400a88d90576003448b887f106201f44b384490cb6123c1b388ef091215f4159808b002500560068009122e001c45e800112d621fc0058969106201f44b380310072196c27080138356025a006c009122e001c45e800112d621fc0058969106201f44b380030932112449381170c8a15f439085a3192e324c07287e111de196c32c828d0f2e0af431d8365029a14ba005c0030002) (ReplayFast.packedGroup 1 0xea00044b58007117a000c0068f6b0fea1bcc519800903d6245c418800510ba14547ae815d0152)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305422 : (runProg 6 (evenMask 217) (s2305422,get4 s2305422 0) p2305422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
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
  intro h14 h28 h30 h31 h43 h44 h50 h58 h64 h66 h73 h92 h113 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3885,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z995 u28 28),Z2028,(R Z2884 u64 64)⟩,⟨⟨Z360,Z3994,Z360,Z360⟩,Z1201,Z2329,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R Z597 u92 92),Z4070,(R Z597 u92 92),(R Z597 u92 92)⟩,(R (R Z1495 u89 89) u125 125),(R Z2487 u128 128),Z3501⟩,⟨⟨(R Z810 u78 78),Z4167,(R Z810 u78 78),(R Z810 u78 78)⟩,Z1752,(R Z2722 u49 49),Z3721⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3915,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1051,(R u57 Z2070 57),(R u57 Z2924 57)⟩,⟨⟨(R u14 Z446 14),Z4012,(R u14 Z446 14),(R u14 Z446 14)⟩,Z1226,(R u14 Z2349 14),Z3319⟩,⟨⟨(R u14 Z667 14),Z4103,(R u14 Z667 14),(R u14 Z667 14)⟩,(R Z1551 u78 78),Z2604,Z3564⟩,⟨Z875,(R Z1839 u44 44),Z2783,Z3787⟩⟩,⟨⟨⟨Z164,Z3935,Z164,Z164⟩,Z1124,(R (R Z2167 u105 105) u122 122),(R (R (R Z3074 u28 28) u58 58) u64 64)⟩,⟨⟨Z493,Z4030,Z493,Z493⟩,(R (R Z1309 u28 28) u30 30),(R u43 Z2388 43),Z3380⟩,⟨⟨(R u71 Z745 71),Z4125,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1598,Z2655,Z3614⟩,⟨Z917,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2806,Z3829⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3956,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1175 71),Z2267,(R u57 Z3117 57)⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4048,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R Z1365 u28 28),(R Z2459 u64 64),Z3437⟩,⟨⟨(R u14 Z773 14),Z4151,(R u14 Z773 14),(R u14 Z773 14)⟩,(R (R Z1654 u92 92) u128 128),Z2684,Z3661⟩,⟨Z961,(R u101 Z1939 101),Z2841,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3899,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1003,Z2034,Z2889⟩,⟨⟨(R u71 Z368 71),Z3998,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1210,Z2335,(R Z3232 u64 64)⟩,⟨⟨(R u14 Z602 14),Z4075,(R u14 Z602 14),(R u14 Z602 14)⟩,Z1527,(R u121 (R u113 Z2525 113) 121),Z3510⟩,⟨(R u1 Z823 1),Z1765,(R u101 Z2742 101),Z3753⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3921,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1076,Z2117,(R u57 Z3000 57)⟩,⟨⟨(R u14 Z452 14),Z4016,(R u14 Z452 14),(R u14 Z452 14)⟩,Z1231,Z2366,Z3327⟩,⟨⟨(R (R u14 Z678 14) u30 30),Z4109,(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,Z1583,(R Z2616 u49 49),Z3570⟩,⟨(R Z887 u50 50),Z1858,Z2791,Z3801⟩⟩,⟨⟨⟨Z187,Z3941,Z187,Z187⟩,(R u7 Z1135 7),(R u43 Z2189 43),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z499,Z4034,Z499,Z499⟩,(R (R Z1313 u30 30) u58 58),(R u43 Z2401 43),Z3386⟩,⟨⟨(R u71 Z751 71),Z4129,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1605,Z2665,Z3618⟩,⟨Z924,(R u37 Z1908 37),Z2811,Z3833⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3980,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1186,(R Z2271 u107 107),Z3158⟩,⟨⟨Z574,Z4055,Z574,Z574⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2463,Z3449⟩,⟨⟨Z777,(R Z4155 u50 50),Z777,Z777⟩,(R (R Z1658 u92 92) u128 128),Z2688,Z3670⟩,⟨Z969,(R u37 (R u7 Z1971 7) 37),Z2855,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3903,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1020 u92 92),Z2054,(R Z2907 u128 128)⟩,⟨⟨(R u1 Z389 1),Z4002,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1217,Z2341,(R (R Z3236 u31 31) u64 64)⟩,⟨⟨(R (R (R Z646 u69 69) u73 73) u78 78),Z4079,(R (R (R Z646 u69 69) u73 73) u78 78),(R (R (R Z646 u69 69) u73 73) u78 78)⟩,Z1533,(R u113 Z2568 113),Z3519⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z1814 u97 97),Z2762,Z3759⟩⟩,⟨⟨⟨Z155,(R Z3927 u50 50),Z155,Z155⟩,Z1092,(R Z2142 u58 58),(R u57 Z3010 57)⟩,⟨⟨(R u14 Z457 14),Z4020,(R u14 Z457 14),(R u14 Z457 14)⟩,(R u57 Z1244 57),(R Z2377 u78 78),Z3333⟩,⟨⟨(R u7 Z714 7),Z4113,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1588,(R u113 Z2624 113),Z3577⟩,⟨Z895,Z1868,Z2795,Z3816⟩⟩,⟨⟨⟨Z247,Z3945,Z247,Z247⟩,(R u7 Z1148 7),(R (R u43 Z2195 43) u44 44),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R u43 Z512 43),Z4039,(R u43 Z512 43),(R u43 Z512 43)⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2418,Z3408⟩,⟨⟨(R u14 Z761 14),Z4136,(R u14 Z761 14),(R u14 Z761 14)⟩,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z2675,Z3644⟩,⟨Z938,(R u37 Z1913 37),Z2821,Z3840⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3984,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1193,(R u37 Z2278 37),(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z581,Z4060,Z581,Z581⟩,(R (R Z1393 u89 89) u123 123),Z2474,Z3456⟩,⟨⟨Z794,Z4159,Z794,Z794⟩,Z1712,Z2692,Z3707⟩,⟨Z976,(R u101 (R u71 Z1997 71) 101),Z2860,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3908,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1028,Z2059,(R Z2911 u128 128)⟩,⟨⟨Z410,Z4007,Z410,Z410⟩,Z1222,(R u14 Z2345 14),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨(R u14 Z656 14),Z4093,(R u14 Z656 14),(R u14 Z656 14)⟩,Z1541,Z2586,Z3534⟩,⟨Z864,Z1824,(R Z2776 u50 50),Z3763⟩⟩,⟨⟨⟨Z159,Z3931,Z159,Z159⟩,Z1109,Z2161,(R u57 Z3014 57)⟩,⟨⟨Z482,Z4025,Z482,Z482⟩,(R u57 Z1251 57),(R Z2381 u78 78),Z3341⟩,⟨⟨(R u71 Z736 71),(R Z4120 u50 50),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1592,Z2647,Z3591⟩,⟨Z905,(R u37 (R Z1888 u5 5) 37),Z2801,Z3825⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3951,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u71 Z1167 71),Z2263,(R u57 Z3110 57)⟩,⟨⟨(R (R Z545 u73 73) u107 107),(R Z4044 u50 50),(R (R Z545 u73 73) u107 107),(R (R Z545 u73 73) u107 107)⟩,Z1341,Z2437,Z3432⟩,⟨⟨(R u14 Z769 14),(R Z4147 u50 50),(R u14 Z769 14),(R u14 Z769 14)⟩,Z1634,Z2680,Z3654⟩,⟨Z948,(R u101 Z1933 101),Z2833,Z3859⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3989,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1197,(R u101 Z2304 101),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨(R Z593 u92 92),Z4065,(R Z593 u92 92),(R Z593 u92 92)⟩,(R (R Z1470 u30 30) u31 31),Z2483,Z3479⟩,⟨⟨Z804,Z4163,Z804,Z804⟩,Z1730,Z2700,Z3715⟩,⟨(R Z991 u28 28),Z2022,Z2872,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3886,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z996 u28 28),Z2029,(R Z2885 u64 64)⟩,⟨⟨(R u71 Z365 71),Z3995,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1202,Z2330,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R Z598 u92 92),Z4072,(R Z598 u92 92),(R Z598 u92 92)⟩,(R (R Z1496 u89 89) u125 125),(R u121 (R u113 Z2516 113) 121),Z3505⟩,⟨Z811,Z1755,(R u101 Z2729 101),Z3722⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3916,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1054,(R u57 Z2074 57),(R u57 Z2925 57)⟩,⟨⟨(R u14 Z447 14),Z4013,(R u14 Z447 14),(R u14 Z447 14)⟩,Z1227,Z2356,Z3321⟩,⟨⟨(R (R u14 Z673 14) u30 30),Z4105,(R (R u14 Z673 14) u30 30),(R (R u14 Z673 14) u30 30)⟩,Z1580,Z2612,Z3566⟩,⟨Z876,(R Z1842 u44 44),Z2784,Z3789⟩⟩,⟨⟨⟨Z184,Z3936,Z184,Z184⟩,Z1125,(R (R Z2168 u105 105) u122 122),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z494,Z4031,Z494,Z494⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u43 Z2389 43),Z3382⟩,⟨⟨(R u71 Z746 71),Z4126,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1600,Z2656,Z3615⟩,⟨Z919,Z1905,Z2807,Z3830⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3957,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1182,Z2268,(R u57 Z3118 57)⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4049,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R (R Z1366 u28 28) u31 31),(R (R Z2460 u44 44) u64 64),Z3439⟩,⟨⟨(R u14 Z774 14),Z4152,(R u14 Z774 14),(R u14 Z774 14)⟩,(R (R Z1655 u92 92) u128 128),Z2685,Z3663⟩,⟨Z964,(R u101 Z1940 101),Z2843,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3900,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1017 u92 92),Z2048,Z2892⟩,⟨⟨(R u71 Z369 71),Z3999,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1212,(R u14 Z2336 14),(R (R Z3233 u31 31) u64 64)⟩,⟨⟨(R u14 Z605 14),Z4076,(R u14 Z605 14),(R u14 Z605 14)⟩,Z1528,(R u121 (R u113 Z2529 113) 121),Z3512⟩,⟨(R Z833 u49 49),(R u43 Z1773 43),Z2753,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3922,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1077,(R (R Z2138 u44 44) u58 58),(R u57 Z3001 57)⟩,⟨⟨(R u14 Z453 14),Z4017,(R u14 Z453 14),(R u14 Z453 14)⟩,Z1234,Z2367,Z3328⟩,⟨⟨Z705,Z4110,Z705,Z705⟩,Z1584,(R Z2618 u49 49),Z3572⟩,⟨Z891,Z1865,Z2792,Z3805⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3942,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u7 Z1139 7),(R (R u43 Z2191 43) u44 44),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R u43 Z500 43),Z4035,(R u43 Z500 43),(R u43 Z500 43)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2406,Z3388⟩,⟨⟨Z754,Z4133,Z754,Z754⟩,Z1606,Z2666,Z3619⟩,⟨Z926,(R u37 Z1909 37),Z2813,Z3835⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3981,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1187,(R Z2273 u107 107),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z576,Z4056,Z576,Z576⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2465,Z3451⟩,⟨⟨Z778,(R Z4156 u50 50),Z778,Z778⟩,(R u37 (R u1 Z1666 1) 37),Z2689,Z3674⟩,⟨Z970,(R u37 (R u7 Z1973 7) 37),Z2856,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3904,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1021 u92 92),Z2056,Z2908⟩,⟨⟨(R u1 Z392 1),Z4003,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1219,(R u14 Z2342 14),Z3257⟩,⟨⟨(R (R (R Z647 u69 69) u73 73) u78 78),Z4085,(R (R (R Z647 u69 69) u73 73) u78 78),(R (R (R Z647 u69 69) u73 73) u78 78)⟩,Z1535,(R u113 Z2570 113),Z3524⟩,⟨(R u65 Z849 65),(R (R Z1817 u97 97) u107 107),Z2767,Z3760⟩⟩,⟨⟨⟨Z156,(R Z3928 u50 50),Z156,Z156⟩,(R Z1098 u30 30),(R (R Z2143 u44 44) u58 58),(R u57 (R u43 Z3011 43) 57)⟩,⟨⟨(R u14 Z458 14),Z4022,(R u14 Z458 14),(R u14 Z458 14)⟩,(R u57 Z1245 57),(R Z2378 u78 78),Z3335⟩,⟨⟨(R u7 Z723 7),Z4114,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1589,Z2627,Z3578⟩,⟨Z899,Z1869,Z2796,Z3820⟩⟩,⟨⟨⟨(R u14 Z261 14),Z3946,(R u14 Z261 14),(R u14 Z261 14)⟩,(R u71 Z1158 71),Z2260,(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨⟨Z514,Z4040,Z514,Z514⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),(R Z2430 u107 107),Z3410⟩,⟨⟨(R u14 Z762 14),Z4137,(R u14 Z762 14),(R u14 Z762 14)⟩,(R (R (R Z1630 u30 30) u31 31) u64 64),Z2677,Z3645⟩,⟨Z940,(R u37 Z1915 37),Z2824,Z3841⟩⟩,⟨⟨⟨(R u7 Z337 7),Z3985,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1194,(R u37 Z2291 37),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z583,Z4061,Z583,Z583⟩,Z1447,Z2476,Z3458⟩,⟨⟨Z801,Z4160,Z801,Z801⟩,Z1723,Z2693,Z3708⟩,⟨Z977,(R u101 (R u71 Z1999 71) 101),Z2863,Z3878⟩⟩⟩,⟨⟨⟨⟨Z61,Z3909,Z61,Z61⟩,Z1032,Z2060,(R u57 Z2919 57)⟩,⟨⟨Z440,Z4008,Z440,Z440⟩,Z1223,Z2346,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u14 Z659 14),Z4095,(R u14 Z659 14),(R u14 Z659 14)⟩,Z1544,(R Z2593 u122 122),Z3545⟩,⟨Z865,Z1825,(R Z2778 u50 50),Z3764⟩⟩,⟨⟨⟨Z160,Z3932,Z160,Z160⟩,Z1117,(R (R Z2164 u105 105) u122 122),(R u57 (R u43 Z3015 43) 57)⟩,⟨⟨(R (R (R Z487 u66 66) u73 73) u78 78),Z4027,(R (R (R Z487 u66 66) u73 73) u78 78),(R (R (R Z487 u66 66) u73 73) u78 78)⟩,(R u57 Z1253 57),Z2382,Z3351⟩,⟨⟨(R u71 Z739 71),(R Z4121 u50 50),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1594,Z2652,Z3593⟩,⟨Z908,(R u101 Z1891 101),Z2802,Z3826⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u78 78),Z3953,(R (R (R Z298 u66 66) u69 69) u78 78),(R (R (R Z298 u66 66) u69 69) u78 78)⟩,(R u71 Z1171 71),Z2264,(R u57 Z3111 57)⟩,⟨⟨Z546,Z4045,Z546,Z546⟩,(R (R Z1362 u28 28) u31 31),Z2439,Z3433⟩,⟨⟨(R u14 Z770 14),Z4148,(R u14 Z770 14),(R u14 Z770 14)⟩,Z1635,Z2681,Z3656⟩,⟨Z950,(R u101 Z1934 101),Z2834,Z3860⟩⟩,⟨⟨⟨(R u7 Z342 7),Z3990,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1198,(R u101 Z2311 101),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z594,Z4067,Z594,Z594⟩,(R (R Z1471 u30 30) u31 31),(R Z2484 u128 128),Z3488⟩,⟨⟨(R Z805 u78 78),Z4164,(R Z805 u78 78),(R Z805 u78 78)⟩,(R Z1737 u50 50),(R u37 Z2703 37),Z3716⟩,⟨(R Z992 u28 28),Z2023,(R Z2880 u64 64),Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3895,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1000,Z2030,Z2886⟩,⟨⟨(R u71 Z366 71),Z3996,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1205,Z2332,Z3211⟩,⟨⟨Z599,(R Z4073 u50 50),Z599,Z599⟩,(R (R Z1498 u89 89) u125 125),(R u121 (R u113 Z2519 113) 121),Z3506⟩,⟨(R u1 Z814 1),(R (R Z1761 u66 66) u97 97),(R u113 (R u101 Z2732 101) 113),Z3724⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3919,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1058,(R u57 (R u43 Z2076 43) 57),(R u57 Z2928 57)⟩,⟨⟨Z450,Z4014,Z450,Z450⟩,Z1228,Z2358,Z3322⟩,⟨⟨(R (R u14 Z675 14) u30 30),Z4107,(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,Z1581,Z2613,Z3568⟩,⟨Z878,(R Z1843 u44 44),Z2788,Z3791⟩⟩,⟨⟨⟨Z185,Z3938,Z185,Z185⟩,Z1129,(R Z2169 u122 122),(R (R (R Z3076 u28 28) u44 44) u58 58)⟩,⟨⟨Z496,Z4032,Z496,Z496⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2392,Z3384⟩,⟨⟨(R u71 Z748 71),Z4127,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1601,Z2657,Z3616⟩,⟨Z921,(R u37 Z1906 37),Z2808,Z3831⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3958,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1183,Z2269,(R u57 Z3123 57)⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4050,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,Z1384,(R (R Z2461 u44 44) u64 64),Z3445⟩,⟨⟨Z775,(R Z4153 u50 50),Z775,Z775⟩,(R Z1656 u128 128),Z2686,Z3665⟩,⟨Z966,(R u101 Z1941 101),Z2847,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3901,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1018 u92 92),Z2051,Z2904⟩,⟨⟨(R u71 Z370 71),Z4000,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1213,(R u14 Z2339 14),(R (R Z3234 u31 31) u64 64)⟩,⟨⟨(R u14 Z609 14),Z4077,(R u14 Z609 14),(R u14 Z609 14)⟩,Z1530,(R u121 (R u113 Z2532 113) 121),Z3514⟩,⟨(R u65 Z840 65),Z1788,Z2755,Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3925,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1080,(R (R Z2140 u44 44) u58 58),(R u57 (R u43 Z3002 43) 57)⟩,⟨⟨Z454,Z4018,Z454,Z454⟩,(R u57 Z1239 57),Z2369,Z3330⟩,⟨⟨(R u7 Z707 7),Z4111,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1585,Z2619,Z3574⟩,⟨Z892,Z1866,Z2793,Z3806⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3943,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u7 Z1141 7),(R (R u43 Z2193 43) u44 44),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨(R u43 Z503 43),Z4036,(R u43 Z503 43),(R u43 Z503 43)⟩,Z1331,Z2411,Z3390⟩,⟨⟨Z758,(R Z4134 u50 50),Z758,Z758⟩,(R (R (R Z1627 u28 28) u30 30) u31 31),Z2667,Z3620⟩,⟨Z932,(R u37 Z1910 37),Z2815,Z3837⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3982,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1189,(R Z2274 u107 107),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z577,Z4058,Z577,Z577⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2468,Z3452⟩,⟨⟨Z790,(R Z4157 u50 50),Z790,Z790⟩,(R u37 (R u1 Z1672 1) 37),Z2690,Z3689⟩,⟨Z971,(R u37 (R u7 Z1974 7) 37),Z2858,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3905,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1022 u92 92),Z2057,(R Z2909 u128 128)⟩,⟨⟨(R u1 Z395 1),Z4005,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1220,Z2343,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R u14 Z653 14),Z4089,(R u14 Z653 14),(R u14 Z653 14)⟩,Z1537,Z2580,Z3528⟩,⟨(R u113 (R u65 Z853 65) 113),Z1818,Z2768,Z3761⟩⟩,⟨⟨⟨Z157,Z3929,Z157,Z157⟩,(R Z1101 u30 30),Z2154,(R u57 Z3012 57)⟩,⟨⟨(R u14 Z459 14),Z4023,(R u14 Z459 14),(R u14 Z459 14)⟩,(R u57 Z1248 57),(R Z2379 u78 78),Z3337⟩,⟨⟨(R Z728 u31 31),Z4115,(R Z728 u31 31),(R Z728 u31 31)⟩,Z1590,Z2639,Z3579⟩,⟨Z901,Z1870,Z2797,Z3823⟩⟩,⟨⟨⟨(R u14 Z264 14),Z3948,(R u14 Z264 14),(R u14 Z264 14)⟩,(R u71 Z1163 71),Z2261,(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨Z525,Z4041,Z525,Z525⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),(R Z2434 u107 107),Z3424⟩,⟨⟨Z764,Z4138,Z764,Z764⟩,(R (R (R Z1631 u28 28) u31 31) u64 64),Z2678,Z3649⟩,⟨Z943,Z1931,Z2829,Z3854⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3987,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1195,(R u37 Z2296 37),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z585,Z4062,Z585,Z585⟩,(R (R Z1468 u30 30) u31 31),Z2479,Z3465⟩,⟨⟨Z802,Z4161,Z802,Z802⟩,Z1725,Z2696,Z3710⟩,⟨Z983,(R u101 (R u71 Z2000 71) 101),Z2866,Z3879⟩⟩⟩,⟨⟨⟨⟨Z88,Z3910,Z88,Z88⟩,(R Z1044 u5 5),Z2061,(R u57 Z2921 57)⟩,⟨⟨(R u14 Z441 14),Z4010,(R u14 Z441 14),(R u14 Z441 14)⟩,Z1224,(R u14 Z2347 14),Z3317⟩,⟨⟨(R u14 Z661 14),Z4097,(R u14 Z661 14),(R u14 Z661 14)⟩,(R Z1547 u78 78),Z2594,Z3550⟩,⟨Z866,Z1831,Z2780,Z3784⟩⟩,⟨⟨⟨Z161,Z3933,Z161,Z161⟩,Z1120,(R Z2165 u105 105),Z3052⟩,⟨⟨(R (R (R Z488 u66 66) u73 73) u78 78),(R Z4028 u50 50),(R (R (R Z488 u66 66) u73 73) u78 78),(R (R (R Z488 u66 66) u73 73) u78 78)⟩,(R u57 Z1254 57),(R u43 Z2383 43),Z3352⟩,⟨⟨(R u71 Z740 71),Z4122,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1595,Z2653,Z3596⟩,⟨(R Z913 u66 66),(R u101 Z1892 101),Z2804,Z3827⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z3954 u50 50),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1172 71),Z2265,(R u57 Z3112 57)⟩,⟨⟨(R Z567 u28 28),Z4046,(R Z567 u28 28),(R Z567 u28 28)⟩,(R (R Z1363 u28 28) u31 31),(R (R Z2456 u44 44) u64 64),Z3434⟩,⟨⟨(R u14 Z771 14),Z4149,(R u14 Z771 14),(R u14 Z771 14)⟩,Z1646,Z2682,Z3658⟩,⟨Z952,(R u101 Z1936 101),Z2837,Z3861⟩⟩,⟨⟨⟨(R u7 Z343 7),Z3992,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1199,(R u101 Z2317 101),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨(R Z595 u92 92),Z4068,(R Z595 u92 92),(R Z595 u92 92)⟩,(R Z1472 u30 30),(R Z2485 u128 128),Z3495⟩,⟨⟨(R Z807 u78 78),Z4165,(R Z807 u78 78),(R Z807 u78 78)⟩,Z1749,(R u37 Z2710 37),Z3718⟩,⟨Z993,Z2025,(R Z2881 u64 64),Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z3896,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,Z1002,Z2031,Z2888⟩,⟨⟨(R u71 Z367 71),Z3997,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1209,(R u14 Z2333 14),Z3225⟩,⟨⟨(R u14 Z600 14),Z4074,(R u14 Z600 14),(R u14 Z600 14)⟩,(R (R Z1499 u89 89) u125 125),(R u121 (R u113 Z2523 113) 121),Z3509⟩,⟨(R u1 Z817 1),(R (R Z1763 u66 66) u97 97),(R u101 Z2736 101),Z3733⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3920,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1072 u69 69),(R u57 (R u43 Z2080 43) 57),(R (R u57 (R Z2929 u49 49) 57) u58 58)⟩,⟨⟨(R u14 Z451 14),Z4015,(R u14 Z451 14),(R u14 Z451 14)⟩,Z1230,Z2361,Z3325⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R Z4108 u50 50),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,Z1582,(R Z2615 u49 49),Z3569⟩,⟨Z881,(R Z1844 u44 44),Z2790,Z3792⟩⟩,⟨⟨⟨Z186,Z3940,Z186,Z186⟩,(R u7 Z1132 7),(R u43 Z2188 43),(R (R (R Z3077 u28 28) u44 44) u64 64)⟩,⟨⟨(R u43 Z497 43),Z4033,(R u43 Z497 43),(R u43 Z497 43)⟩,(R (R Z1312 u28 28) u58 58),(R u43 Z2394 43),Z3385⟩,⟨⟨(R u71 Z749 71),Z4128,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1602,Z2664,Z3617⟩,⟨Z922,(R u37 Z1907 37),Z2810,Z3832⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3959,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1184,(R Z2270 u107 107),(R u57 Z3124 57)⟩,⟨⟨Z573,Z4053,Z573,Z573⟩,(R (R Z1388 u89 89) u92 92),Z2462,Z3446⟩,⟨⟨Z776,(R Z4154 u50 50),Z776,Z776⟩,(R (R Z1657 u92 92) u128 128),Z2687,Z3668⟩,⟨Z968,(R u37 (R u7 Z1962 7) 37),Z2850,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3902,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1019,Z2053,(R Z2906 u128 128)⟩,⟨⟨Z386,Z4001,Z386,Z386⟩,Z1215,Z2340,(R (R Z3235 u31 31) u64 64)⟩,⟨⟨(R Z625 u5 5),Z4078,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1531,(R u113 (R Z2537 u97 97) 113),Z3515⟩,⟨(R u65 Z843 65),(R (R Z1813 u97 97) u107 107),Z2757,Z3758⟩⟩,⟨⟨⟨Z141,Z3926,Z141,Z141⟩,Z1083,(R (R Z2141 u44 44) u58 58),(R u57 Z3003 57)⟩,⟨⟨Z456,Z4019,Z456,Z456⟩,(R u57 Z1242 57),Z2372,Z3331⟩,⟨⟨(R u7 Z710 7),Z4112,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1586,(R Z2620 u49 49),Z3575⟩,⟨Z894,Z1867,Z2794,Z3811⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3944,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u7 Z1145 7),(R (R u43 Z2194 43) u44 44),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨(R u43 Z509 43),Z4038,(R u43 Z509 43),(R u43 Z509 43)⟩,(R (R Z1335 u89 89) u92 92),Z2412,Z3397⟩,⟨⟨(R u14 Z759 14),Z4135,(R u14 Z759 14),(R u14 Z759 14)⟩,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z2674,Z3633⟩,⟨Z935,(R u37 Z1911 37),Z2817,Z3839⟩⟩,⟨⟨⟨Z334,Z3983,Z334,Z334⟩,Z1191,Z2276,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z579,(R Z4059 u50 50),Z579,Z579⟩,(R (R Z1392 u92 92) u123 123),Z2472,Z3454⟩,⟨⟨Z791,Z4158,Z791,Z791⟩,(R u37 (R u1 Z1677 1) 37),Z2691,Z3690⟩,⟨Z974,(R u101 (R u71 Z1988 71) 101),Z2859,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3906,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1025,Z2058,(R Z2910 u128 128)⟩,⟨⟨(R u1 Z398 1),Z4006,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1221,(R u14 Z2344 14),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R u14 Z654 14),(R Z4091 u50 50),(R u14 Z654 14),(R u14 Z654 14)⟩,Z1539,Z2583,Z3531⟩,⟨(R u113 (R u65 Z856 65) 113),Z1819,Z2773,Z3762⟩⟩,⟨⟨⟨Z158,Z3930,Z158,Z158⟩,(R Z1102 u30 30),Z2156,(R u57 (R u43 Z3013 43) 57)⟩,⟨⟨Z460,Z4024,Z460,Z460⟩,(R u57 Z1250 57),(R Z2380 u78 78),Z3339⟩,⟨⟨(R u71 Z733 71),Z4118,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1591,(R Z2645 u123 123),Z3589⟩,⟨Z903,(R u37 Z1885 37),Z2799,Z3824⟩⟩,⟨⟨⟨(R u14 Z267 14),Z3949,(R u14 Z267 14),(R u14 Z267 14)⟩,(R u71 Z1165 71),Z2262,(R u57 Z3106 57)⟩,⟨⟨(R (R Z541 u73 73) u107 107),Z4043,(R (R Z541 u73 73) u107 107),(R (R Z541 u73 73) u107 107)⟩,(R (R Z1339 u89 89) u122 122),Z2435,Z3427⟩,⟨⟨Z768,Z4139,Z768,Z768⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2679,Z3652⟩,⟨Z945,(R u101 Z1932 101),Z2832,Z3858⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3988,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1196,Z2299,Z3204⟩,⟨⟨Z587,Z4063,Z587,Z587⟩,(R (R Z1469 u30 30) u31 31),(R Z2482 u128 128),Z3467⟩,⟨⟨Z803,Z4162,Z803,Z803⟩,Z1727,Z2697,Z3713⟩,⟨Z986,Z2011,Z2869,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3913,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1046 u5 5),(R u57 (R u43 Z2067 43) 57),(R u57 Z2922 57)⟩,⟨⟨Z443,(R Z4011 u50 50),Z443,Z443⟩,Z1225,(R u14 Z2348 14),Z3318⟩,⟨⟨(R u14 Z665 14),Z4099,(R u14 Z665 14),(R u14 Z665 14)⟩,(R Z1550 u78 78),Z2601,Z3563⟩,⟨Z869,Z1834,Z2781,Z3786⟩⟩,⟨⟨⟨Z162,Z3934,Z162,Z162⟩,Z1122,(R (R Z2166 u105 105) u122 122),(R (R (R Z3073 u44 44) u58 58) u64 64)⟩,⟨⟨(R (R (R Z491 u66 66) u73 73) u78 78),Z4029,(R (R (R Z491 u66 66) u73 73) u78 78),(R (R (R Z491 u66 66) u73 73) u78 78)⟩,Z1288,Z2385,Z3375⟩,⟨⟨(R u71 Z742 71),Z4124,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1597,Z2654,Z3613⟩,⟨(R Z915 u66 66),(R u101 Z1901 101),Z2805,Z3828⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3955,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1174 71),Z2266,(R u57 Z3116 57)⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4047,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R (R Z1364 u28 28) u31 31),(R (R Z2458 u44 44) u64 64),Z3436⟩,⟨⟨(R u14 Z772 14),Z4150,(R u14 Z772 14),(R u14 Z772 14)⟩,(R Z1653 u92 92),Z2683,Z3660⟩,⟨Z954,(R u101 Z1937 101),Z2839,Z3862⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z3993 u50 50),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1200,(R (R Z2325 u105 105) u125 125),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R Z596 u92 92),Z4069,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1476,(R Z2486 u128 128),Z3500⟩,⟨⟨(R Z808 u78 78),Z4166,(R Z808 u78 78),(R Z808 u78 78)⟩,Z1750,(R u37 Z2716 37),Z3719⟩,⟨(R Z994 u28 28),Z2026,(R Z2883 u64 64),Z3884⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
