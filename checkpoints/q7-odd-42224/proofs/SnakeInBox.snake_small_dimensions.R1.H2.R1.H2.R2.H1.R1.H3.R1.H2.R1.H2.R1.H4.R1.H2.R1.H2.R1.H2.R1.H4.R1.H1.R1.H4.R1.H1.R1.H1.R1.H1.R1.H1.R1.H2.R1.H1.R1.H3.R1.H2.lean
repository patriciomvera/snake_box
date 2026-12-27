import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2478454 : Store4 := (node (node (node (node (node (lf 155653) (lf 100616656707747) (lf 1925325) (lf 139654017663150)) (node (lf 10805715085) (lf 8781505959783715651750) (lf 122610110881943) (lf 1148553160883421374)) (node (lf 119307817394327) (lf 12550750362) (lf 53332690034775) (lf 3195229)) (node (lf 87046200935750735069642768) (lf 141300197744817) (lf 61029808136231) (lf 116560447045686))) (node (node (lf 11074084997) (lf 468396903785332744) (lf 15906611405) (lf 2023543)) (node (lf 115459056910483) (lf 3959873587) (lf 123709622493337) (lf 3350935)) (node (lf 120409073885339) (lf 8389140509) (lf 1144037465621479582) (lf 85772107743256)) (node (lf 123708011454609) (lf 46734412128261) (lf 57731273498665) (lf 138550948364346))) (node (node (lf 92919001325701) (lf 1400875) (lf 5704933395) (lf 16577650871)) (node (lf 17044108140563) (lf 279253416822489110) (lf 53332555817045) (lf 3326231)) (node (lf 2214846487) (lf 34638576148511) (lf 8302034753247350751392) (lf 109961632350236)) (node (lf 29139809902627) (lf 1026937276964839556) (lf 1925227) (lf 117661971955796))) (node (node (lf 385041) (lf 4228259887) (lf 46734747664404) (lf 140754468831452)) (node (lf 118208171548823) (lf 101717107974297) (lf 139103053766869) (lf 3227973)) (node (lf 12819095703) (lf 140200686117023) (lf 15772475619) (lf 126455112319016)) (node (lf 99517145063557) (lf 468418346611163204) (lf 7315693645) (lf 139653278580836)))) (node (node (node (lf 1204357) (lf 127005875298467) (lf 6241787981) (lf 974899)) (node (lf 11879456905) (lf 35737416622121) (lf 8191327264458147414166) (lf 141304224555201)) (node (lf 972865490711134344) (lf 4362559517) (lf 69825498701855) (lf 3211615)) (node (lf 123705863954589) (lf 1153027620231119024) (lf 4353927054535982366758) (lf 126456051843126))) (node (node (lf 13221798021) (lf 101716168335525) (lf 1712209) (lf 974903)) (node (lf 46732801122323) (lf 3959840787) (lf 977398781112287384) (lf 3326217)) (node (lf 1286173) (lf 1024029) (lf 53332689952801) (lf 102264782405656)) (node (lf 6644080675) (lf 117111747322053) (lf 7047258185) (lf 123158187999296))) (node (node (lf 110511187435657) (lf 102816082649251) (lf 14698586323) (lf 8389615707)) (node (lf 47830836387863) (lf 531458844581478422) (lf 53332555767885) (lf 3326235)) (node (lf 6375596059) (lf 69823216672815) (lf 9445746396616225063072) (lf 125354795368476)) (node (lf 3557105701) (lf 179227241021511) (lf 16040960235) (lf 138552693194836))) (node (node (lf 1433759) (lf 7449468967) (lf 120960776315090) (lf 572024230805094494)) (node (lf 118209782210711) (lf 106115288703145) (lf 139103322218709) (lf 3260743)) (node (lf 35736342749209) (lf 140200551866543) (lf 486445941139456068) (lf 102266661453876)) (node (lf 810740302977712260) (lf 128107668906183) (lf 130307833233612) (lf 2080894)))) (node (node (node (lf 872488965) (lf 1384489) (lf 7315497029) (lf 811091)) (node (lf 7674638256168252833928) (lf 35737416572945) (lf 9076798001593970114710) (lf 3187075)) (node (lf 972878685320454280) (lf 8389091381) (lf 12913288357382577635358) (lf 3211631)) (node (lf 106113677893785) (lf 1153027619828400288) (lf 9076870068535266394278) (lf 105565599039546))) (node (node (lf 22541666230281) (lf 97318121808009) (lf 1513254010118275088) (lf 7986798679)) (node (lf 29138736029701) (lf 1507509) (lf 14967087323) (lf 3244303)) (node (lf 6241361941) (lf 35738356244527) (lf 53332622835744) (lf 125354526933016)) (node (lf 11476967587) (lf 117111478853765) (lf 128108608659657) (lf 138551351017536))) (node (node (lf 900812294115631236) (lf 128655344099490) (lf 14698569875) (lf 8255266875)) (node (lf 47832447049751) (lf 855785096552431766) (lf 53332555702301) (lf 3309863)) (node (lf 3468267126628559306774) (lf 106115691405495) (lf 6778806307) (lf 98967321215016)) (node (lf 55528894308389) (lf 15436677319) (lf 16040943787) (lf 1753174))) (node (node (lf 2214731789) (lf 12819243183) (lf 1761367) (lf 572022031244836926)) (node (lf 1253401) (lf 864792845495992488) (lf 139103322218653) (lf 3244363)) (node (lf 35736342732817) (lf 9371810785588483047582) (lf 130307497435301) (lf 117659824472116)) (node (lf 56627600613411) (lf 8560226109437932765320) (lf 69826438324327) (lf 56627600613411)))) (node (node (node (lf 2483200005) (lf 26940786647049) (lf 15906513101) (lf 2023651)) (node (lf 3422740499) (lf 3691421747) (lf 123709622509769) (lf 3260675)) (node (lf 102815008792731) (lf 4362510365) (lf 140202699612375) (lf 3342703)) (node (lf 123708011454621) (lf 55531042054213) (lf 9076870067985174806694) (lf 123157785346106))) (node (node (lf 9740205143287027277828) (lf 8560118009301034123428) (lf 123159329734800) (lf 17114783959)) (node (lf 46732801187861) (lf 1499191) (lf 14967070875) (lf 3277077)) (node (lf 990879889489084556) (lf 35738356211743) (lf 123710025212065) (lf 98966515908636)) (node (lf 15235113123) (lf 125908377182341) (lf 128108541542600) (lf 126457259802696))) (node (node (lf 86321394720901) (lf 892977) (lf 46734814781461) (lf 140754468831452)) (node (lf 87421443301523) (lf 9076653869361651826838) (lf 105181121517887267174711324) (lf 3211583)) (node (lf 14966595743) (lf 106115691372719) (lf 13060772241828668530722) (lf 109962437656616)) (node (lf 55528894275589) (lf 40136939708425) (lf 68726792478821) (lf 138553498501216))) (node (node (lf 5435957257) (lf 16040452267) (lf 531476438915366934) (lf 1153061708850118878)) (node (lf 13745371906056) (lf 4501284809600976371738) (lf 139103053652125) (lf 3211601)) (node (lf 53328528744465) (lf 35738356162593) (lf 1062975421309026468) (lf 1474612)) (node (lf 56628540203047) (lf 876621) (lf 1648386740300103726) (lf 56628540203047))))) (node (node (node (node (lf 286725) (lf 127004935774371) (lf 1925339) (lf 1007735)) (node (lf 11879456909) (lf 1450033) (lf 122609976631495) (lf 141304359002337)) (node (lf 119309428007063) (lf 104466155389082) (lf 69825498701915) (lf 3277149)) (node (lf 87046201075363972919820304) (lf 141300197695649) (lf 4353927054535982596166) (lf 117659958689846))) (node (node (lf 13221568645) (lf 468400752277372936) (lf 14832738445) (lf 1040503)) (node (lf 15944596496403) (lf 3691405347) (lf 119311307448473) (lf 3178761)) (node (lf 120409073868947) (lf 434205) (lf 1843297) (lf 92369177608216)) (node (lf 8265006124671624741008) (lf 55531042021381) (lf 7047274569) (lf 109964048269376))) (node (node (lf 110511187370117) (lf 3959775267) (lf 6107619411) (lf 1144050110474928310)) (node (lf 30238247673875) (lf 531458844581576742) (lf 68725987057755) (lf 3195163)) (node (lf 4228128799) (lf 69823216705591) (lf 9445746397716005191840) (lf 116558702215196)) (node (lf 55528088969251) (lf 1630279) (lf 7449976939) (lf 125358553464916))) (node (node (lf 148437157003280) (lf 7449485359) (lf 50583239688212) (lf 2089087)) (node (lf 118209782161559) (lf 106115288719529) (lf 121510733455517) (lf 3342661)) (node (lf 14966579351) (lf 105015911309487) (lf 15504007331) (lf 1376296)) (node (lf 125906229469349) (lf 468414498119122952) (lf 139104127639781) (lf 1884262)))) (node (node (node (lf 1335429) (lf 127005875364007) (lf 7315529805) (lf 1007715)) (node (lf 11879587985) (lf 4362477609) (lf 9076798002144061571222) (lf 141304291885280)) (node (lf 972878685320454294) (lf 8389140539) (lf 69825364451359) (lf 3277151)) (node (lf 106113677910169) (lf 1153027620231119008) (lf 131407277777063) (lf 1490998))) (node (node (lf 1122313) (lf 92919941079177) (lf 53331750395977) (lf 8523800679)) (node (lf 15944596496389) (lf 1482805) (lf 1008925627905540248) (lf 3178765)) (node (lf 2214830107) (lf 11658900736126495391772) (lf 53332555735073) (lf 105563317338136)) (node (lf 3422871587) (lf 125907840344261) (lf 7047258153) (lf 125357211287616))) (node (node (lf 110512261177481) (lf 129205167055019) (lf 14295916691) (lf 8523833451)) (node (lf 47832447000599) (lf 105015777091735) (lf 68725987057749) (lf 3178785)) (node (lf 4228112407) (lf 69823216672799) (lf 1859683) (lf 126454307012636)) (node (lf 2751766533) (lf 179227241136199) (lf 15906726115) (lf 123159664394326))) (node (node (lf 11678236816) (lf 7449600047) (lf 118761551708356) (lf 572024230805094462)) (node (lf 963857191877664914) (lf 106115288703129) (lf 123709890928797) (lf 3342663)) (node (lf 53328528793625) (lf 140200551866527) (lf 486445941139456036) (lf 105565196386356)) (node (lf 1026913085091496068) (lf 128107668971721) (lf 138554371817676) (lf 1026913085091496068)))) (node (node (node (lf 1409359877) (lf 26940786663461) (lf 5167947789) (lf 811059)) (node (lf 1204243) (lf 106114751783081) (lf 123709622509781) (lf 3195139)) (node (lf 10404368998033204142098) (lf 483357) (lf 140202833862875) (lf 3244399)) (node (lf 123705863938201) (lf 1613893) (lf 8781695141208057757862) (lf 109963645616186))) (node (node (lf 40134926016521) (lf 128104984289445) (lf 123709085556881) (lf 7986798647)) (node (lf 46730922074117) (lf 12349513892) (lf 14832853203) (lf 3260687)) (node (lf 121506840682651) (lf 35738356244511) (lf 53332488618016) (lf 1245208)) (node (lf 15235063971) (lf 125907571875973) (lf 128108608659625) (lf 139650862661696))) (node (node (lf 1155085) (lf 401451) (lf 981902380739747986) (lf 2072701)) (node (lf 10256632915856673923090) (lf 1107989974287311014) (lf 68725987057693) (lf 3326247)) (node (lf 10805829787) (lf 106115691405487) (lf 7181492323) (lf 100066832859176)) (node (lf 55528088969221) (lf 15436792007) (lf 15772442795) (lf 138552827412566))) (node (node (lf 5435957261) (lf 16040468655) (lf 47834326425623) (lf 141304358887615)) (node (lf 13745439023113) (lf 864792845495894168) (lf 139103053717709) (lf 3260747)) (node (lf 53328528777233) (lf 1581121) (lf 1062977070778040516) (lf 123157382692916)) (node (lf 30239724216359) (lf 8560262138234951729288) (lf 69826438324271) (lf 30239724216359)))) (node (node (node (lf 4630683653) (lf 57727649128457) (lf 14832738501) (lf 2023635)) (node (lf 3025491222364862709779) (lf 3959857203) (lf 123709622509721) (lf 3285391)) (node (lf 120407194837147) (lf 8389140533) (lf 140202699612319) (lf 3252619)) (node (lf 106113677861009) (lf 46734143692805) (lf 1908841) (lf 125356808634426))) (node (node (lf 9740205152083120300036) (lf 8560118005452542083208) (lf 1728595) (lf 17114783927)) (node (lf 46732801122309) (lf 34638307680279) (lf 14698569883) (lf 3211543)) (node (lf 120956816408716) (lf 69823350956087) (lf 141302345474265) (lf 100066027552796)) (node (lf 1017906985415508131) (lf 954875284611965060) (lf 128108541542568) (lf 1638472))) (node (node (lf 112710479126669) (lf 892965) (lf 51132995510293) (lf 17181941996)) (node (lf 100615582834835) (lf 1107989974220062870) (lf 123709890978005) (lf 3277119)) (node (lf 10671579287) (lf 106115691372703) (lf 15504023779) (lf 116559507521576)) (node (lf 99517145063587) (lf 44535120453641) (lf 7315742821) (lf 126459138850916))) (node (node (lf 3288604689) (lf 12819226791) (lf 531472590289027094) (lf 1153061708850118846)) (node (lf 17593863946248) (lf 105015911211163) (lf 9298167940976811344076) (lf 3244369)) (node (lf 53330676293657) (lf 4362477601) (lf 1892455) (lf 102266795671606)) (node (lf 10847144907794660253730) (lf 876635) (lf 140203773485287) (lf 10847144907794660253730))))) (node (node (node (node (lf 286739) (lf 100617059377319) (lf 15705260236) (lf 974947)) (node (lf 14026940557) (lf 3288719401) (lf 118211661586583) (lf 141304359002305)) (node (lf 119309428072601) (lf 4362559541) (lf 69825498701911) (lf 3342685)) (node (lf 88521357631641) (lf 141300197630113) (lf 4353927054535982596134) (lf 123157516910646))) (node (node (lf 11074117765) (lf 468400752277356552) (lf 15906480269) (lf 974951)) (node (lf 29138736029715) (lf 3691405331) (lf 123709622395033) (lf 3211529)) (node (lf 981871590655615122) (lf 1024053) (lf 53332690051153) (lf 98966247473176)) (node (lf 1335331) (lf 11953868503918762827780) (lf 7047274537) (lf 116561118134336))) (node (node (lf 110512261111941) (lf 7181000739) (lf 5839151123) (lf 8523849851)) (node (lf 47830433718291) (lf 531458844581576726) (lf 53332555816989) (lf 3244315)) (node (lf 6375612447) (lf 69823216705583) (lf 9445746397716005126304) (lf 117658213859356)) (node (lf 3557072931) (lf 56630687899719) (lf 7449960547) (lf 126458065109076))) (node (node (lf 1302673) (lf 7449468971) (lf 121510599237843) (lf 69827243663423)) (node (lf 100615985488019) (lf 106115288719513) (lf 139103053766813) (lf 3211591)) (node (lf 14966841503) (lf 105015911309471) (lf 1053968771944571042) (lf 138549740404776)) (node (lf 125905424130181) (lf 468418346611163144) (lf 139104127590605) (lf 138553901154406)))) (node (node (node (lf 1335443) (lf 819750800968704162) (lf 5436448781) (lf 1007699)) (node (lf 14027071633) (lf 3288670225) (lf 9076770979996205891734) (lf 141304291655872)) (node (lf 972878684850667656) (lf 483381) (lf 69825364418591) (lf 3318163)) (node (lf 123708011454623) (lf 1153027620231053472) (lf 131407143297191) (lf 138550679928886))) (node (node (lf 22541666164741) (lf 128104447402149) (lf 53331750395921) (lf 8523800663)) (node (lf 29139004497941) (lf 29140413874196) (lf 6376104027) (lf 3162383)) (node (lf 2214830101) (lf 1564735) (lf 53332622934096) (lf 116558433779736)) (node (lf 3615787041520735256611) (lf 112713432342661) (lf 57731139051561) (lf 126456722931776))) (node (node (lf 110512261243017) (lf 129205167022243) (lf 14698602707) (lf 8523833435)) (node (lf 30238650327059) (lf 105015642742935) (lf 53332555767837) (lf 3211559)) (node (lf 6375596055) (lf 96114251527134608856825886) (lf 6913040483) (lf 1277980)) (node (lf 6778331173) (lf 127008023060679) (lf 15906726059) (lf 125358687682646))) (node (node (lf 1187857) (lf 11879702699) (lf 120960574963908) (lf 572024230804963390)) (node (lf 963870386419859607) (lf 101716973658265) (lf 139103322218701) (lf 3162443)) (node (lf 53330676293663) (lf 140200551833775) (lf 468429893160960036) (lf 109963242962996)) (node (lf 1368103) (lf 8560262142083443769540) (lf 138554371768524) (lf 1368103)))) (node (node (node (lf 2483101701) (lf 26940786663433) (lf 3984911095072614285324) (lf 679987)) (node (lf 1543675923) (lf 106114751733905) (lf 119311441764553) (lf 3227907)) (node (lf 10404369013426501156891) (lf 1024059) (lf 140202833862871) (lf 3285391)) (node (lf 106113677893777) (lf 46734412161093) (lf 9076843046387410583718) (lf 116560715481146))) (node (node (lf 40134926082057) (lf 128105521160357) (lf 123709085524113) (lf 7986667575)) (node (lf 46732801155093) (lf 1482916) (lf 14832853147) (lf 3293455)) (node (lf 87971467575436) (lf 69823350956091) (lf 123710025212121) (lf 138548666662936)) (node (lf 11476983971) (lf 125908377247941) (lf 128108608430249) (lf 116561655005256))) (node (node (lf 1946263557) (lf 401445) (lf 1744981) (lf 68727664902236)) (node (lf 10256777031044749778962) (lf 1107989974287310998) (lf 68725718556749) (lf 3195197)) (node (lf 10805829783) (lf 106115691405471) (lf 6913024035) (lf 102265856147496)) (node (lf 6778429477) (lf 1646665) (lf 1071986469458690218) (lf 126458870415456))) (node (node (lf 2214731785) (lf 11745452199) (lf 52232641372183) (lf 141304358756543)) (node (lf 18143619751945) (lf 1531963) (lf 121510330736797) (lf 3342667)) (node (lf 53330676293661) (lf 4362592305) (lf 1062977070778040484) (lf 125356405981236)) (node (lf 56628540153895) (lf 8560262142083443769480) (lf 69826438291503) (lf 56628540153895)))) (node (node (node (lf 4630814725) (lf 216195324652584968) (lf 15906480325) (lf 1859795)) (node (lf 10403111059) (lf 3557187619) (lf 119311441666201) (lf 3293443)) (node (lf 102814874558611) (lf 532509) (lf 140202699579551) (lf 3187075)) (node (lf 123705863905425) (lf 55530236715013) (lf 7047274597) (lf 126456320278586))) (node (node (lf 84122371432581) (lf 8560118009301034123400) (lf 5839167571) (lf 16577781975)) (node (lf 83417800140907063963435012) (lf 30239992635415) (lf 999920078253867162) (lf 3227927)) (node (lf 120957017759884) (lf 69823350956079) (lf 141302345474257) (lf 102265050841116)) (node (lf 1351717) (lf 1026932878649892996) (lf 128108541313192) (lf 138551887888456))) (node (node (lf 112710479093893) (lf 486415150853947404) (lf 50583239802948) (lf 17181941980)) (node (lf 118207768879251) (lf 106115288719541) (lf 139103322218715) (lf 3350935)) (node (lf 12819095707) (lf 140200686117047) (lf 15772459235) (lf 117659019165736)) (node (lf 125905424130211) (lf 44535120437257) (lf 68726792429645) (lf 1867876))) (node (node (lf 5436088337) (lf 16040452263) (lf 531476438915268630) (lf 1153061708849987774)) (node (lf 17593863929864) (lf 12752216234) (lf 8265136760400524181660) (lf 3342673)) (node (lf 53330676293649) (lf 35738289045536) (lf 61029942616135) (lf 105565330604086)) (node (lf 10847144912193109426215) (lf 181426532859980) (lf 139654017663206) (lf 10847144912193109426215))))) (node (node (node (node (lf 141839281831940) (lf 127005875314855) (lf 5436448837) (lf 974931)) (node (lf 10805715081) (lf 4362477615) (lf 9076798002144061571270) (lf 141304358772929)) (node (lf 828750302635278472) (lf 532539) (lf 53332690001951) (lf 3162463)) (node (lf 106113677910173) (lf 869299194036617376) (lf 4353900032388126785574) (lf 125356540198966))) (node (node (lf 13221601413) (lf 97318121824421) (lf 8707854109071898083468) (lf 974935)) (node (lf 46730922074131) (lf 3959840803) (lf 1008925627905638600) (lf 3227913)) (node (lf 981886983952621714) (lf 8389042205) (lf 53332690051105) (lf 100065759117336)) (node (lf 2617548835) (lf 11953940561512800755716) (lf 57731273269289) (lf 117660629778496))) (node (node (lf 92919001391241) (lf 58827831861283) (lf 14430150867) (lf 8389615723)) (node (lf 30238650343447) (lf 531454995955236886) (lf 68725718605909) (lf 3277083)) (node (lf 2080595991) (lf 69823216705567) (lf 9445746397715736690848) (lf 123155772080156)) (node (lf 6778298403) (lf 179226167279687) (lf 7449960491) (lf 1736788))) (node (node (lf 1433745) (lf 4228243495) (lf 990910679573217476) (lf 69826438225983)) (node (lf 118209782145171) (lf 101717107875993) (lf 123709890928845) (lf 3227975)) (node (lf 1318945) (lf 140200551866551) (lf 1876069) (lf 100067638165556)) (node (lf 125906229436549) (lf 468418346611146760) (lf 138554371817700) (lf 2064508)))) (node (node (node (lf 10872832132) (lf 1035923583082487970) (lf 6241755205) (lf 1007667)) (node (lf 14027202705) (lf 4362477585) (lf 9076798002144061472918) (lf 141304157438144)) (node (lf 7969822190145161576584) (lf 3959857181) (lf 12913153249393756520478) (lf 3195235)) (node (lf 88521223381137) (lf 9445602264933327044768) (lf 9076870068535266394310) (lf 139650191573046))) (node (node (lf 40134925950981) (lf 97318121824393) (lf 53331750363153) (lf 8523800631)) (node (lf 46731190542357) (lf 12349513892) (lf 4501428942933745877018) (lf 3211535)) (node (lf 6241394717) (lf 35738356244535) (lf 53332622934048) (lf 117657945423896)) (node (lf 11208532131) (lf 125908377215173) (lf 7047028777) (lf 1572928))) (node (node (lf 900803498022609028) (lf 128654538793122) (lf 14430134419) (lf 8523833403)) (node (lf 47832446984211) (lf 135801968320663) (lf 68725987057741) (lf 3227943)) (node (lf 6375858207) (lf 96114251522628260181950494) (lf 7181475939) (lf 138548935098396)) (node (lf 29139809902597) (lf 14362935495) (lf 16040943843) (lf 126458199326806))) (node (node (lf 1140957193) (lf 11879702695) (lf 120960776315076) (lf 572024230268092478)) (node (lf 963870386419851410) (lf 106115288604825) (lf 123709890863261) (lf 3195211)) (node (lf 53328528777241) (lf 140200551833759) (lf 486445941139210276) (lf 116560312827956)) (node (lf 30239321546787) (lf 7969930299079227113608) (lf 1957999) (lf 30239321546787)))) (node (node (node (lf 4630585349) (lf 57727112241161) (lf 14832771277) (lf 549504032302579762)) (node (lf 1812127763) (lf 97318457376912) (lf 119311441764505) (lf 3252619)) (node (lf 87421711769747) (lf 532533) (lf 140202833862815) (lf 3309935)) (node (lf 123705863938193) (lf 55530505183301) (lf 9076870068535266164902) (lf 117660227125306))) (node (node (lf 9740061028098951421956) (lf 6789194545579406164104) (lf 123159329734856) (lf 17114783975)) (node (lf 46731190509573) (lf 12349513892) (lf 14967070931) (lf 3326223)) (node (lf 120957017759898) (lf 35738356211759) (lf 123710025212113) (lf 92369446043676)) (node (lf 15235080355) (lf 117111747289221) (lf 128108474212521) (lf 125357748158536))) (node (node (lf 9887797112474236461060) (lf 401421) (lf 51132995625029) (lf 141304224653533)) (node (lf 10256777044239291965458) (lf 1107986675685179542) (lf 105181121531399715726917660) (lf 3277117)) (node (lf 12819112095) (lf 140200686117051) (lf 7181459491) (lf 105564391079976)) (node (lf 6778298373) (lf 44535120453701) (lf 1941613) (lf 1835104))) (node (node (lf 3288473609) (lf 12819226795) (lf 531476438915366982) (lf 140203773386943)) (node (lf 17593863946260) (lf 8254873627) (lf 139103053717661) (lf 3178833)) (node (lf 35736342700049) (lf 4362592289) (lf 1044961022799544484) (lf 126455917625396)) (node (lf 56628540137507) (lf 8560262142083443753096) (lf 1648378493627318318) (lf 56628540137507)))) (node (node (node (lf 2508919334607006007301) (lf 468400752277372964) (lf 13758931085) (lf 16510632146)) (node (lf 14161240211) (lf 3557187603) (lf 123709622493385) (lf 3326211)) (node (lf 120407060603027) (lf 1024065) (lf 1008928926708973726) (lf 3219847)) (node (lf 123708011454617) (lf 55531042086981) (lf 57731273498697) (lf 1523770))) (node (node (lf 92918464454789) (lf 8560118009301034107016) (lf 6107603027) (lf 16577781943)) (node (lf 1237015) (lf 34638307581975) (lf 1810525) (lf 3277079)) (node (lf 2214846491) (lf 69823350956063) (lf 9445746397716005191888) (lf 105563585773596)) (node (lf 2751766563) (lf 1026937276696404100) (lf 128108407095464) (lf 139651399532616))) (node (node (lf 112159850864772) (lf 3288719399) (lf 50583239802900) (lf 16980476124)) (node (lf 100615985504407) (lf 101717107974313) (lf 123709890977949) (lf 3178821)) (node (lf 14966579355) (lf 140200686117039) (lf 15369789603) (lf 125355600674856)) (node (lf 125906229436579) (lf 57729796874249) (lf 8389501029) (lf 138553766936676))) (node (node (lf 5436219409) (lf 16040583343) (lf 119311441748167) (lf 1153061708313116862)) (node (lf 88520954929289) (lf 12752216218) (lf 1826911) (lf 3178845)) (node (lf 87045020344130017658339344) (lf 141300197744825) (lf 61029808365639) (lf 109963377180726)) (node (lf 10847144912193109418018) (lf 1794253) (lf 131407344877742) (lf 10847144912193109418018))))))
set_option maxRecDepth 524288 in
private def p2478454 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11b2386c70705fd02461b382fc807f00fc048461985320b122c9c5930c32165a383c123001d1b7631a896a8d3f1b7434f46d38dba1b4a364c6dd0d911b0636e86c08d531b7435440638e1a018a003c70d000d1a6638a86988d9f1c6c36746bd8e361af2373c71b0dcd156638f85588e031c7c44046938e3e1a4a36ac71f0e011ad638f86d48d5b1c7435646b18e3a1c1a2acc70f0ab1018e35a80628d5b1ab4031469d8d62018a003c69d000d1a6634c80068d3f1a7c00347f18c6a1fc2402c5a11009010e25180429137167444d488b8542222a41fc2e3107d243e13c890e92db18f41e6858e92d710f4065847891df0f3447746b38d66018a44cc00711321aea4b4c6870fad259e31187e88d271a4c003496583ea08824b1c76312c316ac3ee411f823e003a4afc4cb0ca91a2e291868a8377157c0dd495d8c2615aa4adc6450ca916362c682da92b313fc3364957801e255608e82fe8ddf10d42a043fd87fa17dc377871f0e21254e14a82930716061c0354951896219f24a7c5ab0f55253603580df0215252e05a88e4929307443ee49478b9a0bf24a2c3570fd1250e22c845c8d971b2c03149418a5a0f5c23b493f8ab618f42cc493d8bde16620bfc06302fe1b2e356871d0d95123e193874c8913122430d848e927718f41e6848e92730d543cf49378d221b7a084c0bf0056042236dc34d0db6018a359c7150d6524d623a858692670c443cf478f8c461e3a498c299116d24be25a82fe925b189c314878292570bbc1c84929887a117222cc61108b215b2493c16100d512ce25984b1090d20f61c5839102c220f2492c35b06b201aa491c1d503921d7a490c9210b5e168c3b049218eb216943dc491f852a20f248ec63b0cf9246e1b6836f00d52466071810e922f10f41e2847a922b18a43c5491383aa1f72488c43d08f522a62ef87dc89f7100c27d4045808a22a2487c5d1049d24360f285749217047409b4909809608f2280c4430a0211da483c6450cd91b8638d86e0920b032c07c4903818603e2353c71b0d4d240631b85630c3d22be32e865b096622ba420c2e3108123fe27b88fd88da11bc22384aa8deb1bd41fe4303849e0c0a47dc299058d23e630d846691ef111c24a846891eb13ac24f846e908710bc1f2427b85ae0b5413d884291e718742cc48f1816a03f2477c04d07e523b6265845e91d7183422f48e9818e030c34b48e783a2212a469c39911a52396156861508bd238e0658635058923861e2858691bf05bc29946af8d5e018a46ec46d07260f8a46dc20705a5236621e845e91af0b7415842af85d20aba46ac0e705ad1e3e314878e8de31bc41fe48d38a9a15a2468c17b01ed233e2b6861108c123361cc8462919705bc464c03501f9231e0c8813c918b038c17382d4918716cc2ba48c1816a118245fc0ff046d080610082d28de7072c112469b87fa1a6c37948bd806a03e244ec55b0b6622722bbc8a103ca08ec2ba8577083a008c1dd48bb81c60b5a45cc55b0c7a0f342d88594916f18cc0fa82c2916b16840fa821e916707d42d38220914f138445348b186a20bfa457c4210b9a1012456c19b052a0bbc1c748ab85d60aba1a7c063069e1b6e35987150db522a60f2823a8117022c03548a7889211b2452c55b075e16c42bb48a3876a1012450c1e5077215da44fc0df00d522760ee85748087010c1d883f28ddb022c139806a8d231a4437683fc913715342b548998e3e1a4a44bc3d30b6a0f3a13fc5c90c0209fc13c82fc912b01dc03a837c9127170c2e285689123057c25c8520911f10f423c4671831e06160c2806a8cdf185423046038ce2180c337488d8c12183c336488b8c5e0d0c162488990d201aa443c3af0ae52216342865a9107157c2ba48818dde0ff243fc3070f4121f618f87d890f70da41b5806a90f31a0c43bc5150c7219f243ac2ff023201aa439c68d0cb921c619682fe90df0474007486d89ee21ae223846890d304641b282fe86ab0d4c1aa48678a0a19b2432c15310bb0bfc180815710b9218e1b382d490c30d7c1b0806a847f08f40d7823e90bf0d4416a485d84ee01aa42dc55b0ae5216620e841b0cb11ba638a86e890af19ec3f44855879a18f42464853801e2146225846a8b1b1634340484f8f5a20c43d5484d875e15da425c299055921261ae863b0cf5211e314884585320b0a1aac35500d5210610288409087055c035484186b20b4241fc293040a08f241ec29300d520ee0ee800e90730bb41584837894a1f5a41ac43d08c11b0e38f86c29067133423148318a9a16742b6419f833e1f5a417c44b014120b6251810c90570bac17687569053178c408482780c60ff4357871f0ddd20962758468904713dc32e4821888e123240fc52306e6198c346481d899a05d4297481b902a112c30f48198896003a40bc5050a5d20560ef81e7001d204e27b865e90231794202480f83ea1612406c44b08d1202e031803b0d5a1c7435148098c66161430982c68d6f1bac350c0630d421ada0c5c18b033601aa403c4d30a5d20162a68803839a15aa400c0090fff00340f54697800e018c349871f0d5d1a5600386970d291ff627087fb89e610123fcc39f0fef001c1fe86950e361bc20c4c197031201aa3fac1db03c2003a3f9c4e509f210123f8c0d10a0e0ce43f7c4790c2a0b123f6c3af08cd1fae3ee859d0fc5) (ReplayFast.packedGroup 6 0x34a507c64d104d0f861cb83e0941b02fc2444a0b8ac2187a504c4e108d1281e3268668940b032c471861508f1280e05688ca934707444d14a01878611f24ffc6150c0e1bea4ccc4c1099226621ddc02907751b8e1d3869f0dc527f60ac851e93f7138432e49f9832a0a541c849e1878a27824fbc55b0b29122e05f84ff091527d620283b9114d27ce23685710cbd27c616382c30d32052c35f80d493df1a4c37283c693db09d44f641d983b20ab24f6c1b5049d27ae32787a093d31b9c37849d1805a02ac07e489f85ca249416982d50416227a2edc5db13a1279e17082d693cb0a8c152869293c7032c16449e18b4e278430988b693c318cc0fa858693bf07d411149dd8c5a141433449db8bbe200a13ec27d041927662e2861693af114430f49d38ab61f8a4e8c54f100527360a0814d0a5d27161348263043d270e13183fc9383153c2b449bf91721f8a1a0c2a1018e0d024d3c6110b0d264e37885510d291c26384879e930318fc2b182090b2125de1d181d3119d1c2618a870892e70a8445b48c980f603f241ac43f08b917ce2f9866a903f05ac06380fa81e703cc11043a18aa20e82408c55b0b6215d2384c0050ec51c0e37f86950de700b437946ff837e07bc10f46fb858625cc16246c783e60b0a002c0050fcd1b160b780f686830d0416240c1814e030407b40058f8e001432e46c390221f7234dc28d04491946313888e89af11e405f82d4800b00143cf441386960d2435743a1838615aa002c0050e650d1e0de821e84870aa412140c5843e00541114005937200140628113060e1eba17cc22501ea0df2062c52305f2198c3118347006205e407d828d018a16ac2d785a50d1a235c3dd87dd0fc61e2c15083430586032c0f688b90fa10d1e33180b313ae1a321a2c03504410cce260852e866315542c342f9860e272a062c97b044900164dc8005018a261415340c5818a0a9e3f482478d061f5a10dc409080e118a062c0c50c0a181c23082a9048e272c0b582a7066605ac1be88c901fa270410c821b0a62197c21885d70df615ac37083a6848f031430382a90c4e26bc12389ca854f00b407e424782f6232419886ad0d661bdc38584310a2214c2062c9af018a05ac46480f701fa052c0a680c1028e00b4298852f099210c437d86f90d2a1c041538651048e0be2062c9cb02f60314198c28906620df2062c17b01fa00b446488d102f626bc35686af0d661a7436f86f70e161afc1a282a9018a194438043458c2a10f422080d7065e25da062c9af08c20aa43808431074e14c42a785110c2e0314153869484cb0e9c41a40058c46193c1a38005066a19b433589c3061226fc40f82170bea17cc132850f0e121b0c38082a90c2a11044e242a988be103c2304265887a20d422f840f04871a6c38184d6842f26fc35686b30dfe1c2c287843d106a117c20784d6800b00144c28216800b001410bc7af02271a243eb40058c460d1c32789af042e232407b80fd005a25e400283450cd6266c13285f302260be430a82a70552117c34f8992822726bc04b80d70d761b0c3808113099220cc2038532800b193c35789d10d3a1b9c35986bf135e001406b843d0a0a11dc30b86690afe0f22002c6af000a11044db84610c2e0e7c2a78700842f188c4d783470c9e05bc10b83450cda19ac29385f504ca17cc131846308be1854220898102261b14363869b0742104c2088695037e097210bc623135e0d1c32786af0d3a1b9c10b861505420a9c154845f08c21a4c264852707360e8c38089cd0cd217c44d342178c460d1c32786b30d7e1abc361816f135e274c308843d0882044c4ec80d7117a03e40168693037e275c3d187a713b6085c12181ac93b706fc12181ad03da07c43d688b90f56233c1cf856b0bb61c024ecc343116e26024ebc97913ab235c3c549d3935e117c30b84c90a4e1c042e2866893a30a9c1548692939f04bc22f46018c7a16c430049cd8d5a1acc36f86bf074e000401680d701f1272e3d789c98d0a1fa24e3c7090a1d27160898980868f193c4da834701ed270e148817706f927060b4814d01ed26fe21f84ad08bd26f633189bb8a461a324dcc30d0ef1226621e84411132035a1a3c64f029a0d1a4dbc6ad0d5e1b7c349844108be118420783a6936b050c0a2866c83071b2c0c1493d83da24f24d9c2130ad926c636781fe935f10fc260845e868f0d1c33643ab875616c42b949ad804a07aa4d5c5e30cbd26a649b83a4934f0f2423b49a5867a0cfc34e49a38a9a16842b549a188621a4437b499f8c9e0cd4433499d815e133422f499b8c9e219a300c3cd0ab622e42c7827d0c0208342e481af0ae9266605480bb0fed265e1cc856c932b13044c9c4c90de92646217842b130d219e3168866931f1a7437383c8931b18cc0fa85a10a9a161a4c5c5ad0732233a4c4c1b30c3d261e2818509104d2616018817901f9026e22080c30135260e220845e9303193c33582f904ca171c4bfc0630e2e17da4bec61d090d25ee0de82b492f30d0c31782a1111625de161897383e625ca4bac8e30dba0cb427f867c92e707bc47449718736118a35bc1ef037e08821e5c6b7079525be0e6822492d718bc161488182b60274077471f8bf615842ea46758a9219d42a0448b8912122c31e83d08e3b157430f471b824222c238ac29d053e1a52387c421083a)) (q (ReplayFast.packedGroup 6 0x24ce30482070c420b6c074c0e90f5d1f2e31387cb0f4d248e18b87a48903120457c47fb8bc615e228cc6250c4e1f3a240c62915fa12043c586090c42081c1718a7512651206314878b0c4218244b38afd15e21f9c171820706ba0b442238685160e19f428c84810ff611a2424c55b0c3d1f2e31386250c4224b43e782070f951fb627b874c8fb3048420247d586ce0b6a3e5c3050f2e0d9c17f8a4d05b503a605f80e88f0b113c30f46098ec62bf44b3860906ba2452304cafd0c12259c343887715e11826304848f12ce18a4313862515fa18843f687d50f961e143ec835d0d0a212433e85fb0a322a6c20247ed8c121fb430388ed933a1d32304c7d70fda182405a860711d9182658587ed016a182449182ac9617259c57e87e70d0a221432e8a9b0bc627e2584c7c906221e5257acaf50fc92c1618887968fdb1fb43e34af5864e1d2a3f6c3250fd9280e218852c8fdb259c3f687e715fa2c0c155860912922bd43a647ed92ce2bf458287e70c52189c3128afd0c422c243f68a0296131a1458487d50f961e141ae88490cfa17ec28c840494071eec501874c961313cc2f28658960f17ec42447ed8c4e18943f1855b0b62221c3e88829088e13843f64b058fce2c0e34288229603157c30f43b789ea0eda57fc4e90cb92bf618b87ae95f70ec42374af98c4a1f8a57bc5af0f75294e24a844714a52bd605682ac95e7282c2024af18c4e1f4250fca1f10912bbe0a580fa95db07b419682d0895b14cc256851095d70aac55acab50fcd2a96552878c95d304d409e84b5024d2b9e18b83250f610ede1db846e95cb24bc20240e9816a2342022c5b30089013e48f838101d20b42022c55b1076011402747ed892a1fb2571c4df097b113425e4197832e04f2570c78d0f0213dc39d44098a5e10242984adf8f9229843a748c58c82231256ec02907792b6e34f86ea95b30f1423b4ad78d2e0b1a098c131025a14ba525c2d314960b4256ac2e515a706441c34ad18bae09724e7c12d139d2b3e0da820c959b02fc23e4acb85c20ac2564c0390d4e1a724bec97d0b312b1e0be86a0958b07d416049ff8d26104c4ff4ac388e6161a560c2ff06fe0ac255fc3990add2af610782da957707441104ab9812a0b1a55bc2a501860b1a4b5c2a112d527e6272840492a727e41aa8952956b0c6c3bc44b7896e1eea164c28303da087a160c2c90c120b02559c5bf0b292ac62e4861f0b320f342294aaf8eb616ac3e14aad887a032c23d46058c2618141614aab81521a4a4d8c9b113492aa620783fc954f025434b4aa586361df24a4c76312921de2551c64510cd2a8614c88e2953f16843f14a9d8fba16b43dd4a9b8cb6108432e48438066210a54cc1370276020402f496b868625aa27dc40109f52a5e05a845e952b02cc4bb46cd814e260a0ffc6930d9a07fa549c4f10cb92a460ef82b4951f19b41358668951b05e401880fa9517018c38b4a89837a2712543c12105fd249e0ca8059027909c61c8838b04e202244934a858fc20cec3c346cb85ca0b520c0c6cb03012a0e44688b694d32984234496f8b5a25ba52ac2990c6607d416345ed824204ea25ec1210979026e053809a8bcf179c20085ec946718b453447ef8c6a1fba502c6351409278e3198a3291a718d44f1457785c62952022c0450aed22e62d888b881370a9404d459f8b3e234a52ec63b14b90eae2ad83aa90cb019443248d58c822352538c64114e12a060da820e94ff1a844ca4a7d817e29ee0b3810a94f3021c0284a53875e11aa518c0cb0d891c360f582b4896f07d4518416582ca12dc29041238246003400484030e1a294c180435386a6093a53bc2070c7e27da53ac35105a5292e3208a4c808b16dc02249f78b6627da11dc5e30cb5013e525804f047529ce102836305a5254e4a9838894e3113c073849094df10bc0be853294db10bc29848e18b3e15344704a6b885e0f9a1cbc397073a1fda534c50510ce183423b4a6791221242532c6450cd1298e229861e94c313d4271840494bf11ac234841b07792976102836d05a5269e4d3847a949b02745264a5586a20b54169820514aa0a54035815b1161296e487868094b312fc32e4a578dee10c252ac187070d294e13b824e94a30d441c44a4f8c5e104c35785090cd929360ad80ea87d316441f485988a27144c33e402380460f02525c239011208ea41dc1e5107529261e2862d0a0a160c3058668948f188c19d866c948b054c04545978c7a16d41e6859694870bac15840b981722362262c4c50a0614ba4c9c54f13250b6617782950526249403580df05b120b606d882c9043038c32084971041290626285030a59227e31f889e947f0b9c06f810e947b15842c84187830e06540354a3b826e04d4211805e9173156c45c827d12d924ae0c8892a943f0d7431d838b0712287c3764a3982ce03da51bc07900ea14c251ac9a708ed046e08d84bc946722dc0fa86130b091a5e0f981ef0d2d287625f8a1c946318cc06583c508f618541634a2f93ca1aba516c5d903861fda48bc6330196245a515c0f91453029c05986928147028c34a4a2793ca0b1a512c61b08d5288e25683fc944312fc2344a1f82b219f250ec39308d9034e04a80d29437182c32a4a198c7e082416d4a1787321e6a1ddc3bb0ae5285635686ab00ad283e3258a0e942710f423b4a118132) (ReplayFast.packedGroup 6 0x255408e8873026a0c0427c837094cf040c2cf4789863e1f9a2cfc63d0ab6167c23f861e8b3f18f4533457782061e0c3c0849d0efe15dc3c383990b5e167c4bd87618a12140c1cc856d1112182c2a784c90a4e19ac380837d138a0a44357459f8cda182c4bd856c8aef0ad40f381df0aee167a248caf5092211c428284a707aa2c143b087ad0f8a1e2419d8a47143e2cfe307864b0c9a132430182c3166f07cc1fe4b058922141457a82f1160a1df43ab87a503ea169421e8a8312d6223c19687910576255459787ab0a9a2c6630b86650b092c1657a8491161a2bd40788b3706761e045828b19167b250c3c64b0d8a0a1d4c3ad833b16192cde07887b8961b291c30782c31472160430144238602108c1b8c27700be01941b847b98a0a219c519888d0c1a22dc23c8b0d0f01124657a82f1020612443d687cf0f8a12743dc8921166e1f6c15a81bd157e22242eb84bf0996197c3f24b37856a079c0ef800f060e1a1c3ce449195ea124459987a3093a1e9a599c0f1166612743c1875d166b169419d8b3a96671dfc3ac833b12422cea248caf505e2040c1ea8491094d2cc619d83350ef5124657a84910efa1d5c3d281f512d61e443438b2f166a1eaa597c8150569124657a80f10922186c15a81bd165e2cdc599875b16621d7a59bc33b150a2cc43c04b338b4e2cec3c0878716630e644184b2f965e2cc40f381df0b4e2cec2cfc00f060e028408e877a89230f541e88af516662cdc3a9875b0ebe0cec1cc84910b3e11742eb84bf0996197c3b24b3795ea2cf419d8b36967b2bd407885a7166e2cee0fa88b7158a278c152888d0bea142406a86bb0d7e279459cc6b30522031259bc7810f0e2cd61cc897b10612cce15a81e703be299e533800e931707d44c54a67889e299c0504b31856a079c0ef8307001e1d54343c44f0d0d2cbe196833b066a1dec4abc2b503ce077c4ab4a5f94be00a423543f3809a0ebc2db83f2965b0e4c2b74b2b887611a2566c5a3078a2b32576c68d0cba196c2728828959b2b345764b27946e088a585c4bb08a528464a18995887a2504494485383ce077c429489194222a9218cc3190ef10596448816505fd16862a685a113b51e563ca87c08dc301fc29842658ffa1d0a069ca390a0a194421e8b0d067e0cf45828375099213040698a3716162c9c41340d3898213242d283c50a0a089411181d1039e1604334864b132a1bc436086e101a60992199c50306652ca60d7800e933f049c09d4795933e1e52576c4770c1a18443368aed0b0d0616020818f030a041a593c5f113b92c9618d87bc831f011c0c74b238ee20c6c3e94b218cb62a6c4a3840480bb0924125805c831f063c08349598a0a1f4240ec81d0e99124621d860d12b2124258fc2fd05a62a0613a8a80963b14b44da8b1b80fa05fa58cc4cb16092c5e51b8224962b283c30b4b1386461cfa588c9dd0afe185a107c85f0809060603a8180836b06d41074b0d887a141443386030c9619342fa8b0d161f0df420489a105120f141fe4b0d82da05f45854777862e1dda585ca0f0d660aa435f80d296130c5c3b749a186fa1024298829113412c1e18b877080bb01740074b05867e141446c86510a5e034c0be86bd134906d616d81b505f92be620d865e841f0b6c17e8275041d2bd65658af28e0b02fc32840b9899a02e20b9c17314d90fee382871909b20fec2fb427b820209ea579c9990f5d2bc6325897e954b14bc20484c10e01284632589dd10ce171419f8a110c2d28e62828a12943f14144338a33125214b4325864d0792101c4f44a17864e1f9a4ccc3170ef1262e145821e92cf1384279846515e5250e25f887292671a3441148c187320744460492391121f7a48ac317060e1da202ec40509f2017409e48c18ada22244c588978a9e15444cc48898732250c466485f8bc61f56346865a8f970e6c22e47b382da14ba3c7c8290fb901460328157020e0086010805086c72a3c1fe86688417222431f820b06c60b6a365c7f3026d09ee082818f04f514662b185188d0f0474050467789ba1012027c6290f16013c57e89670c420d7457880e30d95182602d813c8c0f0f2c1f242d9840e0b622cbc0e310bd15de227800e8a3308242ca403d807a0442242c04900d503a628f8680809f1ccc310804f01d2189431489670d0e15dc28c87890a2a12122bbc6290c4218240748967009e1a1c2bb8515090a1e2a2bbc621125a081c1ae82e305a512161ae867c8903166444b8590860b17ec2b0859881d303a4182862915490c16074878f009e1a0c314877d06322a4c39d40e995ce013c304862301e203a434187cb10ee0d9c182830f8d062a4a182c30f06320c1439e40e9862e1eca027c6090c42259c312862901d2013c3c482e309021f9457a83110aee1e72240c685143d013e24086210c12259c31380e9122a081c1ae82e314ea0b4405f8a1f0d0a2c2405a8485009e28e41c34485960a1f4a074c7d70c4a03a418b87ac81d318a407483170ef903a624089670c0e0d9c3ea860901e21f2c24289670c12081c31085b5079a165c2ca86770c3a03a424847d58f4a0c143ca46078c521e2c240893312450c3e3c8830f0e7d1216078860912ce1f2c3d780b50c12081c4b386070c4205ec182848501ee02fc3ea88c1142e1e4a242c609040e259c310855b13ee1e7c3ea84850c3d))) (q (q (ReplayFast.packedGroup 6 0x2cd40e187770c7a0f3427080bf1276215427f861d111a180c49e82c289c318f416082c503da183c446866b09fe17bc4be41659276059442a41c39612040c57680f103860dee19d876d0f6e21140e888e70a5202a405d829106f61a5c284874a83872a7407881c2841f1a1c597410395ea1e2a069c0d302061d1c18e87a88207040c24b84a301a62bd43a0877d0eae1cfc3d387a30a0a05cc3ac834b0692083c19487b0841f1e9c3be820f0f561e1c43986a10e32141425f84e109e614b4202842b0b82283c2fb89dc8f0f07d4470420f90e61384279820e8eb314140b987ef10ce2234301877f01a20b0c134875389a2283a3a0c1030946125c0698af50e821e1c3a9875d0eb2141419d8175148e183c16187f106fa05cc204825f141d1e1e57a8103092e128c06987410f0e05d43e887958a0a0cec523860d0c96193423b8b0f0c051e1e0ba87830a0a14bc4038b3c8e831cec39b87450e820cec28289e10ee5040e08187a901a60c743a34171852205c41be410382061eba3bfc66d15062234301852d0c961934161842b166d040e0698103063a1cda3a1c16d158d040e0698103094f1d34226c3210fcd040e069810306762bd4078844d08e2141425383d5126a1d0c0ba874b8676291c325864d1341113606987d102060cec22681750b1f0a2c1be444d893a040c07887410b5e069424e87410b5e040c3a5863d0e860cec3ca874910e6156c30f844d09fa1a3454d410395ea0c7439d40d381a61ea4081887c81a71ebc069849715ea040c2c7859f8ea61d743b285050b3d163e2bb858f0a0a0cec24887738fe2219c519888d0c06192c326831b0585163e24b87d08aef0c7c3c6431b83e615dc0be8b0e820724cc0694027804e0ef2069c0d302060ac43b983170f51034e3b1810301a6163c18d82b10ed50c6e57a877d06920d2c3d2812901e20c6c24e87a70a0a1a6425f84cb10e61ec234cc52f163614b218dcae70f4a1e8c2d788c115da1eaa069c10315ea163c19d80d305621d9a069caf506761e0419e833f01e20c6c1ea849d0f06141421e80d311210c6e19d878106361e343bf85af11822bb43c3458f82060ac42c7468781ba1a1a2cfc645148d163e57a80f10b1e1df43b587a512621a641ea849d0f4e28e41e486e70e26167a34cc84503e607b449887ad0c321e9409484a70f4611c42d788c10f561a643d886450996257c483866b139a170c2f78991127e14cc1e1884302fd1a663d2884503de18640e4884b015202ec34988730d761f122c7caf50b1e15ec34c83d5093a23343c0876f0f821414523864b0c9a21143f889a103e6253e0be8576919b1274447489795b60f22447c3d50af625bc58346998d322c223e2c4bf139a035234cc699153a16bc3b68aed16491ae60e8839911ce222444b856c8d332ad457a87c501e21a643b68619108a2bb43db81d111ce21cc29480a9017612fc14889cd0d2d1a6609480f115da070e18b8775128602f61cc8889119a11740e181d308821a6435c80bc8f8b0c5c3b3458f95ea03c42c783d5093a223c49a87b90f8924d63dc896e911f2ccc3e7458f92422bd43c584a708e203c459d8776800329bc4e686af0d3a2c1435e800101a9040e08187d684fb16542c781af04f912460fa85a515062b143028934834b0cec0fa88b715062b144f182a3054a05342fa80d50d761afc59c869282072bd417884910af606943be87570f4a040c25387a707aa14144478a3901a20f2437387130b3e0cb41a18349057e1e444c78a370dc225541118b2f129d1b8603d86e08b3f1414433888d0c06192c16181f30bed040e57a877d020612743d185af0f4a167c1a187910d0e2cbc3d581cd11122afc25f84cb0bae197c3d8459f8b5e1e942bd859f0f561e561cc81cd0bb622242b684c90982182c3028b370cd5167e5978009001a167a0d2c763092215ec57a80f1034a11c428284a707aa1e5419d833f067a1e0421e8891911e28e41e4898f0dca1bac0be86c111211e560d28471094e1e542484a7f85860b140678696943f2a9c22f47958af60f544b787c688471e5415a81e703be003c08e8955026a108c09b496f9472219c1e4864b0c9a287c37284c90e01069657a82f10206069419d833f067a2cc43c187810d0e12743bf85af165e2a1414581cd0bb625bc444803314fd299e1838792834b124457a82f114ce06922bbca4715e2180a0d2c57701e2069425387c10f9a0f54559c2b5037a248e14585288d4f0e8c2b645298b560df410f822502da05f40f9869d0d4e00e40098976834b15dc082849d03490f8654e8a47120e182c3ef87bd039a265a0d2ca9d056a06943da87c312461f0c0de857b03d6158c0d7828b12de176c559837d043e00cc28185090a5207cc41383cb07c1248e15a81bd0af6009409e8135097e12d4145831f0bb629bc1be821f0f9205b40f681f309f20f2c20285611566261c29483e0834b0ad449181bd153a07ac0d28563035e0a2c1be821f044a05b40be81f31566149c3578b05005e004c00b88cf0f6d2c1634989e508820b1404a845e956718f430185ef0c3e11fc2cc4923856a06f454e8025027a04d425f84b515660c7c49187bc95672a7431e84f9080a1584505847f0516087c0f68ab2954f223429782c3058a05b40be8aa694cf041457a82b503ce077c533800f060e0c7c3cb87d306e3) (ReplayFast.packedGroup 6 0x912129c2df056100460088a1480af0cfc19e86ad0d5612fc19a832d0166015c122c79f03fb0bf432f824115a1035e257817d02f60cfc19d86cd066614bc299850503fa10b4147807900e603f407d80d70d761c04514824504ba175c3ea41fd82f614bc33385050a661b3419e833f0676269435786bd0d9e035c46880fb016628a4129828b10160f744c883db07be1174122855703f9094e0bd833f067a1abc366852f0a0a0cec4d286bd01ae234451480fb0d421bf436786670a660cd41968253081a102c12e824105fa1e7a129c987048a155c218803507ba0f6c1ef845d03fb160c30a81fd0359026604c861682fb05f410dc31d0e9905f6257868d14b205f20fbc3070f3d05f60bd837d0a5e14cc27f850505160c1c14387d102fa1e7c4c88397097a1704361865a82fb05f40bd837d0a5e1414299837b06661b3430383f9080e086c22e80b30c2a1834308866b04c61a7418d880b04a61af434a80fb035a07dc06b460788621be437b87010d5a192c2f944bd89ca12f22d9c6a1130e1bf4501458584ce16122cfc5e50cbd14a6231853301fa01e410d83dd086200ec35486fc8a4f0e8c38a44fd946e03ea279c65d153624bc27e44e1873e118a257c0010e6512460e0889889170ebc42988a4889b1134488448980661a5a000c0010fd1113637283c8884715743fd4411889228221fec70f0809000600087ae872f16a44444001933220e4000437b8a121eca0bec17d06fa01fc29943478b661f8a000c0010fad069619d85a509220692178c5a7078a28d2132c827088612ba107c48b0cd9000600087ae81a70bf4178830080032bd406980010b3e15dc078839702ea0cec1a34175863e1f4a000c0d30002083c132875d12661cdc0ba85050676291c307860d0c96193416187f108ee180c29882690b020c6e2fb83fd0e3210b43504265841e0cec0698317000203c41cb837b04ca0ad40de8933063605d443984bf102e1f4218dc7450e92141443385ab0c06182c325864d0635099618e887309ee115442f826486f70cec3b883478a0a1dca107c00115ea115410742138052003a107c65310e60c7457040d386f6034c18f876481a70dec00080d315ea15dc226820e80c3084c030420f956a1d3410780f1072e111c19d82b514be104442a83cd068d104618f87e4841f083c1f0c31f10fd0dee00080d3063a0dea1cbc33b09222cd21bdc86d0e990dc6054898285e30574092421583ea16942c4880907862832000c0010f5d070e22d8103932615b205ec1f512d5000618e874d02060cec57a8001017a1d6c3ae8505161a167c508896e817b0004081833b15ea03c405e81c30f822a8c3e441c392b20cec4838a83111a1f4c3638214817b2bd400080bd02060cec07881c30f821414433860305e2182c325864d155e1f0c15a87b9037a0c6e2b5856d138a10441fe42f18f82141443984bf0a5e059c21141c3800202f40818af501e2070c17885050f9a0ad42d5833b037a1d8449140938126003a178c33b0cda2a0c44686030c161834325864d058607cc10a87cd0b5605942798a1e842b180c336864d0c9624d4279899483872bd419d81c30a0a0ad40ef81e7001e0a2c183837d0f2e059c1b8405f80ca017a000c0010ec5074e0be828f06f9070e19d866d111a180c306864b0c9a0b0c4398269097e14b4297845d080e1d0c37a416583a61a9a000c0010f8d0186307861305460a944ae866b0ada170c1cb400188e202f4081833b01a603c459a800105e201840e1831b09fe149410a406185e203c42388b350676059427f8503042a0f5429287e50fb619144af85ab00c108562818471166a0cec54e82150f7a1edc322895f00c3177433585d907fa1a444e1806103e61a8c01cc223018a00e210ac50909fe0cec238821505860b0430782a5017e19ac06a84890d7e0f0c42182b515121aca0b2c471166a0cec483888d0fca0b1405f816507c10bc60788471166a0cec10782f109c20c6c27f852485e311c4078820f03860bc43de830b0f250bc62848b35067616bc178431b8fca0c2c3ce41c38676241c4f58a46800303c40818471166a02f419d80d3038600041ea837b09c213fc18d8525879a0d1c49d431b88e22cd419d831b0569138619d8a47111a180c32782c3058a17bc3ce81ed017e18f41e688f310a90dee1ea833b01e211c459a82b506360f340b28347817e138218dc1bd12461f6a000c33b00021edc0788ab280032a7423880f1056a06f40008509037a2a7419d828b0dfe0df410f852703e60c6a000c33b111a180c16182c5138a07bc4a1800083872bd40788471166a070c300820f060e1e720e1c47101e2083c5338b35067616bc0e1850905e30bc410ac1f303de0c6c293852506fa0a4410a8606863729bc00086af058a279430a87ca85e30ad4145834683870cec4a1877e817b040c19d8af5038602f43ad875d0ea21414586896f148e192c3268845132a180c13484f2817b070c0818af505e2034c078831b017a2c8c282865114fa1e5218dc33b0f821dbc28287f11466219c3dc88450c06192c326831a817b040c19d81c315ea03c42948aed153a0dec34387710eea02f428288670f722cfa343c33b1262211435c81f30f9a14143f8894f0f2914a619d8af501e20f544478935166a1f3a279c4c907f9070e55a8763020611c419d80d301e2)) (q (ReplayFast.packedGroup 6 0x1a943d0817710f600ec07d42458c760b6c340806f0b160fc2120c5570c3d085e24c86ee82d312fc54b403b80da00ea081c245056103a612987628023004419e405d85321e2a029c17b0fad004618b87790f12004402e832d01d2148c304851300a613ca074c32d048e1974252863b00a613cc26e850f0f1501763c48011060e0c3c238832d08aa163410b879f0c7621a4543805c81830c3c3eb40118ef2004410d405386120cbc39d4011860e1e7c008863b065a0c7c3c483bb08aa2a1c434805300bb05a40744053865a00443c4831f07760ddc1ba824100a6099c1298a870ec60ce44bd821e80a7014c1b9832d04a62a1c15c805d00da0d3c0a5814f0672030407b80b3056a102429781bd097e130422d865f0206251c36143398ec613844b080f5080901764348a8712aa0bf407881a300ba01aa120c63b048e142a008c0110c721f42008c79f065a0c7c3c483bb0f161e2419682ff02322a1c17e837706ea0dcc19b833904821a0428f850b048e0ac417e824101e200441794241921e06c415a401185fa090417f8119150e255409480f10d0213fc29784bf0cbe175c4a3840501ea10944f681c7002201b40d1813c838f06e400781e10569004635784ff0a5e102430f84830b321fac3ee8aa50a9e27042b5845b038e03f407b801111d2075c12e43bb8d0621e454983bb0e8a0c243cb40578c760bf417f8a4d013e0b6c02b86868acb159430f45138c760cb428986090cfa13fc40e87d68c1310f44768246894b19ec32e89510949144e31d8683065a144c252867a8a17142c33d416985fe0bf404f8168842f10f4196837301e2091c3c5899d065e1d343cf8955042d13ce21e845509e61e644ce873c8b1b1e7c32e865b128e1fca2a8c5d104f217fa287c32f065a2c843cf44a595361292285c65d0cb617243f944e18ec6166c2d2896315ee1f8c2ae85fb12d9129632d85c9080910fe0d18ae887771f4c3418a9b0cb6197417e85cd0ced0cfe26484e0867b014c3f442f98c4e284a124c249049a10140c4806b09de1822178c90f05131a3c33d421785620ad43fa82f28357079c15a4171950e255433d82fd08a605a648781b90c3d04e631d8200813317444f6406185e60ac2029c31d03ee1d344cc87890ca605c431180530fba01843b18099023a035e3fa82b4813313c432f82ff06021cdc13b85e9084a04e2030c62300a6148c2d5828b039a0894018806105f20df40be816901ae19ac4e2821680c30a2c31185ab039a0894018821f0bb62a5419f833d06ee018404c8551074206ac2f08617087e209a04cc33f067a1abc4d2833b0c4628a4367869501ee15342208098834b06944c9856d145a15a20b8c1710f110606335866d04d2085a0b8c3170ef205c43b181e3056905c618e862300a61d3427889ab03ee197c414828b02422a1c196837d02ce1b2a0a6c3bb0ae904b6565878a800f1f1c3ee87490e961ccc00383170ec6033641c877880c3182c507839f0bc215a2003c7470a46001c3c585ab0c460734145821f06fa08940f981410301001e3a387330c4616ac29181710f1604b4003866b0c06183c305864d058a0b0c0b2814d03e61acc385858d0a1d001e03086230b5605c4307860b0c960b14161816503e607bc2fb87190e2e1a84066800680c3188c030866d09fe0a243f187bb0fa2129417842898c4616ac3368171087a14344e7837d0512018c35787170bee153c0b289e50c2d06962638834825b188c0d240618c4616ac0b88399025a0a24030860f0c1626cc16140618c4616ac335866d112617dc38c86a1029a142c1628061058104b61be812d025e118a3a5c33b0f161d263998acb13311d1e311866306e60004029872c8e871c044e383628e831414502473f8812295c29840a5889606d443480ea812f029404b80f68e6f1734180471593da0b6a107c64f041e222a384c02708dd1bf62218478873b0e741f146f9877211ba367c33d1361122601784888c6717742b441498ba606e42b2409f813e2c2a0a0c141136a183c16241478292051c44682c48a4b158429242158c660852363c0bb15551aee2d48abe8d4f16d435345978c82165a2c6c63514fd14962018ab082fb19140be42f18c5e14920b0c63105e101be31d858c802301bc008405182c2014235cc63f10911aae10887088d5318b451c42d98c7e0b62353c49d11dd1a3602788fa872f18c41cb459785ca165a343c63b0c3d186602786188a3318ec43143058c6e0c1220fc63f0a31009e20f80268c0f09d456745d993ca0b120bec64b0c9a18340be459f8c8222ea2c1cacb0e65155e2e5856482ef05a40bb4139831204e2257c0350445045e42c83c081cb039408b80a0885b011c088440d8366003a1efca770fc50e5e21e8ad886f70804007428f8c7e236a0bbc1770d5d0a1e0ef888280a70dcc57e80530ef1098e00e8462848b1e3416f876480a725ec331837300a61e22121c0350b5e08920fec5d90ca903d627c859e81af19b4301860d0c96193406b80f502fb090c47540d7843a089413485a512fd014e02987d680af174c4f6405382fa12bc579800101ae0dd426684bf00ae0cd419d832d02f61e7c03681fd05fa197c15a805300e601bc4a381b10a6203ec4f6824f0a0a02fc03481a3027a1cec3a2864105b5015e0bd84c9099a12fc19e833f066a0cb402b80fd0022) (ReplayFast.packedGroup 6 0x156c4614197809a125c17380e302190626027829b0c9e185a06ec44f01ba12320bdc843104e1abc2158693005e0f9206ac2c70586052c06a4159815a28c20a9c0cb087a11ec36e82c711c607bc0fa81f3029e263c1e4803114561b9209dc2a106822b5a099c0b312e1049e2d384ae823f191c0fe41038a0a11f2072c355128d03660068563079a298a052c9cb104502461ff84030bd1021e06c8106810b10f43288477019e225a040c47908ee03444c7406f8cd2180c1308a0e80bf0e642d488cf015202ec02d888880af0cbc4b9403b8562021c17082df010218ec15a865f010a01bc05285cb0b9a187c04884470896017c0c4803b005207ac0d782db06de015c48d403b81020ad4037865f05c2029431d85cb0c3e1734048805f0896111c042865d0d0600ec47e405f826e04f40bd802500bd0296052840480df0204042865d0d06197c170870f083a1094223844b11fa04f401dc03b00dd029604080850cbe0ffc2f44085856a03d44d5808513e5021e46b808701ca0d9c4ab408785c20b7c040863b010e040c08f8367056a0bf417f895510d22a1c09980a504922934007820b004a065a08fc8d701c9021e0408087088e11b42348495004e04cc08f800d00160ef41ff813b027a054c093411f810e111c040846d023e00a415a415785161d8a099c08108da0d9c15a868712aa00a420640878c76021c0998989056904ce1708087010211b423484ab0762047e16f870c810f235c22482b50c7603941b382fd10d206c428f8a5a810313d4271863b023e111c04384050e3a0202043c63b09ea0ad408f84471312138c202871d010e003a08fc2b50c76235c099836f023e05640af8163026a20bc16d8025165104ce46b863b09c613ac28f811f06ce13dc072411f89d604ca043c4f509c6101415a802500122b2c275863b11ae111c30f85cf0ba60244043891b03f210fa043c2b50052111c23584950012019415882b509ea138c27584f70c76235c20280250c3e173c2e9809115d2047c14440818012003415a825303d500ee47a836f06ce18ec46b808104f6068c01d846d00af05ec02b403b8c76119415a89890075020647a88d7010211ba037c8f50c76235c043806f08d611bc224851f0267020433e408784a623d431d88d702aa054c0ac82db0cfa020415a813b035e26b2040c4f70d1d01be037863b04f6062447a88d70346021c04683f10102147c22484b108d9020612985bb011a021c122406f8c7609ec0c488f507a606740408a19026611244fe806e8103235c0ab83671236020407284f7114e267a0cec815114906260aa80ea826723d423584950075047e1b7836704a604cc08f8027077a0ffc27a813b0ffe049a08fc36d06ce0b8446b811e82670db41b382e111ae00a408fc18911fe03963c487b1062a1e4201dc2b105c20ad401d84ab14bd00ee129811f05620b8446b81330346023404383d3007603942dd83f0826718ec034836f02aa2af2072c4f509c604cc08f82b5056218ec01480e5033a070a072c0e5001d00ee31d811f038e0ad415882e111ae11b41d48029072606f431d861f0076174c04881db0fbe20c43f241db83b60c2c42741db8f3a20c43cd41c789ee090432f411f85620b8431d8a0b023e12ac534411f8c76282c15a82b105c2235c5308a0b08da00a41d4803b880a00ec0d1811f00ad070e007863b105e1014165861f0b9e1a020cec51f080615920bdc44b0892049a000c19d031600020bac627078a168c2c3417185ba0b4a08dc14315dd040e2238493104903b654585f881d304dc06bc05710b9026627185ec810b112420240538c3611b2008c011067900ee28d811a802307dc4cc803b010a0d9c31d84a50d06014c00880850b1e03a2042c21b010a05ec3eb830f007502164cc837301e20184008837d05620ad40de81e303b608a411a87f50fba096408e895511360c041b487e3121e093c31b8a3c807700ec253405b899213040e1403b87c22bac3bc803b002221f40bd805b0c4218e431d81750aee032c46880fb0fe20b04162837d0166225412f8a2e80b70dcc078805b056a0ac41798367012206c4178405b88aa0ad40ed87f5023a2554180836910f6015c27d824e80af04ec0408136807700ec1b980f100ae18ec030405788aa03c41b982b105e60d9c0488869150e092448786810a2a015a01dc0f10076186c31c863b056a03b43fa403b8422021402d84bf09de137c20282b50562078c0f081db045208d4007811d12aa0c0433985d30b22187c21d844f08ba05d418f803a80b7115402d809901ad00ee31381030fbe1f941d1803a81af255417e8a8708a6071c30f405b8a2a016c06b8189042e21ec43a40d786d20bf413c868080b7016c04cc36903120ad409b81e103b621ba02dc51515c60bf417f868104f2026408c85d1121e062403584050bfe002c219805b1202150423f89f70bce0efc2134085810a035c26f84ef080a11540b8817506ce0ad40f081db001e047418085d10cf213fc19c40d789be13bc20285150cf2173c30f844f01ad0216184845501e205c41b48367031221ec04284a9086a151427f817506731b742bb408590f60da40c480850ce90c2643b83690a2a062443d8545010b021409e41f98a3a1a02076c11d12aa02841b580ec82ef286c2b5403b8196004447182c1158a176448b82a103f2)))) (q (q (q (ReplayFast.packedGroup 6 0x1f5a0d0c1a10fad06360c687d689bb13743eb44db89b61f5a249c4930fad126e24d87d6893312643eb45158a7a1f5a21ac4350fad144e29c87d68a2314dc3eb450b8a2e1f5a27ec5150fad139e27387d689db13b43eb44eb89d61f5a0c9c1930fad13c627887d689f714d43eb44e98a761f5a250c4a10fad12d627487d6833306643eb449f893e1f5a245c5e3110d0eae2f283aa865f0dbc1d8832e87cb16bc01a83e488cf20c445983d9131910b60c58205117e2102213c36b14e91076381822300621a72201c2e905610ff60cd842c877b128c24543bb93a6187a06ec3b101b90e0610f81ed0e0a279a1bfc49507750d4e1718a5106a222c41c5829314890c060c5810e832f065c1698820855f0d5417f42798c0e0d02137c2ef0702247c120c0df05a108e61c382ff0232247a0aac2e7051d022e1c5826f02aa022a0dcc2ab0ace25240db82ab0ace25244258763084e0aac2b38949037215344cb41b981761d8c21382ab0ace252403bc1f50532013c1638931029622d455d826100ee2b220dbc0b5109506ce1e183b1155a1f42069c22104aa088a02cc2790f3e012c3d7805901a613bc0728778835715143eb40e5801a13ea069c0d301ca003a091c7e7056213ca072c44b0e1e17aa025c79f0f5e09e402c80d30ffa1974072861d0246012c0d583a703662b02025c1230c3a1ff432e85d7009606cc180835305fd06ce38383fc8097159c0d981b703720e9c17e889b06aa0e041bf8949047208dc02582de82471f743c7855f0246003a072c2790fd21e7c3d7805901a61ff407287dd0f1e048c00782af04821de2157c123165d03963fe86230842159c0728733055e1de40d583b70fa2141446b878b0e82032c2018349069611f40bc841d077a0f544c744038a0a148c3a080cb06920d2c23e847902f2263c21d83d50956119a0d5c5d703550abe3fe84210e66159c31185d70bd2075420e889b076e1f4428282af0f160d44458824907d30dac5268714855f032c23c843b08d903963fe8a430ef2159c2f48323084a231c3a640d38fd2175c20185cb0b9a09243c5894701ca0cb403680d30f1e1084157873307d2123e521877887d318bc0ea889b076e1f44282884710ce180c305860d04d215ac2d48080855f1084124878b055e1de40ea87410fa2226c1dbc44706de187a157c2490f161d043e884470c3e0dbc0d5c80511361d8c0de82ae81a71cdc069811d0a15034e3f3800f0bce0c94548877880b31ebc0d58059080600241db83e901a510863eb811315fd0fa627b8420876f175c3f383e90ef21fa432283b7084212fc32a4421924e03921dbc48f0fcd01660d587af076e016417e4099884212d4202405987d21de41aa8a170e9a01644938099084210121f4c00909f50ede3fe865d05fa0dfc1aa892704ef0ac4127c74d03b70c8c3bc41ab8f5e06ac2e687fd001600242eb81db07fe109420e878f13da243c127806904ee0edc09282fe876f197434483b7027a11b40c883830c3a186c47f82b107d21de40ea889a83b717343fe81db0bd106ae3f385e7035613ce192877884f309e43cf44a7894e0e8a13cc7af06ae13cc3bc894709fa09e42108ae489fb13f4285c50b0e99143e45587328a170ca43f344fd86ae255427dcb2f0bcd13ce3d783230e9a13bc1ab8685128e197421089f889df0c943f344e1839a1aea26fc0e305ca042a198c3c70661130638d874c84830ffc0058241096f0c8c3a644b18a1226d42974487892a121a257c0ad0d8912a62d2898a83f315ec0fc41498af60522253c57b0aa106760ce87e281b303643f1428f851e1f8a245c48b0fc512362bd8b1e8903259c3f141b58af606d213ec27d0fc511fe50587e285b30b643f14305860a1f8a23dc6b90fc5107e20f87e288d71a9c3f1443f89021f8a219c57b150110be29287e2808b01143f144278af62a7a1f4c3e90fc5103642d87e2881322e43f143f3913e1f8a1d5c3ab0fc50f8640887e287bb26043f143d38e3e1f8a1e8c6010fc50f362bd8920877f22743f143bb90aa1f8a101c2030fc5082610487e287630f343f143a98bf61f8a1d3c5630fc5081e10387e2874718dc3f1436f8c7a1f8a1b6c5b50fc50dae31f87e286d316c43f1434f8af617fa1a0c5990fc50cf62c987e2867316443f1432f8b2a1f8a187c57b0bf90c2e2bd87ea861315843f142f18af60f4a170c57b0b750b7e2bd85b885a715ec1e842cb8af616f2162c57b0c850a2610f8077044109ee01a896481ef00d412188b301ee0882133c0cb0c52238c163826703ea263a0bcc17909f9076605881d884f31a1432e425b8e661d8c3e884b70f15094e406800e846b013407182351082062a124c35105f904060c581011081091625183f28483048454c415b82b6247a11ac49d123108a6223849708d1085e1c9842283fb1924261865481ef097c1e540af899a18a405780fd01ee20cc4d788eb0a5e07f41ee8079018e005c20383a70dbe1ac435686910a220d242f9420b952a089410f803103de27fa0fec4cd11bd07e656582ff05fa094c5408a4a83d70e441c5835b123d076e4d589f4838f229c20241c3931e11f20d1c42f0a5905ee12c825b048501fe0bc80310a6601fc11241758ade28744ad41618b5e189c0fa83c502c205d428085890a0e184c2aa85530c0a0b1c13580cf02f5035e08e80d6833b) (ReplayFast.packedGroup 6 0xd241a58629035204ac132c07d0fcd087617c892907ae14b2095c5050256299210cc6dd09961cd207cc6290a0a000c15d807d06961f243ad872d02e616bc01a80cb01f203ec0bc8479058e14ac22283e700361a5a0d6c2eb15a506a603e8505035218a453287e68353000c1a1879f0cc601f434587e700060cec3d7866507aa0cb428284710c52155c3b18081057605cc25f84cb0986133c3e3836305621714175861709562caa0b9c00306920d2c19d85050c52256c297802f0a5a170c0bf842b01961bf4413412b8c8a1414269880702e6256c296812b0b8610ac13241a38526062a08fc5050d5a1a8441386f70dd617c421883c90a62040c065817e8173047c4ad802f0bba16ca055c64500060d241a585050c5210f426582bb0d522c4417c802f131d020600185050c520b1203ec01f0ec6000c19d87af00060cb419d8343017202ac314873306920d2c3cf850500fa14b401780630e2e04c43e380590cbe1ff42e085f713ba1834507842b010104c6017843d08ba2504040407d897e01f43a684cd0f8e04be02c865e80fb0bbc0c88387123e046409b406f90561cac1748722805f01f4297401f815602e4329800306920d2c19d85050c52007c2d7802f08261ab4031898f01021b5437b871700dd00be31480ab00060cec2828569146e04bc4ee860d08f20afc017821c825f007c0558505146e15a431480030172166c2f7812f043a0cec017412f83da0afc500833c805f06f40e487af0a1e1de200fc01f0a0a18a405580b90ca6000c1a4802f0b1a28dc15f81ef0ca211e423e860d088a277401c86e50e220f242fb8173034629ac1fc83fb003a1a7a01cc1cb0d2500be28282bb06920d2c19d8413007204bc23c8477019e0afc01780c504461a4c1ed81a90a5a14c430b875302fd04be222802f025e088c0e58696825f111400a86ff0d2500e61a583490d5a1a8c2098505131e02040818445057e00e4017c21903961adc349401f8c52141400182bb015602e4329834906960cec02a84130d5a018c36a86f70e2e007c1638221043e033c017898f010201be50985010c1a27742fb83f9072e10c4097402f8a0a018c38b802f0d2601bc23b860d0c2227740d685c70bed01be282847307b614b4298817f14821344507870113b201ba00fc00306920d2c282862900aa018c38b80ab0172194c15f865108f211f43068445088627744c785f707f2007a02ac5050ad22c5a00fc00306920d2c19d8505091208942b484130d2e1b541cb80550262007c1eb812f8a5a04bc298439782fe136429740ab8172194c001834906960d0c19d85050c52032c15d847908fa05e416384450826263c35a83970d2e22f405880ab06550e5e28280cb0c5211f41e1800305760b1c0f680b908f218344ee85ef067a0d241a5817900c61c5c3688611061707ec0d3859b0bee170c2b587dd068e1d8a05cc0030a0a18a405c80cb057611e423e82c70c1a16044ee40b98006141431480b9058b07d42d2814901a20aee30a82bb08f1034606882c682931414308824508ed03465618b1881730524001833b0a0a19441cb80bf01a202e43d787630e661eec3a682ef009a064408342458c1615fc4ee41498572000c1a1833b065a0c2c3cf87630cc611c416282f10a0a052439987c700b2091432f87bb0ffa14d421d871c8293198c162840f02921cca207c9bb0f4a208c589414985de0bf417f87c700b20524440865f0c3e12fc2328a7b0a5d0c2e001833b01a303443a8872314861d5a068c77905620ba4415872a80e7168c2ce80730ec6078c18540738ede1c943a8876d048a1dd201bc04d09460442001c7410a0a18a43f788670c06223406880cf0c1a193432585ef058611dc0f682690786160419e831b0b3614b403986ad00c6020450786a30da2103c1f38489006e000c0fd40738a0a18a4433864d0c06192c3f780d1111a0b0c134860d08ee160418d852d03da17bc1e1833d0b36150c51b858e80e301c4039853080fb01f429645438a0a219c301860d0c9611dc1e486e70a85163e55483e68b1b141459385698a0a1b821d0c29113bd073e1718207084d02c60e780b110950cc606580c70d3a23a4373833082cb047c1d086550c1615a40b287f88b17062c088410985322aec08482c68af70d444588ad5149515de2db884c8acb247c14a8119055d158e25a86588ac3191431182c30cd6241c0f98a228ab713b432c41438a0a050a2abc2e907120e2c432891e8aa30ec42df44b386de0ec425944a78cfa0bf4253867e8a9307d401a827b024e1adc0e58285051a23a22a3c1990719151631c84fd0cf9150e38985f681d30484074454189ba13b4202453f85d6042a29ec2eb14be0aca29dc6e90e15121e1b78447090d07a605a82ac801b002400681e88a4b0f7c10388d5079d12ee25d861e8a3710d40d0852483c7078c15944878762121a046c51d011a146a29cc4fd0cf114de25a865c8a2f20dc0cf8516815f05bc05740858c6a0212107c62f041d050e3158acc810318d404041418286050213dc5a704f5051e3178146885b0bbc21645358c622b62081c62d02050ff617783fc81bb127406e423585ca08d20f5c2e303d5000603380008a47128c57d44ab8a4612aa21cc523087110de29184368a43148c290451f8a46147a292c5470fad14762a187d68a3714fc3eb45178a92)) (q (ReplayFast.packedGroup 6 0x1de43ee873312c61d8c46b8035039a1e2c00f80fd0fa2090c13d80ff088e097c14683cb11b905ce0b98812830f0c343cf41838c822c020bcc4f71356071a0b9c30d00b1056612a884a8097012c409413f88421eba08ac1130a8d02be22384aa813705bc26680b5053202bc47381d90a51025e3fb86f501361b2417b8097027e04520aac49909fa151428d886081fb05ac1a580fc81bf20dc06f413991a60aec163404985d601242c541018d260402098c3710d261b1c131884a81fb031c0a3850902a1005e1d2801b002e03f2003c011000d04ae2e88340817302e4083412588da1c3c56e82b48033184422086330349004e00980190441047e1528ab8810f247c1188086821f0a0c11141038c521694407410188261bea07fc5af0689022e045838881d709241c2818704ea15ea021c20706da010a034c0eb149a01a4181408186da0202071c55f0aed0346281864d06662a3c58e407185fe0bf408c81b10a3e296a021c2e306b6249448f8908807f128403884b5042611ba014c1bd165900063e8800100161eba000c2e70562245418c864105ce038c462836514e601ac02385190052013c00081068053063c39c400b85ce002c0c1810f046203fc0bc400b8016038c0d1400b801600fc09c80db021e034401f83fd05ce04440c8816702b2043c09c80db0016084c014810102060bc40218155123e08f416f83ef085210e41ff8401024a047c10c86850a661334265874e823f0d641878281055e0942005c101007e040c178804305ce055448f802908aa043c00581b103ba047c0ac83fd06b22974140830f08020f0421c83ee823f043c0ee804305ce055448f81c30479040601f82e701bf067c088403f81be07ac01f40df821e0774080804305ce055448f823d02060b7c41b8387065a0d741a887d1023e1fa201fc10100860b9c0aa891f047a040c087800f02e6079401f83eb05bd010e173810f044e068c166820503160e1a01fc025007d00de1ae87e8805300a43e381a9107e062c087810305ce065c01b804303c200940d18203017e037c48f806b047a00fc0f682cd059e22b4095843707fe100428f834f0d0104ae3e8812b0eda1efc19281308353043c17381af047e247c0aac35b0481010e0f5800e806f040c0cb82f103d620fc0c582e70946010c51f800f123e08fa014c103021e0b9c0fd823505e200a43e384a3105a00dc1f7815507fa249421c800f082e23e41004155820608d417884a307de0b9c416819f086a24940aa851511f20dea09cc2e7035100de173882d0b6e043c11682330726084c0d8821d006e0d7409c4037846a040c08781bd006e066c0c58925050217bc17e88310fc21f343cd864f13b900de1738036843b0b9c101402985e200a43e384a30a46080c1fe83ef082e10e210cc35d05ce24741c7851f033d07ee10c81eb03f6003a10cc103021e079416f4203833e128408841fb821e07740e141eb81b6068a0e1c2df020506a6420830083470b9c420818b020d060e08782e70456011c49282d0821f043c0f581a308590556173838f147e247a095c3c50b4618944d3410f82aa081408782e701be247c0c582cd070d043e0aa820503160b9c095810f045e05e60238173924a0e1a0acc18b05ce0ff44a6415585ce09bc11b8047124a10b41c341318f761f9c0a1811282570404173812b123e09bc06f822f020d04ae08082e7070e24940238237059a041a08fc99b0f3d040e08182e706d6081c0e782d90f3e047c3e8815507e60b5c196835d008e036c3f482370c9e266c3fa866b0ef217bc14d843f0a96185c21e87c709420ff208fc20705ce167a081c2e70c4a189c103859f0fa103e625a865e81a3079400740b9817e1862055c3a90fd102061d38203065d01ce4bd8243006a0a14146818301f501c625084b5101901be32589d880c706443a64039805e0c941324003805e18a400183490696141401c8a65064e17bc03780710e5a032c0bc81310d1a11e423e806301f207b430883c30b021b4438b821106160cf2038c03900fa141410c821d015501be3998629005e141401c8a65064e000c23880cb026211e41ea8173087612ac5104039805e18a403e800306920d2c28284710e6a032c36e815902f21a3423c847d0f92018c21d860d0e2e2774098858107aa12ac2348adf0b8217da017c77905621414001833b06860d2c03e8779025601cc0408349065a18a45328131005e040c28082bf00de1ebc17587290e420ad44aa88150e6202e42d584cf0b1a047a017c6290a0a299400182bb0c8a1de4095834901a200bc0388569099e130c01c84730c2e09142e289e9079100e623c82c7088a16041e486e50dd61c0436985c70b8609740d3803903f504c628280cb02f2034423e40818c521ec4158840305d61d9439a80cb02f211f415d826680e71de4095807d00060d241a5833b0a0a18a403984d30f620ac417582e90e6a1d94065808102f2070a039c7790c5201f4001833b0a0a14bc0b7807314ca1ec4521873480e7000c1a585050c521de41a4802f0d5a1bdc297816f0a5a04c4238812b00fa0cec068810308ee140415f861108620fe4205831b12b60bc404085870f621cd4175807281a3141415d83490696263c0a4857d0b020342098c6290a0a000c15d8349069610f426682f902621174017852d048a101c58a412b8006) (ReplayFast.packedGroup 6 0x13f403d804b0ec600d431480cf00da21842a240cf8df60cb408d838d0d2e043a03dc2a100f61e7a00cc04b0ec61f1c04e87bb0746132c00c87dd13a6187c2278b2e813b00443d786290572194c025876307aa026c3e8809d019a0da420480e5050d033602587630fba25844548164813b25a40aa409b8196054c48882a3054a0f240d786e5120a00b4349407b86ae129a00ac01500f5021e04380cc812f25a43f4404b8096005600a821a8097012c3d782e90ef2021e00a84b680fb00e404d404b802a09da023c8e30fa1010646b8778803b18ec3f44015808e00542018778802b005419287e7003a044c067401d864a1f9c020873306e60c343cf80eb0f160a6402587c7016a0ab40de83250fce021c3f4830d0f3e03ac3c5807d0fa2010439983730c4604a401d81d5038a26bc00e87dd01ea025c25f84e508c6085c202409780f2048425e84ff10e219b2043c01500821ccc04387c700221ebc04b8779013a033e4a98186813b198c4e484ee812f010439980870f8e004403d4087808e0054581812280f7100c3d74015802a1e7c02382e91371005602382e90ef20c9402387e700f6159400a407b808e0ba43bc80410e6601ec3e380b505c61e2c14c82ad037a021c25f84f909ca118c20283930846244a043c04707060ba43bc80410e6601ec3e380b505c61e2c14c82ad03aa1f744d580f5010d00563f3804705d21de4020873300f61f1c05a82e30f160a641568211012e04541c6816711e2005452c8528812f1f9c05a8299055a013c094832d06ae0d54550861905861fa403687d1018e069c04e89af003a19ac06782690cc2293c25f8130803b02d4306864b08c20aa400e8096819f069c336866b09fe09a425e88e903ae1e3a04ec17d030101ee03d804705d21de41b982f500b2204c27740878fb204da03dc455008e0dcc01d804705d21de403d879e808f1ebc3c487af00821ccc00887c7062e1de427b8047056a1fd406b890a808f07dc3d7404180820bb41778af28083040c3d7819100821f9c023811309e224ac1c5813702ba247a023c0410fce040c3d780cf0fd2002c3c580d3032201f43e88047070e247c14a829301c2061451d8119030d011e005878b065a02e418680471271010627981030f5e064402088ab0fea021c0d6892b027e13a4485809c827f194c3458357013b0c543cf4041813a1f7402081e30ef1010618b87af03220ff4085811100820c5c3d7800b0f1602fc0c88619065a0e1c0ad8a3a813b04fc0c9810b0222011c04e83170f5e20f408984ee813b04fc0c98111008e01040858779056e28ec04e87f4827f034c09f8317007613ba09fc13f022201343dd80d303aa017a09fc1910f5e040e18b80d385621de2067c68502e501de0fa807711cd01ee18887e680eb05fc03a807b0445026601a80d280af070c0198057093618a408182150c1613fc27e86690fd1015e04c8057018b0c7c3d740998fa202640e18033033e18a42d281f5018a1eec3bc883705d6040c30982c7017e042a04cc32500af1f9c06781cf0f5e00cc08186130a9a1f7445b8057065a0cec3cf82a705fe197432d823b0131033e0198211062e1ebc08984210f8e06e40d487dc818b0f142c4407783a2004c03b40bd8c721fa204ac2eb102a0aca03cc78f0cbd00ce0fa85a50c522024081858913c6052c2aa8095066e00cc0b080cf08ea01e414883790d5a1cfa03cc0c504461a5451b869c806716944f1809503ea20243148589066e0cec0a581f50b4a0ddc01986b30d421c2c37580bd078e0f6c1ba822280670e8403c8033017a14ec1e340bd895a14c204ac1030aa6182c30985a513c607d4404814b0c5216240e180f101a6077410f828904c2096412b86b30d421afc36b86eb03b200e409f80bd0cd203541e386f5012a26441ec8159082a1344267832a83b316944f181f503ba087c13082891012052c36d830d03b107760e481bd038607740e7876a83bb0adc17587ae83b31ebc0e7c48f0385045e1d68116838707d42d288090e6618a40e78589156e040c2aa81c313c5073e0fa85a5019620220e1c5a503ea070c13080c7039e0f1c37286eb0d261a8401680131191073e2d285488387049c06289ee82a302ec4bb408583de0212021c043051d038e223844b10320f3c41d80e2828f126c223853c828314241a589cd028e05040a841bb86120dbc2e483410aa20ce2037c6450c520afc15e866b0c2e01bc2fb85590e2106be0658a29089906ae0d281a98cb6178c2a0865c834b272401c81128347188c286866c808b14941038044832f18bc1a584130d2e289a00cc5ad07322a5400c845c831710a40d5416589961b340fe816482e70bbc0b9818b06be0a4c1c4417387160e441b0891e81d70b8c1a8835301d6073c0fc824e81930f1429a847d08860324413413f8a06281a095c26b0b0904360858a790219029630e861b088e112c22488150aea15e445183af0772003c1e782cb041204ac0dd403b82e61eec3e388230f8e04fc01d87c7102626e402c403b8f8e13dc47b803b13aa02940c7c0390fa105e6001872e80771f1c0bc803b0ef905e627b88f70f4e00e4052403b807626ea0b9c1730f8d03ae17180eb06a208e2017c767005e1dc20b9c7af02e6123c3d78173027e063c3bc881301ea05e42b882b4815f11b4057846e831f02943bc840309ee))) (q (q (ReplayFast.packedGroup 6 0x12c18e8335065a034c01f879f056a2b2c3f682ff05fa197c08e81b1128e04944f6861b088e01a416d403f8fda0cb41b98b3105fa197415882b505e606c44de803e81671fb447b40298fce05c406980f90bae12d424f87dd056a11bc059802882e305c43f3406f90d612cc037417181a60dcc18e87ed137a19720b6c76500ae1e320b2c07307210446098812d00d5041e0888107093603ba0b1c5ab0055055600e80370271054e24a8154828b0e9c30f406f80de054c243412182420abc0a2813682c31274178415d8cde0ab20adc07b08dd0566194807a82ab01bc2438163082204f20a9c1630279027e04f861e829f048409b409f813e0bfa0a5c0d7080904de09b874c829313c43a64145832a1d320a0c4f50e9904fe27c874c824304843a6411982321d3208ec11d0e9904f63318520827719e43f441398cfa1fa209ac67f0fd104ce28587e882630d843f4412d86be1fa2095c3670fd1042e1d187e881ef16bc07b40958c6a042a004c009012901162f181ba8003000402241298c56052203cc56700f1048e02581b88237012c12d404385c6010a08bc55d0915045626e80a681bb0dbc06e410f8096258a086c0d30f49042e06581388207128423740f580321de2000c00107be11c41e7408b85ba05c404582d481e726bc15688cf0a4e1bc2075c4fd0fd103a63c7865a81cb04f43a6400585d60012071c0e7088e12ec05040e18c0e175206dc7d300721e3206bc4e50e99034e1b980cf80062bca066c4e30e9900f601e819b07e500f6172803d07e503061a1820e8173000c04e409b8f1606943e84033828200cc04d8667126102de19287bc816716ac00d40a78226197204ec4ef0ef1026e34c8a8f0bea182c09586028133063c3c5409581b60432011c3ed07ea045c011409384e2042a048c1c103de212c079868c80770c5c01d4085876611aa036c36f00d9020619680b880770c8c01d874c80ff0f7c1a389d308f62284071407b89d61d32039c1990e9901c6089856280cf0ebc251885101290126033804880df111c1bf406d81020374007402b93b6177c50d401f84b207f200dc04b0ec5001640082b28007000c00287890f5e001e5218732800b1f1c00c800500061ccc003806d03ee04b41b9865b13760e8c32f84bf0096055c3b182b9063a1d3427284f9056a10140de830907520f4c23f824d0496181c21d8671060a0ce422f845d0b36006c10f801f065a0bec0e9837d026a05b401280930d2d007e340848300e1001e001873300da175c3e3800500061ccc025876302ae007c3ee8961000e02440e687e90746087c11288030ade07b4015854b07260e643dd861f056a2004229842f093a0ec42f4841907dd006600280030e661f1c52187af00321fa4003806f003f20a418e81f7003e1d32037c65f09e2086a00cc3a3048e012c3b18a430f5e196c32e80c10bae12fc2a084dd0e9a178c2e4878f12c2006433c8157039a1f4427f88d907021aec10f80b7010a1e2a036ca430f5d00160018733000a1e2c025876314861ebc15a81bd0951007e27280e8803318e429c40058b06000e3e380110f5e000c4ea804b00321d8a001c2b500961d8c3e380030fce01bc3c58629003e25843ee8a95037a01cc2a58611000a01b41b785d70fa21aec04d407380961d8c54a80110f5e15b42b58399073e175c442865b0cbe01b43f48113097e185422080fd00fe082c37d82610bb616ca002c1bd00961d8c3e380030fce01bc3c58629003e25843ee8a9500221ebc078861f087601b42eb86bb12ba1eec0d980310df60cb400284a5115e1fa417e89790f3d00163f3804b0ec61a1432b800505fa09fc13c406d80221ebc0258763110a196c32f87e9022612fc07e86cd08be01fc34b80f300d9007e3e380030fce01bc3c580110f5e274c00f82b5102a1e144eb87d11052069432d401f80961d8c1d1836f0fd21f4400f81aa806300c434d40038f8e000c3c5806f8022235c3d7402d86a21232001c7c700961d8c00180198c5207d42d28ab700ae00640398221051227140168331158a0b1c4f2806e80e707d455b81cb037e1a4c37280730c0a0b042c380cb078d01ce0df81f5156e072c349826b00de0b1c06388e9051a1072037c26b0db21b9400886130542161c1e386dd0cce053c1a6401983ea00d413d8549024e1adc0e58ac5051a0a1434a811b0d39000e3e3801100961d8c19480190fd21914001807b013a1eec57b80a70ace274c04c80b300de0dbc3e880cb034601ca037c0350d6e1914314801103da07cc059866b0bde0d041e183e308ae116c03788bc81670d2c15f8072814f012c3b187dd1152138204ec4d5098e012c3b187e90c8a18a415c83d501361f441e887dd12c2276c2ed86130ac20d2c3a1407b80961d8c00c87e90f8e18a415c895b00f61eec04d87d107a222a203dc04b0ec600643f4817b12b5000e025876300321fa432287c712be000c0bd87ba80071fa407880030fa2012c15c83d1019901b65468697032e0b0200cc7c7002218a402587630cc60e8c04e87bb15ee00d405380190fa2032c36e890501f602cc0a2806d151a1a5c09d82230582098436d406d8dba13fc00887af12d201ec4ba40198f8e012c3b183290e9a02743dd8035014e2bdc00887af003206644b484fd00da0e6c09983e7097e062a053c0a7120501b600887af12d2) (ReplayFast.packedGroup 6 0x1f9a022c00513a615e403488a2802b0ef40024007818a1de400387e7008a1de407880150422018200ac015063e1d5a022c7790652011418a800500f601cc09b879f023a2cba022c00513a61e2c018810b10360ad2018c00513a600e41db87d0803f007c3a840298ace0012013c97b01fd009622a8020803307bc15180d4802f0a7c05482ac800b001419480250096001418f87af002e00640018073148601ec46b802901ca046c013805300a1009600283290032005c0028003093e043c3ee801b039a177c03d8b2d08dd001600c8017000a00943d7800308421f9a00cc017000a1f74087801b0006073400c85df063e1ebc0ba88d7088e026200cc017000611543ee801b039a043c00280250fce1ebc0248733006201140b7804713aa00143ee801b0e6600e400c87d102a61eea022c01b00061fb446b878b007203f43e880b3088e01143dd4049800a00943d78a43002d011e3ee81cd02de001426289d10b56176c40288310bc21bc44d480ff119607c4051401f803e0ac2022c03501ee237200bc77906461de41928005004a006c00b87af006f1f9c011c149014d005e3ee85ab000a00940ea830d0bb6005c3f3873300461f1c015c7ed025d008e05a833f004500763118299012202c40804017802e00143ee830d0b5600940ea802b00c61f9c3cf801d0f160b941a8842705920e1a00ec0f10fba16ac00286230bb6075401c884b00761f4402f81510152116402d87bb01a2117424e839f01c2042200bc7dd0b56176c0ea89a30bc2005c3f38733004600ea00bc7dd03aa00144188393061a084407880170056018c3c582e505c21e7c2cb8351049222c43e883870232050c136806b0f761214047801c8057001401287ae804702d4079401f85d21d8a00bc1d10b56119c03b401182961972002c7dd0036012400880050b5600dc00b87bb1486235c399878b006a058c26184cf103e176c00f40178092000c22a8005006e1f742ef801b0b56073400883d500461ccc00b816b11ae00ac3c585db03fa133c00f40238046012201bc01b04220124023810b002200143f380031392196c32e89fb006e1ff40458857027604c4096851f088e01140a2820c80931de42778011008e042c4e4830d0f3e00dc061404780221f7400d81cd008e16843f340479392196c2eb889a8047290c008401d87ee05841f840118096006c05687dd003a03c40e687af00220a2c18e810d0fda0c1c32f85d7048620143dd89990f3e23dc15882f30256251c17e83e905fd00763d7831d015a2bcc3ee81cd0b56033c3f687330cbe08a456585d71136042c158856f072611bc251810500a2039200cc5ab006a031c07d401783fa05dc2b7856b099e153c49b8016800b008c00280f9012e14dc00e8019008d007604b838b003a04d4289865c808f03e404b80050222068401183910106076c0324023809603e401182dd000a03e404b81db01d1008e00280f9012e01240118135006f196c54d806c8047001407c8097009200dc023807102160b84178865d0a6e13ec2888023023501c600280f9012e012442b865d09da01b432d4047800a03e43ee808502161e2c175804700e2006c3bc85d7134502163c580f90092025c42b80f905d60124002819f012e1f7429b838d04e60a5c0418065008e02ac2a080930cc21f1c2eb87bb064613843a8406582920392024c0f9000a025c4a2865d02920c4c3cf40478f8e048c07a4037817a0212002c04b000900761c58389031a1bb2002c7e70036001407c8047003a025c0aa401d800a011c00e87dd01f200dc27f80eb0b561f44313832513b61de430882dd09ad011e07c87dd012e00dc02385df100a0122023c7dd09fe03ac49685ab0f161f4406584790c22276a01bc097065a00dc0888047039a16ac2ef895d0f160c9447187790fa2000c24981590119011e01b80eb065a07342d585df12ba011c3c54049821604e2010c0030ef1001639980f9000a01943c540058fce006c01080490e6602e419184a101f2067c15c80970ef2040c002853f026603ac07740b9800613ca024c73301f2044419282b901721de4002804880431ccc07c82b9012e008427940ab821602ac42b4103826a14742f784e709b6015c0558404812710d428b4065812e067c1728037071501260cf84a10a7e0194024814701dd01462df83cf004e11b430e827d0569008603982eb056e0594049838b10020144010810681f303e408180f9019e14dc3f34103854e1f9a07cc7af064202b415380e982921972056c0c50fcd01f64fd80e8809f12bc056804f00fa13344ce88e511d612c424840df816a07a44a5815d053a0a7c26486e28187251442b4089936e23a445e402181120082049c19f106e024c06f40498946012200fc6290de2007c14281f3156e1c0a00fc01f0de61bfc41387f701862a3200fc28d003e209a070c1ef0fed022e01b801d0115004e2d281f5023e004c07083c70b0e184c2aa89f081c31b9437589e50d820352063c0350186031c065822101ee0e7434b408581d604e2036c5c90bd101a608580ab01c20d0201fc08500d900a603d849300e61c24072402593321f9c014803f063a034c3f683730cba197c1588125056a175c2258449037a1fd40ab85bf137a0df40b380e5004e10940128103080a206439982f30b920f7444d87b704861d7a01fc0290fce)) (q (ReplayFast.packedGroup 6 0xf3405b8005064a1cd43b287d303920f142828a4900aa0f942fa85f108560322002c007088e19040028141019a024c2024005800e111c00180e90002190422382d300b602bc007805f0086039c538800509720282003c0eb03b6000400380f1009618ac0018373079a1de400587c90f6a1e043ad893103ea015c019866706960d242f884c3099e01d45368826801700043158003079a03c41b983250f1a036c0058764801b12fc019400b806a00ca003c04b0002000c1e6877909e61ef43c6873502da1d9404880b10bea24c452a81f511d2199c37081268007000c00c8007001a008a001c003002e000c0098007005e007c3bc832300020b9400580630f8e00543e88505087a194409480bf03121e7c1a8824908660b4200fc2e50016128c00080470076289401640138006001c01780f1000218941ea878b0ef200e400d81c90026212a001c0070006044c01081150196101200cc421000d000e00c801f000601f4003401f8032000c00c88d7003d00660038019005d00ae00087d10ef21f1c39980b5087a236409484bf031201e4260879e803300ac00c8733006205bc3bc87c7003627440274031800e1de43e3801b030e0724260894b097e01e200cc02b0f8e006c399877900321e2a015c00700531de41b98323061a00aa00fc0e10131001e3f38329000d005e0338002800f001c04e8003008e127c0ad4007800e290c04e4015893a137a003c00700231f9c22a80b8800f1f1c04e88d701c2100c07282ab008e007c15a81bd00e220642368141019a00042d2878b03ea015c14489c5080a1ccc3e885c10072025428380ec800b01242024001807a001c0678005000200ec1b580070166165c1a8809e800301640ed8000801b0c8c07a4001802a0014006800700461ccc15c87c70002010405a81c9002205741cd87ba8023072400b802903d2090c07f829d050a07fa000c00106d61d4418687550982035403c843b02d1003600a80c5001a2724008400d800a0054000800706d6008c00680a3006200fc104841f012e0f0c06c86a90982035c355875c801b0dac00680d5014e114403d403f800a005405180b30ef2003c186806b0f3e014c260807a804301942ad4005800e033c00280150046001c1918020800b016401e8005013a00be3bc832313922a6c008c0cb002100160038005019d006614c8623016a03f4058884b130a070404483490df500160038003002a001400c87790646018c00ec07b01ae0c340a7879e80330054002807300ca00643b384050646035c18681210ef50066018877905320026399801b039207a2002c015000a1e2c01c87d1006201143bc836f007203c4311837300361eec32f84bf06e20c8c0e480d101ae04fc42584050176170400483950fee1bc435e80188013197c25f845d08760352002c78b00721f4400a8005006202cc004803f0ef20a6432f801d072600bc028401d897e0dc400e402f837a07a439940058062001c05980c300ee02f405480ab001e06f41c98061005e197c25f841b1252023c0028782805f00c406180a9015602cc03b800f017a06f41c9806105de001c01c8069005e0c8c031830d0cbe1e5c20d811d011e0bfc026808080d302ac00380b301ba2be4047406180c21c9c3b380b502b90186030802f036e02b2030c36f089e035202cc007019d01160028008807b001c0014031800e1f1a00ac7e7064a001c010400986de02cc05183b104fa029a003c0150012001c018807b00fd0026579805900c200541728087000e0dac0228481001200f4007820914ea00ea022c007002a00c403c403b830e1de2018c36b01bd0056018800700c2020c01d801510720f3c03487fd00c220e4034810b01be021423681c70896022c032804480d302cc03980688063001c0308031096a1284046803b01ca094a01dc03b15e5016606380068077001c03e800708420164030803b1486061c017403b80c2125c037800700b2018422a8497088e290c01d876701821da202cc37305ea016400380830136196a043c08700c3001c030845500750186030800706d602940328073080a037e22480d4814b1de403fc07f014a037a021c44701c6039c53880430141016e02d80ae81c7038c007408381660eda030c08300c2001a063c0470146031406381c680c3115401d804b00fa01843bc407d939201f2041c007006212d407780f300db01b40388819010503ce003803101de108402582f3056500c6018878a81df1154075c03b0ef102b60bc8726807f2bdc00d4035897e08a2003c7e7064a001a00ec01b0f161eec399803514d60072003c0ad0082001a002c03f0009037e23d8004805300a406f40898052022203ec02900f903a60c1800481cb2a44002407f80fe0012070ca530009019e033800480f301e400240d587760012065c23b000902960528004818f045c00240c587560012061c347000902f60ce80048167274c00240ab881a0012054c3bf0009029e1f0800481470da40024097937e0012049c71d0009023e0a68004811b1be4002408b902a0012042c8a30009020e4f9800480f720a40024077921a0012039c5e3000901c60f3800480db077c002406b87660012032c5e50009017e1da800480b70ee400240538ae60012028c579000901262ae8004808f0ebc002404382be04f2000c00500860b8c0004007800e) (q (ReplayFast.packedGroup 3 0x43d740058fda01b415a400395e6000600188d7000a1e2c000801b03ea001c00180270e650016521800389e6076c01b809d005e001400580250012003400082e500061eec0a181870b2e1f42006c00101e20094315800306e60c8c031878b009600741e6801b001a197a004c001000a002c012845500120c8c02580070036061c399802b06a202d445e8641017e06d2004c005004a0174004400b802200163e380290009001e00187ba800b00143e483250edd001600380050002000c17282d31042002c0078003016d003e000800305a6208417281430fa1002e000876d02861dc2002c77906460004025862b0006) (ReplayFast.packedGroup 0 0x38003063a0002001c009000a000a004c7e7063e0002003c0d30003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478454 : (runProg 6 (evenMask 217) (s2478454,get4 s2478454 0) p2478454).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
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
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h22 h28 h30 h44 h56 h58 h60 h64 h74 h89 h94 h120 h122 h125 h188
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2478454 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z945,(R u101 Z1892 101),(R (R Z2856 u103 103) u120 120)⟩,⟨(R u71 Z362 71),Z1177,Z2203,(R Z3263 u125 125)⟩,⟨Z579,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2383,Z3743⟩,⟨Z780,Z1641,Z2613,Z4041⟩⟩,⟨⟨(R u65 Z64 65),(R (R Z994 u28 28) u148 148),(R u101 Z1939 101),Z2999⟩,⟨(R (R Z436 u74 74) u89 89),(R u57 Z1248 57),Z2262,Z3328⟩,⟨Z635,(R u30 Z1516 30),(R Z2432 u103 103),Z3939⟩,⟨Z804,Z1730,Z2651,Z4063⟩⟩,⟨⟨Z181,Z1023,(R u57 Z2074 57),(R u121 Z3041 121)⟩,⟨Z494,(R (R Z1362 u28 28) u155 155),Z2330,Z3430⟩,⟨(R u7 Z710 7),Z1565,Z2483,Z3968⟩,⟨Z866,(R Z1763 u97 97),Z2700,Z4132⟩⟩,⟨⟨(R u7 Z305 7),(R u7 Z1137 7),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z3210 u94 94) u122 122)⟩,⟨Z526,Z1423,Z2361,Z3635⟩,⟨(R u71 Z748 71),Z1589,(R u121 Z2525 121),Z3994⟩,⟨Z904,(R (R Z1839 u44 44) u164 164),(R u22 Z2772 22),Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z958,(R u37 Z1907 37),(R u57 Z2922 57)⟩,⟨(R u71 Z366 71),Z1187,Z2218,Z3306⟩,⟨(R Z594 u74 74),(R u30 Z1503 30),Z2392,Z3752⟩,⟨Z788,(R Z1654 u94 94),(R Z2619 u179 179),Z4045⟩⟩,⟨⟨(R u65 Z71 65),Z998,Z2011,(R u60 (R u57 Z3003 57) 60)⟩,⟨Z450,(R u57 Z1254 57),(R Z2273 u124 124),Z3359⟩,⟨Z652,(R u30 (R u22 Z1520 22) 30),Z2444,Z3944⟩,⟨(R u1 Z821 1),Z1749,(R u60 Z2661 60),Z4072⟩⟩,⟨⟨Z185,Z1060,(R u121 Z2096 121),(R u57 Z3111 57)⟩,⟨Z500,(R (R Z1366 u28 28) u155 155),Z2340,Z3449⟩,⟨(R u7 Z720 7),Z1571,Z2487,Z3974⟩,⟨(R u22 Z875 22),(R (R (R Z1788 u3 3) u33 33) u39 39),(R u101 Z2729 101),Z4138⟩⟩,⟨⟨(R u71 Z330 71),(R u7 Z1148 7),(R (R Z2166 u74 74) u122 122),(R (R Z3232 u64 64) u191 191)⟩,⟨Z538,Z1431,Z2367,Z3647⟩,⟨Z764,Z1594,(R (R Z2562 u58 58) u178 178),Z4018⟩,⟨(R Z911 u86 86),Z1852,(R (R Z2802 u86 86) u120 120),(R (R Z4164 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z970,(R u37 Z1911 37),(R u57 Z2926 57)⟩,⟨Z386,Z1199,Z2222,Z3318⟩,⟨(R Z598 u74 74),(R u30 Z1507 30),(R Z2408 u39 39),Z3820⟩,⟨Z796,(R Z1658 u94 94),Z2642,Z4050⟩⟩,⟨⟨Z158,Z1008,(R (R Z2034 u39 39) u56 56),(R u57 Z3013 57)⟩,⟨Z454,(R (R (R (R Z1337 u74 74) u89 89) u94 94) u122 122),(R u101 Z2304 101),Z3385⟩,⟨(R u30 Z671 30),Z1555,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3954⟩,⟨(R u65 Z843 65),Z1753,Z2676,Z4077⟩⟩,⟨⟨(R Z190 u67 67),(R (R Z1074 u69 69) u86 86),(R u121 Z2109 121),(R u57 Z3123 57)⟩,⟨Z512,(R Z1388 u89 89),Z2344,Z3505⟩,⟨(R Z728 u143 143),Z1580,(R u57 Z2497 57),Z3981⟩,⟨Z879,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u101 Z2742 101),(R (R Z4143 u56 56) u120 120)⟩⟩,⟨⟨(R u7 Z336 7),(R u71 Z1163 71),Z2170,(R (R Z3236 u64 64) u191 191)⟩,⟨Z546,(R Z1442 u124 124),Z2371,Z3665⟩,⟨Z772,Z1604,Z2586,Z4026⟩,⟨Z921,Z1867,Z2817,Z921⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z982,(R u101 Z1934 101),(R u121 Z2936 121)⟩,⟨(R u1 Z401 1),(R u57 Z1239 57),Z2254,Z3323⟩,⟨Z628,(R u30 Z1512 30),Z2420,Z3825⟩,⟨Z800,Z1726,Z2646,Z4058⟩⟩,⟨⟨(R Z163 u3 3),Z1018,(R (R Z2061 u103 103) u120 120),(R u121 Z3037 121)⟩,⟨Z459,Z1341,(R u101 Z2317 101),Z3417⟩,⟨(R Z702 u94 94),Z1559,Z2465,Z3962⟩,⟨(R u65 Z856 65),Z1758,(R (R Z2694 u120 120) u124 124),Z4109⟩⟩,⟨⟨Z284,(R u30 (R u22 Z1091 22) 30),Z2126,(R (R Z3205 u122 122) u125 125)⟩,⟨Z520,Z1392,Z2354,Z3608⟩,⟨(R u71 Z740 71),Z1584,(R Z2511 u33 33),Z3987⟩,⟨Z884,Z1822,Z2758,Z4151⟩⟩,⟨⟨(R u7 Z341 7),(R u71 Z1171 71),(R (R Z2193 u44 44) u171 171),(R Z3258 u125 125)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R Z1473 u157 157),Z2375,Z3690⟩,⟨Z776,Z1614,(R Z2592 u122 122),(R (R Z4030 u56 56) u120 120)⟩,⟨Z935,(R u37 Z1876 37),(R (R Z2830 u39 39) u56 56),Z935⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z947,(R u101 Z1901 101),(R u57 Z2919 57)⟩,⟨(R u71 Z363 71),Z1182,Z2207,Z3293⟩,⟨Z582,(R (R Z1499 u89 89) u125 125),Z2385,Z3746⟩,⟨Z782,Z1651,(R Z2615 u179 179),Z4042⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z995 u28 28) u148 148),(R u101 Z1940 101),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z441,(R u57 Z1250 57),Z2264,Z3351⟩,⟨Z644,(R u30 (R u22 Z1517 22) 30),Z2435,Z3940⟩,⟨Z809,Z1732,(R u60 Z2655 60),Z4067⟩⟩,⟨⟨Z182,(R u22 Z1028 22),(R u57 Z2076 57),(R Z3050 u124 124)⟩,⟨Z496,(R (R Z1363 u28 28) u155 155),Z2332,Z3443⟩,⟨(R u7 Z713 7),Z1566,Z2484,Z3971⟩,⟨Z868,Z1765,(R u37 Z2703 37),Z4134⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u7 Z1139 7),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3211⟩,⟨Z529,Z1425,Z2362,Z3641⟩,⟨(R u71 Z749 71),Z1590,(R u121 Z2529 121),(R (R Z3995 u56 56) u120 120)⟩,⟨Z905,(R (R Z1842 u44 44) u164 164),Z2784,(R (R Z4158 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z961,(R u37 Z1908 37),(R u57 Z2923 57)⟩,⟨(R u71 Z368 71),(R u22 Z1193 22),Z2219,(R (R Z3311 u120 120) u124 124)⟩,⟨(R Z595 u74 74),(R u30 Z1504 30),Z2398,Z3754⟩,⟨Z790,(R Z1655 u94 94),Z2627,(R (R Z4046 u56 56) u120 120)⟩⟩,⟨⟨Z141,Z999,Z2022,(R u57 Z3010 57)⟩,⟨Z451,Z1288,(R Z2274 u124 124),Z3372⟩,⟨(R u30 Z655 30),(R u30 Z1523 30),Z2450,Z3945⟩,⟨(R u1 Z825 1),Z1750,(R u60 Z2662 60),Z4073⟩⟩,⟨⟨Z186,Z1064,(R u121 Z2100 121),(R u57 Z3116 57)⟩,⟨Z503,Z1373,Z2341,Z3469⟩,⟨(R u7 Z722 7),Z1572,Z2488,Z3975⟩,⟨(R u22 Z876 22),(R (R (R Z1791 u3 3) u33 33) u39 39),(R u101 Z2732 101),Z4140⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u7 Z1149 7),(R (R Z2167 u74 74) u122 122),(R (R Z3233 u64 64) u191 191)⟩,⟨(R Z541 u67 67),Z1432,Z2368,Z3651⟩,⟨Z765,Z1595,(R (R Z2563 u58 58) u178 178),Z4019⟩,⟨(R Z913 u86 86),Z1861,(R (R Z2803 u86 86) u120 120),(R Z913 u86 86)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z971,(R u37 Z1912 37),(R u57 Z2927 57)⟩,⟨Z387,Z1213,Z2250,Z3319⟩,⟨(R Z621 u5 5),(R u30 (R u22 Z1508 22) 30),Z2411,Z3821⟩,⟨Z797,Z1712,Z2643,Z4053⟩⟩,⟨⟨Z160,Z1009,Z2052,(R u57 Z3014 57)⟩,⟨Z455,(R (R (R Z1338 u74 74) u89 89) u122 122),(R u101 Z2307 101),Z3386⟩,⟨Z682,Z1556,(R (R (R Z2461 u44 44) u64 64) u176 176),(R (R Z3956 u56 56) u120 120)⟩,⟨(R u65 Z847 65),Z1754,Z2677,Z4078⟩⟩,⟨⟨Z247,(R u30 (R u22 Z1078 22) 30),(R Z2112 u97 97),Z3158⟩,⟨(R Z514 u3 3),(R Z1389 u89 89),Z2345,Z3506⟩,⟨(R u71 Z733 71),Z1581,(R u57 Z2499 57),Z3982⟩,⟨Z880,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u101 Z2745 101),Z4145⟩⟩,⟨⟨(R u7 Z338 7),(R u71 Z1165 71),Z2185,Z3246⟩,⟨Z548,(R Z1445 u124 124),Z2372,Z3666⟩,⟨Z773,Z1606,(R Z2588 u122 122),Z4027⟩,⟨Z922,Z1868,Z2821,Z922⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z989,(R u101 Z1936 101),(R u121 Z2937 121)⟩,⟨(R Z410 u137 137),(R u57 Z1242 57),Z2256,Z3324⟩,⟨Z629,(R u30 Z1513 30),Z2424,Z3854⟩,⟨Z801,Z1727,Z2647,Z4059⟩⟩,⟨⟨(R Z164 u3 3),Z1020,Z2064,(R u121 Z3038 121)⟩,⟨Z460,Z1353,(R u101 Z2320 101),Z3424⟩,⟨(R (R Z703 u74 74) u94 94),Z1560,Z2473,Z3963⟩,⟨(R Z859 u89 89),(R Z1760 u97 97),(R (R Z2695 u120 120) u124 124),(R (R Z4110 u56 56) u120 120)⟩⟩,⟨⟨Z288,(R u30 (R u22 Z1094 22) 30),Z2135,(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨Z522,(R Z1393 u89 89),Z2356,Z3610⟩,⟨(R u71 Z742 71),Z1585,(R u121 Z2516 121),Z3990⟩,⟨Z892,Z1825,(R u22 Z2760 22),Z4153⟩⟩,⟨⟨(R u7 Z342 7),(R u71 Z1172 71),(R (R Z2194 u44 44) u171 171),(R Z3259 u125 125)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1487,Z2376,Z3691⟩,⟨Z777,(R u30 Z1620 30),Z2594,Z4034⟩,⟨(R Z940 u3 3),(R u37 Z1885 37),Z2843,(R Z940 u3 3)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z948,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u57 Z2920 57)⟩,⟨(R u71 Z364 71),(R u22 Z1183 22),Z2211,Z3294⟩,⟨Z591,(R u30 Z1501 30),Z2388,Z3749⟩,⟨Z785,Z1652,(R Z2616 u179 179),Z4043⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z996 u28 28) u148 148),(R u101 Z1941 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z443,(R u57 Z1251 57),Z2267,Z3352⟩,⟨(R Z647 u69 69),(R u30 (R u22 Z1518 22) 30),Z2437,Z3942⟩,⟨Z811,(R Z1734 u33 33),(R u60 Z2656 60),Z4070⟩⟩,⟨⟨Z183,(R u22 Z1030 22),(R u57 Z2080 57),(R u57 Z3106 57)⟩,⟨Z497,(R (R Z1364 u28 28) u155 155),Z2333,Z3445⟩,⟨(R u7 Z714 7),Z1568,Z2485,Z3972⟩,⟨(R u22 Z869 22),Z1773,(R u37 Z2712 37),Z4135⟩⟩,⟨⟨(R u71 Z320 71),(R u7 Z1145 7),Z2144,Z3226⟩,⟨Z531,Z1426,Z2365,Z3644⟩,⟨(R u71 Z751 71),Z1591,(R Z2537 u97 97),Z3997⟩,⟨Z906,(R (R Z1843 u44 44) u164 164),Z2796,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z964 u67 67),(R u37 Z1909 37),(R u57 Z2924 57)⟩,⟨(R u71 Z369 71),(R u22 Z1194 22),Z2220,(R (R Z3315 u120 120) u124 124)⟩,⟨(R Z596 u74 74),(R u30 (R u22 Z1505 22) 30),Z2401,Z3756⟩,⟨Z794,(R Z1656 u94 94),Z2639,Z4048⟩⟩,⟨⟨Z155,Z1000,Z2026,(R u57 Z3011 57)⟩,⟨Z452,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2278 37),Z3382⟩,⟨(R u30 Z664 30),Z1553,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3951⟩,⟨(R Z833 u145 145),Z1751,Z2663,Z4074⟩⟩,⟨⟨Z187,Z1067,(R u121 Z2102 121),(R u57 Z3117 57)⟩,⟨Z505,Z1384,Z2342,Z3500⟩,⟨(R u7 Z723 7),Z1577,(R u57 Z2490 57),(R (R Z3976 u56 56) u120 120)⟩,⟨(R u22 Z877 22),Z1799,(R u101 Z2736 101),Z4141⟩⟩,⟨⟨Z334,(R u71 Z1158 71),(R (R Z2168 u74 74) u122 122),(R (R Z3234 u64 64) u191 191)⟩,⟨(R Z544 u67 67),Z1434,Z2369,Z3661⟩,⟨Z768,Z1597,(R (R Z2565 u58 58) u178 178),Z4022⟩,⟨Z917,Z1865,(R (R Z2805 u86 86) u120 120),Z917⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z976,(R Z1931 u166 166),(R u57 Z2928 57)⟩,⟨(R u1 Z389 1),Z1225,Z2251,Z3321⟩,⟨(R Z623 u5 5),(R u30 (R u22 Z1509 22) 30),Z2414,Z3823⟩,⟨Z798,Z1723,Z2644,Z4056⟩⟩,⟨⟨Z161,Z1011,Z2055,(R u57 Z3015 57)⟩,⟨Z456,(R (R (R (R Z1339 u74 74) u89 89) u94 94) u122 122),(R u101 Z2311 101),Z3388⟩,⟨(R (R Z699 u74 74) u94 94),Z1557,Z2462,Z3958⟩,⟨(R u65 Z849 65),Z1755,Z2683,Z4105⟩⟩,⟨⟨(R u22 Z264 22),(R u30 (R u22 Z1087 22) 30),Z2117,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z515 u3 3),(R Z1390 u89 89),Z2346,Z3599⟩,⟨(R u71 Z736 71),Z1582,(R u57 Z2503 57),Z3983⟩,⟨(R u22 Z882 22),Z1818,(R Z2748 u125 125),Z4148⟩⟩,⟨⟨(R u7 Z339 7),(R u71 Z1167 71),Z2188,Z3247⟩,⟨Z557,Z1447,Z2373,Z3670⟩,⟨Z774,(R u30 Z1608 30),(R Z2589 u122 122),Z4028⟩,⟨Z926,Z1869,Z2824,Z926⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z991 u28 28) u148 148),(R u101 Z1937 101),(R u121 Z2942 121)⟩,⟨(R u65 Z424 65),(R u57 Z1244 57),Z2258,Z3325⟩,⟨Z631,(R u30 (R u22 Z1514 22) 30),Z2427,Z3866⟩,⟨Z802,Z1728,(R u60 Z2649 60),Z4060⟩⟩,⟨⟨Z178,Z1021,(R u57 Z2067 57),(R u121 Z3039 121)⟩,⟨Z461,Z1355,(R Z2325 u125 125),Z3425⟩,⟨(R (R Z704 u74 74) u94 94),Z1562,Z2475,Z3964⟩,⟨Z864,(R Z1761 u97 97),(R (R Z2698 u120 120) u124 124),Z4112⟩⟩,⟨⟨Z291,(R (R u22 Z1099 22) u150 150),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨Z523,Z1421,Z2358,Z3613⟩,⟨(R u71 Z745 71),Z1586,(R u121 Z2519 121),Z3991⟩,⟨Z894,Z1831,Z2770,(R (R Z4154 u56 56) u120 120)⟩⟩,⟨⟨(R u7 Z343 7),(R u71 Z1174 71),(R (R Z2195 u44 44) u171 171),(R Z3260 u125 125)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z1495 u89 89) u94 94) u125 125),Z2377,Z3696⟩,⟨Z778,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2600,Z4035⟩,⟨(R Z942 u3 3),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R Z2853 u103 103) u120 120),(R Z942 u3 3)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z952,(R u37 Z1906 37),(R u57 Z2921 57)⟩,⟨(R u71 Z365 71),(R u22 Z1184 22),Z2217,Z3300⟩,⟨(R Z593 u74 74),(R u30 (R u22 Z1502 22) 30),Z2389,Z3750⟩,⟨Z787,(R Z1653 u94 94),(R Z2618 u179 179),Z4044⟩⟩,⟨⟨(R u65 Z68 65),Z997,Z1957,(R u60 (R u57 Z3002 57) 60)⟩,⟨Z444,(R u57 Z1253 57),(R Z2270 u124 124),Z3353⟩,⟨(R Z651 u69 69),(R u30 Z1519 30),Z2439,Z3943⟩,⟨(R u1 Z814 1),(R Z1735 u33 33),Z2657,Z4071⟩⟩,⟨⟨Z184,Z1041,(R u121 Z2093 121),(R u57 Z3110 57)⟩,⟨Z499,(R (R Z1365 u28 28) u155 155),Z2335,Z3446⟩,⟨(R u7 Z716 7),Z1569,Z2486,Z3973⟩,⟨(R u22 Z871 22),(R (R (R Z1787 u3 3) u33 33) u39 39),(R u37 Z2716 37),(R (R Z4136 u56 56) u120 120)⟩⟩,⟨⟨(R u71 Z321 71),(R u7 Z1146 7),(R Z2164 u122 122),Z3231⟩,⟨Z535,Z1428,Z2366,Z3645⟩,⟨Z758,Z1592,Z2541,Z4017⟩,⟨Z910,(R (R Z1844 u44 44) u164 164),(R (R Z2801 u86 86) u120 120),(R (R Z4163 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R Z966 u67 67),(R u37 Z1910 37),(R u57 Z2925 57)⟩,⟨(R u71 Z370 71),(R u22 Z1196 22),Z2221,(R (R Z3316 u120 120) u124 124)⟩,⟨Z597,(R u30 Z1506 30),(R Z2404 u39 39),Z3767⟩,⟨Z795,Z1657,Z2641,Z4049⟩⟩,⟨⟨Z157,Z1002,Z2029,(R u57 Z3012 57)⟩,⟨Z453,(R (R (R Z1336 u89 89) u94 94) u122 122),(R Z2299 u173 173),Z3384⟩,⟨(R u30 Z668 30),Z1554,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3952⟩,⟨(R u65 Z840 65),Z1752,(R u60 Z2667 60),(R (R Z4075 u56 56) u120 120)⟩⟩,⟨⟨(R Z189 u67 67),(R (R Z1072 u69 69) u86 86),(R u121 Z2106 121),(R u57 Z3118 57)⟩,⟨Z509,Z1387,Z2343,Z3501⟩,⟨(R u7 Z725 7),Z1579,(R u57 Z2493 57),Z3978⟩,⟨Z878,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u101 Z2738 101),Z4142⟩⟩,⟨⟨(R u7 Z335 7),(R u71 Z1161 71),(R (R Z2169 u74 74) u122 122),(R (R Z3235 u64 64) u191 191)⟩,⟨(R Z545 u67 67),Z1437,Z2370,Z3663⟩,⟨Z771,Z1598,(R (R Z2567 u58 58) u178 178),Z4025⟩,⟨Z919,Z1866,Z2806,Z919⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z980,(R u101 Z1933 101),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u1 Z398 1),(R (R Z1231 u86 86) u120 120),Z2253,Z3322⟩,⟨Z626,(R u30 (R u22 Z1511 22) 30),Z2418,Z3824⟩,⟨Z799,Z1724,Z2645,Z4057⟩⟩,⟨⟨(R Z162 u3 3),Z1017,(R (R Z2058 u103 103) u120 120),(R u121 Z3036 121)⟩,⟨Z458,(R (R (R Z1340 u74 74) u94 94) u122 122),(R u101 Z2313 101),Z3390⟩,⟨(R (R Z701 u74 74) u94 94),Z1558,Z2463,Z3960⟩,⟨(R u65 Z853 65),Z1756,Z2689,Z4108⟩⟩,⟨⟨(R Z269 u5 5),(R u30 (R u22 Z1090 22) 30),Z2122,Z3198⟩,⟨(R Z519 u3 3),(R Z1391 u89 89),Z2353,Z3602⟩,⟨(R u71 Z739 71),Z1583,(R u57 Z2506 57),Z3984⟩,⟨(R u22 Z883 22),Z1819,Z2753,(R (R Z4149 u56 56) u120 120)⟩⟩,⟨⟨(R u7 Z340 7),(R u71 Z1169 71),(R (R Z2191 u44 44) u171 171),Z3257⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u30 Z1457 30),Z2374,Z3689⟩,⟨Z775,(R u30 Z1609 30),(R Z2591 u122 122),Z4029⟩,⟨Z932,Z1870,(R (R Z2829 u39 39) u56 56),Z932⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),(R (R Z992 u28 28) u148 148),(R u101 Z1938 101),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u125 125)⟩,⟨(R u65 Z431 65),(R u57 Z1245 57),Z2260,Z3327⟩,⟨Z632,(R u30 (R u22 Z1515 22) 30),(R Z2430 u103 103),Z3868⟩,⟨Z803,Z1729,Z2650,(R (R Z4061 u56 56) u120 120)⟩⟩,⟨⟨Z179,Z1022,(R u57 Z2070 57),(R u121 Z3040 121)⟩,⟨Z493,Z1358,Z2329,Z3427⟩,⟨(R u7 Z707 7),Z1563,Z2482,Z3965⟩,⟨(R u22 Z865 22),(R Z1762 u97 97),(R (R Z2699 u120 120) u124 124),Z4113⟩⟩,⟨⟨(R (R Z296 u69 69) u86 86),(R u7 Z1135 7),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨Z525,Z1422,Z2359,Z3632⟩,⟨(R u71 Z746 71),Z1588,(R u121 Z2523 121),Z3993⟩,⟨Z899,Z1837,(R u22 Z2771 22),Z4156⟩⟩,⟨⟨(R u7 Z344 7),(R u71 Z1175 71),Z2198,(R Z3261 u125 125)⟩,⟨Z577,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2382,Z3742⟩,⟨Z779,Z1639,Z2606,Z4038⟩,⟨(R Z943 u3 3),(R u101 Z1891 101),(R (R Z2855 u103 103) u120 120),(R Z943 u3 3)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478454 ok2478454)
