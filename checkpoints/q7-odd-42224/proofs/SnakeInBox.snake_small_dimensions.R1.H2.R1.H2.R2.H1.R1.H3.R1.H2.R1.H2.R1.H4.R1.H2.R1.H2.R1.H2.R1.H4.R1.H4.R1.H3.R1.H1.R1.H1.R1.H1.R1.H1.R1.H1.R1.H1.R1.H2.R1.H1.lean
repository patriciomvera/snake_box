import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1717823 : Store4 := (node (node (node (node (node (node (lf 141839281831940) (lf 125358553464916) (lf 141839281831940) (lf 141839281831940)) (lf 30239724216359) (lf 14832738445) (lf 16846250171)) (node (lf 14027202705) (lf 12819243183) (lf 105180088500219139439820828) (lf 3490073)) (node (lf 10330573015638421438472) (lf 11437512784544503578662) (lf 1062977070777794724) (lf 3490133)) (node (lf 88521357631641) (lf 4228309023) (lf 7449927727) (lf 138548666662936))) (node (node (lf 10000375941) (lf 26940786663461) (lf 46734814781461) (lf 1720442135784570974)) (node (lf 29139004497941) (lf 11215841098488869093392) (lf 9298167940976811344028) (lf 3424553)) (node (lf 10404369013426501148690) (lf 11585104751532957909018) (lf 57731273498665) (lf 3375461)) (node (lf 2617548835) (lf 1441187619047604256) (lf 1153051262549885104) (lf 105564391079976))) (node (node (lf 92368641532036) (lf 32438613270563) (lf 6510288981) (lf 3252619)) (node (lf 86321931657349) (lf 3691421747) (lf 123709622460577) (lf 3408183)) (node (lf 2214846487) (lf 139101174472891) (lf 7449960547) (lf 3359091)) (node (lf 55528894275619) (lf 117111747289221) (lf 2056419) (lf 138550008840236))) (node (node (lf 1433759) (lf 103915728511147) (lf 9224371956933029675162) (lf 3211535)) (node (lf 1252030385236402194) (lf 12550824099) (lf 15772442787) (lf 3227975)) (node (lf 14966579351) (lf 139100905906333) (lf 15906726061) (lf 3408255)) (node (lf 125906229436579) (lf 1925325) (lf 17181884648) (lf 126456051843126)))) (node (node (node (node (lf 10872832132) (lf 1867876) (lf 10872832132) (lf 10872832132)) (lf 56628540203047) (lf 6510223377) (lf 208915598884972)) (node (lf 3422773267) (lf 16040452267) (lf 121510733455517) (lf 3277083)) (node (lf 119307817394313) (lf 105015642841255) (lf 61029808136231) (lf 3211615)) (node (lf 88521223381137) (lf 106115691372719) (lf 17248936173) (lf 100066027552796))) (node (node (lf 7231862348606289805445) (lf 10920940892388331929636) (lf 12544200349672429617172) (lf 1720439936224313406)) (node (lf 46732801155093) (lf 11879702697) (lf 6510338139) (lf 3195179)) (node (lf 120409073885339) (lf 138001528627387) (lf 15638257893) (lf 3506533)) (node (lf 11208532131) (lf 869299194305052832) (lf 974899) (lf 125355600674856))) (node (node (lf 9887797112474236461060) (lf 102816082665643) (lf 15101272277) (lf 3326211)) (node (lf 117108257235077) (lf 3959873587) (lf 9445746396616225063072) (lf 3522871)) (node (lf 4228112411) (lf 103916399599773) (lf 9224444023324234498218) (lf 3449251)) (node (lf 29139809902597) (lf 125358017388676) (lf 1859763) (lf 116560312827956))) (node (node (lf 2214731785) (lf 6936768500368374268044) (lf 68725718605909) (lf 3326223)) (node (lf 86871620378770) (lf 169328347856932) (lf 13134568226422340206660) (lf 3457353)) (node (lf 35736342749209) (lf 35738356244535) (lf 16980484325) (lf 85772107743256)) (node (lf 99517145063557) (lf 7315529805) (lf 2056315) (lf 1523770)))) (node (node (node (node (lf 4630618117) (lf 126458870415456) (lf 4630618117) (lf 4630618117)) (lf 127005338443943) (lf 123159329734800) (lf 141304224522429)) (node (lf 10403111059) (lf 1450033) (lf 123709890928797) (lf 3490077)) (node (lf 972865490711134344) (lf 1107989974220161190) (lf 128108608643239) (lf 3342687)) (node (lf 106113677861009) (lf 864796144299262110) (lf 17248919729) (lf 123155772080156))) (node (node (lf 22541666230281) (lf 92919941079177) (lf 121510599237781) (lf 17249050849)) (node (lf 46732801122309) (lf 106114751766673) (lf 14967062686) (lf 3309873)) (node (lf 10478164982626875818004) (lf 9224227824150620029098) (lf 15638257833) (lf 3309933)) (node (lf 11476983971) (lf 1153027620096835744) (lf 811091) (lf 100067101294636))) (node (node (lf 95118293049477) (lf 1053944579064422562) (lf 1794139) (lf 3514795)) (node (lf 117110136348821) (lf 3959840787) (lf 6778806307) (lf 3350935)) (node (lf 6375858207) (lf 106115557138589) (lf 68726792478765) (lf 3391869)) (node (lf 55528894341157) (lf 7047094341) (lf 974951) (lf 126455917625396))) (node (node (lf 5436219409) (lf 8707709976289488437388) (lf 68725987057749) (lf 3211543)) (node (lf 13745439023113) (lf 169328347742228) (lf 13134568226422339960868) (lf 3260747)) (node (lf 35736342732817) (lf 4362592311) (lf 16980484269) (lf 100065759117336)) (node (lf 125906229502117) (lf 7315628109) (lf 8389615675) (lf 116561118134336)))) (node (node (node (node (lf 78582687194285503361908741) (lf 138553901154406) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 819750800968704162) (lf 14698586323) (lf 1139548160517701820)) (node (lf 29138736029715) (lf 35737416605737) (lf 139103053717709) (lf 3178789)) (node (lf 32437539397651) (lf 9076653868811560468630) (lf 1108013067185963174) (lf 3490145)) (node (lf 8265006124671624773784) (lf 35738356162593) (lf 1153052362330144944) (lf 94569274638376))) (node (node (lf 92918464454789) (lf 1044928033423917192) (lf 972894631594852500) (lf 17248821441)) (node (lf 99516071190675) (lf 11879653521) (lf 12986944728738600517664) (lf 3473717)) (node (lf 8117288054694580748428) (lf 9224227823600260169882) (lf 1908905) (lf 3285391)) (node (lf 29139809902627) (lf 6778691653) (lf 2056439) (lf 1409068))) (node (node (lf 385055) (lf 59926403964965) (lf 8255135771) (lf 3178765)) (node (lf 1237015) (lf 12148170899) (lf 15772459235) (lf 3473729)) (node (lf 14966595743) (lf 139101174472861) (lf 13429720636300764741676) (lf 3506557)) (node (lf 95119098552483) (lf 12101532535098593296392) (lf 2023607) (lf 116560447045686))) (node (node (lf 11879456905) (lf 7449485359) (lf 68725718556749) (lf 3375385)) (node (lf 84628054144109948558278664) (lf 846776247694688404) (lf 130307497435301) (lf 3375445)) (node (lf 53328528744465) (lf 34638576148511) (lf 130307497500845) (lf 1245208)) (node (lf 8412490009117514285188) (lf 14832738501) (lf 8255135803) (lf 126456722931776))))) (node (node (node (node (node (lf 1204357) (lf 126458065109076) (lf 1204357) (lf 1204357)) (lf 56628540153895) (lf 15906480269) (lf 16846119099)) (node (lf 1543675923) (lf 16040468655) (lf 139103322218715) (lf 3522841)) (node (lf 119307280507029) (lf 11437512784544503578646) (lf 1892455) (lf 3539285)) (node (lf 106113677910173) (lf 106115691405495) (lf 1648378493627318318) (lf 92369446043676))) (node (node (lf 11074183301) (lf 57727112241189) (lf 12544200349672429731908) (lf 1720442135784570942)) (node (lf 46731190542357) (lf 97318524526761) (lf 9298154428528259072156) (lf 3457321)) (node (lf 87421711769747) (lf 11585104751532957843482) (lf 7047274537) (lf 3391845)) (node (lf 2885984291) (lf 1441187619047604256) (lf 1007735) (lf 116559507521576))) (node (node (lf 24740957921293) (lf 58826892337187) (lf 53332287332377) (lf 3260675)) (node (lf 99516339658901) (lf 3959857203) (lf 9445746397716005191888) (lf 3424567)) (node (lf 4228128799) (lf 103916399665325) (lf 7449960491) (lf 3391859)) (node (lf 29140078370853) (lf 125908377182341) (lf 2056403) (lf 100067638165556))) (node (node (lf 11678236816) (lf 130303739125925) (lf 1810525) (lf 3244303)) (node (lf 100615582834835) (lf 12550824083) (lf 1876069) (lf 3342663)) (node (lf 1318945) (lf 7084401006900703232156) (lf 139104127639781) (lf 3441023)) (node (lf 99517413531813) (lf 1925339) (lf 17181884632) (lf 138550679928886)))) (node (node (node (node (lf 1089541) (lf 1884262) (lf 1089541) (lf 1089541)) (lf 10847144907794660253730) (lf 1513262256791060496) (lf 208915598884956)) (node (lf 10134659219) (lf 12819226791) (lf 139103053766813) (lf 3326235)) (node (lf 720660063086346376) (lf 100617327796375) (lf 108203214782563847118798918) (lf 3244383)) (node (lf 106113677893785) (lf 106115691372703) (lf 17248936113) (lf 102265050841116))) (node (node (lf 1122313) (lf 10920940888539839889416) (lf 121510599237843) (lf 2105597)) (node (lf 29139004465157) (lf 12953460911) (lf 6510338079) (lf 3260715)) (node (lf 120409073868947) (lf 105015911211163) (lf 128108608659625) (lf 3539301)) (node (lf 11476967587) (lf 1153027620231151792) (lf 1007715) (lf 126455112319016))) (node (node (lf 9887797121270329483268) (lf 102815948431523) (lf 14564368537) (lf 3350935)) (node (lf 117110136316053) (lf 3691405347) (lf 1859683) (lf 3359035)) (node (lf 6375596059) (lf 139100906021037) (lf 1941613) (lf 3187075)) (node (lf 55528894308389) (lf 21878325319) (lf 1728691) (lf 1474612))) (node (node (lf 3288473609) (lf 8707709976289488486564) (lf 51133398294557) (lf 3457297)) (node (lf 100066162565266) (lf 169328347856916) (lf 13134568226422340206628) (lf 3490121)) (node (lf 53330676293663) (lf 4362592315) (lf 15906676941) (lf 92369177608216)) (node (lf 125906229469349) (lf 5436448781) (lf 1024123) (lf 125356808634426)))) (node (node (node (node (lf 2483200005) (lf 138553498501216) (lf 2483200005) (lf 2483200005)) (lf 127005875314855) (lf 1728595) (lf 1153060609606910172)) (node (lf 14161207443) (lf 26941189365801) (lf 139103322218701) (lf 3522845)) (node (lf 972865490711117960) (lf 1107989974220161174) (lf 1108016365787996386) (lf 3375457)) (node (lf 123708011454617) (lf 864796144030826654) (lf 17248886961) (lf 125354795368476))) (node (node (lf 1677860873) (lf 128104447402149) (lf 119311307415701) (lf 17249050817)) (node (lf 83417800140907063963435012) (lf 12953460909) (lf 1843297) (lf 3375413)) (node (lf 10478164982626875768844) (lf 9224227824150620029082) (lf 1908965) (lf 3211631)) (node (lf 8338730055520019054755) (lf 1613893) (lf 811059) (lf 102266124582956))) (node (node (lf 112711552966797) (lf 1417261) (lf 6376104027) (lf 3522821)) (node (lf 117110136283269) (lf 12282405043) (lf 7181492323) (lf 3375425)) (node (lf 10805829787) (lf 139101174472885) (lf 68726792429645) (lf 3416479)) (node (lf 55528357404677) (lf 5436383241) (lf 974903) (lf 138550545711156))) (node (node (lf 82209907429036952849055752) (lf 3288719403) (lf 53332555767837) (lf 3227927)) (node (lf 18143619768329) (lf 103366241173668) (lf 130307766132963) (lf 3293515)) (node (lf 53328528777233) (lf 4362592303) (lf 15906480301) (lf 102264782405656)) (node (lf 125905692565637) (lf 14027432133) (lf 1007723) (lf 1572928)))) (node (node (node (lf 10000343173) (lf 1035923583082487970) (lf 14295916691) (lf 1153060608667254972)) (node (lf 46730922074131) (lf 26941055115281) (lf 121510330736797) (lf 3326247)) (node (lf 50031738724379) (lf 1531963) (lf 1108016365787996326) (lf 3514795)) (node (lf 8265006124671624773776) (lf 1441187619047604256) (lf 1071986469257216176) (lf 98967321215016))) (node (node (lf 92919001325701) (lf 1044931881915957384) (lf 990909030104334484) (lf 3162371)) (node (lf 99516339626131) (lf 12953460881) (lf 12986944728738332016672) (lf 3506485)) (node (lf 8117414157133615939732) (lf 106115557187765) (lf 1925227) (lf 3309935)) (node (lf 55528088969251) (lf 6778560517) (lf 2023651) (lf 123156845821996))) (node (node (lf 148437157003280) (lf 26941055082509) (lf 104576584825608357357961242) (lf 3195149)) (node (lf 30238247673875) (lf 12550856883) (lf 15369789603) (lf 3506497)) (node (lf 10671579287) (lf 103915996946589) (lf 13429788191944845393964) (lf 3539325)) (node (lf 99517145063587) (lf 12101532535098593280008) (lf 16577781943) (lf 1490998))) (node (node (lf 14026940553) (lf 7449468971) (lf 51132995575837) (lf 3408153)) (node (lf 10330573015638421454868) (lf 103366241058964) (lf 1062977070778040516) (lf 3391829)) (node (lf 53330676293657) (lf 4228341815) (lf 139104127393965) (lf 123155503644696)) (node (lf 1368103) (lf 15906480325) (lf 16980599019) (lf 138551351017536))))) (node (node (node (node (node (lf 1335429) (lf 138552693194836) (lf 1335429) (lf 1335429)) (lf 30239724199971) (lf 1712209) (lf 2072701)) (node (lf 3422724115) (lf 11745452199) (lf 123709890977949) (lf 3195163)) (node (lf 119307817394327) (lf 11437512780695877238806) (lf 61029942616103) (lf 3359067)) (node (lf 106113677910169) (lf 106115691405487) (lf 16040943847) (lf 94568469331996))) (node (node (lf 13221666949) (lf 26940786647049) (lf 12544200349672429731860) (lf 1720442135784439870)) (node (lf 29138736029701) (lf 106114751783085) (lf 9298167940976408625308) (lf 3506473)) (node (lf 102815008792731) (lf 94905178124557991190806554) (lf 7047258153) (lf 3424613)) (node (lf 2886000675) (lf 175926222913568) (lf 974947) (lf 1376296))) (node (node (lf 24740957888517) (lf 58827831877675) (lf 5973385241) (lf 3285391)) (node (lf 117108525703317) (lf 3557187619) (lf 9445746397716005191840) (lf 3473719)) (node (lf 6375612447) (lf 103916399665309) (lf 16040960235) (lf 3539315)) (node (lf 24741763391493) (lf 125358554316997) (lf 2056371) (lf 102266661453876))) (node (node (lf 1187857) (lf 103915728511141) (lf 53332555817045) (lf 3260687)) (node (lf 100615985504407) (lf 1482805) (lf 59930162520101) (lf 3408201)) (node (lf 35736342749213) (lf 9298010295745849426076) (lf 130307900350637) (lf 3473791)) (node (lf 95119098552453) (lf 15705260236) (lf 16510681304) (lf 105565599039546)))) (node (node (node (node (lf 872488965) (lf 2064508) (lf 872488965) (lf 872488965)) (lf 100616656707747) (lf 15101206733) (lf 1711436586065690716)) (node (lf 10403094675) (lf 16040452263) (lf 123709890928845) (lf 3391773)) (node (lf 972865490711134356) (lf 105015642742935) (lf 108203214782563847118798886) (lf 3277151)) (node (lf 106113677893777) (lf 105015911309487) (lf 17248919785) (lf 116558702215196))) (node (node (lf 22541666164741) (lf 10920940892388331929608) (lf 119311307530437) (lf 17249050849)) (node (lf 46731190509573) (lf 97318390276241) (lf 1576312652513886238) (lf 3309867)) (node (lf 1286173) (lf 138001528610971) (lf 1908967) (lf 3359079)) (node (lf 12013838499) (lf 1153027620231151776) (lf 1007699) (lf 138549740404776))) (node (node (lf 9887797121271134789636) (lf 129205167038635) (lf 15101272217) (lf 3449251)) (node (lf 99516339626117) (lf 3691405331) (lf 6913040483) (lf 3391803)) (node (lf 4228112407) (lf 139100906021021) (lf 68726792478821) (lf 3219847)) (node (lf 55528088969221) (lf 5436399685) (lf 1126035161941164210) (lf 123157382692916))) (node (node (lf 5435957257) (lf 8707709976289488486540) (lf 68725718605853) (lf 3178773)) (node (lf 1253401) (lf 1387137825643986964) (lf 13134550210374361710628) (lf 3195211)) (node (lf 35736342732825) (lf 35738356211759) (lf 15906676909) (lf 94568200896536)) (node (lf 125905424130181) (lf 6241755205) (lf 8389615723) (lf 126456320278586)))) (node (node (node (node (lf 4630683653) (lf 126459138850916) (lf 4630683653) (lf 4630683653)) (lf 127005875298467) (lf 6107603027) (lf 1153060609606910140)) (node (lf 7748434236364146507923) (lf 35737416622125) (lf 123709890863261) (lf 3178785)) (node (lf 1269787) (lf 1107986125593821334) (lf 9076870068535266394278) (lf 3408225)) (node (lf 123708011454609) (lf 860289795624386718) (lf 15638077617) (lf 126454307012636))) (node (node (lf 2751602697) (lf 128104447402121) (lf 990910679573217476) (lf 2105569)) (node (lf 83418980732527781374738436) (lf 11879686289) (lf 53332690051153) (lf 3391797)) (node (lf 103914654638229) (lf 9224227824150619963546) (lf 15638241449) (lf 3244399)) (node (lf 1351717) (lf 5704884293) (lf 679987) (lf 105564659515436))) (node (node (lf 253969) (lf 26941055131685) (lf 6241869907) (lf 3547567)) (node (lf 7822122132367603810436) (lf 12550840499) (lf 13060772241828668530722) (lf 3408193)) (node (lf 10805829783) (lf 106115557073053) (lf 68726792429613) (lf 3441021)) (node (lf 55528894275589) (lf 12101532535098593296452) (lf 7986798647) (lf 102266795671606))) (node (node (lf 10805715085) (lf 3288719399) (lf 68725987057741) (lf 3277079)) (node (lf 48930482233367) (lf 103366241173652) (lf 130307497681061) (lf 3342667)) (node (lf 53330676293661) (lf 4362592287) (lf 139104127590605) (lf 105563317338136)) (node (lf 125906229436549) (lf 14832771277) (lf 1007675) (lf 123158187999296)))) (node (node (node (lf 11074084997) (lf 1035927981531652258) (lf 1744981) (lf 7986733119)) (node (lf 29139004465171) (lf 35737416605713) (lf 139103053717661) (lf 3375401)) (node (lf 10404224882845128286226) (lf 11584834533905444192282) (lf 1908841) (lf 3539297)) (node (lf 8265006124671624741008) (lf 175926223028272) (lf 1153052362329948336) (lf 100066832859176))) (node (node (lf 92919001391241) (lf 1044931881915941000) (lf 990910679573102740) (lf 3195139)) (node (lf 117108525670547) (lf 7084346957107568115856) (lf 12986944727638820388896) (lf 3522869)) (node (lf 8117414157133615939724) (lf 106115557187757) (lf 7449976939) (lf 3342703)) (node (lf 29140078338083) (lf 55531042021381) (lf 2023635) (lf 125355869110316))) (node (node (lf 1302673) (lf 11068532857727317475340) (lf 14967087323) (lf 3244301)) (node (lf 30238650343447) (lf 12282388643) (lf 15772475619) (lf 3522881)) (node (lf 12819095707) (lf 139100905971885) (lf 15906726117) (lf 3359103)) (node (lf 99517413499043) (lf 181426532859980) (lf 16577798361) (lf 123157516910646))) (node (node (lf 11879587985) (lf 7449468967) (lf 68725718556701) (lf 3424537)) (node (lf 10330573011789929414664) (lf 1499191) (lf 1062977070778040484) (lf 3424597)) (node (lf 53330676293649) (lf 4228341791) (lf 1957999) (lf 125354526933016)) (node (lf 30239321546787) (lf 13758931085) (lf 16980599003) (lf 1736788))))) (node (node (node (node (node (lf 1335443) (lf 1835104) (lf 1335443) (lf 1335443)) (lf 56628540137507) (lf 6510223437) (lf 1711436586065690716)) (node (lf 1812127763) (lf 12819226795) (lf 139103053766869) (lf 3244315)) (node (lf 119307280507017) (lf 11437512784544503480342) (lf 61029808365607) (lf 3277149)) (node (lf 123708011454623) (lf 106115691405471) (lf 131407344877742) (lf 98966515908636))) (node (node (lf 13221798021) (lf 10920688686960707141640) (lf 12544182333624451366932) (lf 1720442135247568958)) (node (lf 46730922074117) (lf 11879702701) (lf 1826911) (lf 3522857)) (node (lf 102814874558611) (lf 105016045559963) (lf 15638257893) (lf 3457381)) (node (lf 87650737709102135901454371) (lf 141300197744829) (lf 974931) (lf 123156577386536))) (node (node (lf 42334217805837) (lf 10994736874783114616866) (lf 6510288921) (lf 3293443)) (node (lf 99516071190661) (lf 3557187603) (lf 9445746397715736690848) (lf 3506487)) (node (lf 2080595991) (lf 139100906021045) (lf 15906726059) (lf 3252619)) (node (lf 55528357437477) (lf 116561924366468) (lf 1859795) (lf 105565196386356))) (node (node (lf 3288473613) (lf 130303739076749) (lf 68725987057755) (lf 3293455)) (node (lf 100615985488019) (lf 1387137825643986964) (lf 59930430971941) (lf 3424585)) (node (lf 53328528793629) (lf 1564735) (lf 139104127639725) (lf 3539327)) (node (lf 125905692598437) (lf 5436448837) (lf 17181769944) (lf 116560715481146)))) (node (node (node (node (lf 2483101701) (lf 125359358771296) (lf 2483101701) (lf 2483101701)) (lf 100617059377319) (lf 15101206673) (lf 208915598770268)) (node (lf 14161191059) (lf 16040583343) (lf 139103322218709) (lf 3440925)) (node (lf 972861642219094152) (lf 855784546461073558) (lf 108203214755541699262988326) (lf 3318163)) (node (lf 123708011454621) (lf 105015911309471) (lf 15906709681) (lf 1277980))) (node (node (lf 1677795333) (lf 10920940892388331913224) (lf 121510599237829) (lf 17249050817)) (node (lf 46732801187861) (lf 11879686313) (lf 15034212510) (lf 3522861)) (node (lf 51129237069845) (lf 7010609527555859234970) (lf 15638257833) (lf 3457383)) (node (lf 15235063971) (lf 1153027620231053472) (lf 1007667) (lf 98967589650476))) (node (node (lf 95118293082253) (lf 1053937981860438178) (lf 123159866671256) (lf 3482023)) (node (lf 117108525670533) (lf 3959840803) (lf 7181475939) (lf 3440955)) (node (lf 6375596055) (lf 106115557138605) (lf 59930565189677) (lf 3375485)) (node (lf 29140078338053) (lf 4765294601) (lf 2023543) (lf 125356405981236))) (node (node (lf 3288604689) (lf 8707709974640019669132) (lf 53332555767885) (lf 3195157)) (node (lf 18143619768341) (lf 1387137825643986964) (lf 13134568224772871192612) (lf 3244363)) (node (lf 53328528777241) (lf 35738356211743) (lf 16980484301) (lf 98966247473176)) (node (lf 99517413499013) (lf 5167947789) (lf 8389615707) (lf 138550948364346)))) (node (node (node (node (lf 4630814725) (lf 138553766936676) (lf 4630814725) (lf 4630814725)) (lf 127005875364007) (lf 5704933395) (lf 1153060609606779068)) (node (lf 1220629) (lf 35737416622121) (lf 139103322218653) (lf 3359011)) (node (lf 32437673631771) (lf 1107989974220062870) (lf 1071984270166999206) (lf 3440993)) (node (lf 8264866511433774596240) (lf 1581121) (lf 1153052362330144976) (lf 138548935098396))) (node (node (lf 2751668233) (lf 1044931881915957412) (lf 990910679573217428) (lf 2105537)) (node (lf 86321931657363) (lf 12953460905) (lf 53332690051105) (lf 3424565)) (node (lf 6936696433977169445004) (lf 9224218816401005428890) (lf 15638241449) (lf 3260783)) (node (lf 24741763391523) (lf 6778626117) (lf 13651140118577370775602) (lf 116559775957036))) (node (node (lf 385041) (lf 59926672416811) (lf 6376087579) (lf 3383707)) (node (lf 7822230218758660702340) (lf 12148170915) (lf 15504023779) (lf 3440961)) (node (lf 12819112095) (lf 139101174472877) (lf 59930162339885) (lf 3473789)) (node (lf 88255274378863047984037892) (lf 12101532535097922191368) (lf 2023655) (lf 105565330604086))) (node (node (lf 10805715081) (lf 4228259887) (lf 68725987057693) (lf 3326231)) (node (lf 10330320810210796666888) (lf 99517749035156) (lf 130307766132901) (lf 3211601)) (node (lf 35736342700049) (lf 34638576148527) (lf 139104127590573) (lf 116558433779736)) (node (lf 6641602578041397330052) (lf 15906513101) (lf 8255266875) (lf 125357211287616)))) (node (node (node (lf 13221568645) (lf 1384489) (lf 51132995625029) (lf 7449862207)) (node (lf 46732801122323) (lf 35737416572945) (lf 139103053652125) (lf 3408169)) (node (lf 10404368998033204142098) (lf 11585104751532957909034) (lf 7047274597) (lf 3228003)) (node (lf 8265006124671490523280) (lf 175926223028256) (lf 1153052362061512880) (lf 102265856147496))) (node (node (lf 83572548509828) (lf 32438747504683) (lf 1777753) (lf 3227907)) (node (lf 117110136283283) (lf 1466419) (lf 123710025179345) (lf 3359031)) (node (lf 8117414157133615890572) (lf 106115557187741) (lf 7315742763) (lf 3482023)) (node (lf 55528357404707) (lf 125908377247941) (lf 2023603) (lf 126455380754476))) (node (node (lf 1433745) (lf 11068532859376786243596) (lf 14832853147) (lf 3162383)) (node (lf 1252017190694215698) (lf 12282388627) (lf 15504007331) (lf 3547567)) (node (lf 12819095703) (lf 139100905971869) (lf 16980484331) (lf 3383707)) (node (lf 125905692565667) (lf 1794253) (lf 140753999036632) (lf 125356540198966))) (node (node (lf 14027071633) (lf 11879702695) (lf 68725718491165) (lf 3473689)) (node (lf 10330573015638421454856) (lf 11437260579116744491030) (lf 1044961022799544484) (lf 3473749)) (node (lf 87046200935750735069642768) (lf 4228309039) (lf 7449960551) (lf 126454038577176)) (node (lf 56627600613411) (lf 15906611405) (lf 16980598971) (lf 123159530176596))))))
set_option maxRecDepth 524288 in
private def p1717823 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x270e189831101ca23aa35bc5eb0d6d27062be8622937f0e2c1c48062937b07440e187a887c70f841f1491d8c1612962d68422894312941ef84a08d6f1adc48e860a9377135c26c8586937307641258268936f0b0c17749b58eaa181a4d9c5eb0c4926c60278189027d18ee3a5863b000126be2dc89ad8ade184a4d5c2eb1353217421248998a7222624d3c4770c151bd637a83dc934b0b541a182f8934703fc4a183a49343040435a82ea933f16f421a48b1862a0c4c14588b0933b0bdc2e5843893371c9c275499988e210924cbc5ad0849265616082e89327037406d882c91f7072c47d49638772258a4c8c35b05e522be2da84248d4722bc351498f8c1a243e4878424931b16e44c5c63710650836106888292ab0ac415280629183181c393c8c10e4d22d61a782f28d07111c4aa4681916a1a0233ec7490cf9195632a86828cc3198402d49898d6a04024c3c3f30b41261606882f48c9f193c35149838af625224c0c213062125fe2dc897d8c5e17824bdc1a9110520d62e285b9000e022c41a831505160c4a4bcc08b05e925de2e282f292eb20c411746a18e921a824b9c52709f925c6051895492df0b241b482031272222c116496d8c5620ca4b5c3a3106320c4350496988c610a2377c6ef07b9259e0b6839e92cb1c8c34f4963899a13a24b0c44302f603ea4afc0af12bb11cc4ac495b89da16c4213495988820ee4214495786ce0c424aac16f12a1254e2228951806e04024a7c44d0bc525361ab862f0c35252e05484268e0f083418846f1838a08ba322c70707ba1914378494980a609c21bbc20106ee0c024a3c71b0d0120962e084d9104a184a4a2c39b128720c433e494186960934137493f8586215249dc92903da24ea49ec2d3062924ee11c84fd09fe0fec00f83c6927317541018300926f13ac2d58608926b1484101822890bf16bc2d4885e9267080c291822a9263246c30a83f911ed24be29986370bc121ce0bd88730c1124b605482f08cdb0cec44d40b5800202d431d874b0cd924ae1a98616925307b41e184fe89bb161426e8512924f0dc41ce475d8eba1d7c35942a98552018a492c2bb0556018a491c2c305d124863a6863c923f17ac304491d8e921d5248dc61b0c2e067e2af856f11e906660cc805d033d01a60358069074518a6054844505d616d421346278c52168c31349198bea0c7a48bc5a90b5e189248ac5ab0b5e13b4489c82b05d1244614682830475243e3aa86fd8e921bf2486c5d306f60c0a485c631114d24262d7860a920f1a440318905824a0e3c199469184921a4244bc127112d240e37683dc8d230e3419846518ca21a42480c2d305e9195e32b86cb06410e1e1258336870b0e141c3415382a60ccc19b88e182ae238247fc2a300c523f61a6861691f70b0417748f98316042a47bc5fb11eb17f41f248f3893a0d6430b48f190d21d3a477c23b035208f2476c383062523ae107806291d3217421348e78bb21792472c2a90475238e15781e704792386143806291bf135c27d48dd86ba077417c468d8ea61a3246dc3a511b3227417848d78ad213f246ac54b08c6184a469c3fb07f2184a468c2130471233e1ae82f2919b17ac2aa8608919717c430548c9855e08f2463c5ad0c15231631585e0918716ec27e48c18e7e1d5a45fc20d05ba0c5245ec2ed117720ac2764387870e018a45cc7270e7e1bfa45bc5bf062d22d638d875891670a04458c15700c522be32786b88d27195434947238ea61c8a456c1db05e522ae16b82f291530d4c17948a78ae21852452c47d0c19228e33886858e9a1a12450c35305e9227e16c80b905e9227640e86d48d531d34354484390861a3244dc2d505e5226631585e6912f106c04a47258e921c92355c6890e721aaa44ac6170fe60d4c3e545078a0e188a282c5050c45217e42f839c912717642f148918bae14a42ef488f8a6e179a446c8690e25222e41b869c89b7136c27f488986f6189235fc6bf0ebe19e2443c05b07ba1984442c74d0dd9220e188831502be03a2440c5bf05ed21fe43f86be885b171c21684fe90ff195c369839e90fb124421b487b8a66177a43cc5ff10ef127430b48758bae14a42f04873907e0e9238cc71b0e3121c622585e48ea312e43a887530e2921be1b8839e90db0b6405f82f490bf188c42f875c8d931954364486b88e605d425c48698ebe1d72433c2d3062521962ff85cc8d871d24361486388321732430c17b0745217e3af86d28d7b195435e46b58d6a1d4c33d485d8e021aea42dc47d0c151d063a085b690b3034417c46e3809e09c2334c6e30c97016c325866890af11dc25c485583860ba2429c1d105d12146299856d09f9213e04b82f4909b072c174484b8c9a1d52380c6510e01212616182ea908f09c413681ab04a121060bd8840908b20fc1cf48438ea61b52420c39f0c1620fe36a883d8ea61d4241dc44b0bc51cb63af872c90731b4c41bc75f0d7d20d6004821b01160c52419c5390bc120c63a486d6905f04cc09880450232045c416c00100b618f43a686608c83000431fc6410c7d20ae35c88298e7e1c9a413c2c105d51b7632a86dc8df71d4c37d48258906124c1f24823812e0be2410c00107ba18fc3a386ee903f123c30943e387c6128a326c64d0d6d20763a986b486570d24195826c8a5f14bc109823a9037080c28685b30601) (ReplayFast.packedGroup 6 0x115c3868689095a047c221816f13cd05ce2b8894c82cf105c21240478eea1d7c1bd876f0c5e0b9c3b682c90eee215435986cb106e24e43a4877f063a1da40578167008e11cc50140478d76194435986cb026204cc08b811b0086011c325882f0dea09042fb831e82cf18bc173876d05922154359883712721dfc50186b3106e1b2c31782e70eda1d240b98167066a19d416485f5121a0c8408c80de863b0d6430d86170bd217ec2fe8321022a04f420183e485cf0d5c4f24057863a203416080570fce1dcc31582e70f66282c14c881d0daa249a173c2c113ca0d84505878b103a05b436a886e80af0b041b480571412283450587b713de070c36982e7106e1b2c43480a1014a2542506c369103a1b544f787b894131db4502c9ef13fb1b5440e885480af0b041298a0513fa2824505878d01420b9c0e48056941702a41754a0986d2207436a8a0792ce1e3a355c11f0d56091a502c36905821ddc4fe8769015e0bac359881d106e1b5449c839f0efe05d4501c5d70ef618b44ff431d863a20324a8c90d01b6254402a89ec864b17d4311832504f6150c39dc05b0e76160a3f7c2d703ba0bca18ec31d0fde27f61b089e893bf0b6405d82f48d5b021c0fe89de80af0da4164878d12ce174c2fa86d3106e1b2c434890d13da0c0448c862301b6015c0fe85430003000435682468fdf1fbc18ec31d13fa1f14315835f123527f61b482c913fa0d7c3d789ef0da620dc49c879f0fa2280631589ff8a5a17824fec62b1235067e0cf861a93f715bc1f249f9823e228c06f49f585320e7419086970da927c641b8938904706d441149ef85320e7218ec2fd063927b61bd85d30592243444a83008fdf27c44f689ef0f2e27d43f749ef93de18ac4fa878713ef0d744f249f586d2028c0b6896713e71b5c33e895293db1f244f6880493e31e044f6876e93df1f144f6c35d13d318ac4f249e78146040407d802d006222543a549e58c2e186c2fd85fd0af60f9218ec7a5063a1ff44f287c10f5e1db43d889e70ebe1ed24f3c785087e279a4f2c31d0ffa27943e187e30ee21e244f4875f0fad27a6051843f053205b44f449e5863a1de43fe89ed0ea5225610089e48ea71d4c31586370ff51d4e40688950fe61f2c1a985e10ea6186a4f6c43f13ce1e3a4a8c2c90ba617d448c83210c4a090422b863e8d0f1a1c08f431d863a25424f5c23f105927960fe899292a3203431588950bc5241e0fe81b7045522562dc88948cd319a41e5431d8ffa0c743d8879d0ee21dae3c48445053205b41d286d70cfa028c4a8431d863a241c222876a920f241c222876c920f0a6422287810ee60b241b4839d0da620dc49c877f120e11043bd479f8bae202a18ec31d0f0a1e2c3c1879705320b241b4839d0da620dc49c897f0f2911ee29484d708b313fc27e83fb87f60f1a18ec9e50f321e7c3b582c906d2259c051816d0da61b5436b86cb0df619f407d8101005e00cc18e824112310c7606d80a3059219244c9823f063a0c7c22c85ad0bee109423d86f493cb279c4f2878093cf028c0b689e706d21ecc14c89e9806e0e944a1810093cf0e7c36b867d12a127963b6877305320b241b4839d0da620dc49c877f12ff175c3158902920f175c31689038a5a177a3afc3530c5e186c30b897f0ea7163c1d8474d838e08ba3a5c5d306011d261648201047e0c042d1831e8e8f11dc0ba81308e8b170c21b46e386921b8a3a1c24b0e660f9239fc2c10d320bac39cc81d0d811cde26c85cc8e5f0b8c17080088e3f0b14163864088bf04941c7832e854b0cf415282b1070a018c092832e8257117c301812b0e370b8419b470f8b9610ea382c78303961e4a34cc2c1060518ee16083008257180c004812b05c60cda28bc5170b76146a095c12b0011075e31d86410d321bbc2a981d68de709b4375c56107c91ba612683e48da30d2448346498da2192234dc6d10d351a2e368868a8cef1b4433b43dd8e1e0f7202dc70f00b5000638780008c871ce432146e78e721cda26ac74709a919ce3a386728dc31d1c37046df8e9a240a31ec74d0c7919be3a6866e8cb71d3432d46538e96194a00cc6df00311a9e36f86a68d5f1b7c35746cd8e921b9a32fc7530cbd1a5e3a986cc8cd71c6c37540738e7e01ca333c73f0e5d198e39f86e888b71d7c22d41a78ebe069a2dbc7450b6d197e3a185b689ab1c7c26a445b8e0a116a1eec6f307b9069e34b81a680e719ac039405b8cce016a329c65f00b5191e331805a8033194c00c40018c8e0002321c643000119263248000920f0b6c4834971888225c24a0c56712811a4616d869091bb0b5c46e490d85922432471c53511c5219e2ec886693c7133428649e18cea0cd619a805a93bf037c490c001124219c2442c2c7058a07243204709895a0f7444287088c7b18f400049dd840608aa365c75f0d9522ce03e88b28e831d7c3a042a7856a0a9c03149db84960cc2399c601066118fe08f80010c7e1a1a376c3dd0b061bb43a68732915f22bc17549d987fe100413649d790960bc2487c90f0c15274e16d834913a5275616d89d38c02093419843f587ea0ffc2ce49d18ada14024e7c42108451a5602d865f0e961a524e6c05f00ba0e52332c5eb0c150cd639c8664865f0cd42e2832e9397072c3de49c9858224e24e3c6a30451271649a86a305d910862d8842109d9)) (q (ReplayFast.packedGroup 6 0x298e1dc852514c313a42d8842294bf0c7c190853f023e1a2c37a4953814605b44a94a5d882a11a4524860a94b70bd417d82d905ae29660fa8008948f1e144ef80088f2b1e540668a4694af1ed43c44a5586b602ec17c4a5385a60bda528c6630dfd293e1ad82d30eea293617a802303ba2542525c44313312106238884094931d5437e8422948f25443ca4a45882e109a51dca211475133e2678a08948705040a784b894830b4420b865e947f09e43764a3d8afe142a1bbc2c906ed0de616480dd06f128ee51c888702d20dd41cf4a39852e0dcc1ce46a98d52198251bc2f305f60b6416b87b4916b07c445a4a35853e221a518c0e101fd28b616489388e630dec31145598ab20f761ee873094430a7c0bb83a48c8b1e441ad87ba890319142404a1585a6240417981f503e2078400480bb0f091bc616c800887170ec41c583ac845308a4320802d0de108a60db81fd045122561808895060527d60bb864686f30de4181498782f60e7a4bcc5690c25259e2b487bc927f15a43c9438181b20c4a1bfc38106fe1982490c71f0ddd205616282c70392190450c47f182ea0e7a007c229001e08b23f6c0bb0f6b0334004446b88ca12e208dc415023611ac3da845a8fd7251c08047e78aee18623f2c169029e03ea3dac41508a610923bbc92101c10b3e167870c84af17d425582568e1b06ec26884210e81011e02387a48d7f243435f89608e0b0dac3124047808e2032253c5d9088a00dc169863510260dac0bd839f0dae19f4350895312e203fc04b879701b20bdc17a8315036a0d6c0fd87c10532089a1c5c38b12490ff61b38866874f0b4c188831511060e9c4bc437d8586282a18ec6d507390b9e20a84650849095e1be862481fb0454253846081af00ac0804047808e03f43f387770fb2176418e87c9058618ac06b87f1145e0b9c28e87b7038624bc296880110060ba401b84cd0d661ae4365864f105208bc27582910a96095c1d7861306ce17a418f40d78fce1f24161877701ae20041fe81cb0dcf227417443fd87fa1edc27bc36b13dd0ff64f283610f1a04e61b5896681af0e5c3f387c9058614cc2b4861b0c2617042f485fb0bfa13f427d836b004e13dc3db836303ee27d400383e5022a035c1fe813889ef09944c3431d8bb21ddc3f3862b0bc214744fb87b70a66200401b81c7063a1fc41a9891a863b27dc3db82990dcd0c5e1af861681fb011c3bc84f70c561c1418e8a210e1a03f429989ca81fb147405480fd0faa1764299852d0bc61fac3f6843f077213340ffc4ed0e561ca435e870105da16d44a540fd8586282c35986cb0d76251c35c864f0a6620a4380851d01521f941488037088a254c511822b01fa01bc3ef81fb04ea03640a085d90a5a0c5418b86610762205416f82dd06ce0d640ff80090f6a1e4a3f2c2c3142a282a3dac5f500160c8408c863c8e1b02a43f287b5127e070c29986bb0d721c343fb4a21863a02a451881c3125a1aec35c8701105228845178a230fbd28862b48a2c863b02a418e853305ce2882519c3b1075a0e2c4aa4a2d945a184a518c7b1145f17642f04a2d8b721782510c7e50fee0b0c0e58a0b0d761ae4386c7011052288a18ec0a90e1a27941ab87d70fca1fdc2ec82c30396177c505843f0d761ae4380882906391c362bb894d0fe51c1631580a90e1a1c1429989cb125a1aec35c87011052288414c87bd1447111418e4a218a66272c4968a158d72193c28e8a148e0b02a42998a2d0a3a02a40b685710c360d843c98705125a1aec35c844507721c04414895a8e1b18ac0548a210e1a0a4414c8a230f66272c3d887bd1092176435d86b90bbe1c04414843f0639288e51080a9144628b651587eb039624b435d894712a528ae0548a299092207436a8a2786d60e7a511c5710c36184c1b085fb0bfa288a512c40d07c91c363158a210e1a1fac0e5892d0d7200dc292864f045d272e0e189ca944328841488a24930f261c1f24a258ad2168430985c10bf617f427d83f307c9288e4b983e5081a1682510c7e90e1b02a43864a1f913a0e7a50ec6670d71286e0e188da94330dcc1ba86468e1b1c3442444f7808e18ac27b87ca9427133429084ea9407028c2398a1312e113de27b891b06a61fca3b5c6ff105213b227bc7790ed617642f185e1087e13dc1ae835f14060a643dc4a038a5a14cc28e85d9140605b43c287930f2a00dc1dc84cd038e283c50bc72b09d9285601b822e942719ec508c6fb12b1280e28e85d9074a1b5c33e86a1006e280a3b5c91b06ba0d7c3b587b0941f1a9c32a8a0289ef17642f082d313ca186c3ba84f705e928360bd83a49413071c2754a0385a608bc11681b503f60bdc18a809701b203f24f3c311062a057c4bdc08b01d125ce0bd816d0f21254605d800890df0a2c10d482f9012071c3dc478b89ae25ca373c22f0c9e1b64373477585a60bca3b9c5d90ebf14cc2f04753877213b23a4c46508de1bd2386c81d0daa1b9e1b5839c89ef008c27b85f783f2001c4bd44038812101c12f4047808e20321b4c4cd0a1d0c7629283b912b5011e02387e884bf12a4255888680af00c40bc8100808f015c023875306f60c743f940438536010c12f431d8ffa17d42e982c902e6282c35986bb106e1b2c43489470c4a188c3dc85d30c76080448680dd01b60b2449c85f512320c8412285830dce) (ReplayFast.packedGroup 6 0xbba48ec4711552258a21dc6fb107a24721e1c929078610ec26c849b09120f92584c439086e0fe41e442dd8a3e13341dc86fd0e4a25642768097036a0bda106c2dd041900e6156803903ca08f2383c2dd0e0d10ee49480cf0b8e10ea583c08b06252c162a584fa81d3084c18a4091812203a2581c5d106e6160431146b582ea11cc35a48ad85ae22b2580c34505e902ee00480bb0f252bfe2ff82d5068e0cca57ec78906be277c57e82d70012295c0f482fa95fb1e244ef82f305ea076c52b4afb8e021d544cb46f58a9a154c37a4af9817e0022555c75511990dfe2e9837f0cc212ac31246b58d6a12e21ccc6370fe909ce31b87f280cf19041b5831f074209cc0338646834705f41cc831f034609cc416415b82f6287a074c15b01d122de052802f02011dee020811083ff043400d811081f3111429281fe8127024c07c852f951e084c29888b7155503e6109851a8127084c16f831106ce0c54071815f01b2024c29885e5087e2a3c31a86370c560aa4297802b0f1e03e43bd87f50f9a08dc0da8acc81f31f2c07c877895ef05d42f58af588ee1d4207cc16f014203e433d867d107a1b5c0b7839f154e1fea555c58b047523462c58236916f084c298851b0a32172426f8315062200240af828f0072018a049c09304260b4c18a85310bca220c08388d1074f07a4194c1db0011024e10982d306220c540af8a8f01c60e9c28d8ab50fe614c410982d3062a2a3c07183110116294c0f182f503d606d404985e5087e0ca41a385cd099618d43c7880d1012201c3bc87b90aaa05ec23b88cd15561d543ac87250e3213bc1e884bc861f22dc1874a1f806e111c08041b3850e0a2c0d948ab83c222aa4cbc9970c0d21661ad88589337109c2d884e89293266c46645ef88da17ba0aac11302aa043a13bc437086a025c1d988bb05e1054613b84bd097201c40a8864684eb09e413a850c813b027417545278a4e237a2b0c49f0ade1862128c27104d2158412840f3831a03ca0c1c2af129103ce0c1806281e303c40798a1f05d52bce148823a95e30f1c1f082828bdb17b42a8860895df08dc11d801d007d292e23884431351231e41e86fb08e2231c5254aed8a721792575c2b30ada13ec27e85a103e60fcc1e34ae9876610d2573c17b088611c425c488d8c4a223425c4ae58a9a06ec410487d81a221f21b7c09b014e18f21b6c36f06da1b24353822b045a07340dd829f13261984536830495c72b643ad860a95c3080c1b885d30bd60b0431d8ad90d821d6c3b3881d0c12182c31189b3109a21541f8857f08a6156256cc2c10dba1af43648ad907392b7e29b85e495bb11c430545ef8bde182a56dc60b0c120fc423386ee95b30c0411082e8896f174c2f582c115b20c0411082e90d6619344348755096d2b662f586c10d8620f43b184b78c1612dc4d94ad78baa080c49983cf0a1d2b562eb8902922b14940e583b9122a1082569c5d70a52179254fc29f153d2b4631a85330bcd2b3e0da8a52959b02840b6898993120bc2565c5d910752b2617882e9158f029438f4ac58cc2191c31e871f01320baa550c18d030626fc5504ac38bb22b0629b85e0935302a44d4875b0eaa1af437e88ae935302a4484860b141616b44d441ff877207fa55fc7250eaa247a386c1cb09e224543864abd86e60dd4443488585e2221417547518ea2182a55dc86913652ae61cf894301fd2ade00d80230471146e298851a956b0a3c1c84ab38a9a247a528ca5107b51ad635a871491e323c448f4ab18bb22abe29685e4955b28641cf4aab94a606d42758aa98e4e183a553c4770cc9136e29984da954b247c1b88844954713343ab4aa192aa0eaa548c5c109f9270643489c093cb27944c3465983c6233a329ca9109f50126329865900912a7e0be83a4953b030c17a4a9b819210e400f810e9533121c21b4a978bb220ca54ac5b109dd0a0e29984fb07e616842cb82830b0d284e0e58a1293ff175c4ff4a938b7213ec27e88d31523009c1e34a8f8bae14c42f049e5913a0baa426c2c110991ece4f287b28d6b1bec212468385e21ad4341497792ee1852546c61b0c2a2a2e245849f15091cfe054873e951322e421141ff815207fa0acc15909612a1e3a086b2950b17ec1f24a838892178a540c2d7041929fe11b823900f200fa53ec4fd0a0216ec21985e4926315a430a89310b8213ea41cc93910720e8a53dc1eb0a6e0bdc2df85e094f3124c30d4a758b7e178a4cec2f7133a0b6416b8a7494ef135c28c497592ea0e9246bc53511ad29d61e1800894e70dbc538c16b073d217642e82ea85730a1415c49db85c2276a537c2e3024e0cca15cc1b1049d0aa615c82a891db0b041b8830291d3078c16a834305e5196e0f18774898b207437d862885db0b6c47641ff839607fc2d985b111d20bb20a4c1630989012e09881330292012c32d866092af07ec4ab41ff839607fa2a7c0250791133e2a784ce94db0b2c166863c94d719f438b450b8afa142a531c85503861ae4327893294bb18dc533475794121554386c8290eae1822113c2d301fe040406c8097062a294c0fd81b5044d108622084710c161d5439286fd0e9e0ee4292895914c6297421185530a9a16d42d3841708421bd438681cd0c9129a614d899294cf0acc1a783b0941315545044a6586a20bd2146c5d70a32144c10cc28d0431))) (q (q (ReplayFast.packedGroup 6 0x16842288585144924de2d385a90152282c22286bb0c9a1c043aa8427123e0ecc58249138ba2202a42fc80d0ba2202c42f86e712fe201c22487fd01f2149c404485f8dce0ecc4bf843f0b4e16a440384490ffa252c38186bd14151a8e4b284ec845f16a4351822e8dcf111c37381c3039606d42e888091016217c3c589671019217e37381cb0ba2202440581b50f16152c48f885f0eb523fe344811e8dcf05ec47f85a90dce0e9247fc29f02f6174c2d482e90d7619344a386d7130e0dd450c8673143e00dc04c8a3090bf1af436e85a9130e0ba45108a3906ea07240dc8ac48ff7195436e8315062203641b380ff074600ac57947f985b60c523fac62f068218523ebc62d0bc51f1e1af871a8bd307a42f447a183f60c723a5c29104e102ae05582f08e37030c48046eb883600222f4c0c705f5162e04c86948a93217c4fe839c892b0b5450e445f868e0bd21ffc1f113490cb60be864a85ff080c17f431d85922cba137c29904dd0ab631b8a2e854f23044b142a585820dc43a5426f924e20fc48f42678396244c509424b893e077e24583e483b318b424b8616835f0e7441f88cc824b013c2c58573035d013e1a4824b009e162c092845f04cd04f617880b10e3d04962c583490496013c09282a503bd04962c583490496013c18e832d116604f40ec82ad04de04941ff413d863a0d24027824b0b1604f419688b305220d9c3d0879d054e15cc092826f026e077404b879b073a0e1e44e8826865b092c0ef431d8b160d24125804f065e0494133c2a703bd04f6125834904ce04f42f4832e84cf162c1a4824b009e077e2b9826c827b162c1a4824b009e04f42b9826e827b22cc1488367043e162c27081b3069200141c3824b009e077c0da81dd0a920cb409e813708c6125404b8267063a1f1c3fb87f90fae0b044e2431d863a1f443e187c90dd61f3a18ec72f06391bae49a8a110d3d17a609282a68b170d2400283870496013c1f2871b024a2ce400283870dd50c1e55f8a1285ff0c1c2d482fe8acb1ae432688290eaa24da0d7c5d7009e092c1a4826f035206ba28ac7610c4506be1a4824b009e09b40d7852d0a2a162c2f044e1809e092c002838706922c84270826f04da06d40d481af03ba076414882a5054e1524092845f0b7217a42ff832f0fc61f4c3d687fb06ce22cc2b285d3026e206404b852d11f614544e086b287ff0ffc09e47438b661694180456586e21592379c09f0c79159649a888b139113861a48005070e092c02781df102e17fc2a4404f800a0e1c1a48053009e1d0a156c9b9055a23fa0efc1df09c209ba03cc15d11660a04031807902251526170824b06920cc419b815d009e00141c385488367092c0028387069206cc3a1832f00a604942a4c2a70de506ce0d9804f116615240ae82a68a93092c0028387069204f438d849b07c913862b28b3a84cf203c3d387cd0fba2ccc3fa41b3809e092c002838706921bca027c24b000a0e1c1a482e100a6013c1f2838509c21c6c300815d0da20e4c0d9828f04ce1522379c26d0ae61bca42cc1dd10b12cee2bc83e496730a9c1364b379472119a59ac0a102da236a599c39d113a2132598c61507fe185a597c37b0e951cbe40e883d12120baa055c0ab0e3d1a0e0508682870f0d2409486030e5e0e1a0b3c09b02cd2cb617d82f305ae295a1fbc59f07ee166203fc52d00fd05e607081789657073c38f4aab8c9a2aaa594c471085105e60bc803101fd195e08a8656964f15541dc860c964b0adc1d8471b8c021c6a399c60302520cca2a3c5470e65158630a85610916157c1f24b23866a19d40704b0186e21f7a55dc98715761b4a233c5eb1566247c305855308ce221a563c81d107a0bc41748ac716152a861cf86d30daa21a440e86230b520ba250ec0c316011a560e481b90c8105fe34a817e8e9b245c49c45d58a4a1d321b6c2030baa00dc1b68b22860b072c26682c10baa080c18286c10d8a1c8c3278667154213b2287c5210a1d23b62e988ec8a1f13342ea820311f628742874b238406175401b86c90d4e24e41838933045a0b2c0e6829f052e264a411c7030e56109c41184ec964315cc3754b1f889a2c4a56bc5bf15390a0e2b582828127176c04942278bb2089a550c52315ad298e1608a62923b147c48e481b86aa2a822fcc5d51035046e2fc811a9503001c5404b1d843e011a3a1c2e10e8509fe561827e830715cc0c14835800620d24b1c51f12c5146e2eb851a94ab0b6452a415380ba054a1ccc6350731149e2b4852692cf15c44b34b1b82fa191a0d8c1b10435229e31588a68d471a8c1744b198b76116258bc4b508452bc60fa8af109f52c5606381e905ed2a6e29c85e68193112c00185d90b7a032401d8a9b02ab0554075487f8ace185231dc87f0c752c4e29c86350bcd2c461dd81d509d929ee266851f09d514ae10985db0a5529de05483b9084d14ae2958a7694a30b6c107838d0621223e528842287f7127c30d427f8a6e223c56081eb14f616ec00d84ff09fa10cc1fd401b800a006c55b8025047a13fc13f84d704392c3e051895c8bcb11242f243698a3e0da2106c0070419234610988d10a2d2c3628f84cd0ea51026204817d09792c2e5598ada94c31c8c27640cd876e0eec410407f8b32167c1fb807f082102ee3c980cd0175183630687550dfa1c945304aa983a2) (ReplayFast.packedGroup 6 0x1b2c3a086dd0d26105c033813287232b0429b84fd0b2208f20cdc15703360e4250ec13d021623ac2ec88bf05b60c4c4598009122a255e29c823c922b06d40f6876b93621f2c3c788090a3e0ee44af84cd0ed523ae09e85d9117e23ac01d800891d704f42ec86a9021624540c083090a720a02435c2a90479215e3548856861f21ac3f4830f0e2521ae3fe886b0f1d215e0c080628d5300f40c4810a861f21a4354430991d60c3a140c2db06120e44140823a8f8f188c581857f04bd1c162398175111a16b455f46a98bea1c1209ec7f3027a201a28ac4cd07722a24276413d8f4a04f41d989b10f8e1764169843f101a202c2f584710a461994210874f0eb2202439688690e322c0c28a878f02ea215c25e840309a615fc35489570a1914562ec82d30186245452981f503c200240718867127a0a2c28a47c78bb222bc3f4836b0bea1f1c21f880b0f1e05d4239888d143a0d743dc829907421b4c36d88690e322c0c31184bd0afe100a50ec5d905a60bd417980b9018e040c00481a9127922be169834705ea0bcc081893d03522cea09ec7f3027a201a437ca8712451bce1b0838c827b1f2c1d9813d0de51fe616d87f910de0c4a379c9b10f4a10fc042c80d101617ac23886650e9e1d6c3aa875910d21b7437e87191606287420480850cc2191c0dc81c90d2a1bcc20b8998827b1e941d9813d115e26c253bc5ff14ed22be21f85d90f1e22bc0ba80af14521fa2457c5ff0f1e05d423980af0d221b541cf8b3d06ce0d2c1424691903a1bec457413d93620ecc09e87e915e615263dc83610f720e363158571151904f640585d905b60d342ff8905050a0e34031806506ce1a441298299073a152436986d50b0221a440e8855122e12ac09e428585b60cc4188828503611a461a686909363112c3fe469185b617642ff87b9009e1a44368821b062a040c4d8848b093e0f942b3862b0c2905fe1ce839f053e05fa59ec78f0f7205d459e4b4183de002259fc2990f752bd60ba8af4967b0a641d24b3b868e240459cc0b9018e0022597c1ef0f71145606182d30626145408546a98c4617ac40642478d52091a05ac083016929c614f8a1882cb05940b8864681571a540554a1d86ea29c209ec7b90c8e070c09e8854815702ac17443f98a4e0fe450e49cf87721c8c37d89cf12b12c160b584b8943b149c2b483c7004e1e2a1d9c51707662c1238dc01d008114560618a1d05ee0e4400e8b3887671c6c4038add089610fc1d9843b8ffa2cbc3d243b38a5a28bc2ed821515ba135c289857d0b121e2c46f81f507660024071886706ce1ff43c7880d08e617ac21d8514965f203440485eb08411c6e22582d30bb604b438d80c306be0d1448a8a530fd206d42968b3b165e1e9c3ff8645101e204c29283b90aaa2334393c72709e12cee2ed821514a6135c0fa85130012038c433810b156a2ce602e8040965f17d43d287fd101a2c862108808960b2c1428bc2130bb614c428b4b05960a201a58dc89d12452c163e587f30f4a112c2ed843f14021b9c4064915820a1d42060c0b701820022373c5eb0ffa11c448a860b10121d6c3ac84d70a5221d436e87190a2628e420485890dce02123abc1c30a4a1d5a44bc2db01c6225a3abc7570aaa16cc2b24a1b8532286a579c1c315e502162f584710c161d6c35e874f10d20ba41788085058a02c431e86410cc2286425589b295e7248c44e84f6827f04fc014849f0789220e2fa82c306d60c8436786cb0d2e1934369876105d228e41cf82570d2a2c6a3a8c1891161187617b81e91611137e0bd85a3088611c4420861d0ea1085626f8214800f001c4414add8a5a18ac5174ad3845e1f2a55fc0af0d692a860c8818500c529de1a586149477168c56e4215842a14620cdc05f033528c622087fc834705ac0d14a258312044a117c22f0a5d27f62d383b90882108a42fc5d10ba61f82297c5d30fb508be42f822f0b9e244c29882130ef2145e28c85170b920c54071852e8ea71694292875290bf173c42f89fd089a178c31a885e942718d456a485f8b9e217c2f0852d1225217e489862b10be27f2508ca490cc9217e2e7852d10e220343d288070ffa11c4508885f03962022508c52d0b9e2b4c26b844b0a261ff42c484710f1606d442f49fd845e1de24eac1691589051e0a38450905720ac2774579869a0cca280c3b311bd0efe1df83e489370efc2bc85008783126c1e045658aca0ba2441c2151105271632a80d901fd27062af89fa9037206c51948b992c622e44d349b98ffe125c3c6414d829a03fa4d3c44514ed259e247854e887b118c21e4937937a272c3cc48d38b46269a1e0c0cf078210f2468c9d507c9228e55981c103ad21e61a68878804b10d401284368a9f10d421b88d30a9d08be2e987db0ba2202c11788a30f4a18d454748a391462a3c10985310b46173c403827302f6234428c8517036a17242be831106ce2a82451c22f0f4917964258a0a810301ec040823a845f08bc2e985d104e61794405485f8b521ade35b82e88dcf06d43c545e58fb616662968a2e88a3021c08f88a301c108be2e8880b0a5a08bc2e785e50dce201a117c85f0dce244c11787ff01f21144407422f9226217c11788090ffa114626b8529126d08be489803710be16a40e5852505d21594117864d0a9615342a986350a5a0a4436b8a3b0b32)) (q (ReplayFast.packedGroup 6 0x9262398175111a16b425d40b7816e1e920fac41701bd02de00e80b702ea197c1b881f504922014171c39f0daa20f4553424986e2133a0fac3710659077e0d58008831318ac43d40b78f1e1ff405b865f06e206240fa87ca831320341b883d082d712543e540b78ffa021405b87cb06be2a743158a74827704dc1c687ae821b2a2c48d40b7816e12ac254865f06e203b4160810d0fd217d456c87670c4604ec486831d06ee24e40fe816b0b6e105c4fc888282d715042c187350e7a13540b581cb00cd04ee2fa8371058228143608837103a1a5c3698849132a0c8418f8a39013e06e42a186aa821b0dc41608a05069a17fc23540b78cbe0dc404280b70fd20b242fa86250ece1b7436484f7121a24e406c8ad9026e04ec061810d05f6043c0c4871a827725fc3e8413786be0d843d7410d8186043205bc34d0bfe164a029c5ff069a02dc171812714de0cdc1268249072604dc09d805303bd07ce2ff834d0fce122c24f805103e625041f2465f803a1f6a2d5c5ff069a0934131824b0c31164e31583bc8b1b105c4d545498c5615222c0c83d0cc915de10189e28543080c18e405b80b61ac4150455b815e0e1e1c3839e876707341d9406d80da12f21eec3dd0ab502162258085100d158609784228a9314cc49840858fe602143d244bb8bea1ad43f4809708b10216042801d09761e3c3ed83710ffa133e0ba847308f6203225dc78f065a12961b887da865b1f6c07687f10da61b5c35082bf1016148c007416b82d60cb223dc8450cc90fae0f882f2874f129431140858896021440341af853206ba15fc5d7140102163d2801d0fe610fc3ed8371057e02140fac0c30ffa20342f5847103ea0d6c30587b90eb61b744f741f593be0bd417d82d7001210840fa8808800b175c2948004810b1f2c3fe880d010a175c37342bf8fb610fc23d80c306be277c17a82bf05ae0d7c17d83710ffa0fac00486d30daa07d40f7883710d220243dc89390a4a0e9a23dc3710f960b04502854888d7229c3dc445985aa117a1f5c35f13be0bd417d82d7001227bc59743d18bd611c4571439382ae0e4a10cc5190a2606a410c42cb85aa2192007c72d106e0dc4101893907220bfc2fc82cb059a053c2c080df0ce219d4007863c877b158430b400589ae0a3428c8005035211ea085c57714ed01be037810a874f0ee439181c7099e273c276846f08ca16ac3a183a70c4504fe028813e87670ef427643a784021bb21c8c83710d21d320f0c1f503c20022194c37106d61f52007c335053e003a133cb09004e10e20d8c2490361076e2f8823481c7074417840b985a6076c05c80e283b700ec06582f703b607ac13340e381960bdc58a8328817302e4071810e807314e4464401d803a00e42ec8aec861f1e4416fc47d01561d6c3324235858621ba00ec8070072007416988e7046a2ac4299843b01960bdc16f88e70a3a08e640685eb04710b7e0f781dd04cf1bac5844239901a1e94405880915461ee200ec7f30bb200e411c8acb10e20b7c29685330b2616343d287cb003a1fa4161836b0bea2034405880904ce072c2a9892300ce1acc0be88690f8e26ca00ec5d9003909b640b819b0f25007640688090bd6066c3ab878f0f72031444b804f069200243fc805101ca09b41388249003a289403141238ae2048a16fc2df04710c2e1a587ae86130e7c36986d510d2207448b82e88247031409142df8c562b2a140c34d0f1d08e601c8ab10f4a08d43e58a31010a1ff211ac0390bb218ac2f1409d8d7a1b7404e878e846702ac3ad4231838623644f7420f9032066e055875b154d02ae35e86dd013b059405582c70139059651c8165073e29c41d2418189ee1ee20aec4cd0a42282209ec34705e5048e24e83610e8a1862085c0710975040e3c28aa70f81031e254846a80cf2c6c5134039900e04f41d980390bb2202c03380b9018e040c45f800880cf26c42ec8a53036a078c0f583a70f72202407184cd0a3e0ee4433893d09da08c411987250216048c3aa819b119a22bc40640398bb204f41d98039020622fc3f9880b012e10fc4d880c10f1e14e40c0847302ea17ac57b8665121e1d3c3aa87590b621cb443486fd0e322c0c21484bd08060f441e68a3c80730ecc4058067027a041c07280e30bb226c429c815d0e0e002401c830b0472079410740398bb2270c01c886b041f1ee40da81ed1012133428f83b909da1c943aa88cd03032314406415d861a0aa411d406780ce1fca091c10b0d521d440c082810611019e09e83b300ce202c09187cb0bb20b7c18983670f1e05d40ae810b116222cc032839082bb176416f831306ce0c541078003089600ac01e8231046a018c1c7815d0fd202542fa82c30b8e104c22c830e8723255c0da843f13621e3c38280af08e60e442148425076a16d42d682ef0eba1f1a1c8c6f90e061bf443486bd0d261c5c1778133097a16bc1f587c68247176416f831306ce0c54107800308961aa442b806302160e3c091802b046208d404a85c70826116440587e907220b0c3e543918bea0c3e21f89b11012133428f83b90cbe1d0437287610df20f6c58b862480cf04f42ec88bf0766002401d880b11d604f42ec88bf021628740cd83130b920afc0048163001624541c8843f0896202426687e90bea26c43e5830f0f1e12ac05784730ed6257c0e086f90e06) (q (ReplayFast.packedGroup 6 0x9b60da81cb0386203c3dd85330ada13f42e0826d061d01ae1b887dd06d61fa416d85d906ce02a449686bb128e09240bb88db00d60e0407b42498c9a1d543328469123e0fc4359886906e60dd42f5864b110e1c4429e81a3895a18820a8c5eb01520a5415187a70a7209241be892d1416209c3f481b50b661f740a887bb055e068c4088279073e0e740bb816900b62c0c3b08765107a199c48f82750a96139c1368a91101d09e62f586d30daa21a441e872f0c46247c23484790afe15640ea81f482a302a412488270fba176450582c5125a17ac0e88151039e203c56f843f135211a423c86ef0bda1d3c3ad88690dba19544d98623073e0e743f2827902ee2b12124c5eb0d66193443486d70eaa188c1cf839d123e199413c817704910a8e14a80a9046209343dd837d125a209c3f481b503961f74407829d8a6615b427e85c104d90a563c88973050311f423d426d8da20ad4371424d8bd61acc32688690dae1d54311839f1472288448f8665049305a433083f10a7a11a436f4237802e066c525880c805b00b4080420f8eaa19920fac81d0e5e0bac2348920802f005c3fe41f38bfe0d341de416b87f225e200bc017100d05465058b2b1259005e0cd80a9088605ec51587e90bfe005c1b8837502a20d2c1a681f30daa19ec1d28961020201ac50c867302d61e243c2862b14362a5c3c141f3888602a440e8691125a118c23987850c5625e40e8879282a3005c1ba8371033605ec51587e90bfe110c05481e50d221b5433d8715074a05444b041e588c605f6315861682d711cc0b541298bfe05f416d85790252234200bc19b02f6110c054839f13ca1b4c36a86d70b5e16d416082c5058e21a440e86fb0cfa18944a5892d12c212ac00b8776834714c41098236833700743bc417d893e15ec30c415182a219cc0b5c0e1058e066a09fc7490cee0382083c3ed07e213c204fc09f10ba016206fc8bb132903262aa8aa4803b007440340c18b920bda058c2c106e220dc43487410a0e0a92041c371106e21a428282a4803b00743f940559556214a014c4191531007600e80850052032c22580830b7e16f402a40838a7221c2014c7cb003a0214014865f06e20b0440682e30a7221c4064878f0b7a112c0628b09086e10e423184890d6e0efc0da855d1185015617b81eb0c3900a600e80850896226200ec7fd0fe60074076865f005228c4406801586e20b8c00a4029803a197c0768a310052203201dc0530ea9005623886650eb21c640d987550dfa0dc42f5874f10d2188c3ad86dd106e249c0c08279007619842da8a6d1332005421140538e4a1bf454a8422805311c41b882c1033619943a7875b0eb220dc43486dd0d7a1c6447682a5030229cc41380b100a900763fe87f3010a00a400e865f010a014c1b881750ab611cc3e58249068e0d743f487b90bea0b244b6862b0b7e1e7c13f880905ba1b3c38b8763123212f4581808280a7197c00e80ed00a61f2c059c35f0f1d014e02982810fd10076042801d005310fc44c401d810a02cc32f8371003a05d42ad87ca803b197c042801d11321f2c07680290fd2014e2fa8371058207d435986d30e2621244918a2714e60e74058809f02fa068c36786970d861d844768055054900a61b8878f01be1a6441b802902d61ee2014c60509c2014c01480c10012041408381e503e604fa06fc37101da036401487b90a9220240e883b9132a1aec32687010dae016406f40298c0a138402980c1001207cc014420589b2158c27e403b860200ec18141f58bea0b041b888370d9621a4476832104ae1894043845713f105ae35986d3104e29cc04f816a836712ac58240df873a29cc14e829513c2037a0cdc09f0b19015602a80df040a27820c0c17d074601c425e40b3915a227c2f4800881070914201403b807610942d681f50c4619d413e83348077020c06f86710cea19bc19a80b304fa00541d3402983ca00ec0288029030204fa02cc09f1489015632486430c7a19d406f805900aa290c1bf85f30e91060642b83c50546260a0b5c6b30da6209c4ca839d016206f414e829510590216042880682471a9c00740b79096209a042c0850fe502d613382f6810b1e94091801d010a1f6c1b8880d05c61e3a042c0b5010a00743ed8371016e1b4c41b87cb092a1fa4164893910161e7c55740b7810a02d400e80b70fb60dc406289ef02d61fa40c087cb06b6261452d82fb0b96099a0c0c37103021efc081c5d7155d01e60d98349018a172c2e1841908360f4400483c100a20f94126833700f20cac134854b004e10f430340b5824600741c9819b06e20074091839303360b0405b841d01da0ddc36986d5106e207441e88ed054a21340fe89c910aa0ba41368103036a02d4107856d0f150dde3f883770f2d066e3f1819b0f110e4e00e84a507250f460d983490b96170c20c841b00120cc41e086e8872702dc0968123083a007407687db07261b4c36a8837103a23b415281fd016b0b041748827039202d21c9c80d06ef0e7425b839e82471e9405b8085003a048c1c987e906521f6c1bb87cb01960d7446e82fb10da2d021bbc37703030b2449c88370da606021c9c7cb01961162091c0b7010a197c09183710f1e05d431d820306ef25fc405412385820dc450281230f710d863f8878685c705d4171432d87d20f7205bc0b70fe5) (ReplayFast.packedGroup 6 0x18443af413d8242005400681b5072e007416a813305e61e041a282a30f2d04861cb801d001a0054090413385aa04f2090c37106d60d9c3f482d5036a0bdc1798097068e0d0c1a287810fc61f044b9879710ce11cc06c89610cf619f434686d70266096c1d24015872e107400b80150f9501c60bc866080d308940c08860802b17ac00681b5002a2104221817b08e217ac1b5837106e60dd43f482d5033a0bdc25e8097118e243c36a867b082e28344b0807116450056238800d036a0e5c20e8017003a19943a787550eb221a437e87190882102400a877114a6025c17380690fd20dac4d984710cca1d3c43485eb06d6188c25484410eb21c6420487550dfa1b2c4cc84290b6a0ed448c87c704f6150c376406988e219943ac871903661d5437e875b0d261b740da831b05aa0bdc179809706860d144cc876d0ed2105c0ba8747024204cc344825b066a0dcc1d0400d872e1074034800d101904961ad8a4d05e503860f1899080a70d0c1f5400d872e066c1cb841d024a11c42f580170f9605ec221819d097a0034038817c801b2b9c221847102f612f41ba837306e217ac029860b0eb61d5432a86af0dfa059c50c86610ce603844b080ff01460dbc2038403001a1544121825c80a71ee41b587e905aa0d0c17a82f3004607c40ee81ab02f6110c1ba837300a506ae1b38b0100121764583419d88e2160438a417d8c1620fc5064125872e05f40cd4049853e0a5c02440a7824a1fb41ff402d814e00b2029c4710bd6031c25e8053110e153401dc3b90076181a029c55300a626d20bec5eb108101a60348806827f0a641cd816d014627ca08fc9d908020fd4144884680d309240cd8069068e1fa4052c0b3011b11cc051836b027d01fe11b83e480d3066c0bd824900d2047c1b3837106d61fa457f811500fe028c23981310d1e1a3433e86fd0e2a029203fc2d50bfe0cc457f8459011a01fc52b81ab05e5047e151811e827f06043f8411f82f6110c0be87e90bea0e7c36986d50dae1b6c36588690df619f438c8257018e047c17e8901012e03ec2288321064616d41688245027e109208fc17b08860e7c36d8719018e1b5c33e85f50da621a431182570d9620dc03682c9121a0c74190827d033a036c08f81010d1200cc19a419d82f60e7c36986cb00da0b2448c8837063a06942fa88690642110c36d8719018e095c053809b0c7d01b603685fd0bf627ec125417d8bfe0b5422c809703be06740be41df915a0bcc01189510f1d06760bd85ff05320e8c0f281818db61c640bd839c8093225402485af06fd05f62c9878280db164c3c4406984920074034836706e20dac3f485ff05aa2bfc198806d025a1164046807f01aa1ec40f782f280db0b542ff833115fe01b4046807f0f62276c52b407f8eea008c0ef406d85aa24041bc82f880d3066c221824900d2118c239806d02fa025c03e837d03ca16e44b6407d82f6015c14f894480db066c124806908ca11bc2398463030201b42fa807d06562bf416486bf01ba036c4c386d3106e1b2c434831d0c46189413e87c7066a23fc192407d8bea0c6c302801d008e261c369886900fe01f40ce806113d20af203fc9e90c4615f431287c70c5601fc3df418183360924034809708c605f60be85c505e901b6231862b066d01a60bd8443061e0e04036806907260602036c6d70db619f438c806d02010e06221817b012e028c0f4837d053e0e8c36d871908110df63c1838d0f310cae0f488ad0eea0cac0118a46861f05ec18787e9130e110c2fa888d09561b4c36d883710d21c64311839d012e028c053837d03d322b417d82f503d21bc21bec90106fa17f42fd89fb049627b43c183e50c560fea125c789049618ac30d437d86fa0c7413e83810cc10e4e5358100861f0c3c1c9817b130e0e7622184bd0daa1b5c37d867d088604041e9842887270b54427438186fa0124453879886fb229c3d843798f6216ac3c4404994da2252006c00d00910dde1d2884302610cde30b85ff0f650cae1698658861f1c7436e898680a70f9c1f4805285bb0a642ea42b58bb225b213ac2750f0e0a8e23980a302f60e7c36a86d70db61bec33e8719014909d63cd812d069a04dc3f485f502f6110c315839f152e1b4c36d87c3106e1b2c434871905920de4486831d01b6188c0638321123209f408f82450d121a2c3a48409066909b63158549021a2a5c3e787870f860dc458787030dba0d82131c2890b0d092600b87ca8097254c008c0a30cf619f434686fb0dae04cc21483a5073e28e4510801107de0a64025410d8c5604342c942378ade186a102c7e9039f1764169886706220d1c22f82f3037b022c0c1c1a902a3008c004412b8bfe185430b8b3104c6159c09583e4814b110c21484bd07a60402039c5370409005e00b87f2809b17fc47e4017802e1ff2018c5eb02f62b24178865d14320294510829f00621b4c36a86d910e621a441e866515b611d42f6853d009a188425a807281ef19343aa846680d7075c38f809913c9005e00b819b015208dc409815106ce0dc41b5837506e61f743f485d905b601ac0da826d0f4e0c4c06c80f70f7607440de81cf101e2b7c21f89a908f2060c33d80fb02ee09245624183907a17b40fa40f78bb20b6c18980d9015200e401581830f2225cc23e80f70e5e19ea0c1c2db0692274c0c1873307c9))))) (q (q (q (ReplayFast.packedGroup 6 0x2132002c62d0a9214cc2b4882509fa13ec01383c707c2124c2068283135e16840028265042a07da000c00b001e18b420e8779089a000429985690bbe20945494001801e002c31680010f3e253a000c00b02fa000440441ab8c2a185c598855f0303120c1f240018a46080c1b8800b0c5a0ee426681810f7215c453b87e90bea0b2418e86c10d8a1a5c3918a410cce0c7c4b184ed076615dc13d853f037600020bec62d02fa1f6a0d2c5330ad228bc412800515e213f20d1c5711216186c24988f68303133414c81c70d4624d20a7c84d0d6620dc152820106e22ccc3128623053e053c39d404d892e0132007c80d001e1e920bac3e10505022638186fd0d7a1d54505892d123e233455982c5058e07540eb400f801e06040ba880b015202220c0c181001d06763ed8ae1101506662f586b70c1616cc3aa872509d9060600581810c6a1de43ed844d15c205fe3cf8903101505f62ec894e801f1e9400781758a5a175c00586350bc1048e2a9854d147d037632486f4801f003c091817501b9029e3c780a70f7105d600581458c6a1dca091c00f0246037640580dd0fb5048e00781230f96013c0058635145e14741698239024a1e3a091c00b0c6a048c3e5404b888a012a091c36b0fd20d9c2ec80ed0bd6219c2f180d9012210fc0918145068a1e3a0a2c2db06220a14197860103620ae2091c16d014605d442d400f801e002c0cd8778801f048c0074141889a177a091c5d702fa002a007c199030206743e887c30f9e148400785eb001612cc1cf8a390246216c0a2817f136605043b386c905fd06760c0800b0c6a1de4226894f0bce16fc28e82390fb606741ad8a9c833b17ac405878f10b6048e3a781230eb5066e2268ad083330dc43ed8181801617640bec635129e1de20bcc16913e9012e0b6847d009504763a7875b10d21b740a289b281eb0c7c0d2820a81df00dc1164089811209341188a0b125a0b140e48279073e28e451089d4811317ac00584b306e60dd4077847908d2022414f8a19157a192c2bf84d30e2205f405485eb02390226077846908f20dd41b985eb011203d40bb8a19157a192c269871102f205f60e481b90d2a1c7c5628417150d05e605485eb001612cc08ec2f10d6621a40d140f581de11a41ba80a90bd6002c25983a511b61b4c36a81c910d220743108a0b0e3e1c2c256408981de11e42bf861f011103be05485eb0c161cbc3ad86d50d7a28845058815125902261ba837306d602a416f85eb01de05dc55e866108d21054342860b0e9e1d6c22d86bd023a022450540ef874a236c36a81c903e903761b885eb001612cc06e8a39073e28840b4864b0e2203bc07a874f123e182c23c88870a7a188c3b387650d92199c29185f881eb12b41c840ef88d21054305874f106e0bfc07a80ef121d03762f586d30daa20dc4348391107a0bfc311860b01ba15fc23c84690e11051651c839f028a05fa007c6d30dae1a84007405385aa014a0bac68101f5013e0b68280808b0b6c02280530f0a0d1450a40458f261ef41a2804f01762402017c59f0b42157c2c34019808a074c0178019142d059e55b8a7e827b0ee426686970e4604f418f408f8bd6023a0a8c4e9133616cc2d8856106410236318808c827b258c12c84ec826f0d6c0f4406983d614dc56f80690036220209ac8cd0aaa1d54392896280d307ac29b8068824318c429a8569104a13ea086c6350bc503564668555038e1c9a052c5d90c6a253a047c47d1492216a046c569104a235a03ec2cb02661164047815080e318d42cc406996322b7a02bc5db130100560bb866080230d741ad82951025002e0058806801b1dd42ec8867120206f4188400b872e007420e801700161dbc00a87d3001a004402b879b04ea09b202bc397003a107400b800d001600543e980110ede110c0bd80570f0e01a409b834d038a06dc4c387e90da61b5c36d85f50d9621a433e87190c46095c0638a1f0886026c1b7863f0ce20c8419182c904f601c2034c00b072e107400b80150fa600743b7800d0022015c086878680af04b4051847303020d82008c76f06e21f0c2ec801112da1e6a008c36b0f8a0dd41b98371088605ec034834d06961e1c3d780a308e6004414c837700ae03ec0438b2280d301a40e385490f9d01a61b587c50bfe229c3d7404981b618fa005c00d036a012417982fb05b20b5c3da8397003a005409e87e900161de4046800d036a203402482f30b7e25b43c14049802a04f43f48397003a1de4052880c801704f43f48121002a00340b3817b0886023409a800b130e1b5c36d867d0e3200b406380b3130e1b4c43482570dae1a8436588370bea1e5c3f1804906b60b24486831d0f820c8406d822304521a1a005c13d02ce04d43f4808d024200340da82f305f60b6416b8b2d0f6a05ec221809700fa00540068397003a10740cc80d5163a002c23189ed00d21fac36341358242005400681b5072e007420e877514a6025c4c3818108c62c7409a819882cf04f43f48121002a00340da8397003a10743c081670ee20b240bc835d06be1db43b481990532071c0ba8b1d10721df430888750efd05e616485f505e60bec16c82d70fda00243b4800b0fe21b4c41b86cb10d20c04486832104ae1ab20b3c397003a00543c0813d001a06d420e82d30eea1764467835f0eda06640e38b1d0efa) (ReplayFast.packedGroup 6 0x11a060c299053e091a023c22f072e007431a817e805301e4042877900e21f2c1178397003a066c26680c1023a1eb43ce8635091e011c0dc881f0c2e15bc2b8855f07ca0d8c0628028837318d42dc8a82827f04fc2098276808f123c02385ff126e207c4ca854b0ade157c35c83e51052106457484ee823b0e5c266822f003a066c0e58521037218d429081cb099a05f43f1811d091e1fa413b85f5082604fa08ec7e3091e17fc08e41b986e20ca43f185ff0c6a123c08ec81f04ee04362b7855f08320f92060c22f072e00740cd80c080f302143bc87cb00f2033e117839703a501e603c8808818317640864079810a1de403887cb045e0e5c00e819b00f218d456a8acb0f5603043f04079810a1f2c3d284cd0bd606e42908ae103961de4038822f072e007431a8acb010a066c3d881db04ee104c0c187e9082608bc0e585eb072e0074259811d019e01e43c441db8bd6118c248860b04661e2208ec32906ce072c20983d1019e1e2203cc11d00f107662de85b90a9d053e117814180021ff2060c5eb06e208bc42681410d661d6c3b388371566053c060419b889a2b4c00e41038c6a21ea067c5250bd608bc055872b0eb616dc2758b110bde2acc2a98920817302f40678008816b1d9c3b086dd107a2a7c5398b36814b154c2298886810b1de4042807108960e5c052801d0206217a052c44b0196066c0db85bf0b7a02d2038c0710ff902160388779014a0e5c0ec844b017202120ecc3970f46145c40185d103a72c7c00e400f8892003a052c21f00e20e5c3bc8085814a021448989b1156106f61f88a5e8373148455141b78c6a2a0a038c00100e20afc48940718002169c2d185cf0a5e244c296807111ce28bc21f87790a2e1e94403880d084211c451d88090eaa135c37e85130846162428040f5859220dc3658869063a2464311827d0a8603d42c1869b0e7906ce038891281d3176c07441ab86ce0dac10241a582c62c7207ac2c90bea03d418e41a3869a0d2c3c24183845e076a0c0c51f0a29059e292836c800f176c00341518c56129a058c22f0161020e1178082828308bc56c413f845e08d209ec22f0c75006e0f6801a82530d34094400d85a6003209dc523060904d616d8904824317fc2bc40f18c6e2c92060c22f0d31027e2ff87f4811b0b5c42c401986a22b5a005c3470615000600580190c6a21d440580190002002c20e85030c6a027c0468569024207b441280c0813f027c0058001163e1de409a880d088a0b041b880a90bd626a4413873f0d661aec078883710d202c4041866b054a188c20f850907ad04d6000800b0c6a037e54b87da818305d41e3409f8016000400c87cb0c6a09fa044c62d04fd016629b81eb14fe059c060893a8033202400580590c5a000400c8539152e027c1dc8089088a02a426286c10fb60dc4160882706021aec35c880b0f3e07ec38088290a3210a426585c108c6184c2a5857109de07443dc408980160224000409f80160164000862d152e2c7c00c84cd0a3e0ee43bc84450152131436087db06e20b0439f80df0602027c0ea81c1041219044c9817900662682044c62d10161e7c3bc85310281006602c8019001618b4000807d951e202a00cc05901121f2c005800112da16e405985bf0cb20ee428f84450c5a2a5c26687db0f720dc403e87e90bea0b2409e86c10cf60c0c180820704121e3c0b680a300320404019899281670d7c0ec40599012203405981350112000410f8445135211a426680a90276147c1dc8058827723340e889d6816702cc09ac0010a72002c31a811b8f3e1782059c0b3023616fc3e58089000204ec027813501c31ee4070878e82770dc419488e9026a1ec208dc00b0c6a20cc00040b38002002c31a8a968113002c0008b1f0ef10166044862900b21ae432688290eaa258c58888a309d900560b4801480db0b04505400581660012000c0010f49011e2ff834b14ee06dc2b381810c2d003e2ec87d680030004005800f00da02a401b84450c5a03e420e82e5000a046c3f482c31342058c076860502da011c3c9411b8bfe01340d58793069624dc5664047892e011a036c00b001e10740368005083a02ce31681a480db0004005800f00da1f3c005862d01661fa41b585f50c0a04fc09d87af0f0e046c0d1413f86d617d41dc8525006e111400584b30532071c2ea869d0d3e1a9435086fb0e4619ac36b8a2309e20f6c1cd82cf06de155c0bb86f70815046e1dc8525006e11141cb812d0146254c1b186790cf619fc12986cb0df61c8c3318427023605441ed85b5065a14fc18f40b38772149422285ff009a1e1c05189530cf61bec391842911aa266a036c62d03721fa41b5806d016604fc0d585fb0bfa27ec53c83e4816718b40d980b30f1e125c0cf81d880db03b4316806d0fbe17641698add027e06ac4808775106a060c4f3413f86be0d743c987bd02da04fa036c03701da14941dc81d3037a01b42ec82d312021dd456e89e7036a07ec0d4822b0f2a1a7c2668a60837b0ee4222862d0146254c0de867b0ae21bec4b4861a83a70d7c1ae878f037b0ee429284450146254c33d86fb0e4620bc4ad41b98bfe01f61a381aa800f0b4c003845900fa14444f341b7892615ec30d41b386e205b405189530cf219ec33e88370df61c8c36b831d144608841cd41b1928604e20bec9c90e72)) (q (ReplayFast.packedGroup 6 0x268a006c3710002023c1b3800109be1f343d3804b001a0d143c8406f8022051402b406b95921a5404c8884805b05b40508acd134204040e4802c80b7244c0a040578a5e0502028c371018a261a01cc16d01420e1a008c011101900d6266813e802b111c0bd80370d7619344a386d702b603fc510809916450046404801500a2004400e803900b6129402b803480b7016c0e884a50f4a1ee4052878f0922112431a8539055e177c2de8435004a0f241f985730b41016e25280b5096617ac20e87db0582265406386b70d661ae440580b11052147c083809a8073005402880ab003a03240da81d10072015e0e081d503a217ac1178807130e2aec36a84a9107a247c5858ab300d500e600e836b0fd20b6c1b9837506ce040c2ec822f0f4a201c3dc805702f60c44189880b03f60364266851f007200ac07f89a30cf219f402d872d0e2e01c403740c9803a032401ac5eb0069032600e836b0fd20b6c1b9837506ce040c2ec85eb0f4a201c0bd8ac70626015c36a867b01b2202c50680ff099a147c019809d00b502ae06a8010814b07040ea81d102da02841cf86d5103a20f4175891f156617bc16381d6802b0144008801d002a20240e580c90a4a00dc05280aa8193031c0ce4015802a2022016c67d0e3e1b5c0b2401580a200540e585eb003a00b401ac807130e2b1c36a402d803a00dc0e58103159a1494403817b12ea0a7c1b98375039608bc07b8030802b00440288035018e00740e580b50a4a17ac3ab802d089212cc20e87b90f1e202c00a809b092218d42668307030609dc2a687e90b8610642408349026a114c2588149061102d60b680a111b20e7a01ac01d08920dac3f480c706ce14942f58757039600d43dc878f101612441e884cd04ed00d60e5880b006a0052028c0511019024e14c897480a320240498051002202d43d287cb003a033c064817b100d03861b883290f120b5406ec345130903263ed878f0192034409b87b8819f1f6c403837105c502d62248b130f49024e0288011016a202c3e5839705a61e9407480570126084c0af89850a360d1455a40b581aa02d43e5851f099a0b4c3d280e10f1e02740688ace816b1f2c00e810302da147c26685d10bb217ac1698807154e2bd43d2874f0eb614e439687fb05c607ec038c61f0a190146028801d002201c429280371016031c08180ab039a06ec29787db016a201a055c52f0fb602ac4034071802201c43e5878f05a626141a2835b0fd21ee41b581ae80e301c400e40c78892284a046c5d905a6219c18a836703f60e7c418822a80e317643e581b7006e040c40380dd018d01460088071003a00dc2f585210a06087c08e87cb04721f6c3c780a502ce03441ad808d036a1d6c52a89a50c1200243f4854b00a21d2c4b740a5806e17ac3ed83711266059c067869d0e561d6c3b3816902ee0e4453d8ab30c162c0c052411d823a06ec0e6816d0ba21f6c1b8816704062a941cf875b0aa6153436985ef106e1bbc18082cd0c8104760b680370fb6033e1b8893310620e7a063c16d0bd62ae44d180ff053e19ec41e80c70c1101c600e8011019e1484281821f01aa0474290801d020600dc0da8503043e1f2c0388238819f03542908503043e033c08ec7cb04721e3c169835b1309033e0678103888e201a067c0cf0f96201c06ec0d907fa0b8a06ac5d9036d033e01b852102da25d407f8ab9053e19ec391883d14f6031e55985ef0aa62af2008c14f0021005629281cb0bd61adc0cc8665058a0b1c1dd874f0eb618f432088690dba2c0c51080151559026e2da85650d6e153422a8480805b14941db85530e19004600e808500221f243e987cd09be0002008c011010a0074076802d0b9e113c576402d8022021400e8001100a20043ff844702f600b43ec837105c61e3406487b703c60d6c51b402d8a720074000802d0f6e078c01c8a4f005601c43c6402d85a617640008555119a1d3c3ad87550e5a1b7432a87fb0e4a0e7c0fd821306ce200c43384cd0a3e0da406c84e9079e03fa008c085003a05042d285a700221f243e787d30f361f3401b844507721494238817b13fa223c38186ff0dfa101c32a88290e2e056c016875309d2031c04d8ae48023004421d87fe8023174c2e885a70b4a173c00e8011102e1eb440c87e3102614b41698037088a0ee42928a03145e1e5c0a881250fd21f041a28299141e208a008c5d3003a0044047c4df0fb900462d380110f521e9c22283b908e22842008c01109be203a008c0cf04a617442d385a50b46173c01b84450772149404780d50e061bfc37e8a0f0cc620a43aa8297053e0f5c3a984e9079619a40da854d0dc20dd43ba8adb002103562d384270846025c23886451201033e2d183b90a4a035421087ba816b0dc40bd8ab915762a9406d84a901b902ae1b8817b0bd602d455d8aa512ea188c2548122813b15544a44085828206cc2974071803a05b43ba8a530686025c3f481b10201009e0138008806b14941b98375015611b423f875b156628d42f78887006a05c44ba4029891e18b4038401d810a1de400e802880f302743ad4071820616e44bc401d872e2b4c00e819b15a100a60388397010a1de40cd87cb045e007403c8029008e205a014c0850ef21f2c0678028808f18b424781d90fad00a604287790f9600a402340c5913a2652023c3970336) (q (ReplayFast.packedGroup 6 0x18ac00bcb310c2a185c2af848707c9001e02880ed00ae0b541a385d9039e1dd4480838f13ce008c4bd81a90ff207e4003812b11ce18b42274015801a00741b3836b06e21fa4016801500361f6c1cb8ad300021f2c00b85370bfe03b42ec82db00961c1c52888e70626014c4b9804f087e1e3c06c809104a6028407d83390cf6093c40e8073036a0bc200bc7d9002e18b4561404d8bfe013411785d10fa218ac0b54015803a00341b587e906e200543ed40658bce10bc2dd84fa802b00b400d8ad3009a17fc2ec82db0c5606244bc8499090e10ac00a83e480a718b4224881f0bbe15d42b184f310c60f92026c001072e1e8c3e480170c5a0134085878d0f6e05b40508a1a805b0dc4016862b01bd011e2248046809f17fc16d831301220ccc1a587b8808b18b44b3402d86e20dac1b3801b008a03b40278051005a012c3ed402d80a6111c3d2802d0f1d012e2ec81290095014e3dc8807069618b4247833680a32b4c0a0404f8bfe1ebc00588a6808b006c5698001008900463cd87cf0a4a00dc008404b85b617fc24e834d0242186419880910a8e0ae418c404584a61ff440487a50f9620bc292803705322cd4008878f02f621e4316880680370dc40d587da802b180439b401383a20272008c1c7012500364068011003a0034034801500361fa4022836b01da201c4c380130da61f2c41b87db0f420162022c36b01da17641068031100e261c02587ca8037011429b8103100e05ec02787cb04fe07ac00d899d012e29f42a58591047a00ac080867b0cfa20f436b860f130e11dc070404f894a004e0bd852f0bd6261c3ed86d30daa0b040288aa5027a21a441e89e50026068431180990c8214f456d401b8a6e07ac16a82f70866006c05f84db0011011629b85eb01da176416d8a51041a14ac489805302f601141cf8abb05c6202c3c786d30daa0f0c434883d00122c0c3118665083602f4093809501ce15fc23a806300ca097a022c0ed041a294416d8367008a170426c89bb009d014e076853711ce10fc2ec820d14a20b6c01887cd008a17042e384d91376013c1b3838f0552018c0298791078602e40048127012a0c3453f808109ea166a029c16d014202d41cf81b5011d013e16d8313062202441998339057209840f3856d11c6126c2cd807b082101164948009083617343008603077e0f942b584fa806307ac52980d315f10056034800d0022007401880150fd201143d2804f00f1012e038806e808b040c0224015802a012c027c5d70a52135c4488513043216243c5404b894a1e940298103094a1e94403852f009d005602580150f49012e16d85d90a52135c44885130b12161446f83bf0c06218a00ac10300960054029404b809605ec081808d018a02c2046c0b1025a02aa025c7cd0096040c04d816d01560312018c069001a17ac008801d087e00c43f4836b008a14bc3d280790bae14a426b8513043215f43c586230a9623c203cc36b100e261c035c6d3106e1f6c516880a808b1e942ec836b0bd6011429484d70a2615f4052806b045e188c3b386dd0d7a28e41cf88491246162c0bc406b86d6201c0bd89870da61b5c36588690cfa1a843e586230c4e1e3c16985a90956049401b89190f72089c11f824504820302022c36b00a6201c0bd89870dae19f440587cb02b6148c01b80971572294c06c81b5011900c6018804500d606743d2406b8062011403587a4808b175c29484d70a26086414684fd09fe10b4170804480d700c440384a50a5e10fc027c7db0f96202c291817b130e2aec36986d50db620dc396883d0e3217e4064804f014d01162a285cd0c060efa018c5eb0bb2011411780310f4a014c29484d70a2615f431187670dba1af451c839f00d605e2029c22f0bd6201c4c3880b0da61b54434881d107a188c035857f15b500c621f80158f4a014c3c7880706e60dd411782fd002a00c40da81c3053a1ee2029c12d00a62a9c03c87a480a71e9c016c037005901162ec80450a52135c289857d00a60294058c0b10f1d02962f5816d073e1b4c36a8869107a188c469880680a710fc1b380cf016210fc3c3878300a6219c0528784819f04b43d287cb00a6219c3dc80a581b20292022c0b1008a10fc4b9878f018b0e7c36986d50dae1b6c41e867d0d421c6406480c50f4d03262f5891310d2188c4d984770c1e12f4405853d1606100a062c7cd006e014c59f8226808b0114058c7cb01370b6c06e404586ce10fc27180ab0f0e1e0c0228299013502ae4b98367016202aa04dc09b01b2219c3e540b1954e1e943e5875b006e271443340ab8f9a1e9c433805301b21eec052c299013725cc01b89a280e305b40508a2880df0b0c1b5822f0bd61b4c36a86cb10d2207441e83211366212448f88cb0296115c04c81bc80d30034008844915a1013e1b88299124e1b4c41b86d70d421b5441e89390afe09bc166890907e2114c3778523045100361cb806f001a08bc00b400d80de004400e800d00e21f240768537009e113c034408f8dae08f433e80d680e300042e9808f0002174429584df1021013e076844f11cd00360378011003a00343f4836b0ffa17ac4208806801b00343fe85eb0002174c02788410fb9013e2f5804f1082012e3e68791068a277c3ba88ab14b100361b38371001a1f243ff87a30fb200dc433817b088e014c06c87b70532) (ReplayFast.packedGroup 6 0x74445e41518b3e16842a2808882070ebc1d580d506c9031e22280c681cf039c08183e4829f18bc2f1414d8bb2262a0a5c95f0f2d052606d80ff075d016e159825104d2017c03082870756016c1d441478c6e02920a2c1c702ba2594046414381b6020a04ac09511c90436245831680eb09c4135807511c1018e085810d00c505061018037011a00ec48381c5052629a209fc355103504b609689c8827b26fc4498125021904e610182c9011a222c18041378b7216fc19d80790756054c4924083867a020c1d5810d070904d61a880d5071504ce1a889de826316e4097c92f01a504b6445808c82570c743f441178bf617f44fd83bf0b8214cc27d40bd817a0e2a065c0cb0896007c1338a5281d303bc07481168253118c495408d8a460232033c1bf00cd011e2e9804680d7174c03541278966065a092c4b3089d048e2598410824312cc257411d8966128208cc4c7100d045e2618806821f1324403410d832a201a085c187100d041e24288068207120c40340ff8326201a07dc4bf100d03de260880681eb103c40340ef881a201a074c48d100d039e249880681c3124440340df891e201a06ec44d100d036e31c880681af112440340d5831e201a069c0010fe502e619e80b88017072c00540cf907a1bec23e8996819b0d444c240c98aaa0a9a063c47d164d03160008398818710cc17b402386a60bcc45080230bed02f605e80c1830a249205fc633135902f61c583ab07122a8205cc08300ae06144aa40b586b21274059c19f11e502c623e80af01560bbc35d864d15f502ae2d785b5131d02262818088814f140c13140a593fe202a003c503000d00be281802e813b0afc405409b8a0605d204cc21710150256108880a8127140c10e40918a5a202a047c8751015023601b89dc81130a3c2c3408786ae21fa042c4711195020e1d883ad05620e12034c33f00f20634079838500d101e61d683b100e70aec1c240718a660ab2037c44b0bcd01ae2fa88888023004417d406985560eaa033c4d103fa09040d3405b8c72065a02cc5c50186299202bc3b1075606441c240538bea0c8448c8117023227aa025c04b009e1ff2028c1ff0ef5013e31b844b10762b2c2f385bd0a66007c06587db089618dc56a880b0c6e112c2f3853310121f2c0be87a4803f2c2421c8003003d01360ae85551181012e1cb87fd04e6112c54d404986ae229a023c5f50e61011626683b90a4a1a8c499403b8a4603ba01cc8fb0d7220a43278525039613342878933079e13b2018c86d0011007e00f8030806b070c1608203138e0ba2019c5550075001e16985d9000e279a018c155021d00b60a1814c8053232c4258848803b095418f401b85820b0c3ea4007800e086a00ac4730261003e32984fc801b16cc27740078bb20b4c4f38061051625ec4334005954e02844eb4001800e00140008015001a0074569801b001e040c01687e90c5600a454b87cb0bea201c3ed880b02f6261c09e86d30dae081c104883710d2020c33e86cd121a188c31288b70afe1424201899300660f62016c5ff056a18ac014897903e6118c24c84870f9625cc081839f0db61c6440387db10160f9425c84bd027a14ec1048402801f006c002800f0019006e0038001043e0054006801d003600c43f482b50bea040c56987cb058600b4096880702f6261c36986d7106e1b2c434867d06421f6c12b8625116e115c09e80f5121a081c02440318c562a5c0f9802d8fb61f2c01c878e80370014023800c800f00340008005002a0074076800700b207ac0fd8133005a1fa400d87db063a20dc3698a06803717645408030800f00740068001000a001c0818015113218ac54b896d057e16fc2dc865900361fa440385f50a5e20243ed880b0f720b2428f89870da61b5c41b86cb10d21b3418e890d12322c0c3128623040e036c12284a90a12100c06683d480370d1c22c84310c2d00460698008800f02240234005810a0004006801d01da113c44c4001802a003400e8001000e1fa43d28011000a040c00d40298c5614cc2eb897f0a4e137421783bf0bfa25e200dc03715a617d43e58807058605ec4c38ab90da61b5c36588690cfa0c84312825702b622dc22b8087014218fc0a381fd0279004600281030a6618ac2b48549145e0d7c01b89730a5e17d41cf86d30dae1b6c36588690cfa1c6431187db020215f416485970642201c3c78405025e12f2002c005001f112401440078f4a001c026800f020600dc31581f312e60e7c36b867d02021f2c050878e801f17fc316848f12f1001e1a3854880030054006801d000e1fa43d2800f000200440bd89730f9a1bcc57987ba80231f2c51386d5103a00d440440018966003c56980010bea001c0088449091e031c00d40358396248a00dc8090f96202c0e585250069004630280ed0f92200403881cb13720694033400f8036003c3d280110c5612741af819f10ed004601b89730c5600441ae89f7114e12642438a84805b0d7c51b4011901200443dc400f803600b400787a5018e1e3c0358138805b112405985c310f9006e0768085089e25fc02d4011853225ac2ea400b81422622003c007003600b431581f312e6002c3d2862b03e617fc00b803706960e7c4e586d7016a1a843c982dd0345002e2ff80170022002a016c5ff0c5a112440f810d0089006e00385ff068e)))) (q (q (ReplayFast.packedGroup 6 0x37415b853900660bf400f83af021202544888080803f000c31b8a9b01ba0adc29c803305fa0a3c040811a8007018c019800301a6008400f87e9008a2024406804b0f9600ec0ba83b10316010a025c00700960292022c809003e1fa401080d3000600cc02287cb000e0294406804b8aaa0dec48e804a808b007c3f4802101a6000c019880d00760504021c37b009602143ad87550d7a1bf4426895f0f0500ee1648054803f00840698003006601a405c801f0ffa00ec020c07500e6015a01dc33b0f960b044de803b02ee205a01dc03b0f5a1e0c2208555016100ee160884d0d761c0402a814a803f034c05c802100660bf441d844b00de02942de851d0196007c3e58097058226f417786b91052202426684eb0aaa2032010c0d300660084027836706f61fa41a080748043202406987fd013a000c019803b0f961e940e5813b0072011406c8097004100ee3d287fd1462001c0e3809d161a1ca4380803b0b8a0164450878f012e257201dc1c7161a1ca4380872b0d5e1c8436583531256185459884630a96157c0c0895907ca16d404b810d08b21e3c3f480ad00ce0dec02180528007034c06e803305fa03fc2f38091007605241d88367009e000c07a89cd0232043c034834108ba0f8c251808907e9000e06e85e70076052407f805b00660bf402880eb0006010404540338066031406e80d31536179c01d8149010626fc3ed40838066037406280d301fe2a6c2f3803b0292016c07a8119021e1174258405b80ba057c028403b81fe24942ca8161023100ce06981470066034c3ed814d0f4900ce01d87e900021fcc31b805b0066027c1a0816712f900ce00087f30c6e016c043803b0fd202e40198383010500ce01987de810718dc17680e5124a0ebc0828892806700cc3f14075875a030402b403b80c600ec02dc5d90fb500ee18d803b0f96021c041852300b6203400085fb0bfa1fcc40487db07ca13341dc80bd00ea047a043c83b0ff9020e291805b101a00043f9804910121f6c26683b9017a01d60a98359015e1e3a02dc5f1164100ee41d87fd00021fcc00388090fb600cc05e8353101900c60be8808805714cc29c87a8804302bc01588f90f1d0046049823a801305441d740078062034c04c81a3167205fc01880d30132068c03a87ed00221ff404b80070ed2008400482d9007606d44ae86ff10522c340a340218062034c04c81a30fda2cbc010866d00b501d603180d30106026400887fd0062025c00380870076171405d89590dfe051c0ba81991052258c1d5854b00e902ee23184710c2e2032043c1b50106004403187fd0772034c00384430062025c0a38b0d0e521c044ac8b2908c605ec406408381a6020c2df81951011020e003801100c61ff422180ed01a602640d18031012e04bc05d816f1066051c0ba81990f520eac09e87df01061fa44b8889b0cfe06d4327808c81071ea43ef8037059205d408083ab0cf20d9c4f84063800209ca018c0f701a500460088b2f030a034c04c80308023018c06980990021018e00082d70fe600ee04c82f2800f034c04c80c50076178c2df82f302d206d43cf800705fa14bc0c48175010605e43f4877902721e9201dc0d3013200ec2df82f302d206d43cf80d70ffa0374003817f0ef205c43d2403b818a1784031880d018a034c04380e7007503de04c81a305f60bd459786f080c714742f580c501ae1ff421f80d3013205fc0ba81990216036c03180f7051e16742a5878f077211f43064007818a034c0cc80ff0fb6034c04c89010342001a0bfc0010fe605fc404418981fe065a0bfc17f032a17240cf40878bf6021a01dc193125606240c788f4800f02640d180c505a617640cd80070076279a08fc11f0f7105e60bc87b88207094c081414382861ee2041c0830f7104fe09f87b880b7016c3dc407580ea1ee205cc0b90f71008e129802283471fbc3dc4087810e1ee2024c0490f71068632d87b8833f21443dc419d95d61ee20cdca330f71066653387b8832f29743dc4195916a1ee20b9c1730f71064e4a687b8831f159c3dc41898af61ee20c3c25306c906160ee87b882d3078c3dc414186aa1ee204cc34f0f7100ee04c8062805b080c01b808d028200ec48381c505fe0a6c1498641005a191a089c5f108fa10a438186fd0d7a1d544db811309ca2292089c6fd0eaa1be40e081d5045e17c416188a50e8215342a98168822300dc531408b8222022c089418395420eba08fc57b06ae18cc159811f02e5018602f8061024d054e161815282ff07c43dc417b93ee1ee20bcc36706f60eac19e87e882ef11c435b40818b3e0fdc03dc1230102017c03d809391de024a008c86d0021007610185d30bea0b241bd82a102721b0436281b50d2e193c4e8803b003a1ee20bac2b30f7105c601b8044817f126405f416d867a1ee20b0c05d030a058402841678b1e015a019c5eb088211c40e3803281b7036c0b3404790d2011a0b5c7f71002205c3c98633016905a620b8415104103f63fe80fd06b21fca07ec7f30167127431780b280d70b241bd85f5064203f4035416781aa0ec2085c0db075a0eac085892481a30d9c09b402781a204cc4c28a37035a009c387416586a62c3c37f8829161a258c0da854b12ed008e169802282b7035c2f140df81be153a0aac569125e14cc2dd809b001d004e28f801282a7) (ReplayFast.packedGroup 6 0x1600087f30c6e001401a80050056005400687cb101200243c78aa7014202dc3ed400980021fcc31b85e7001a000c09287a500021fcc31b85e10b76026c00182b71252020403d800901e6063401f8910800b00dc00a800d00021fcc31b8003101214cc3af85e70b7e0494002800f08ee1e3c06687cb14c61f6a007c005001a000c00087f30c6e14cc2f381250ebe16fc2dd8015001e1f2c00c81b5002d006606184fe802f1f6c00b8203011a1a7441b893901a204aa00bc9090eb61f6c353808c801f00cc0e1878f0d6e01a400d400580021fcc31b875f0b7600540068007033e1f2c0da800500321e3a006c0010fe618dc00687fd01ae179c299880900021fcc00687fd0c6e056c06b85e70a66003c0708463153617640a38015002e001c3e587a50f1e028401c87da802f17ac02687a4801f16f44cf802507920f7c07780e902b2043a006c0150bd600043f986370046003c00b800d0f9628bc0a3851f018e1f6c0a287a500421e3a006c555077202a40e8800d134e16d42d8882b155100360e885550e061bfc35e8829001a2aa200bc00f077200043f98445002a001c0ba80170f96050c05487e902261e3a007c023083a00043f98637001e20243af85bb0339003e404801d00021fcc31b808f0a46003c01787ca801f007400087f30c6e023c291802d0f4a00043f9807105ca02a431b808f0ebe16ec04d8023083a003c2ae85b90b7a179c00a85eb0c0a00f200ec0010fe618dc01185e7083a00542f58605003a0b94054802d10121d7c038808f0b7616f42dc809b001e157401d803d856e00f43c483e500d2035408387e90036040c004884906ce03ec359865708c100f600087f3056e0b9431b8023002a1814001806d0d6620dc3c780690256040c0fd89cd15dd00ee3ed81110f4900b60118809002a11f40548445083a17ac00087f30c6e1d7c04785bb0136003c2a588a50156179200ec7cb003a028c016401d80021fcc31b80230f9617842df85bb028e28bc20e87db007620243c7809b001e01a41a887e905e613e400e403b80021fcc31b803b0f261ea4010c0d5004100ee13f878306a204cc0f082f2805b00043f98637004600b401ac809005f09fc3d2402d802a11f400087f30c6e17842dd8a2f028e111420e85eb1012026c007854b131e033c20b86c10cf61a7c01687da804714cc40480910a721474222801500021fcc1dc802301f202a40178175002e050c3c181130fd100be05484cd077207442aa88bd0b6a22e2011c0910a72147400a85eb00021fcc31b87cb000e031c3d281450fb604d43c7401f8002051c3f9401780021fcc0ba814101b5005640680010fe618dc00b85e701222a6c00f84e3002a000c3bc814f112616fc2de85b901be01243fe8035005e1e9200bc01f002a000c21f80d70ffa008c00b880d0ef2028c3d2809d077200043f98637131a25b402485bf006a2c3439587290d7a1c04071842902521f2a01ac1b503a222a43e5401780021fcc00a80d70ffa007c00180350ef2087c27180f9002e1f2a01ac01f002a035c3fe8003006a2032017c1710fb5008e00a80d70ffa00bc40680010fe6005400f8023000600d63bc809d01f21f2c3ed8007038e05c2011c21f09c6000c2ec80350ef203e43e58023000d00d631b80030f021e5c07c81350f9500be40687a5002a00043f982b70f1e0d6406d402186a203c200fc01500021fcc31b8147101214cc2f380d702aa203200ac015003e203440480010fe6051c31b8154803f203400087f30c6e005400f85e70a66202200fc0150042007c00087f30c6e02d420e8003005e05cc01d8569138224fc3be85fd125600d201dc7f30c36184c1a981310ef21f2c019816a805f0054010801f00021fcc20e80030932121c21789c1005e24bc3be816b07ca17ec31b80490c2a0d4c01ac7cb0067070c341402f8b76177427d8808803f00043f986370f5200ac3af811712f215a40324015802a007c40687fd0f4a008600087f3028e18dc0018539056e263454b88f3017e01ec0048061005d007e00a80010fe6107431b8003024a2a6c3d24015800600543bc4017800e000c2ec80231019005600087f3002a1f2c00b880d06a6007c059878e803f1f2c00381c700021fcc0a3863700061ff4092817111261f6a00bc0010fe600540a387cb0c6e20341a981650ffa005c2e285b90bf617f445085e3086201fa00ac0010029006600087f30c6e01a409f87e90fb60dec096401581f2072c40680fd0d061e3a001c0d3000614cc31b806f028e055440680150522000c2998637028e01c42f380dd0bc216ec04d801f00de003c2ae854b033a16e42de81550ffa17ac23886070e9e1b2c43487db0f4a0f9429180350f96006408e806b0fd20cec0204015800614cc31b85e10b7601bc0a3809b001e15742dc85bd0bce03740aa8071002a048c02f805d0322060c090839500f201a4193811d08c20f9200ac0030a6618dc0a380710bce03742f085bb013601bc007855d033a16e42df81550ffa00242cf8163031615f404480a707561e3c00a87cb026e1fa44068aa70fb6011c3a7401585ca02bc0c38339022a00543288759154e203200fc2b700f600242cf8aa102122442001c03305fa000c29c80010fe618dc54d82b7003e01f406e818315420adc0088009007a048c1f0808907ed007e00186371536)) (q (ReplayFast.packedGroup 3 0xc00483ab02ae049c03b805f0a720042004c0010fe6007c00a8005099a003400387cb002605d431b84e3027e05043ed83b1075605e4079828f00621e9429c8080800f00043f980090ffa001c231800f06a2009a007c015001a001c23b878e800f005400280070aaa00043f98637003e133428f800d0bd6181c3a787550eb21cb4392871902ba13a4007816302de005c15b87a4802f0ec41a8878e801f00043f98637000a007c266851f0ba2003422384bd0f4a0f3429c82b7152e142c0404009803e0054002800d0bd611c400487cb0192001a004c4710152256437e820e800b00043f9814700021fcc00280711011) (q (ReplayFast.packedGroup 2 0x1de400a80010fe60034002801f099a001c3e58013001605b43f4800908ee0284014400980121e3a005c00900021fcc00f8015000a133400680070f96004c0ba8637088e0ec40b1800f006e002c3c7400f80021fcc31b800f152e1e92007c7a500021fcc00f8015000a133400680070f96004c0ba86370762) (ReplayFast.packedGroup 0 0x6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1717823 : (runProg 6 (evenMask 217) (s1717823,get4 s1717823 0) p1717823).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  intro h28 h30 h43 h56 h58 h60 h63 h64 h92 h100 h107 h120 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3923 u43 43) u107 107)
  have u67 := (R (R Z3924 u43 43) u107 107)
  have u33 := (R (R Z4087 u43 43) u107 107)
  have u97 := (R (R Z4088 u43 43) u107 107)
  have u36 := (R (R (R Z4106 u43 43) u100 100) u107 107)
  have u39 := (R (R Z4116 u43 43) u107 107)
  have u103 := (R (R Z4117 u43 43) u107 107)
  have u124 := (R (R (R Z4144 u43 43) u60 60) u107 107)
  have u99 := (R (R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103) u107 107)
  have good : Claims4 f s1717823 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4134,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z922,(R u101 Z1940 101),(R u121 Z3149 121)⟩,⟨(R u71 Z370 71),(R u71 Z1163 71),Z2351,Z3437⟩,⟨(R Z572 u28 28),(R Z1363 u28 28),(R Z2593 u122 122),Z3713⟩,⟨Z785,(R u63 Z1572 63),(R u63 Z2824 63),Z3958⟩⟩,⟨⟨(R u65 Z66 65),Z971,Z2126,(R (R u63 Z3232 63) u64 64)⟩,⟨Z452,(R Z1205 u56 56),Z2378,Z3510⟩,⟨(R Z625 u5 5),(R Z1470 u30 30),Z2651,Z3775⟩,⟨(R u1 Z814 1),(R (R Z1630 u30 30) u64 64),(R u120 Z2911 120),Z3984⟩⟩,⟨⟨(R (R Z190 u67 67) u100 100),Z1028,(R u36 Z2234 36),Z3322⟩,⟨Z477,(R u57 Z1239 57),Z2479,Z3574⟩,⟨(R u7 Z710 7),Z1530,(R u37 Z2712 37),Z3833⟩,⟨Z873,Z1756,(R u121 Z2939 121),Z4015⟩⟩,⟨⟨(R u71 Z330 71),Z1104,Z2325,Z3384⟩,⟨(R (R Z519 u3 3) u43 43),(R u121 Z1279 121),(R u121 Z2532 121),Z3645⟩,⟨(R u71 Z749 71),Z1546,(R u120 Z2783 120),Z3882⟩,⟨Z899,(R u101 Z1892 101),(R u124 (R (R Z3100 u92 92) u122 122) 124),Z4045⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R Z4141 u43 43) u107 107),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z935,(R u36 Z2029 36),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨(R u1 Z404 1),(R u71 Z1171 71),Z2362,Z3446⟩,⟨Z590,Z1378,Z2613,Z3752⟩,⟨Z795,Z1584,(R u120 Z2887 120),Z3963⟩⟩,⟨⟨Z87,(R Z992 u28 28),(R Z2143 u58 58),(R (R u63 Z3236 63) u64 64)⟩,⟨Z456,(R u120 Z1215 120),(R u63 Z2385 63),Z3519⟩,⟨Z635,Z1477,(R u124 Z2675 124),Z3782⟩,⟨(R u65 Z840 65),(R Z1653 u92 92),(R u57 Z2922 57),Z3993⟩⟩,⟨⟨(R Z269 u5 5),Z1051,(R u124 Z2261 124),Z3327⟩,⟨Z481,(R u57 Z1248 57),Z2487,Z3579⟩,⟨(R u7 Z719 7),Z1534,Z2748,Z3861⟩,⟨Z878,(R (R Z1761 u97 97) u100 100),(R u121 Z2943 121),Z4025⟩⟩,⟨⟨(R u7 Z339 7),Z1123,Z2335,Z3390⟩,⟨(R (R Z541 u67 67) u107 107),(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z2562 u58 58),Z3656⟩,⟨Z764,Z1554,(R u120 Z2790 120),Z3939⟩,⟨Z904,(R u37 Z1908 37),Z3105,(R (R Z4057 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4148,(R u1 Z42 1),(R u1 Z42 1)⟩,Z950,(R (R Z2059 u100 100) u103 103),Z3200⟩,⟨(R u65 Z424 65),Z1182,Z2368,Z3456⟩,⟨(R Z597 u92 92),(R Z1389 u92 92),Z2624,Z3757⟩,⟨Z801,(R Z1603 u127 127),(R u120 Z2900 120),Z3973⟩⟩,⟨⟨Z158,Z999,Z2156,(R u120 Z3304 120)⟩,⟨Z460,Z1222,(R (R (R Z2434 u103 103) u107 107) u127 127),Z3550⟩,⟨(R Z675 u30 30),Z1495,(R u124 Z2682 124),Z3816⟩,⟨(R u65 Z849 65),(R Z1658 u92 92),(R u57 Z2926 57),Z4000⟩⟩,⟨⟨Z290,(R Z1075 u69 69),Z2276,Z3337⟩,⟨Z485,(R u57 Z1254 57),(R u57 Z2497 57),Z3613⟩,⟨(R u7 Z725 7),Z1538,Z2762,Z3874⟩,⟨Z882,(R u36 Z1830 36),(R u63 (R u57 Z3010 57) 63),Z4029⟩⟩,⟨⟨(R u7 Z344 7),Z1128,Z2341,Z3424⟩,⟨Z548,(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2567 u58 58),Z3666⟩,⟨Z772,(R u63 Z1560 63),(R u120 Z2794 120),Z3943⟩,⟨Z908,(R u37 Z1913 37),(R u57 Z3112 57),Z4070⟩⟩⟩,⟨⟨⟨⟨Z61,Z4160,Z61,Z61⟩,(R Z964 u67 67),(R u121 Z2096 121),(R Z3209 u122 122)⟩,⟨Z443,Z1193,Z2372,Z3488⟩,⟨Z605,Z1393,(R Z2644 u99 99),Z3762⟩,⟨Z807,Z1614,(R u120 Z2907 120),Z3980⟩⟩,⟨⟨Z179,(R Z1020 u92 92),(R Z2167 u122 122),(R u124 Z3309 124)⟩,⟨Z469,(R u120 Z1227 120),(R Z2458 u64 64),Z3568⟩,⟨Z700,Z1499,(R u124 (R u120 Z2691 120) 124),Z3823⟩,⟨Z866,(R u36 Z1726 36),(R u121 Z2935 121),(R (R Z4009 u43 43) u107 107)⟩⟩,⟨⟨(R u7 Z314 7),Z1083,(R u37 Z2296 37),Z3372⟩,⟨Z493,(R u121 Z1271 121),(R u121 Z2519 121),Z3617⟩,⟨(R u71 Z740 71),Z1542,(R Z2776 u56 56),Z3878⟩,⟨Z891,(R u36 Z1843 36),(R u124 (R u121 Z3029 121) 124),Z4041⟩⟩,⟨⟨(R u71 Z366 71),(R u7 Z1139 7),Z2346,Z3432⟩,⟨Z568,(R Z1339 u122 122),Z2586,Z3707⟩,⟨Z776,Z1565,Z2798,(R (R Z3952 u43 43) u107 107)⟩,⟨Z913,(R u101 Z1936 101),(R u57 Z3124 57),Z4074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4135,(R u65 Z21 65),(R u65 Z21 65)⟩,Z926,(R u101 Z1941 101),(R u121 Z3150 121)⟩,⟨(R u1 Z389 1),(R u71 Z1165 71),Z2358,Z3439⟩,⟨Z576,(R Z1364 u28 28),Z2594,Z3715⟩,⟨Z787,Z1580,(R (R Z2829 u39 39) u56 56),Z3960⟩⟩,⟨⟨(R u65 Z69 65),Z974,(R Z2138 u58 58),(R (R u63 Z3233 63) u64 64)⟩,⟨Z453,Z1209,Z2380,Z3512⟩,⟨Z626,(R Z1471 u30 30),(R u36 Z2657 36),Z3776⟩,⟨(R u1 Z817 1),(R (R Z1631 u28 28) u64 64),(R u57 Z2919 57),Z3990⟩⟩,⟨⟨Z261,Z1030,Z2236,Z3323⟩,⟨Z478,(R u57 Z1242 57),Z2482,Z3575⟩,⟨(R u7 Z713 7),Z1531,(R u37 Z2716 37),Z3835⟩,⟨Z875,Z1758,(R u121 Z2940 121),Z4017⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1109,Z2329,Z3385⟩,⟨Z522,(R u121 Z1280 121),Z2541,Z3651⟩,⟨Z758,Z1547,Z2784,Z3883⟩,⟨Z901,(R u101 Z1901 101),(R u124 (R (R Z3101 u92 92) u122 122) 124),Z4048⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4142 u43 43) u107 107),Z35,Z35⟩,(R Z940 u3 3),(R (R Z2035 u39 39) u56 56),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨(R u65 Z415 65),(R u71 Z1172 71),Z2365,Z3449⟩,⟨(R Z593 u92 92),Z1381,Z2615,Z3753⟩,⟨Z796,Z1585,(R u120 Z2894 120),Z3964⟩⟩,⟨⟨Z141,(R Z994 u28 28),Z2144,(R u124 (R u120 Z3301 120) 124)⟩,⟨Z457,(R u120 Z1217 120),(R u63 Z2392 63),Z3522⟩,⟨Z644,Z1487,Z2677,Z3783⟩,⟨(R u65 Z843 65),(R Z1654 u92 92),(R u57 Z2923 57),Z3994⟩⟩,⟨⟨(R Z270 u5 5),Z1054,(R u124 Z2265 124),Z3328⟩,⟨Z482,(R u57 Z1250 57),Z2488,Z3589⟩,⟨(R u7 Z720 7),Z1535,Z2753,Z3866⟩,⟨Z879,(R (R (R (R Z1791 u3 3) u33 33) u39 39) u43 43),(R u121 Z2944 121),(R (R Z4026 u43 43) u107 107)⟩⟩,⟨⟨(R u7 Z340 7),Z1124,Z2336,Z3395⟩,⟨(R (R Z545 u67 67) u107 107),(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z2563 u58 58),Z3658⟩,⟨Z768,(R u63 Z1557 63),(R u120 Z2791 120),Z3940⟩,⟨Z905,(R u37 Z1909 37),(R u63 (R u57 Z3106 57) 63),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4151,(R u1 Z43 1),(R u1 Z43 1)⟩,Z952,Z2064,(R Z3205 u122 122)⟩,⟨(R u65 Z428 65),Z1183,Z2369,Z3458⟩,⟨(R Z598 u92 92),(R Z1390 u92 92),(R Z2641 u99 99),Z3758⟩,⟨Z803,(R Z1604 u127 127),(R u120 Z2903 120),Z3974⟩⟩,⟨⟨(R u36 Z159 36),Z1000,Z2158,(R u120 Z3305 120)⟩,⟨Z461,(R u120 Z1223 120),Z2435,Z3563⟩,⟨(R Z678 u30 30),Z1496,(R u124 (R u120 Z2684 120) 124),Z3820⟩,⟨Z859,Z1712,(R u57 Z2927 57),Z4001⟩⟩,⟨⟨Z293,Z1076,(R u37 Z2278 37),Z3338⟩,⟨Z486,(R u121 Z1265 121),(R u57 Z2499 57),Z3614⟩,⟨(R u71 Z733 71),Z1539,Z2770,Z3875⟩,⟨Z883,(R u36 Z1831 36),(R u63 (R u57 Z3012 57) 63),Z4032⟩⟩,⟨⟨Z360,(R u7 Z1132 7),Z2342,Z3425⟩,⟨Z551,(R (R Z1336 u92 92) u122 122),Z2568,Z3668⟩,⟨Z773,(R u63 Z1562 63),(R u120 Z2795 120),Z3944⟩,⟨Z909,(R u101 Z1932 101),(R u63 (R u57 Z3116 57) 63),(R (R Z4071 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z966 u67 67),(R u121 Z2100 121),(R Z3210 u122 122)⟩,⟨Z444,Z1194,Z2373,Z3506⟩,⟨Z609,Z1447,(R Z2645 u99 99),Z3763⟩,⟨Z808,(R (R Z1627 u28 28) u30 30),(R u120 Z2908 120),Z3981⟩⟩,⟨⟨Z181,(R Z1021 u92 92),(R Z2168 u122 122),Z3317⟩,⟨Z472,(R u120 Z1228 120),(R Z2460 u64 64),Z3569⟩,⟨Z701,Z1527,Z2700,Z3824⟩,⟨Z868,(R u36 Z1728 36),(R u121 Z2936 121),Z4010⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1088,Z2299,Z3373⟩,⟨Z496,(R u121 Z1274 121),(R u121 Z2523 121),Z3618⟩,⟨(R u71 Z742 71),Z1543,(R Z2777 u56 56),Z3879⟩,⟨Z892,(R u36 Z1844 36),(R u121 Z3040 121),(R (R Z4042 u43 43) u107 107)⟩⟩,⟨⟨(R u71 Z367 71),(R u7 Z1145 7),Z2347,Z3433⟩,⟨(R Z569 u28 28),(R (R Z1340 u92 92) u122 122),(R Z2588 u122 122),Z3708⟩,⟨Z777,(R u63 Z1566 63),Z2799,Z3953⟩,⟨Z917,(R u101 Z1937 101),(R u121 Z3136 121),Z4077⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4138,(R u65 Z22 65),(R u65 Z22 65)⟩,Z928,Z2011,Z3158⟩,⟨(R u1 Z395 1),(R u71 Z1167 71),Z2359,Z3443⟩,⟨Z579,(R Z1365 u28 28),Z2601,Z3733⟩,⟨Z790,Z1581,(R u120 Z2833 120),Z3961⟩⟩,⟨⟨(R u65 Z70 65),Z982,(R Z2140 u58 58),(R (R u63 Z3234 63) u64 64)⟩,⟨Z454,Z1210,Z2381,Z3514⟩,⟨Z628,Z1473,(R u36 Z2663 36),Z3778⟩,⟨(R u1 Z823 1),(R (R (R Z1632 u28 28) u30 30) u64 64),(R u57 Z2920 57),(R (R Z3991 u43 43) u107 107)⟩⟩,⟨⟨Z264,Z1032,(R u36 Z2238 36),Z3324⟩,⟨Z479,(R u57 Z1244 57),Z2484,Z3577⟩,⟨(R u7 Z714 7),Z1532,(R u101 Z2729 101),Z3841⟩,⟨Z876,(R (R Z1759 u97 97) u100 100),(R u121 Z2941 121),Z4018⟩⟩,⟨⟨Z334,Z1113,Z2330,Z3386⟩,⟨Z525,Z1288,Z2548,Z3653⟩,⟨Z761,Z1551,Z2786,Z3884⟩,⟨Z902,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u124 (R (R Z3102 u92 92) u122 122) 124),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4145 u43 43) u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,Z945,(R u120 Z2051 120),(R (R Z3183 u30 30) u58 58)⟩,⟨(R u65 Z418 65),(R u71 Z1174 71),Z2366,Z3452⟩,⟨(R Z595 u92 92),Z1384,Z2616,Z3754⟩,⟨Z798,Z1590,(R u120 Z2896 120),Z3971⟩⟩,⟨⟨Z155,(R Z995 u28 28),Z2145,(R u124 Z3302 124)⟩,⟨Z458,Z1220,(R (R Z2404 u39 39) u43 43),Z3524⟩,⟨Z652,Z1489,(R u124 (R u120 Z2678 120) 124),Z3784⟩,⟨(R u65 Z845 65),(R Z1655 u92 92),(R u57 Z2924 57),Z3997⟩⟩,⟨⟨(R Z272 u5 5),Z1058,(R u124 Z2268 124),Z3333⟩,⟨Z483,(R u57 Z1251 57),(R u57 Z2490 57),Z3591⟩,⟨(R u7 Z722 7),Z1536,Z2758,Z3868⟩,⟨Z880,(R u36 Z1819 36),(R (R u121 Z2945 121) u122 122),Z4027⟩⟩,⟨⟨(R u7 Z341 7),Z1126,Z2339,Z3412⟩,⟨Z546,(R (R Z1312 u28 28) u58 58),(R Z2565 u58 58),Z3663⟩,⟨Z770,Z1558,(R u120 Z2792 120),Z3941⟩,⟨Z906,(R u37 Z1910 37),(R u57 Z3110 57),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4153,(R u1 Z44 1),(R u1 Z44 1)⟩,Z958,(R u57 Z2070 57),(R Z3206 u122 122)⟩,⟨Z436,Z1184,Z2370,Z3469⟩,⟨Z599,(R Z1391 u92 92),Z2642,Z3759⟩,⟨Z804,(R Z1605 u127 127),(R u120 Z2904 120),Z3975⟩⟩,⟨⟨(R u36 Z160 36),Z1006,(R Z2164 u122 122),(R u124 (R u120 Z3307 120) 124)⟩,⟨Z462,(R u120 Z1224 120),Z2437,Z3564⟩,⟨Z690,Z1497,(R u120 Z2686 120),Z3821⟩,⟨Z864,(R u36 Z1723 36),(R u57 Z2928 57),Z4002⟩⟩,⟨⟨(R u7 Z304 7),Z1077,(R u37 Z2281 37),Z3339⟩,⟨Z488,(R u121 Z1268 121),(R Z2511 u33 33),Z3615⟩,⟨(R u71 Z736 71),Z1540,Z2771,Z3876⟩,⟨Z884,(R u36 Z1839 36),(R u57 Z3014 57),Z4034⟩⟩,⟨⟨(R u71 Z362 71),(R u7 Z1135 7),Z2343,Z3427⟩,⟨Z553,(R (R Z1337 u92 92) u122 122),Z2574,Z3670⟩,⟨Z774,(R u63 Z1563 63),Z2796,Z3945⟩,⟨Z910,(R u101 Z1933 101),(R u63 (R u57 Z3118 57) 63),Z4072⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z969 u67 67),Z2117,(R u63 Z3230 63)⟩,⟨Z446,Z1196,Z2374,Z3508⟩,⟨(R Z620 u5 5),(R Z1468 u30 30),Z2647,Z3764⟩,⟨Z809,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u120 Z2909 120),Z3982⟩⟩,⟨⟨Z184,(R Z1022 u92 92),(R Z2169 u122 122),Z3319⟩,⟨Z473,Z1229,(R Z2461 u64 64),Z3570⟩,⟨Z702,Z1528,(R u37 Z2703 37),Z3825⟩,⟨Z869,Z1732,(R u121 Z2937 121),Z4011⟩⟩,⟨⟨(R u71 Z320 71),(R Z1101 u30 30),(R u101 Z2304 101),Z3375⟩,⟨Z499,(R u121 Z1276 121),(R u121 Z2525 121),Z3619⟩,⟨(R u71 Z745 71),Z1544,(R u120 Z2780 120),Z3880⟩,⟨Z895,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u124 Z3086 124),Z4043⟩⟩,⟨⟨(R u71 Z368 71),(R u7 Z1148 7),Z2348,Z3434⟩,⟨(R Z570 u28 28),Z1341,(R Z2589 u122 122),Z3710⟩,⟨Z778,(R u63 Z1569 63),Z2806,Z3954⟩,⟨Z919,(R u101 Z1938 101),(R u121 Z3137 121),(R (R Z4132 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4140 u43 43) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,Z932,(R u36 Z2022 36),(R (R Z3179 u58 58) u64 64)⟩,⟨(R u1 Z398 1),(R u71 Z1169 71),Z2361,Z3445⟩,⟨Z581,(R Z1366 u28 28),Z2607,Z3746⟩,⟨Z794,Z1582,(R (R Z2858 u103 103) u127 127),Z3962⟩⟩,⟨⟨(R u65 Z71 65),(R Z991 u28 28),(R Z2141 u58 58),(R (R u63 Z3235 63) u64 64)⟩,⟨Z455,(R u120 Z1212 120),Z2382,Z3515⟩,⟨Z631,Z1476,(R u120 Z2674 120),Z3780⟩,⟨Z833,Z1636,(R u57 Z2921 57),Z3992⟩⟩,⟨⟨Z267,(R Z1046 u5 5),(R u36 Z2241 36),Z3325⟩,⟨Z480,(R u57 Z1245 57),Z2486,Z3578⟩,⟨(R u7 Z716 7),Z1533,(R u101 Z2736 101),Z3854⟩,⟨Z877,(R (R Z1760 u97 97) u100 100),(R u121 Z2942 121),Z4019⟩⟩,⟨⟨(R u7 Z337 7),Z1121,Z2332,Z3388⟩,⟨Z531,(R (R Z1309 u28 28) u30 30),Z2554,Z3654⟩,⟨Z762,Z1553,Z2788,Z3886⟩,⟨Z903,(R u37 Z1906 37),(R u124 (R (R Z3104 u92 92) u122 122) 124),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4147,(R u1 Z38 1),(R u1 Z38 1)⟩,Z948,(R u120 Z2057 120),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨(R u65 Z422 65),(R u71 Z1175 71),Z2367,Z3454⟩,⟨(R Z596 u92 92),(R Z1388 u92 92),Z2618,Z3756⟩,⟨Z800,Z1591,(R u120 Z2898 120),(R (R Z3972 u43 43) u107 107)⟩⟩,⟨⟨(R u36 Z156 36),(R Z996 u28 28),Z2154,(R u124 Z3303 124)⟩,⟨Z459,(R u120 Z1221 120),(R (R (R Z2433 u103 103) u107 107) u127 127),Z3534⟩,⟨Z659,Z1494,(R u120 Z2680 120),Z3789⟩,⟨(R u65 Z847 65),(R Z1657 u92 92),(R u57 Z2925 57),Z3999⟩⟩,⟨⟨Z287,(R Z1072 u69 69),(R (R Z2271 u100 100) u107 107),Z3335⟩,⟨Z484,(R u57 Z1253 57),(R u57 Z2493 57),Z3593⟩,⟨(R u7 Z723 7),Z1537,Z2760,Z3873⟩,⟨Z881,(R u36 Z1822 36),Z2999,Z4028⟩⟩,⟨⟨(R u7 Z342 7),Z1127,Z2340,Z3413⟩,⟨Z547,(R (R Z1313 u30 30) u58 58),(R Z2566 u58 58),Z3665⟩,⟨Z771,Z1559,(R u120 Z2793 120),Z3942⟩,⟨Z907,(R u37 Z1912 37),(R u57 Z3111 57),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4156,(R u1 Z45 1),(R u1 Z45 1)⟩,Z961,(R u57 Z2074 57),(R Z3207 u122 122)⟩,⟨Z440,Z1187,Z2371,Z3477⟩,⟨Z602,(R Z1392 u92 92),(R Z2643 u99 99),Z3760⟩,⟨Z806,Z1606,(R u120 Z2906 120),Z3978⟩⟩,⟨⟨(R u36 Z161 36),(R Z1018 u92 92),(R Z2166 u122 122),(R u124 (R u120 Z3308 120) 124)⟩,⟨Z467,(R u120 Z1226 120),Z2439,Z3566⟩,⟨Z699,Z1498,(R u124 Z2688 124),Z3822⟩,⟨Z865,(R u36 Z1724 36),(R (R u57 Z2929 57) u58 58),Z4008⟩⟩,⟨⟨(R u7 Z305 7),Z1080,(R u37 Z2291 37),Z3341⟩,⟨Z490,(R u121 Z1270 121),(R u121 Z2516 121),Z3616⟩,⟨(R u71 Z739 71),Z1541,Z2772,Z3877⟩,⟨Z887,(R u36 Z1842 36),(R u124 (R u121 Z3027 121) 124),Z4035⟩⟩,⟨⟨(R u71 Z365 71),(R u7 Z1137 7),Z2345,Z3430⟩,⟨(R Z567 u28 28),(R (R Z1338 u92 92) u122 122),Z2580,Z3690⟩,⟨Z775,Z1564,Z2797,Z3951⟩,⟨Z911,(R u101 Z1934 101),(R u57 Z3123 57),Z4073⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z970,Z2122,(R u63 Z3231 63)⟩,⟨Z450,Z1199,Z2375,Z3509⟩,⟨(R Z621 u5 5),(R Z1469 u30 30),(R u36 Z2650 36),Z3769⟩,⟨Z810,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u120 Z2910 120),Z3983⟩⟩,⟨⟨(R (R Z189 u67 67) u100 100),Z1025,Z2223,Z3321⟩,⟨Z476,Z1235,Z2466,Z3572⟩,⟨Z704,Z1529,(R u37 Z2710 37),Z3830⟩,⟨Z871,Z1755,(R u121 Z2938 121),Z4012⟩⟩,⟨⟨(R u71 Z321 71),(R Z1102 u30 30),(R u101 Z2311 101),Z3382⟩,⟨(R (R Z515 u3 3) u43 43),(R u121 Z1277 121),(R u121 Z2529 121),Z3620⟩,⟨(R u71 Z748 71),Z1545,(R u120 Z2781 120),Z3881⟩,⟨Z897,(R u101 Z1891 101),(R u124 (R Z3099 u122 122) 124),Z4044⟩⟩,⟨⟨(R u71 Z369 71),(R u71 Z1161 71),Z2349,Z3436⟩,⟨(R Z571 u28 28),(R Z1362 u28 28),(R Z2591 u122 122),Z3712⟩,⟨Z780,(R u63 Z1571 63),(R u63 Z2817 63),Z3955⟩,⟨Z921,(R u101 Z1939 101),(R u121 Z3138 121),Z4133⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1717823 ok1717823)
