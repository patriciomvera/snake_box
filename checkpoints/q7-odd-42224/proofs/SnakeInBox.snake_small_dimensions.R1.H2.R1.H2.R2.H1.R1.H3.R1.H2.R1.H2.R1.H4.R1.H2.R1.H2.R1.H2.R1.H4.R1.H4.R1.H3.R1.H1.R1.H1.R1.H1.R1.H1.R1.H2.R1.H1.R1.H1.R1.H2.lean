import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2296178 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3490067) (lf 286739) (lf 286739)) (lf 35736342700049) (lf 11437512780695877238806) (lf 15101321375)) (node (node (lf 385041) (lf 3359035) (lf 385041) (lf 385041)) (lf 99517145063557) (lf 141300197744801) (lf 9076870068535266394278)) (node (node (lf 117108525703317) (lf 3391845) (lf 117108525703317) (lf 117108525703317)) (lf 10994736881380318609451) (lf 1513262256791060496) (lf 7449927727)) (node (node (lf 87421711769747) (lf 131952670539816) (lf 87421711769747) (lf 87421711769747)) (lf 62125695672337) (lf 15101272217) (lf 208915598770268))) (node (node (node (lf 78582687194285503361908741) (lf 3391773) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 123705863938193) (lf 11584834533905444192282) (lf 141302345474265)) (node (node (lf 5436088337) (lf 3342661) (lf 5436088337) (lf 5436088337)) (lf 10847144912193109418018) (lf 117111747289221) (lf 7315742819)) (node (node (lf 30238247673875) (lf 3195245) (lf 30238247673875) (lf 30238247673875)) (lf 90673421184014633310388236) (lf 14698586323) (lf 13577312605488510992464)) (node (node (lf 10478164982626875818004) (lf 131953610063926) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 97318390276241) (lf 16846119067) (lf 210014640521278))) (node (node (node (lf 1188963496839159812) (lf 3309863) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 6644097059) (lf 35738356211759) (lf 811043)) (node (node (lf 82814444134824463330082835) (lf 3293521) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 26940786663461) (lf 876621) (lf 8389501035)) (node (node (lf 18143619768341) (lf 3424627) (lf 18143619768341) (lf 18143619768341)) (lf 1433647) (lf 12544182333624451366932) (lf 9445818463007429755056)) (node (node (lf 2214846487) (lf 1966192) (lf 2214846487) (lf 2214846487)) (lf 3959873587) (lf 51132995575837) (lf 3260675))) (node (node (node (lf 42334217707533) (lf 3522861) (lf 42334217707533) (lf 42334217707533)) (lf 3020202019) (lf 106115691372719) (lf 1603340847951921220)) (node (node (lf 46731190542357) (lf 3277149) (lf 46731190542357) (lf 46731190542357)) (lf 128104447402149) (lf 7315496973) (lf 139104127639725)) (node (node (lf 119307280490633) (lf 3441023) (lf 119307280490633) (lf 119307280490633)) (lf 12819226791) (lf 1108007568620961942) (lf 1859763)) (node (lf 14966579355) (lf 169328347856932) (lf 139103053717709) (lf 3326217)))) (node (node (node (node (lf 1335443) (lf 3326231) (lf 1335443) (lf 1335443)) (lf 87045020344130017658339344) (lf 135802505322663) (lf 53332690051153)) (node (node (lf 1433745) (lf 3522875) (lf 1433745) (lf 1433745)) (lf 810742502000967812) (lf 1153027620231053472) (lf 9076870067985174806694)) (node (node (lf 99516339626117) (lf 3539301) (lf 99516339626117) (lf 99516339626117)) (lf 102815948431523) (lf 14027432081) (lf 132507192058031)) (node (node (lf 102815008776339) (lf 105564659515436) (lf 102815008776339) (lf 102815008776339)) (lf 62126769446929) (lf 6241869851) (lf 208915598770268))) (node (node (node (lf 13221568645) (lf 3359007) (lf 13221568645) (lf 13221568645)) (lf 123708011454617) (lf 138001260044443) (lf 141302345474209)) (node (node (lf 11879456909) (lf 3342663) (lf 11879456909) (lf 11879456909)) (lf 100617059377319) (lf 1892551) (lf 13355938164705535475754)) (node (node (lf 1252030385236402194) (lf 3285391) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 97318390292645) (lf 14698569875) (lf 13577312604388730732592)) (node (node (lf 88521223397525) (lf 1523770) (lf 88521223397525) (lf 88521223397525)) (lf 132503030833297) (lf 68725987057755) (lf 141304224686273))) (node (node (node (lf 9731907717) (lf 3424553) (lf 9731907717) (lf 9731907717)) (lf 12013838499) (lf 4362592287) (lf 15504007331)) (node (node (lf 14161191059) (lf 3277139) (lf 14161191059) (lf 14161191059)) (lf 57727649128487) (lf 1925325) (lf 7584194637)) (node (node (lf 48929945329673) (lf 3187075) (lf 48929945329673) (lf 48929945329673)) (lf 7449485359) (lf 990910679573217428) (lf 811091)) (node (lf 4228112411) (lf 3959840787) (lf 123709890978005) (lf 3350935))) (node (node (node (lf 42334217805837) (lf 3375413) (lf 42334217805837) (lf 42334217805837)) (lf 3020234789) (lf 864796144299262110) (lf 1603340847951675428)) (node (node (lf 29139004465157) (lf 3277151) (lf 29139004465157) (lf 29139004465157)) (lf 1044928033423917192) (lf 15906513101) (lf 139104127393965)) (node (node (lf 972861642219094152) (lf 92369177608216) (lf 972861642219094152) (lf 972861642219094152)) (lf 1450033) (lf 189122443157588) (lf 974951)) (node (lf 1318945) (lf 169328347742228) (lf 9298167940976811344076) (lf 3162383)))) (node (node (node (node (lf 1409359877) (lf 3473689) (lf 1409359877) (lf 1409359877)) (lf 123705863954589) (lf 1107986125593821334) (lf 53332555735073)) (node (node (lf 1140957193) (lf 3408193) (lf 1140957193) (lf 1140957193)) (lf 30239724216359) (lf 5704884293) (lf 62129454243881)) (node (node (lf 6641530511650192507012) (lf 3457383) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1053937981860438178) (lf 15101206673) (lf 131957436235950)) (node (node (lf 981886983952621714) (lf 105565196386356) (lf 981886983952621714) (lf 981886983952621714)) (lf 91882494649641645491191824) (lf 14967087323) (lf 140754468946156))) (node (node (node (lf 11074183301) (lf 3359011) (lf 11074183301) (lf 11074183301)) (lf 8265006124671624773784) (lf 1126004372998013082) (lf 8302034753247350751392)) (node (node (lf 14027071633) (lf 3260747) (lf 14027071633) (lf 14027071633)) (lf 127005338427555) (lf 14564253833) (lf 15906726059)) (node (node (lf 100615985504407) (lf 3408241) (lf 100615985504407) (lf 100615985504407)) (lf 130303739125901) (lf 51132995625029) (lf 141303419363537)) (node (node (lf 121506572230805) (lf 126458065109076) (lf 121506572230805) (lf 121506572230805)) (lf 132504104607889) (lf 68725718605853) (lf 141304157569216))) (node (node (node (lf 92919001391241) (lf 3195179) (lf 92919001391241) (lf 92919001391241)) (lf 15235080355) (lf 4228341807) (lf 7047241797)) (node (node (lf 15944596496403) (lf 3424597) (lf 15944596496403) (lf 15944596496403)) (lf 10920688686960707141640) (lf 5436448837) (lf 62129722466349)) (node (node (lf 10330573015638421454868) (lf 3416479) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 7449468967) (lf 14967054487) (lf 2056439)) (node (lf 6375858207) (lf 12148170899) (lf 121510733455517) (lf 3490053))) (node (node (node (lf 95118293082253) (lf 3506485) (lf 95118293082253) (lf 95118293082253)) (lf 3557138469) (lf 35738356162593) (lf 108203214782563847118798886)) (node (node (lf 86321931657363) (lf 3375457) (lf 86321931657363) (lf 86321931657363)) (lf 32438747504683) (lf 15906611405) (lf 1957999)) (node (node (lf 32437673631771) (lf 123155772080156) (lf 32437673631771) (lf 32437673631771)) (lf 35737416622121) (lf 1777877) (lf 16577781943)) (node (lf 53328528793625) (lf 99517749035156) (lf 9298154428528259072156) (lf 3293455)))) (node (node (node (node (lf 4630618117) (lf 3244315) (lf 4630618117) (lf 4630618117)) (lf 88521223381137) (lf 1414164371814629418) (lf 12986944728738332016672)) (node (node (lf 2214731785) (lf 3522881) (lf 2214731785) (lf 2214731785)) (lf 56628540137507) (lf 1459212463857246212) (lf 15638257833)) (node (node (lf 7822230220957683957892) (lf 3441003) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 59926403964941) (lf 6107603027) (lf 62129856913489)) (node (node (lf 51129505521691) (lf 1474612) (lf 51129505521691) (lf 51129505521691)) (lf 106114751783081) (lf 14967070931) (lf 7986733119))) (node (node (node (lf 1122313) (lf 3506467) (lf 1122313) (lf 1122313)) (lf 1335331) (lf 35738356244535) (lf 9445746396616225063072)) (node (node (lf 1812111379) (lf 3490125) (lf 1812111379) (lf 1812111379)) (lf 1035923583082487970) (lf 1044949476048404616) (lf 1941613)) (node (node (lf 12282159251) (lf 3506545) (lf 12282159251) (lf 12282159251)) (lf 1062946280693907620) (lf 51133264076821) (lf 9445818464107210014896)) (node (node (lf 990879889489084556) (lf 131956428636256) (lf 990879889489084556) (lf 990879889489084556)) (lf 3691421747) (lf 68725987057741) (lf 3187075))) (node (node (node (lf 756688309946753156) (lf 3375405) (lf 756688309946753156) (lf 756688309946753156)) (lf 24741763391523) (lf 96111964126363120197550110) (lf 7315726405)) (node (node (lf 46731190509587) (lf 3211609) (lf 46731190509587) (lf 46731190509587)) (lf 10920940892388331929608) (lf 6241755205) (lf 68726792233005)) (node (node (lf 88520954929301) (lf 3539325) (lf 88520954929301) (lf 88520954929301)) (lf 16040468655) (lf 1108007568621060294) (lf 2056419)) (node (lf 12819112095) (lf 12550824099) (lf 123709890928797) (lf 3383707))) (node (node (node (lf 112711552966797) (lf 3424567) (lf 112711552966797) (lf 112711552966797)) (lf 99517145063587) (lf 1441187619047604256) (lf 128108608643271)) (node (node (lf 117108525670547) (lf 3490145) (lf 117108525670547) (lf 117108525670547)) (lf 32438747488291) (lf 1712209) (lf 62129856897071)) (node (node (lf 50029859659795) (lf 100066832859176) (lf 50029859659795) (lf 50029859659795)) (lf 26941055115281) (lf 1777817) (lf 16980598971)) (node (lf 53328528777241) (lf 34638307581975) (lf 6510338079) (lf 3490065))))) (node (node (node (node (node (lf 141839281831940) (lf 3211543) (lf 141839281831940) (lf 141839281831940)) (lf 53328528744465) (lf 11437512784544503480342) (lf 14967070879)) (node (node (lf 385055) (lf 3391803) (lf 385055) (lf 385055)) (lf 99517413499013) (lf 106115624206496) (lf 8781695141208057757862)) (node (node (lf 99516071190661) (lf 3424613) (lf 99516071190661) (lf 99516071190661)) (lf 10994736881380318601250) (lf 1513271052884082704) (lf 13503521126143666995246)) (node (node (lf 102815008792731) (lf 1376296) (lf 102815008792731) (lf 102815008792731)) (lf 35737416572945) (lf 1794139) (lf 25502392428))) (node (node (node (lf 9463472261) (lf 3440925) (lf 9463472261) (lf 9463472261)) (lf 123708011454621) (lf 105015911211163) (lf 123709890961569)) (node (node (lf 5436219409) (lf 3211591) (lf 5436219409) (lf 5436219409)) (lf 96218610196643) (lf 116561924366468) (lf 7315742763)) (node (node (lf 30238650343447) (lf 3309933) (lf 30238650343447) (lf 30238650343447)) (lf 11068532859376786292748) (lf 14295916691) (lf 13577312605488510992432)) (node (node (lf 10478164982626875817996) (lf 1490998) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 132503030833321) (lf 9224371956933029675162) (lf 210014103650366))) (node (node (node (lf 1188972292932182020) (lf 3326247) (lf 1188972292932182020) (lf 1188972292932182020)) (lf 87650737709102135901454371) (lf 35738356211743) (lf 7181492323)) (node (node (lf 10134659219) (lf 3342673) (lf 10134659219) (lf 10134659219)) (lf 22542605918217) (lf 876635) (lf 7315742765)) (node (node (lf 13745439023113) (lf 3539315) (lf 13745439023113) (lf 13745439023113)) (lf 3288719403) (lf 12544200348022960848916) (lf 974947)) (node (node (lf 4228128799) (lf 2064508) (lf 4228128799) (lf 4228128799)) (lf 3691405347) (lf 68725718556701) (lf 3285391))) (node (node (node (lf 24740957888517) (lf 3178801) (lf 24740957888517) (lf 24740957888517)) (lf 3557072931) (lf 106115691372703) (lf 1603340847951921188)) (node (node (lf 29138736029701) (lf 3342685) (lf 29138736029701) (lf 29138736029701)) (lf 792726454291169416) (lf 100344827939109294114897932) (lf 139104396091597)) (node (node (lf 720660063086346376) (lf 3473791) (lf 720660063086346376) (lf 720660063086346376)) (lf 16040452263) (lf 1108007568218308758) (lf 1728691)) (node (lf 12819095703) (lf 169328347856916) (lf 121510330736797) (lf 3178765)))) (node (node (node (node (lf 10872832132) (lf 3375385) (lf 10872832132) (lf 10872832132)) (lf 87046200935750735069642768) (lf 855784546461073558) (lf 53332690051105)) (node (node (lf 1433759) (lf 3277119) (lf 1433759) (lf 1433759)) (lf 1368103) (lf 1153027620231053472) (lf 1908841)) (node (node (lf 117108525670533) (lf 3359079) (lf 117108525670533) (lf 117108525670533)) (lf 129205167038635) (lf 132506252353741) (lf 131407411994799)) (node (node (lf 120409073901723) (lf 131952938975276) (lf 120409073901723) (lf 120409073901723)) (lf 91880723694654925561987088) (lf 6376087579) (lf 141304224768237))) (node (node (node (lf 10000375941) (lf 3440927) (lf 10000375941) (lf 10000375941)) (lf 123708011454609) (lf 855786745484361882) (lf 141302345441441)) (node (node (lf 10805715081) (lf 3162443) (lf 10805715081) (lf 10805715081)) (lf 127005338443943) (lf 15637995717) (lf 16040960235)) (node (node (lf 87421443301523) (lf 3309935) (lf 87421443301523) (lf 87421443301523)) (lf 97318390292621) (lf 1744981) (lf 141303419363565)) (node (node (lf 88521223397517) (lf 126456722931776) (lf 88521223397517) (lf 88521223397517)) (lf 106114751733905) (lf 53332555816989) (lf 141304224555201))) (node (node (node (lf 92919001325701) (lf 3457321) (lf 92919001325701) (lf 92919001325701)) (lf 15235063971) (lf 34638576148527) (lf 15772442787)) (node (node (lf 10403111059) (lf 3342675) (lf 10403111059) (lf 10403111059)) (lf 57727112241161) (lf 1925339) (lf 7584194605)) (node (node (lf 48930482233353) (lf 3219847) (lf 48930482233353) (lf 48930482233353)) (lf 3154468903) (lf 972894631594852500) (lf 811059)) (node (lf 6375596059) (lf 12282405043) (lf 139103322218715) (lf 3424517))) (node (node (node (lf 9887797112474236461060) (lf 3391797) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 29139809902597) (lf 864796144030826654) (lf 1892455)) (node (node (lf 46731190509573) (lf 3293535) (lf 46731190509573) (lf 46731190509573)) (lf 1044931881915957384) (lf 14832738501) (lf 1135039063399416012)) (node (node (lf 972865490711134344) (lf 116558433779736) (lf 972865490711134344) (lf 972865490711134344)) (lf 26941189365801) (lf 189121973354520) (lf 974903)) (node (lf 18144022470681) (lf 12148162724) (lf 8265136760400524181660) (lf 3211535)))) (node (node (node (node (lf 2483101701) (lf 3490073) (lf 2483101701) (lf 2483101701)) (lf 106113677910169) (lf 1107989974220062870) (lf 12986944728738600517712)) (node (node (lf 2214731789) (lf 3440961) (lf 2214731789) (lf 2214731789)) (lf 56628003282983) (lf 46734412128261) (lf 7584161833)) (node (node (lf 7822122132367603810436) (lf 3506535) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1053944579064422562) (lf 16174948497) (lf 131407344877742)) (node (node (lf 1286173) (lf 116560312827956) (lf 1286173) (lf 1286173)) (lf 97318524526761) (lf 14832853203) (lf 140754468946140))) (node (node (node (lf 13221666949) (lf 3391779) (lf 13221666949) (lf 13221666949)) (lf 8265006124671624773776) (lf 1126002723126591642) (lf 9445746397716005191840)) (node (node (lf 7674638256168252833928) (lf 3293515) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 127005875298467) (lf 15638143185) (lf 16040943787)) (node (node (lf 10671562903) (lf 3441009) (lf 10671562903) (lf 10671562903)) (lf 130304007577765) (lf 51132995624981) (lf 141303419347177)) (node (node (lf 121506572230797) (lf 131955623329876) (lf 121506572230797) (lf 121506572230797)) (lf 8855234388183685070992) (lf 53332555767885) (lf 141304157438144))) (node (node (node (lf 10268844169) (lf 3244331) (lf 10268844169) (lf 10268844169)) (lf 15235113123) (lf 4228341791) (lf 7315677253)) (node (node (lf 29138736029715) (lf 3473749) (lf 29138736029715) (lf 29138736029715)) (lf 10920940892388331929636) (lf 6241787981) (lf 8389501005)) (node (node (lf 10330573011789929414664) (lf 3441021) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 7449600047) (lf 14564253847) (lf 2023651)) (node (lf 86441664369572614550798358) (lf 12550856883) (lf 139103053766813) (lf 3514795))) (node (node (node (lf 112710479126669) (lf 3522869) (lf 112710479126669) (lf 112710479126669)) (lf 3020201989) (lf 1441187619047604256) (lf 108203214755541699262988326)) (node (node (lf 99516071190675) (lf 3408225) (lf 99516071190675) (lf 99516071190675)) (lf 32438613270563) (lf 14832738445) (lf 62129856929895)) (node (node (lf 32437539397651) (lf 131951865233436) (lf 32437539397651) (lf 32437539397651)) (lf 62125695688745) (lf 14564368537) (lf 2023607)) (node (lf 53330676293663) (lf 12148048020) (lf 9298167940976408625308) (lf 3326223)))) (node (node (node (node (lf 2483200005) (lf 3277083) (lf 2483200005) (lf 2483200005)) (lf 106113677893785) (lf 1414164371814629402) (lf 12986944727638820388896)) (node (node (lf 3288473609) (lf 3547567) (lf 3288473609) (lf 3288473609)) (lf 56628540203047) (lf 14295867589) (lf 16175145129)) (node (node (lf 7822230220957885309060) (lf 3457387) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 26941055082509) (lf 5704933395) (lf 62129856913457)) (node (node (lf 15944730714125) (lf 105565330604086) (lf 15944730714125) (lf 15944730714125)) (lf 132503030849705) (lf 16846151899) (lf 7449862207))) (node (node (node (lf 13745036271621) (lf 3211559) (lf 13745036271621) (lf 13745036271621)) (lf 2617548835) (lf 35738356244527) (lf 1859683)) (node (node (lf 1812127763) (lf 3178833) (lf 1812127763) (lf 1812127763)) (lf 1035927981531660455) (lf 1044953874094915720) (lf 7584194667)) (node (node (lf 12282224791) (lf 3539313) (lf 12282224791) (lf 12282224791)) (lf 1062946280693907596) (lf 51132995510293) (lf 8892402629997261095088)) (node (node (lf 990878240020267148) (lf 1835104) (lf 990878240020267148) (lf 990878240020267148)) (lf 3959857203) (lf 53332555702301) (lf 3195139))) (node (node (node (lf 1155085) (lf 3391789) (lf 1155085) (lf 1155085)) (lf 29139809902627) (lf 106115691405495) (lf 7315726373)) (node (node (lf 46732801122323) (lf 3227993) (lf 46732801122323) (lf 46732801122323)) (lf 10920940892388331913224) (lf 7315497029) (lf 110016824881924623630434348)) (node (node (lf 84122774184073) (lf 3359103) (lf 84122774184073) (lf 84122774184073)) (lf 11745452199) (lf 999917878626533526) (lf 2056403)) (node (lf 14966595743) (lf 12550824083) (lf 139103322218701) (lf 3178761))) (node (node (node (lf 918820095555379332) (lf 3473719) (lf 918820095555379332) (lf 918820095555379332)) (lf 99517413499043) (lf 1441187619047604256) (lf 127008828350631)) (node (node (lf 117110136283283) (lf 3514795) (lf 117110136283283) (lf 117110136283283)) (lf 58827831894059) (lf 62128917192781) (lf 7584210991)) (node (node (lf 10404368998033204142098) (lf 105564391079976) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 62125695672361) (lf 15101272277) (lf 16846250171)) (node (lf 35736342732817) (lf 11437260579116744491030) (lf 1576312652513886238) (lf 3358995))))) (node (node (node (node (node (lf 1204357) (lf 3227927) (lf 1204357) (lf 1204357)) (lf 53330676293657) (lf 93696104730988573316399126) (lf 123160269373598)) (node (node (lf 148437157003280) (lf 3440955) (lf 148437157003280) (lf 148437157003280)) (lf 774711505958748292) (lf 140750441922736) (lf 9076843046387410583718)) (node (node (lf 117108257235077) (lf 3457381) (lf 117108257235077) (lf 117108257235077)) (lf 96218878664867) (lf 15101206733) (lf 132507192090855)) (node (node (lf 102814874558611) (lf 138549740404776) (lf 102814874558611) (lf 102814874558611)) (lf 62126769446953) (lf 6376104027) (lf 25502392412))) (node (node (node (lf 10000343173) (lf 3490077) (lf 10000343173) (lf 10000343173)) (lf 106113677861009) (lf 138001528610971) (lf 141302345474257)) (node (node (lf 82209907429036952849055752) (lf 3227975) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 100616656707747) (lf 1630279) (lf 7449960547)) (node (node (lf 30238650327059) (lf 3211631) (lf 30238650327059) (lf 30238650327059)) (lf 11068532857727317475340) (lf 1794259) (lf 13577312605488510795824)) (node (node (lf 10478164980977407000588) (lf 138550679928886) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 106114751766673) (lf 1810525) (lf 1720439936224313406))) (node (node (node (lf 1188972293469052932) (lf 3375401) (lf 1188972293469052932) (lf 1188972293469052932)) (lf 11208532131) (lf 4362592311) (lf 6913024035)) (node (node (lf 10403094675) (lf 3195219) (lf 10403094675) (lf 10403094675)) (lf 57727112241189) (lf 181426532859980) (lf 68726792478765)) (node (node (lf 48930482233367) (lf 3252619) (lf 48930482233367) (lf 48930482233367)) (lf 3288719399) (lf 12544200349672429617172) (lf 974931)) (node (lf 6375612447) (lf 3691405331) (lf 68725718491165) (lf 3293443))) (node (node (node (lf 42333143932933) (lf 3211569) (lf 42333143932933) (lf 42333143932933)) (lf 29140078370853) (lf 105015911309487) (lf 1603338648525766692)) (node (node (lf 46730922074117) (lf 3211615) (lf 46730922074117) (lf 46730922074117)) (lf 1044931881915957412) (lf 14027432133) (lf 139104396091565)) (node (node (lf 7969714099905612644488) (lf 3506559) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 16040583343) (lf 1777753) (lf 1126035161941164210)) (node (lf 14966579351) (lf 1387137825643986964) (lf 139103053717661) (lf 3195149)))) (node (node (node (node (lf 1089541) (lf 3408153) (lf 1089541) (lf 1089541)) (lf 87046201075363972919820304) (lf 1107989974220161190) (lf 53332690018337)) (node (node (lf 11678236816) (lf 3350935) (lf 11678236816) (lf 11678236816)) (lf 30239321546787) (lf 140750441808032) (lf 7584161895)) (node (node (lf 117110136348821) (lf 3408231) (lf 117110136348821) (lf 117110136348821)) (lf 129205167055019) (lf 132505178579089) (lf 131957436268774)) (node (node (lf 120409073868947) (lf 1409068) (lf 120409073868947) (lf 120409073868947)) (lf 91882494649641645491191848) (lf 6107586587) (lf 141304224653533))) (node (node (node (lf 11074117765) (lf 3522847) (lf 11074117765) (lf 11074117765)) (lf 7084274890716363292816) (lf 1126004372998078634) (lf 141302345375905)) (node (node (lf 11879456905) (lf 3195211) (lf 11879456905) (lf 11879456905)) (lf 127005875314855) (lf 13356277897) (lf 15906726115)) (node (node (lf 100615582834835) (lf 3342703) (lf 100615582834835) (lf 100615582834835)) (lf 130304007577771) (lf 51133264076883) (lf 132507192107217)) (node (node (lf 121506840682651) (lf 131954281152576) (lf 121506840682651) (lf 121506840682651)) (lf 132504104607913) (lf 68725718605909) (lf 141303419248833))) (node (node (node (lf 10268778629) (lf 3522857) (lf 10268778629) (lf 10268778629)) (lf 11476983971) (lf 34638576148511) (lf 128658297348258)) (node (node (lf 7748434236364146507923) (lf 3375445) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 57727112224777) (lf 15705260236) (lf 68727060930637)) (node (node (lf 10330320810210796666888) (lf 3375485) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 7449468971) (lf 990909030104334484) (lf 679987)) (node (lf 4228112407) (lf 12550840499) (lf 123709890977949) (lf 3449251))) (node (node (node (lf 9887797121270329483268) (lf 3424565) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3557105701) (lf 860289795624386718) (lf 61029942616103)) (node (node (lf 46732801187861) (lf 3318163) (lf 46732801187861) (lf 46732801187861)) (lf 1044931881915941000) (lf 15906480325) (lf 1080994218401956012)) (node (node (lf 972865490711117960) (lf 126454038577176) (lf 972865490711117960) (lf 972865490711117960)) (lf 35737416622125) (lf 189122443157528) (lf 7986798647)) (node (lf 35736342749213) (lf 12148162708) (lf 9298167940976811344028) (lf 3244303)))) (node (node (node (node (lf 4630585349) (lf 3522841) (lf 4630585349) (lf 4630585349)) (lf 123705863954585) (lf 9076653868811560468630) (lf 12986944728738600517664)) (node (node (lf 3288473613) (lf 3473729) (lf 3288473613) (lf 3288473613)) (lf 56628540153895) (lf 5167947781) (lf 16175145191)) (node (node (lf 7822230220957885309074) (lf 3539303) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 1417261) (lf 132506252353681) (lf 1974385)) (node (node (lf 18143888236565) (lf 126455917625396) (lf 18143888236565) (lf 18143888236565)) (lf 106114751783085) (lf 16846135515) (lf 139105000063196))) (node (node (node (lf 13221798021) (lf 3424547) (lf 13221798021) (lf 13221798021)) (lf 8265006124671624741008) (lf 9224227823600260169882) (lf 9445746397716005126304)) (node (node (lf 1204243) (lf 3342667) (lf 1204243) (lf 1204243)) (lf 127005875364007) (lf 1044953874766020804) (lf 15772442795)) (node (node (lf 12282175639) (lf 3457393) (lf 12282175639) (lf 12282175639)) (lf 130303739076749) (lf 46734814781461) (lf 141303419314353)) (node (node (lf 720662262378037388) (lf 1736788) (lf 720662262378037388) (lf 720662262378037388)) (lf 8855301943827497287824) (lf 68725987057749) (lf 141303352131776))) (node (node (node (lf 11342585993) (lf 3309867) (lf 11342585993) (lf 11342585993)) (lf 8338730055520019054755) (lf 4228309039) (lf 7315677221)) (node (node (lf 46730922074131) (lf 3490133) (lf 46730922074131) (lf 46730922074131)) (lf 89464347790445215167578120) (lf 7315529805) (lf 8389500973)) (node (node (lf 10330573015638421454856) (lf 3473789) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 11879702695) (lf 14161600663) (lf 2023635)) (node (lf 10805829787) (lf 12282388643) (lf 123709890928845) (lf 3522821))) (node (node (node (lf 112711552868493) (lf 3359031) (lf 112711552868493) (lf 112711552868493)) (lf 3557072901) (lf 175926223028272) (lf 108203214782563847118569510)) (node (node (lf 117108257235091) (lf 3440993) (lf 117108257235091) (lf 117108257235091)) (lf 58826892337187) (lf 15906480269) (lf 7584211051)) (node (node (lf 50031738724379) (lf 1277980) (lf 50031738724379) (lf 50031738724379)) (lf 62126769446959) (lf 1843417) (lf 16980599019)) (node (lf 18143888220177) (lf 1499191) (lf 1826911) (lf 3375377)))) (node (node (node (node (lf 4630683653) (lf 3326235) (lf 4630683653) (lf 4630683653)) (lf 123705863938201) (lf 1414164371814563866) (lf 141302345490653)) (node (node (lf 5435957257) (lf 3178821) (lf 5435957257) (lf 5435957257)) (lf 10846928735012546469922) (lf 13758931077) (lf 1925227)) (node (node (lf 1237015) (lf 3506539) (lf 1237015) (lf 1237015)) (lf 11068262641749675245580) (lf 1522266157712302098) (lf 62129856716849)) (node (node (lf 10477894764999764770828) (lf 116560447045686) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 132504104607919) (lf 14967070875) (lf 210014640652382))) (node (node (node (lf 22541666164741) (lf 3227943) (lf 22541666164741) (lf 22541666164741)) (lf 2885984291) (lf 35738356244511) (lf 843875)) (node (node (lf 5570224147) (lf 3211601) (lf 5570224147) (lf 5570224147)) (lf 1035927981531652258) (lf 1044953874766020744) (lf 68727060930667)) (node (node (lf 819742003801809042) (lf 3359091) (lf 819742003801809042) (lf 819742003801809042)) (lf 1062944631225090188) (lf 12544200349672429731908) (lf 9445818464107209818288)) (node (node (lf 990879889489035404) (lf 131956831289446) (lf 990879889489035404) (lf 990879889489035404)) (lf 3557187619) (lf 68725987057693) (lf 3227907))) (node (node (node (lf 24740152582149) (lf 3440941) (lf 24740152582149) (lf 24740152582149)) (lf 2751766563) (lf 106115691405487) (lf 7046996005)) (node (node (lf 15944596496389) (lf 3359067) (lf 15944596496389) (lf 15944596496389)) (lf 97318121824421) (lf 5167947789) (lf 139104396091627)) (node (node (lf 119307817394327) (lf 3383707) (lf 119307817394327) (lf 119307817394327)) (lf 12819226795) (lf 1108007568621060246) (lf 2056371)) (node (lf 10671579287) (lf 1482805) (lf 123709890863261) (lf 3211529))) (node (node (node (lf 918828891648401540) (lf 3506487) (lf 918828891648401540) (lf 918828891648401540)) (lf 99517413531813) (lf 175926222913568) (lf 131407143297191)) (node (node (lf 86321931657349) (lf 3539297) (lf 86321931657349) (lf 86321931657349)) (lf 10994520702001000833058) (lf 53331750395921) (lf 7449960551)) (node (node (lf 10404369013426501156891) (lf 116559507521576) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 35737416605713) (lf 123709622493337) (lf 16846119099)) (node (lf 53328528777233) (lf 11437512784544503578662) (lf 15101321435) (lf 3391763))))) (node (node (node (node (node (lf 1335429) (lf 3277079) (lf 1335429) (lf 1335429)) (lf 53330676293649) (lf 105015642742935) (lf 1843297)) (node (node (lf 1302673) (lf 3473723) (lf 1302673) (lf 1302673)) (lf 810740302977712260) (lf 140750441922720) (lf 9076870068535266164902)) (node (node (lf 117110136316053) (lf 3506533) (lf 117110136316053) (lf 117110136316053)) (lf 102816082665643) (lf 16174948557) (lf 132507192090799)) (node (node (lf 120409073885339) (lf 102266124582956) (lf 120409073885339) (lf 120409073885339)) (lf 62125695639569) (lf 6241869907) (lf 208915598770268))) (node (node (node (lf 11074084997) (lf 3522845) (lf 11074084997) (lf 11074084997)) (lf 123705863905425) (lf 102816351084699) (lf 123709890896033)) (node (node (lf 10805715085) (lf 3260743) (lf 10805715085) (lf 10805715085)) (lf 127004935774371) (lf 2670663) (lf 7449960491)) (node (node (lf 1252017190694215698) (lf 3260783) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 11068532859376786243596) (lf 1728659) (lf 13577312605488242360368)) (node (node (lf 10478164982626875768844) (lf 131953878499386) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 132504104607917) (lf 53332555817045) (lf 141304224686305))) (node (node (node (lf 92918464454789) (lf 3408169) (lf 92918464454789) (lf 92918464454789)) (lf 11476967587) (lf 4362592303) (lf 15772475619)) (node (node (lf 12013707411) (lf 3227987) (lf 12013707411) (lf 12013707411)) (lf 26940786663433) (lf 1794253) (lf 8389533805)) (node (node (lf 18143619751945) (lf 3449251) (lf 18143619751945) (lf 18143619751945)) (lf 4228259887) (lf 990910679573217476) (lf 974899)) (node (lf 2080595991) (lf 3959840803) (lf 105180088500219139439820828) (lf 3326211))) (node (node (node (lf 42334217674757) (lf 3309873) (lf 42334217674757) (lf 42334217674757)) (lf 24741763391493) (lf 105015911309471) (lf 1603340847549022244)) (node (node (lf 46732801155093) (lf 3244383) (lf 46732801155093) (lf 46732801155093)) (lf 8560081976655523119240) (lf 14832771277) (lf 132507057627309)) (node (node (lf 972865490711134356) (lf 3539327) (lf 972865490711134356) (lf 972865490711134356)) (lf 8781505959783715651750) (lf 53332287332377) (lf 2023543)) (node (lf 14966841503) (lf 1387137825643986964) (lf 139103053652125) (lf 3326221)))) (node (node (node (node (lf 872488965) (lf 3424537) (lf 872488965) (lf 872488965)) (lf 106113677910173) (lf 1107989974220161174) (lf 53332689952801)) (node (node (lf 1187857) (lf 3375425) (lf 1187857) (lf 1187857)) (lf 56627600613411) (lf 1613893) (lf 7047274537)) (node (node (lf 117110136283269) (lf 3424615) (lf 117110136283269) (lf 117110136283269)) (lf 129205167022243) (lf 16175079633) (lf 131957436268718)) (node (node (lf 981871590655615122) (lf 100067638165556) (lf 981871590655615122) (lf 981871590655615122)) (lf 91882494582086001678942224) (lf 12765570287955625000986) (lf 1153060609606910172))) (node (node (node (lf 13221601413) (lf 3178785) (lf 13221601413) (lf 13221601413)) (lf 8264866511433774596240) (lf 1126004372998078618) (lf 9445746397716005191888)) (node (node (lf 11879587985) (lf 3244363) (lf 11879587985) (lf 11879587985)) (lf 100617059360931) (lf 14564335815) (lf 16846266603)) (node (node (lf 10268893331) (lf 3375473) (lf 10268893331) (lf 10268893331)) (lf 130303739125925) (lf 48933972369477) (lf 132507192107185)) (node (node (lf 86322065875085) (lf 1572928) (lf 86322065875085) (lf 86322065875085)) (lf 132503030800529) (lf 51133398294557) (lf 141304157569248))) (node (node (node (lf 11342520453) (lf 3162411) (lf 11342520453) (lf 11342520453)) (lf 12013854883) (lf 4228341815) (lf 7315726435)) (node (node (lf 1220629) (lf 3391829) (lf 1220629) (lf 1220629)) (lf 57727649128457) (lf 1679437) (lf 68727060930605)) (node (node (lf 84628054144109948558278664) (lf 3391869) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 4228243495) (lf 990910679573102740) (lf 1666396739890462770)) (node (lf 6375596055) (lf 12148170915) (lf 139103053766869) (lf 3482023))) (node (node (node (lf 95117487743109) (lf 3473717) (lf 95117487743109) (lf 95117487743109)) (lf 2751766533) (lf 1581121) (lf 108203214782563847118798918)) (node (node (lf 46732801122309) (lf 3342687) (lf 46732801122309) (lf 46732801122309)) (lf 1400875) (lf 13758931085) (lf 1135037413930401964)) (node (node (lf 1269787) (lf 1245208) (lf 1269787) (lf 1269787)) (lf 62125695688749) (lf 15101272277) (lf 2023655)) (node (lf 35736342749209) (lf 99517749035156) (lf 9298167940976811278492) (lf 3260687)))) (node (node (node (node (lf 2483134469) (lf 3195163) (lf 2483134469) (lf 2483134469)) (lf 123708011454623) (lf 1531963) (lf 12986944728738600452128)) (node (node (lf 5435957261) (lf 3506497) (lf 5435957261) (lf 5435957261)) (lf 30239724199971) (lf 5704818693) (lf 132506789404841)) (node (node (lf 7822230218758660702340) (lf 3359083) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 26941055131685) (lf 1728595) (lf 62129856946225)) (node (node (lf 18143888236557) (lf 131953475846196) (lf 18143888236557) (lf 18143888236557)) (lf 132503030849709) (lf 14832853147) (lf 140754468831452))) (node (node (node (lf 7231862348606289805445) (lf 3457315) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8265006124671490523280) (lf 1564735) (lf 9445746397715736690848)) (node (node (lf 1543675923) (lf 3440973) (lf 1543675923) (lf 1543675923)) (lf 819750800968704162) (lf 972891882010476680) (lf 9224444023324234498218)) (node (node (lf 10671546515) (lf 3482023) (lf 10671546515) (lf 10671546515)) (lf 792728653582860428) (lf 51133264076869) (lf 9445818464107210014928)) (node (node (lf 990879889489084564) (lf 126458870415456) (lf 990879889489084564) (lf 990879889489084564)) (lf 1466419) (lf 53332555767837) (lf 3162371))) (node (node (node (lf 11342651529) (lf 3326251) (lf 11342651529) (lf 11342651529)) (lf 1351717) (lf 4228309023) (lf 6644342821)) (node (node (lf 29139004465171) (lf 3539285) (lf 29139004465171) (lf 29139004465171)) (lf 10920940888539839889416) (lf 5436448781) (lf 7315497005)) (node (node (lf 10330573015638421438472) (lf 3506557) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 12819243183) (lf 14966907031) (lf 2023603)) (node (lf 10805829783) (lf 12282388627) (lf 139103322218709) (lf 3547567))) (node (node (node (lf 95118293049477) (lf 3408183) (lf 95118293049477) (lf 95118293049477)) (lf 95119098552483) (lf 175926223028256) (lf 108203214782563297027211302)) (node (node (lf 99516339626131) (lf 3473761) (lf 99516339626131) (lf 99516339626131)) (lf 58827831877675) (lf 8707854109071898083468) (lf 7584211047)) (node (node (lf 32437673615379) (lf 98967321215016) (lf 32437673615379) (lf 32437673615379)) (lf 35737416605737) (lf 15101272217) (lf 16980599003)) (node (lf 35736342732825) (lf 30239992635415) (lf 6510338139) (lf 3457297)))) (node (node (node (node (lf 4630814725) (lf 3375389) (lf 4630814725) (lf 4630814725)) (lf 106113677893777) (lf 1414162721943142426) (lf 141302345490593)) (node (node (lf 3288604689) (lf 3227973) (lf 3288604689) (lf 3288604689)) (lf 10847144907794660253730) (lf 14295801989) (lf 7449976939)) (node (node (lf 17044108140563) (lf 3539307) (lf 17044108140563) (lf 17044108140563)) (lf 11068532859376786292772) (lf 1745107) (lf 62129722499121)) (node (node (lf 85837127537679366701088780) (lf 126456051843126) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 106114751766697) (lf 14698569883) (lf 210014640652350))) (node (node (node (lf 22541666230281) (lf 3260711) (lf 22541666230281) (lf 22541666230281)) (lf 2886000675) (lf 4362592315) (lf 876643)) (node (node (lf 5570256915) (lf 3244369) (lf 5570256915) (lf 5570256915)) (lf 1384489) (lf 1044953874766004360) (lf 62129722712109)) (node (node (lf 1253401) (lf 3391859) (lf 1253401) (lf 1253401)) (lf 1062946280693858444) (lf 12544200349672429731860) (lf 9445818464106941382832)) (node (node (lf 2214846491) (lf 1884262) (lf 2214846491) (lf 2214846491)) (lf 3557187603) (lf 68725718556749) (lf 3252619))) (node (node (node (lf 24740957921293) (lf 3457325) (lf 24740957921293) (lf 24740957921293)) (lf 29140078338083) (lf 106115691405471) (lf 7315431461)) (node (node (lf 29139004497941) (lf 3391835) (lf 29139004497941) (lf 29139004497941)) (lf 92919941079177) (lf 7315628109) (lf 132507057873069)) (node (node (lf 88520954912905) (lf 3408255) (lf 88520954912905) (lf 88520954912905)) (lf 16040452267) (lf 1108004269683425430) (lf 1859795)) (node (lf 12819095707) (lf 1387137825643986964) (lf 139103322218653) (lf 3227913))) (node (node (node (lf 253969) (lf 3522871) (lf 253969) (lf 253969)) (lf 95119098552453) (lf 141300197744817) (lf 9076870068535266394310)) (node (node (lf 99516339658901) (lf 3375461) (lf 99516339658901) (lf 99516339658901)) (lf 10994736874783114616866) (lf 62128917192721) (lf 7449960495)) (node (node (lf 10404369013426501148690) (lf 126455112319016) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 62126769446957) (lf 14564368537) (lf 2072701)) (node (lf 53330676293661) (lf 11437512784544503578646) (lf 123710025195679) (lf 3424531))))))
set_option maxRecDepth 524288 in
private def p2296178 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e7e3ad8751173b04d42af4b9b8ace08140a841dd819607725ccc6650e9215025cbc43708192e5609a840e9727039c2a04b9183f2055a039c07303712e3e1d68740971b1a6c3a048e1854a1032458c8e10f8713143e188b0971701e419f444b8522112c1fe4b898eb6126c2b88546970f0d6c126831283bb07740c84b8591f6204a436c9e9101d1f3643687cd1707254c3c34b8186160cf25bfc3bb14352df61e58410945308545144b7b826a10425bcc76d052a0ff25bbc44f0ed62bd657a878296eb27f423a4b738d1e0a541694a6d8e8e29b25b8c42d08561df40ee818e96df13ac57d4a5b840a296c3c14b5f8b9e2d7a5b6c0e707d12dae1e9845b085d2da627886b109992d9e0628b658b2e063a3dcc0850fd21ee445d850091171fbc494888a96c7076c5b0c0af01192d7e290854c96bb17f4292855896b704c40464b5983d211da5abc25707c12d562228474946328c4440495b92b625744344b5393e225321cdc39b01192d46082854a969f013424f84ba969b126c2a34b4b87620e740464b49815e0d6404648ab8f7222ac2624b47826a12a42af4b4587760f825a1c63d0cc52d064a587ba967f0eec1f38b3d941e1e0a59dc6ab0e1e0d941af842c95f31e5c3c986dd0dc62be259cc4a9158e08de3af8684846308c40438236966f026c04c847a966b07842ce860496671d1c3d04b3193c60f82597c26d13312cb62da8b2907ce1d343c285431657254c468c94711a12ca643687cd164f254c3c24b0f873e2c3a592c76b089e0ffa591c5170ab92c86412808d163f060c233842e904b0c1c412432190ba0c8258ec36105d52c6e28c85ad0a852c6637b8720962f1dcc2074b158952158a539c18514e52c4e45684c4904b119421647d38fa62092588c3cb07d92c3e13b82e2961b0c242194b0b82022c262f2851f0a912ac622e8ab0960f0754582c42f08662b8e0ec8ae296070e4c0464b018afe04040b24aff8ebe152257ec5050c712bee3ba8af98eee133257bc50f0b0218e257ac7a115e7292c4a64af185d609141764aef8b6a186a576c45b081d2bae517854095d30c2419c4ae78ec610dc2174ae587b60f640054ae386ba0232570ca8508f92b7e37b867095bb199448287cf10de0fa256dc27b07e120864a8882095b311f456bca8507d12b5635c873a95a70e8c372874095a318bc31c81db04592b3e1d182ec959b13b4275878e95970ab41744ac9900e229e49488a6958f12a43b7855e958b1b543c14ac3881e2b063a8842e957f1b3c551c32715461e0a55ec93712a92aee1cf827d05d92ae624681d909090a8e13b839305460b9a55bc2a507aa104255ac9e30cc92ace19b833909ea01ea558c45f01192abe1548aa7954e1184209c75708252ab647d895695570d5c554c1d901192a9e230840a954b1f3c43748238b6e069c41187cd10da23441f3874d0a85209e3eb88269547255442fc93710bd2a861cc808c953f24c4480c95112012a7617682eb048a0a2254dc27907d52a661e78a9784f60faa272c4bd097613942514a958b7a069a549c5c30f0d2a462548684951f200c546c94b102d216e4a8885a951721b44a3885c95130f4407983ec9407280c480498993120e7c1d189ac931326241d6898a950f0e7c13e82e287bf11cc1ef8a8593a62242541c57f01ea05a2540c94b10a117fe2ff85a294ff280c4104a7d879a0faa53dc50f097929e62c089ba94ef143c31c4a758afe26d2539c5230199240e4a3890294e30eb439f4a6f8cda1e7a41fc929107d29b6527847493eb10e44fa4a6b949623c2534c3d107d9299e4f8884494cb113c3d04a63810a13143f58875929622b23ecc8750fb2223c23b4a618bb2152252fc7790bca1e4a52ec5d70a91296e4fe847c91f323ec47c4a598c2a253e4a7895111e5295e28f855e94ab27ec4984a53949624ba528c3d101f60fb2527c79f147728ec4ad490f928e243a43fc7d710fd29362db81ff0c29292e4ae895a9493243c4a38960948f1de43b24a4583ba032c09e4a438dee1c8a520c1f708f928fe2fa879c947b258443cc94710f128ee4ae888e94730f8c439c7d710e528de28f8558946b21ac519c951101924f63a78785127a28c64ae894c945f23544384a2d81ea148c2a44a2b8b861e12514c2270119289e3ec8517144b24f43a747db810a010c3f489490fb5288e08683f0944316943c04a1f80e20cfa3f9c8a90f9302143e487f2943b16f430a4a1b84ca0f8250cc0710165285e13883e0942b093415e4a1384da0f82508c3bb0f0e0f8c507c9d512a523563e988d4941b0eec1f14a0b807202ca504c33f0676091c1894a07840a2802502c9fd08ed280e4a88890940311dc4ffc78513fb22444fdc951129d27e63b6863d04d20a54331867113ef23fc485c95d121527d63b68377052a11cc1fe89f3911e27c64ae887493df002c15c80c3082127b600289eb80120a124f4c9471125279e0d381a100c605cc0b889e5800602143dd894b0fd51efe00187bd8f7e1ef24f1c86f13c324dc48249df87720f8a44cc7d7113127764a888ce93b7172c2ed84cc93b3000c26287bd128a22ba4ebc5d70f1d27563e6886c93a7254443548638fd2252443149d188460cea108c221042202324e7c697055a0baa4e6c2470015272e14a86710e960ff24e4c29b0df219c24e3c4fb0b76186a4e2c37f08e9) (ReplayFast.packedGroup 6 0x24fe2fb88b50f8620c43e38641144924de363898082570f6c291812b0312033249acab1011a060c215492987b210ca493c75b0a9524863b1854c923f0ee41ff491d87720ff2341c6830ea61a1a48dc18d00152466017807a922f1efc36988ae92230cec47dc6df099923b61e089f491d71ddc5f2488d86ca30423e3c88d0f8d215e446885690872234421481d911a2072404c88d10111f9e44687e68fc322343f044c591da1312042c8ed0109000e4768002918323b446048df91da23aa3e0c9290f81237649489268a3b251428e48db928a236a41ec945107920164a28804914b2514452482d929620b2465c94b16251eee4a587ba9137252c49047e592961f923eac9490fa9213e4a4884e83a7226c0e9402191360082426c89b1099218644d8860918b251c4624801928e20023fbc9470fed1f2e4a387ca9173254445c483592a220d23fec9510ff91fc64a887f091072544441482b91f620aa3fac8fb0fe91fb647d87ec8f8b23ec3e24837926e20da3ffc9370ffd029649b80a4919324dc49a48c7926e2442459c95d1165163e4ae858e9053257441447f992ba1fe2060c95d01811d3e4a1874e918b25043a748b9927e1d3a354c9190d5122de48e86a89167245c3544839923e1aa241bc91b0d51163e46e858e906b237c2c7451d918e1472419c8cb0a3920c6464851c905b231428e44e3916e138a415c8b909c5131645984c4848720e412148299062090a400c83504851ffe41b82428ffb20cc12141d3905a074a3fdc82b03a51fe641481d281831fec06047f78ffe03023fac80101811fc63fe80c0814b1fdc05247ed8ff202923f4c7f5014902163f880848fab1fa404247d18fda0212010c7d500411f2e3e580208f8b1f4401040038f8a000a3e0c7c100051f1e3e3800298231aac395870e974f159c5d34b2187a62c82411c0ed104527e634789f896731dbc59c4ac387a62b0a4e4c76d1391302634d8c0897cb14845f24b4f8afe2d3a5c0c6e1170120961e9882495b70f3c56d4b2587822c9250ac35b14292d9e1af8c10836306c45b34c7b8dee31e631e867098ef1dbc254867e97a312a45e84c75900e10c621880849683000c5a088028ac3170c2b04c73805602ca638c3bf077a09ac3df47ef8f3e1c8c1b9879d0e4607441c384598fde1162637c2ab06cd21d62fd84c510ea23923ddc7bb000531b602382e298d7220c4a8895e95571c8439486f5070e298a444c89b111122064ae8880815f02bc5554c698e96198a633c139081d31961d0808c944b2574512439787520e5c0464c63861210b2630c77b085928660298a188f7b05ec00187bd103122b62628703115a252c4924c5f8aba1d7c34048518bea156240bc94b102e21440bd800105fd31763b9813b081d2f165e283e298b713c4279833a98b3283c1f44c5797821e1262ac00d0f7d314e02b816c98a30f4c3bd830b0859313e27384f10e79313612787649897063c217482f905e0212624c0cf02c9311e378868884130214104882f8fd225244174c198112021c236456181da30622adc55b0eaa1582622c76f09521582445c11d007205923f7c88b010910c649487ee885710c43ae842a98870e9c10f8a1898830ee45bc4c3f8b2e16540da807715c916562ca8597085d28662898a18987b01c40da45f1832617c261dc4a90ab1212e1f2884b05a530e65b9884b07c930de3a485350cc930d6097855c98670aa42064c318e7e1d042788c2f8d561332616c6f10f3d30ae2c985910ab130a627584e7096928fe3788a3e984f118c230808c984b2f543e683e098470ee450d4c2187562a8260fc13502d5307602880b298371d0c33145f38e8a14fa2f6c5f3098e17b260ccb2907c5305e08e855c982b04742fa855c98271dcc3b24c118d660c42607c27706120cda606c30904a9302e0c281b698130ebc603c05505d5301620382ea98070eec1f34c0180e208640de47b792921edc001489f928a227a5ffc3450e452ff602b82ea8fbf25143ef4bfb8c921d925b4c75b0f261e442c98b6897f3157c2b08bf78a4a18120afc0ab004a057c02c4bf5873e12125f9c02707e52fc61f18a2f0a7d2fbe279807a97db16f43c248b5916a13125f5c3cd07e128ce136869305b521ae2b380e70b6a055c519886a974318f43478b731742198a5f4c3b908012f9e28f85710a912f962e785a297c717642bd854e95531044207836115512f86359873a89631574258856297bf1d8c1f84bdd8ebe1a225edc43708292f661f787630a952f5e47a861a97ab1d2c3c38bd3920a198a5e8c05709752f3e2da853e979b0ee41f04bcb824604844f24bc984da233e1dc83e490d721ac4678bc787ca2f163a6853e954b17d42b1484b954a212a5e1c78717832cac29f4bbf851e19ca5dec78314aa1ca25ddc48317730e941ca808c87170e2c431c86301092af60fc861a955b1e04482cabd1209204e5568812902b1b1c3c1480f928e203a3ebc7d710291fae3f58084946b28d40ab4bb78c7a19ba5dac10707d9278e4f183e6976710dc2454bb1821a0fb25d7c1e103212eb6449887916f11f3e3e7884a97570ab42064ba985e627624f7c75d0ea2002406189ef08220d842074ba783f203842db861b0a7e1c7c3a4866293d327a416d4849928e21224f4c9e910912e9609c8410915f22bc2624ba383ee11da5d0c901108d)) (q (ReplayFast.packedGroup 6 0x159c07085b70a7d33861b082b899bf00240038112994f0f2c1f54ca186c61c3a64ec48f0cc92aae1c28aaa97bb169c2d988b495572d1451dc9d3112210fc23a49c7887e11d447bca3b0be5208e2fa84f90c692046480893114851fa637a88ca8be71da437b879e80c301844e140658eda0a54347863d0ce501864d485f3089e019403086bf95f22702271c4cd09c31ddc3c944938dca1e5a030c9b512de01844dd87930f2e1dd43bb84cd09d20b362ba863880cf2f941f24061814a019c4ba80610d721e5a052ccab131901964b789b5135e0f043d587a9137627043b5856711da0b34073806500ce2dfc4ba886910e201845258b850d7e1b443d0814304cd019607383c111da159c3b584e313e222045258b25123a1e843cf8121051a17dc37a8065007e0e1c10184ff02861fa4406881113a602941f284e1002e2762032c5f70ed624741468b25024604841e08caf04ce18241358065092607e441147e9870e13fc0a1880d1022274c46483e5058a1ca2304c0850862215440d82ff02f61082271c0e707ba0f044348b2f07c90b364da896f135e1eac4dd87a913822aac03389750d960182133c5f70bf2298a0a1c03f0406055a033c5670ed60f0407081f90b6e271c6508151193a055a030c37b078223b42b3876b059a27c45258b2507fa1e843cf8121051a17dc37a8061019e03940a08143037a32bc3e3805b09fe22d405285b311ee186a030cb250242159c0308caf04ce019a030c37b007e080c27f815710220294030805d13b1019e5928123195e1f2401e88b509f616cc03384930f96138a166c37b078223b43b582cd019e035407281bd036e016c0b787e910ee220c21082f305ee1f1c3df86088fd32c946578141028613fc3f4460990f621e44b087a10bee17e445a87d109f600fc10180a4859b24bc405837b078223b42b3876b0c12099c12c8cd5040632bc5e58879192a258416687a10c1e1ca2555c9af13321dac3d489c10f5626ec1e0898d15561e543ad8751199e25d44e389f114962de459287a1137e04742fa8b14938f16dc0fc88ed0ace1dac40588f1194e271c30a861b10f217dc4b0879f0dea17e427f8a62955726bc3b587a913821eac4dd83c10d72337c55589f114962de459283fd0f421e7c4df811d051617d4378876f09522f742b14aab83f203841e088ed0ace202c304815702a209741378aaa99bf26344cc8ccf12e933560ab8151155700fc5e54609925e23fc46688450d260f0447685670ed63354334866310f212443a489610a7e1e842d385f90c122aaa66ec2f30c8a20a266dc03d05ad030628d8121018133661bc805f064d329e2b381f9194d335e073826d07c933563498669092e32bc01f838705b5334e28d853e99a31bd44ec4ca58b1605ea476c76b05221bec1fe88dd947a1e7a2f9c9c3136a25bc4d484390be6039c50689d3112232c423a8477131a0e1410289c113761b943d387968be726a44b789b5194a263446e85f311da25d2652c9c3133226a421c83c107ea25bc54c8ccf194a25d41418ba307d60fcc44788950ec21d5c3ae802b13e223243ca8b790d721b944df89c109520e1434987230de21a2415b835506b60cda667ca99199a0fb41f981bd0eba0cd43ca4ccd8212332e07b800a943722444e98a1a9993039c1f14cc78f3e10841a68cc58d4e330e042892b0e0533061e880f707d932fe0908150997b13ec5314cbb894a156a646c6a70007000c42a82fe91bb10e4658888f149622044f88895087232341e08b790ed62c943cf87a10242048c46e4a8f82f62a3c0934cb9895219fc65bc75f0ab123760c98377196610640b7858b05ee06e40bd805b10362a3446e843111ca1c0c01f8201014a13fc2fd4cb586ee32cc23a816f112206e442d805b064d32ce1bb84750836220c4484cb186ee11d2657c44f0ed60f045928c9b07f932966578565136a25bc4d4897513320f0421c81f715322e8c005888f112e0f444f888f907da2de406480c3137e1dbc2ba84a91376158c2db8ca4995f25bc4d4897513320f0421c8a991746002c44783d113e20fb45bc80c9018632b656389be99571e4c3cb87750eee32a637484cc994f03840ab8151007a00fc6478c9b8522326a652c5f50c2917ce2b28377135225d421c80e103ee11d4447889111262774407857502ae05444dd8c9d0b6e17ca651c58b0f7932861e0880b101a27c4440882107fa32340d3828d00be279a64fc2f113c9327601f803d078227c444083fd191a326e1468bca99331bdc36589f8992f09a45d04c9582a6202c4f88b2499230dec39448ed86ee07dc23e888f149627c421c88ed137e12a464a8c910ab532562fa876b0f41324e1798418992304745924c8f8ed60ff2646c3c105e21062645c071066d32263ad8548989304746244c8787a60c2413b82a504aa1d4c208840d02621194046805107420b8a642c45b1906120c1ca8bb902623202641c39f090532061e9840b081e1d443b8842d06120ae263fc30918c2133263ec511016530461dc891f07c62f964e9887696271df42d14ac18efa06342fe85a293eb014c28980b292bb061c3be8b6a92a30ef41df87be9297252462d833b09de15324a4c4f109da153248dc77d123610ba4a3c18308ce10aa2ffc0470165062e290877d031617242ff4945872a0e9449a49438c7e28924a0c7571581) (ReplayFast.packedGroup 6 0x81423b4d57887e35561c284749aa70de416d4d51807e07d40ab4d4f88ae11543f54d4d92a222ba6a5c25d0cc535261de83bf04d6351e3df8cee9a8b07f430d4d4384ae0b4a3f4c7290fd213fc3f54d4183fe11da69fc2d300260b6269ec5a70c2934ee26984d10a8934e61b987270e520d4432f82d289b314fc26c85409a6f1eec41d4d359a5e17ea699c519144934c60f7843d08ed10ee1b8843b08e91f9669487e502a134be28c85850a7d34b60738a0c9a5714642d385f70b1d2d0628d8b4102511f960e787e49a53070c0e287a0841b20bc1064d258bf21f923f4c7290e4613ec3f44d2188a2345e37d879e9a17125c3dd4d09947619a424888ca80c301844c14d01834e151402d848f006d33fe3788680988f0a2c6234ce785060fca41fc76b08720f0423b888f13e222045258b2507fa106420d8cb50f421e7c090812306a208fc2c5817b053e20fc40d4cd781ce33ea667c6c9115d32d621f85f280c301844e14ba788c62d2a1a7c4370f3d047e21b848280e720f4150406180c226a4039834f1382047c57c46bf8ed226fa1a7c11f12de26d41a78ba70d7d32ce37b87690f391afe4cc87970d720eec073879319561dd43bb898d19ae1334132886f099e1f3c42f88c914660c7c349803f05e6340439486bf0a022304420434f823e0d3c5d3c37b014922362548688869f047c3cb86b9136a25bc2b3871513320eec073888d19561dd44c68cd7165e1bb4438886f0d26133c5c288d50f9e217c16d814313de00f467f8d08823f25bc4da899901ce047c4e087a90f4e26bc67b89ba823f26d44b789a31332039c08f89af0f5626ec1dd888d0eea1ddc3c584cd099e159c4cc80e7165e1a4c1f2887110de2e1446a88f913c2050c5cc89ef1476123c45a834f06f60dcc5d3898d04ce1f244ba807903e213dc27c8618869f0f944388b85028621bc464886914961d443ae884b05160d3c0a8811d082128ee35d863f0cc527be28c85a70a7d0d3e0f887c9069e1bec393860f0f4527ae37a86bb0e4522364da896f0ace26641dd80e70f2a1ae4597869307ca21a4438886f14962e1446a89e102862e6433184910e861d2431e863f0c8214fc2d388b510861afc1b982670f921f9622987a08d7f0f9443788c90e46212c1a882a0823f0e1451d8a0c80e7047c35f89a9023e1e4c3ba8777099a1d444d183cb0f2e32ac35c898d0fca26bc1f683eb006201ca3f2c2690d260dec21f8d2119622244449885b12022124193831f0cd2198c16982f305e200643a582a1196a32cc41d8d0b12e9047e4d183cb12de26d408f89af0f520fb41f589c100621f9444687510eea1ddc266807393d60f2c6668245081a104461381dd00e522361e583eb07da1e543b98031111a27ae4f58112911b1ae412b83cb199a092c1228765081a10443498437111a155434489bf0be618f4673895e8fcb1eac4dd856707960fb41f580310f52270454c8ccf001625d406181f90b6e1a4c3f287510eea1ddc3c589ef0822103c26682b508fe309c03a8a088fcb0f2c1f683eb00622a6400580c50192095c4dd87950d721b8437484cd0b4617d430a877311e61d94480863b0cc5047e4d183cb135225bc4da811f13821e9c4dd8205087e1f944c683771a22223c4488893112e292c410885b13ba2404407884911f21dcc69289751a2e1d643ba8777099a133c1348d291a5626fc3b4868f0f3e1e8416d86fd0e0200fc1334d2b85661a545484d29999a0fc4693c1bd005a0a1268bcd170f2934962b3820501c216dc5cd81430342069c30d817102e601a428181291012230a68bc7a713761ae436e86e3099a09a46928525064e25d43b2805b0c7606f43318ccd0d1e345632489be8fcb159c10286e50f2a1dd43bb84cd199e25d407085b71746224444b882113ba23e40d385450c36016c24784f909ed047e4b789a3135226d41c286931a2a263468886cb04d222444498895112e216c480884911920c9c18f86630cd20b4c39484d7012e0bcc178874b0e9218f424b82a1107621043f287bb010a01ac068811e9a2b1a4c1c2871512de11bc1e589a9136a333c4ba81f71a2e11f444788931496212469387590eb61dd43c587b5087e345469484a90d121bc43d185f50aea1562694c28b056a0acc169831304ae0ce419e80a90769349e1c281f708fa225446488911202223c44083150d261e5435c86e10dd21c8c2668583087e1bd437d85250eca18ec331866104ba09bc24888b510ae1f1c17f83c90831349607085670b6e338c0d086150a2e05bc2fa85a29a47022c04383b49a4310fc68fc6f70be6347652987229a3700e40ab4d1985de0c8a68bc7711a2b271c4df4d13950a0f82688c43f1961343e21f8ba29a1b1994484890710e623541f2874d1725342e0b987ba99ff09945b6886f10be21c466c8327063e01a40318cfe9a130c9c18f806b05ee341e45587e29a0b123424384631771340e21b85f29a031e5c35c8a4299ff039c1dd82f305e20bdc45788b50f7e1f2428d811f82e6047c3fa4cfd950a11d267dca0d13a6224467cc43f08ed33de21f8a0d040a2a1423b4ce599ca157a67ac769114a254425383e50cde33ce463886e99e3099456c4cef888e11243e84ced8c7a1a3c3314ceb8a0622ac45d4ce984d2198a4b8c20503ee25c2673c9010cc52a7e54f872299cb04ec302855899c7))) (q (q (ReplayFast.packedGroup 6 0x5b40eb81689d870ab4175816d02d2075c1cd4add8a92151c067848f15b93b061a3861b0c2a028c0e887d09d7f20f43e84ebd86920d143384ebb84c609d44a887bb1d73035c1f14eb784c61efa75ac26d0cd13ace2f386e30f290c4e19f83370dbe0c4a754c21f1d513ac6382864718ed3abe1d682e49d5b1c1432386809d570e8c5c54ea9841e023203ec1b7036a13cc03e4ea7813602743944de38952378a752c0150fb52bce579879e9d471b143c14ea1840a11f268fc68d1a3d39c62da85671ce13a7e148828d13c90b0e1618152827b079409e4e7b87c639ec3c24de79bce19ca74ec2051d37159c2da86149d33377c3f54c318b2230c2535c7a114d6185274bc6c104ba276274ac10d14c1347668e879e9d27054c748c0d501ca1eea747c5ad14c53a360868bdf14c13a2e6ef84009d13033c0a64e879cfe25643c24e85852a11143b5891d10ee274c5094e7f87722264439887f1cfe11d246ec76b0d0a19fc14586f111ba2472741ca4b0be53a063c2878309be16a44574e7f87fa0b041f04e7d8706081c23e4a498dee29225d6c445175a1bdc1c28a6c946b28d41f44e7b819e16942a44e7987d20f8473bc0e312a139d63f587d10f76254406983e29ce71b1c1368a33108e274c4808c6998d20f825a1c6c704da2d0a726c21f041e309c7264e7181ce1e144ac895310e623445e24e6f8d8222ba736c26d1baa19a2735c69304da0b4a734c7eb04d6096c1df87ba9ccf111c2248a629ccb123c2a64e638d7a1e0a730c6fb0dea298a638c3e918e20f8a52cca590f09397e52587a09cbb009401882e89cb700a401a82e89cb31ac41894a1d83f22872716c6c10f05253e71688f28f13253c3c44a498be6292433a4e578aba10441b081e708d12ede34687690dee2eda63dc68d18f539564e983e89ca70a0c0054b9d8ebe1d4c5ce4e518f0611145024e4f891e1982726cbb90909392e2af855903ca030c09e4e499c6235625fcc55b0abe2fe43b181e718b9391e13e83ea9c8b1f543f1806a9c87111c1ba847a999f1aec6674e418a3e151a71fc0ff07d938f632387649c7704142a5802902d138e62e785489c6f127c2a34b51893e2d4265ec4ff197938d63a486669c671d0439b83590e2533b61368cec9c632a141f14e2f8d961c8a509c3b91425261e65589869c5b277429f4db7840a11ea08dc90312662c6208ac115000a046a550ce2d1b6e309c1078aa1090938b610f8e2b87561232714c7750f21389e14a884a9a1b039c6864e25944a21a2711c38516a92eb61c28445175a2d52710c1f902a1387e5bc89f308f527a64f4847c9c3b1d8c2a44e1b8eea1d9270cc5710a95385e2bf854a9c2b23144a944438886384e0f984769c2305ac0b482190231383e0708bc18b862f045154e0d86fe1b3c23c8e0b93fa1e0a704c7450a3619cc3dd88a3094d381e28384f69c030d6c7004df181c637c40ab880d13a627741f2801f1725381613a83e49be3004c00a8df098c70f646314e0387b606142174dff8ed603b46ff4e01849a0c421cdc3af073537fe2228c109bfb0ee422283fe9bf709f453e4df984fa329a6fbc031022537d624784b69be70f2c2064aed87a62bb2686c26d1a1a1d2c3a48df195d60f926f7c90b15bd2e5e1458b969a1b09b468647f38ce219bc14987f29bdb1d1467147f38fe6129a6f5c1d7027937a628784be9bcf231c43d4de5807a03740ab4b5b984e103420782b516b536be3618dae9bc71dcc09a8a569bc30f541eb800a9bbf0f0c1e287ba9bbb041c5f54ddb8f0629543914dd9874e12226ebcdcd0daa37564f089550f05374e363826d1ba31e0c50783e09b6303842e18db11455373e1d3848c9b9b1b54674436386c60ada6e5c6610e9214f26e4c41b0176371e20c841b0d4605ec40e88b4859b1eb41664dc58d9e0dec5de4dc38272149c5634dc18ace16d46d887809b7f0f2c1f74a41870a29026dec3d1079e002a6ddc56709fe080c5774db982e207ac0d04db7984e121a665c3cb194e0fb4141827b19952f3e2b38bce940f16d45034db58782113c5bc8a3d0be536ce0ba8d2a9b63254c4688544859b143c1664a5b86ee296a50fc3a5143d367e6c38d9e9b5f18fc6744dad80e206f221ec1c702f507060e081cf0c2906fe21e81bf08ed36ae5408925924a1c0a1e4c3c90a3622e20dfc1bf083536a61a488ac9b4f18fc330444b8782112a226c3c1024611326d2c28b0819368e45786410f7d36864658d4f1a2e298a6cfcd9d14c607bc22484769b3b0dc422384749b3722bc45284a69b332a043f54d978d2a36563b8864905661a026bacd750905364e48089dd092e09bc5cc4d918782362a6c7c69f14c5357e6af84189b1b113c3cf4d8b889e1082433c8670721248e26289228393107c20c81c902f5362628c853c8dff1bfc3cf4d878706080423e4d858dea1e7a6c1c48318ba2ee2458c8b10b8d36060e3841a9aff16fc36687809afb0e1c6bdc0a10e5135e61e8800a9a9719046a54b158ede2c526bbc6f30cdd35d650f8c26974f12345d384869ae7096414682d29ae30ff464d83fe9adf08043e84d6d807a09bc16d4d6b85b608ec16c4d698d4e0bfa6b3c03f1acb0a8416c444d889a0ffa684ca3b1a121b244654d6381aa27626b0c6c90d76197c45a87c70a3603542a04d5f87921efa6aec5f50f41356e3788c769ab3) (ReplayFast.packedGroup 6 0x9b44cb4fe1866a297c7f28ed1084a3f4c7f04fe793821b1c4e14fe194be3f827f2c007161a0c2419a80af1fc70cdc48882571fc310dc4e189c1137e3f7e2f9895f12023c1a7eec5d90c613f664cb8fd913593f6e4ca8bc9133d3f664de8e8513413f5e4c08d1f12fd3f5647b8d549fa70f64184842d0866077c19a8007161a0e5c4884ed18612001c58681b91252178c26643358612001c58683d900f201c42668ab10c9624a43bd81df164211ac7688365066a1ada7e8c007161a1de42f28f6d0f29244619d86e712213f3e13d8a22930b26144c08f1b12fd3f1e1ab8fc69f9b3f34347869313793f364c0868d12fd3f2e1dc8f7b16f13f2618483d91da20cdc7e3c94508d53f1636386688563091412682b1191624d27e1c49f0216152a7e0c0df03ee2b627dfc475150a284a7dec79109e21e4a7ddc44f191d3ee64fd87849f6f0f341f64fb581d225427d9c7770f292c360c3877d15ca2c32764c0e71c0a3b241f24fb181ce14fa6c9c0e51b253ebe06a8cd29f5b0e1c1b982669f571eec7d4c83b05413e9e22e842a9e1b27547864f8d8b6a3e327d2c18703713e8e2da85449f430eec79c4f9f8daa09a45514f9d80ee0cfa1a9c7a106a61e727cdc203007e05527ccc08512553e5e3bd845d061a10b27cac84d05b53e4e2e685dd09993e464ee8bc69f1b1b541388f8c92531dec4944f8f8daa1e1a7c6c7cd18053e2e13d800a9f131df40c3842e98c31ac46304f878dba1e4261ac52718693e16218880702513e0e6ac8e5f111d39de4e989fb07d20f8473b8e80905f09ac12d87be841720bc1054f818c7a1dac14a868f0ce62454487887f12c23dfe5998b789efb0f64324827718193de63478f789ef721fc4844dfd8ed637f27bcc63d0eda0a545e48cf30ce533fe1458cfe9eef1b9c47d4f7586161b7c38286b69ee7061c5894f718eae38fa6d0c76b1b4139ce3498e72968f1dcc5a340c181aa030252ec51f14b928fe3b78a3e9c131d247044ec38d2e3b0a69cc6931a712a463b88a9093971db44e54f4d8ebe3d325a1c69116853dbe15f806099cb1dcc6724c7f87b231fa5a3c579168d3aae3738eaa99bb0f1c66e40c1878a030248dc77d123531b61d08c6c9def1dac77b4ac18a4e2b02583c087160d2e963b98ba49e871dcc7a14eb18d2a3ac27b6c6e119513dae3d48492825703d4095491989de246263ec07118f935de28c851b0f8e35da7b4c24d057135de45488b5094e35da74cc03f007a3a62033c3b901ce019c2004f6790fe1d3a5abc9d316ad3d96081828107dd3d8e18584329dcf1b843c847d98fb2247221cc4391dcd21b643681509ddb0a141f84e4f9c9e151a009c0130cc91c7e38f8eec9ec3224c23d4f5f8d8e39b22abc51f13690ca60378005006a009c194832f085e02cc27b81ad031d15462ab8551096d2fde0f38bf69e17117421982470621246e0c683db00120014265891b1e1610ca7aec3ab1ddd3d6e085800a9eb3116c1e9840c98db09fc6364f538d321dc415684a915221a141d583991ea53c9e79982e504ee002a548c2ad0d323c9c5484f578bee366a793c7610ea60ab434c8f269b4b0f4c6d24f55921e25842f94ec984c63b227a9c7611ea1046e365811b1e8d3d466138c5d01193d3e1e982a908ca10327a6c5470a9200cc061800a9e9710347a4c7630ab13d1e13886cb1e01011e1d5804705d920de41b89629e8b077c2344f438a4e04e42b14f41830a06ea740ce2d1d013cfe20881e308193cf60f385629e7700a417149e38d9609c44f18f009b971e1c4a988d11206372a79cc27107cd2f7e2918bdf1e6f09e4140800a9e6b152c2a4848f0b4a2ab4330478983f216f43c4861a9e670b9401382ea9e6309fc17648e187aa238278bcf1718ad3cbe03881b89e2b0eec78a4f2d8d9e1e0a795c48f1e5313e401c84b89e2b039c2da8f149e4f10341758055184d3bd63b486f70d8e1a3468f8723086e24bc206890b05163bd252ac6c70b6a1c8c52a8780947f12a463b8a3f0ab13c963b484470e021e7a4a7c1ff0b6e253a68fc6c71a3d2a6e1e78a9a9e471b1c6ed4f2181c2170c5e14f1f8ef23b5a78ec4ed09453c6e3638dd51e0d3c6675484829e2f1d3478acb2907cd3c4e24183671d513c46209895e9e1f152407d800a9e1b254c5624f0b86ba0c42784c45b09093c1e3638f009e0b1dac6a787eb1e0717e43d04f018c7a1a34331494f929e185277ec6c71df93bfe3b48c7a9dfb1e0477cc7691df1204e409814e9df71aac3894ef98dee25344858ef49def0f0422784049deb18f434686709de7371c3c14ef180ae0bb2777c05505d93bb665e871d11653bae1038471083208f41a189e49dd322bc17d87d094bb15bc52e4ee787822de45a987849dcb0f4c2074ee387aa0acc2084ee182ce00940b54edf8052128a76ec00500120a1a76dc2e5015a0ba2632c35718c92e961eb8ba49db3037c1f14ed7879a10ba209c9fb0f0d102e209840a9dab07545b04ed38dc61b7426646878ede1a6425486869da30d741b082548a5314a406285a294ef15ec53b4bd9893e2f62161c2c308013b3e13683bf01a60f92766c5411d971d243304ec98cbe358428c85408b5716ac2fb86149d8f20c45124da38c7e368a737c5b10f092d6e1f483e101ae03a41de87850f7e1e0c2d885c51cdd22763b88b5a8f6f1edc44e84989d8b)) (q (ReplayFast.packedGroup 6 0x60c5818c7f086e3f445ab8981081225ec4a282b1066e25fc12b8fde88130cd4184896b04f60cdc4a283d90612001c58684cd0c9625ac13d825518fe0cd419b83691252060c5ab89811fa23f241ec82b308123bd44d5496b866a0c245ab89810d2625ac4b6c257066e2514136899092d726045ab8007161a31fc21b8fd112d626441ac8fdf135525ae4c08007161a133435c8335061231fc21b869d1fa225244a282b108b62ac410f808f12d63c047af8669133e26544d8874b0e86125c2488ed110ee211c498895f1ae2282c3d0896d1f5a25f44db496b91fe292c4b585f3132925ae484887311fe3a0c4cf896b1fb526065ab8007161a133436f86b9066a0c244948183160631fc21b89ad13022514158845b066e3f344de89a104ae09ec31e89971f96198a5abc007161a133436f8b57066a0c244948183160626047e886b91996265c1ac89bd1bab37546764ccb866a0c240038b0d099a24a40c18c7f0c9609ec6658fc896af001c58684cd0dbe0cd4184892903062c0c63f864b1fa22d5c67e833306b225dc13d8fc899fb1dfc67e8e6d84ae261267ec43706120cdc1b48fd6984b3f5460dc26d13292d5e0038b0d1fa21ae463f84371fd5100e349826f092e3f121fdc4030e8e0fea49bc58514c50d667e8833306b224dc5ab499d984a39b459e8a1307d214ec4ce4b579fca270249bc2b1066a0c240038b0d1fa624443bd8369072e13340c186e708560cf421b80af04ae06d406789af19fa0fa21acc2b118ca0ccc0038b0d06120cd47e8897b12f20ee41ac8fd312221dec1b484cd16aa1b9c4488b5706790d666328239126e26041dc84450ed639443c1894d12b227c4525889910e637f41fe879f1a5211d44ef83e1016e0d441c4801b13c90cce63289830612251c7f7839713823f4418483d90c920acc12a87711fde0ccc4a3839706d2095c60d83591119293e5278d549fdf001c586830907b21924159833512220cec3b884a90d122cec7f78365081931f6355888c92fb014c63e49698ee21fd6159840c8563252419a8309000e2c340048945066e09ec15887f508b6321463f811718b606f23facc6513063fc44be8309066a25247e88945066e09ec4b486070562095c19d86b9133208e44d188cf077226d4434887110de2754349876b14961f3c4f089531afe28ec7e287810a62125c2d285ad0372342445a816f11ca1f1c3fa81251b4217ec1c387a107f239aa7f8c007161a0c244a28335122227024bec309066a001c5868fd118ca251419b827b12220ac406781bd18b631fc558808f1306270421b8999134625ae1dc8693019e06f42d2833704ae0cec35c87811da2254c43b895f12063f147af801d0e863fc41ff80b70f42073c74f49698562001c1848335128a2c347e8877f12221ebc24642b1800e2c34184894518ca0cd419b827b122225241588fd10446086c754845d06ce31fc37884cf138226ec19b825706761ae44b5897d12ee3ffc4b4496b866e095c19d86b9200225ac34985b514aa1e044a689531496240c51d8f5f1f5a1d0c3ce5001933226d47ffc0e70b6a159c5e3c78112b2254c43988d1178d3ff634983090f06374c4a9874b12063d7a60dc6930d8e1dec62886b7086e1bc439189311a3a240460d4ffb86120cd419d8007161a3f1c63f4ff99f8e10b27e8cfd11fa61de44e14fd1800e2c347e88f6d13853fde349881119d93fd627881b89fe702b402c4ff18e961d0c1fe4fd19fa2270a428c90b14962edc65984a510a13fbe3bd870e9fdb27c45258dfd182b30543d0435986b21c3a7e8c7791fa21e52255c4ab0d113f461848335067625143bc85df1f9f1ed43c84e7381ce25ba5ddcb7314ce3102505c33b066e1ae412b872905b613e4505407380e633ba4a4cfd113860c2419a8e7306761ae40038b0d07b23f3c5dd8c65122225244c18437133227043498feb135e116c55889a3011e087c3b583b911da3b4443b895f123a247c3d0879f039e1bd421887c911d23fb43c0895912a621cc4818bc91d6a007405b8e9e9fdb073c2c288b50b7217ea768c9d313f62f243c080cf0b4a06f2739c3091776252421b8c65066a260c7e88945015e3b440ef83971ce626bc4e08fe71fd7382c6aa49ff93fe11d2739cfd1138525265dd8c65066a260c1ec8fcf000e2c341848c6318fe10ac3ad81831ce609141598337067a0da41cb8949019e26641458b2f134627041dc8693109539ce7e889c307b23f3c4cc8007161a0c24215818318fe133c5dd8c6513063f4429582391fd60da41cb89c11fce1a4c6e98e731cda0efc00a87b69fd7318c0038b0d06120cd43a88bbb18ca260c1ec8911138210347f2cdd31efb0ee44d14335800e2c3403c833518fd31961538f7c97770c240038b0d18ca31fc215807903062eec58189829fc70da41cb89811fc31bdc7914b03981e0e845814f5f86760cdc35c82570cc52eee1848c650856060c6318007161a31fc2f1875b1fa20f647e78999137e270c3478bbb0a9a252c24783971ebe27025ddcc63000e2c3463f83d91f9e2cbc7e889c3061210ac0c180790ea206a45dd840d1e3609144e08397066d2eee4cc89a31d0a2eec4d74c65866a3f440038b0d06123f8c6328309066a3f4405789451da210947e987b098cb0cd452f8fe51da2077c7f08c65181d3f861ec8fcf1fc22cbc4c14fe99302) (ReplayFast.packedGroup 6 0x38c620d89a89c37127428284b4972f270c71884d30ed61da43b389bb137e268c7ef8b97136a155c52ec54714ba00cc6e184a90936002c5ae84cd07aa192470d4b979fbe1da44df84d313760afc09f87450e8e1d9c664887110de275446a87cf11262e5c2478b9309522d747f189c10f4e3ac476986950a1e133425e8741093a3fca7f1c38508fa052c5194b978e8e33244ea889310de1f3c3b589a30ed226fc26989bb0ece12a47f089c11aae2e5c1e989a89fc31a5428784b4972f0e147358b971aa93f7e2698fc78aea26ea5edc3d317b538c67e389c30bb6172c2ef8769137e13344ba8e311d622702718c74701be38c45204fc79376134e3b587690ece181c26985650ace33964df89a30aae26d42548fc7146e33942cd85910eca151c2a480331bc1134e13684d29fb708143a28fb111ae234444c88f51fbd134e10284d31fb53f7e30a879908f53f6e3a38d1308f93f5e3a38dd289a7134c7eb4fd9936a25d42f289c289a708143a383e110e2275447c88931ab21e6430a84d30c313f5e1c1838506e208143a383e110e2275447c88931ab211243cc87d50c3222ec2814fd58ef21e527e9c5cf0bc213327e5c9c3131a27043bc86e50f293f261e984109f8f19243af84a90ae22b1c51b8ce50b223d327e2c83d19dd3eee0768a0c972b1dcc1e98b949f6b0e2423e4d4589fe35127cec21b19053d7e06980e30f8d3c4e31e868d0cc13c2e3468fe0991f0dfc6474ed18476279275fc077037539b6785842e9c7f0a5463d4df78ee610326f7c21b090537567da83e89a473afc150415f82be12da68fc0ff162133f60678bc89997148c0054cb78d8e2642647c6cf1bb52cae595878098ff03fc1f94c398c8220a2612c24d056d306e5368a1b08e92eee4978931149627ec3ce85850f092d5e3dd86fb1f512c3613283e896071dcc5ca4a9f8bbe1e5a54bc3cd1c7d290e02087df0fa1282e1bb8b7293ff32dc34449e9840e1f224dec29507f526e613f8f9c936f09fc015833e936709f41f949b187823eea4d6cca71bee2c424d5c45b090d26862038688933f009c01a84b8933b09b416b499b87721114647499595160c7a4c8ce0b16a905860b0802500b126161e28121080125fe1368b3119d925ee2f389778ba613324b6c3b91c9125ae7a382711661251e3658f470d1a2a7a494cf47120624cc388c68d0e1b1b2c1bf8a42884b3cfc7a7808c857711d44fe8ac485630f6454b82b106b22662158c2bb12d60ac219ac1cd02a10ac67e8830905760cd4158894712da1324386871112f6109421b8c630ea210ac58184cf12920f644bf892909e225dc19e497f86120cd47e882bb128e2c0c158896d1f9a25ec5978fe312fd24a61b48fcd0efe26144948369132a10dc4c881bd019e0fa44cbc9d512a620524c8ced506aa1032494c929047226cc4cb8447089226444cd8ad908fa27a4067801101b622440de87bf13f6087474089b8933707a40de80cf07d221bc4ea8b3d0f9e254c36082db0f0a02647474991800e002408b899103d206f24c8c9291322265c4cac9950d8e20464088f0093232b6423e889113a624044fd83e10f061e143a586c70cca14ec4d94929935626b4494899092f70c2419a82b10576251c4b68425086e318c3a883d9066e25de122840c92db0e5c373833a884b0cd418482bb128e2c0c15884cf09923f444a4870d0e2210944b5c27b194d10963bf8425130a25ac35c833b06d225b44d58d1f135925b620489b3132e27fc36085ad115e11d444889d307c20fa40778950884b095c7f48337084a30944b6496b8efe26144b58feb137a37544cb471188b61c424b5c9ab1fbe26b215dc2b1099225240038309066a002415d894506760cdc62d86e709d209ec38687111562087c05981bd00a6045a388c309066a251419b82451e250aee1588fd106120cd415d871112d602bc4bb827716060cf40c18ff492ef1c4419a83091fa20ac415d896b015e0da421b897b12f226741cb86e703060cf40da827b019e266c4bb499d92d60da421b8fd6933711d44c0ca8513bd25ae1848c0f06761b9c67e471185760ac47e8877f06120cd42158183160625ec4bc8445084a0cec19b86e71cd910961b483971fad0aee18483d9057e1c444b582bb084a318c2158759030609541cb827b1fb125ae38882bf05623f444a48309066a0cec19b86b90dce095c13d8fcd133a265a212c711057e0ac4184833506d202bc4b58425067a1ae427886e7037a26f44d080ff1fd22e82212c0af06d210dc3888fd1066a095c13d89811fa610940dc81b50b4a033c4ff89911356266c1dc8c3892d702bc1b484370e220ac44a4800706120cd4004896b067a095c13d8117130206d40c1839692d70afc3738d231f8d1c4615f8309066a0f6438a871104f60cdc69182bb04aa1d647fc42bb86aa0aea388cfd106120cd4388896d18360e14136898f088a347a388c309066a3f44388833b0d72267c1c28ffd12d5267e15f87151f9a26ac4cd8f010c7a0a543b68def11fd24a63638ff68e233f444a4836912d60afc38a8fcd0d8e2672204c6c71fd50ac60038b0d06120cd42668c7f0c9624a43bd818305620cec35b839706ae10243884981937a26845dd899692fb299c5b9496b932a263c3638ba088130ac41848007161a1334494818306663fea158c3350612001c58684cd1252)))) (q (q (q (ReplayFast.packedGroup 6 0x1d6c29290119da61e526e4c5270272033459a8f429b0336046e4500f840a159c2da8a070f3229625cbc3d70a4e04e45cb80cc97af234427c8bd6a01b2a6c1f68a5d07d538f63ba8e3c9faf19247eb4fb39f661332584c10d1611402e07d810f0015401e0c280cc9c7704d42b98e3b0015400e3248688954f401415a8aa68d7f0ab4205415d82ba1afa52ec03100150b363688069064d0576166896f0af21d9c52e82cd12de1dac4d1813520060894613815d200d40261d8874097a72f4c3c1415d844a084c0ae808d056a102a3facde10fea002a2f4c4eb0bd1400e80190068047008c0b15007881e102c6f082b51dc2401611282130119400e613900180a605aa7fec13515d93dde7bb898c9ff725ec4ba4ff9893a13327fac12f02d13fce0b3816d02660144046444188820dd423a4ff181fa3fbe078800a939f0e6c4e74feb8822102c57e8de09fd30bcc4f24a198752086450c4fe58baa13327ebc2b30d0908ce04482329dd707cc7754bdb80a6023252eca5d173b1dac4d14a5d859a1d9c52e896f0ed226fc156813508221d8c5a34afd80963b840b480af00620b8a52ec3dd135e260c3b489bf173a2f6c4e18b2f1fae2bf44e085a514ba3f944da4a5d859a25bc2bb87470ece15844ba821d14ba2bda7f2c2cd12de3f8628f8b4697b70b344b781350ed226fc1ee8767165e2f6c4e087a70aee12a47588b5d1fc22e7c56684cc97b71a4c1c287470ece0f8443789d50f9e224c1698d571aaa0a2c5ed89a89fc710fc4d44fdf8b4a16f42a48fdb820225d25cec2cd12de15e4166896f026a1da44df876709522fe252ec1350952370c7588ac70d2a2e74342867f0a4a0acc39884cd14ba002a7d8cde118ce002a7adc0f91eb53b9628186128943178c2504e4d8f263ef42e784cc9c37127c2a74df18dc6141c39b4b2b8b6a2caa6d2ce4d1a0934e612282b69a270dfc7504cf7851e1ffa09ec13d0ab12e5e59a855c95c301e419b8c5b006206f2250c10b0942153a458c59509991a8e636800a8aab1b4c45842cd8ed6268c3b489bf059a260c3b38a910aaa270c4dd8ae113521a8c4d7876b13461da44df82cd13062e5c4ac8873141a037c4ba8cf7131a1d1c50b4cf7855a2e941cf8f2715421a5c3d74b978ed6268c3b489bf055a2e944e187831fce2b1434b83ad1e4e2632351c747040a33dc21f8cf901c6034c44788911102274c4fd841908360f843c28783047a1a8c2c4891695c31dac4d18769137e0b344c182ad0aaa270c4dd87470ece0f4c7ac840d135e10dc7388d59136a155c44889d313f615c473d45558ed6268c3b489bf059a260c3b3855515230ab434c85751b8612a45ae86850c8e19242668e1b0015297624e84b48aab2974073876b13461da44df82cd130626ec57089c10aaa26a467b89af075a2a422aac2cd13061da44df8ae113821a5c4dd876b13460ab43b383d31a2610443af85550d092b8657089af0ed6268c3b489bf059a3d4c4c14ae193761c5452e874708de08145cb8ae10f6a16940524a5d8efe1dac3b4876714ba26d2689c76b13461da44df82cd13060ab45d287470ece0f4c3bc8f59084a10343b289af086e1924102800b18da26341388d1308ed2b861bf8ae119912cae5958bce972f159c3a28fb111a223d446b87d71132039c1668747040a390c5cd8fdb1be2055c0e083890fb50b3616685711a722e5c4e082cd0ed226fc3b38d9f9d621a542548a37185216442664d398ece0b343b489bf0ed6268c2958557172e27042b88eb11b8612a451b85490a8e00cc24d8de100161334324859b8b361d925cbc7471ba60b343b587690ece29764e1852b0aae268c4df857119ca175c52e4afd8e8e238e59483e089b3191c3bd8f7489a714947b94471945e0f92166c4710e8a1d1c4d789b501ce0b344e184d31376159c26c898d04ca0f94438886f11aa27847d885a50c2227043a1c7a915f118463a188e289b30f745978471135e26d416689c309a626ec2b380e70e8a1d1c1f2887111aa3ec42d28f6b138226d426989bb0ace1d143a380e707ca21c446a8fb10b4a338c4ba84d9172621bc46489e10f9e2e1416689c30ed226fc23889af027e1d0c349866314761ae43088151023a1e543ad87770ef22c54302820f1edd18462b389ef028607c43088d3914c528e6349866289a70b344e18471135e1eac26985c71319134e073874704ca0f9416689c308e226bc3d58769137e21bc4f082bf027e1d0c3b384d31382238e365869319d1171e65585db0b9613342b7c7751dcd134e25485750d2a3ac42878b5d1fc2133425e849d09d62bf40558058859b1d140738747199221c446a8bcf137627544a9877f08e226bc2b087830f0a25d42d28223059a3f9a238c747172e11c44da8cc913aa224c4a987830f0a137c2d68e2d1b3d11c626989bb172e1d1c23885a50bb21e144ba895901be28e2238c4d3137615bc28f8b970b8e27544a984710f09171e3a388e307c511c626989bb0ade147c3b489bf172e1dfc3c184df0b8e11c4471c0cf0a91171e2b7803909523f9c34a8a7a88e31d1c1f189d5112621c45c2876b13461d9c2388cfb08ee05344d48437023a3b92238cb9713aa224c6c38d9d10de1f3c4348a4b09a614ac3b589a307ba1da43b381ef03ee1f24471892d0b8e130c2c28b2f1fae1c0c3d18437087e11c44d48da505a1) (ReplayFast.packedGroup 6 0x18f47b28f81111e23fc25388a31152331c6ef8b7910f6231c338870113d211da663c26f20552fde52589f117ed305e1db8763182e0ffa652c2d91a7e01025fbc4a9188a2aae08e906483e7260c0f99055088a26d4827899883e7260c82a84450af226d44cc8b2f0772286c4c69067137e12a40f98f75135107ce1dc8445168a410c5558bf71f7e21a40f9820712ce0dc44f888810862331c83287a1103602ec6525067888a0a543478c410c7a21dc43d88791202231c4b08ced0cca19cc33887a10d3e12447ab4c478bea1d7c59987a3188e0ff2832c76f07f60ffc1458b330f3e17d437889fe9d7f03f475f5063813a186a830c3f11e931d5c7a44fcf81e23f3a82fc3cd20bb40941f649f393e626c282dc38303f611ea82cc0ed13bd27a60f989e8a05f03ac06c8e9f205d415e54c800aa0ab08cc4d14e239c462702829c779205141461bb82ba9f9f0f6c0978df49eeb1de4814897b0c8e1b847ba8fcea09f270c2da8e869437286c658504d9afe3982825c3db1be940d60ec846a8cff061c81a43638d0a19fc1228362a09302841054e1f879a291a4e5c90b13e2111414a8b791eca26f44e583c3078a073c38081271006201c70f87baa08f0a0c1f850418562002a817cddf07f940ae24b86648bd301dc0de81b5006e165c2f44f7f830a380c3ad80cc9ecb27c45258f7e9c3f10c41c18d3e9beb149c8034d43852a11ec70f8893076e21246a183f095fb1f7402047b384e20fa235fc4f91be90abe08383ef1eca09e40054233937626bc11987b3055e15e435f89c3137e1dcc09a902b208225d402b81ff17da05ac4a68959149622643d085f30f3e11e42fa89c10de20da42ae869b0e7e1d8c8234233935e15e415782330d7f0ab43b88135174a1afc55b8afd001540ae82680f1205d38ee3c9879118c225ea119c77304652d8e4c690230dc23932199c105001508ce157902b026a15e402b816b20920aa41458ab7066612948269041137e18f471d8233081e3ec43b180310aba2d8c82582ec9c77015c09a8ab71c7641040b583d30ef22e5455480af0162412c17684bf0062128c78e84eb0f29412e345869b0ce6270448786f712c21e7a824cfc90466102a815c2af00ae15e4815902ea08f02c45544e3b826a147c5418e3aa05f04d48268ab701fa002a815c12d01e205a221dcb4510d2275444088930875405e1bb8ac50daa2a8c15d89590892111c44c847d0126082a712c3bb1c49405623b888f1122292c4e98b3307c139a646a89649bc73ee44af4bf98a2612f2199c13517f10abe4dd89af055e15e44df8333173f0f2c09a80ab1dc64092199c2af137e15e46f1833294af22644398a56866726d44c18999055e26fc2bc8b9f12ea39a406780fd01e237840058969086e3ae44c6833313520eec67d8a0d202e07cc103886913aa259c44088930f3e10646ce8d5719893ae61328ad719612e7e4da899903fe03b467d8b9f135139a64da898313320abc4df8579209626a421f901712ce04d43d085f518892fde21f9016973f12a45cf813507a62d1c6228b3517ee10ba157c2af1375295e256902b077e3ae2256cd9d205a11dc817847c855f26bc2bc82af14ae12b40828e56895b15e42564e578ee604d428f8de11cae103a52bc2af2096033c0838101130626644ba81ff14ae270c2de8bed1f722564448887308fa36747098e6884a30f4c3b981350a3e3f240058251148d384631e868f1b990abe157904f135210fc4da89830af21dcc09a8e110796409468f8b7d081e2a644ba828b046626340ff816b06ee00e423c889310921a3c13482d49c2304d43b9843f1306033c3358999141a405c1dd901519f64124823886912ce07cc10380fd01e222043cf8f25010a002c20c86fd10aa338611c82fe940b28145f642af8cd615e41e98773026a33847e4840f0012001c157824508ce02345ed83eb1c21413e2bc904d826a02ac0b4804d1bc1412e2bc83d301571dcc09a816902ce02ac55444ad826a12b2734c3e907c60e0c7344a579332033c52b889113a6407659783e894af1dfc818901c895b1dcc52b851f0aba15242a58591095a18140ed816496472c8c29f503387a640ca824c999087e405c4b39048a02f0eec44c88731112405c23b504993321e843068b2f208534f62fb8d3ca08f25d40ff80ed0b6e406467d8bc5138626a4448877907a611dc21b9032a08b23144425043a03e33e2119c1d9046611a2820c437087e2e544d44dc987ae372281fc5171aba158a81ec79f1e4a40ee37e8266a033170c80c4e259c4a2d12670c3d31f9233842074bc593a627745e24f6986b63da281bc47508ee0e0c105443b877633e421d81bf041610fc04f8474a06740dc81950398ea240a2187c779085e10b40c3830f12f613343c98eb30f6930f60c28c3d011940de20a824d085940d62e981b6a0671054216835b057140c61bb847c9b33366417f502f870633ba816c1ed03f61f42815c82f1ba9384e2248e129bab37541f050298f261e5437287b4a02f2d14506847504d6405a771c7711dc53bae7758474a04f07cc30a502581e6040c00550238ef21e42810c353115a1e7280fca85168940764c689c308ee11f421b838518a23f4c7e5501b830a06d2539c3d3025a29ca678c37719e1406607685610e9a315a80ac2652029405e06d8eeaa02b2d145428d10a027)) (q (ReplayFast.packedGroup 6 0x8145e28891101a23cc7098d5908fa2e6c2228ec1100a04a41df8bf0916f2e1445b4b0b8bee1e82582c81902fd2c0636a87cc951f006c48f80b7151d2b6e55a8bcc92fb25f45bc4a8f88ea11dc48e809f068a3b42537c6d51ca1236607585428fb331ac20c456b888a27c45258a6f13350abe23a84770882027c119c1ed13d1086613b82a705cd020e04189ba83ff3c3450b412b8a4238e2041c9af010604ac0ff810707e6294479b41ff9332020c28f823303fe15cc095813f134611144e18a0512ea040415789f1151e2b6c6fe89a900ae1d5c3a8811d0a922c0410c81ad16090abe1dc8869129a39ea0ffc08302562d640ff851f01e60abc1e78b51001507fe4cc8c7516b241542228083027e2c2c4ba81ff1a821f6444889d30a562f344ef823b01ae03a43dd88d90ad531d65ac90550106111409f851f161625d40ff87d9088a350444789f11bfa225c47c889113a62f344ef823b0036033c06b87bb0a92200c2d28eeb024d2d662b98082944f31d44c649e98fd61f4475d8dd48107020c4da460d82d2047477b45e992a6110e48188d11c6a14f2041c083025608cc4d789a313d2268c222813f138625d42da860d182e0ee4513878511c6110c4ac8257009603f42f4889916b118363068aea93d311140ff89e915d5305e4cc827d07e62bce07f897495d737744cc4a27938616d43c289a9151e2532306c3b9138616d447182711319110e7e79040810726d44d7812b1bba020a103c05705c5020e4cc9055088a34fc0418207144e2632103c975077211140958233027e00dc4d48a8f10d2223c5e689df1c7a11d423b844304c6036c3dd82070c1a1fac1a28d0a951f0ee422289f11102292c6fe841b1a4a1e8405d858b151d289e2228a2710d2223c4ef844301b632da513c445149609c45e689d5112611dc30687a0810741542228d3f12ea0ee42bc812b046604fc60b898d010616942d985a7144e21a44478e3d006e26a4506853301b6368c8228ebe944f40e409583b9088a08cc4f888811bfa2bcc7188aeb1b46289a575c0ef092e2bac71e4e31817600dc7184c75a0a626a2579c51715e5289e1dc8a2715b5020e4c684451a7e25d41dc8a2f010621a444788cd11e2334c7758c7510ee220c01b8ebf135131d66fe8c7513353bae2fc90269d7f33e47758b4498eb04fc09388030f7608ec5a28c74810727c44cd8dfd14960ee4517813f1d7e020a517c0ef092e38f451785449d7f0ee45f84c75806e26a2041c28b023a020c14c89bf0d322ce260bc44504e22f34434887113aa27c452588d5112637f423b8c75182e334a63ac47508860df41b68c75024d2fc606d8bf09d0f081c23d80a30c3538f60778e049bbb2a6c8128d9b87e60fb41e88f369a8703fc6608f3707e5020e3e087bb100e049c0418b8180fe3c1201bc0570efe3f44078800b04fe01dc5c0897b1d7e061c07e8ff9006d34fe0ff8d9a996f21a444789df179a11d4077825f06fa0db44f249478dee251a079c0f3025e015c0b44c178c161e8260ac385196d04ae09589ba95e727c45258c15123d04ae09589ae8873111421c87850e062bca4a4c9490ec61d6c2908523001610b4250830b09992fbe216903508652b6e2228fec955719241ec8a4683e732f438188ad125a13f43e4412b930604ac0f985790466147c4d189c3088a3f7c69f87a10bea111409f8785129a25645fb884d137e1a3c4e54a0583fe28124f9cac709522aaa095c98303e615e474382331616147c4d1899912ea111408385491fa604ac4df876f1c7a350444789f11496357460b412b8b9e25d40ff81071346111414a868f20d226347b68d4306d204ac4f989a882573f4c3ba81071bba0f341858adb050610b419d812b17de0224235506986ee350a743c23303e615e483489830a3e268c222906b1d0e07fc0678980a0d73f6c743c4450a92169474389c2a0d3260c11989a3088a0f7483481ff08ee22444e98b2f179941a60f990678af22c2c4ba4c5f90ee257c48f891d0f3e047414586f118bd4196730879ea0c3146c0934cd381b6334a4f9c9f31a8140d60ef818e99cf040c6734f81878a049a685cf81136125de34982690d9635cc685866881e31de407883db030a380c219830b060e40d40da81b700f225da827c3db030a3d8c2664bf18a362fc20f9c1f3135d40ae30d8097033d397e292818e98f30a5463c4e53852a26c20f9c1f31305156e1a4879e83e707cc2bc9055088a26d409f8e53111e27c42ad8e5e9ca711146a04ae984f62ba22adc5f50bf2156c5fb89be9b3726d44cc89e981da26064c0847683e707cc4ba44db9da61ed20f9c98303e603fc82a84450af204fc4da89e9138616d469f87a10bea136c2da878517ee253269fcde3138527a61199055088a07cc07f8579027e27a42fa84db0ede30d42548bf71e92156442283f10ebe1d6c12b8adb06c62634345869506ee1ed416987911f7a0a2c63e86ec95b72b6c72944db8bf217dc2fa89b5088a26fc14a868f0c7a156c43b887b1202231c33886730dfa129469f86630cca136c6cd455b8c7a1a3c14a8b79137a0f1408e81270ab6200c2528ddf0ce627dc6634d3f84ae41824f4c445136a27a44df8d3f1f0321e44b087a09eeb3edc4d44e2389ca00d425d4d3f888a2a5c4d489b1164a1e84145811d12ce2ce444c86951c4527a622282950d1e) (ReplayFast.packedGroup 6 0xe0c4078f608adf0d141c744db9126225c40788f920c6055a26ac68f0cd10c862fc8a6a861b159c30d8d3d111e224452589dd0ace34ec2b742cf9bbe35c2040c081087e111421b9041059e16942db89a3135225d41e587791e3e38ec3ca818709b50b3e1679039040a02042238449087e111421b9041134626a41e58f1f02de110c4c183770642023c186897501c21352186c779085a38ec58f81870f6a0234759830d0999110e1e58fb7018a4032190c779085a0bbc78f816f040a159c221832109ab11f453f81a088871de421682ef1e3e05bc2b380e1064325d471d81870f6a3acc266869d0d4a0c8424886d70c36110c47a432189a2135c26a83208d4b099c53186150a3220d447942cf810210fc16785a5144d133e3c98779130d0b3e81c82050102111c224843f088a10dc2b39041134626a44c68c510ef23c7c814816f0b2e25ec2f58975099e3ef407087b50e2a37e44c182cf1aa22034407882111ea40aa167c7c90faa230c3f1850317e21f5c4138de500da067a040c08112ea16dc81c80e1040a159c1678d41111e224444b8a4b1042277447c81a70a8a34f4775861b09ba017c2b7cd3f0dfd0b3e04089750b6e40e407082050ace0b3c4e0856f12ce257c4b288990fae277447c847b1c86055c2a28eeb1d0e0e14752456f859e27044c6808112ea16dc81c80e1040a159c820856f1126225c40788f902ae34f4775861b1c261e7c04e8e608adf25d4102847b1a1e0e144d48dfb13050b3e04089750b6e40e407082050ace1c54167896712be259444c87d713ba23e423d81570a8a3bac30d8e87002a34ec281903511760dc43ea42cf8e2a02044ba85b7207203841028567059e2244449889713ba203c47c81571a7a3bac30d809d1a761bfa167c715131a02044ba85b720720384102856708f6343c4d48779205215bc47e88f30fae277448081570a8a2cdc535879f0bf20d241c782cf092217dc3cf8715207a36a434f86a50cc515be4ba8d0f040a16dc07085671a7a2934775861b1d0e17d42b784cf09ae34ec2f588d70b261f5c4138151033e047405d817f162a206c4df8f25086115be2b382050b6e186c7438eeb1a7a1c5437f4081a07202043da89c102aa26341bf82050ace11ec44788911126225c525885b101e23e469e8e130ade16947fc879713521ae46b18d3e8adf159c102889711f2384c69e888f14963bac30d84ff20c90556655856f12f5020681c8ba9208230b40aa85a517c226342d385b32072081438a81930ace1e843cf85f50bf2356444788911126220442d880f202602041be84d31352358c34f8bdd115e22b4404863d0792371c1e083c702521efc0728b9a9ac70c9c18f805d01220bdc1798d6302ad134e3bc84d320212f8613e90291d562bea0aad03902aa2ea6822896682ab40e4616904120a6081438a85671a7a3bac30d84f91ab22244449885b13ba203c34d8be1131a055427e84d709aa34ec06780e501aa3edc4d4879f064e0c941a48fe882ab08142b386ff013a028c04b815702aa033c07280d5023a37d44d4879f064e0c7434f8ba89beb0f346fa905497c309f41d186e51d560ce45f0897b1f65415679b83f0985b260c81c8c2d20a723f4822c8991ab130b681c82050ace34f4829888f1122224c4408a4b1202203c42490550b4a16cc8098383028600fc07280d50a760b6c1688da30d161a3c1458667137e1ae43ca87590ea230b434050138f4217d480990450f2a40a4769898d09a6168c4d4816f083a1e7c17b834d04cd41163ac879f207a1bc482289bea0ab40e4829888f1496224c10285671a7a1c54775861b20aa0e0c26886fea0ab40e482988930ace081430a85f50c363bac4478a4b101e212469e871509a21bfc01f8f9b05b60b4408e868b0d1e0a2c11bc9bf0ede12a411b8b1489a3134426a84428dff140c45e88bb11961bfc3ea50539ab240e2822c69518ed2f8636e8be089a7174c2695041a04e26625cbc773172d08d6016899f037606f428981d5046940e6041896e9d77039c2b385b516b223cc101906310d5116653184591d7627ba772c7c904ce230c77250358ace186c0ab809d1a76140c02187e18fc2230a813c30f135d3fe63bc87929a7f1e7c69f87a09fdb254428e8a249fbf223c4488a4b1f721e7c2df86fd04ea3c327e7c5c314013e9643489d51496224c4a9879f08ee36746c387830f0a07bc3f584df0d3e16b4465403d807a055a7c8c51b14493b4681e8b32964f3b4412d826b164e1e0c4ac889910e6361c73a4b2781ce1b3435e8f0d1122361c73a8a6313aa16b45934f0d93a63ee41f185ad1a993b460738b6d15b2275410089530f0a35fc7318e8e9d8334b421f89d511262712431c7931f7a218a75fc7c911de17ea75dc8d710e6233a73dc6e106160ce271cc5d31f49218e2ca85ea871f218c1c74e3189221512709c5b309f6186a69fc5f91cc1221e42f8886996f179c63ac6e90f292fc647e861a96b3274c7c8430f936a0c3c04189bb12de39c44e1430f810625bc4dd89b5040a335c4d48b590b4a16dc2d985a7061e09c4829898c861f26ec1028cd713521de44ba856701ce0fa456c887110de27545c2885f1126055c7098d59013610dc22284471c06268c53183d320a60c3c216898d00160bbc361800d1c8a0c925e2c7bb0fba010a5acc08312de26ec4da856701ce))) (q (q (ReplayFast.packedGroup 6 0x30543c18bbd0df6268c4ac87710796226423a847d086e1124050840d209233bc14585c30fbe21d2747cd871d1e1e127e2c5bf0da61e027dacfb513852dee3b98b7a9f6b19ac7e689c10dee3c8c1c2829c9f4b1b94811480983ee03844044acd959a3b7a7c2c6ad0c993d96562827118b1289e0f78a269e1b0ee46644eed92a239d46a48fb498f708cc4b385f284672264439847508ee0e241ba8232853b1bdc36387831e363c2c4a6838906ea242c5258c7b0f3e08ec222829c8fc309a41bb843f0d261b2c65888911126225442d88491192336419382db0e52018c26b80410fc214026b7c3cd08662fbc0028009018a3bb26b6c5db0dd21e5a661ca1310d227c44cd8291088a3efc3d0879f0706073c6614d6b84020e3a268c26d16da27547d2889312a6111c22484d11b0e38b42df8e8e9acf223c7f44d6583de298a6a6c1c5041535260f78d6e917b35545428b6c908735ac6b247b9929a256452588991fd21e8216cc3c113e22204525844b08361e7c3d0858b11590b3e20c823f053d051e68e847b0df607bc1008147209a16b43c042a1870a1a4c44a88c90e5222444808d4b1126212468e86fb028e1e042d68d7f0dea020430388b5119622bc42188bd0f72359c28041478d260e14040860712b2254c4aa8899109a234448188c908f6352c39481ef0402051c16c808510820b3c15047b98d26223c44889f11202100c6a587bf02420f141ff42cf929a25644f88899109a11ec6b681ef04020b3c3f540738d8e0e143c18959113211f46c38953120623444268449088e11143498d4b177a051c03982d8828f052c0a38d3b0f7132964a68959149622643cf87a108ea11dc37d81c50712082a56cc185177606da43ac6c70f0225644268ca48d43274c4fd83e11cc6353234fcd7f088a2d5422084770f0a398c1c481ef1d1d13463c28fb912b222444398d87199235245b6414588fa2b64448826b1e19050614a84450102181c43a8d9d08ee361c0f787c9115223bc0a08145129a1e0c3c285bf14c61a7c350879f12c6231c26841458bf63d920a0c5ad0a321e144a689f1137a05140a08c5690eb223c44889f114963d944fd89bd0f3e1e1409186fd0b7e16b443a4b27870a111c2248b268f7300fc3dc4bbb8b9a1774366d04f0ef6133235ec3851bb61b3435e8f450102181c23e8f8501420264393893b12622eec42688af05b609ac41780db1f893fa66ce8477038a40da4e5c88f112621244e54fc593f6398c7864fb383ee3f3a7c5c63d1bad2ea63488ba893fb29044fe8a2a9f0b0e146ce8d5508fa11241054f618bba06f214ecfc505393d1652b895914553c4615482dd1ddf1cfc3a086dd0e2510461e5841101864032775c02505c53b6e5d28b9a9d971a6c1cd8eb305520b92759c69b07363bbc0464ea58ee623847d84e5d937e2a463b88a90939f0fbc75282e282b70ab434b87711cba37842088f3f02b6273a714caf90bb6172c2668ed31c513a960258dbc9d3b087407f816c99731dbc65c4e879d96150a73ec69b00ae160417482ed06aa0e6c5148133826605aa6fac05102d936a67f5816b055228a26b1cfef12e934fe27c84b699ff1a6476d4c5b8ef2387c5f7859f0865313e1418f8a98971604514816702da04c45ed4ab7879615dc3b9813501562adc8124c2d9532417253dc69b14f5297670f8a7d1f6e032452e4bf1818a10ba5f0c43717292eae265877b18952ea613486cb10212e6e79b8982970718f43478ce8966f1dc45d54ad5804a00cc6f44a2784021faa4c3c9f1149626c467f879e8c13253430489f1051a26c2352c88f13e222046c08b248c130f044a6895913e222045258899164a112c226841908361e843cf8d870176136e353858b0c1102064dd846f0a56409c0408998846302ec7c240818102095c1f984db0462260c4ba8a9b199913ce1e089a889b7289c56a84da861b37e44db833f0672044c279807b060e0314043846b1e3d08c6237852b0102261c56a8a270106270c2b3825707e6033c352830d0b4a169c2d98b371ede08c46ac888f1102292c8098d3f13812cde0408ad5144e11bc12b898713860fcc067830d0b6616dc2d285670d4a1de43c987b51ab2223c4408a4b202625d2186c5670d4a0c346ac4ad5810210fc4d483cd14ff095c1f5498788de14ac8138987133129566668974930f02044c38a26949b26344b28974930f095c4c34a2788de40e24c3ca07087e29f44d4408188de14ac04048df8e7e1d0437886b91e221e7a01ec0e5007919f633e873a912f149c09c855c8cef223c4488a4b13f61e7c3c086f115a9134625386768103020c81380811332237c44b8437088a10fc2248447130e25bc2b38205138616d43c289a3135225644ab87730796317444c88f91e9e0234689808f09a1261e21f898d1bf626a24b2c2b11999237e041808111be25bc4c182050ace111c22489c30b6a1e144ac8957113223e47508e7d070a13463e488c30b6a186c26885028bd317a43c044d18da613445c148fd8b6a1b1c349878114aa255c3cd88f91d39237e0418081112f25bc50389c290db17ec46f8840906b0bbc18f435f98b613cc627835f14112026436847a810302044dd46ff87960fbc14082791e6e3ec409c8527174a03341b08f4489b716dc07082050ace350426d830d912e23e4102856706420c32352c2050286) (ReplayFast.packedGroup 6 0xed419f431d83261c720d2c71509b609ac44789f1025a268c049899904961b441c283cd112a232444988491122240442d882101020c7419181ed1056069406780d901d60fc412b869312ee2bf416d41a590921de43a787f70342069403185a50b5e1e5435c86931ae6334439147f7878a146c09287f69057292c4f881cb038e2ccc1ff431d879a1de40fd805f0e9e033c1f8825719b20c7435c82ef0f2a10cc2d2816f03451d3e3bc81a7033a16940b7879508661ae468c43239346223c4f887eb205e268c3498893109235cc19146d1870a1bec1488a6d07f90c8e448885b082e181c04288550646223c525874f0f410c8e26086d100d20c0c191474f911e292c3e888db11222774415906484d7136c135847508ee35540f6837501da04b426d89a3077237fc4ef902d10d221cc402883d13e241844cd8a4b0be60a7c120874e939b12443648e86905715b4697471d8f420f3430385f51d7e160c2bb876f186a313c5f78beb05430c24812426b89b611d41c2824b93062bac4b7412d89b625bc096826b0496223c44888811496274c38e80ef957e26a41dd8a0d168a1e8420c841b01de08f4150471d92ea347c4cc424b89b6092c135812d0102181c23a838906ea096e23b825b1351092e125812d12de136c23a837f182e2632135c96f049604b438a84db012602043bc877f12ea347c2ef89991436263459389c5019e2244480826b1e8e26fa135c7711e9e312a12dc20b1a9a0eec3d08c6b037d092e125812d12de020430384db1352260c4ba8d1f1332355c21d83bb111e224412d826b1102292c4e9841b0f422afc150c1cb1945092e38a824b03331a4c4c1412d92de1c5409689cd033222444e989a905423eec4cc41998e2a04b426d847506fe11dc0f6809f139a26a44c68df913320eec07683e310d221c44408a4b08361e7c0cc8175032e1c5c38e8e61092220aa4e6c715025a136c4d48983070a11d444889d31f761c5409689a912de0204303899907961f844e64d4d88ee11d404f8d4c98bf1dac62f497786f625da63ec64718f90ca626383289a170b846854dd586f62ea263cc57118f1316e3b58c5a884b0f4c2124c018eda30025e8c69917a1367e3b98ffc9aef1d146bb4c5f8ede317a194c08706512fde3b58bf69a170ab47884a498ed22922408c68d102115ae0ae856a99931d1481f4c8f82ba39fa643c15d1c4931ee3bc8e3a98f31dbc6cf48ed88aa23b262dc44f1a1530963b98fb08feb1dc43fa411b8d1a046a608c15d1821306e3d38e2898031a3c63c4be187b63dfa5e8c57917a12dd63b48e3e80cf05740334b1f87a62c7a539c0f914e52d462bf8b5092d30f544b4491f82ba247a48ec15d1239225e3b9889696af1dc47eb4b3786b63092125c12d0126136c040896f0ef20fd43bf898312ea177c68f89991436092c4c64a1b9fa22c847f88c0084970e1423a889113a62afc449884904ca3ae450d8c1b05a603bc1de86f716ad04b626d896f025a092a351c7490a8504b66ee899901da2c9c4c6812d18f626fa096cc8707a60ab43b88fc9084a04b43514b27938a22444e987b2939b263461689988497024c12583d3130626341c284751122274c616899901da4072125c19306fe2c9c5888103151229f41e98983204a27341258c5b17521dc44df4b27930626640768eb8957f036c527c3bf07c5280609d808c834b170403481a489b7136c4b7482383f611f234fc873104e37541f1819d002e2542049c0931385051e2c08146812727044118093140220544a68959149622643d0879f08ee071437d869e9403208c04980810c0e20fe350895904663292411c449088e024c26d896f0d3e1a867f387828d3f256444c887319922db413a83bd1dd9136e21f89a9088a2f844d1414584020e2423d4093828a208c7d986bd01260afc4cc898d04fa1a844d48ca713460f0441f81ef04021a7c4f8888109b626c411f84188d3f223c4a6869e89b70f044f8888114962c9420d84190f421e7c690812109b51a8641186bd131a26640a28fb30d42024a43ac2b11f1210b470183070616002c10888750999208e411809293670c1c1b3487580ee3d82411c445087e10dc15f89991352268c1e68b37053a26fa3d8c98d0d4329344d943599bf626320a2c0930102181c0a283590d411af61bf8b751e591a864b78ca5182e3cb44c64359857e170c5158a01129a25640fd81ed13e2292c44c85f30f3e11d437d837f137e26644b7898d0fa2201441e82a113460d644d48b2513620f04830829f048224f21acc27d18ca40941f942a1956e02020a2c1450125051e02b8e9c828b1114040899912de2adc4d140939386051c23787b11382024c4c180810c0e3554527888f11221bd452589fb0f421e146bf85ad119605144728d290bf5024e4c18b27070a11242238445087e10dc040860712de26a44d18f4512ea0a844df81450416024c0478359131a099455f4359843a2c841ac8c510efa13342ee80791fe206f20a2c38508fa22444fd8e630f0a35fc0a285ad01de036c457882f0d410a864b780811e8a25d410e83d3070a1bdc3488c8f0d7a2634447889518a2292c4648f89099a32cc39385dd1045051e4e189c1130621d47da83850102181c7f3869300e60a840a3487593063ed4040860713323f9c43a89be9e4706f45dec077001521d634983851e46)) (q (ReplayFast.packedGroup 6 0xc36237836906fe263413e85c717d60c3413e8e7b17d631943bc876f0f2a1ba42668ac10bfa14942d1800b1c3e291401285630cf619e4173404380e61de403f80e103ee004c3b7841113461dac0408445101211ec08e889113ba010c3c887950b4a18743108b22808701fc20889a3088a202408e80130ed602040398043131a1b8437484cd0bfa149458a404380fe10444d181f701c2111423d8893101e055c44889dd10b62084404812300e60f343b580810c0e01843a7805f00c61e8469a88e70fbe010a009c061002605162218974802701fc07081f7082226fc37b89a30ed61114030898309b6259c4af896311321f5c43f8901118e051423d8e4306d20dfc4c6827d0026048c3e488a9094e2eda009c3ff029a0fec3a583c3078a00e414582e70d1619bc25388a30f76005400944db8822136c4d1430d8f1a0c3226dc4450be5110e4c18a9b19823334212cb9b07e51046030846f130610943b38769082226fa212c07f00e60f2c030898304aa25d40fb815f1bf226341bf846f010211ec447877314961094208c2ad08223edc37f4425879626fc37b87a30bea40342ba889684ab3304806415f886e10fc4d484431e3d0186030815f173a02020afc061173a018403f838500e61dfc09f852b134611145d689bf0ede057c4ba85df04aa26a47b781e908f6223c4f88a4b13621e843cf828b0da109564ba876f0e2a0f343bc8a7d1f6e1e546668b3b0c920914446415f975a26fc3b7844500fe0e140fb847b111e27c452584a90aea2fdc62389f280c30e14039807f0e2a11bc212874509b601844dd87b51b6e22444ee890119c625d40aa825480c3136c2128769137e01fc1c280730efe04fc29584e900c2177c7b781e908f62244480815f04ab18444c6415f84220ad41e585c70c56187c44b8c4f07e23334324830504a90186212807f00e61da44df84db09d226a43a383cb057e1dfc09f852b12ea2e8c44788911102240425485751b8610641778611131a171c62783f1022600cc015815f067a1e34030415f8c5a057a274c3cb09d9136e2128769137e0f2c03987150a5611bc21b843f13521de427487b518f6218a212c4db010201fc1c280730efe04fc29584250ee2154435089750bbe3dbc0f4821108f60ad44478a4b0f421e7c368c5f50de212a42ba89fe8d43136c212877101020f2c03f83851746223c4498a4b109212a42ba87a10f3e17d43788cb90ab21a2c3af8689051629fc1694551884a02041e5807309db1c543bc84e908ce119404684ed12ea177c108879516761a843b88511095215d46e1863116ba1a2463e875f0c92002c2668ac7093a01242a846a1856633347db44ed88ca1de43b88193095215d46e18b5d17de13b43c887950bb618742668c450c8e1acc4d044ed8ef22cec35884cd0dd238048018310884b0e144df8425138e26a2212c9bf09b60204212846708ca02340398385175226342768975149a177c1088dac89db01fc1c281f711ee11ea212c42500e5136e21f89a909b610dc040807309d30f2c3bc842d1e3e1dc438a86a112ea380c2ef8f890f2a318459d84cd196e13a42768e01095215d434484b70c92002c6668bf28d431dc40c984a90aea370c5ae818f0276078462244db887e26a40398437084b0e143bc82bf0ee640cc09c813b1e3e0f2c4df8ba9131a318c6288c4f0c9a002c1f88e1f0212397a049cc51131901ce38a809300e60ed60ae899880e71c54049876b13461c5404987690ece11bc1e589bf00e6260c1568ba5081a3cfc79b83b508d20d9434343b5855a33fc21240738e2a270c1c28073135210fc23a8891025b27ec350407380fe270c4fe897500e61af44c68a4d025a06966278bea825b04e4825407380fe0e1438a809313861da447e807280ff01fc0ae899900fe1dac4d1896f00fe1da407840ef937e03bc4d140f1937e03be2bc8b9e80ff136c03f81a501e204b444788911102292c4e9896f12ea260c6a180ef133104b607881a500fe04b4040860709b60c8a105ca4b08ea11dc1c48d2904150c8e4d189a9049633e423a8441013e096a078c1a500fe04b438a84db0126020423789a312de25d410e85df049603c44c6831d938a22444e98271179903c607882b1059f3fc479142a193e22204525902d107a32d4135c3c1059e26c203fc07f025a136c4d189a907820694135888f112227c44408a4b104226c459284190836348465a879f047e02ec3538175053e20ec41e8a810f76232c81682ff00c6170407581a6834b136c1c28475111e292c3d085f5025a268c5d689bf12de02042c08bf680ff09ac44889d3025a268c82c807e813b292c68b407f825a268c38a80931332092c5d689bf070a0f344b784db04d6223c52588951192224c4248891104227c43bc80810c0e06944c685c70d2627ac04e807f03da20ac2bb876f0542033c1f88257189e0b6c0978c350072187c0b242a1834216942d785c10f2a22ac35c88bb0a021ca204ec71501261a4c1c289eb079a1de415080cf01b203ac1f8825705a60b6c1468e9f0132027404887bf0e521ae43648795115e16940d1858b0f410a86040871501261a4c3688bad137e0e146ee83cd0ef211bc18e81fb064616943ca86b90e52027404b82db033a095c0b78beb054210ca191c08f0e2a06840d3816f00b6025c04884330e520b6c18386b904ae) (q (ReplayFast.packedGroup 6 0x15dc02b869b14f637a4252848f0c5215ac434894d179a196c3c146298c7a057456d825704e226341d182e70516379c48e46278ada005c4cc815d08de25bc04185c100ae1dcc09a8da88b8325bc00b89990b5f05742378577010515b600b8999130615b474289a28adb26d44c1868f0c7a15b400989c1002e26640ae846f12de020c60d89c28b471e9c5a283e91352033c0768975043a2a7c33f8ed28adb005c4cc826d02ba26d4237896f0106181c7a28dd712ea10ec4c6821d13520ac47f88ad9059e16942e685dd099a1e1462884370f7115464e284ed950a2f32274c3770706366223cc68f04da18f426d89a508f2175c4d48add0a2e321a23cc9a50bae1de423c44db94262f94620447993ae2b7437186dd0a42133221ac77b086911ae222815d14263054647886912b2259c4f88e2d1986247a234c26d0d26374c36384238e962f4a1dac12b0bae1e9c7698c8913ad0a7631e8f6716f106fe34982690d9632c4501866881df178c2e886cc802f0f7400b846f01de25bc4da89a3020e1dac04186070afa06fc4e18b090bae3edc09589750a9232244d4876317be30b44c1898d0fc20ed20dfc96f07ba005c4da80ef13461dac22281bf08de020c2be810713062f7c2a485a500ae05b43c281e9145218a4313894d12b2292c44c879f08f21bc41b4829d1382237c39e868b0d2e26fc35c863d1e690a764c1829d1c1a26fc4c682ab04fa273a0dfc0ef08de25bc1ee8017136a041c4d1876b010615f42228c1520a2263421189bf037e1d8c2918439989e0fba0dfc9c10ed611142a48a610b4a17242ea89750f0a13344a689590d3a136444088991352367482d83c1087206fc7cc44238ed6111434789cb1b3a2d5423b838303d2059c08e89bd10ee21e44fd89611c5a1e0c3c287a11a521b4c49b42d98ed611d44c8888f0da61b0416c44118ed20a721dac9c10f4e3b4c3c743a1886e1bc468e439389be371a186c68f0c7a19944828784828f1a3c7c540ef87ba005c4b78b11020e26d200bc0170ed21dac4cc80ef12dd03ce2188085100e2104830829f0482231200bc01713860204055c01300ff306c4e0401780fe26a405589a312de2664040801701e60c344ba8147010225bc1868975043a03fc30380130f721e142d285bf0726263463f8c4f036e032c2c081668727344475182d9111d0c361e080131f9e28ac0f681fb129a25644f88881149622644d884190f3e2d541a28cc481e701fc4d480ab134625bc4cc80810c0e005c0798975061a051e0a38982861b0f0414a8b7918b627c46b3407f8156268c4cc801700fd0ab656c8f93059d01fe4b782ad0cd601fc040860700263f3c51581ed03f625344ac8a4b11321e7c3d08b55069210c404288e912561c0c26185fa855b25bc4df80f300fd08c656c8c4e81e725bc00989c101023f3c51581ed129a27c45258f25205a20142bb8231130603cc5cd8e7c84632de47c089bc8157004c4e08081183608c44e1896f13320f2c040860708de04d458187730aee2adc5be80ab13060d8406780ff145211a44ba816b0c0228ac25889590a2e22645e084ad11b615b2118c99912de08c42328467011a02045148081026a15dc800423187962c0a110c43f13520f4c21b8b0312dd005e00b899880ff2a5c4ba4017886e10fc4d4896f088a268c1e68b028027004c0ae8221002e01fc4d48d2d19ae3b041dd886903ee07bc4408a4b0832106c690879f0f42162c51386f5102d088600b8fe280e71dc41568414802f005c0ae80138026266200bc231002e004c039807f027e14ac2378081133225d4073830d04422c9c4c6426b93be268a110c5df0ef20ac4110835b001601dc13583a107260234108818303710d6e1ed81851c0610cc1ae830b042211ac0dc8ad903ce01e429484cc84d709fc03b8e7b066e0cfc18386e9042238e426642218bbe1de4590826b044201c41d081b9037a061421181170062322a186c07f00262664186823180260ed42228437002e01cc3bc801300fe02044cc89751346039c58f83d31c0610b4177823106b609ac4c682710d9626541f4426b87a63e243bc8e0316420ac443a8c51074209aa1adc3d31f121de4701836906fe2634158887518a209ae0058ca9136d08c622289a3133210dc4c18385165e1a4c6fb828b1ed20d6c42587f5011a0ef41df800d011e351a0e3c1c70461005e135807f01c2004c295846f133205741878411111e224452589d313be268c00b85f31cb9005e009899900fe0384208889113a60f8c1de874b076e2afc5b68821113207dc0398779086e10b421782ef02de06740d080170b8216bc3e388b50dea1aec41c441180fe07dc23b8013076a01fc0fb847d071233bc03f80e1002626640fb80730ef211144d183d3086e10bc0b7869f122a2294040826b094e2a445db89be84d709ac03f801313320c364c18b2f117909ae135889113a6111421b807f002603840fb80730ef226644c189a300c231c44128cef1902023c500426b80fe29044c140619332260c678898c80871ad4129864c802701840a280130cd610444d1876b0102181c222807f00c2010c4d483c11746223c4f888811496113420d8d210f4205d4436826a808701fc0fb8193002610444d1876b01021114030898300e604fc295830d08f6223c4f88a4b0086159434c8bf713e617d43af8d5b0f45) (ReplayFast.packedGroup 6 0x3f02218ca0708ee11d40f7820106da10c43e488e9094217ec57a45558be63c941c74551856206f456c8bbc89431b6436288b485471dac2228205077211dc1518e511f06392444782750da61b04069893e887711e415885e300f2128421d44ed887e21dc4f88879110627ec4478961083638b43c187851a1e1e842c5855486930e3c1a483430fb21e7a26fca51201911ae1e0843f1ca211dc36986a487bf268c222801707be270a128cac504e20aec4ac836d04a222640f7847688830ac41d1846b08f2119c232808d0a2a01c42ff8441037111e61e98c511f121332235c2b100f23aac0dc827f0883061400542338466082a21dc00b01f23d02208c44708922b14138895904a22264439847d1cf235221efcfb30f610ed652683ec86b72eec1ad4231842208c21a2c98d12ea29346288344872726340f481f712ea29341188a22868b3e242668beb0bba01e47a08c4e86670d14199437d8c8619ba1a2c1f701be33ea199c3bb087e057444788911102292c4e989fb08361e8450687830f0a072c2c580d307250c8e3b5898685cf22644398d8719de0abe73c882f01a631c2151c44509da3562150c1f701be260212dc10b037907ee21b843f03f626a2128cac506fa25643e888731cf1088613182750441090637387408467098c13a81f701be11dc448822193a627ec1f187831c5a39bc1df891683f725240fd42159f82295c1c189591cde399a105c1f701be2b5c23b41fb856207120f6ce371e1d07162ec8a611c6e03e400541658d8e382c5204105861a1e1424789590a961f5c744410182ba21a44e98a4b1aba317a028ce8508d500de36a8a5a802f005c4cc80371382014412b896f165e09c44c1898d00ae1a6c56740f58b923f92079c0f5066500de028896f002e26640ae846f010603cc2be81650bae28b4080800b165e260c02b8271020a26344d18445006e26a40e289bf0d320864151836914522d54447889113e2274c5928c4913bd071600b899912de03cc0b2805102ba11bc0418b2f13060414138898d1346111401b89a90c0e32d44e3896707120dd444c823304b500de0ae846f010615f42eb8101145a002c63280371faa26fc4ba86b91eda18f434682330a42242472741658e2a014412b896f002e26640ae846f0106181c4e181c51306015c7f384110f0626fc0b286991596268a0e2c051002e2cba0b2c95910e622640ae8445055e3292028c96f002e26640ae846f010603cc2be80510bae28b40f6810100ae002c0e289c10f4e29dc10a8164838b005c4cc81ed057e07144d1844502ba11bc4b780830c0e082c00b8999038a268c2228551131a25bc079815d08de020c02885d70afa28b4080800b03da07ec632868d137d082e4d48b45208621a44ea8a4b11263484150832283f701443bc8017133207b415f81c513461114079815d08de25bc04185d70c0e2f34434886f13aa27c452589e1112624742208477041640b441e87950be61ae414f82410cc507b64b780f3002e26640ae846f010601442eb857d130607144d183b9088a1dfc0f689c10a1e1e9c1da8a7708f2033c0f489bf0d2a15b41ef41ed802e266422283851f7d0716082805082cb1a6c1cd8af0820b25bc07980171332057423780830bae15f40808e5712de03cc00b899902ba11bc04185d70afa28b41288101820a386a028c01713320574237896f0106181c4e18051134611141dc8bcd11c621a44ea89d313e2292c449895302ca24743cf84770f0607ec0f68e6f0b8a0d446c74051820225bc02b801713320574237808301e615f411082e70a1e1a6c73e84bf006a395c34d896f002e26640ae846f010603cc2be805103890b9e4e1801713320574237896f0106181c17341c5972a25ba080c0171332270c079815d08de25bc0418607130607144ba843b020226a45f18a73093e002c80b815a838b005c4c189c31332295c4ac89670f061e1473784df02ba38b45ad89d5112636741a28e6714c61e840e28476868b0e0c411405188ce11941cd8a29011a0144602816a85cf20fc4e042ad806a002a0b2c15d112221dc4af891d0f421e7c1a88d4c82b70ac44c640f3936a004c4e0801713320574237896f010605944df82ad13061a5c07987a70b02143c2bb87370e7e3b4c1cd85cb042a2bda079c9b5002627040b289bf055a260c34b801713320574237896f0106270c0ad89a30b46095c138898d074603cc35c85c100ae143c53d867d05cd03ce1dc844502ba1e0c4c88e51129a254c04f89f1149624746fe8d29068a03ca0adc9bf02b6160402b8ec28b47004c0ae844507722f34471886913aa16b42df89f11496224c4a9891d0f3e2d54716834511590ab60b289bf136a004c4e0801713320574237896f010609b415689c30f4e168c4ea88930b02143c34a85770e6e3b4c37285cb131a2bdc0f490308aef1e9c38287091452276c31c456d86d20ddc3a0856b8dca2632156c017133209b40b289bf136a004c4e0815d08de25bc04186071e8a25d421d9017043a26a44c684d905623fc41564165936a004c4e0801713320574237896f010619ac31e856d0ad6270c3d38627134616bc02b869b0a1e37a4569848f131a09c45e6886910de27c44f08dfd0cce047435c87371c66132438384a314522b540b2456b8ada26d400989c1002e26640ae846f12de020c31389a3088a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2fb44c1894d12b2155c0b2890b11321dcc4e084ad1d4222941b484a703de04140d2814198f226fa01bc9c3002e01444dd8101006e051a039c5710201014630381010a56270c00b846f028226640ae8231131a01cc4d1844507720a84028867b12ea08444d4833309da11dc23a8d31133608042b742118bb215ec1588f5b17c6322424f835b001501ce00b89c302822664118898d02ba04042bd8073042208cc4ba809513520ccc1dd847708ea34c41008349002e0ccc23a847704620dd45138a810ad108460398017138605044cc8231131a0574080857b165e11a410589c112ea143c2ec809513521604821886903d2292c6ae8630812b176421d82b108ca3d6c108855080e7005c4e18141133208c44c681010af610dc21f8449088e26a421d897503ee037c10a807308fa3f04110889080e7260c00b8231131a25d41c489c107461a6c28780df03ee26a41e9815d027e11bc1c7808f012a09444ac89670f0a1e0c2d286b90e761bc43ce85f50c6208b40eb81d5011601cc389830b08690946439882707d20f8c0d3819d04ea0efc2d88951160908564cc8017165e0b9c4ac8214846310441284141938604042bd852b002e05044c682311346111419e898304fa3a344ba81f71ca211dc35c8fe7111e143c34d83a314961cec3788280867b268c3b5844502822634080857b0c0e14ac4e1801705b226a41e084ed07fe2de42ab811d19590b661e68a51189e0faa118c101028e0f2c0a0898d020215ec11889751d2a288c2918c4e8463270c0808141131a03d411889a9081215ec303852b002e07dc687888f1122224c4408a4b120227ec40782810f0a39bc71685a50b8a22bc262889f11b6215416c863d0d1e3c942a942d9915e1bc44e089bf115a365c1a681ed083a1064291800b02e60f1c62a42bb81ba0532140c79f0f461d9c3b485f5137e155c61d4231820205044c680f50796270c2bd8017027e11bc118839309be064c23b8983112205944fd89c10f0a1e0c28785a50d720694574800704f60c241d4833d00b22b4448c8735097d03d62bd8437087e26a462880f5034a318c3ad877d0cf106960f68523201606920f7cc6315d21df437384cc8283270c080857b002e2b144a68a4b0282268c222876b14de1af43d081e903ee27042fa89750a1e3f720a0c9c3158a256444c8101002e05040a3c4df130505061bb8f9f08fa016c0f481f712ea04342ec81bc820326d44e18017020226ec8078080820326d400989c11386005c0a0899902ba039c2688f6513061a6c2ba81471346111460889df024621a44ea81011496224c4df8f2516aa35ac23b4147802e0574268898301ce3d9400989c10a1e2a444df81471f6625d415d847708ea0a040f78201135215544ad8a0c8577005c073815d11223f7c72a4281931a260c00b847708ea07a40f78201088215542d28de2828f005c0ae84d11306004c4e080e71eca26341d1869b086e10fc224844713520a044ba814718a201e4373833b0e760c1c389428181ce07dc51585c312b22264439882708fa10544f44147886e10fc23c89a8828326d400989c10a1e270c00b8575028e0a044d18fb312ea05044c182bb131a0f7c13e89a91d560b644df876f09523ac45ae84cc85b30f044c18013138226341d1869b002e3ecc3b5863d05b2223c448867713e222044fd83c90b5a16fc2268ef285b30f0400b8b5508ee34c41008555071e259c1a182c79112106215dc76b002e004c5378ac505760db40f78201144e25344ac89530f92292c44c88d1125a1e7c21884c30b5a1464381863d127a0f0c6ef8e91058d050600b89a31f661dac0099051068a26a430481411f8a1e1471682d90b5a0dc41c18d6508d50d161e683b48503051c2ba89b50026270428780170cfe26fc7d989750502110a163c49716350a0600b87691f6618f430390510d1e08c44d48281111e2244485890113f60f246638fc50f0a38b42d688af114a1efc2538bbe85031a3c31e80171b0e367423a8d3105022534716867c85031f2445484a711de1da4440890b14961fcc33987a10dfa0a3c2fd84e90b1610720a3c575136a004c4e0850f086e10fc22284471352268c1e6867f137e051c4c18ea518ba0a0476541478c7a1da44d180170d1e051c1a281f7145603842e1894d12b2242c44c87d7104e361c23e84ad034222940e384a7029a0b1c339467f8952370c34a8b57096a12f4005849d1dbd19f600b8fc51d1d08c64ba898d07960d14526846504620fc21a2c3cb068919362238449040a193233dc3b9088a1b1c40a8e51129a25640f789f1113221cc6e88a8f13bd19e62a3866f8936133220ac095034d04163b4868f0c7a19cc14582c1058e105408e81048c931d7c32481ec8c9b2fb406f862d12b209d4131889910e6209c73a8ea1012a2a52316cbed01be31622b4c3bb02ba1b1c40a894d1102292c2b48dd0842b1e0c71682148ad310643cf82631ad10e2640a895910e622640fb823308fa390c224838913d1085636982148aa7154c2b48de48aa71264332825d05fe357a129c51f07a61dcc5238779085a094c35a8b671fa639343268e010f2a1ed420a87331e9a154c341462b82e217e4599841a8c5317cc4df462784e240522e0c43f04e2407c4e244df8796137a2d7c03307e5168e35884328b0309b45a2457781be28d22b6c37f04e2) (ReplayFast.packedGroup 6 0xdc2eb89bb0ae21dfc7ec8d41111e27c4525807f137e017c03180691da202561fe83ff05360a645e5407384d2282a030c0511346111400b80130a5601cc4dd85570ae21524067806112da2662030c037002601444d1844500e626ec2b88e4109362bec3ca86b90a56123c58489751a82223c44889f11496240403f89bf0c7a1984030809513610186009852b00a2268c00b84450ed601cc4dd857108de00dc030898d161225d46a0888f13e2292c03f89bf0c7a224448088210aae07b411c8e4109362bec3ca87930f6a3b4c2c186b90a92033c24782050cce198413981010242048c3e387c1103605fc0d0819d0b760c6c45a8ec70dfa29b2080c3fb012b19b4140407380a2268c2228037002614ac2bd807318361e544e0809513320ee418e898d0dc21ba4266812b019e0f8c43489f1149601fc31440ab820a263204ac037002601cc3ca857b012a263437086e9099a148454c81ec812b00dc0098c1b138215ec02889a3088a14ac1bf8b55111e22544f88a4b11921c444df807f8ed6155c4f94051806e004c295877f08de01444ba8fd900fe02544c6815520521ed43c58afb093601e4703409580fe26ec00b8205006e1dfc009852b00a23f644ba846f012a2664138904313521de41e98a5f0f2a1ed476985211ee63e242fa84370c4d02560288975006e004c2b88b0880ff00dc3bf80130a5601447ec89750af601cc03f899902ba1e54055898d03f6025465b86e1135213341dd812b019e283443488811496106c3d0816f0bea23aa055c037002601444ba807f1332306c4e0857b125217044df87731352147c55581c481031d2c333407f806e004c039857b0efe14ac0288fd912ea0f2c60d810d1d2a137c511879513822f8c57f87550a46260c12b86b9091e126c24f843900161a4c33486ed131a091448186ab12661c344df84ab1b29014600980370efe005c0fb805100fe266406f8cfb1352020438a80ab131a3f2c7e98c51086e119c105839704ae39ea055c05100fe266400b81f701be33ec4d48013006e11bc18a8271041610dc1294081806e1de4009801708de27043da856d16c501fe01b80130a5611bc1e58081131a01fc03085e11fa62bec2ab87730eca192c8058b97087101860309028810302041e5801703ee00dc009852b00fe137c4c1837704d211f44488901015617847e98afb0aae1dcc3b2864b20162e5c2a580f5893e002a055c4df13062be405580610f2902ae35c8ed30e5614840f685471b2e123c26a89be810300dc009846f0f6a02044c68cab0bc23f4c57d8ee6810326ec4e0807f07ea004c295801709be344c4c188950d262324386877319c901fe2b8801280a300dc03f8037002601cc2bd85d7002e07dc0c9813f00a2266406f856d19f626344d483d31faa20942e386e10dd21334290812b031638dc088808d0a520314288861f085e10cc21b8331065a082c0598b2f00aa260a028c051070a0dfc4c18df91319014602883cb006e004c039857b0bae005c0fb847b112a2324040898d1bf21e544c186b90dc21ba434984cd0e46148437b81ed137e1dcc5fd4081802e07dc028847b1122216c4478a4b079600dc00980730af6175c2958081135232d44df87730c92155c3b240818d960c540c984df130609a40df831f091e0bbc2a385211add01ce2bd85d700c31d6c5a68afa80a30f2c0098037002e10dc21f80f502be26a44c689830ef20dfc3658269148210b444882ef10b60c7a009c9b50026270401b805113461dac60d808080a326d400989c1006e005c237807300a202ac4cc815d061e1e9c28781a516da2754449806112ea177c24986390c5e26340f48473020217f476940ab80e626d400989c1006e005c09f846f079601844ba8c1b01021da44df86951b8612a47588b5712f633340a3406180e626d400989c1002e07dc07080ab137602042b385b70e8a01845eb853e815726d4055803682030da41bb87410d36260a030c7690cfe26fa028c017006e26d400989c100e610dc21f89a900a226640ae846f061e039c3d3850f034a0f4c080806112e904063d3816480c3040428787a7133207dc7e0806106d21a6c3a08ed30b9617f43174051887e26a421b89b50026270401b80171e3e306c59a89bb0102159c028407388de01cc4cc815d0aea0c3a0d2c999165e09c44c1898d0d362b4a0b2ca9f1f123b4a080c3d30f4e1b946288d6d11621e5a039c9b50026270401b8017027e11bc1e58073020225d460d80810ed226fc34a84a91d622d5c4bd8ccd1b92051e1f882350015040600b81f708ee22444ee8575137637b40404073806e15944da80131382005c21b843f1352306c78f89bb01022cd4028c7450ed21e644df8eb100a225d44bd84d280a303844a74037802e01444dd8205020214ac4e1803713320574151823113462634039814708ee28147c1855711220ccc4ba85f50ee639dc4d482b1112e1574597843b08ca002c2038a0118da260a0a3c073002e270c01b899904622634080852b00a226ec15189a3086e10fc32689a9087625d201bc9c300a226ec080852b00e600dc4d18445140a25d42ab8fc31b7a2ec2082c2d9135100de01b898d079601cc4e18051137604040828a0512ea04345118b97189d041601b898d079601cc08089c3002e01444dd82050a5610dc21f89a9087625d426f8c510b7a)) (q (ReplayFast.packedGroup 6 0xcac0c183928da31b44384c213169505666538b11006227b414289ad02b219f21bbc4a906ed1c162b88cac8e071de4784845b16d6121c1cc8ed48cf33f4c33c46ff855a3cea37cc10504791bce22a86fb17fe24720fac15702a607d45e546dd9a2a1b7214fc9b1164a0a7c0908d368dbb1dcc1ea87648db32ac421746d1974e12142309004867b0dec19e46cf8262102a366c2ab01190d56243835503ae2d821a3c89b0db5073614a83b902ba100462081cd16e626741a3809b1485019e14a863d077205740738067119e3de4425812310d221bc253890b0f9e22a475e899d007e1f22362c46706ea084c5dc43ab8756307235ec00906120ac45f746b58a3e150c3b2407f80fe2472358cab1011a2c1c24144279bc204d4770432989ce13c403b8183035a2ee4570833f13a20c1c214842706520232352c5f91a521852350c5710ab11a7e06f8e208d3305bc21b8f1e83871a6c28981c28d2f037c4ef413d827a157a34ac5f50f491a262e180ed178d1a1e3e683e68cd71d345e144478cd6111a021c66b00850e261c489be85430a844df4323864626fa324c649137d1a163358eee8d0732e44df46818cd63e1210cc219137d0d8e1b189be8cff3f844df467d9dc626fa33dcb9f137d19de55389be8ceb2d5c4df466d97a226fa326c969137d192e62289be8c8f3d4c4df44d989b226fa315cb15137d18a663289be8c4f28fc4df4609968e26fa2e3c687137d170646e89be8b7731dc4df45a39d6226fa2bbcead137d15d644e89be8adf370c4df456d98de26fa2b4cb39137d0ad615a89be85570aac4df42a7854e26fa159c2b3137d12a625489be8aab1c244df45538e0a26fa2a8c70b137d150e3b789be8a531a5c4df450d8d3226fa279c695137d13be3358a14857319ac15c42bd8cd60af2276c689137d13a634189be89ab1a044df44d38d0a26fa268c647137d131e33587128987038c70244ad8d16123c33086990c7a26fa255c25719390e0e062838289470dd424383ab1561020613880808937015c09a846b155e401224cc779190a209480240b981720f82249c45b07a610b223ec4ff08f70e1c394447992ae1e0223bc21b00ae15e40b644758fa2298c1028a3a88e70814457446b8af2307a0d4c1a904a5119e2468487074a2ac2151c2a307c11046232821f1d522ac42084465890e1234228c3b11561112610d8a1915623762077c0ef036d111e28980890d361cfc77d81f6888b3aa4129830703560cea221c3bb083d11060ae8fec887f16a43c0443b8d9e324204ec455013910e6381892d0bee17e40f988ad0b72186c10187c8886b27c422587d10f7e10c60b980c08847048c0f58150883b0f347db8a7d08be06c40398e6c882b07d40d34411873a1212204c9010c210f7e2db8abc876b123424384631841090613482408753114c315439b883628c43c143979b560bfa12dc07704b50e4e12981b8871f07e42bb42db840600fc30d80a305b50e2634a87050e710e160698a4e870716745d7402f805e13bc251437f82ba0eec512437d84ca0dec1f38a8b064d0dde293812f0abd08ee11d8e1084172be410587751fa50dd62468485044a2ac211ec41b083205c40b98c9e84771b5455640b984a2006c20c841b0f3e1a9c11e80b9000502de128801b089e2c944d884190f3e02dc11d8c8c86e305640618dea86db0a2c48e435b89320c0c42b88a086931d7c3258678868b1b5c19384dd0cd10d0e2118dd085271be41498674867b099416943358b861e044ab80e111aa1512199c3b903fd0cb612b827113120bb218ecab507cd0a8e4ea82a2863738543c3430f870e0dcc53142e78d821e02151c95317d90a863b7851f0eca0f3c0f641cb88a6106c0e587a085331bcc1be42818776285a12fcab118c109661b082e284ab0c2c4a2833a84a73aa41838fa681031b54562895912a621cc481808107c109462288419069a1e7a124c3e712061d2c51c424183f216f436a878712b2209c4308cd913ce08d6178836b063d08ce26384cb0ddd068e1bd81a28463242c5258eff176e17cc659828b094a10dc2fa8f4a81f703ec5f5416587960592116c24504921032110c1cf123d020e1139005010508561eb8c6684231e145078a0c84173e1c726420584ea3ada100ca0900e202320a3c5b30b4e14ec0a341fb8a2e2a920fbc513171907be4cc898312ea0f2c12a41c58b6638c20e1c055097106fe33384970f7906967de8c2f0f21068e349826905a5067612c828f19b9062e28683a9048105fe0e1833482030e6c080416582722c5a084c109208d057e01c8d3e82ab38d42a141479b461992082c3c71925040602a80b280ff0d443cf40738ef6168a00bc0171b46199474b866080c31dec7b1405181ee2f8201bc7bf12a2097c1f040178b5a3622009c01700a2268c22280370efe004c29580611fb2175c4dd82a1133211bc2f08afb1fa601cc4c686e10f221ed463c89bf1ab2223c4f888810dc2268c03f83a304fa0ce473d82ef13520f0420c407f9346260c5bc82d909e501ce009801700a2268c222803700c2175c4dd85710a56155c2f289710efe3f642d28d41111e224444989f114962084480884900fe26fc0398983020a069c0d180cf02de152c247849f0202037c4cc41018c7a36f41f882571e6e033408e81010cc90416009852b00a2268c00b84450ed6) (ReplayFast.packedGroup 6 0xb8c6fb876307ae0f546f082ad00623862311c22b0f56122a0e5cc27181207264cc845b1352309c21b89c31382340c4b3895f10e622244808f47131a0eec20d816f03923b644ba41c98bca087c797402984f226644c1877105ba191c4b481c9005210dc613845b0c46072c115812d0a2215ec31c412d8efe1eb44e08d03025a257a0e5c98d0efe072c2de89751b4a087c0388607037a03e47ad8f2704ee1cca0e5c98d18da023c0e5462388b626346138c6d011e10dc2d281cb93520eec0ae8785129a220452581cb083209443cf86a7010a2e9442a8ce1001500a60e4898d133225bc205811d0ee610343b18de104fe0b8c01c8025005225cc2a585650c461dfc40989751b4a178c2e889b911f6181a409c0df1025188e3108623091507264cc852b02ba25bc31e86d50ee63d644d483bb131623fc48489031102289443989531f421e1c06f80e301a6161c220883310323d7c17981c893172664138863d062a198c34582e51e6625c4116828893131eb478d89c084f33b6c13c498791ee270a13cc3cb13060b744b482e304f20fbc4bb8ccd004a2e9408942798ee2260c3b98278902707e44098bec85bb1dc44c182dd0c8d26065cd8ca685bb3084231839f131a0eb41b4898108160b744e08947194e26624c0c13b184125de8058dbe8c8f1dc4323898292e7378449080311dd525c62318c271842301a49ac99913520eec0ae8715138625c43c189350c82253407180d31102292c3df825103961f424b8c71513863f9c5e9496d806605b24b4c98309361dc201ac1c3006a3aca4a8c17502e2298a4a7c04b1e6117fe01685fe8d9f118c36749498776278a4a2c7ad138124fe2e18fb8926f37842ba4935933226a44e18fe7167d148e4398b4481eb148c07a492d9a2a0a9c3cc41df83be2d2a495c57b1253143c31c491994f2314a48bc50f0e6d0e4e4b9898b0726269a1ccc3992009031e0638bf08143028430a49058b4a302a309c0570afe05b2050c0a10c2523f63d68229091513563b084d491ef1eac1da8899042e30842424153875a054c3d6848482a71eb444c409982a202640a9418987b61b640c4808c8d4703ac24b86a3198d01be1d2806f067d23be558848891d710b4219845f16c906b60d6825291cf09b43638ffe91cb09bc66d48e382ba2fa2470cbcb1d261faa46fc76307a204f2445c3b9133a222c2004577851615da46ec773184e30cc7a840838f5a373a00fc46b026a020c554401d803e00741f448db851604742b448bd956210b2455c63b09d9229e10b86010c6d111e1d784469143023c04a489f8c66139c31b489d85162dea44dcb1914a617ca11eca4b11021b2c134837b0d2637146eb8f9f0c2236bc6a583450cd2376c3a58749012e348400c81cb1cc2391411e88970b621e6c2c74899984e08ac1da489782e605d44ec4895890a121c10b8c2091270e8c5c64891867e0ce40538ae284631dcc118488f8a8612a4615488d9f8e18ba43ac5ab19d51cd622d8467090a1cd45dc486d842e08ac0464863844612223f0c69b0fc1212610f8dac908304d4114816b084e20fe0298c271605201e2ce8604900b143c2798fc709521f344038639097a30a476f47cd8f5a08ac10b87cc8d43147c2a184a90d4213cc402483d82e603440d0482f83e2298a415c3cb1825208e45388e88fef08ac1d884888c93150c28f87f685431924150400f801e135c03640998132083240bce731369203e28586388feb1eac3fa46d18456309a088c193022119ce3688ba68b431d2c1fb86728b37144425b45998b32166a2cfc59f0b421d9214cc8e711ca229446584a70531202610b808c84f30f2c13c82a511c23cfc6138c2100aa0b8a403c4a91f8e12d2402c50f0af617f425485a30cde12d2174c2a705d11fde25486a08feb176c3cb47e18a1e1d0233cc6790bae1e4a3ecc62f0c72076c11587cd811a2d2c2aa873e8f8329e4114863880cf1a3c03340958eda025214ec76d053911e63638478813b1dac04e47b98ed620aa149c6910525040604381008f1f1a6c3c7473583b21cd21bbc57906ed0eae11283aa8f6b1dac6c647b18ed6299233cc57b0cf1020e04480828f5f1ea43b846078c0e1eba117c607045d17be30385ee8bd7181c2f546058c0e18122f6c6070bd918de31b89ba8c6318c44dd46358c6a26ea319c633137518be31789ba8c7318e44dd4227844e26ea115c22b1375085e10b89ba8bfb17f44dd45cd8b9a26ea2e5c5cb137517262e489ba8c47188c4dd4229845226ea312c6251375145628a89ba8a2314444dd450f8a1e26ea300c6011375187e30f89ba8c3b18744dd450b8a1626ea2eac5d5137517762ee89ba8bb7176c4dd45058a0a26ea2ecc5d91375087610e89ba8bbf177c4dd47ad8f5a26ea310c621137515f62be89ba8baf175c4dd47a78f4e26ea111c22313751eae3d589ba8af715ec4dd47a38116021c49a46798eb61dd43bb86788f33150c25484d28f1f0eb45fe4771802626ba3b7c17f1e050c8e22783228ecf251419b474f888a120a3a3c8690e7727c44d8468797aa1a1a399c7331ae91cd60eb81d5158508462a184a91c9503be0c280ee816f0eec0ae87850422238c4a689f11102292c05b47298d363bc238ec7731eb11c4e13c82a70a523aba388c6f109d91c361128df48c4f1434313470b844a15d21c9c9451772))) (q (q (ReplayFast.packedGroup 6 0x26bc0c9869313820a543d687a9028217b244bc743062a1a4c4e0868b052a0a2c44b81411369225e4cc83cd002626bc0c9852b0f3212a440287591a2a13a42f68b67034a246c4754743862a1a4c4e08013135e1a2c14a828b07720ccc4e187a90f3212a43ac87611a2a13a43788b670e86285c4348a4b0f6a26a4219859703491d0e0098743135d210668a875f0ae21c140a08f4c9073172c2ed84cc90670ee415143238a860c8a40cc94d12b222044308101064d204e4ea895310d222044f883b9089e1e143c18b250b723602404cb3d1689201e5948b448c8b345400542bd95e20af2318c3c1089e10621a9c5110c6102861a980a10fd5054e32281528e6734144c64703889e394c51e87a48dff16d43c046b18ed6115c6a78e9f1d151a9e1d3898c8d0b25844a9876b089e1e843c085f50b4a18ca272c4bd09ca12ec058896c8d031eec6a746798b6a104a338c4370909191e243848d1832078c1ab808c8c4708a43d584868bff18f42488d768b3f037c3d945858b0a186a2c6c5f70f3916162c286188b13146c2c3c51913b1157620d8105112d153e3ad87750eee19bc2a644df8052268a25fc9ef13b1128e3ed84550129127e3bc87630a4a149c5b48bee89171d6426887911f7a1bb21ccc3990945111e2fa811d0c95102e2a185591e921d7c3ad84ed166e10b21cbc1f108ae0e5a1f1c5bd15790f5e6f28cd487ab147c108812b03950ed63d586788397150c0e542dd8f760b721cbc1230f7217e40e9438b84722f2a1aac3c10f6a094420c86a7047e0e5a18dc7ab0f2d07860f0880680370b9c3c086d311690046008801b05ad028e39180a30e41027e04f8d7a85c717d431842e1878a3e4216ecd4f1ae10b1e3ce879f08ae17ea154d00517b611aa144c7ad090e0a2424242a594f22102147c3550909075e0eb808c8513085c5a542798f5a1f820e5c51f0ae2072a051c0a3071508f62bd8e4081eb03d42a741ef85663454279879883cb143449641d58bee34f41a980a10d4a08220e5c4a9195a059451b41c9852a2d0c4fb8efe82cb07943024153851e2b7a096c815129a25644a98861120608f2080c06300be029e1e086f880df260c5288a9b1736402c1f94047808e106c2c4858d0635011e4428881118a25342c3878680871bf417b82c7107100a64c186470ee200a4154804710da010c12b898713120ed2021cca70085011e02183dd130600a4154828b0ee20b74323896912de011c4e181ef194e26040fc82e109be05944da84370b6e25bc4da85670272149c3b9876914d617d42ae8f43095e129403789c10d1a2922037c7a90d09011e03789a900860f2c4c1877111ba023c323876900520a94145896912de011c12b827d1736263405a8165158a18f436a8437129a254c5258cdd120634943d0879f0cce17dc38086fd0fa2298c24a87be808f0f2c46e808712ee26d42da8785129a292c0238ea51a063b2c4e040478b6a1e144ab88f912a623444a68a4b121622042b3808f008e0fcc34580cf14aa315c50e83df0e9a1d2469d8251207619c2037c0430796260c3b8845b02ca4032021c98312d2191c16e8771005201bc4b7804313321c544da82a5055211bc0a9812d1386029c34d81c912ea037c0fc8bed12b215c44398827152a016c08084831d4a013c24f832d05da12fc60183e7006202c44d483b7124e1ac2080cc270902144c08041c99d52120c2318c271d96015428985ff18860a22096c7af041501be4c189690c8e0b743b88029008626d4145896f138204b44e181cb03922fd4241851f1d4a26644b4896f130600a415487711d5225d406f8647054a0a2c03783b71dfe33cc1f1406f8ee609fc46e806f0f161a043b241cb85160aa4021812d138627044da896f03923c640e583d30ef210bc241849303aa38045d580051d49072e4c6899912ea25bc06f8949135104b64e081159df22052021c2a912de010c4e18115039621b4241812d1131072e4e189990ace181c80c8aa112e9045602189c312de266405387ad022a118c22d89a91e2a095c76541158086270c05387ad0b6a25bc2b3899901ce0aa43c28f1712b2254c12b8ea5104e234408a8f1912e904562da856701ce14ac0c981f9022a013c68040a783961212021c99912de010c07387af0e0626a4053898d0d360aa413c8685091602c404681d703b618f41388c0310d20dfc3b985170ac612bc2ae42798f5e072e2238c26814f2fd43728d05184e22440588d0a808725bc4cc80e70a560a94154828b138209e44d4845b07a61de478c81cb09061ac4249842f12ea159c05385b705c60c441ea833f00863db43b9859e87ab095c5ac890d1dfd0b8e22d83d30ef213242658c610bd61e5213cc999138225bc1458eff122a21cc69641cb8f56188c404848a80531dc416e864712d225bc4c18279133200a44da8817039637dc21b845b13520b8c1ea89c113320eec0ae863d0d1a23dc2b385f312ce257c4b1887313ba22e44638e3d07ca07141318d7687ab302461342e388b6309c04789711812015434589c105c63f9c12b8934839709e4014899912d2205c4c182dd0396191a18ec2710639072e6f08f3307a626a4027869b05c6270413f8949131900a613c89830ee20b74323896912de00a44e181cb08161ccc46e83d707aa378409d86ff12e6120c2f2822f0bad1cce4b781cb00aa) (ReplayFast.packedGroup 6 0x2e143e988f902ae069c0d086150c36024400784d70b16341a09bc7510eae1d4c35a41098d221bdc27f84fb0bf21fcc32182671eae0a4a07dc77308d604d41bb804d0cfa002a077c2b1035a087c754825303520c1c0c281ab0ece0ab4490854d0eb622f2075ca4b0bf2115c0e087b91a52074a068c4a909d902f63e085910c6d02c65fc808c80eb113c3d2406990660802003c2cb058a1a2c14a828b002626bc34989c100d226341d38075000e2664058896f017a270c068850f045229e43e08c310c6d03461dc898d002626bc1518975040211244d440bd874e3dac37283890e721d042aa85070a264014266808d0912164c2c881e30c5502c64cc8013135e0e9c09f80bd01a2270c7b586e5090a0e243a081d912f6143c058822e81a3004c4d780bd03d21e6442089b510d6201205ec0131b9e26ba003c0750d26270400989af00d226341d382cb0d160a5414583f5017a26a40038a8912de150c3cc84a90a4e210427489b5100a1bc42aa856701a2122423681371e7903462278013135e1dac0f48ea912ea038464a8157023a202c2b18a4b0d29001e14a868b05961a4c4e0806900ea02f44c6828b000e1d843cc4007989e004c4d79057074e001c25484e907e215540158312817b263400989af074e0a2c05e83cd189e034425484e907e203bc01980250e5a12e2068c00b0c8a303205ec98d002626bc1e684d9074e02f428787410dce13343be818d08660cbc07d8804817b263400989af0d8a0a2c1fa81e1131a004c4d786c512de0f3426c83a70ed610dc558851303161d0439f84cd0de21df40c68433065e1e7c07d8beb12ce26d40678a4d0fae159c5c840758d26270400989af00d226341d3876b058a1a2c14a828b057e1eb43d489c30212136406889751066266407580bd0b0617dc266811f09060b643d08ab1136a257c03a851913ba27d4671896e81d7004c4d787ad090203ac6278a7c81d70fd454481e0817b1a4c4e08013135e1eb43d489c305160a54345876b00d2263408480eb074e0a4408f848310322ac436086d3017a023c133902083c31e6429387591dae29140f0862a8303313c5f580ef989e2ba419f802b0015034600989af09b20e9c15880d101de053426681870efa06040058077067e00c40da418187b6380c36c845f08ba287c61e89651db905361d380791716053476e80f7203505361d38b8b00f20ac400582ad0062381c19481b481df004c4d780eb09b21ea44e186b90dce1cac40c84cd086e061c7c4894109a903461d380d081d71ea44e187ad074e16942de85b512ea26d406680d1888a3aa4240872b136503361588f5b04b603bc00540bd92be27ec034898d002626bc084869313821ea44e187ad074e1dac165868b051a1ae432786590d821b4c05e80cd11720edc1e283b913b226640068ae9001603444ba8a4d088a24143c240d192be27744b387d70b7a03444b78bb511b226d2068c1f905750336345869300d204243278659002626bc4e087a913861b0436980bd11961ae44b3887f131a1eb41d3876b058a1d341ff84371a9e03341518999079a2ba4068905d12dd03460fe88af12ce1f5c1658f9b029a159c068851c819b1ae44c68013135e1d3c4ba40bd92ce21cc4af898d0ed60a54146828b023a0fdc45c8517017a276400680eb12ea0ac400583db030206144cc8cfd019903ae05e811d115e257c4ee8013135e27043d489c30f5a16f428e856901d615942a24181879a25d452690068213004c4d7869313821ea44e187ad00d226343b582c50d160a541468291051626a41e0844f030208044cc81090b4a206432786c10da608dc45688b50f6a207442b896712be0bfc43f88891172108459280bd087908de1e0876b0bee1ec44b3895f10fe22e459285170a32047438289b484032d1405b85a910250606227876b17da25344408a4b06a9042600989af052a0a2c4ba83a70f3212a42d187611a2a13a40848a550aaa1cac3228ea9040206040db40698d26270400989af05961a2c14a828b057e0c543a1899900d208dc3d489c30daa0fe42f689a9089e0c8c3c143f985160a54345874313320afc16482cb0d2627040348237002626bc3d687a9138622644b786d50ed616f40fc8ac51f3e20644ac806300be115c1fc87d71d3e03440a645ed879a1e642548d1509d2295439883f1133e0a1211bc5ed12ea266411b885912de226644b87988f83143c3e048978ec2345482e4859802626bc3cc8841136a201407085670b6a07e47dc880d02ad17b64cc8013135e064c18a879909521d8468a84e914aa15541f88ea91a4d08de57c89c280d31d0c4cc86931382004c4d7868b052a01a44ba823713861ea44bd84118eea3e1a11bc013135e0a2c1fa8859086e113c4d483cd08221eb42f681e103062d2c6f78a45046d17b62f6842e90b31b542d2876b10331e044a68a4b0f3e1bc425484e88823004c20889ae864725344f88b25023a292c3b587a1064617d43af862a8283154c26640698b4a0b2416281411352113c03489c30daa20647c740698d26270400989af0d160a5414587a900d21e442f6c7590f3101a634989c1028226a422783c10ed60b24162829505221ae476985830b96164c2c885ed05ee216466c832700d2040445682671106257c3d2485990b227c45928887823a18aa2f6c419110e0c7a0a0c8970026)) (q (ReplayFast.packedGroup 6 0x17464cc8b2f0c5a25d42e880cd12ba20244d4471f8d26270209bc68f026d03be3a38a12819b25d44d18999165e080406680ef135103364198975040203344d447118d4e37bc3888c268ba7174c4ba46b790ce22442a545778a421ddc41545538ba225d2141cdaf13b100ae1418d9b004a00ac26b839f170e0ac2167c7610c8a0fb401883ea83c31d543af81e0843b087416742ff8832106c17f81750e3d145613684370ee21e9c26885530a2a2ac44d48b45124e21a417784f313e21adc48e87510aed145628a83b10e79249e4938b44806f0e141f480e3006d1e9e3d68770881b10343d385cb111b143c446492d9f8e18e2446c5fd11191fd607080df132510363fa877083af103420782b503ad24a6114848c924f21a444086308feb1e9c2088ed30fea1332491c63f0d86198a40ec41908360bc44a847fd8f5a1ff20bdc15d0ed6263a086c10d12e9006e1e0844f1b162c2c0bd881d00352486558842a91f712d456684bc88cb22144a9841908361e1c178817502e21192344c4a9073a1cbc2dd84e91a2a0ada0acc7cd02b22e9a2a0c4a9096a12e42bc816100b2267c1f8452f8e9219442a042bd84e20af223bc9c108ee25d407687af04e2004c0ae89af13861eb436a8a930d123e345968687129a26a429786511b3e3df4512447793821ebc1388013135e270c3d6821b0daa16d437f895910e623ec4d18f7d18460f9c4c180cf08ed23ee4b4823b01f51ece07687b2907f21cc601471f898a215210cc05717fa086415588fb0015007e41f801e862f0c5c2fc871e92370e7c24641d183a2028a0fac4230de607d475387da9223080c7538156802b00544ce49058a86040a47dd005052517662ec897491ef0e0c31a46878b8603b434342cd86f6099416648eb8af606344944223844625d23e6c7cd046d16062c089a888a31eb4228828888870bfc22148e3840a3a02382c51f0e0904c61e6877308b63d64576857515120ad4159813116e208945d583110c35040e0f283770015012e081804b02d915b62aa83070ad92376114861a915709a40d181d314720a2c37888aa91b31eb43e046db92461b6a3ffc733200a11841ca8484885f0c2c19d432995ca10ba12ac96f1352086c0ad82cf1fe2162c0058077036a061c19484cd07fe09522c5c3db030a01840da807100f22ac42c584cc859f056c7f88c0b059d193622d864c846f15ac3c880130eea26bc11b8afa852f0a5c3ff47fd9696218a26dc44f09b51c260bd8a8d0fd510d621a8b4089430ec410f8c19091111963e484a088a32ac4115846484a7069c04b850304a2094a14ec2690d1e18f414a8e53089e0f0443b887b053a364c4638e0905e61ff2175c6b9073107de0fb845106e90af636a868883ef121c384837480231a3c00841c3857a0baa033c26d00cd00d604381f7038600d478e40d98a36036429f48ad8ace34743f486f503e624e447c83de8bff125c2ff48a18406353a44cc49701ca2e62449c10f05062f62448c28304f6332a07ac0f50a911d3e3ba874e90d721ac665828307dd21ae3b1827b07dd219e13d82ac90b30b0408a4357891a30641ab83b285770aec4c64237846e2632077c0ef1319215e6ec898c830306044c6414d829a2632066c0cd1319122e4a7898c862b0c54245484998ea2632412c89313191fce424898c8f9b3e944c647358e6a26323b3c89113191b16362898c8ea7339c4c646bd8d7a26320acc31502b1086610c898c8c5318a44c6441d862a10723a7cee71319126624c898c888b11144c644d989b22632233c46713190ca6194898c84ab09544c64233862a08ca3a1c31513d901f618a807c8e7f3db44c642d985b22632030c06113190b3e167898c8e73313c4c6472b9cf62632388ca1913191bbe4db898c8ddb24444c646e9862a39b2373c31512351b965fa898c8dc3391c4c646df9b9e263235acd8313191a56641898c8cfb2ee44c6464f9ed62632321c94b1319186e642898c8bdb303c4c645a1862a2d9a2c5cc3f131915a6621898c8ac720944c6454d961e263228ecabb1319135e543898c89ab0c5454e407180e22632198c33113190c16182898c86570cac4c64395872a2632185c30b131911ae370898c88930c54377443d862a1bb203bc07713190c26184898c873f0e7c4c64285862a0a121d9c31507650c4618a831086770cec4c6407980f22632210c6e913190ce619c898c867f0cfc4c643ff8dbe26321fcc6e7131909fe13f898c84ef09dc4c6427b84f62632141c28313190e8e1d1898c84fb09f44c643a5874a26321fbc45b1eb20a3c57643a796f226f408e8cbb0b410e664ee89010a7e1d246744389807e354a1afcf9b1d3e1ac41fd435595d2263219bc43711422ac2197c0df18210c8e7aa8efe863b022c1098ff2862715cc1894307860e2632189c51f145a38dc00542c587320dd2001c26304ea000a15dc337123a238c21b811d1f3a320c1128ab3009600ac0b4422183a20882158c33713190a8e2a18377095214340f28b4f00150a4e0b580c302d9020e041898c80230a54600826d122a21cc43f884d179200440e642098412384a12dc08510cd094e3e488c2846f1ba43d483a706be3daa0f0c9f1149626c43cf828b0e21074e1bd8e2e83831b2c64841ad984e12120d4c3c11449063628784f30f99062e1dd831c81232a644c6400f83f2) (ReplayFast.packedGroup 6 0x1a9c1c943918ace0f7a12cc47f04b10e2e22b87b8837b09f40de437787b21af213cc3ad04f102be057876686bf332c78742d38b960b4a1a6c54306ed08563b9821484271a444d189b5133203b410943478bc22122147c3cb1be60a3c207433587220d1c43242d38f561382168d0050ae603cc7f942cb84e22c045e642658d721b543c889c284270ee4132837b1c4d02e652588810776057405c8a0c834f03840fc81a6817b1e9c53c850f045202f2099c0570af23bc4610821302650b2670a878284d70eb43d6892884ab037c58642278f5a1fda10ec2510e12106a100c2870562396419f41df84d626620e3c3c10202105437c41bd873e0ac2081c1e50952150c286902500ae15e43368ec509ca040c3668e5a82b709a432082f3078e352c41482c9063d05662a48e1d10d5053674f82d2826316d42d285c3043a25d207fc75d07e1022e25484b6805f20544a989031dea2164780401f94f2007a011c1bd12e9007e029822702d9006e34582bf002626bc347801b12de008c00f8999005e26a4098808a81631d4c54480910015022e44b854309520d8c53e402f8d26270400989af005e1ea44e187a7003e26640118975003625bc3478bed129a15e44f88a4b0cf6268c00380518f62111c77b402f8d1e12a400989af0d26270400d896f003e26640fb89a90d1e02c4345805113460f2c2ba8513044a014c1d889f5005e12e2028c007004625d405889b5002626bc34786931382006c4b780510b86022c36f8f8f0e762532045c02312ea02c400989af0d1e1a4c4e0801b12de01440c68bed11222562028c68b138610340288af880fb0e74242855506c213a2028c5790952223c61485ea803f008c4ba801b12de1a4c4e0868f016226d400989af02ba03b400f89a3000e0ee45e4886710d227544d489f112a610041fe811d086e01445f689c30af21ea424f8cac80a31eb40c6840d0f82215c4e185a51f1d007e0ae8773003e1d8c304402380a226a40c9801b12de0afc34989c10d1e02c44da8013135e1a2c01187a70f52270c03e87111346022c4cc8b2f0401022e63f8f7106ee1ce203ec477133231fc7b88579112e12a433d83628047014400d896f002626bc10d8693138219cc25089a3000e1b7c011848d03be121a011c9a9043603bc4cc80ff0c8e06d4011807c80a3006c4b78013135e1a4c4e080b1136a105c12a8a97133211dc3398f7d03fe0b2a00dc2bf0d2627043478013135e071c4cc801b079a022c02884d9029a1df40c381590db105363538f77099a11140a64159832629340ad821f0fe615a42c580490015014600989af057e1a4c4e081c701160b2c34580b10d1e006c0ac89a30ed6001c4cc83cd136a1b5413482f90ace0b9c2f48781091e194424b894d12b20b844f887d7109a0e5c1af8051086e117440c8d3907d5014608e85a309520f3415f8f8900a2133428384b90a8200e4024808f05a2002c1b5838a81170afc345801301621a3c34989c1038e006c0ac808b135d094e32c8fa311ae23443eb88f51aa221d41f1423783f2159c07083350826123c40688f302ae3ca41f141ef93320f344e187a91ff2408c2ca8ed2811725d44d1876b13320f3409f89b508a2159c17381f90a8612a411b808b086e2ac422e8513056e1e643af83eb07da267c00580c30c5617d4535408b88a207bc044808b073a08bc24142379a2a337c1b183f283df0f3415b87990eb20fac1f68031018e002a0acc999135e1dcc22d8aed0e3a0ad415984a9140230942898049133e16bc25c401b838e266415f869313821a3c05889b5002626bc4d483e905ce006c4d18159046e25d40f78ccd162108de2b38bed1c1e36c40fc80e1129a25643a687450cb2124452c88811496209c3c485f904a505664cc89c305961ea40ac401b802626bc05889b50d2627041f482e70ace26a434780070782113c4d8887710fa21e444189dd13f62e1447c89610036050c2a282370cb21ea43c089c285cf16dc2da82cb12e908de4d485450cb2125c3c089c3059623ac11b401b93f62774441844f07821dac2b380e101ca03544ba8435117214cc16587a11a4a1ed4173801b069a10e2165c2cb138510d63a486410c7e19443e38bdd0a790fa634989c10d1e02c400982f9135d071e34989c10d1e02c400989af038e0be63d68804857b1eb422d88570daa0af41f4897510de218c3fe885f06d220d43d142cb8f52104449c41c7816226d42b3826d027e205c0ae869313821a3c00989af0b4639c44e187a90d120fd449a89a907760f944348871170a1f4c46a81430a5e289449c89750b6e1a7c0fc8a2f02ae06846dc84350596071c17c8c3892731ea44bd8af8926b1de41e9845b1ff23ef44584689857e1a4c4e08013135e1ea405888170d1e1a2c4d18007179221a44f889b1123a26a421b90230d121212475c6f912e92246003887f1361219e4d88be520b12106738896e90132cf450641b7836e25d231bcfc70bfa18da3a3c9a90e8e1e1a3aac7ad174e1b441444747929a27c4729471f8a2640222cfc96f0ace1a7a058c68f016115fe3d688ea826f167c4cc40b181621a8438f40b183961a2c38f81370afe12a432488410b76180c2aa8bdb016104de38f81370d160afc0e58521095215c432488410b761e643018555011a144c25e80490e8e00242b782b68e8f12a409e81ef0015)))) (q (q (q (ReplayFast.packedGroup 6 0x1a263d485ef8ef2174a0dfc88113e226641dc827102ba26a42278b25083636041708105089a06fa2cec9b50aae15c410843a58aa616740db439587e6294439c41ab835610aa085c10b001506261d2867d072a060c0c485ef03690b0e0a181c513de298c5e582c3147500ae4c1827d0dc229f40158dbc8b0b05440908bcb0f7e244427f8585199d1a1e14a863d07721a4c1368bc9109621a4437890b13c2300438b8a388c7f145c29944b984da057448e844b000e0a342728663092218fc17f40679346019c4b743cf8b6e0a16076868f179221a4438886f13e223543e789e10d4607320eec39f0a91058e2b3868d0c7a233c438886f11aa27840e289ef14762264016ccf5115d009e10d8af307da3edc1f983cf050a009c0168163004606d42cb81dc829f07e42de80e10ace3c845778e9b0a8a145c27c85f5091e12a4315814f097119ee3ae8a9b14aa0fb225fc5b701c2036425f466d93322f3426f46479332137c40b88ce8ba71e4457c85d31da5184e7ed8612829f04740a7441f864a066c20f41c3963a070a322c7db11c118265af84cc81fb03f46b145ef80ee002a2f5c2bf09bd11967328664816702345ed80b2887b17fc2a24431888a008c47b81b888331e447de86ab08790e0e8118fbd08790bde038853d0706008a0cbc487090a085c5a4414b8daa0f0407085c308ca1e1c468894d12b2255c4408431104e106420d8db905e60bdc17889e7103a1fac0cb84910f761514139814b0f89179e2ea880e8bcb27042f1c26d0d261b1c34345e1816225ba2efc50f0fc2020c31745138a1e13cc28980830fb10c860f883208bbb087c1078ab10cfa1212195c1830655173620a851f17ce072c08587770dba002a104c46f086e309c047820920c916be35686ab0b750f661ec84e0867f108419f4599830e14f40dc8ab106630cc42154593948a18aa2c5c4450f2d10763bc8ff9083a408a2b9c7330da212f21efc21b0046058c0da85d303b9096e48589f10ae20e9c324415987be096a068c57b02b101862a183cd08563b5c0308307166e1d6438780d08aab103c03c8022829f00e40a745418db2060c0464509821a3eda0d6c733041e087c33e81ac89d313d403d44bd890a121c1ca886c893b08ac7154495879601f2224c33b067200b403d40498092142405944118a3e2d440e58649069a150c57286450b31101e08e870487d310540868be687ab15c415183d4854315c4150888f0395056608685d902b101666148058814f113c053849510390f8e227881c86cb27544818c6881071dc43aa85a50d72020c15b898308a20be420689c30e8e268a144c083056e0be42d2840d0b92260c4e1823b1eed020e2788083081a1aac22440838512020c3b8428986ca0a243b8408390da020a188c22309190ade34d850f0f5a29c2113c7ad0ce50696044808708da089a0b0c57107a904ee68d84b880fb0fac1f687430062044a01ac4a90a8600d202cc4b51dbe12f201ac0590eee1ea43c985930b22058401a81a500fa18ac09d84071696121203ec7a909e601f415b41a59a2a313201ac1610f5215a415581a5006a02320d2c3ad0f5206941d687a90909058602c87770f5215a4279879109d21cb447d856509a634542aa87930b22164c2e985a5081a0584339896f03f23d0c315800b023a28044cf8049194e12e43fa848f02a220344ee85451369058602c87770f5213cc3c884e90f26165c26987610ad6132c68a8555062210cc3978161157202320d2c1d909190586043846d0909016627987a902c2069400284a90822133428386e31be21c7c3cb85410aaa13ac25c80590ce60adc3c887590ea2134a0b0c7a902c210447de84cc82c334543d484f30ea21de43ba84cd0a0e1b8c38f83e30a8212a433a84b50972134c1b18161051603fc077c9831352268c0778998834b002c3d4856909e610342d184a9099a141c37183e9093a1cdc25c84b5133e15042aa8039009a15940d28799056e329c014896f0fea266459781f9146906963ac81a48ad31ea4105455f889e220452582510c6204143da82f70f7624922adc18716d50bae3d487cd0f261e442d282ea8a93086c24645418a522e3a1f4c3e90f2d14f603881b88a6717d4443451389e6245a195c1b9065610aa272c26d16623ad20e8c6f7129a25544858a4b1192272465981d10be513861848377030e10ca0b2c1650abd12de0c280608943013407e816c81332f2c48f84570131127e4a6895910e602e219fc079067d08be04e83d683eb037c0fa4193832608ba23bc1930bd5111e0c985ee8227064c08941198326046203dc19300f5063e0c9818e836b06d44ba41b9837225d20ddc1bb12e911162ef8974887317744ba44358b9a25d2107c20f12e901c6038897480ef01dc4ba40fd81fa25d2085c10b12e9087e10f89748437086c4ba44158bca25d207cc0f912e903de07b897480f301e44ba440f8bc625d21f4c5e712e9061e0c38974835f06bc4ba41b3836625d20c1c18312e906ae0d58974830b06144ba43e38f222dbc3cb40a18d4a02820e6c26d03990ebe3a48d76874f1db41d340eb8ed603aa01ac3af006904263b48108858f1dac163400384e2000a1efc4550ab50f1e3b4870287630eec6e941a78b6e069a17cc6a105f1075e3b981d683831a4c0e041d38d26074a0a9c76902a50e763ab88de8727) (ReplayFast.packedGroup 6 0x292c4f8844f0f622c940f0853280431f0c4ec881b02fa030200dc9c1003625bc00989af003a064c01085bd017608ec07b89b50102268c06e89a90e3a3edc159900a81bb2b144ac88610daa09a466c89531206209c4a68a4b110216f40fc815b075220f412080dd0f7608d43f54081803625bc0c98021017603dc4da85bd04760fd4082808113510416562895910c21b541348cd912a6240c4a689f102b632bc06e824081ef16f411d86d509e612a411b40bb803a137c05d806f136902ee3b5819300422b144ab88f912a623444ac8827129a292c4aa85bd003625bc0fc86d50ace038479081a7072234f47d786a50cd607143a4806300be140c67588bf11761efc3ea826105ea0a5a010c1930daa006c4b7801d004203dc4da810d1622268c0828783136a09a436a8081129a25641cb884d149622044f8876b13520f04227839b13622c9458580bb000e0e2410e410584d21b5470889f9174223fc48489030e021bf41bc839712a61f243c0843f0b7222d207bc021003a064c36a86ff12a6240c70884f3095203dc4d1867514aa2c4207bc02103261b5437f895312063844468801b12de25344ab88f90b4613cc2b3801d002626bc1738faf12b2213452589f104d217a424b82bf0ed603dc0ec81051a960b6c16e41058daa1bfc4a6801b12de159c4ab88f912b203ac3eb82690bd2125c2488953000e194408241d9879a1dac1fa84a90a86159c3a68ddf179e028406785f507e20d8c3ac875f0b261ba2082c76b13e2159c1fe8401144a115429a81431dca2f2c17a880081ef1dac4d483c10abd008600e8013135e064c36a801b12de260c26f806f0ed626d417385670dfe25344ac895312ae220452588d111f21a947d780210e26017652a8a690849008603789b509be18f4010805d173603dc7db405d879a1a6c33d83f31d5e3d7452a824d1179011e2468485043e2ac2010c76b0daa26a41e0844f0736011c082821d0f7a09cc24b80e5007601740104193803625bc00989af003a270c2b487a90b12159c09381f903260afc0ec84951345076601a868f07ba1ea409380e10ed20a5414e89a903de1de421b826505d6325c43b880d06d60ff40ab84231d31064e4e18013135e1ea4093898300520eb42468485083a076423680890325049e57c85d30eea3fea00dc9c1002626bc00e8255024e270c2de801b09be268c11d83cb0aea089407d401b84aa049c4e185bd0f0a254c481895910c2253444086d5002626bc00e828304d2006c66c866917aa248c0fb89b5020e029c7ba41f78b7a1e144a989030daa006c1348669091e375c31d892317aa25644308cd90476253444084910af20f8c27985bb095226a425a873103ed0a0e00e8013135e260c1d685790d36015c3948af1173640947fa412784aa004c4d7801d0f5200d42c481f70ce626a44d1813f07ba092c14a844f07821da431e828311fe27c4440890b05c2101420d806502e2129c5648126850704fc1ee824b0d1e1da431e82691706331c49186d704ca15743ae888507da243c46290250472382212ac01d002626bc6ee80268417072c1d2864883ff0a2c36741bf8f5219ca040c51f0a8612a42b881cb0dce04f200ec0810daa266400e8013135e27040df81ff04160a0c4b7813713aa254c3c38a9304a90a0e00989af1382266400e8081037e082c0ff822713460ee4165818b04ab16942bf89b4817b1eb42be82290bce02f40a085128417004c4d781ff17da25644398c231346082c4da8255050319fc4b7420b97da2564439825512de062c07d83b70e1507fe4e08013135e384411d89090b4a16f4439825511b225ba0dfc081033b082c4cc418b8daa03b45498a0f1e71020604089c3002616244d740ef84e233b4077883f121103be06b80e9077609c467688ff121222040ce8861083e1efc66c82f10df2114c3e840819386266400e8271002626bc4e0840d006a16dc31e80810d1e03bc4d487b310e221bc3e988d513c22e0c3518daf0dae062c4b78567034e338c25f83190e9a33da0c5c13f1b3e0a144d140ef8d1e18f407682711806062c434886f0922125c0ce837f1b66278428d8282810327042068999003a004c4d780350b6e03b4138898309be0ee4467886910e227c45c287d3010225bc2b38423034e28bc1c7805f0945020634d83ad0f520b142bc80570f1e04cc4d484d5051600c4306401d8bde2664077801d037d00de11187ad0a91007636a8271158a256443988610d1225bc767803703fe02041408853077a00743db84c109ba0c9c192836b06051a26562895910e6308c4d189531206384400989af136a3f6c10d8a75094205b4029c053126d17be4cc80ef037e1a2400989af0666268c2f78013135e0be44e04689802626bc4e08999037e03bc19989a30bde1eb41118e11121221cc14089ab135117be73885b512de08ec10d80fa81df004c4d789c301de16264e08569136903be4e189c1081a03bc4d18013135e270c0df899913821ea401a86730d1e25bc2b38d0d0922125c344863d133226a45bf83bb12fe21a4361819d0b120dfa077c9c3037e0fd400989af057e27043d48035052a17bc07745498bb224aa0dfc999037e270c105c33309bd06fe4cc84df002626bc4e08983075a09c420687a9006a1524105863d12de26d440b86470ace21a4438886f11aa27840e289ef037e)) (q (ReplayFast.packedGroup 6 0x1bc00e89c3002626bc1da89990052137c013808b027e0582045c98309be26640138043854625ba013c01b077225aa00ec0291306270c00c8013135e006c38a89b5003a0f746ee824b004e1eac44a8437083a26a402183150a1a1eac08d81930eb61e42021c01909be260c6ee80290c7a0f0400d86cb00861a347e3805d11fe3c04330825704e612441f5855d073a2214252890f176d017631e86f707821dac440890b149606a420d8bb70f4a14640b884a7104617ea013c0e109be1dac4c18013135e006c2db81f90ace009c2a1805d1352113c1908a6b0bee022c40f88cd11e2069c0e28d4502023984441895f0f69022e3b581f90ace16dc2278a6b0bee0c844408a4b02021ed46908d85034e07cc41088f3072101ae254876b0102014a02eca9b0ef23edc53e83cd14ba3cdc26880c50dd1014e2b381f90b6e038440588cd11e2055c2a28f2b0721009e2db801b09be260c365802713521de47db8a7d04ae3cdc78080c711fe10dc741402780361a3431e876b0d96113c1e0804311360c8c53584ff09f60a6c133401d936a137c4e180190036266413883b901da0f9c434886f13e227847a3801d002626bc3d589830a1a006426f801b0e2a3f1c02989a9062a12742dd8ab1032d00764c1801b1332006426f83b904e226d407683e710de27847a3850d004e0072029c86711b62c92013c999136a03dc09d401980360064013819900ba009e00989af00a6088c00c801b0e2a26d403581d9057e375409689a9004e268c3b983f70e3a116c15982b5090629541d980a9015a0fcc28880230e860ab4310808a804f26d4035801900360764096869306f6375415f8013135e014c3658fc70952009c2a1876b07ea26a41e68f7514fa29547258d15048a091c3ad84ed074210b20ecc9b5028a01aa0c9c50d1f8e12a4108879907e60b7c711406b80360064365899904e220544ac895312aa21cc4308903119205f41bd86930806352c6d7843b03a604b4551831f068a1bec04b806b0606213c3f14053803600640298193033304b44d484690a1226620c9c05300bb006426f806f06662662029c01b0e2a00643bf8607002626bc36589b50b6a1bfc4a6895312aa255c5258903119223e402982690d2610ec3088dcd1a9611f40e9892309f61d2437d82670f4210dc02e896f0ace2cac74880a080bb086c243405380a6006c3658019136a1bfc4c184df031a079402e418d8ed62554464895312062534525890b00361b2c37b863d0d1a3c1c65989c90e461c842c6831682fb2664138866c8033004c4d780190446270c3d584450b161e4c7fc8afb0a0a13d4218411b8b7616bc65087988033006408d83e9138500664cc827102ba046c295801b0d96270c7ec817d06f61a4c6ea8365126621744b081c103a611f44f5832709f61bec13387a10032268c2b8856f0b9900661dc845709ca0064722417d933214ac00989af0036137c01483b9026604fc4b5815f8b3a2f9a099c98312de086c309411b8036004c4d7805302361b2c4e189b5028a0afc6ea837b004e25bc09989a3194e2c443b9874314aa0b3c159822d095213b421b86f103a6347420489308267006c6ea86cb0952150c099884511fe24bc455413380363754254876b06f61b2c04e808113520504099890912060e5c49987e88267006c04e82690d96352c3348923092e12440994141949634ac34c8b0a8267292c6848b810041046e349814480a7014c08d81328277039c2b3827100361b2c09d88ce8267006c09f899904e226d440b8567026605041bd815b16da09c4365887110de23543e789e1119227bc19e8d4b03a634241a88fa882b7159c686849702ba0ee45e4884b10d221c44378291051a27c45c288d513c20b0c0f88cd4828326d42b3813f1332205c00d82710d96137c323813b90d221c443789f114962e1446a89e1119227bc48886f31a123c12099c27100361bdc6ea816309bd046e02980f780361a34349868b027e266413886cb136a205c26f86471306159c434887110de27544f88a4b170a235447c89e1119212a40e2852f0cce123c24b80f7023604cc39284f90c1e04ea07bc15d01ee050438c879c8283159c4f787250c321bec37a8203105d04ce378879b06da171a08dc5f90ace0dbc1c0871b04ce191417a86a881ef1c6c3ce405392de006c08d819901ee04cc4c1404d809a014a099c013135e086c00d8999095215e407d89a307720dec13886cb184613941b2886f091e24cc3e781c102be28ca08dc0f7020b143400e40f7933209c400d86cb02363c044a384ff11fe0dbc4858a4b176e129c03ac8a90f9217e4659401d895225bc00989af0af204cc02b8e228037270400d87710f5a01d44da857b003a06342bf85130bce17240a0401d81ee006c3b88075136a00dc00e810513061eb411d8e110b4a16c42e288ff1256242c10b886d1696143c2bd862f0a3e08f42fe81ed0cde0d2434e870711961cf445186af094e20ac03289a280eb006c28787710f5a03dc36a815b0b861e1c17c8fc7114e25343b4823b1696292c4c184df0bbe0adc2fa84510de201d44d4415b80361dc43aa82231346056c4c182f904d2006c28787710f5a03dc36a89f917421bc41b4873d010624b20adc7ad075a0c42082c01b081a0adc13c828904661aac337823c81ef006c4e180dd881a270205dc4a90103) (ReplayFast.packedGroup 6 0x1324265877508d611dc3ca405f8b6e03840fc868d0ace0ee40b18a2f04c6017a028c6f712de159c00c89c309be05144cc80e70772058c12b827504c60cfc02889a9008e1cac7fd84cd030e14945898fd50c06166410f8481011a0c1c215405f8b6e017c671854513de35842ff891512161f5c43f892f03e9017e346863d119a235c46988d112161f5c46488f513921612028c6f70d1a18f43b587b500a2257c4b185b31172231c1d740518dee1a3431e876b0f6a257c4b189dd1172231c21e403b802626bc3d480190ad620942838afb0f2100764c1803b002626d400e89af00320e7c286848b1209007626f801d008318f400c86c70d1a074437f401d80ae0064058899909be0ee42da89af073e27043c7869b0e5209143c2848b065a002c2bc8959052621cc00e821a807b0a9c2a6403b930626d401d813f020900ee2bc8013135e01042db801901622664076839f0076014426f803d04ae09d4131820705163bfc4868913121e277447c896101b2351434085f280a326d409f8983020a004c2b280190162266402080ed002626bc2b28019007600f424d8019073e1594058899904ae17ac103828b09de3bfc48a887f057500f602b8013135e010400c803b0dee00f4058899902ba012c35c84df138601444d4877900be0c743868169011a2ac4097830708561e542cb818e80bf1b141cf86ef0232031c240829280a3300c4ad87b4809718f4780881111fe240c4858a4b12662edc75e8b19094e13fc03a4041935e126c00c839f0436077434a805702da05ac0f189c301fa09dc2a6833f04b2093c57d84e108d900f600c803b0d161a344c1839f0916086201dc9c11306270c01486a70d361ea401a80570386121201cc50d1f8e12a40f286270976149c027800a804f04ac71b8110803b03b41f3401b8aa20d9a00cc01900361b2c00e881512b2254c4aa886112062324013852b007209a41bd8693025a352c0e98f9f063e36bc33483450df6018c1ad4039804e01bc0ce801c804f007400d8019102a2554464895312062564430894d0d9626d4013826906f61a4c0968dc519b2100c6a581d3063e0d1449186fb0606214c42a87bf1182021426281791a561402013c019003a26d42e1801b102a2564413894d1496004c4d7898309be00a43b580270072266401e850d008225bc0708fc703ca12a41ce803b1352012c21b8051184218043258683148a16842154051802626bc21b88950a86047c0f4886d0c3e06841558f970ab205bc172875b0dd1012e3d0879f0bea1bc4341403b81c2170c00d881512b2209c4a6888112a6113c0e3814b020209cc24b803b0f950106286822914f2015c025829300163cdc174403d8ed6006c40a894d149618f478d8f0b0be60b84130827307021a0201cc3b90315009e26f8983136a007400d8019102a255c47c895311a225643eb88730d960634286814f02fa040c4b7401d802626bc4e1801d057e009c01e83b5008200e44d18ca70e860b3c2bb81ca8073010400989af1386009c01e83b5007226a43bc82a080730fd40208013135e270c01e83b502c200e4020c01b1baa007201ec013135e270c013801d057e006400d8715007a1eac169804113521de41e68ff920460e0c12f8073010e06c40c7874307e101064e18013135e00f43d5801b0e2a009c00e8019057e01044d18051062a105c02f8fc70952150c03e828b09da10643ad8e4b027a1d0c07f407d8036068c53389b080bf1eac11483570c45014664c801a80830f2c152807c807b004c4d78027003600741bd8269057e00643658811008226a41e6803d13462c4403e864d204900f601380411352270c00e826900361b2c1bd8811136a006400989af007a01444b7403d8b6e07e407085670d261b2c1cc880d108e050c0a8803d1936068a028c543079a1de444b8a8914fa417c3b282470a4a10b4219845f031d010600e826900361b2c1bd88110032009c15f804113460f2c078807c80830074134801b0d960dec40889b500321a4c3b5844f008200e44b740419a3a1bec2db81f90ace29ac19085f7115900e6013801d112e006c365876b06f61a4c2278d1d0de209a425485430af213b41458041108a23fc49782d50cd2070401c86be808327c45258050804f270c00989af01160ed400c801d1332022c29580411346006c349837b04d2270c00989af0d96017c4d4877909260bbc18f885d10b6240c01389311a963ad407480d7038213ec3db405f80360dec4cc8947003214ac020815d0d2609a436583bb014e25bc06f813710960d941be886f110a258402f89e1075234846a58d22814f006c1bd8947003214ac020867f1345010600d869306f609a43658c23077201041b284e510de03a406b885d0f9e0b346b987b6811700644cc801b003a0dec13489c3002626bc36589b501da009c42e831f05de02a402089a301160064076804100361b2c134837b004e21741938063063e336444283bb18060bc417986f910de114c3e78d231cd5010600d86cb04d20dec013885d064e018c18f8cd9059a22143498c230772212c272886910de0a4414689f10f9e27845198daf014e0c0c429885515021f7c3df8085098a353c020812502f207ac11087fa8153006c1bd82690d9626644da80ed004e217418f82ef002626bc10980ef011726a43bc8492804f2754124401d803a))) (q (q (ReplayFast.packedGroup 6 0x120423f8c2707e61444089802518e501764f8876b1ca602ea02ac019002626bc4d4804f0efe00ac35c86c70d821b4c7f389450d4e1d540d289a300aa221448780ae80ab00642f08013135e1d544d180550b86038440f8db90782113c35389450c62106c177817508921f0c28588e90e7a17ec17c86f1078d01561e0844f0ed600644f88881089626c414682fe809f006400989af13861eac3a78839014900ae01585c3009e26640768a0d142221a436086d31102021c26f404f8b86004c4d78019130609f426f839f00ba1e1c4a689f1110226c4318828b05de135c0de8339009e0154274405d802626bc00c86b90d8e251403a402b802626bc00c896f01c200ac696886910e221bc4f8888111aa278406289c3081a270404f85a501a2219c318834b047e035c02e829f04ea125c0aa40d78d921aec04340d18f561ccc03d8978810f0eec00c844f10ce18c41a58086813f0064009809f135d031600c8013135e085c436822b0cfa270c06285cb0bb6034439f844881a3004c4d787ab00320d7425e40c5802626bc00c89c3013f0c6c23584210f56138a02ec44f00b900ae4cc89c30f561d3c01540998de60264753809f02ad02f63bc8562815f143c39e87410de2300427940a38d6a08ac0eb408b88b612047b7407584fa0e7c37280af0919014e3d5873280a327643dd8d8513d60e1c6a7403d803218f437b89c90145005600a8770806f0d7c08780f4802b00dc2be803d003201d402989c1044e00dc01e857d003201d402989c100a22cbc4cc813f1346284c434886f13e21f3c4f080bd0c7a1a3c14a81cd002a1992043c23f05fd014e00c805108d22662028c10715121adc1f9403780a600dc4e0805300a2022c4cc40538032014c0568999011625142b94053807a0064043896f128a268c06289a901a226644e086a700a6143c0d285c90baa020c39e84490d661332068c44f09b6101c19740c5814e021e043803d0d261b1c4d180c51352113c3c18b77129a17d412d40c58032022c16c8998815b2c44048900a81531bdc47f8903149624cc3f740a788a22702045c03d08d2021e00c8074810b1dec1bb407d88020fec1e286b080a300640684003980605cc001403d9306014403e877100ae0064114891900ea03cc01e854d0516045203ec77100a200644b784df00de266403a86c700fe1764111807d13521e0c227849e80fb0e7c031806b00f901fe4cb869680eb01d44e1407d804606dc03b8185001501ee3d5891a80eb1eac2eb80a480d703e4085406387b217b43be877b00bf01e4266405180a2260a029c57b112600dc3d686a712560d7c436822b04f60c14158833907f201ea028c77113821eb400c83a30af609e42ef85fd1eed0106615802182ca156200ec983002626bc00c839f00761dfc00e89b509be00a44b785b50ed6159c01087150d8e010430386ff0a8625344ab84a9149623e435280511332366c067848d0ce22cac1b88cc880a326d44b786c70dfe255c47c8dbb0ace16d44a988d11f5e25544648903129a27c440b83b9038a27bc02886f308e9008600e8013135e00641cf89c100a6150c29480211332366c13e87131d5e147452a82ab004a044c29380c31d6612c40ed81e70905008600e896f09be26d401d881700be00ec4da85b5003a25bc2b384df077228bc00c80b70ac2205c1ee876b1b823e8c36086d3119a235c43983970c8e098c32a8d330041017e2da8567077228bc3b5805f04c6197c32b86ff082625344ac895310ee2034479895f05c20e5c4689035040a1eec10187d11a9e01fa02fc5670ed616d47ff8b590d82194c43b895f00d6115403f40539382004c4d780190d36014c31e89b5003a25bc2b384df0ed600ec40b83b900be1c0437e806b1b823e8c36988cd00c62894170851908e501ae2da8567077228bc3b5849100c6098c32f86ff129a2894170858680c7159c2da8ebb16b22034479895f0ede3b9202fc3b900a218f42b3876b00c637047d186c10da6233402f8a4b05c216342394063877201442da8567145e18f43b5849100be098c32f86ff082625344a9880d11e6257c17088d1206a1e7c3dd88a080bf16d42b38a2f0c7a0f947ff8cf510e21b0445788d513dd01462b380511b823e8c32d847080a3197432c8ffe8077260c4e1803b002626bc00c850d00a2014e4cc8d9b15361b8428e80251af101462868013135e00d44e089b5003a25bc2b384df01ce0ee425480510b6e01ac0298a2f00be098c03a81c500c61bd425f407583f2235c46887d711ea1a7c0ab8d4502422f12031c76b1496163413183b90ace16dc51780e70032338c0e280d91ac21d2425f82050f3e22cc429845505f9017e2db81f901ce159c4678b5910e2203447988d50d3e185431f8ce280a3004c4d7803513820794286801900a226a43bc805f04fe002c0c283db096e1b647fd821f0a79017e3bc839f067e0bb47ae872b099a013c55881870651014626f801d12de26d425485430772039c1ee85670ed6113c04085c1101621a4466892f0c76191c0e289ef1d92098c0288e3d00be1ec46c2860b197e276202fc76b12ce257c43f88890792113414f87bd13b20bec6c8405184c6039c2b381c5145e0c846698545040a19744ec89110dea361477488368077270c01d89c10dee006400989af003a25bc26f89b5073e014402f89990056) (ReplayFast.packedGroup 6 0x6400680b11332004c4d7822909be260c227807b138609ac7f3849f0f05005e07690590b8621a450888810d821b4c043400d80a2004c4d7802b044600644b7801709be268c016845b001a01744cc8b2f01ce00944a2885713810096363878112b2254c4398248801b005400989af002e268c016845b082e137c028877f0056088c00c85a50b5a16fc02d80cf149a2664597815d0066122401287ad128a159429b852d1fce1a4c75a88ff1212240c525887312660f943f7874b0dee00c42b7800d022d009600b84df003200b40158013135e088c2d2805b149a2cbc4cc80cf00a216fc2d68417134625bc3bf82bd13823f9c3498d0d092e14c4018863d004900c63498663120624cc47f815d149628941de83bf13b21bd43f74025803200b40158015002626bc11185a500b629344cc896f002e137c5978051019e268c15e89c10d26343424b848f08b600cc2df85ad07a6368c05a811700ee00c40128fc7095206e4158859b060e10a42a04033865619f2016c0171346137c4b78051005626a401c80331332039c5068a1110d221bc35c86c7005900ce3bf8013135e088c00c875513823f9c2b987810826254c498890300aa00cc310856f0e72329a01cc9a9002e268c26f896f00a2004c4d7802b044600642d280391332039c50689d512a620544a289c10d4e143c244863505ee309a01cc5a50efe004c4d7822300321d544e08fe7007223fc497803300ab1a4c37b8f070e460da41608483086e0c8a01cc019002626bc3aa89c10b4a00cc525890b079617cc77f8437051637da019c3cb0446028c7e38c2705ee0d4a00bc96f00a21dfc0158013135e006402a87ad128a3f9c00b805d1332039c0198693179221a4438886f13aa27c45c289e11192254c2018eb51a961e0429b8098806701443bf8019002626bc0158055002e1eb47f389450ed60fd44c180390f02253452580330c7a1a340e840339f8e006400a8013135e0e7c03182230a1a12a4019805b0c4a016201cc0190056004c4d7801713060e7c031805500ba26641dc80510efe1eb47f389450ed60fd411185a500b600e42b285370a5a018447f8f1300321434108875f0a4e046c377800a80c3292c512863d006500e600c802b002a004c4d78223002e169402d805500ba26641dc896f00a21dfc3d68fe7128a1dac1fa8039101621a446688ff125e191c71e80610cba2e4c28b8fc70d1a0842030c2630772039c76680990a62195c7b34039803200ac00989af0446005c2d2805b00a216fc2d68055128a1dac4858a4b00721bdc3468299058d00e652580190056004c4d7801713060e7c031876b07ea00ce7e384a90a86392c3af8527007200cc005405d84460f34526805b087210d426684b70e720fca00bc0510efe004c4d780550f5a3f9c4b789a9002e26640738808802f26a41e080510efe004c4d780550f5a3f9c4a2896f00c21a4c02e880b119a23fc497894d1a96100c3c08d7f0b5a005c29b852d0a72369c3e189d911d20484592887710f21fc44b081770bf61ec200bc013135e01544a2805108061a4c3bf87ad1fce352c1e088ed12de00ac03980d50a76005a039c76b19aa35f4657820d10f225843f240618056051202ac013135e00ac111801908ce015202dc023036e01e403b8185030e1334042800a80ab004c4d7802b044600644d4805b00aa3ddc287863680ab26a402a8013135e0064353850f015e1d0448a84f310fe394a02dc05500a21dfc7f3805d00b62534510405b80a2270402a86930efe3f9c1e0844f0ed625bc00989af0056088c02e8fc711fe24bc31c8685080613e443c847b1ae1015600989af0056088c00c891b1305014600c8013135e00ac4e1802f8f561114052402b805e013c01589a3002626bc22d83d30b86006439a89450e3a0a2c77e80a2805f00bc0278013135e00ac02889990bc6029a028c02f009e00ac00989af0032015402d80510f5a020c4468f7680a30f344b780e1057e1dac1fa85c30efe004c4d7801913821a4c3c0894d12a625544858a4b11a2240c4648b750d4627346a58fc700a201cc03086eb08ba13c4436807e80b700ac027802f12de015407082bf0ed60fd42e18013135e006403a87ad128a1e04349894d12b2254c4aa890b1496209c468890311922dd435189cd1a96016c2a18fc709520144030807f0c3a156423f8527030101464858b7514961a4c3b583f502de2914060864b195a01442fa85170b1d01fe21b8ab10f42144417140758056013c017896f00aa004c4d7801900ea1a9c28780af0e7a1d04486868b09e6240431e866304ae0ce4183830b098d01d607082bf0ed60fd42e1877f002a004c4d7801913821e044a689591216292c4138b751f8e016c03a888f0be2139c44f88a70bea19f45d987a080eb3f1c31986390c02144433e88ee80b7004c4d7801903d2085c436867d08ba0c1c030833b02de016c0cf40558efe004c4d784511fcd00be027802b0032260c0178359133100be4b78983002626bc03f8697138227544a98a930d7209e2015c9a90056013c2e1802f133203b42f18581142221a443786b9005b1b0436989e1002626bc4a2826d0032270435382f90a1e18f4347873d198e0dfc3788519005900be4d4804f0b8600ac00a8013135e006402a8787129a3f1c02e89a30eaa0f2c3b989c10ae600bc2b780a30e72)) (q (ReplayFast.packedGroup 6 0xc42b3813f1332205c597802113520eec1f28871170a050c0ae886914961f943498d0d0056124429885a50b4e3dbc107821f011a0d044a18a6280570034295800700761a4c00f80150ace04fc4e18013135e00640ae826d102e34345ac8491101a257c0a1802113520eec3f28d2107ca21c443788d513c227bc51d8a6280431de405e83d916d60f4c22d855b030a060c2a08093001619f4038821f0092133200fc013135e001c4e1801f13821ea4093401f8032005c4cc809114aa0fb41f983d10e71006e3b5800d0ace113c19083c111da1a4c42288cd11e223fc16d8faf11321fac74f8d090bee316a00bc00d0a56001c01d8693002a268c3b58567027e004c136881700ce0ee40ad8d0d17920dcc1c38491092e21a4438886f095227c45c289e1010235c451d817f08b1005600c85e113320054076800d0a56001c01d8b2f12de270c00989af003612643ff89a90f5e300c4e08869026a15e41188677002d006e00389c3003217844cc800d0a5600ec00a80ed13462f24434888110e2235400989af079e00d44e086930b6e21bc4f089cd165e28ec04389a90ef212a42a1896f0af2232447c809d1496057400d8d0917021a4c15f800d1b420c3c65e808f03fa1c9c55886170de217d4205401b949600342c185f70a32163c585802102de2b9a00bc0fb12dd00564b7852b002626bc10d800d000e00ec00c85e1165e26644e18015134612640df89a913820eec34980170b4e16cc00d89d3120238f41f280db028d006e0ae800d108e257c692801b090610dc613808f20c9006e00c83690cfa07fc7354017801a14ac003803b12de004c4d789c3002a268c0df89c10d2600642f08999093226a41dd815d165e005c4e9890107ca033c61b88b90c7a01341ef807700e224da00bc96f002626bc00389c3037e270410d890d002e159425080fb1bc2227477f4017800e270c4b78019002626bc24c89a90bc226640ae800d12be34940df89c11a4223cc10d81d5041215e42138b02802b25bc2958013135e086c00c85e113320574006800700762cbc4e183b9002a2704353864f006a1ea47fd863d0d1e0a54244869d086e25f4620887710f624043e788c719da19944ce8ebd0922026c19a4015801a14ac003803b003217844cc83b9165e270c00989af002a274c1f0401592de086c00c8877121a257c5ba834d002a1ec44d4877907b203f4005805b031201dc7fd846b085d005600c85e1133225bc2fa85790a8612a432585591e9204743ad8525164a247c39f89a9086e3f54216830b1ff5001e3b88015001a16d400c896f0ace001c070802f002e1c543c2893f12b2254c479882711a20e440d38545012e140c46187e7092e01b200bc01512de003400380e10b6a006c3b9802f0ace005c3bf89c10c0e3f9c4738b2b0cf226643a2851911e6257c3528d45051e39841a7401b802a25bc00389a3003e1c5400d8017001a038401781f90ace16d4345868f095208dc3608252803f00343bf8fe700661bfa003c02d001a16d43c2895910e625344f88017002a25bc4d18f0d133200cc00d80070055006e38a800d0b6a1e144ac894d0ace255c47c801701d61dac4a988d11f5e1f5c52589f113f6004c00f8c57028615143a684971ae2006c22a86b104ba2f2a00fc715001a16d43c2895910e63c344cc894d0ace255c47c801701d61dac4a988d11f5e292c4fd8013019e039400f801b1b96095c32b853505920edc1f74033801a25644a6801512de159c4ab88f9002e16d4075876b12a623447d789551192240c4f8877f13823f9c349809d080611f46a58e9f179601f2016c02d13320064018cb1101222952017c00d0da612446e0402d801a0054420402b803226c40158a4d135100ae4d88f74803f0354072876b001a159c00b85b500261a9400f864104ba0f0c00d88b9120230da00fc0d501ca1b4c360800d0ace16d474889d90bee028200dc8470ed6003400c82db02b2053200ac017002600544d740178a5600740064015803202c44cc8b2f001a16d43c2857912b221cc50989a31b3e04d44d48c03019e03b410d8166801b00544da8019001a02c44cc815d002626bc114801711ba268c0158b2f005a00bc4e1813100621eb44a28fe70d2607240128413019e21dc423805b14f210e421a862511161334145877b061602140c4801f0856060c0d9801b0165007e00f8ab08063006400989af001a1b1400b402f8f5611142c585990e7d00b600c800d016200ac00989af002e23744d1899901da2f2443489d51216254c02785e515261a9c3d686b9015d00ae00c800d0162266400989af002e23744d183b90452260c233839f00f61a544e18ab10ac201c403183ab01fa189402d4017803200340588999002626bc11489a90056005c01689a3035a014c4a283b1138500b600c8013135e005c00680b1135200ac5978999077608a4227802d13862d1449384db10d2275417789f11102254c5928fc5102a25144e086a7091200bc3c386b91b02145419d858300bd00be4d48019001a02c44cc802d138600ac5978b4513aa254c40a89c1002626bc2d288d8805b006400989af005e005e00c800d016226a40158999002626bc114858110d221bc4f8888113c2005c4d180531386179435388fd08c2118c15440178056006400680b113320eec22780170972270c06b80dc8057) (q (ReplayFast.packedGroup 6 0x10dc1d34005934600144e1800d003202c40b040058ed60034000800513522fb405d894c800b0034150877d039500063b88019001a001400080090036005c20a80ad002a26641dd815d00521a4c597800f003a3c047fb88ff12120dcc1c3890b149621cc0a98d2509863b3c4f2401d8c7a1a4c0ae83bb001a1ae43ca875b003a349400f401d92ce257c4398901003a0f9200fc6bb0d921bdc349800d1a4232cc2c68fad04ce32f4393803f1f2a24ea007c0190002002400d80ad0052005c3498415014a26640ae80150776001400683f5000e007c35c873f0f16160c29086dd00d62d7c2478eb511fe24244818a4b10e621344998d251a42130c767800f08fa1eec3e886410881007e00487730032000400d84150f2a1d643ad87750eee2bec03c854f0cde01ac2a384f7056612cc25784d2803b033c23240099346000400b80090032006c00a84150ed636d400e8999003e1ae4210846b01761a4c43488ff17923ad4067848f0c11007e0068db50f2a1ddc0e5401d8036006400f4017800e1622004c9a3000a000400d8019002a002400e80170d7201bc4cc8021089e0eec00685f31136259c27f887310fe130c04a40218002006c0028415027e001c0af401d801a1a341ea8982802f000400d84150f2a2e2457d4015882a26a426787791faa0f6439f806b0b32061c2408331037500260068019003a270420a864e8003270c00480050032005c010801b015a00044cc826d100e00543638aad168500564d480230035000600b80210d1e1da400483f508de0064056899900021b1c5a183b10151000600b8019001202b44cc826d00421a3c1a18019001202b44cc800d0b7216a42d2801700421da431e80050d721b0400089a90726116c00a8482800322bc15788691496220426288550f86001c00c83bb04a20dfc00088308043001c4da8021002e003400483f5000a11bc00c80ad13320574136880700561b1c3498479004a1e0420988f901a6038c4a988471262257c48187ef1a961bec3dd8fab001e0b5c0a486a4805726a4011c019015a003401186b9138217447bb40238032116c04980151382008c353806b061210ac0d7833a8043006c0048017000a00843638019015a00342e881ca8043005c00c8009015a2664136800500560d0c010802c805700342dc85a90b4a002400b8005000e006434989b5015a26640ae826d00422704016802b0d3a136481089a90a46259a016c15d001a16e42d486c1115e40844ad82ae8057001c34989b5001a00644e085d11eee133433780791c0d008600389b50bea192200bc0290013270c4d1800d0032001400d800900de26642378017004227044c1802b0d4e018c035802d041e087c00a808d15623ddc1838187085500b6353805b00460ffc185833b00e206cc49040218d1a1b1c31e801903a2205200bc0050032006c004806f1332003401089c11306005c015c9a9089e01a405b85a9102602e41c2894d11c5005e35384d90c5201ac00b802380b615542a984cc8043006c00486c7003201bc4cc800d130600844d4844f016e1e0c2d4894d102602e2010c019073e003438a8607008d00264e1801b0032002401189a304da0f740068019039201a44d482bf0032003406689c1081e154c35380208013006c00c80090047266400fc10d07290056107821f0cfa2ac4046830703560cea004c26d07ba003400d801913460334034840f0aa626a426684d90c0e17742334005803e00144b74001800202fc2214005802a006400681ad0436126c30d801b1fb6181c58886a709061184613846300e2008c0da8553032200140048200802b007c4b78015003600642f089c3134604cc00689990032086c7ed8555057e072459780cd138201a42a986a7135200862668f770616021419c86ed00ee0a1a00fc96f20ce006e00389b4802f083c10f808d156215b200ac96f0436001c00689b51fb6082a007c83b0fd600fc1c38842800f001c4e18013135e006400b800f002a003409f80190a56004c4d78007138600ec15f801b1332329c588873904f603240618ba5042a0d8415c84630c5618142c8808b0149006e0068015003e14ac003803b0d2607e407085b7001e1dcc1fa8567027e09b45ac890d101a23cc2cf83910b56185408e81cf0bea042431584a90a2e00b46718d0911ae200c4398ecf0251003e00389c3002626bc00c800f002f27043d487cc801f007c00a800d0a56001c01d89a30ed607e407085b70ace005c00783c11b6a23b425480811016006c12e83d6801f003429580070076005400f85b703f2038401589990ed6159c4e189a90042003c12e802f119a235c3eb822e805f097413780e1001a07e42db8567003203640e2853f097e35846d187bf0e9a1bd442988ed05fa22dc1eb402b801a23fc4858b750a8612a4016400f805639a4007402d8ace242448387d711aa23e40a8853f0c2a04740fd402b8d26038400685671a12003c46688d7013a1f5c0a18f04801f1a4c51d80e1001a16dc2b380190d4603640e2853f097e368c262874d051a21544768301001e090a010c00d13de0504466401f801a00542b3813f003214ac00989af000e270c01d801f006226645978817004226a41dd83e510e221bc46a89e1005607144f789c10c9e00d47fd8ced0d3a1b6a015c015001a14ac003803b0032004c4d789c3003e) (ReplayFast.packedGroup 5 0x7136a001400187710002270c0038589001a00a43478019015a2664136815d0a3e1dcc2b8804b0d7200242c0885110d100060018005003202b44cc8029001625bc006800117da2564439826d0b7a0c3424780190ee202b44cc802904da147c6cf8e171352033c601400b84da0004316800c800b000c1408003003202b44cc802904da0004006813f0c5a00144e1400980321dc41e9845b0ef23f540498347116100163b98019015a0004006851f0e0a072c2548571008204e40134003800e26d44d18009000a26643b88001000e0034001826d1066270c2c486870dee037c0084003801625bc3b880090032000c00385890dee00144cc8983073e0ee431e817b000229d402b800f1352113c3da832312ce257c1458889120222e4103854d0c62145c12b80f305de3c0438686430d721122007c005001205ec00c87710ef20d1c16280070b120e7c000800f11fe004c7e985cf0f1a0c2c042844901120b42009c51f00321dc402b800714ea0e7c1898fd50a8e2bc435c84ac801f1a3437b800d0ee200641cf890b14962edc77f858d094e0a2c4528207199e095c025400b80121dc400180070b121bdc002817b001e002c4d4400f8002266406f87b512b6077a005c00d000207e400c8771000e162434686f713060e7c009800b10d221bc4858a4b11922edc2c684a7114a333c01e85f908ae048c1c587f8801715c428f87790002266406f813f00321dc400385890d1a0ee431e84c3119e095c3958fd31faa2f9c2a38e370d72044424780c70cc23dec19b4003800a266400089c3001a2fb44ac88730d2e25bc4a68a4b1102255c1dc85bd02f6002431e893d1306004c0038019001626a422782510c621ed42f9841b16161bf40b9882d1062000c3ee88651e0a1f0c0748195033601141c684fd0fd9002e02b877100320e7c00683750c0e1a6c3c7848b03862bc4277800b0856032c5414009934600144cc800f001216044d48869089e27c4203891e801300244b784110019003e4c18043001300144cc800d027e00240b089c2801300040068bed12b221cc509869712de0a8c4c140058ee2001c00c806f1346001400489c30b1236d4055400980de000400680091352394c5a98bec80131dc400c8001001a16f403782951dfa270435380070aae1a3c31e8571001223fc4a687810d720d548058beb0956152a004c7710032000400685bd00de0a5477e89c10d4e178400385570efe1a3c3b589f11216261403284a71146002411c83550f761ae44728413108d002648589f10ae20f34037868f0002003401b900b0a9613ac22385910b2a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296178 : (runProg 6 (evenMask 217) (s2296178,get4 s2296178 0) p2296178).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h30 h43 h50 h58 h60 h61 h63 h64 h92 h94 h100 h122 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u107 := (R (R (R Z4144 u43 43) u60 60) u124 124)
  have good : Claims4 f s2296178 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3408,(R u1 Z15 1),(R u1 Z15 1)⟩,Z775,(R Z1365 u28 28),(R u107 Z2415 107)⟩,⟨⟨(R u7 Z305 7),Z3589,(R u7 Z305 7),(R u7 Z305 7)⟩,Z904,Z1642,Z2642⟩,⟨⟨Z479,Z3776,Z479,Z479⟩,(R Z1047 u5 5),(R (R Z2033 u36 36) u39 39),(R u63 Z2824 63)⟩,⟨⟨Z626,Z3995,Z626,Z626⟩,Z1198,(R u100 Z2267 100),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z61,Z3452,Z61,Z61⟩,Z799,(R Z1473 u61 61),Z2473⟩,⟨⟨(R u7 Z343 7),Z3641,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z943 u3 3),Z1756,(R u37 Z2706 37)⟩,⟨⟨Z496,Z3811,Z496,Z496⟩,Z1099,(R u121 Z2096 121),(R Z2880 u64 64)⟩,⟨⟨(R Z675 u30 30),Z4046,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1220,(R u101 Z2322 101),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),Z3505,(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,(R u1 Z827 1),Z1558,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨Z410,Z3694,Z410,Z410⟩,Z971,(R u37 Z1876 37),(R u50 Z2758 50)⟩,⟨⟨Z547,Z3837,Z547,Z547⟩,Z1129,(R Z2141 u58 58),Z2911⟩,⟨⟨(R u7 Z710 7),(R (R Z4162 u60 60) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u57 Z1248 57),Z2347,Z3323⟩⟩,⟨⟨⟨Z263,Z3534,Z263,Z263⟩,(R u50 Z871 50),Z1584,(R (R u50 Z2562 50) u58 58)⟩,⟨⟨Z453,Z3746,Z453,Z453⟩,Z1000,(R u37 Z1915 37),Z2788⟩,⟨⟨Z587,Z3883,Z587,Z587⟩,(R u71 Z1172 71),(R u107 Z2221 107),(R u121 Z2943 121)⟩,⟨(R u71 Z746 71),(R (R (R Z1310 u28 28) u30 30) u58 58),Z2372,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3430,(R u65 Z31 65),(R u65 Z31 65)⟩,Z779,Z1385,Z2437⟩,⟨⟨(R u71 Z321 71),Z3596,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z915 u114 114),(R Z1656 u94 94),Z2646⟩,⟨⟨Z483,Z3783,Z483,Z483⟩,Z1054,(R u100 Z2050 100),Z2839⟩,⟨⟨Z637,Z4002,Z637,Z637⟩,Z1202,(R u37 Z2285 37),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3460,(R u65 Z65 65),(R u65 Z65 65)⟩,Z803,Z1493,Z2477⟩,⟨⟨(R u71 Z363 71),Z3651,(R u71 Z363 71),(R u71 Z363 71)⟩,Z948,(R u107 (R u100 Z1799 100) 107),(R Z2722 u61 61)⟩,⟨⟨(R (R Z519 u3 3) u43 43),Z3823,(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,Z1103,(R u121 Z2109 121),(R Z2885 u64 64)⟩,⟨⟨Z679,(R (R Z4062 u60 60) u124 124),Z679,Z679⟩,Z1224,Z2332,Z3305⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3510,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u65 Z845 65),(R u63 Z1563 63),(R u121 Z2529 121)⟩,⟨⟨(R u65 Z422 65),Z3703,(R u65 Z422 65),(R u65 Z422 65)⟩,Z977,(R u101 Z1892 101),(R u50 Z2765 50)⟩,⟨⟨Z561,Z3866,Z561,Z561⟩,(R u7 Z1139 7),(R Z2166 u122 122),(R u57 Z2926 57)⟩,⟨(R u7 Z719 7),(R u57 Z1254 57),Z2356,Z3328⟩⟩,⟨⟨⟨Z267,Z3563,Z267,Z267⟩,(R u50 Z877 50),(R Z1603 u127 127),(R (R u50 Z2567 50) u58 58)⟩,⟨⟨Z457,Z3754,Z457,Z457⟩,(R Z1020 u92 92),(R u101 Z1934 101),Z2799⟩,⟨⟨(R Z596 u92 92),Z3940,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1182,(R (R (R Z2244 u36 36) u43 43) u60 60),(R u63 (R u57 Z3010 57) 63)⟩,⟨Z758,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2376,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3436,(R u1 Z37 1),(R u1 Z37 1)⟩,Z788,(R Z1391 u92 92),Z2450⟩,⟨⟨(R u7 Z335 7),Z3615,(R u7 Z335 7),(R u7 Z335 7)⟩,Z922,(R u50 Z1729 50),Z2654⟩,⟨⟨Z487,Z3789,Z487,Z487⟩,(R Z1072 u69 69),(R u100 Z2055 100),(R (R Z2857 u103 103) u127 127)⟩,⟨⟨(R Z651 u69 69),Z4019,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1206,(R u101 Z2304 101),(R (R Z3206 u94 94) u122 122)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3477,(R u65 Z69 65),(R u65 Z69 65)⟩,Z807,(R Z1497 u94 94),Z2483⟩,⟨⟨(R u71 Z369 71),Z3666,(R u71 Z369 71),(R u71 Z369 71)⟩,Z956,(R u100 Z1853 100),(R u101 Z2736 101)⟩,⟨⟨Z525,Z3827,Z525,Z525⟩,Z1112,Z2122,Z2893⟩,⟨⟨Z685,Z4135,Z685,Z685⟩,Z1228,Z2339,(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨⟨Z184,Z3519,Z184,Z184⟩,(R u65 Z853 65),(R u63 Z1568 63),(R u50 Z2544 50)⟩,⟨⟨Z441,Z3710,Z441,Z441⟩,(R Z991 u28 28),(R u37 Z1906 37),Z2769⟩,⟨⟨(R Z569 u28 28),Z3875,(R Z569 u28 28),(R Z569 u28 28)⟩,(R u7 Z1148 7),(R u107 Z2203 107),(R u121 Z2935 121)⟩,⟨(R u7 Z725 7),(R u121 Z1271 121),Z2362,Z3336⟩⟩,⟨⟨⟨Z287,Z3569,Z287,Z287⟩,(R u50 Z882 50),Z1614,Z2616⟩,⟨⟨Z467,Z3758,Z467,Z467⟩,Z1025,(R u101 Z1939 101),Z2806⟩,⟨⟨Z602,Z3973,Z602,Z602⟩,Z1187,(R u107 (R u100 Z2251 100) 107),(R u121 Z3040 121)⟩,⟨Z765,(R (R Z1339 u94 94) u122 122),Z2380,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3445,(R u1 Z42 1),(R u1 Z42 1)⟩,Z795,(R (R Z1469 u30 30) u61 61),(R Z2460 u64 64)⟩,⟨⟨(R u7 Z339 7),Z3619,(R u7 Z339 7),(R u7 Z339 7)⟩,Z932,(R (R Z1734 u33 33) u36 36),(R u100 Z2683 100)⟩,⟨⟨Z491,Z3805,Z491,Z491⟩,Z1086,(R u57 Z2070 57),Z2865⟩,⟨⟨Z656,(R (R Z4031 u60 60) u124 124),Z656,Z656⟩,Z1213,(R u101 Z2313 101),(R u63 Z3230 63)⟩⟩,⟨⟨⟨Z141,Z3485,Z141,Z141⟩,Z811,Z1554,Z2487⟩,⟨⟨(R u1 Z392 1),Z3677,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z966 u67 67),(R u100 Z1867 100),Z2753⟩,⟨⟨(R u107 Z535 107),Z3831,(R u107 Z535 107),(R u107 Z535 107)⟩,(R Z1124 u94 94),Z2130,Z2907⟩,⟨⟨(R Z702 u94 94),Z4149,(R Z702 u94 94),(R Z702 u94 94)⟩,(R u57 Z1239 57),Z2343,Z3318⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3527,(R Z188 u67 67),(R Z188 u67 67)⟩,Z865,Z1574,(R u50 Z2553 50)⟩,⟨⟨Z447,Z3726,Z447,Z447⟩,(R Z995 u28 28),(R u37 Z1910 37),Z2773⟩,⟨⟨Z573,Z3879,Z573,Z573⟩,(R u71 Z1165 71),(R u107 Z2217 107),(R u121 Z2939 121)⟩,⟨(R u71 Z739 71),(R u121 Z1279 121),Z2368,Z3341⟩⟩,⟨⟨⟨Z293,Z3575,Z293,Z293⟩,Z892,(R (R Z1630 u30 30) u64 64),Z2623⟩,⟨⟨Z473,Z3762,Z473,Z473⟩,Z1034,Z2011,Z2813⟩,⟨⟨Z612,Z3982,Z612,Z612⟩,Z1194,(R u107 (R u100 Z2258 100) 107),(R u121 Z3138 121)⟩,⟨Z771,Z1358,(R u63 Z2392 63),Z3397⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3424,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z776,(R Z1366 u28 28),(R u107 Z2421 107)⟩,⟨⟨(R u7 Z314 7),Z3591,(R u7 Z314 7),(R u7 Z314 7)⟩,Z907,(R (R Z1653 u92 92) u94 94),Z2643⟩,⟨⟨Z480,Z3778,Z480,Z480⟩,(R Z1049 u5 5),(R (R Z2034 u36 36) u39 39),(R Z2829 u39 39)⟩,⟨⟨Z628,(R (R Z3996 u60 60) u124 124),Z628,Z628⟩,Z1199,Z2276,(R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3454,(R u65 Z62 65),(R u65 Z62 65)⟩,Z800,Z1487,Z2474⟩,⟨⟨(R u7 Z344 7),Z3644,(R u7 Z344 7),(R u7 Z344 7)⟩,Z944,(R (R Z1763 u97 97) u114 114),(R u37 Z2710 37)⟩,⟨⟨Z499,Z3816,Z499,Z499⟩,(R Z1100 u30 30),(R u121 Z2100 121),(R Z2881 u64 64)⟩,⟨⟨(R Z676 u30 30),(R (R Z4047 u60 60) u124 124),(R Z676 u30 30),(R Z676 u30 30)⟩,Z1221,Z2325,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),Z3506,(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,Z833,Z1559,(R u57 Z2499 57)⟩,⟨⟨(R u65 Z415 65),Z3696,(R u65 Z415 65),(R u65 Z415 65)⟩,Z973,(R u37 Z1885 37),(R u50 Z2760 50)⟩,⟨⟨Z548,Z3841,Z548,Z548⟩,(R u7 Z1132 7),(R Z2142 u58 58),(R u57 Z2920 57)⟩,⟨⟨(R u7 Z713 7),(R (R Z4165 u60 60) u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u57 Z1250 57),Z2348,Z3324⟩⟩,⟨⟨⟨Z264,Z3545,Z264,Z264⟩,(R u50 Z873 50),Z1585,(R (R u50 Z2563 50) u58 58)⟩,⟨⟨Z454,Z3749,Z454,Z454⟩,(R Z1017 u92 92),Z1931,Z2793⟩,⟨⟨(R Z593 u92 92),Z3884,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u71 Z1174 71),(R u107 Z2222 107),(R u121 Z2944 121)⟩,⟨(R u71 Z748 71),(R (R (R Z1311 u28 28) u30 30) u58 58),Z2373,Z3372⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3432,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z780,(R Z1388 u92 92),Z2439⟩,⟨⟨(R u71 Z330 71),Z3610,(R u71 Z330 71),(R u71 Z330 71)⟩,Z917,(R Z1657 u92 92),Z2647⟩,⟨⟨Z484,Z3784,Z484,Z484⟩,Z1058,Z2051,Z2845⟩,⟨⟨Z641,Z4013,Z641,Z641⟩,Z1203,(R u37 Z2291 37),Z3186⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3463,(R u65 Z66 65),(R u65 Z66 65)⟩,Z804,(R Z1494 u94 94),Z2480⟩,⟨⟨(R u71 Z365 71),Z3661,(R u71 Z365 71),(R u71 Z365 71)⟩,Z950,(R u100 Z1847 100),(R u101 Z2729 101)⟩,⟨⟨Z520,Z3824,Z520,Z520⟩,Z1105,Z2117,Z2887⟩,⟨⟨Z680,Z4074,Z680,Z680⟩,Z1225,Z2333,Z3306⟩⟩,⟨⟨⟨Z181,Z3512,Z181,Z181⟩,(R u65 Z847 65),Z1564,(R u121 Z2532 121)⟩,⟨⟨(R u65 Z424 65),Z3706,(R u65 Z424 65),(R u65 Z424 65)⟩,Z980,(R u101 Z1901 101),(R u50 Z2766 50)⟩,⟨⟨Z564,Z3868,Z564,Z564⟩,(R u7 Z1141 7),(R Z2167 u122 122),(R u57 Z2927 57)⟩,⟨(R u7 Z720 7),(R u121 Z1265 121),Z2358,Z3332⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3564,(R Z269 u5 5),(R Z269 u5 5)⟩,Z878,(R Z1604 u127 127),Z2594⟩,⟨⟨Z458,Z3755,Z458,Z458⟩,(R Z1021 u92 92),(R u101 Z1936 101),(R Z2800 u114 114)⟩,⟨⟨(R Z597 u92 92),Z3951,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1183,(R (R (R Z2247 u36 36) u43 43) u60 60),(R u63 (R u57 Z3012 57) 63)⟩,⟨Z759,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2377,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3437,(R u1 Z38 1),(R u1 Z38 1)⟩,Z790,(R Z1392 u92 92),(R Z2456 u64 64)⟩,⟨⟨(R u7 Z336 7),Z3616,(R u7 Z336 7),(R u7 Z336 7)⟩,Z924,Z1730,(R u50 Z2660 50)⟩,⟨⟨Z488,Z3791,Z488,Z488⟩,(R Z1075 u69 69),(R u100 Z2056 100),(R (R Z2858 u103 103) u127 127)⟩,⟨⟨Z652,Z4025,Z652,Z652⟩,Z1209,(R u101 Z2307 101),(R (R Z3207 u94 94) u122 122)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3479,(R u65 Z70 65),(R u65 Z70 65)⟩,Z808,(R Z1498 u94 94),Z2484⟩,⟨⟨Z386,Z3668,Z386,Z386⟩,Z958,(R u100 Z1861 100),(R u101 Z2742 101)⟩,⟨⟨(R u107 Z526 107),Z3828,(R u107 Z526 107),(R u107 Z526 107)⟩,Z1115,Z2124,Z2896⟩,⟨⟨Z687,Z4136,Z687,Z687⟩,Z1231,Z2340,(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3521,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u65 Z856 65),(R u63 Z1569 63),(R u50 Z2547 50)⟩,⟨⟨Z443,Z3712,Z443,Z443⟩,(R Z992 u28 28),(R u37 Z1907 37),(R u50 Z2770 50)⟩,⟨⟨(R Z570 u28 28),Z3876,(R Z570 u28 28),(R Z570 u28 28)⟩,(R u7 Z1149 7),(R u107 Z2205 107),(R u121 Z2936 121)⟩,⟨Z728,(R u121 Z1274 121),Z2365,Z3337⟩⟩,⟨⟨⟨Z288,Z3570,Z288,Z288⟩,(R u50 Z883 50),(R (R Z1627 u28 28) u30 30),Z2618⟩,⟨⟨Z469,Z3759,Z469,Z469⟩,Z1028,(R u101 Z1940 101),Z2807⟩,⟨⟨Z605,Z3976,Z605,Z605⟩,Z1189,(R u107 Z2253 107),(R u121 (R u107 Z3041 107) 121)⟩,⟨Z768,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2381,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3446,(R u1 Z43 1),(R u1 Z43 1)⟩,Z796,(R (R Z1470 u30 30) u61 61),(R Z2461 u64 64)⟩,⟨⟨(R u7 Z340 7),Z3620,(R u7 Z340 7),(R u7 Z340 7)⟩,Z935,(R u100 Z1749 100),(R u100 Z2692 100)⟩,⟨⟨Z492,Z3806,Z492,Z492⟩,Z1088,(R u57 Z2074 57),Z2866⟩,⟨⟨Z657,Z4035,Z657,Z657⟩,Z1215,(R u101 Z2316 101),(R u63 Z3231 63)⟩⟩,⟨⟨⟨Z152,Z3500,Z152,Z152⟩,(R u1 Z814 1),Z1555,Z2488⟩,⟨⟨(R u1 Z398 1),Z3689,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z968 u67 67),(R u100 Z1868 100),(R u50 Z2754 50)⟩,⟨⟨(R u107 Z538 107),Z3832,(R u107 Z538 107),(R u107 Z538 107)⟩,(R Z1126 u94 94),Z2135,Z2908⟩,⟨⟨(R Z703 u94 94),(R (R Z4150 u60 60) u124 124),(R Z703 u94 94),(R Z703 u94 94)⟩,(R u57 Z1242 57),Z2344,Z3319⟩⟩,⟨⟨⟨Z247,Z3528,Z247,Z247⟩,Z866,Z1580,(R u50 Z2554 50)⟩,⟨⟨Z450,Z3727,Z450,Z450⟩,(R Z996 u28 28),(R u37 Z1911 37),Z2777⟩,⟨⟨Z574,Z3880,Z574,Z574⟩,(R u71 Z1167 71),(R u107 Z2218 107),(R u121 Z2940 121)⟩,⟨(R u71 Z740 71),(R u121 Z1280 121),Z2369,Z3351⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3577,(R Z295 u69 69),(R Z295 u69 69)⟩,Z895,(R (R Z1631 u28 28) u64 64),Z2636⟩,⟨⟨Z476,Z3763,Z476,Z476⟩,Z1038,Z2025,(R u63 Z2815 63)⟩,⟨⟨(R Z621 u5 5),Z3984,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1195,(R u100 Z2260 100),(R u121 Z3149 121)⟩,⟨Z772,(R Z1362 u28 28),(R (R Z2404 u39 39) u43 43),Z3401⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3425,(R u65 Z21 65),(R u65 Z21 65)⟩,Z777,Z1367,(R (R Z2432 u103 103) u127 127)⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3593,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R Z913 u114 114),(R (R Z1654 u92 92) u94 94),Z2644⟩,⟨⟨Z481,Z3780,Z481,Z481⟩,Z1050,(R u100 Z2048 100),Z2833⟩,⟨⟨Z631,Z3997,Z631,Z631⟩,Z1200,(R u37 Z2278 37),(R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3456,(R u65 Z63 65),(R u65 Z63 65)⟩,Z801,Z1489,Z2475⟩,⟨⟨Z360,Z3645,Z360,Z360⟩,Z945,Z1765,(R u37 Z2712 37)⟩,⟨⟨Z505,Z3820,Z505,Z505⟩,(R Z1101 u30 30),(R u121 (R u107 Z2102 107) 121),(R Z2883 u64 64)⟩,⟨⟨(R Z677 u30 30),Z4048,(R Z677 u30 30),(R Z677 u30 30)⟩,Z1222,Z2329,(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u36 36),Z3508,(R (R Z165 u3 3) u36 36),(R (R Z165 u3 3) u36 36)⟩,(R u65 Z840 65),(R u63 Z1560 63),(R u57 Z2503 57)⟩,⟨⟨(R u65 Z418 65),Z3699,(R u65 Z418 65),(R u65 Z418 65)⟩,Z974,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2762⟩,⟨⟨Z553,Z3854,Z553,Z553⟩,(R u7 Z1135 7),(R Z2143 u58 58),(R u57 Z2921 57)⟩,⟨(R u7 Z714 7),(R u57 Z1251 57),Z2349,Z3325⟩⟩,⟨⟨⟨Z265,Z3546,Z265,Z265⟩,Z875,Z1590,(R (R u50 Z2565 50) u58 58)⟩,⟨⟨Z455,Z3752,Z455,Z455⟩,(R Z1018 u92 92),(R u101 Z1932 101),Z2794⟩,⟨⟨Z594,Z3885,Z594,Z594⟩,(R u71 Z1175 71),Z2223,(R (R u121 Z2945 121) u122 122)⟩,⟨(R u71 Z749 71),(R (R Z1312 u28 28) u58 58),Z2374,Z3373⟩⟩⟩,⟨⟨⟨⟨Z35,Z3433,Z35,Z35⟩,Z782,(R Z1389 u92 92),Z2442⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3613,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z919,(R (R Z1658 u92 92) u94 94),(R u50 Z2648 50)⟩,⟨⟨Z485,Z3786,Z485,Z485⟩,Z1064,Z2053,(R (R Z2853 u103 103) u127 127)⟩,⟨⟨Z644,(R (R Z4014 u60 60) u124 124),Z644,Z644⟩,Z1204,(R u37 Z2294 37),Z3198⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3467,(R u65 Z67 65),(R u65 Z67 65)⟩,Z805,(R Z1495 u94 94),Z2481⟩,⟨⟨(R u71 Z366 71),Z3663,(R u71 Z366 71),(R u71 Z366 71)⟩,Z952,(R u100 Z1848 100),(R u101 Z2732 101)⟩,⟨⟨Z522,Z3825,Z522,Z522⟩,Z1106,Z2118,Z2888⟩,⟨⟨Z682,Z4075,Z682,Z682⟩,Z1226,Z2335,Z3310⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3515,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u65 Z849 65),Z1565,(R (R Z2537 u97 97) u114 114)⟩,⟨⟨Z436,Z3707,Z436,Z436⟩,Z986,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2767⟩,⟨⟨(R Z567 u28 28),Z3873,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u7 Z1145 7),(R Z2168 u122 122),(R u57 Z2928 57)⟩,⟨(R u7 Z722 7),(R u121 Z1268 121),Z2359,Z3333⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3566,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u50 Z879 50),(R Z1605 u127 127),Z2601⟩,⟨⟨Z459,Z3756,Z459,Z459⟩,(R Z1022 u92 92),(R u101 Z1937 101),(R Z2802 u114 114)⟩,⟨⟨(R Z598 u92 92),Z3955,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1184,(R (R (R Z2248 u36 36) u43 43) u60 60),(R u57 Z3014 57)⟩,⟨Z761,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2378,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3439,(R u1 Z39 1),(R u1 Z39 1)⟩,Z791,Z1393,(R Z2458 u64 64)⟩,⟨⟨(R u7 Z337 7),Z3617,(R u7 Z337 7),(R u7 Z337 7)⟩,Z926,(R u50 Z1731 50),(R u100 Z2679 100)⟩,⟨⟨Z489,Z3792,Z489,Z489⟩,Z1076,Z2057,Z2859⟩,⟨⟨Z653,Z4029,Z653,Z653⟩,Z1210,(R u101 Z2310 101),(R (R Z3209 u94 94) u122 122)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3481,(R u65 Z71 65),(R u65 Z71 65)⟩,Z809,Z1499,Z2485⟩,⟨⟨Z387,Z3670,Z387,Z387⟩,Z961,(R u100 Z1865 100),(R u101 Z2745 101)⟩,⟨⟨(R u107 Z529 107),Z3829,(R u107 Z529 107),(R u107 Z529 107)⟩,Z1121,Z2126,Z2903⟩,⟨⟨(R Z699 u94 94),(R (R Z4137 u60 60) u124 124),(R Z699 u94 94),(R Z699 u94 94)⟩,Z1233,Z2341,(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3524,(R u100 Z186 100),(R u100 Z186 100)⟩,Z859,(R u63 Z1571 63),(R u50 Z2548 50)⟩,⟨⟨Z444,Z3713,Z444,Z444⟩,Z993,(R u37 Z1908 37),(R u50 Z2771 50)⟩,⟨⟨(R Z571 u28 28),Z3877,(R Z571 u28 28),(R Z571 u28 28)⟩,(R u71 Z1161 71),(R u107 Z2211 107),(R u121 Z2937 121)⟩,⟨(R u71 Z733 71),(R u121 Z1276 121),Z2366,Z3338⟩⟩,⟨⟨⟨Z289,Z3572,Z289,Z289⟩,(R u50 Z884 50),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2619⟩,⟨⟨Z470,Z3760,Z470,Z470⟩,Z1030,(R u101 Z1941 101),(R u63 Z2808 63)⟩,⟨⟨Z609,(R (R Z3977 u60 60) u124 124),Z609,Z609⟩,Z1191,(R u107 (R u100 Z2254 100) 107),(R u121 Z3136 121)⟩,⟨Z769,Z1341,Z2382,Z3392⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3449,(R u1 Z44 1),(R u1 Z44 1)⟩,Z797,(R (R Z1471 u30 30) u61 61),Z2464⟩,⟨⟨(R u7 Z341 7),Z3632,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z938 u3 3),(R u100 Z1751 100),Z2700⟩,⟨⟨Z493,Z3808,Z493,Z493⟩,(R Z1097 u30 30),(R (R Z2086 u33 33) u43 43),Z2869⟩,⟨⟨(R Z673 u30 30),Z4041,(R Z673 u30 30),(R Z673 u30 30)⟩,Z1217,(R u101 Z2317 101),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨Z155,Z3501,Z155,Z155⟩,(R u1 Z817 1),Z1556,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨(R u1 Z402 1),Z3690,(R u1 Z402 1),(R u1 Z402 1)⟩,(R Z969 u67 67),(R u100 Z1869 100),Z2755⟩,⟨⟨(R Z540 u67 67),Z3833,(R Z540 u67 67),(R Z540 u67 67)⟩,(R Z1127 u94 94),(R Z2138 u58 58),Z2909⟩,⟨⟨(R Z704 u94 94),Z4158,(R Z704 u94 94),(R Z704 u94 94)⟩,(R u57 Z1244 57),Z2345,Z3321⟩⟩,⟨⟨⟨Z259,Z3530,Z259,Z259⟩,(R u50 Z868 50),Z1581,(R u50 Z2557 50)⟩,⟨⟨Z451,Z3733,Z451,Z451⟩,Z997,(R u37 Z1912 37),Z2781⟩,⟨⟨Z579,Z3881,Z579,Z579⟩,(R u71 Z1169 71),(R u107 Z2219 107),(R u121 Z2941 121)⟩,⟨(R u71 Z742 71),Z1288,Z2370,Z3352⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3578,(R Z296 u69 69),(R Z296 u69 69)⟩,Z901,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2639⟩,⟨⟨Z477,Z3764,Z477,Z477⟩,(R Z1044 u5 5),Z2026,(R u63 Z2817 63)⟩,⟨⟨(R Z623 u5 5),Z3990,(R Z623 u5 5),(R Z623 u5 5)⟩,Z1196,Z2262,(R u121 Z3150 121)⟩,⟨Z773,(R Z1363 u28 28),(R u107 Z2409 107),Z3403⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3427,(R u65 Z22 65),(R u65 Z22 65)⟩,Z778,Z1384,Z2435⟩,⟨⟨(R u71 Z320 71),Z3594,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z914 u114 114),(R (R Z1655 u92 92) u94 94),Z2645⟩,⟨⟨Z482,Z3782,Z482,Z482⟩,Z1051,(R u100 Z2049 100),Z2836⟩,⟨⟨Z635,Z4001,Z635,Z635⟩,Z1201,(R u37 Z2281 37),(R (R (R Z3183 u30 30) u58 58) u61 61)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3458,(R u65 Z64 65),(R u65 Z64 65)⟩,Z802,Z1490,Z2476⟩,⟨⟨(R u71 Z362 71),Z3647,(R u71 Z362 71),(R u71 Z362 71)⟩,Z947,(R (R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39) u43 43),(R u37 Z2716 37)⟩,⟨⟨(R (R Z515 u3 3) u43 43),Z3822,(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,(R Z1102 u30 30),(R u121 (R u107 Z2106 107) 121),(R Z2884 u64 64)⟩,⟨⟨(R Z678 u30 30),Z4061,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1223,Z2330,Z3304⟩⟩,⟨⟨⟨Z179,Z3509,Z179,Z179⟩,(R u65 Z843 65),(R u63 Z1562 63),(R u121 Z2525 121)⟩,⟨⟨(R u65 Z421 65),Z3701,(R u65 Z421 65),(R u65 Z421 65)⟩,Z976,(R u101 Z1891 101),(R u50 Z2764 50)⟩,⟨⟨Z557,Z3861,Z557,Z557⟩,(R u7 Z1137 7),(R Z2164 u122 122),(R u57 Z2922 57)⟩,⟨(R u7 Z716 7),(R u57 Z1253 57),Z2351,Z3327⟩⟩,⟨⟨⟨Z266,Z3550,Z266,Z266⟩,Z876,Z1591,(R (R u50 Z2566 50) u58 58)⟩,⟨⟨Z456,Z3753,Z456,Z456⟩,Z1019,(R u101 Z1933 101),Z2795⟩,⟨⟨(R Z595 u92 92),Z3886,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1177,Z2236,Z2999⟩,⟨(R u71 Z751 71),(R (R Z1313 u30 30) u58 58),Z2375,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3434,(R u1 Z36 1),(R u1 Z36 1)⟩,Z787,(R Z1390 u92 92),Z2444⟩,⟨⟨Z334,Z3614,Z334,Z334⟩,Z921,Z1712,(R u50 Z2651 50)⟩,⟨⟨Z486,Z3787,Z486,Z486⟩,Z1067,(R u100 Z2054 100),(R (R Z2856 u103 103) u127 127)⟩,⟨⟨(R Z647 u69 69),Z4017,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1205,(R Z2299 u61 61),(R Z3205 u122 122)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3469,(R u65 Z68 65),(R u65 Z68 65)⟩,Z806,(R Z1496 u94 94),Z2482⟩,⟨⟨(R u71 Z368 71),Z3665,(R u71 Z368 71),(R u71 Z368 71)⟩,Z954,(R u100 Z1849 100),(R u101 Z2734 101)⟩,⟨⟨(R u107 Z523 107),Z3826,(R u107 Z523 107),(R u107 Z523 107)⟩,Z1109,Z2119,Z2889⟩,⟨⟨Z683,(R (R Z4076 u60 60) u124 124),Z683,Z683⟩,Z1227,Z2336,(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3517,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u65 Z851 65),(R u63 Z1566 63),(R u50 Z2542 50)⟩,⟨⟨Z440,Z3708,Z440,Z440⟩,Z989,Z1905,Z2768⟩,⟨⟨Z568,Z3874,Z568,Z568⟩,(R u7 Z1146 7),(R Z2169 u122 122),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩,⟨(R u7 Z723 7),(R u121 Z1270 121),Z2361,Z3335⟩⟩,⟨⟨⟨Z285,Z3568,Z285,Z285⟩,(R u50 Z880 50),Z1606,Z2615⟩,⟨⟨Z460,Z3757,Z460,Z460⟩,Z1023,(R u101 Z1938 101),(R Z2804 u114 114)⟩,⟨⟨Z599,(R (R Z3957 u60 60) u124 124),Z599,Z599⟩,Z1186,(R u107 Z2250 107),(R u121 (R u107 Z3039 107) 121)⟩,⟨Z764,(R (R Z1338 u92 92) u122 122),Z2379,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3443,(R u1 Z41 1),(R u1 Z41 1)⟩,Z794,Z1447,(R Z2459 u64 64)⟩,⟨⟨(R u7 Z338 7),Z3618,(R u7 Z338 7),(R u7 Z338 7)⟩,Z928,(R u50 Z1732 50),Z2680⟩,⟨⟨Z490,Z3801,Z490,Z490⟩,Z1077,Z2064,Z2863⟩,⟨⟨Z654,Z4030,Z654,Z654⟩,Z1212,(R u101 Z2311 101),(R (R Z3210 u94 94) u122 122)⟩⟩,⟨⟨⟨Z87,Z3483,Z87,Z87⟩,Z810,Z1553,Z2486⟩,⟨⟨(R u1 Z389 1),Z3674,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z964 u67 67),(R u100 Z1866 100),Z2748⟩,⟨⟨(R u107 Z532 107),Z3830,(R u107 Z532 107),(R u107 Z532 107)⟩,(R Z1123 u94 94),Z2128,Z2906⟩,⟨⟨(R Z701 u94 94),Z4148,(R Z701 u94 94),(R Z701 u94 94)⟩,Z1235,Z2342,Z3317⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3525,(R u100 Z187 100),(R u100 Z187 100)⟩,Z864,(R u63 Z1572 63),(R u50 Z2551 50)⟩,⟨⟨Z446,Z3715,Z446,Z446⟩,(R Z994 u28 28),(R u37 Z1909 37),(R u50 Z2772 50)⟩,⟨⟨(R Z572 u28 28),Z3878,(R Z572 u28 28),(R Z572 u28 28)⟩,(R u71 Z1163 71),(R u107 Z2214 107),(R u121 Z2938 121)⟩,⟨(R u71 Z736 71),(R u121 Z1277 121),Z2367,Z3339⟩⟩,⟨⟨⟨Z290,Z3574,Z290,Z290⟩,Z891,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2620⟩,⟨⟨Z472,Z3761,Z472,Z472⟩,Z1032,Z1957,(R u63 Z2811 63)⟩,⟨⟨Z611,Z3981,Z611,Z611⟩,Z1193,(R u107 Z2256 107),(R u121 Z3137 121)⟩,⟨Z770,Z1355,(R u63 Z2385 63),Z3395⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3451,(R u1 Z45 1),(R u1 Z45 1)⟩,Z798,(R (R Z1472 u30 30) u61 61),Z2471⟩,⟨⟨(R u7 Z342 7),Z3635,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z940 u3 3),(R u100 Z1753 100),(R u37 Z2703 37)⟩,⟨⟨Z494,Z3809,Z494,Z494⟩,(R Z1098 u30 30),(R u121 (R u107 Z2093 107) 121),Z2875⟩,⟨⟨Z674,Z4045,Z674,Z674⟩,Z1219,(R u101 Z2320 101),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨Z158,Z3503,Z158,Z158⟩,(R u1 Z823 1),(R u63 Z1557 63),(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨(R u1 Z405 1),Z3691,(R u1 Z405 1),(R u1 Z405 1)⟩,Z970,(R u100 Z1870 100),Z2757⟩,⟨⟨Z546,Z3835,Z546,Z546⟩,(R Z1128 u94 94),(R Z2140 u58 58),Z2910⟩,⟨⟨(R u7 Z707 7),(R (R Z4159 u60 60) u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u57 Z1245 57),Z2346,Z3322⟩⟩,⟨⟨⟨Z261,Z3531,Z261,Z261⟩,Z869,Z1582,(R u50 Z2560 50)⟩,⟨⟨Z452,Z3735,Z452,Z452⟩,Z999,(R u37 Z1913 37),Z2783⟩,⟨⟨Z583,Z3882,Z583,Z583⟩,(R u71 Z1171 71),(R u107 Z2220 107),(R u121 Z2942 121)⟩,⟨(R u71 Z745 71),(R (R Z1309 u28 28) u30 30),Z2371,Z3353⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3579,(R u7 Z304 7),(R u7 Z304 7)⟩,Z902,Z1641,Z2641⟩,⟨⟨Z478,Z3775,Z478,Z478⟩,(R Z1046 u5 5),Z2031,(R u63 Z2821 63)⟩,⟨⟨(R Z625 u5 5),Z3994,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1197,(R u100 Z2264 100),Z3158⟩,⟨Z774,(R Z1364 u28 28),Z2412,Z3405⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296178 ok2296178)
