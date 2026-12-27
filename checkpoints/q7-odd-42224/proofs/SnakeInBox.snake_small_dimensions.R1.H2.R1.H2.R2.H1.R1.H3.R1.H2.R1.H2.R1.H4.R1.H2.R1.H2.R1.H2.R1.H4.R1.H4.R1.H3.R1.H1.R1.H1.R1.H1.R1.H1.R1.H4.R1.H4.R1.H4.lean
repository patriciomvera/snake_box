import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 97318121824393) (lf 1531270608053633044) (lf 3424565)) (node (lf 10805715081) (lf 3959873587) (lf 1585320401457348688) (lf 3359083)) (node (lf 31337759301653) (lf 12550840477) (lf 1067481769849749676) (lf 102264782405656)) (node (lf 88521223381137) (lf 1613893) (lf 25636585534) (lf 102266795671606))) (node (node (lf 4630814725) (lf 1053944578930204834) (lf 1843353) (lf 3350935)) (node (lf 29138736029715) (lf 1387139475112869924) (lf 13134568226422340206628) (lf 3375485)) (node (lf 10404369013426501148690) (lf 1135012671697289372) (lf 679987) (lf 105563585773596)) (node (lf 29140078338083) (lf 1044949476048404616) (lf 3350935) (lf 116560715481146))) (node (node (lf 1122313) (lf 11879702695) (lf 68725718605853) (lf 3342673)) (node (lf 99516339626131) (lf 105015642841255) (lf 196819561496614) (lf 10469212167)) (node (lf 4228128799) (lf 96111964126363120197550110) (lf 140754200477928) (lf 13087604776)) (node (lf 125905424130211) (lf 7315628109) (lf 3375385) (lf 14227767363))) (node (node (lf 9961593105864873607174) (lf 4362477613) (lf 121510330736797) (lf 3440993)) (node (lf 1237015) (lf 35737953542185) (lf 1941613) (lf 1105999)) (node (lf 53330676293663) (lf 1441187618644951072) (lf 2072701) (lf 123156845821996)) (node (lf 3154452519) (lf 12396644407632502292496) (lf 3277089) (lf 2031823)))) (node (node (node (lf 1597573) (lf 792726454291169416) (lf 14295802005) (lf 3359031)) (node (lf 14027202705) (lf 3959840787) (lf 9445746397716005126304) (lf 3408241)) (node (lf 10330428900450345598996) (lf 16980074653) (lf 7315529777) (lf 10201194520)) (node (lf 123708011454609) (lf 11953940561512599404548) (lf 141304224751809) (lf 12214460470))) (node (node (lf 11074183301) (lf 59926672416811) (lf 1794139) (lf 3473729)) (node (lf 46732801122323) (lf 1387139475112755220) (lf 130307766132963) (lf 3473789)) (node (lf 981886983952629915) (lf 4362592315) (lf 2023635) (lf 13892812828)) (node (lf 24741763391493) (lf 1794253) (lf 3547567) (lf 138550948364346))) (node (node (lf 92919001325701) (lf 12819226791) (lf 68725987057741) (lf 3473749)) (node (lf 99516339658901) (lf 855784546461073558) (lf 7047258153) (lf 11543830572)) (node (lf 6375858207) (lf 105015911309487) (lf 8389615707) (lf 123156577386536)) (node (lf 95119098552453) (lf 8707854109071898083468) (lf 3490073) (lf 15302418532))) (node (node (lf 1433735) (lf 3288670225) (lf 794719) (lf 3539297)) (node (lf 2080579607) (lf 11511056563710617616424) (lf 68726792478765) (lf 15033171975)) (node (lf 35736342732817) (lf 141300197744817) (lf 1711436586065690716) (lf 100067638165556)) (node (lf 100616656707747) (lf 1008921229322190992) (lf 3408169) (lf 125358553464916)))) (node (node (node (lf 1597587) (lf 1044931881915941000) (lf 188021991850006) (lf 3522871)) (node (lf 3422724115) (lf 12148170899) (lf 876643) (lf 3539313)) (node (lf 84122774184073) (lf 12953428125) (lf 202317387923504) (lf 125354526933016)) (node (lf 2885984291) (lf 15369543813) (lf 141304157438144) (lf 125356540198966))) (node (node (lf 73735) (lf 11879686315) (lf 16846151899) (lf 3178821)) (node (lf 46730922074117) (lf 34638441930791) (lf 130307766132901) (lf 3383707)) (node (lf 51129505521685) (lf 4362592287) (lf 2056371) (lf 16644276252)) (node (lf 55528088969221) (lf 1794243) (lf 3162383) (lf 13893107776))) (node (node (lf 11342651529) (lf 3288719405) (lf 68725718556701) (lf 3408215)) (node (lf 99516339626117) (lf 1107989974220062870) (lf 136904835899561) (lf 12214919222)) (node (lf 12819095703) (lf 35738356228145) (lf 1007675) (lf 98967589650476)) (node (lf 125905424130181) (lf 778319) (lf 3293467) (lf 16913031292))) (node (node (lf 927837191354318982) (lf 106114751766697) (lf 778271) (lf 3457381)) (node (lf 100615582834835) (lf 11585104749883086422042) (lf 8389501005) (lf 2031751)) (node (lf 53328528744465) (lf 565315) (lf 17249050875) (lf 13087703092)) (node (lf 1384489) (lf 14698586323) (lf 3195179) (lf 16644833376)))) (node (node (node (lf 2483101701) (lf 10994520702001000833058) (lf 2040021) (lf 3522875)) (node (lf 10134659219) (lf 1482805) (lf 1876069) (lf 3252619)) (node (lf 32437673631771) (lf 16980025517) (lf 1007699) (lf 94568469331996)) (node (lf 12013854883) (lf 113263053914246) (lf 3227907) (lf 12482797626))) (node (node (lf 1122439) (lf 3288719403) (lf 68725987057755) (lf 3244363)) (node (lf 46732801122309) (lf 11437260579666835947542) (lf 1062975421309026468) (lf 3506559)) (node (lf 10537312397) (lf 4228341807) (lf 1126035161941164210) (lf 100066832859176)) (node (lf 55528894275589) (lf 5436448837) (lf 3293455) (lf 16644571200))) (node (node (lf 9887797112474236461060) (lf 35737416605737) (lf 121510733455517) (lf 3539287)) (node (lf 6641530511650192507012) (lf 31339772813337) (lf 13355992207901063921706) (lf 12886007872)) (node (lf 35736342749213) (lf 1441187619047669808) (lf 16980599003) (lf 13087637548)) (node (lf 1368103) (lf 1958095) (lf 3440925) (lf 15034081376))) (node (node (lf 5435957257) (lf 3691421747) (lf 1843297) (lf 3408231)) (node (lf 819742003801809030) (lf 12953542829) (lf 139104127639781) (lf 92369177608216)) (node (lf 88521357631641) (lf 1614019) (lf 17249050845) (lf 123157382692916)) (node (lf 89464347826477860678582280) (lf 1744981) (lf 3522861) (lf 16913465468))))) (node (node (node (node (lf 1106053) (lf 128104984289447) (lf 12544200348022960848916) (lf 3473717)) (node (lf 11879456905) (lf 3691405347) (lf 1585320401457348640) (lf 3457387)) (node (lf 31338296188951) (lf 16980074677) (lf 1135037413930401964) (lf 105563317338136)) (node (lf 106113677893777) (lf 55531042086981) (lf 210014908956734) (lf 105565330604086))) (node (node (lf 10000343173) (lf 1053944579064422562) (lf 16711950489) (lf 3375425)) (node (lf 46730922074131) (lf 1387139475112869908) (lf 107598382910851810972958756) (lf 3391869)) (node (lf 87421711769747) (lf 1564735) (lf 1666398938913718322) (lf 10469531676)) (node (lf 55528357404707) (lf 12175328519692063703106) (lf 3449251) (lf 123157785346106))) (node (node (lf 22541666164741) (lf 12819243183) (lf 53332555767885) (lf 3375445)) (node (lf 117108525670547) (lf 100617327796375) (lf 1612345847780524070) (lf 10470088732)) (node (lf 6375596059) (lf 106115691405495) (lf 2056315) (lf 11274936360)) (node (lf 125905692565667) (lf 15906513101) (lf 3408153) (lf 14228676692))) (node (node (lf 1187975) (lf 3288702993) (lf 1826911) (lf 3473761)) (node (lf 17044108140563) (lf 35737953542169) (lf 7315742821) (lf 1695879)) (node (lf 18143888220177) (lf 12953575601) (lf 1711436586065690716) (lf 125355869110316)) (node (lf 3691323431) (lf 15101206733) (lf 3309861) (lf 16912449615)))) (node (node (node (lf 1204359) (lf 1044931881915957412) (lf 990909030104334484) (lf 3408183)) (node (lf 7674638256168252833928) (lf 12282405043) (lf 1859683) (lf 3441009)) (node (lf 10330428896601853558792) (lf 12953493677) (lf 7047094321) (lf 13892780056)) (node (lf 8264866511433774596240) (lf 15369609413) (lf 141304224555201) (lf 13893025846))) (node (node (lf 13221666949) (lf 11068532859376786292772) (lf 6376104027) (lf 3506497)) (node (lf 29139004497941) (lf 99517749035156) (lf 130307497681093) (lf 3506557)) (node (lf 1286173) (lf 35738356211743) (lf 2023603) (lf 116558702215196)) (node (lf 55528357437477) (lf 1925325) (lf 3383707) (lf 12885450816))) (node (node (lf 11342520453) (lf 8781505959783715651750) (lf 53332555702301) (lf 3490133)) (node (lf 99516071190661) (lf 1107989974220161190) (lf 860201) (lf 12080021511)) (node (lf 10805829783) (lf 105015911309471) (lf 8389615675) (lf 125355600674856)) (node (lf 125905692598437) (lf 1695823) (lf 3522841) (lf 2031683))) (node (node (lf 1433759) (lf 4362477585) (lf 6510338079) (lf 3375461)) (node (lf 3691192343) (lf 1531963) (lf 8389501029) (lf 15033491552)) (node (lf 53328528777233) (lf 17248559281) (lf 1711436586065690716) (lf 102266661453876)) (node (lf 100617059377319) (lf 696403) (lf 3424553) (lf 16644735060)))) (node (node (node (lf 1597603) (lf 32438747504683) (lf 1843413) (lf 3277113)) (node (lf 1812127763) (lf 12550856883) (lf 811043) (lf 3359091)) (node (lf 88520954929289) (lf 16980123821) (lf 202317119488048) (lf 16644243480)) (node (lf 6644097059) (lf 125908377247941) (lf 3162371) (lf 16644489270))) (node (node (lf 188423) (lf 15906250925) (lf 9224371956933029675162) (lf 3227973)) (node (lf 46732801155093) (lf 34638441930775) (lf 1062977070778040516) (lf 3408255)) (node (lf 10477894764999764770828) (lf 34638576148527) (lf 1859795) (lf 138548935098396)) (node (lf 29140078338053) (lf 1925315) (lf 3211535) (lf 116561118134336))) (node (node (lf 24740957921293) (lf 35737416622121) (lf 68725718491165) (lf 3424599)) (node (lf 117108525670533) (lf 9076653868811560468630) (lf 15638241449) (lf 12482723847)) (node (lf 14966579351) (lf 35738356162593) (lf 8255266875) (lf 100067101294636)) (node (lf 125906229436549) (lf 1712335) (lf 3326235) (lf 14227767375))) (node (node (lf 1187857) (lf 106114751733905) (lf 123710025195679) (lf 3506533)) (node (lf 100615985504407) (lf 12819325099) (lf 8389500973) (lf 16912449543)) (node (lf 53330676293657) (lf 581699) (lf 16980599021) (lf 12080242740)) (node (lf 22542605918217) (lf 14295916691) (lf 3309867) (lf 138553498501216)))) (node (node (node (lf 4630585349) (lf 10994736874783114616866) (lf 1745049) (lf 3244351)) (node (lf 10403111059) (lf 31339638579221) (lf 57731139018789) (lf 3449251)) (node (lf 32437539397651) (lf 16980025501) (lf 1007667) (lf 98966515908636)) (node (lf 8338730055520019054755) (lf 1613961) (lf 3252619) (lf 13087752250))) (node (node (lf 1237127) (lf 3288719399) (lf 53332555816989) (lf 3342667)) (node (lf 86321931657363) (lf 11437233557518980268054) (lf 1062977070777794724) (lf 3539327)) (node (lf 1302559) (lf 4228341791) (lf 16712130743) (lf 102265856147496)) (node (lf 88253503491431971867082756) (lf 5436448781) (lf 3326223) (lf 138551351017536))) (node (node (lf 918820095555379332) (lf 26941055115281) (lf 139103322218709) (lf 3318163)) (node (lf 7822122132367603810436) (lf 35737953558569) (lf 15906726115) (lf 1105987)) (node (lf 53328528793629) (lf 1441187619047669792) (lf 16980598971) (lf 11543371820)) (node (lf 30239321546787) (lf 1712209) (lf 3490077) (lf 15301640271))) (node (node (lf 3288604689) (lf 3959857203) (lf 53332690051105) (lf 3424615)) (node (lf 1253401) (lf 12953542813) (lf 130307900350637) (lf 94568200896536)) (node (lf 106113677910173) (lf 1630403) (lf 16980484317) (lf 125356405981236)) (node (lf 89464347826477860678565896) (lf 46734814781461) (lf 3178801) (lf 89464347826477860678565896))))) (node (node (node (node (lf 1204357) (lf 128104447402121) (lf 14295916741) (lf 3506485)) (node (lf 11879587985) (lf 3691405331) (lf 1585320401457250336) (lf 3285391)) (node (lf 31338296188949) (lf 12550774941) (lf 16040935630) (lf 10201096216)) (node (lf 106113677861009) (lf 55531042021381) (lf 25636356158) (lf 12214362166))) (node (node (lf 11074084997) (lf 1417261) (lf 2039961) (lf 3408193)) (node (lf 29139004465171) (lf 11363446580124630417428) (lf 13134550210374361710628) (lf 3416479)) (node (lf 120407194820755) (lf 35738356244535) (lf 2056439) (lf 13087506460)) (node (lf 55528894275619) (lf 1695949) (lf 3482023) (lf 125356808634426))) (node (node (lf 22541666230281) (lf 11745452199) (lf 68725987057749) (lf 3391829)) (node (lf 117110136283283) (lf 135802505322663) (lf 1908841) (lf 11274616839)) (node (lf 4228112407) (lf 106115691372719) (lf 1024123) (lf 13892911144)) (node (lf 125906229436579) (lf 13758931085) (lf 3424537) (lf 15033172035))) (node (node (lf 1695889) (lf 35737416572945) (lf 6510338139) (lf 3490145)) (node (lf 30238247673875) (lf 31339638497305) (lf 8389501035) (lf 14227767303)) (node (lf 35736342732825) (lf 12953575585) (lf 208915598884972) (lf 16644407340)) (node (lf 3691372583) (lf 14027432081) (lf 3211559) (lf 16913129596)))) (node (node (node (lf 1335431) (lf 1044928033423917192) (lf 188022797254726) (lf 3424567)) (node (lf 1204243) (lf 12550840499) (lf 827491) (lf 3457393)) (node (lf 10330428900450345598984) (lf 12953493661) (lf 202317388120144) (lf 116558433779736)) (node (lf 8265006124671624741008) (lf 15369674949) (lf 141303956119745) (lf 116560447045686))) (node (node (lf 13221798021) (lf 11068532859376786292748) (lf 6241869851) (lf 3522881)) (node (lf 46731190542357) (lf 1499191) (lf 130307497681061) (lf 3539325)) (node (lf 51129237069845) (lf 4362592311) (lf 2056419) (lf 123155772080156)) (node (lf 29139809902597) (lf 1794255) (lf 3178761) (lf 13087801408))) (node (node (lf 92919001391241) (lf 1450033) (lf 68725987057693) (lf 3539285)) (node (lf 117108257235077) (lf 1107989974220161174) (lf 7047258153) (lf 12080701492)) (node (lf 12819112095) (lf 864796144299262110) (lf 1007723) (lf 16644374568)) (node (lf 99517145063557) (lf 663631) (lf 3244315) (lf 2031811))) (node (node (lf 1695903) (lf 91880723694654925561987088) (lf 6510338079) (lf 3391845)) (node (lf 3691241495) (lf 11585104751532957909034) (lf 7315693645) (lf 15301927012)) (node (lf 53330676293661) (lf 17248559265) (lf 208915598770268) (lf 105565196386356)) (node (lf 783718705347707014) (lf 6107603027) (lf 3457321) (lf 138552693194836)))) (node (node (node (lf 873787397950718084) (lf 32438613270563) (lf 16711950549) (lf 3359035)) (node (lf 5570256915) (lf 12282388643) (lf 15772459235) (lf 3391859)) (node (lf 10805780631) (lf 16980123805) (lf 1657384043480219696) (lf 138548666662936)) (node (lf 11208532131) (lf 125908377182341) (lf 3187075) (lf 138550679928886))) (node (node (lf 319495) (lf 11611185293) (lf 1810525) (lf 3162443)) (node (lf 29139004465157) (lf 34638307680279) (lf 1062977070778040484) (lf 3441023)) (node (lf 10478164982626875818004) (lf 34638576148511) (lf 1859763) (lf 94569274638376)) (node (lf 55528894341157) (lf 1053962173398220994) (lf 3244303) (lf 123158187999296))) (node (node (lf 24740957888517) (lf 3288719401) (lf 139103322218715) (lf 3473751)) (node (lf 117110136348821) (lf 35737953558581) (lf 16712016041) (lf 12483354682)) (node (lf 1318945) (lf 35737953509409) (lf 8255135803) (lf 102266124582956)) (node (lf 6641602578041397330052) (lf 1695943) (lf 3375389) (lf 14228774996))) (node (node (lf 3288473613) (lf 864788446912544912) (lf 123160269275294) (lf 3539301)) (node (lf 100615985488019) (lf 9224227823600260169882) (lf 68726792429645) (lf 16912539772)) (node (lf 53330676293649) (lf 680003) (lf 16980599005) (lf 13893009460)) (node (lf 89464347826477860678582308) (lf 14698569875) (lf 3391789) (lf 16644866148)))) (node (node (node (lf 4630618117) (lf 837765199746654370) (lf 16711852185) (lf 3277119)) (node (lf 7748434236364146507923) (lf 31339638464533) (lf 59930162274341) (lf 3187075)) (node (lf 50031738724379) (lf 16979959965) (lf 811091) (lf 100066027552796)) (node (lf 1351717) (lf 1908945) (lf 3293443) (lf 12482895930))) (node (node (lf 1368199) (lf 4228259887) (lf 68725718605909) (lf 3178833)) (node (lf 99516071190675) (lf 11437260579666835849238) (lf 7047241799) (lf 10200743943)) (node (lf 2214846491) (lf 4228309039) (lf 17249018103) (lf 105564391079976)) (node (lf 95119098552483) (lf 6241755205) (lf 3490067) (lf 1695811))) (node (node (lf 918828892453707908) (lf 3288703017) (lf 123709890928797) (lf 3375457)) (node (lf 7822230220957885309074) (lf 35737953558553) (lf 15906726059) (lf 1597575)) (node (lf 35736342749209) (lf 1441187619047604256) (lf 16846250171) (lf 13892943916)) (node (lf 2751782947) (lf 6510223437) (lf 3522845) (lf 15302516836))) (node (node (lf 5436088337) (lf 3557187619) (lf 53332689952801) (lf 3457383)) (node (lf 18143619768341) (lf 16980123835) (lf 139104127590605) (lf 98966247473176)) (node (lf 106113677910169) (lf 1728707) (lf 1153060609606910172) (lf 16644472884)) (node (lf 97318121824421) (lf 1531274456545771588) (lf 3375413) (lf 97318121824421))))) (node (node (node (node (lf 1335429) (lf 97318121808009) (lf 14832804037) (lf 3522869)) (node (lf 14027071633) (lf 3959840803) (lf 1585320401323032608) (lf 3375473)) (node (lf 10330320810210796666888) (lf 16980074669) (lf 16040706222) (lf 13087473688)) (node (lf 123708011454617) (lf 11953868503918561476612) (lf 141304224751841) (lf 13087719478))) (node (node (lf 13221601413) (lf 26941055131685) (lf 136354475966616) (lf 3440961)) (node (lf 46731190509587) (lf 1387137825643986964) (lf 13134568224772871192612) (lf 3441021)) (node (lf 981871590655615122) (lf 35738356244511) (lf 2023651) (lf 10469629980)) (node (lf 29140078370853) (lf 1679555) (lf 3514795) (lf 16644522042))) (node (node (lf 9740061023700435124228) (lf 12819226795) (lf 53332555767837) (lf 3424597)) (node (lf 86321931657349) (lf 135801968320663) (lf 860261) (lf 11275395112)) (node (lf 6375596055) (lf 106115691372703) (lf 8389615723) (lf 116559507521576)) (node (lf 99517413531813) (lf 15906611405) (lf 3473689) (lf 15033983072))) (node (node (lf 1302663) (lf 4362477609) (lf 6510338139) (lf 3514795)) (node (lf 30238650343447) (lf 35737953443865) (lf 68726792478821) (lf 14228185172)) (node (lf 53328528777241) (lf 17248559295) (lf 208915598884956) (lf 138550008840236)) (node (lf 88858040197222780681601030) (lf 15101206673) (lf 3227943) (lf 123159530176596)))) (node (node (node (lf 1335443) (lf 1044931881915957384) (lf 188022797254678) (lf 3506487)) (node (lf 1812111379) (lf 12148170915) (lf 7181475939) (lf 3482023)) (node (lf 10330428900450345582600) (lf 16980123829) (lf 202317388120112) (lf 123155503644696)) (node (lf 2617548835) (lf 14295801989) (lf 141304157634784) (lf 123157516910646))) (node (node (lf 1105927) (lf 11068532859376786243596) (lf 6376087579) (lf 3547567)) (node (lf 29138736029701) (lf 31339772796951) (lf 125909316706469) (lf 3359103)) (node (lf 18143888187405) (lf 4362592303) (lf 2056403) (lf 125354795368476)) (node (lf 55528894308389) (lf 1925327) (lf 3244301) (lf 12885549120))) (node (node (lf 11342585993) (lf 35737416622125) (lf 68725718556749) (lf 3359063)) (node (lf 117110136316053) (lf 1107986125593821334) (lf 16712016101) (lf 12214255623)) (node (lf 10671579287) (lf 1581121) (lf 1007707) (lf 138549740404776)) (node (lf 125906229469349) (lf 647239) (lf 3277083) (lf 16912449603))) (node (node (lf 1695919) (lf 106114751783081) (lf 778331) (lf 3424613)) (node (lf 84022336846697872777953286) (lf 11585104751532957909018) (lf 7315693613) (lf 2031623)) (node (lf 35736342700049) (lf 1153027620231053472) (lf 141304224768237) (lf 12080144436)) (node (lf 819750800901554310) (lf 5704933395) (lf 3522857) (lf 125359358771296)))) (node (node (node (lf 1089541) (lf 58827831877675) (lf 15101239449) (lf 3391803)) (node (lf 82814444134824463330082835) (lf 12282388627) (lf 15369789603) (lf 3424627)) (node (lf 720660063086346376) (lf 12148121757) (lf 1007715) (lf 92369446043676)) (node (lf 11476983971) (lf 1630279) (lf 3195139) (lf 105565599039546))) (node (node (lf 581639) (lf 8707655931444491223180) (lf 53332555817045) (lf 3195211)) (node (lf 46732801187861) (lf 11437260579666835947558) (lf 1044961022799544484) (lf 3473791)) (node (lf 10478164982626875768844) (lf 4228341815) (lf 1728691) (lf 98967321215016)) (node (lf 55528357404677) (lf 1679437) (lf 3260687) (lf 125357211287616))) (node (node (lf 42334217805837) (lf 4362477615) (lf 139103053766869) (lf 3490135)) (node (lf 117110136283269) (lf 31339772813353) (lf 7315742763) (lf 12885426183)) (node (lf 18144022470681) (lf 11806208975238511067168) (lf 16980599019) (lf 105564659515436)) (node (lf 8412526040113556504708) (lf 1827023) (lf 3391773) (lf 15033172047))) (node (node (lf 2214731785) (lf 1466419) (lf 122610177917086) (lf 3359079)) (node (lf 711652314142883974) (lf 12953542837) (lf 68726792429613) (lf 85772107743256)) (node (lf 87046200935750735069642768) (lf 811075) (lf 17249050861) (lf 116560312827956)) (node (lf 89464347826474012186542088) (lf 981901281160872082) (lf 3457325) (lf 138553766936676)))) (node (node (node (lf 4630683653) (lf 1053944579064430763) (lf 2040033) (lf 3309887)) (node (lf 1220629) (lf 11363446580124630417428) (lf 13134568226422340206660) (lf 3219847)) (node (lf 10404368998033204142098) (lf 864793395117523100) (lf 811059) (lf 102265050841116)) (node (lf 29139809902627) (lf 1908873) (lf 3326211) (lf 13893058618))) (node (node (lf 1630343) (lf 4228243495) (lf 51133398294557) (lf 3244369)) (node (lf 117108257235091) (lf 11437260579116744491030) (lf 196819561496646) (lf 10201653272)) (node (lf 2214846487) (lf 4228309023) (lf 17249018089) (lf 11274838056)) (node (lf 99517145063587) (lf 5167947789) (lf 3162391) (lf 1695939))) (node (node (lf 253969) (lf 35737416605713) (lf 139103053717709) (lf 3408225)) (node (lf 7822230220957885309060) (lf 31339772715033) (lf 9224444023324234498218) (lf 1695751)) (node (lf 53328528793625) (lf 11806208975238511067168) (lf 1135045110511911098) (lf 116559775957036)) (node (lf 30239724216359) (lf 6510223377) (lf 3178785) (lf 2031695))) (node (node (lf 5436219409) (lf 3557187603) (lf 53332555735073) (lf 3506535)) (node (lf 13745439023113) (lf 12550840493) (lf 139104127590573) (lf 100065759117336)) (node (lf 123708011454623) (lf 1859779) (lf 25636585566) (lf 138550545711156)) (node (lf 92919941079177) (lf 1531274456545771540) (lf 3391797) (lf 92919941079177))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfac075840e8b6f16dc03048eb88a223aa4bbc27f04fa06b42cd461d8c3a0d024bac1d90c3303ac15d45978b2e000230ac62f0c31090e3588614810b02141214973892e066a2ddc6b10b75166608f80010b321732453c8a7054525c62b3896f90560aa24b6c9290acd1b563cf86d492d71be40d7871088df11c4237886e8bbf01842d8869d0bbd25a60e584ba91d702dc47549678a8a159a342c6350c61187630e80608b6f1a142db4965835e1d8a1cbc38107b60e5c1d0496388d21e8a4b0c2a50bda07d24afc3eb125518062a2860092bb0d1c1a2807092b706d40d3874a92b309e441848a184e62282481c04b120523ae30082a28dab1b5403846018c0223ac2b3495783a212d24aac04f041d254e13d82a692a315142c145938d3a164c00046338d3218ca325c64b0cce1aac2a28562913303ac0b3840f0ca7120c44c8652840b14ec16882050a81253e33b86a0929b0a8c4a5c83707fd18ee2a5844d0acd0e8e31d83a2928f02cc4a34949835e13340fd4947821e17fc151414d859e0b34124814c928b0b240ff82aa928724f446e85669283146c28f856b0ce2128249fc4910926202249ec44507fd24ee16e832505020d5c40ec81d0bf524e628c83fe926f09e4150493581ce039440a4933835e09e4152493183b20b3a497c2e3055124b615288a78a420ffa2f6c8a70bd924ae2b5892991ba0ffa45ac1d903f121b60f4886c8bf703ac15c426d84da17ec0304671916a19c22e5c4eb0ac9171634d85c48b5316a42e545b38b660182493c27b035e0b9414f85ff021d200e24684be8b5716ac0758802924b189c30689108b4b16942f649238a4a24862c485408bd71a6c2f5491f86460b3231cc639074520e60b2835a8c8b20e4322447b88f6042248ec1730211246e24684ef09412466252851d0801245e05984008227044c104424583d20b2a0d4c1a903f5088e12281970445172633385c8922b0e4425b4819903217122d1c6010c06168c2d286a70ce215ac28b84a0922709ec418491183c60ada487c4c5091a127a486c82106b1242e2a28469088a160c46585669213128428b8564920f146c43c490582e621a42b2490188ae2402327c0b3055118f6358864e8b2b0614139836e80fb01f40fa823f00c216c42ca863d07c118762db86850c39240e0e8820c92030fc420548ff83a20e5425b48fd865a0d6247dc82b11e11abe35786b10bf923e624a84b28c6b165431a83a291ef11a42c248f584f60a82479c48d094123c62a2856491df09ec15388ed90561592475c69b0d4d23a61f5840e91cf123426048e58aa20bb2471c51b0b05238640882a091bf1df40d787f491bb1a9c323c69b0c8d236e19b82b891b3146c2b348d7871a12ca201c3ed087a100a31bc4970969176e31b83a28b4f169c2ed48d58c0e0a9a469c4690b0523463118551119f11a42d586af0b0523360f583490591232e42986a09193083c0ca8210918f0d0c16648c5906e1002461c88b06c100fe01f83988baf1a942eb48c186c2222c15448bf8a8a13dc2b248bd88a222ee2a585669173149c25a48b788321c32451c22f1146159245ac68f0d5122ce1c684b6915322a433848b18ce21a3c32448ab83d622ac1a288af8a560b42456c1e9052a0b22121c243029b053403848ab868a0b22454c2a7114f169430148a5884a1fc22eec5a90bb9228e35485f78d1e17da450c26f00e119b6352866c913f1094378489d861e1fe244dc4250fe922662d18660912f113409b48958a8a1602449c4250e99224621287648beb1a942fa488f884a1df2446c4250f71219e43386449117200431245f18d3e17c23e1c7c3002922263898887883e1c3a442c42508421fc2441c70d08321c4a440c6e70faa01c243fc42508361faa43ec3eb080119be34d866e8f371e6c36a801490f71db43bf85890ef921e642d835890ef20f41ae45bf8c621a742df48758afe21ce429865c90e314d425b46098212182435885c090df01841d185b30d3e18da436c2cb059e054407b486b8a560aaa202c533080a12da434c82106c1199633386648d47120c35188678d4a197a432c32d06b5218e40f868890c318a442fc5a50d1a143a42ec8530d0d216e2c0883d907a1aba33dc69b0cf518462d4861090b3134425a4857888e05b42414855872a12e2429c6b10d5d2146173835e909f19ec34d86b4909b0a2c166484b88d2120a424c16506c1211e231857e908b1ad4306c69b0c19210e20788418d6a20fe34d8652907b1ac431146078b52181a41dc10b0bff17fc41cc6a50b851a4e29185670d261ac435048379052181241ac4510acd16ee34985228b5b067425a404780c2011c2d8869d0b59168603085a10b7520ce22684829063069c150482f836a0a82416c381080120ae40386a69053169c325482784f60a8a412c3eb07fd208e1ad88218c4a207e35286a28cef1ac433b481d8c46206e358860890331a6c3134817826e04d402a811b0232205600080610b2e1a7c2d9459b800216662cd859890271284408c603101f1a3c338480d84f20a8a316c5a90c59202e3528644901300041d185990d3218e2403c5a30c0120162a585649007182415c48018d4a17fa2fdc5b10d3a17ea1d9c3b3002910460758410890f0794260444b87ba112c24344658876119424147ff84c20d623fec2d50ef91fee16a82dd0df9) (ReplayFast.packedGroup 6 0x195c47480e1059a0b3c12481ed001e001c0ca82ab0636036a019c0330e2a173c3d4447b81d60fac2fe86050c7a1724414897908f60ffa477c0ad0f870c3439945cf8b9e0cdc49d45cf866e076e2a887c2806700cc0ed87970f4e1e8438082df062623bc3aa82790166069c15286050b92169c332898f0f3a1b4c19f833d062a1c7c2e78991883e1e8a3cdc0090f35173e16f81df02ce111c2db8109090604d42e780e508ce04824c7c3130eaa069c13c82df01660a942fe881b05be17ea0edc03303b60cdc3dc871305be1fac187877d131b02cc4224981801226024c3c3130ec90a7e233846d10dd077e0228171021d076e01981df03b60cdc14f41f7808607da14fc29f130d10be12d8053045d0a7e16f8281085e0c4c3af81a7053e262e30585fa853f200414f831501561caa217c2df050210bc2d5493b85be24ea4c3c7b301660b7c422c0eb0db9076e4228987061e1ddc1878751062a076a4c4c013002200243414987908a1ecc3ab876d0636076a47ec2810aa217ec432c60d0d6a234a422c3190fa30c4c3b647c3908a16020efc703061e1bf416b83370dfa0c4c37d828110621f0c2fe405f81a2030434a4033903a017c13c80330fda1c543d480b3064a10bc413403384f2207401987a10e02077c3aa85ab04b21666400862511f9077e13c831d0b561c7c40081650c4a2192019c279103a0c940ef87d10b3216ac37287c10fa61d7c46d81a70c460a7c40d824310a602ac05780328fa31bec46d87cd8c4a200441841df84f220740ef831d0b321f342d5c0b305451666192842f8b5617f20efc32504f21c3418e86f7016e0a8c400862504ce0d6202fc81d03be1ea43bf85990ece1f4438a4033909a0394217805f0065166619282810e2a207418b87ad0e65077e0ef831d0b3120e61ee886e8f9b0c9439588390aa2216a2ccc59903bf077c3e6897d86361daa3e6c7cd06361bf23e6c3250502207418d87cd0ea124fe2a888d292770a042fd48db84b20d6240bc8530b011f3612c87cc83bf0ab40ef4033866e0a0416f8033109916662cc871506321bf22ccc5990f520c643b547c98cca258c241479b802600443cd45998b321c6c18c87328e4b004c0088680806700cc15b46a580261a920efc1df0e6e1cec39c87170e9e1c943dfc30f0e791c9637c8599850220743df41df8e4a077c3b287670ea21bec3a9897d05be1c640568755064a20e420f86270ec21714075891c83bf1c940ef87690f261e5437f871d13060b9c12c816506c218ac332841f11b5077e0ef87150e021bf449f881d0f91077e392859903b6205a019c1df0065076e49d81da930b1c84383c44707d6261a0edc8ef05020b7c39986f30f9e1f8c056841f0fe6111c0b380eb021217042e187071036175c19981db057524ee4c2841f07d624ec223898788d222624c2c71b061e1c8249dc7b50f0f0c3c3bc459984b216643d3873102ca24ea2ccc259083e166438f872d02e624ea2ccc25905be02b40b28786885f0a042a888e505de160c10a842f0b31260e18787829303004c008869492ff16242c387b492fb0c3c3ab493f861e1c0a40bc7b90ff20c3c3be4707850217042e1881b0bae0adc38381db826e076c0298816926b084c40a403383b600ca492c4ef0f6e0c3c3bd48ef8f2e1ea4187876a91b71e3c223884a903b0b6c16e86f88fa3096414083250f9b20741ac47c984b20a0419287c7924a0d623e1c81b12211efe19287ad903a20e23c3c3610c4e17143b8c0eb02111d6610a88e48e83206408747258f421ddc38687470fda1e34395875f0e4a0c3c3d9472582ca096449d47078502077c15b46ed8f8a1f5c37488148dcf095c272886e8dbb09e435882a31002182a364c27d04fe166a361c4eb0e9514de29b840a8d6309e415c46a580221a6a34fc46912a1016e1bc840a804f009c02d407d828201f234ec54b11dd00fe1ea803e802b1bac00a46998dea1a6234bc6bf0d2d1a5637886948d1f1b44347468d8db21a32341c6cd0d051a6e37387c28d031b0c34046678dda199a32dc6c70cb518be364862e876b1b8c1da439987aa0e62310c6e30c410ed636e83b48027004c1da400980120ed2008c011076900563e380148d331f4400a46978e0e005234ac7cd00291a3e3c380148d1b1eb400a46838ee20052340c7250029199e3e480148cb71d0400a462f8eb20052310c7bf00290ec61d8801486fb0df400a43a7874e00521bcc37900290dfe1bf80148b3f18842cf45d38c42174a030c65b00c1000632d80008ba3196c2e845e78d32179a2edc69f0bb5165e34f85968b631a742d845ef8c5e17ba2fcc62f0bf1148e34d85228b731a942dc46178d4a185a04bc667012d195e33386568b6b1a3c2da467d8d1e1a322dec68f0cf9136635884d88a471a5c29145b98d2a148a26cc68109b116d634184d8812f16f404b40618b7201822d8c5b100c116762da806080031674000459f8b3e000203ec3cd00f900ce019893486f70ddc49f404790fa21fa018c031008d00fe1bd803e919b0a4c466484d8502236a0f3c03503cd03be01980ee87130dc41c4438786e20e1a1f0c3cd07c1141629d884c87d30f4c1f440f7807603da07cc03b01f107b601e81ec83df00f40f743f786fa0fda1ecc3d90a09141e1ec850688ef0f5c23b447587ae11d21ccc37b073125ee49c856692f3)) (q (ReplayFast.packedGroup 6 0x1c3d380590e261fac3be80b305ca0efc1cb87b8877f0efc38987eb094612943f885510efa09ec05982e506260c5415187650e6217f442985150fea10a43f0857d0aae15644c083e3108e1222214c7e10fbe1bbc3e584e109fa13e400e8429130114561518603101e069c266891a894b09744c344a38fd61c4c3be827b01660b9425143bf8efa09ec38987eb01660b941df87b90b161fc4251c31505461cc4302844710522092247c3db09091196271848f0941118e1f6843707fd10be19d8582877f0b941cbc2671305016602c830f0f7108ae42e850e80fb0c8c1af40598f4e154c38940078066001c3d0870d0f1a01f43bb827b00b208ac3d989190eee0c4c3af81a7098a0b9426787e909de0a84301880f11e508ae3d0822b0e190c7e19488da845f0024352422b8eee0b9449d405985ca16242c387b300b21f9a03ec7a10e1a01f418c875f0a76150426287d30f820c3c18d825d0f661cac173816506c21894313862b0bea19b42e285eb0cca26ec02184cf083e1fa43f3848d09de06ac232844b0456128c10b8685070d01f62c485870f66264c3f3405982e60ca413389c106bd001e01980070fa1015625286750ce6181c41482a50a42245a00ec1a705ca193c30185f70c0a10bc117822b00ae015402c4007800e01f405982e5106e0c7c20682a90c0a20a400e825d0eae107c18a8462803b001c17280b3072e01f441b831f081a0aa4301867d101e169430285fd003a13141df87a512361d521dfc4c510520efc18a841f08c6143c277872f0a2a1fba231c7190a2a1d821dfc4630f6d0c7e1cb8837099e0072071c32312d500761728947034e007432786050c0620a4407867d01c6069c18a89190e3a1e4426684ef094214744cc8215883e1e3a071c25d0f6e133404bc4ef0a1d007600e89130af900764a3825d034e0b9427084fd09f2193c30286030bee08bc115801d062a24643c286cf0f121c744da842f00ae0154214878100b302cc13d82150426085c31c83a30b3616841f7811b01c6025a00ec947034e0b9432786051052172424c80b305320c7c095841f0f6a0fac0ef891700b200741df83890c6616ba4a3c753123314ec2a049138a4a1502487c41f0f69118e42981af04f61ebc3d586d7098a02cc17289611292010c022848d03c2077425084e109da138c2be854312d6144c2bf85bb06760f6c231829f07de1224376483785ca0c7418987970e4209ec2d586051052107c28a87b48e4b209c40086250b5b0ca41ad451587d6266223ec0090e4910360d3896480fb02cc172826708fa1314267840d02e605942d686d30f4a1c7c0d7831d0eaa193c2778603100216942fb880f0cfa1894117890f0a2a0d641df807c88fb099c05982e508fa20dc206c40d0f4a06bc460447d84ce0e5c05982e508fa20de0b989910b5b099c05982e51305016648b801d077e016223ec40d135213fc2be88c10a5a16b2206c8c3104d0e5e2c489b30f2e16241cb825d0eae09ec1f58836872f09ec2a8897f0b121ebc3d586d701660b941cb84c5099e1edc0d782a512c217f4302860310a61724414880f03be24641c1848d03c212842bf84e3053d0e5e13d897f0b120b941f5846908fa20dc3ab8913128e17f430280410c7a20a4332840d122e0e5c242483792fe1624172831d0e4216ac41b899888fb25fc2a8858905ca059c390831d0eae244c301867d0bfa214c265851308fa15fa4d9c58701660b9413389830f4605cc4d483eb1365271631189c390a616124d9c173063a26ca4d4c755132f069c460498f865e0cc42ce4983932e209a492c48d1163132425047d1935200cc003898f130614ec4e1876d0fa21d442a083150e36107c1f584c50ef2133c49288b10ef5270e4c78983000e0c3c18d872106321d5c29d8541083e0fac26287b5099e24943db88b1891a06ac4cc88b10941260e4c18768931f001c4c7876b13861894405841f0f460fac18d89990e3d270e173826706360d840b2871e931313f427c89889327264c4e0c62310a626fe2a8832911a5264e1738267132526263ba8988937b06ac25049bb851607ec0fc819d03b20aac167809f01c2042a4dcc09901ed26de0b981650e5926d63c580130012004434749a98b0e1624019800713521e5c3b587a304ce0b9c0b9896306360d8438f862b088e199424149b386c21c7c31289b1901626624d7c3eb123a103c4d6c63d0b8126ae0ca81ec935316240198007131e1e0c43d855112fe16241f584691356234c191850501c2103c4d48650935725fc1f585890d6626a64058999134f0c6c3904999815a111c1ff498f8aa6001a4b5c5510b01154e13383bb8aa20ca42c0883d05ce0d62003c7010dfe001c4c789a50e2225ac1f5827b0e121af438284cd13321c0c18986fb04ba13bc24684a10cd619d433685bb0bf2181c34485530aaa08bc11582a70a2a0eec10a80a9017220224ccc2e104ce26624d2c53b1347133c2a049a18afe2104206499f854e02dc4cec3150ded266e21b84430745266647a8997900218944c9c32906b121e62a8832910f1263e2c4870305c224ee2a8832904ce21e2003c6ff0dfa001c29d8541098a133c388893b091a263c4c984a1132b19b4344850e9277097449d4993835624ea4c7c4ef12770c6437d40078dfe0a2c29d87010b12161c381870f0aa20ca423485830d72) (q (ReplayFast.packedGroup 6 0x1acc35c862d0b72195c332827711d225e424280e10f02142c03e82cc943b05cc36987990f3a176c51384850cd218b450e85b3145309ac1b04a278da61e643ce8a1f1072188c50e4a2590a60162331c5990a7e107c4de87970a7a1e8c502866302e6281a498c86707f9198e33183df07ba109420c87010f42287c311865d143a120c21b83eb0da61e643ce8a230d721adc35a86570b7a25e4474878101c203a4437854d0922148c26082771261288e47b8059066215344374a1f88321e84212870107ba0f7c36987990f3a18f442988e901d223dc02c832f1433153450c4663890a19a4331867d0b52197442986770b0a144c191832d049a099c13087810e761d5450f8041084a106438087a1021a043c07080b30a0a1daa510c54f00b1287e107821103b2072c47387a4943b0cbc12b835e943716042c2854d053d28662a7886e90730f7c41c4a178f7e15fa50ac0eb142717ec290840e942321cc02c4925835e2492507c9650c4618f442989e7881e1464469459993ce166439d8a0b89aa15024fec27913f9279e4de8797083e1e8c29d878112c60cb447b86b90cae1094380841912f21e822ccc41f0f4626f43cb826713ce1e0416d84190f42282c3b58279141e1c7c18e87550b3220c2507c16d016e0d84506c88b0545282e20c87a1137a1e5c4f3878105b6099c20f87a306361c7c0b683610c4a202c3d183eb1332281a4f3c53b13ce13142a049e793ce281a504c80b07fd279e4de879705ce107c3d1817313ce14ec13383610c4a200450489a30f492826277875506320c743b5871f035e02ac15449e793ce281e212870093cf26f43cb8267083e1e8c0b982e713ce143a428c17310a126f62128701062a1c7c187876b01560c4c3aa89ff098a1354267873b0f4a256c17284ef091a0aa440889bc940b107c4b14a03899e1e92500c51900b1037e337868b0a19037606e800501bd27fe2c489190f020c3c3b58279083e1e8c212870105b210643d089fd816611ec2d549fb8f4227e620e870093ef202c32849f584f2078c16b896093e720a430749f181661b7202ac0b300a91f1e133832d0f8d27be26784b2935b103c4d6810893db059c08449eb865a1e024f4c22b00b1279e4f1836093cb1e042a5879486570cac0b0835a93c719f43144929815a114449488bc8e8302bc460836100321d02462c1b90549006e00c801b118927862fd89d193a225e24efc0e10211231e14988c680ab0b940d780550a3e1474462c8c5054901560d7805493bb111c0b3884b088e02b44ee49db888e02b44ed882493bb197c405882493b719342d4877182ce1dc24ecc51b0b01275e14a829706f10a0e14182850b2d194e329897890d321a42b649d5861a1c7a42ec57f10ba14324e9c4eb10c723c442fc85f0d5120ae40786a90ac919162b288630a19174e2b2882b054110a6214882b1175135e27b89bc87471914085411f85da0bbc26b811f0ba60e8a4e8c6570c1d273e43a8480939b11144e5c56313931a8435386ab0c7a191c3328910938f1d84188872c93770a2c155484984ce21224dac11902ae04d2488c44507d611a449e840f01fa120a47ec33711f9076e140833703b624424d9c8690acd26a6133890493271a9c32383fc864f1f5c4c942b984ce143a0a3c3ef080104fe09f8147090504f6193835b027a0bba073c28101ce0ae24d3c1d9059513a6274875484a7094c197835893271ba43e2886e84cb09940b7836082bf057c073810c931b1cb406080d10029260e22784f10ac52076148868e8b3f20741c441a9879a1432021c043035113b60b7859c866b07ec0c781f885730cd415c44e389da138c24e83a30b3e0fbc051840092cb05cc1ad422f8faa08ba12dc25b03f525260228163021d24ee07082cc92370cfc19e85b292271b2431c48ef82da0d6a46dc4370905211e18789a6907b0c6418d871886ff0df41bf8538906f0f341e88484903b010c01081fa8fa30f742218480877b0ffc1de840086e30dd41b884008f5b02cc41345b18b6216cc318859707de0ffc20083bd0711154e1e8857e885f1544236842e8067154419c8580800f001c39d87470e9e1d3401987d10e720c9440e82810df220dc3d68552906f1ce4192881d0df2263439b47d18e7600cc39c873d061e0cdc3a386f90e6e1f0e16c898c8f7f148c35a46a590a617da342c0b30e4900ce39d80330e6e1be43df831b0e2e05940198737065217dc35d862d06ba098418c87348aa70c6c38b40338e8e1be401985530e7917de194896a8b9315442dd455381660b8c41385fd10a6107c4df8748806716241898735123209ec01942898aa22682019c0b3099e107c4ad8749054e0fac302882913320c5438b40078066001c14487f8894b05cc19483bf937e0eee41e835a85131e543d48715077e0a242a987ba85131fb41dd871511de14ec2a08289099e1fda144c4a50946154426287e30f9e1bcc24683eb08d217242bf86430cd61acc200846308ca16e41c18385050e0a2440443bb87760974133876706161eea1ddc7150bee0eec3dd45f78e2a16343f983eb0b92190c2fac9990f851726234863d10a623a449f80e10b5f0c8c282451585160d9c16544a583560c2c3b343bf8f521fb43bf871508520efc251c41f0fe510a613d82e50b550f8e1f585b8877f17f442983978aa20166234857e800f) (ReplayFast.packedGroup 6 0x2756275894f929e279a427c84f13cd26f63b682d90e051b9e07a82cc8ad309ac09a8569023a1b9a4c8c7fb0ed125ee130875292eb207c45e496389aa0144108493789aa24c6027821086a7136441c423982ea0d4c176819104722052479c303061e1e9c19487b891db053c07b48af8a8a23c443186a106a2205a417c82f0e7a0b8c37c482f85c20b9438147c98c0a201c41486a712f51f1e22888248107082c041820c8f3302dc055870c8e7705b42348545089a1a8a369c2e306b511f6394847c8c9724c4240461984ce0b841ac42c9915e0b22274c5190afd138e22389790e39135e3f084f909fa26020f9c1f30575127649c85628893127427183ed08010b46139826f12ba01c407982d0888318e41d1c4410f8d0ae611d84c0814b029415140ff80fa1e9a057c07900ee121203ec2b90f02281c03e82d90ed60b7407f879680fb0ae43c0807d0f5215140578797065a205c15c8781015e1e5c1968a070c4625944c840af815e1dac07fc07d0f52151450f88f10d42214c502857e815f0ae43c080af0082135c39d8a0700fa1ea413c83a304e21d5427984e911e21a84356881b0c0e0a8c15080ff033a0aec0ec820c874711241d18754889302bc02084d70e7613a410781d9089113a615c878104f201f43d4854509ae1cec26889bd0f4a23b4417444985721e0413c80af0082135c39d8a070422067449b85fd103618621d1c2b90f0209e40578041140e0c4438f80ab054617f4301881b101e25d426b873b041e28ac10484c5137a1e940ce88f282bf063c15040fd82e60d82057c2b90f0201f43d480af0f2e0e8c196864b06b102be057841f0f4601f43d48545140e0ae43c086d30f321e744b180eb14260cfc19e8a250b821974350810d1066159c0b8871f0872112418884e910dd02be05787a300fa1ea42a285650d5a16a450382b90f0203ac20a810b13aa1e82057c07d0f5215142b286ad0b52281c15c878102be01f43d485450aca1ab430386a110360ae43c08a070da61e643ce89f10f9205c40b3871f061a0c443b5875504f20a8c15080af01fa0684358833d14991f2623c87c90d5527c603e87a90a8a1594354867d0d5a16a41d18a0705721e0452b847f0a21275605989f10ed508ae263822a92fb13ac4784895888a252a1d1c97d140e0ae43c080eb112a1e5c41d876b13e20e8c4f8807d0f52209422889d493e327cc503483b81d609e4059883b0b5522564be8a0705721e0407582610eaa22544f8876b062e1c7c0b28a3094bf20fc52ec6b500b1296e13586e789e21b9a238c47112a107ce0f9810a93e702b44ea44d789ae1e5c50382b90f020b7c03e87a903c6107c20c87a30f420fac07589f30ed62974321863d14b529764cc89d494b7258c20749f381d609e451c89f3057529660b984450905284e03e87a90a8a0ae43c08a0701d61e8c4b188d30d761ae43088657142521ce2c188730905295e075810c8147028c058859694ab10f4437422b84561602528c545139d289e2a289a0937b01f43d484d1137927ee4fd8580940707640ce820a93d711142b34895857227aa3e3c5490acd0f062b38565078210e431c464b8c46214c44a44d785721e0416dc32d05b61f1c13389068573289c325876b1232131403e87a914a21cec501841f0832133c3d187a10f4a11142468671013e2094324880f0cfa135c15c879694a71a9c32388249407289c48c807d0f5213ac5014a51944e293e26a8918925f24bc15080af0d9129362d9859d0b2e292e36480a10545192e325897c949314ec523c4d10a81192e32587a5144e2692325c07d0f5213ac212841f0e021e8c51c84450c95252e059894b0d5a1a9c3038647114d252e05988d90ace16ac28c894a948b19bc35388f0944f289c4c84a43865e0cc44374a2788f201f451385908a8f13942a34a4184ae1b9c43785478a8e1592513c479084a1c0403e87a912c615142bf86b30d72207c3328a27106613cc38f83110ea928fe1c684ba947b15142bf4a37946e23c24bbc2a912ee0a8a51dc469146f28dc350494387d611144a14a3987d602cc49e46a38d46159a51bc8530afd28d62a289cc9467214c4a84a3186b620640864a2f804600a41064a2d8082083a515c4d10396082a513c07d11e21ea2419c1671065287e03e87a909e60c2c3aa4a1d898e1282506c8170d41139e27388f09413282432f49fb89d627e646588f0929f253c4784803898e200a4f3c4c711cd26f627587a483f317bc4d381f88ce326ec0ce84a10ce215b246dc44d12cd135e03e87a909ae12843aa81af06161daa304c6090d61219e5068964908720fc35a85848c1f183c30686570d6a279a03ec07d137a1e5c20f87a3084a106438089630f4205cc17183eb0ed60c6c38f84471332198e43384828b330b2c167832301c2210c2c2407d937a1e5c20f87a30cc6166446d807d066211b40b089f9090a142c50f862306bd27e64e1865c91b7107c4b1841f0f460f744de879711b61f4424287a102e627e246dc8db12fb10643d048db8cbe202c20f87a307d60ef42128701133202cc4be871e8b33107c4de87970f46119c2cc89fb11b619724fdc485090205cc21b89fa91b7153c512459988ce287c32e842508321c043d0817311b501f6331841f137a1e5c2cc853d0f46109420c870112c61e840b983eb143a153424880590d76)))) (q (q (ReplayFast.packedGroup 6 0x25fc3f9497b87d625ec3c782dd0f6a0c3417b8a1f0e5925ee22285451392159a383c2dd12f5041e157806b033a106420f81070e0e293c4e5807d13e22792502c56913fd27c618689f313e227fe3c682d90eed27ce3bc82d90f1d27c622289f10ed202cc3e4895293cb272c03e89e50f061ed43d989f1866e242a4f2c35105ba1e34485878e93970bec18086ce807300e401e820e8e0f135448c8706930b181c4a9486585c61eca383c107083e1064157806b0e0e1e343c7871d088a0fac0568985039e071c3c888650ea5261620f878f020e10643c682af07d6266432386a70c9a181c056844500d606743b488d9054d1c1e083841f08320abc03582d9130a1ddc3bc87070e35261620f8419039e071c4c287e70e5a1fbc3b0854507d602b422884f7125526164d883eb130926c6395899b8a8a062e234818a930b11144c2872f0e32151427b89ca930b266432189758a8a0812432c4f70a8a24aa083c41f08320abc432897505ba041c3da89850f650afe4d88650820f25d443282af0832107c1268a0b0a7617d418782d909aa107c20c87770ef21c6c1f580eb08d20bf40568167081e01f432c8337050216a430882bf020e0764516497590ca0abc20c841f141614ec3c6878f13ba1c72432c2af0832107c505853b0bea0c54349c31b0d9d17d63f687f30f2a0fac23482dd05b225e43dd877f0ca2202c2fa42af855e22da29ec4eb13190abe157806b10ca1bfc4ba853d0e29129e17d807c87f7158c353866f094e0fec349498d891a28724bac5890e061fec13081c70df521964ba88650e2125d603584190e1a0abc0e5853d0df61c542c482610e05219629d84190e1a0abc03588650e2a16242c387030e1e0d4413083eb08d2210c37d840f039206f40708697052e213e16781d9109e23da432c4190e1a14f620f85690e1d0abe26a891909aa1bfc20c870d083e1c3c2b487150a7a01ac157855100fa0bf438183030ff516be5048482855f11a41f5819d040a17f446986b30d72195c47482af0b72123438881cf0dfa1fec4cf87028a7b0d4419b870305fa27fa102c4690c7a214c47482b311a501ae12684d5126e082c10881d900d61c2c29e839b0832107c386870f0b5e1c0c10286ff0a82149c25b871113ce280433d82b30d1f1ad447b45af86a2098448586fb0e2a150429d83190ff61bfa29ec06b0832107c386870f0a7a162438a85698a8a11a422280590d661ae440f86650ac61424240453d80d6107c387853d09aa0934108839b0416076438183510e06098437d889911ee1adc2de89e70e2213fc25d435589d615144f941998fce1fb43958469089a21ca09dc98d137501ae035841909aa0934108804b04160764432854111320e6c20f813b03320aac18c8303063601f406d855101320d543d9897f108e11a43478167088e1e0c2d7887286ab0d441aa82610ebe1d8438c850b88d2111c439413b89aa01ac432824d126e082c1088541083e0e6c44c8419009600f40ec86cf132207a40f580710ad204ec07a8297059a0c8c1a5807d0aa21efc3b786cb0ee61ddc3bc876d08d2234c1aa826b04ae1ae435b88730b4219942de899b090a124428584c08f7f1544171827b0f6625fc1f588f70f7e1acc25b848b0b7122664f285408f7f0b8c13d87b30f6e0fac24687bf0b012196035841909aa0934108804b0416076449b8921113228c42a082f70b1a0e6c03e819905560c2c186836701b6003c04c850510ca151407589f10d1e182c3f389751319219650384f30ea51a3e075833710ca27c20ccc1d90a6a0a2c0cc8291096e00543338a050d1d226626a89210832299c2a0858d0fe611a444c819905221a6244cc7ed07d616343f982ab061a0d9c39980db088e026444c85050f2928c626a8a310a81081601e81eb12ba01c41b7814b0409299e01e87e50efe0b643ca81e903d61a64124c297049128c62c6841909aa0934108804b041624dc2a28a67146214d41cd84b714d6299414b8a6894d71ddc3bc877b139b13ac4e64a678a8a10640f48a669463163420c804b14621a0c534c69b14c60052518c5450b1a10645188a6794ca1ddc3bc844508d2273428489ce94cb0b643c68a630f1d27ce4f9856294c71514530ca3914af28943214a358eea0b643c54a318b1a00f40f582490fb21dd42a280590d66202c20c8a390fa909264ae8248943f24a403e49e5883e16424c8c77505c61ec2367c67f137a1e0a33fc2e3132115a634182e30d190926373807080d714ec29584d5049a0844020820b03b201ac1aa82e305ba2644155809f0a761e1436787890a4e1354130875305fe0c6418b807d13ca1e5438e85f70d761acc35b85a90bba207c2de810713ce03a43c88569116611443c6418b889a059c351406b8a76093426a820b03b20844035878301d6107c29387b514021edc1cd84b680d714ec295852709aa0934108804b0416076449b839b0832107c29e84b700d6062c3b487890d9e1e143c787910f1a02cc2348a0113ce040c07486790cfe19ec40586650d6a118c2c2848500b208f42a6883883170b6450f8a050ef501ae155830d01b6003c0f7806b0492062c1b74a1f8fde1de44f3830f061619e43f98761103e22fa509c4471131281e3c78795146a1e32502c0eb140311a44f3867f0cf6195c35a8a01081d27ce350867713cd27c61408337057d) (ReplayFast.packedGroup 6 0x184a102c3eb04f211a41028059134217f434386b30b7212f428784e1096a06744cf45bf88d215142798a36853b066437e85bf0a761bfc3fd89bd0c6a22dc13c83eb040a17f432186a10c3e1c5414e844713390a761ff829d133d18d62a285510e2a184e17e807c8b7f11a424c81990dfa1c1438484190e1a0fac30985fd0c861974350861f0e2a1f4407785510a9a153c03e86350c6204fc1ff83fd01720e2209fc44706121bda077c4d50332248438187fb08d2106438686fd0fa20fac24c87050d7a1c2402c86b30d721ad432b88e901de111c21b86f7027e21f414d8021054e09ec184807c85370e2431886350922148c13f827d0b2504fe05c80a905360dec2dc40ef87fe0ff409f80b901520e242df80ee8c3f15144f5461388321c3426a835108d218f4429861311d21bfc070861f0e2a254419182cd115a0a5c34b461f89aa248438189bf00fa23dc149891e8c2706643fd89bd09aa1064490870d12ea1c521a8c04b03a20842159c3c307d106660cc806b05661c5420f83510e1d16be0b684470b5d0d46187870306360d440b686f685670664159888684571514275822a86cf073c45942b3833222dc23481c7107e23a4070890b06460acc28286fe838f151452e41bd8a9601f20ccc4d5038e107c29d8419037a066444c87b30f6a11a44238303088e059c03e82e9890615445084199853207c40de81c7055a0ba430984d5083e246429d84190516248418682f706ce01f4166855101c2129c30f87ed0fa61b94395819908d2113419c833b139e0f7c2db461f85ee01f42a8846911d221042bf44a78fce272439682af87d608520e3c1c7055e107c3c781070cfd0abe0e385450ac206f403582af094e0bdc03e8337083e106418681998e561f9c0b38198894f158426a87b31132149c253819d039e17443db44a791661edc251c4c713a50abe0e38545037a0abc1f584a3042a1c82251c30100fa0c5c19b896b0c3e1d5a157c41f0a8a041c1f58215094d071e0de81c7055e0c3c20c87b2855f10643f641c7837a0abc0e387bb094611a44bc82f7107e01f435a8467866e24fa0e3c1bd055e107c0e3830f0f69071e07583eb08d2103c328880b038d0abe3ca82af0832107c3c6878f02ce119a0dec06b05ba06f4338853b0cff10643c646718832107c3f381730ce20d443f6467189aa150420f834f0ac216422fac27504210856056845112d906f61a7806b09aa06f410a8899083e0c0c18d807d136e14562a88329093b216c1ae421585ba14ec10a41bd82e60d3c03584d5037a14ec44c8351860601f44df832910ed06f623481bd02e60b741a8879488cf11a41a8c101088e0abe18d871c838f0fac4cc8846820f11a4081c3eb020e04140818351127906f60b98107888a0406241865d0cbe18f440588e902022092035c1bd0bea107c29d828b00d6071c0e78419020e119c24e82af0a2a16442b4897f04c21d822b4c3eb08d2210c0ec85988a2b1ecc130875e893b0a2c29d834f0b1214544e487f703b2210a233c1070bea06f420f853b00d6071c0e78419033a119c28a81d9093a1fbc2b487e8893b107c29d828b0832127442187e6893b12742228451094f0c34396449d898e123427584a70939119e15784eb091a131c29e86730cde20a435384670f661ed41f58445127a129e04f867088cf13ac130856d0ec211143af42af8f6e09843b141bd8bea041c157806b049a06f40128467094d1276275853d0ce619bc41486a70939129e2b0853b09aa2262233c1bd049a00941718419033a16342a284a708ce02cc2e887e903961d7c02c861f89e627e22e8c4eb148a14f2233c4a70a8a06742338953091f28942fe4467833a123c253853b08320ab403e8293059a038423382fb0cfe1caa233c54502ce11342b386a10d5a214c30385dd0b0215fc1538135047a0524233827f02420d042e8861e894f151420c819d0fce02cc253869d00fa0bec396870788a2294c2b344a789e613ac3b081cb0fdd123e2a283230686160403e89850d750096171853b083225ec05984d50072067425387bb12fe11a41f58399004a083c46481d90e0e1a34427832311ee1acc35c880b0cae199443e88e90702040c24783a0909f0a5c23480b30a760b3407088e90cb220fc30386b500b2146c153484393ce280433d80e10d6a0b3419188f68e0f06740e881c90f6e1c1c3ab4025804a07fc2cc8295052e1a32253c41912f616242c684a713911f2614b8698894f02cc26a8039033a1f242538323068601f413d896b11aa1aea3e4c4d5052a0a5c149869900fa0e64016804b03a207242a883a108d21fdc3b383db098e13bc42e44a78a76129c166470793ce13bc33c866d1319129e070846907d623a4328883f10161ad44cc80590e66154425346938f920a9a33fc46914720d464fb88e8837b14ec20c87770cfe1dfc43d858706a209843bc8751039607240de846907d61dec3418843081e0a5c070884e8cff14ec2b084d50cfe0d3c44c467f88321ddc3b6858d0ad21de22fac2af0bea041c367858d13e619fc349887b08322812349c2af0bea041c367858d0b120b643ca841914c917d6157806b038e1c1c2fa8107055e1a4c20c897b8f6616243f64693883e10643d987e7061a26c22fac06b038e041c157841f12f61c1c1fc89c90bea0fac2c4878308d21a4c50987209393)) (q (ReplayFast.packedGroup 6 0xb8c3dc84690d9e1974335864b0eca0c44189873110661fe2367c8530afe28f42a887f905fa1e9a361c1030ef91a4e26989028caf134c259425189de0944287451d871a134c47c448b85ca1df2224c48b0a3a20b425b4349834a112206fc4ef01be192a09fc29303d60d2416541038c6a14ec32b81030e6e0b9c20c8777020e0fac43d8919099e1dec246856904ee0a4c03e8551027d040e17280fb105e14ec349874b099e248420c84690e9e040c3a3469385ca14ec349885308321d1c2b480590526154403e469389320b9407d882f0cd61a84325873506261d3c36188f08caf03ec012464b836a13bc4c6463581f6187e27180250b331df416c879289c7138c3b482df0e6d138e16c82e50e71136e19b84bd8a8a1594255c8cb12d5129e27588ae891f0ca41fec30300f9062e007818a86970fcc20542bf839a26ec011821085371ec438582dd0f1505461678151059509d64c8870a837b0c040de424589de06d4454898c840f0a5c07b40ef91fe0e54077849508c2116400441bd837a1592102c03b007a0b3a060c29101820aaa041c20b010609d20ccc4eb105614f20c5c29510d9040614a824481df23fc0698533081502261f98099081501ae3bc82e30f6900960778199004a15142a8807d00d61dfc04482fd0d9d0226077806b0332135401285450efe107c3bc84690aa201f429d841912421ddc3b6817309b60402035c0250a8a03bc26a82e305b2022429d8419031601ac48784d5083e24843f9418b8f6624843f64089804a154403e854501de066436782fd0f2901ae07780250a8a154403e82e30a32066426a853b00d626443dd86d90a8211a40c5832306960d24038804f0d26022417186d9073223dc1d086b30702202c48b418b85260b3407088e90ca20c2440589990e4101ae149853b0686248416680e105f611a447482bf0e6500960778199094e0094367806b05b211a420c89ff020e02cc3ca805907d61acc35c880b0cae0ffc18a84e280d703bc0cc8025094e01ac20c877680d71da4234803994be25e2012c0ef094e06640c580390eda05cc366806b149e14ec20c8671004a135423483eb040a1dec1cc80590d761ae431686570cca23a424280e107b60a6c1008207073621c42cc429b85121db436683a113ae0b34191835c8513012c1c883a0840b066407784a70a7610640c583fd0ce100e6035819901de129c527818b0a761064338802509aa0b8c01c87bb051201f4149829b0ad2081214dc3eb08d20b8c36c839900b2166435981eb03fa08044058917070212dc25584ba8513106433883eb08d20b8c26a827b05361edc14480590d661adc40585b90cfa245c24584bd0702143c27084b2853709ec20c867107d6123c3218917070a0a6a247c48d0b750a6e17187af0dae1eac20c867107d602cc02c86b30d6a202c2dc8917077a118c246829a807310640838670804b123c03e81070526135401c89910a76187c1718025041624dc10881eb03d201c4025868d06961b9a30fc4690eda1dfc0b980590d72199424184db888e0c2438d448f820e136c3b689bf0d7618b424744db89aa14ec01c899108320b8c3dd8025041624dc10881eb03d201c4025839b0d1a1efc14b80f5123d123e194817306b9062e527853b094e03bc0cc806b09aa248431a818b091e187c08384d50a7624843fd84db0415187e26a804b06a208440ce84db088a159c353866f0c3e14f43bd461f84f6187a26dc0250efd123e26a853b124209c41b4848f04de09cc26a853b1242041c37a87e514ce092416582950d31123e29d841909aa000c02581070efe1d9c13d80b3091e0b2c0fe864b07320e4425d83a1096e136c1e18502891f217424782a690bb14d40ce81b5122a1fda427c4f311e1062e26a853b124210643f6818b00b21acc40f88f109e60c443af463580fa14ec14983430596076452784d51242106425380ef03320dac17d818b020e18d41a887fa90870f6c02083a083171fb40c5872a8ff7135429d89210efe299c349c025126d19fe04d88ec8ce321943bb464b8c961fb42a187e88c97192c2b487f68c9711e45308a6a8c6b210c3fb461f8166111434944a78c3e14ec20c84a68c3f03bc0cc841f13e5129e077819900d6135420f87790fce1bac3e287d90fae1ba417187b512421fcc30f87ef14920fac25382fb00fa18d43b082711456072c1a881eb03d224dc12480148c6b02cc4b6843d089e13cc478869d0d4e06cc323829b122d187e26a82e30f6a248425187f28a8713ac263822b0a1e0c8c34382cb0cee07644f342058ef60b8c3db40ef910e03bc38882050a76106438685430aa201f414985688a871c4429d84190e1a0ff624683eb00b215a41fac6b304ee16e2102c1990dfe1fec4de86fd04f203bc1028710853b151427584c713d1081620c870d091a0fac31a813f8b721acc02c40ef840a1bfc14e853b08321c3409f80590d761acc35c86071016207c332861f01de1c5209fc53b08321c3426a85430a8a15442a7871500fa2484381829307d611a438286bf0d7a1c241cc859903fa080412081e907ea12ac25d8381027e0ff4325864307be0f744298a23065e23da255c4ff095609d404483a087eb1c2c29c84b7096a0e2c1c884f90d2e0fd40084205853a066437e806b09aa1fec4de82710df616fc38a89210a4e106438682050aa2) (q (ReplayFast.packedGroup 6 0xebc23e858d0fb20d4e22687a6820b153440381270eea0d4c0d682e10996099c1a783a5075a0ebc23e834d0fca01e43de86df0796164443184e509e2108c385810501561894151881f0d9211022a6c1270eea0b8413383a5075a0ebc23e8627020a0d842a6870a86a7049c3ba82e104ce0e941d683af08fa219438583530c4e0d842a6c16d08ff108c3ec4353824e1dd4170834d0fca17ac403835311da0a840ec878b04ee14ec16583230c310d3603c85890f620e941d683af08fa049c3ba85870fb205b413382e106c218a433e862310a61ef436f84cb0a2623dc02c832f066215342a786ce824f01e41d683af074a11fc3d88267024e1f9418d8587060611f43ec879f02da1452093c4cb08fe1ec413383ad075e0e94093830105fe11f43ae84f310c20414385841d0faa114442f856c824f16dc3ee856108fe1ec403c81f1075a01bc03683af0abe0d3416d878b0a7e049a2dbc4cb08fe1ec413389d288ff01e42c487e503f211be265825d013713cc431407980f21ec404d81ed85b61e2a03cc09b0f1601e43ba81ed03b6102617b80fe813701e43ba828b1232107c3ec853b013507b619a81ed0f160b7c204442b91ba158a0fcc30b0eb907b603c87750a760a2c48c809b8832133c0fc87d480f301e4172840880f3102403c83350f16106441687d480f303ec03c832303e201bc036809b052a0a5c07b81ed0591026e0f880fb0a7601bc03682cd01360b2a03cc0790813109438541f98ad21f7203cc41f0fb203ec03c87b103e21ef436f83cb03f21e2c20486bb0d66181c405866d103e10ac3cf855104f611bc3f288270542151c1e080a1107111be03c87b10a761ef436f83cb1242133c20c87dd0faa0d24492442b8a7601bc03688a90136231a204c69f127e1f941fbc2fd01fd07e613c85fb0c1a1a3a0cbc4150fa9026e07b800f03d901e603c826701361d7430c87e505c221e40bbc30701fd026e17089070f9a0d6203cc2db0f1614ec0f8806f06460ca407f829300f21f9404d8197059501e616d878b065203fc1498323099614ec170826700f205dc28981f90d2105de0bb83df066b107c3ec417784ce0b84265807910c61394278854506620cbc3de86df079621bc0bb846f0afd05de36f83cb0b6e178417082670f7a1aec359862d0c0e17bc40f836103f60cd42b383a308fe06b4526817680f3218c27284f10a8a0cc419787bd0dbe0f2c1e983d700f221bc1fb8513081215fc35d86b30c5a207c1b0856702aa11fc21a84890fb110263de86df08dd0fde2a286870d12214c40f857f0856159a03cc07700f20d844f1851285eb069c15442bd83c60af20cac28110b9049e29d83ad00de0a2c16581ed001e125c0ca84b70a720aac20483f681370a4c2ad83ad00de01b417a8309024e026c00781ed05a5243e037828b051e07ba020c53b008224ec086490b8a761f82484c2d712b1240e0688620902306bc492881111e9216624b885891c3192c0da88e091f313bc32584c7132921660e0885891db09e416a82a090430d6441088be91b3051408448d5932a2632465c88b101923260f18960918b180c403880f0d4e242230cc54510b6186245bc2d70f2522be05984450ac61ab435386070c8e24b22ffc5ff02111286353851f0cde1282454c53b0db1221e059871290e31fd427587f890db099c3a446c38d861bf2433c2790bf5219605581651181217619b82b69093200440f88d9054502d605a86c8869302cc462834905490ffe05983fe907711a4439481d83661b2227ac28f1039139e0b88045021910e64b28a330c450ece2a284e711e2159c27a843910dd091e0a882cb0336091c1a6437f86fe0ecc1d8855e907306b40cf859a8bbf177c0bb4833888e02dc1f5894c8abb157426e82f4809b013408b482d85b227f2415c2e30f591fee22287a78a8a28ec2b345b184d629021b8c3710b610ace1e682b283e70b7c0f9479b85c6219a3a0c469141d1b3e1e688388c130b64304401b8172006a35cc2e30e8111be1e8846e853f0f4414f424980160922342c2e30d0918d60f88006829b08140a6418b801a062a1b3c4d306cd142616c883a89170b5c499426585ce0992144c4d305110d462698350884f122c3a643c58f3e1e6a1ccc7e11301009e1e28026832f065c0f643538996099c0fa42b38a120d4a082c2e71091040e23489e0810f18d408186c3020a1e9c17187b909161d3436787f50de211e42348399010e1acc51e81ff85fa1fe2043c4d3068603ec405881f105620cc043842703a2070434a87fb0a4e134c1a188d709c20acc1d081ff0592022421a82fd0ada1fe2043c273009e0e84043836f05fa163a082c1030d8618d4245874d0d9e1fd437882e30f7211e407d855108d2134c1cc857f0d761acc35c86071016207c332882b0382074434a8833020a013c1d0842707b60fcc4e78485086a059c20580c30e6104160e881c10d2a067437882e30f720e64269827b0fc211e407d895d0ff6149c32b882d07d20e840ff84270592022421a8483020a0a9a419c381071a20cc3f5482b89a61bc407d8737105621740c587fb0d29217629388b3096e1fac1c08833816621f23fdc6f10fc225743fd81eb049120b627084fd11e21fe2415c4d307220a2415984ba8ff71a4c16587bf852e1a5239bc27312611b9e06986948db30d0c14982ca8d9f) (ReplayFast.packedGroup 6 0x1d1c3e987c10dca1e8413d8551065216b447a882705de0d640d6808e87370c0c3fc439591e60c64181876501fe096443b89be819702f4065869487270c6c1bfc7fb0ff10dae234893f108223a21b3c88b11e9073608a81cc86431df43f587fb06410cd63be87eb02c30fac0b0432584b2265a190c7f9063a0c243b280ff063f069c18f40918a8a11142b386ad0c0e1a8442982a10552024413e80b90b2e166c2d9898f08da254218fc2e111ea222c18f41cd830204420dfc1bf039a1a520b0c0b70b5d023e047816085db06140be807085a307440e08694857f045c11cc0c701761a520b0c16104710ae619480fe856f207c4b3429b82da1c92148c309063a03fc18f8764851f030c373427583d601c2124c00903a908ce1ca8393076a0044009837884630c54398422b88b211841cc421f918a0a820fcc2950f7d07be01d803d059106ee13080fc832f256c206873480030004450417580020b420a6c001049103be00080ee80130004004401180020042009c001002504a6000895c810b0004042411180020532038c00100e103e640982a081a302cc171891c819f115c22f83988193098446185aa81371804150406f8aae15641cc40018fc2000419a406d88d2183a000c00108321f52000c09b00021ec4212870b00de1e2c29d80d107d605cc012846900da0c8c194879f052615a416687dd01c226e44d680c901661dd204dc0010f62109438580d102e600941dd88f6812b18b41ad406f88d20cb44bc884111ed0006037842501a2135406787dd0e16026c3cf80010fca162448c878b066e0c4c18780950eba1dd430580db8cda192a067c09b01a200043f28589075a01b42688a471492216449185270a5614a407c857d12ae12cc18783150c42101c09480dd013901be04d879f00021f942c480d1075e0e94189850114921e2c18783370eea109438580950f8618343ea86b5082a01ba04dc00105fa1f9204ac78b0eea09e451a85fa8107179c4c7406f91ee1f62003c175145100063f08545012a23c435088530afe026c003870b00021ec4041877500de16340c383d6800f020c3ba809511e21ab430386a110a6151403780070a761e2c02c82790fb216ac0cb400781a200043d880070fba151404a88f10d42214c2bf8a470b1a026e23487d8812b034400087b1000e1f7426884e109e61d740e5827109760e6c108400781061dd4263848d09d6000400386df0796151447885d113a61a8432281b50cee214c03f82b90afe16040a4826c810700043d880950fba020c29d878b01360bdc3cf40838106067404a85d10fb9020e06884d50105026e2a584eb11e20cdc506408381a200043d882f70f3e02543ee84eb11e21a844298083121e0a2c105878b049a0cdc115408380021ec42a0858d0fb20bdc3cf854b0556020c469409581a200043d884d10a8a02540648a4701061604359881f0aca13cc0fc409581a2073c00087b10ac20ebc1d288b90616140a041c0d100021ec417b879f0ac21b8c19183370f161414080828b01320dac15f837e80df0344012847f0ff610743ea400180021d74130806f09461f72000c09b0f1609d417f879f064a152c140806f0fba13ac2b286a104860bb417786a70cde089414c80070f7a1b7c24684c70a7a127c2dd80210322025400085e3037501be3f080d104ea073c04d878b01060d3c2b084d110d622e42a2832d0b0201bc35d86b305fe0c5c1198611103e1e7c3948a2b117a0a040ec87d5056e033c14d4083869e1584068856d0fc101be06884d100de0ebc1d28503010621640f740d1800e1d12064c0070e8a073c155828f0522243c34986208137242c1a78561013613142af409b84ea0ebc1d683a501920f1417f875d04c2026a064c90b0ac209d4175854d0fba0a2c0038745039e0aac1ea83ad075e0f4c1d280c903d2034423e80db0512188206dc09f0a8a09d406287070fa90346060890281930d3c064828b000e1d140e782ab00de0ebc167809901b60c5c068821f12e6188206dc28b000e1d140e782ab01b6153c51740db8516001c3a281cf0556188406d849706cd032614580070e8a073c15580cb019202f4190862103d2125c0cd82cf04620444104454d8a8a13ac2b284538d4a1a8213ac54d0f3e0ca42fb845304e915362a68323065a1e2c14985b70fba13ac47886a10fc219dc2f0c53b134e279a2dbc34f0ac2001c3a287e10a7615b626888988abf22643f0454f89a21f822a6c54508a6160413ac5450eea0d3c2b080070e8a1aec359862d103e0d6c2b282d504ea13ac3f0878b0fba2924211859088a7114c3ec841f0fc1120e2a28a0c87af0f4c1eb84890846105421a854d0e15114e0b9870b084a1f820f6c4f10ad9001e00387e083b713c4229856c831b13cc2b241278cfe0b22082c46911d102d605a82a880cb20e436480a90545001e03287b1020a049c3ba80070f160b5c0ed807985f603fa032c1ed000f106419a8469084a1c2c23c8483086a049c3ba82e50a7601e40f8806d00ca1f5405984450fca16243d8818d04ce26bc00380e105260b3419189c510a1120e0938775084a1c2c172807909061f642c384150fca15364a587d48907109438581270eea01e423484190faa0fac1ff86470cc2071c24187e502e616243d84441861203fa1a6c1af0ba104161a687e500f204143d883a5075a))))) (q (q (q (ReplayFast.packedGroup 6 0x1e5a057c7030532021a020c0af0219001e00382d50082005c38687e7053219c43f6819f065a1e34194807d052614ec19185450fa61f043728591048e06b43a38a490596077c3f441ad84ce06b407e89050c4a1394400881f0782292c41c4247865a1e3419783310a8a1f4c3e086e5048e099c1358747131e292449787e9100e1a9c1d9424781fa241431284e51002207c49783c0833f151442d896482c31cb44db8451048d04fe2e0863d075901961f785ba800f010416a8017000e01f42a88329027e1a14415837d02de05742fe88070fae1f1437487f310a61a9c01989830725001e020859105aa0584191832d06620cbc00382e30166067c44a87cf0de61f8c3ca853b052601920cfc0070b221fcc3c7853b0526067c52487ef0596077e27581d9129d067e37487c50fae0b8c3a4886d0122067c0d681df11e21ab4316860704ca29320efc0b305c613c427280d10c4a0994526886f100e10f4353896681a3200442482a3087a244a048c54501660b8c32788c1100e05bc35389671306151c52a406581221d3c52487f7059a0194165409182e60b8c13380fd11821ae43128627033e20042e281df1499019607081d901a2279c2de85c6800f164400b87090e0a1af438787150dfe111414989670d5a18b41aa86f9105e001c032809086ab14ec5248711059607641aa4065835a01920b0c04105aa005c09f837d002e04fc05982e30b221fcc2a286190e9205843c7880d0523205c2fe41618a8a29244fd87ee827f1c3c064c7fb0e29010602087e7002e1c3416a80c900fa1f9c194870d02e60a6433883be819305cc14c8671060e0c24064875f0e560c8c19681bb01561e34313853b052617144ef82cc81931cac05582990ce21cac47786251002188c42989d90545010616a801702c21c3c0208307063a1e8c1948290808302cc171876104c20e5403e83090e5a26dc148886501920c941b08323065a0cc4197819d034206d40d9827704fe1d24313878f0fde1bb42e2853b09a201cc09f80410be90e56171882b0652201c31387fe853716ac40e864e85230b8c4db86d30c461894429880113b216aa0b0c2d5053605cc342807d072a0c1c184832d06460b8c14886250376058438c429181660b8c40082910b56111c13b871d0e3206ec31385c50a7624ec48e439585360df60b980b30da61e6c311851b119d0a6e16a801705360ca403e830906f90a6e16a801705360094417431f9272160214dc31f002e0c7418386f70e021e6414d431f85aa005c37d81610dee0c24380831f0df2009446887fe86fb058437b432b892a12d216ac7eb05aa005c3f8871305c622543fc42d5802e1c4c3f587f102e61a1407f82d5088e021216ac0170e261fc43f5817305aa0bce323866110950b560598824827b1b2415040ed8aa217dc43c86bb04d6095c31686070c2a0d6c151813d01d9005e21280170fe103b605b85de802f106c00b84250fd5005e212837f084a1fac3dc801701da0c6c398830301fe1544223816d065a20ea076c77d002e0cb4076831d0ffa0bcc39840ed8ffa0cb407684470fbe1f2c37787650e620c2407f8551119e0caa076c2790ffa0cb41be839501da1d9437787cb0fbe0cb41dd82d4865717f4311880d065602a416a437d81520df21e2c0ff0aa220ea0a3c0a9028d0bce0b682f285ab0b542fe8623101a23b41ac80b90342097c1278814877711a419689c284eb11a413a4017884a005a0b0c46902c10dae24585fd099219dc1b543b58f2e0c2439043af872212ea1cac06d0d6109d6223816d04ea21ca1c9ca190b01025604a866884a7207c46d414586360512032c545088a159c356862d04a6181c2ce806501210df61f7894c86d7078c473419583c6065219ac46910ad0bce3f5877d016e232c1ad42bf860603fa13ac55107f9091e4118966802f005c3c941ef865a0ca43c041d383a6071434a419b8cee214c26085170afd04060f48101092e091c179819a839b13a42074181819a1a5207cc51b0a2e03e20bcc49509bd051618e8750816b051420740a5937e1daa049c0b504fe0292047c44d10910216184873080b70c1c3b24017884a005c3f840498b2e17940f340178f72005c43f846907261cc442b865d10a626fc07f830306fd005e3dc801710fd011e1be805a802f0dfc1fc801701c211a419a88e90e6220fc35a89bf0881005e047805107f2005c3be87df0dde11a41f583350e62012408b809f0176031c34a88ad06460c2407f855104f626fc1b586bb0d66181c30a880b0b720a9c177804708c60ef4049802106f501263788051030205e40f78071058a0214466820f01fe134c2a8827b137e1fd4359848d0b71005e047805107f21f7c377846907d60cd439881cd04ee0a5c14a829303f203fc00b80c70aa20ca44df836b00921aec3598443086e18542dc82ef01260dea0e6c2cf039a07a415f41ef83de09d416440498d2a03fc02485510652045c0aa8872811f223421287f11126109443f837f011e0c6c398816d0729023e44688a5111e023c43f842506fd023e04782e11125023e449808f10fe1094398816d088e02dc190c2910cbe212a148c8011016229a047c321061203fc4df86bb0c5a181c30a8291083a023a190c3f9084a0c821d6c1050fd905a622380b7104905660ac81690b3902d641c80b505410e964df87a8811f) (ReplayFast.packedGroup 6 0x20e04187e8810b007c441405f882e005a02dc34f00a7108c00b4037806e00d4261401f80b6014c00f80e501fe20ac2a8829080b705840c240538572007e04280e5015a058402f81850122188c312885310020a8c28d858102c20614072805f0122189440085d701921f7c3e586ef003e0bac02d8331014a02b40b2829b0b9a263c0298133026e10fc090418581921df2048c0e502ca017c1b080c90122007a082c77d0e9a04143b241618192007c18d873100be039400f80c902c20c643b2826102ca0d7c311885312d60afa0b0c329057d056618d873082770c643b2412f861204ea080c25d02010416170832482070b8c43240df85c624ba068c2e1102102be26380de81530a5c081404d830a0132053c28b09e9021600f80c901090296054809584fe0a8a048c26100b5007e06487f90192017c37787df0122007c3e580d10192017c04881590eca1f7c377801f012a11e424180a5015e03fa048c01f0192017c04a84790f961bbc3ef810501221c4a052c545106a029200fc0c9003e029c097415984c22434427412f890604bc4278764825f1cc418b877c814f15140d5401f865e0ca4064805f0f961bbc3ef877d01fe0fac17f83010eca1cc4130884f09e6114435688690bf20564228854502c225b400f80a7025e166c45181910459063e46e891681a315140ae80d082df1abc3d6415d85221eb2068c0b30a8a160435d86b30c5a207c424835901a20d6a041c4c709d6151447885d109461914350826b04ae0f3433b885313ce160401a818f065a020a09dc3070e31048e301880f0c9503b60ae84ec81a3260c21e825702ba048a048c54506520cbc198809104d6263c07680d10247296c13585b30be209842d885db0d421ab424884d90c0e086413e85aa81db02cc21e80ed12e1024604880d1889e252a048c0b3012205bc1b086250d720342048c331065e02442a2898f0b4219040768a4309ca151c354867d07c21442076c0b3087a159c35686a70c0e191c2d5840300421b22068c81f0a8e0342057c27b065203b2041c08303cd017e07280c900be0b8c3be83190eca09842b080af06361cc40b285148047008c104410381ea048c04e405f81ca03243fc82e70e9a04ec26982dd0f260b8c3be828b05ce1d340e782ab013e151402f85650d421a9c42986470bee03fc18087c70e61017e2a284e109e6040c3b2805f05fe06f209dc0c90ff204ec3fa41bd81fe1cc4229883482c315140b041ab941a20d20b0c451132620d2072c10501c9040626481008277131c253412b86e60ddc25f411f887a159a082c421012904060d584ef11a9039e0df874c81cb1c4c064c41f012b02541a783f9000e1de407287f3002e03243a4813f04ea1fc2072c09501ca1e3c08087f081cb02541a783f9000e1de400b870f01921d2409f81bd02c20c043d1812b0a8a1f143eb8281020a188c312881b0486207c42680e705de159c2b280e5085a113c08f4105812a0d3c1fc80070ef2005c38780c90e9204fc0de816106021e8c14081050ec20d644c585450c2e207c47282290ac9040604a80c90e920d3c1fc80070ef2005c387813f037a058409581050ec20a2c29d81ef0c4a207c45f87ef039e040409d41ef869e0fe400380950ef2005c38780c90e9204fc0de81050ffe1d820dec3290f460c0c18087f30e5a05162a282ae820b0bfc08283290f4504fe01287f0819302543f88095069e005c38783f9000e1de417380c9020a1d840f8813f0fe60c6c133872c827f0d3c1fc8007012a1de400b870f05ce0324082876104b205841ac8625103e13cc0de410586320c5c0b087f28207071431b40c9869e005c04a870f05ce0fe4003877906521e8c18182ff06021fcc3b0872d136e151412c8451136502be1cd80fe814b0c143984095869e0fe404a80c9002e1c540578007020a0514052828d051607bc0818794814b0d3c1fc80950192005c05781450e2a029403e8329048e2592052c34f07f202540648017015e001c08281450e2a0c0439980a501920d3c1fc8095000e02bc0828017028a1c54191832d0f2a14ec16680e106021ccc056813f1239091e31188530749051638a82e7004a1d3a064c34f07f203240a28445056e197a081c469020625e4086c84111c5032604a80170191041608680170dfa0ca403e832d0ed20a4c29d8323059a0384123865d0c7a0412123c77f028b11a452c410d8efe11142a280170dfa05cc41d40af86fe02560578095021a05141238165091e0c643b0826106ba188c429896b07f909d618c876104c221e41fe426786061e8c2a881650e92096442d8356848f043404a831b0e5905163f8810d812a02bc0b98303021a01f42a883290a160c0c03e83290aa205cc41e82610939043604a8303063602bc0b98731088e23cc1e240a5888e02b447786230c4a214c405831e812b02bc0038779021a0254191832d06521da403e853b05260c2418382cd0e361d4407080ad04c2021c48e881901f902560b980a50e36021c04a8334814b0c240a280870376188c42980a4821b001c3be40af802e1c4c00386fd091e1c3c18d82750ded001e00387b3021a02ba0efc647038d02be00b87030f6a02bc44a87ba835b08fc260410d802e001c3da81ad015e1c0c3d987970f5a17f4429810c835b1ed405787030f6602cc184872102ce111c190410d872e)) (q (ReplayFast.packedGroup 6 0x1fcc3c380c90fe105d627c851c80eb01d40de41298af20dba08fc25d034904561b4800101e60b22064c7f308321f9c08a80c912fd045620c87e7019210643f987b50fce04543f783130ec20fac17e807d091a06fc335864a822b1f9c3da82fd00fa133c21289190e1e1e3c19b87c281b70e2c4f740a781b619e2038c1b509d623ec034c70f0c9e0b9401287488007000c08a402d800600b2033c003023d018e00182ec8003000c000405b800605d2020c00313ad00ee00183a6805f000c0944015800601c2006c0ab13d9002e055880c8007227c00680030016010400a805b043e1bc4031803b00d2019c36d86e1005e1a5c01288fd083203fc44082fd01461a6202dc05b08321bc202dc00d0006002c02d889f0d2d016e0068003001600ec031806900ce2204023868d0cb60b7c02080150db61b8401789db01461a0418a86988083107c378403d82e2010201dc6d103e61bc420c80a70d9a003401d889f00b60b9437880250d8d00ee10f80a70d9a07d413d800d0016000c34d820500761afc378800d0006002c211801510660c54340403b8da200ec01e80a70d9a07d4006800b00061a6c164832302bb15440ae421f801a002c001821e840b1bd4006800300161bc420c869b0ff6107c37540a78da2000c053820483eb1b44034806700c600f400680030076002c36a829303ea0b4c1a1821f808e1a320fac6d103e714ec378418d8a960632081c6ab0ce6040a0f7c829127104561768115115504ee09d850e83db152c4a141618a9205820b9c1730541026e0ce809a839b09ec178410984f220ca050c25d00850256050809481ab134c1d740778aa2085c2da401981d602cc13c86430c9a206c30385a910ce0aec152810b0212035411f81f3003201dc01841bf84f617220dec55105de239408c811b126906ee34f82530d6506162cc80eb030906ae31e8853039906960d381f4800f1064003419381561dc20bbc2a1055209ec05583b482e7201c0b940b182ee1c82051c4450a8a11a41f5806d01d6194c4bc833f067a05c432c86510b661844405893d0162028a0c0c26904aa21ba0bbc0ef0c8e05ce35388da82cb18cc31f414386760bbc0a1858282b313444b441418cca212a09dc57f0b0a08f450c4121808e1d942c4875681ef052c07b411f8a6a0a5c47f83b0821b13ec1954105878e140a06fc0df1019040e2b18517116103f6218847681db10d407640ef815a1f1a076c27b129903560a088d88147028c14180d50b7103963e586ef0fbe0e641db886e81bf03ac2ff40d583260aea05fc44f03d902462a4811e80eb0a1c3ac406b83660aa202fc0b70551016e00580030d2d011e041805f008e01d43b2831900b6104c03587f1060e024203ac08300ea1df402d804700be02fc209806b044a1fc40b98469094a03fc18487310156041426980ab02e60e340dd86270c561714332810f090a00fc42140758106011c02f8413063601d439840bf810602fc39887f501aa1df402d82e3008e020c184831d01fe04343b240d58106011c05f815880eb020c3f8804700ea016c0b28047010623cc181835d138203fa05fc083008e016c0b287f5017e1df417180ab02061c940bb8764817f011c02d8165010601d4181851501fd01d6130813a808f020c02d80df0fe2039405f80830efa1fe403a805b01be1fc40b9805f0a8a1f7c37787cb08d2048439d86a30e6210d4023874d037e1aec02c4047871a1bc426980ef01aa0704147834b008d03561c684051166102c24b828e817f0a2c02f807501061fe402d80df0fe205cc2a2846901fa10e443982e7089a1d3439881cf01aa0aaa03ac05b0106037c3f887f90fea03b43be81210106016c3e586ef0fbe1fe4076877d017e1d9406f87f100d60ca403a81810e6103b60d280ed01061d9406f87f10ff2151417f831701fe1cc4506863a81db020c0d287650ff2037c3f8832901fe0c1407641a581061fe406f87f1117e1a84429869f01fb020c3fc80df0fe20ca407f830101db1cec39840e58f260b7407240df8826017a05fc0df01d9017e041805e80eb0cbc198817300e901b6075846900d9020e02d80fb034a0094041841f083207bc07e80be834b106420f81bd034a02fe1a78007017d069620f81ef00b60b9c04180fd8606024203ac8db0156067c35681b9034a18b430385dd149a03f403a8896833f236c055896e8123129407f4083883e0d3c2c880830122016c07d8025099e007c2a0841903561fb43f3832d033d024620f834f0b22020c2678419003e1d1c48c80908107087c20c81f1003e020c3f6421f883e016c20c801f0fda1fa43f387470a8a13ac17389a8835714ec0d5413984660f2409c840a821b0ca40da83670ffd01b603685fb021a2852035c0fb069e0b8c361806a843306bc47a41ef81921f9a0f3c19d0551040e13081b50205035e06b80c50d29058621e83ed12d903b617188bf036a2084350824f02c2214c23840df865e0cc417188bf036a1ab40b0862d0c0e0d8406f80ec837f0b8c316860704ca263c06f8839014225da0dec0c90e8d06ae064878c830b02ac36e4181860a03fa0b0c8bf04be1ab42ce860701bd04ce47884a1043d0486171819e81cb0cb40758740817f03243bb4085817e0602016c02d06f1017e00f87ea80b7007c1a7808500b6017c3f5409185b61e3202dc05b0109) (q (ReplayFast.packedGroup 6 0x80c138829303ee1dac3bd87510eee1c6c114877f12421df20fbc52b00b6080c0ec8271052607ec3d2855103ee1acc3fa805902d907de40f87f5052614ac49081f683f70a4c13b89e7091a19e4336864b0eaa1d7c2a883e2808314ac02d820303b209c414a8297051614d402086830c5e12dc33380a7814e279a0fbc7f70f4a06343b141ef89a6087a0e2c26f00c501c60e880708387148415a840e8363214c28b805882ff0c0c1878796826705fc1b7410385ca111405981af09d6040c0f788ae823706c40fb40bd89a622ca026c0bd01e20132085c1db0af9041e1a380f50591036e08d811d03a903160c48014811f011c3d9408385ca1d1a040c799069e023c0418080811f133c48c878d0e1a059c3cc80488107023c4bd4081899e1c340b3834f0b86197c040878d123225ec226884a8103064c386402d81020052009c38d0266240400840098ac214940628013010600240e784d1000e041a004c0c5005a0714004402d821603140e180098026002406285590aae14b426780db096600440164017816e005a085c0c50ab2155c08580db8026002429680da8027004c089c0470f7101d608980748147044c0514019822600620c0c11303010756089880883a7044c50c41bd822618720d4c11306910656089826c830f044c50d40fd82260dc206cc11312350076089801c80df044c437406182260182021c1130c7100ee089837a8063044c018401f910e1faa00bc2a70c0a20a40b44013802600ec18780c5033a156c18a80ff0fd61df4398827b016e0a9c2fe881b002e22dc0ca8792802f00ec187877d0ab603fc13d80c5033a0c5439887eb016e0a9c30288290aae156400981f10626042c2ba8571003e005c4d5834504820dbc0b48186802f14942988151059603f4017836502d20f9400b401f80760c3c3be855b01fe09ec062819d062a1cc43f580b7054e180c2d285fd04860c4c3b285570ab2004c0f8810b00121494298852d0e26044c172827b0dde1f2c1c584b3098a097408f804303f607640ee804505960c8c0de40138e9a01bc004852d0716195a004c5570ab2031425884fd00220024009803b045e007c34680d91312248c0e940d9818a14942ac855709fa002400984ff0ade0a640ea8a4709ad031606c852d0ae6031206cc5590a5a135c06c806e821f1624523410790f6291c3be40d9871612e2062c4cf096900ee2ab8559046614b4087823f0aae1564119852d09720314297803b001e0714009845f0816106c1ce810701b103162ac85570a5e00a4004845f081500ee2ac852f0aae133c2968233097206a4037845f0076102c1ce80c5079208d40ea423f8ab2133c26b41a989a6155c2ac82330a5a043e25984190ab2135a085c013049101ee2f785a9008a042c08780e100f622d41674185808e1d5a09dc17f0029044e09d87d307d6044c3f183d1079e289a09dc4190fbd044e0898773008e0c3c3d74139835204ea083c4610271028e08380a280330b6400c414385320612081c4eb0205037e2a8814280930b6406f4035806a01220c9c2d9032508f623c858e846f11e41f4422d88f211d200bc489002d06260c4801682ff05fc00b422388aa005a0c3c187002d08161f3801683eb11cc00b41f388ba005a0edc45b002d05b6211801682b3105400b413f8b16005a09ec413002d04ce27c88d68263107c00b4007924215042c38006822704cc08987db079e200c33c867b0cda1ad4325875b07a228f418987e28227044c3ef829902621c2417282e305b21d0c3d78789149216340438016826310943ef4113822604c400b87df027a10643e9413d87a20f342228a508267011c3d7400d8b820032089c113002e04c620f87de82271f8c23c81310cba214c08941318fc620dc099813104f603fc18482fd0e4e05b43d741338bfa214c3f184790227001c2a982fd022504c61e883cd090220dc0988727062a04ca098c131054504ce23c8006825b17b408f41138aa21e72003c047000d03260da85d0800f001c3dc40b989d613340d78132802f005c20c87f080d325dc41c80b90279005e00b87a30fce01a400f82f90f69005e3f887e7003e1ed4064854b002e01a411281f30ef209ec47589c6804f250410240178fe207cc3bc80170e920b940fa4017804e005c0648069022606740e585d10fdd044e03482710fe2258c013410d80c607ac08988aa804f04fc11b872d019208f43d1854b045a1de413d88eb0fce009c3568607104e02ac387841d0fe1009e06482370e5a08f43d18069008e1ed413888bb100a0e8c0ed854712fa13843f781cb025a0cec19c832700e61fc40ac84d11456009c0868222825b09ec2a5896b0d76181c30a8827025a0bba11ec0470f6a0be4034423780d2011c18887b48447088c11b406980d21de4116c1f30fe108a627b854b08a2257a0b2c3b9070e05941f0407189a62452026c28b11560134031802f128a045a034c7f1084a1d843f88069099e01c2034c7610fe201a4038c7ef0192106403887e680d303243b084f30fe21c3c3e286e9093210643f380b307d61514478892b0d5a1a9c22786070c8e01a443e819d036606841c484490c62148c13f8592843f0e34202840a840b168c15341f383e607d6212870e83e710643f380470f6a0c2c3b080c9061a1cb42a284f3034b114421580ee8193032402387b48193) (ReplayFast.packedGroup 6 0x7a4389873101560bf407f801f005614cc1f983f10fea1a5416884d710a9007e3b2877d0e621c4c0558087001a1fac0f481eb01fe08742a8802b0fea00b4004800d0fd607a40f5801f06da134c010857d02f2033a010c00909ae019c010402d8a4e11a42bf86bb0c0e079c05e40218a720b34256814b005a084200fc009001a1fac094836f0aee134c00f852711ad007e51f82d1052e14e416684af011100460f5813f03b6004418a82fd058a0b04017873101fe02ac015804f0fea00242be84d707e214e425484ad0421004e3f5854500260be43b284f3013e1592009c7eb0efa1c4c07f80130e6202ac00f86ad0c0e209c043813c803f27543fa85450fd615940c684e10eca072c2698a3e802727543fa87eb051e1df413d84d306a20e3434a83f30152102c00a843503e61cdc043809a801b1df4389800d0ff202cc37787cb02c2051439883110eca01e427980b30056063434e86a70d5206cc0d08647104a113c009804303aa18cc1c481468027124403b400d87ee1df413d8713016607a40f586ef0aa200341918011010e004c34a808d07d6016435d86b30c0e202c2dc82a508c60ef443e80210075004e05983510fea00ac4c3400d8e2607ac0064011827e02ec09d836e801b1df4006802f002a012c09f8132801b1df405980110fea134c1a8855104f601cc0278737033a072c3b2804b054e062410285fd062a022c121873100ba0bbc47283a90756047408c8213042e0392002c113000201343a680710efa00143f5801f00260034191834301fe00443fa84d300b5012e043815c802315443be827b091a003e4b583e30d65003638983eb001a0be407f83130ff20c444948730801b0b2c1f5871305920384093877d0dde1f2c3b28011001a003c0aa843507fe0c5417e86430c9a1cc407f81bf0c0e1774249849112a604dc09a81b300ae036a011c2150e6100463fc85450efa1c4c3b283eb042a1cc427982fb01fe00ac34e87f5033a134c105400f8a4a14a416480e10efa1c4c006814b01ee0bf41b6857d01fe003c3b2802b0fea004427c843304420f64116824b0189004e03880050efa013400f874d000207e414980ff00a2012c3fa8209039200ac3b2400580e21d340898001009a1c4c04e87f900ea00140fc8297059203dc094838f0045001616480e10e26003400280f6801b1df41b7813f062a11a4043873103560032002c0630592026400780050596149c063831303ae235c27e8012818f134c18981d68177062409f836e80eb1fe43be80bb00d71df41a180ff0ff2021c07186bb0c0e18544c3834301fe00bc03983230ff21bbc3e5823104f602ac035807481770d0c07f802f027e0c5418987310eca02ac0278209041e00ac3fa80090962042a04ec0710e9a044c026809d0eca1c4c1888731133604f204ec561044a02743fa80bb06860a4c36c82c9024e149c26988d7017a0e342ae82d1020a0222060c4ab031902ee07f854b031a027e350885300b204f204ec0c90ef901c63a6811300e202160e787f5033a174444e407180021d34031c209073e082a000c113049a01343a68271000209bc139876500c602140f4820103fa080c187877d11f21fd402880710d2a053407a85270a5222e405e84d7024a027418a80dc80e30d1c028800907220354038803f074213f426b85270a6608dc0fa82cd0446053c21940858e9a01340318001068e09c43b2824d020e0b240a9814f061e1df447c87f509a6014400482d102a214a445c84d70af610ca031c7f900020d1c138824d0e26151403182c903fa080c04f80850fe9027e25187f8810b0d1c45687650ff213cc02882cd0a4e02f403884b70fd61a541c083eb034a1cc417d80c101fe1df40c7818c80c71fe4138876509e600041a3824d01ea053c01f806303d207f416182c70d2a150c3fa828901aa0f6c2888689103e0f0c281855d031a03fa031c0f50ff2128c3fa82d109a6014410681510096149c45c8695096e25cc1c584dd0a0500a606b89ba804707e429b80290045016e1a3802f00022552028c53500e207e2026c74d0006044a008c4fd09f20042020c7fb0e6500ae13d82448007109420d87eb009a000c01582d10fea12340f880e70efa067444282fb01fe09ec020831506221fe43b284450a9613dc1fd4041809a0bec4428315008101360f880030056039c3be82d10fea12340ce8731009a03fc20d87eb07d602dc4a981bf0bf90136001802b05a21fd40ce82fd0ba21fe2015c05100060674007804d083603c43be87eb1156018c4428117010a027c05d87f90e6205a4326860712a60fda001c885084a031c02d800306de00ac01740cb88d2066a001c05b06c6000a063c1c50219000e028800310fe0dbc00080f30ff622b408b87f9019608e417e877d0e6203fc0b4855114ad00ae028805b005609cc2ca873704120b1426987f50ad221fa042c7fb0109016e028805b022a082202dc87f084a2214028800303b207a402d80e101e203cc34a800106a228043fa405b83d20fac08b80cb04721df439881690c8606c40df80ff0ff607fa015c05100560824108810d03b20b0c160836f022e134c02d4085810a1faa02dc53f052a0a2c442877d0fea021411e831303f5010643f80ff03da1fe2015c00102fa01440798117013e14ac02d82030a6a010406680c7005612dc145852b00b6)))) (q (q (ReplayFast.packedGroup 6 0x1eac36b8007084a14ec381882f016a1e0a026c05300d21cf4056876d035e02cc172805509d61eec026879704f60a9404685fc80ab02b43b680690e7a06bc02a87bb124a0b9433a8607014d0156034873d015a1db408182e5016606bc26687ab0dae01541c28383017a122c152878304ee147c364853b116218fc33a866f00f61a2c1f0850c817b180c407892480d304c426a80690f6e02b43b687ab0dae02f43dd84250e0600643c1853b000d02f609880ad0eda10943818025112901a6098842500d21eec38180ad14c61db2034c4250e0602b43b687ab0dae01a43c180bb8c3e00f205ac03d026102b6029813108d21fec3dd80ad02fe111c0b382e8805705ec01540b181a600aa057c183005502b618d802a8153030c015401985b20062040c2d70101029e023817680170b64005406b899a01aa04fc2e5013d01a629d8068814b074406a409b80ca026a051c4cb0f261fac01c80b70145016e400805a814709e445b81a704ba232204fc0ab05e9027601c87930b32203204dc04700921ee204cc0890ff1025e115802a811b12340464095815a02ac3bb4091866e0302046c3eb037d01ce039802a8117089c23682b281130c5401540418bfa1a84020408588d205a402e816b0c86191c0ad88530cc2016447b87d1067a074a041c30d005501e603c802a8103078c08f85e91002242203fc64b014e2384057866b03ca0ac41ef83dd10a6061a009c149002501d61a687e880e30bec015402d805a00aa034c4d1000d017e13d854b00bd016e40f8040804f114405b80268097086407f402b80561cc2020c0a5012202fc2a38069008500ae015871700821ccc023872102621064395807500e21cbc21286f708d20fac025871d0ad20bf413b807d0aa2016a038c071134601d6023872100561c5c02087330a761c7421282fd00ea1bda038c0410e6616240384041808204c203bc2e5017101d62e7807c805701c409880750e5e00ac27584d50a8a0a7402c824d0d661adc33685bd131a280c4f3402b80ea00ac38f82fd0e6501d639186c100e204c420c80410e561ccc087853b0e3a109437b80250079010620c872b0ac20102038c0470e41012e16f86c10e46012c23489d080db059c179882480cb012402384190262014c3d9806d00e202c43dd400580ca0012039c31d000901c618b800480930c2c0024031808a096a00dc3eb015a0a041568049028614240b181570666006c018405d888e11a402e406f862601bc096800480df0c4c418800480db0c64002406b84ba025a030c06100de17cc21d811d0aaa04d42ea85d90486201c0e682a90322086a028c4cb07be0f7431e885308d2066c2c2857f03c2146402881d280cf011c3db4065866e0be407f406384f205ca02fc4f30ba500f6036833d067e03ac2348979035620fc2e0865d0d6a1f4401e81d300b10176331816880b7123450b405784f620ca00cc0b308d20fac03680eb12f209e400c847b067e26b432a883f054a10041de81a902e219f435a849b0271014e029870280a311ac05a40398efa00d6023876d0ede1b2c212841902621bf43bb8469006a1da405180eb12f21dfc32c8611007221341fb4039804a138a01ac0350ef6133c20c8777026211a421286fd008e246443d81c70a8a191c41f8875122100d6023876d00a21dfc01a84190eee04c423484250dfa015c01c876880af10643bb83eb026211a429d848d0ad20fd42bf405188321ddc21286fd026215144e6404f85f20012026c4ef060e0012025c4c908d203ac0f182bb057a070c32c85a90bde139c08d828301b100ee2cb80d8806b15441fb402d86220012015c731026200ac01687330e5e1cc42a585cb0d42214c33b869f06460cdc38e828b0bc100b61a7884680571cc4397802b005a1cca017c313000900b62c4842509aa04c437b8025123223f438e402b8e36131c27588050d4e19bc015864b000900ae1a7822509d62014354867d0d42214c121827b0d8207c406f8033002500360e0800c80531c34012808280470a64213871280431664389401f80021e4a009c50f0026143200bc28500c9004e03f81948023025401a827d02bd003624b80bc800b00143af84190ec9001600287670ff60082002c185002e0c5401080230eca007c3a9853b0ec6001429884190ad21d7a002c719004600340cb8735002602ac010816705ca158400880fb000a0aa42be8605086a0502006c765001a004a00fc01f002602ac01081670091008e2b080110eca008400983150e32059c01184d1128e0c3c3a880eb0156182419b83f68047005c39a801300461d4c16f8765062a1c6401080fb01561064040844700322092011c7650ac200444d2402182621d9200fc3150e31005e18787508027224437d401182421d9a002c0050e6a1d9437d80470eae003617e83150eaa1c64055800d0a761d4c19b82d91089003626a8920800b1d8c27089250cea181c002812f0e321d5418a80d10ead00162068765000a03fc17e875705c2017c154875f0156107437d4005881a09ec47a840d05ca1bec0b6841d002e1d7a000c74d0226000404281130e9a001400081e9009a1c4c18787f90a8a00a43f583eb061a008a000c74d009a00040898005001a07a40f581d900261fe418981d903d607a400680130ff2141c3f5877d0e261d94008806b062a1d9400687eb0efa) (q (ReplayFast.packedGroup 6 0x4c3a78071006a01f407686348027003c3e787150de600fc20c87ed007a1e5429d84690316005c00987c90045009e043803506460d0c47b816f00f9008e29d807100fa0b343d680e1035617f200bc26f04e6053434c8023002e0f0c11b40198b7e00b2007c7f9005a11bc00f809100f100161728827100e1a9c302882904f6132c214804100b610f4227824310a617a406f85470302010c319800510f900360068019012e003c013840b07e600ca022c1090dfd000e0ba800280670b44001400d801a000a004c0090005009e0f780028047029400140178512000a009c35100050016002859e8023001407e400f871a000a003c4cf0005001624c80038006015c0178005000e1f043e584250e0a000c03280350f9e01ec03b8012800b001c00780570006001401787ec800b000c003800f0fd6019401a802300ea0012007c06b00ae01540018011009200e400981af001e01542e88052801f004402b80130006012401c80770de6013c008801300aa1334011800300ae012401c82e5001e02ac0b381af009603fc2fe86050c06249c4298665101e0114019842f08961194030401388320002008c02300aa017401c8013004e021c035879501720154007802311b600440cf401380ba00e402b8003002e1094009802f001e0b5c0118055035e018c38a80ab06d5004e02b8003005e01542638023091a011c007800300ce014c036854511b613ac00940678046003c026c469032603ac02640178006015c00b800f0046236c350885300ce01a203dc00300ca00d43c282790e0a0ddc1ba83730f9e15142dc8651082100464ea84a30d5a06e411d8607002101b637784250d79009e3c984250dfd001e0118003004e019401a800f088e02dc0368047000e000c017807a80a7014c38a407b804e01ec212871480f71fec011c07b004604c43f5407780ee015203dc131004d019e0018047009e001a013c003008e001c0278003008e001c0168003013603fc0338039008e001c02a802f004e1fe2033c003008e001c00f8337005e1fe443884bc801f011c007405d8006026a011c0570046109402e8003002e000c024842511be174402a40238006008c04d80388047015402e806703e202e40ac802280cf000c0ac801680bb015c00180550262007c00b84eb009e136c07f40198152019a002c005008e001c00c87fb0e1a000c4cd802c8033000c00c80650072011c002806b0fda1c54007803b82ce017200cc047000e000c00c8049007100663f580050e26007c37787cb00320152002c4250076011c00f8007000600b400281ba80d7011c0038003005d00ee0018047000e109400bc02f0ff1003e003802d0007005c20c800f000500de3fd899b0e19003e2a280550b961aa433e86a70cde1a844298677002e13bc24684c70332128c2bf80370c8a04ac128849f04c6089c1dc85b5053e04c2001c08f002e04c400b807b008e001c00780030072109418787ed13ba1c52001c055098e13bc0da864b0cd619cc429882902d201643a38003004a03e2007c047000e00ec01c830f0fda00ec01c8047000e102419b800e80770154263848d0c9619ac33b8037025601fa00bc055011a15142e586a90cfa01ac00b83f9011a00ec2a280550b961a9c33784ef091a131c0cc84a30c8a127c0db826302c900ee00f808d0a8a01542e586ef0f96022a00bc08d0a8a01542e586a90cfa01ac04687eb0dde1f2c00f854500aa172c3508853091a06642518581002e068c0db82630075023e0808054811b011c00387f9061e023412e805511f200e2046c7f9008e001c187808d027a1f2c377801f007201fe13c807f00a902363fc8047000e0c3c046400f80aa12341408551001d02363f5801f00f6015401c81b504f202dc09182a680f701ec02380070106151402a8039036a0662045c6a90cfa1a9c33786a110a619dc2a2805509de1234263853d0afe121c287850d1442022a03dc07b0262023203dc047000e020c03d408d808e0264003407b80aa00e40da8047000e13bc4c6866b10a601642a8807880d3119c07f406781621a5200ac02b0029000e3a380030f19017e16582070591009e0d784cd09d6009a02bc047000f001c3dc40558fea015402b87f700d2023202ac05500be02d402387b7000600943fa40558e96017c02a877b0fea0b9403d405f80be01543bd80570fee1fd444d8711112a023a02fc05f016a01543bd80a70fea011c3db80ad00061ab438881590c0e1fa403887ad0f49017e05380550ef6256c03380a700aa1dec02b87f700be01c43d240b5816a015c3fb8545014e28ec05640b5816a05643fa40b580aa1dec44d8711014e1e4416c82790fd216ac40386a7015b015c42787f6814f00b4033405780ae019a047c4190fd1023609887f480af015c3f484190fe9015e3fa82fd0f4a0224098805500ae021c03d405780aa015c3bd407b884a1c4202ac0550fe90056057801480d310944cd871080ab01a43fb80550f6e020c03d84250e22266c0ac407b80d21fdc02a87b705ee1e942a5808300ca13cc3f484510ad61a9c32380690fee1094077871080d3015418787b680ab0d3c0334053884a1fe2009c6a10d5219dc429867d090e15fc0098580809b06ac2e04007800e106404740078262001c3dd81df000e1eec056876d1472014a003c04d0f6e133c03480ad0eda) (ReplayFast.packedGroup 4 0x1f2c01c87eb05fa03fc13d800f00020b940d384cb04ba0bd403786050c0607840ee85a7105216940508031002226d421a843f0afa138400e400f8072001400182fd01fe0224017813d0fd6222401087930146006a001c003061e0012001c00300161c4c01c803b0fd50036028825d0a25002e0448004800700141a7800300160ab437787cb0e2600e40008469084e02240b380ab001a1214028802f0bfa027a006c4cb08d219743348853019606ac2d488f700b2078407489490aa206f2005c003000a1c4c01c87930e9a078c2658081019601cc2e081928007001400181f10e2600e400f804d0019001600981310ff2004c4428005009211bc00f82f7012203fa002c017001e0d3c2a280190dde1f2c38980390fd602544b386a10d5a19dc42986070b0215fc00a800b0292132c172800511d6024c28f861b035a0d0200cc017001e11443f54017802604f200ac71300020272009c013084a003c00a8715002e27743f640178832004a00ac00f0026106401b40138ff20d4c007c00f084a003c0988083001e00d401680190de61f3c38a8087083211a43f680b3007a0fac3ca853b004e004c0aa80af005600544d6805f01c207640f581110e9e09dc0d3825d09962582009c00f00321c5401a808708321fb43e786f3007a1e5401383eb0166))) (q (ReplayFast.packedGroup 2 0xe0008007000a10942c484190e1a24643c6802911fa184a000c003110a0014187800f0002132c01c87cb0dde001400687eb002202240b4864300121922008c02f0009003e01c8793001a1fac3e586ef010a002a006c41b0005002633e800c800700141878003027a001409f8089005e222400480950dde) (q (ReplayFast.packedGroup 1 0x109420c802f1232002400681a704ba132c005879913ea00ec37f400d8df21ce4362873f0175002600080050b12001c212800312320094005803b0089) (ReplayFast.packedGroup 0 0x2b8005061e00040988001006a000c0028589000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 6 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H4 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h43 h51 h56 h58 h60 h63 h64 h92 h94 h100 h108 h122
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u44 := (R u108 Z2223 108)
  have u115 := (R u51 Z2594 51)
  have u55 := (R u63 (R u56 (R u51 Z2811 51) 56) 63)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u51 Z3010 51) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1002,(R (R Z2141 u44 44) u58 58),Z3566⟩,⟨(R u71 Z365 71),(R u57 Z1248 57),(R (R Z2456 u44 44) u64 64),Z3801⟩,⟨Z549,(R u94 Z1532 94),(R Z2802 u120 120),Z3944⟩,⟨Z795,Z1712,(R (R u63 (R (R Z3233 u55 55) u59 59) 63) u64 64),Z4034⟩⟩,⟨⟨(R u1 Z45 1),(R Z1074 u69 69),(R u108 (R u100 Z2267 100) 108),Z3613⟩,⟨Z443,(R (R Z1310 u30 30) u58 58),(R Z2563 u58 58),Z3873⟩,⟨(R Z625 u5 5),(R u94 Z1550 94),(R u57 Z2928 57),Z3965⟩,⟨Z869,(R u100 Z1867 100),Z3328,Z4056⟩⟩,⟨⟨Z141,(R u71 Z1161 71),Z2339,Z3696⟩,⟨Z472,Z1378,(R (R (R u51 Z2616 51) u55 55) u59 59),Z3897⟩,⟨(R u7 Z713 7),Z1574,(R (R Z3100 u92 92) u122 122),Z3986⟩,⟨Z894,(R u37 Z1913 37),Z3432,Z4085⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u56 Z1197 56),Z2373,Z3760⟩,⟨Z493,Z1405,Z2753,Z3919⟩,⟨Z768,(R (R Z1632 u30 30) u64 64),Z3158,Z4010⟩,⟨(R u51 Z924 51),(R Z2033 u36 36),Z3472,(R Z4127 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1017 u92 92),(R u108 Z2158 108),Z3572⟩,⟨(R u71 Z370 71),(R u57 Z1254 57),Z2485,Z3827⟩,⟨(R Z569 u44 44),(R u94 Z1536 94),(R u56 Z2875 56),Z3949⟩,⟨Z804,(R Z1735 u36 36),Z3303,Z4039⟩⟩,⟨⟨(R u65 Z69 65),Z1080,Z2276,Z3617⟩,⟨Z450,(R (R Z1314 u30 30) u58 58),Z2568,Z3877⟩,⟨(R Z649 u69 69),(R u63 Z1557 63),(R u121 Z2937 121),Z3970⟩,⟨Z876,(R u101 Z1891 101),Z3339,Z4063⟩⟩,⟨⟨Z181,(R u71 Z1172 71),Z2343,Z3712⟩,⟨Z478,(R Z1388 u92 92),(R u51 Z2651 51),Z3902⟩,⟨(R u7 Z725 7),Z1590,(R u57 Z3111 57),Z3992⟩,⟨Z902,Z1957,Z3437,Z4092⟩⟩,⟨⟨(R u71 Z328 71),(R u56 Z1201 56),(R u63 (R u43 Z2388 43) 63),Z3764⟩,⟨(R u43 Z500 43),(R Z1416 u60 60),Z2762,Z3925⟩,⟨Z772,Z1641,(R (R Z3182 u30 30) u64 64),Z4017⟩,⟨Z945,(R Z2061 u120 120),Z3509,Z4134⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1022 u92 92),(R (R (R u43 Z2194 43) u44 44) u59 59),Z3579⟩,⟨(R u1 Z395 1),(R u121 Z1271 121),(R u57 (R u51 Z2499 51) 57),Z3832⟩,⟨Z574,(R u94 Z1540 94),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3954⟩,⟨(R u1 Z817 1),(R u100 Z1754 100),(R (R Z3314 u120 120) u127 127),Z4044⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u94 Z1104 94),(R u101 Z2316 101),Z3632⟩,⟨Z455,Z1346,Z2580,Z3881⟩,⟨Z665,(R u63 Z1563 63),(R u121 Z2941 121),(R Z3977 u60 60)⟩,⟨Z880,(R u101 Z1898 101),Z3382,Z4069⟩⟩,⟨⟨(R u100 Z187 100),(R u56 Z1186 56),Z2348,Z3718⟩,⟨Z483,(R Z1392 u92 92),Z2688,Z3906⟩,⟨(R u71 Z748 71),Z1611,(R u63 (R u57 Z3118 57) 63),Z3999⟩,⟨Z906,(R u37 (R u7 Z1973 7) 37),Z3447,Z4100⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1219,(R u63 (R u43 Z2401 43) 63),Z3780⟩,⟨Z522,(R Z1472 u30 30),(R u56 Z2767 56),(R Z3934 u60 60)⟩,⟨Z776,(R u37 (R u1 Z1666 1) 37),(R u94 Z3188 94),Z4021⟩,⟨Z970,(R u121 Z2096 121),Z3519,(R Z4150 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1044 u5 5),(R u108 (R u100 Z2263 100) 108),Z3596⟩,⟨(R u65 Z415 65),Z1288,Z2541,Z3854⟩,⟨Z602,(R u94 Z1544 94),(R u57 Z2924 57),Z3961⟩,⟨(R u65 Z851 65),(R (R Z1817 u107 107) u115 115),Z3321,Z4051⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u7 Z1132 7),Z2332,Z3665⟩,⟨Z460,(R Z1364 u59 59),(R Z2592 u122 122),Z3885⟩,⟨(R u94 Z695 94),(R u63 Z1568 63),(R (R u121 Z2945 121) u122 122),Z3982⟩,⟨Z884,(R u37 Z1906 37),Z3388,(R Z4076 u60 60)⟩⟩,⟨⟨(R Z269 u5 5),Z1193,Z2362,Z3724⟩,⟨Z487,Z1397,(R Z2722 u55 55),Z3910⟩,⟨Z761,(R (R Z1628 u30 30) u64 64),(R u121 Z3137 121),Z4004⟩,⟨Z917,(R u101 (R u71 Z2000 71) 101),Z3454,Z4119⟩⟩,⟨⟨(R u7 Z341 7),(R u57 Z1239 57),Z2435,Z3786⟩,⟨(R Z544 u107 107),(R u94 Z1528 94),Z2784,Z3940⟩,⟨Z785,(R u101 (R u65 Z1692 65) 101),(R u94 Z3200 94),Z4027⟩,⟨Z995,Z2117,Z3534,(R Z4165 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1003,(R Z2142 u58 58),Z3568⟩,⟨(R u71 Z366 71),(R u57 Z1250 57),(R (R Z2458 u44 44) u64 64),Z3806⟩,⟨Z552,(R u94 Z1533 94),(R Z2803 u120 120),Z3945⟩,⟨Z798,Z1729,(R (R u63 (R Z3234 u59 59) 63) u64 64),Z4035⟩⟩,⟨⟨(R u65 Z63 65),(R Z1075 u69 69),(R u108 Z2268 108),Z3614⟩,⟨Z444,(R (R Z1311 u30 30) u58 58),Z2564,Z3874⟩,⟨Z626,Z1553,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3966⟩,⟨Z871,(R u37 (R Z1888 u5 5) 37),Z3333,Z4058⟩⟩,⟨⟨Z155,(R u71 Z1163 71),Z2340,Z3707⟩,⟨Z473,Z1381,(R (R u51 Z2618 51) u59 59),Z3898⟩,⟨(R u7 Z720 7),Z1580,Z3105,Z3988⟩,⟨Z897,(R u101 Z1934 101),Z3433,Z4086⟩⟩,⟨⟨(R u71 Z319 71),(R u56 Z1198 56),Z2382,Z3761⟩,⟨Z494,Z1406,(R u56 Z2754 56),Z3920⟩,⟨Z769,(R u94 Z1634 94),(R (R Z3179 u58 58) u64 64),Z4011⟩,⟨(R u51 Z926 51),(R u100 Z2048 100),Z3495,Z4128⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1018 u92 92),(R Z2168 u122 122),Z3574⟩,⟨Z386,(R u121 Z1265 121),Z2488,Z3828⟩,⟨(R Z570 u44 44),(R u94 Z1537 94),(R u56 Z2878 56),Z3950⟩,⟨Z806,(R u100 Z1750 100),Z3306,Z4040⟩⟩,⟨⟨(R u65 Z70 65),(R Z1098 u30 30),(R u37 Z2278 37),Z3618⟩,⟨Z452,(R (R Z1338 u92 92) u122 122),Z2573,Z3878⟩,⟨Z652,Z1559,(R u121 Z2938 121),Z3971⟩,⟨Z877,(R u101 Z1892 101),Z3341,Z4065⟩⟩,⟨⟨(R u100 Z183 100),Z1177,Z2344,Z3713⟩,⟨Z480,(R Z1389 u92 92),(R u56 (R u51 Z2654 51) 56),Z3903⟩,⟨(R u71 Z736 71),Z1591,(R u57 Z3112 57),Z3993⟩,⟨Z903,Z1958,Z3439,(R Z4097 u60 60)⟩⟩,⟨⟨(R u71 Z330 71),(R u56 Z1202 56),(R u43 Z2389 43),Z3775⟩,⟨(R u43 Z503 43),Z1447,(R u56 Z2764 56),Z3926⟩,⟨Z773,(R u94 Z1647 94),(R (R Z3183 u30 30) u58 58),Z4018⟩,⟨Z948,(R u57 (R u43 Z2067 43) 57),Z3510,(R Z4137 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1025,(R u108 (R u100 Z2260 100) 108),Z3585⟩,⟨(R u1 Z398 1),(R u121 Z1274 121),(R u57 (R u51 Z2503 51) 57),Z3833⟩,⟨Z577,(R u94 Z1541 94),(R (R u56 (R Z2884 u55 55) 56) u64 64),(R Z3957 u60 60)⟩,⟨(R u1 Z827 1),Z1755,Z3317,(R Z4047 u60 60)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u94 Z1117 94),Z2325,Z3635⟩,⟨Z456,Z1347,(R Z2588 u122 122),Z3882⟩,⟨(R Z673 u30 30),Z1564,(R u121 Z2942 121),Z3978⟩,⟨Z881,(R u101 Z1899 101),Z3384,Z4070⟩⟩,⟨⟨Z261,Z1187,Z2349,Z3719⟩,⟨Z484,Z1393,(R u100 Z2689 100),Z3907⟩,⟨(R u71 Z749 71),Z1614,(R u57 Z3123 57),Z4000⟩,⟨Z910,(R u101 (R u71 Z1988 71) 101),Z3449,Z4114⟩⟩,⟨⟨Z334,Z1225,Z2412,Z3782⟩,⟨Z525,(R u94 Z1475 94),(R u56 Z2768 56),Z3935⟩,⟨Z777,(R u37 (R u1 Z1672 1) 37),(R u94 Z3193 94),Z4023⟩,⟨Z973,(R u121 Z2100 121),Z3524,Z4151⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1046 u5 5),(R u108 (R u100 Z2264 100) 108),Z3609⟩,⟨(R u65 Z424 65),Z1291,Z2557,Z3861⟩,⟨Z605,(R u94 Z1545 94),(R u57 Z2925 57),Z3962⟩,⟨Z859,(R u108 (R u100 Z1859 100) 108),Z3322,Z4052⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u7 Z1135 7),Z2333,Z3670⟩,⟨Z467,(R Z1365 u59 59),(R Z2593 u122 122),Z3886⟩,⟨Z705,(R u63 Z1569 63),(R u121 Z3029 121),Z3983⟩,⟨Z885,(R u37 Z1909 37),Z3390,Z4077⟩⟩,⟨⟨(R Z295 u69 69),Z1194,Z2367,Z3756⟩,⟨Z488,Z1399,(R u101 Z2732 101),Z3913⟩,⟨Z762,(R (R Z1629 u30 30) u64 64),(R u121 Z3138 121),Z4006⟩,⟨Z919,Z2011,Z3456,Z4120⟩⟩,⟨⟨(R u7 Z342 7),(R u57 Z1242 57),Z2439,Z3787⟩,⟨Z546,(R u94 Z1529 94),Z2786,Z3941⟩,⟨Z787,(R u101 (R u65 Z1698 65) 101),(R u94 Z3204 94),Z4028⟩,⟨Z996,Z2126,Z3545,Z996⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1006,(R u108 Z2145 108),Z3569⟩,⟨(R u71 Z368 71),(R u57 Z1251 57),(R (R Z2460 u44 44) u64 64),Z3823⟩,⟨Z558,(R u94 Z1534 94),(R (R (R Z2853 u115 115) u120 120) u127 127),Z3946⟩,⟨Z801,Z1732,(R (R u63 (R (R Z3236 u55 55) u59 59) 63) u64 64),Z4036⟩⟩,⟨⟨(R u65 Z64 65),Z1076,(R u108 (R u100 Z2269 100) 108),Z3615⟩,⟨Z446,(R Z1312 u58 58),(R Z2565 u58 58),Z3875⟩,⟨Z638,Z1554,(R u121 Z2935 121),Z3967⟩,⟨Z873,(R u101 Z1889 101),Z3335,Z4059⟩⟩,⟨⟨Z158,(R u71 Z1167 71),Z2341,Z3708⟩,⟨Z476,Z1385,Z2647,Z3899⟩,⟨(R u7 Z722 7),Z1584,(R u63 (R u57 Z3106 57) 63),Z3989⟩,⟨Z899,(R u101 Z1938 101),Z3434,Z4089⟩⟩,⟨⟨(R u71 Z322 71),Z1199,(R u43 Z2383 43),Z3762⟩,⟨Z496,Z1408,(R u56 Z2755 56),Z3921⟩,⟨Z770,(R u94 Z1635 94),(R (R (R Z3180 u30 30) u58 58) u64 64),(R Z4014 u60 60)⟩,⟨(R u51 Z935 51),(R u100 Z2050 100),Z3500,Z4129⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1020 u92 92),(R (R (R u43 Z2191 43) u44 44) u59 59),Z3575⟩,⟨Z387,(R u121 Z1268 121),(R u57 (R u51 Z2490 51) 57),Z3829⟩,⟨(R Z571 u44 44),(R u94 Z1538 94),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3951⟩,⟨Z809,(R u100 Z1752 100),Z3309,Z4041⟩⟩,⟨⟨(R u65 Z71 65),(R Z1100 u30 30),(R u37 Z2285 37),Z3619⟩,⟨Z453,Z1341,Z2574,Z3879⟩,⟨Z659,(R u63 Z1560 63),(R u121 Z2939 121),Z3973⟩,⟨Z878,(R u101 Z1895 101),Z3351,Z4066⟩⟩,⟨⟨Z184,Z1182,Z2345,Z3715⟩,⟨Z481,(R Z1390 u92 92),(R u56 Z2660 56),Z3904⟩,⟨(R u71 Z739 71),(R Z1603 u127 127),(R u63 (R u57 Z3116 57) 63),(R Z3996 u60 60)⟩,⟨Z904,(R u37 (R u7 Z1962 7) 37),Z3445,(R Z4098 u60 60)⟩⟩,⟨⟨(R u71 Z331 71),Z1203,(R u63 Z2392 63),Z3776⟩,⟨(R u43 Z512 43),(R Z1469 u30 30),(R u56 Z2765 56),Z3928⟩,⟨Z774,(R u94 Z1648 94),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4019⟩,⟨(R Z966 u115 115),(R u57 Z2070 57),Z3512,Z4138⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1028,(R u108 Z2261 108),Z3589⟩,⟨(R u1 Z405 1),(R u121 Z1276 121),(R u121 Z2519 121),Z3835⟩,⟨(R u108 Z579 108),(R u94 Z1542 94),(R (R u56 Z2885 56) u64 64),Z3958⟩,⟨(R u65 Z840 65),Z1758,Z3318,Z4048⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u94 Z1119 94),Z2329,Z3661⟩,⟨Z457,Z1353,(R Z2589 u122 122),Z3883⟩,⟨(R Z675 u30 30),Z1565,(R u121 Z2943 121),Z3980⟩,⟨Z882,(R u101 (R Z1904 u69 69) 101),Z3385,Z4072⟩⟩,⟨⟨Z264,(R u56 Z1189 56),Z2358,Z3721⟩,⟨Z485,Z1395,(R u100 Z2693 100),Z3908⟩,⟨Z758,Z1623,(R u57 Z3124 57),Z4001⟩,⟨Z911,(R u101 (R u71 Z1997 71) 101),Z3451,Z4115⟩⟩,⟨⟨(R u7 Z337 7),(R Z1232 u120 120),(R (R Z2433 u107 107) u127 127),Z3783⟩,⟨Z531,Z1499,Z2770,Z3936⟩,⟨Z778,(R u37 (R u1 Z1677 1) 37),(R u94 Z3194 94),Z4024⟩,⟨Z992,(R u121 Z2109 121),Z3528,(R Z4155 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z1070 u69 69),(R u108 Z2265 108),Z3610⟩,⟨Z436,Z1302,Z2560,Z3866⟩,⟨Z609,(R u94 Z1546 94),(R u57 Z2926 57),Z3963⟩,⟨Z864,(R u108 (R u100 Z1861 100) 108),Z3325,Z4054⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u7 Z1137 7),Z2335,Z3689⟩,⟨Z469,(R Z1366 u59 59),(R u51 Z2597 51),Z3895⟩,⟨(R u7 Z707 7),(R u63 Z1571 63),(R u108 Z3084 108),Z3984⟩,⟨Z891,(R u37 Z1910 37),Z3408,Z4082⟩⟩,⟨⟨(R Z298 u69 69),(R u56 Z1195 56),Z2368,Z3758⟩,⟨Z489,Z1400,(R u101 Z2736 101),Z3914⟩,⟨Z764,(R (R Z1630 u30 30) u64 64),(R u121 Z3149 121),Z4007⟩,⟨(R u51 Z921 51),(R u56 Z2025 56),Z3458,Z4121⟩⟩,⟨⟨(R u7 Z343 7),(R u57 Z1244 57),Z2444,Z3789⟩,⟨Z547,(R u94 Z1530 94),Z2796,Z3942⟩,⟨Z790,(R u101 (R u65 Z1703 65) 101),(R Z3205 u122 122),(R Z4031 u60 60)⟩,⟨Z997,(R (R Z2138 u44 44) u58 58),Z3563,Z997⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1008,(R u108 Z2154 108),Z3570⟩,⟨(R u71 Z369 71),(R u57 Z1253 57),(R (R Z2461 u44 44) u64 64),Z3826⟩,⟨(R Z568 u44 44),(R u94 Z1535 94),(R (R (R Z2857 u115 115) u120 120) u127 127),Z3947⟩,⟨Z803,(R Z1734 u36 36),Z3302,Z4037⟩⟩,⟨⟨(R u65 Z68 65),Z1077,(R u108 (R Z2272 u107 107) 108),Z3616⟩,⟨Z447,(R (R Z1313 u30 30) u58 58),(R Z2566 u58 58),Z3876⟩,⟨(R Z647 u69 69),Z1556,(R u121 Z2936 121),Z3969⟩,⟨Z875,(R u101 Z1890 101),Z3337,(R Z4062 u60 60)⟩⟩,⟨⟨(R Z164 u36 36),(R u71 Z1169 71),Z2342,Z3710⟩,⟨Z477,Z1387,(R u56 (R u51 Z2648 51) 56),Z3900⟩,⟨(R u7 Z723 7),Z1585,(R u57 Z3110 57),Z3990⟩,⟨Z901,(R u101 Z1939 101),Z3436,Z4090⟩⟩,⟨⟨(R u71 Z327 71),(R u56 Z1200 56),(R u63 Z2385 63),Z3763⟩,⟨Z499,Z1411,Z2758,Z3922⟩,⟨Z771,(R u94 Z1636 94),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4015⟩,⟨Z938,(R u100 Z2055 100),Z3501,Z4133⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1021 u92 92),(R (R (R u43 Z2193 43) u44 44) u59 59),Z3578⟩,⟨(R u1 Z392 1),(R u121 Z1270 121),(R u57 Z2493 57),Z3830⟩,⟨(R Z572 u44 44),(R u94 Z1539 94),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3953⟩,⟨(R u1 Z814 1),(R u100 Z1753 100),(R (R Z3311 u120 120) u127 127),Z4043⟩⟩,⟨⟨Z88,(R Z1102 u30 30),(R u37 Z2291 37),Z3620⟩,⟨Z454,Z1344,Z2577,Z3880⟩,⟨Z663,(R u63 Z1562 63),(R u121 Z2940 121),Z3974⟩,⟨Z879,(R u101 Z1896 101),Z3375,Z4068⟩⟩,⟨⟨(R u100 Z186 100),Z1184,Z2346,Z3716⟩,⟨Z482,(R Z1391 u92 92),(R u100 Z2687 100),Z3905⟩,⟨(R u71 Z742 71),Z1606,(R u63 (R u57 Z3117 57) 63),Z3997⟩,⟨Z905,(R u37 (R u7 Z1971 7) 37),Z3446,Z4099⟩⟩,⟨⟨(R u71 Z332 71),Z1213,(R u63 (R u43 Z2394 43) 63),Z3778⟩,⟨Z514,(R Z1470 u30 30),(R u56 Z2766 56),(R Z3933 u60 60)⟩,⟨Z775,(R Z1657 u92 92),Z3186,Z4020⟩,⟨(R Z969 u115 115),(R u57 Z2074 57),Z3515,Z4147⟩⟩⟩,⟨⟨⟨Z35,Z1032,(R u108 Z2262 108),Z3591⟩,⟨Z410,(R u121 Z1277 121),(R u121 Z2523 121),Z3837⟩,⟨(R Z593 u92 92),(R u94 Z1543 94),(R u57 Z2923 57),Z3960⟩,⟨(R u65 Z849 65),Z1765,Z3319,Z4050⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1125,Z2330,Z3663⟩,⟨Z459,(R Z1363 u59 59),(R Z2591 u122 122),Z3884⟩,⟨(R Z678 u30 30),(R u63 Z1566 63),(R u121 Z2944 121),Z3981⟩,⟨Z883,Z1905,Z3386,Z4073⟩⟩,⟨⟨Z267,(R u56 Z1191 56),Z2361,Z3722⟩,⟨Z486,Z1396,(R u37 Z2710 37),Z3909⟩,⟨Z759,(R Z1627 u30 30),(R u121 Z3136 121),Z4002⟩,⟨Z915,(R u101 (R u71 Z1999 71) 101),Z3452,Z4118⟩⟩,⟨⟨(R u7 Z339 7),Z1235,(R (R Z2434 u107 107) u127 127),Z3784⟩,⟨(R Z541 u107 107),(R u94 Z1527 94),Z2771,Z3939⟩,⟨Z780,(R u37 (R u1 Z1678 1) 37),(R u94 Z3199 94),Z4025⟩,⟨Z994,(R Z2112 u107 107),Z3531,Z4156⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1073 u69 69),(R u108 (R u100 Z2266 100) 108),Z3611⟩,⟨Z440,(R Z1309 u30 30),(R Z2562 u58 58),Z3868⟩,⟨(R Z621 u5 5),(R u94 Z1547 94),(R u57 Z2927 57),Z3964⟩,⟨Z866,(R u108 (R u100 Z1864 100) 108),Z3327,Z4055⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u7 Z1146 7),Z2336,Z3691⟩,⟨Z470,(R Z1367 u59 59),(R (R (R u51 Z2615 51) u55 55) u59 59),Z3896⟩,⟨(R u7 Z710 7),(R u63 Z1572 63),(R u108 Z3095 108),Z3985⟩,⟨Z892,(R u37 Z1912 37),Z3422,Z4084⟩⟩,⟨⟨(R u7 Z304 7),Z1196,Z2372,Z3759⟩,⟨Z492,Z1402,Z2748,Z3918⟩,⟨Z765,(R Z1631 u64 64),(R Z3155 u127 127),Z4008⟩,⟨Z922,(R u56 Z2031 56),Z3469,(R Z4126 u60 60)⟩⟩,⟨⟨(R u7 Z344 7),(R u57 Z1245 57),Z2450,Z3791⟩,⟨Z548,(R u94 Z1531 94),Z2797,Z3943⟩,⟨Z794,(R u101 (R u65 Z1704 65) 101),(R (R u63 (R (R Z3232 u55 55) u59 59) 63) u64 64),Z4032⟩,⟨Z999,(R (R Z2140 u44 44) u58 58),Z3564,Z999⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
