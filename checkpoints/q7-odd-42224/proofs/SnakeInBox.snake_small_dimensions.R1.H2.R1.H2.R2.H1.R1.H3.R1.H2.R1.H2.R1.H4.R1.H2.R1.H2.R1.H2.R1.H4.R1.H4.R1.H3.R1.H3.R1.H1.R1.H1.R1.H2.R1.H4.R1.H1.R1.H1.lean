import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2446918 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 125354526933016) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875314855) (lf 14027432077) (lf 140203773485231)) (node (node (lf 647215) (lf 109963377180726) (lf 647215) (lf 647215)) (lf 3959857203) (lf 135804653068439) (lf 2056315)) (node (node (lf 84023517546408279781031942) (lf 126458199326806) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 105016045559979) (lf 139103322218709) (lf 3375385)) (node (lf 2080595991) (lf 1728707) (lf 1099005867797004484) (lf 3457381))) (node (node (node (lf 10000343173) (lf 125354795368476) (lf 10000343173) (lf 10000343173)) (lf 92919941079177) (lf 15101206733) (lf 1007667)) (node (node (lf 9731940489) (lf 123157785346106) (lf 9731940489) (lf 9731940489)) (lf 1482805) (lf 5973401625) (lf 14020088513050138345532)) (node (lf 10330320810210796666888) (lf 103916399665325) (lf 105784551419033653416149022) (lf 3326257)) (node (lf 15235063971) (lf 7822338331541218279556) (lf 9076870068535266394310) (lf 3252619))) (node (node (node (lf 1368199) (lf 126455112319016) (lf 1368199) (lf 1368199)) (lf 129204227498147) (lf 14430134419) (lf 2056371)) (node (node (lf 29139004465171) (lf 16912449603) (lf 29139004465171) (lf 29139004465171)) (lf 1499191) (lf 119311441666201) (lf 1148555360443678942)) (node (lf 32437673631771) (lf 1564735) (lf 6510321745) (lf 3350935)) (node (lf 125905424130211) (lf 99135754491495030974873608) (lf 7047028777) (lf 12483354682))) (node (node (node (lf 110512261177481) (lf 17047060606) (lf 110512261177481) (lf 110512261177481)) (lf 1433647) (lf 9003002018649834406036) (lf 974903)) (node (node (lf 99516071190661) (lf 14362992726) (lf 99516071190661) (lf 99516071190661)) (lf 9076653868811560468630) (lf 16846151899) (lf 3482023)) (node (lf 85837127663781805736280084) (lf 140200551866527) (lf 15504023779) (lf 3375445)) (node (lf 8412490009117514285188) (lf 647245) (lf 15772442795) (lf 16912539772)))) (node (node (node (node (lf 1597573) (lf 92369446043676) (lf 1597573) (lf 1597573)) (lf 6715398561535624495238) (lf 990906280989720716) (lf 15973810384)) (node (node (lf 1433745) (lf 117659958689846) (lf 1433745) (lf 1433745)) (lf 3691405347) (lf 9076770979996205891734) (lf 16980599019)) (node (node (lf 118208171548823) (lf 126458870415456) (lf 118208171548823) (lf 118208171548823)) (lf 9224227824150620029082) (lf 139103322218653) (lf 3195163)) (node (lf 14966579355) (lf 55531042054213) (lf 1099004218327990436) (lf 3408231))) (node (node (node (lf 11074117765) (lf 11544100904) (lf 11074117765) (lf 11074117765)) (lf 128105521160329) (lf 123709085524113) (lf 13651140118577370775602)) (node (node (lf 1543675923) (lf 139650460008506) (lf 1543675923) (lf 1543675923)) (lf 1387137825643986964) (lf 5973385289) (lf 139105000128700)) (node (lf 101715094462613) (lf 139100906021021) (lf 140202833862871) (lf 3473717)) (node (lf 15235113123) (lf 56630687899719) (lf 9076870068535266164902) (lf 3416479))) (node (node (node (lf 40134925950981) (lf 12215222326) (lf 40134925950981) (lf 40134925950981)) (lf 129205167055019) (lf 12544200349672429731908) (lf 9224480056518695862450)) (node (node (lf 29139004465157) (lf 13422420040) (lf 29139004465157) (lf 29139004465157)) (lf 11437512784544503578646) (lf 123709622395033) (lf 1148553160883421374)) (node (lf 102815008792731) (lf 11732696719070564040734) (lf 123710025212113) (lf 3211591)) (node (lf 99517413531813) (lf 114912455614661) (lf 15638257865) (lf 1105999))) (node (node (node (lf 7379454313395251101828) (lf 109963242962996) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 4228243495) (lf 1761367) (lf 7986798647)) (node (node (lf 117108525670533) (lf 16912449615) (lf 117108525670533) (lf 117108525670533)) (lf 12416639145) (lf 9224371956933029675162) (lf 3178761)) (node (lf 121506572230797) (lf 12819341497) (lf 15504007331) (lf 3539285)) (node (lf 1368103) (lf 1695949) (lf 68726792429645) (lf 92369177608216)))) (node (node (node (node (lf 1597587) (lf 102265050841116) (lf 1597587) (lf 1597587)) (lf 1384489) (lf 909391) (lf 15973810384)) (node (node (lf 1433759) (lf 138550679928886) (lf 1433759) (lf 1433759)) (lf 12148170915) (lf 53332287348821) (lf 17114816731)) (node (node (lf 118209782145171) (lf 138553766936676) (lf 118209782145171) (lf 118209782145171)) (lf 33539064504349) (lf 139103053652125) (lf 3375401)) (node (lf 18144022470681) (lf 117111747322053) (lf 108203214782563847118798886) (lf 3539303))) (node (node (node (lf 13221798021) (lf 13087604776) (lf 13221798021) (lf 13221798021)) (lf 1044936279962468488) (lf 1728595) (lf 2007251)) (node (node (lf 10403094675) (lf 14227767363) (lf 10403094675) (lf 10403094675)) (lf 101716973625493) (lf 6510288921) (lf 139104597278908)) (node (lf 119309428007049) (lf 12684992669) (lf 122610245099679) (lf 3408183)) (node (lf 55528088969251) (lf 8486430125394151096454) (lf 57731273498697) (lf 10201653272))) (node (node (node (lf 79791760605864921497911300) (lf 1409103) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1053944579064422562) (lf 12544200349672429617172) (lf 16443547861)) (node (node (lf 99516071190675) (lf 123158724870216) (lf 99516071190675) (lf 99516071190675)) (lf 105015777091735) (lf 1008925627905540248) (lf 1024097)) (node (lf 120409073885339) (lf 17114325179) (lf 123709958095056) (lf 3408201)) (node (lf 125906229469349) (lf 119310502109321) (lf 15638241449) (lf 14362001415))) (node (node (node (lf 112711552868493) (lf 117659824472116) (lf 112711552868493) (lf 112711552868493)) (lf 16040452267) (lf 103367511432038939215151174) (lf 17114783927)) (node (node (lf 7822230218758660702340) (lf 117661971955796) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12416622745) (lf 68725718556701) (lf 3211535)) (node (lf 121508719730829) (lf 1556664) (lf 57731139264581) (lf 3539287)) (node (lf 56628540153895) (lf 1794243) (lf 13503584176538449985582) (lf 102264782405656)))) (node (node (node (node (lf 1409359877) (lf 13892812828) (lf 1409359877) (lf 1409359877)) (lf 10920940892388331929636) (lf 1958095) (lf 974931)) (node (node (lf 1140957193) (lf 12482895930) (lf 1140957193) (lf 1140957193)) (lf 12282388627) (lf 6510288983) (lf 2072701)) (node (node (lf 7896026205551422750854) (lf 139654889193596) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12685107381) (lf 9298167940976811278492) (lf 3244331)) (node (lf 2617548835) (lf 125907571875973) (lf 128108608413863) (lf 3482023))) (node (node (node (lf 319495) (lf 116559507521576) (lf 319495) (lf 319495)) (lf 96218878664867) (lf 14430150867) (lf 2023635)) (node (node (lf 12013756563) (lf 15033983072) (lf 12013756563) (lf 12013756563)) (lf 9002857885867424759956) (lf 119311441764553) (lf 140204578824415)) (node (lf 7969822186296669536392) (lf 139100905971885) (lf 9371954918371161129118) (lf 3359035)) (node (lf 55528088969221) (lf 48933166964745) (lf 57731273269289) (lf 1409159))) (node (node (node (lf 110511187370117) (lf 15033794656) (lf 110511187370117) (lf 110511187370117)) (lf 103365704237220) (lf 134704738771093) (lf 2023543)) (node (node (lf 117110136283283) (lf 139651399532616) (lf 117110136283283) (lf 117110136283283)) (lf 9076653869361651925158) (lf 14832853203) (lf 3260675)) (node (lf 981871590655615122) (lf 17114325167) (lf 6913040483) (lf 3244363)) (node (lf 125905692565637) (lf 7969930299079227113608) (lf 7449976939) (lf 15301640199))) (node (node (node (lf 918828891648401540) (lf 138550545711156) (lf 918828891648401540) (lf 918828891648401540)) (lf 1071961176664260774) (lf 122610110881991) (lf 1144050110474928310)) (node (node (lf 30238650343447) (lf 138552693194836) (lf 30238650343447) (lf 30238650343447)) (lf 1531963) (lf 139103053766869) (lf 3162391)) (node (lf 990895282651873420) (lf 680003) (lf 13134568226422339960868) (lf 3490145)) (node (lf 100616656707747) (lf 7315529805) (lf 17114718439) (lf 13892780056))))) (node (node (node (node (node (lf 1106053) (lf 126454038577176) (lf 1106053) (lf 1106053)) (lf 127005338427555) (lf 14832738501) (lf 140203773452463)) (node (node (lf 9961593105864873607174) (lf 12214460470) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3557187619) (lf 9076798002144061571270) (lf 8389615675)) (node (node (lf 100615582834835) (lf 138552827412566) (lf 100615582834835) (lf 100615582834835)) (lf 105015911211163) (lf 123709890928797) (lf 3408153)) (node (lf 4228112407) (lf 1859779) (lf 1099005867797004452) (lf 3506533))) (node (node (node (lf 11074084997) (lf 126454307012636) (lf 11074084997) (lf 11074084997)) (lf 128104447402149) (lf 123709085556881) (lf 811091)) (node (node (lf 14026940557) (lf 125356808634426) (lf 14026940557) (lf 14026940557)) (lf 11363464594523139899412) (lf 53332287332425) (lf 139105067049149)) (node (lf 10330573015638421454868) (lf 103916399665309) (lf 123710025195735) (lf 3375413)) (node (lf 11476983971) (lf 8412634141899923931268) (lf 9076870068535266394278) (lf 3449251))) (node (node (node (lf 1630343) (lf 138549740404776) (lf 1630343) (lf 1630343)) (lf 129205167038635) (lf 1744981) (lf 1859795)) (node (node (lf 29139004497941) (lf 16913031292) (lf 29139004497941) (lf 29139004497941)) (lf 34638307680279) (lf 123709622493385) (lf 1148555360443678910)) (node (lf 32437539397651) (lf 34638576148527) (lf 6510288929) (lf 3547567)) (node (lf 99517413499043) (lf 99135754527523827993837576) (lf 15638257893) (lf 1597575))) (node (node (node (lf 110512261243017) (lf 100067638165556) (lf 110512261243017) (lf 110512261243017)) (lf 3288719403) (lf 9002984002601856041108) (lf 8523800679)) (node (node (lf 117108257235077) (lf 15033172047) (lf 117108257235077) (lf 117108257235077)) (lf 12416639157) (lf 14967070875) (lf 3514795)) (node (lf 85837127663781805736280076) (lf 140200551833775) (lf 15772459235) (lf 3391829)) (node (lf 8412526037914533249156) (lf 745551) (lf 16846250155) (lf 17046683655)))) (node (node (node (node (lf 1204359) (lf 11544002588) (lf 1204359) (lf 1204359)) (lf 8486285992611741450374) (lf 663631) (lf 1949928)) (node (node (lf 1695889) (lf 123157516910646) (lf 1695889) (lf 1695889)) (lf 3691405331) (lf 9076798002144061472918) (lf 16980599003)) (node (node (lf 118209782161559) (lf 138553498501216) (lf 118209782161559) (lf 118209782161559)) (lf 9224227824150619963546) (lf 139103053717709) (lf 3490077)) (node (lf 12819095703) (lf 55530236715013) (lf 1099005867796758692) (lf 3424615))) (node (node (node (lf 13221601413) (lf 98967321215016) (lf 13221601413) (lf 13221601413)) (lf 828755251310133384) (lf 14027399313) (lf 2023669)) (node (node (lf 1812127763) (lf 13422362691) (lf 1812127763) (lf 1812127763)) (lf 11363464594523139899412) (lf 48933972287513) (lf 1139548161054572732)) (node (lf 101715094462601) (lf 12685058221) (lf 123710025162911) (lf 3506485)) (node (lf 8338730055520019054755) (lf 98530627489893313900199942) (lf 9076870067985174806694) (lf 3441021))) (node (node (node (lf 40134926016521) (lf 12483657786) (lf 40134926016521) (lf 40134926016521)) (lf 129205167022243) (lf 12544200349672429731860) (lf 16980549861)) (node (node (lf 46731190509573) (lf 13893173320) (lf 46731190509573) (lf 46731190509573)) (lf 11437512780695877238806) (lf 1008925627905638600) (lf 1040509)) (node (lf 120407194837147) (lf 12819325111) (lf 123709890961617) (lf 3260743)) (node (lf 95119098552453) (lf 110514274869385) (lf 15638257833) (lf 1695879))) (node (node (node (lf 1155085) (lf 12080242740) (lf 1155085) (lf 1155085)) (lf 7449600047) (lf 48934106587207) (lf 7986667575)) (node (node (lf 117110136348821) (lf 16913129596) (lf 117110136348821) (lf 117110136348821)) (lf 12416639129) (lf 1810525) (lf 3211529)) (node (lf 103914386137229) (lf 12752224440) (lf 15772442787) (lf 3359063)) (node (lf 30239321546787) (lf 1794253) (lf 1957999) (lf 11543969816)))) (node (node (node (node (lf 1597603) (lf 13087506460) (lf 1597603) (lf 1597603)) (lf 22542605918217) (lf 1712335) (lf 1900752)) (node (node (lf 1695919) (lf 139650191573046) (lf 1695919) (lf 1695919)) (lf 12148170899) (lf 48934106603593) (lf 17114816699)) (node (node (lf 118209782210711) (lf 139653278580836) (lf 118209782210711) (lf 118209782210711)) (lf 68723570860085) (lf 9298167940976811344076) (lf 3408169)) (node (lf 18143888220177) (lf 125907840344261) (lf 108203214755541699262988326) (lf 3285391))) (node (node (node (lf 1105927) (lf 109962437656616) (lf 1105927) (lf 1105927)) (lf 1044936279962452104) (lf 5839167571) (lf 2007219)) (node (node (lf 12013707411) (lf 14228676692) (lf 12013707411) (lf 12013707411)) (lf 103915996881045) (lf 5973286937) (lf 2089087)) (node (lf 828746454143238280) (lf 16980091053) (lf 140202699612319) (lf 3424567)) (node (lf 55528894275619) (lf 8486466157489704943750) (lf 57731273498665) (lf 10470088732))) (node (node (node (lf 84122371432581) (lf 1695916) (lf 84122371432581) (lf 84122371432581)) (lf 95119232770189) (lf 121510330785941) (lf 16443547829)) (node (node (lf 117108257235091) (lf 125357748158536) (lf 117108257235091) (lf 117108257235091)) (lf 105015642742935) (lf 1008925627771322520) (lf 3195139)) (node (lf 102815008776339) (lf 12819292335) (lf 123709958062288) (lf 3490121)) (node (lf 125905424130181) (lf 128106595131529) (lf 128108474212521) (lf 14362402902))) (node (node (node (lf 95118293049477) (lf 123157382692916) (lf 95118293049477) (lf 95118293049477)) (lf 12819226791) (lf 103367511432038939215151126) (lf 16577781975)) (node (node (lf 7822230220957683957892) (lf 123159530176596) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 101716973658265) (lf 123709890978005) (lf 3244303)) (node (lf 846763051944411276) (lf 1540280) (lf 59930430971973) (lf 3277145)) (node (lf 30239724199971) (lf 1925315) (lf 16040943847) (lf 13087473688)))) (node (node (node (node (lf 2483101701) (lf 116558702215196) (lf 2483101701) (lf 2483101701)) (lf 10920940888539839889416) (lf 1712209) (lf 974899)) (node (node (lf 2214731785) (lf 13893058618) (lf 2214731785) (lf 2214731785)) (lf 12550824099) (lf 53332287348761) (lf 8389615725)) (node (lf 1253401) (lf 12685107373) (lf 9298154428528259072156) (lf 3309867)) (node (lf 11208532131) (lf 125908377247941) (lf 131407143526599) (lf 3359091))) (node (node (node (lf 581639) (lf 117659019165736) (lf 581639) (lf 581639)) (lf 102816082665643) (lf 14698586323) (lf 2023603)) (node (node (lf 7748434236364146507923) (lf 15301640259) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 9002839869819446395028) (lf 119311441764505) (lf 140204578693311)) (node (lf 972878684850667656) (lf 139100905971869) (lf 9371950412022486253726) (lf 3391803)) (node (lf 55528894275589) (lf 48933166948361) (lf 7047258185) (lf 12080701492))) (node (node (node (lf 110512261111941) (lf 15302230116) (lf 110512261111941) (lf 110512261111941)) (lf 95119165653132) (lf 121510330671253) (lf 1040503)) (node (node (lf 86321931657349) (lf 14227767375) (lf 86321931657349) (lf 86321931657349)) (lf 9076653869361651925142) (lf 16846135515) (lf 3326211)) (node (lf 981886983952629915) (lf 17114325151) (lf 7181475939) (lf 3293515)) (node (lf 125906229436549) (lf 8560262138234951729288) (lf 16040943843) (lf 15301927012))) (node (node (node (lf 918828892453707908) (lf 139650057355316) (lf 918828892453707908) (lf 918828892453707908)) (lf 167129056133136) (lf 122610110881943) (lf 974953)) (node (node (lf 47832447000599) (lf 139652204838996) (lf 47832447000599) (lf 47832447000599)) (lf 94902964506261946789871642) (lf 121510733455517) (lf 3211543)) (node (lf 990895282651824268) (lf 811075) (lf 128108474425541) (lf 3514795)) (node (lf 127004935774371) (lf 7315497029) (lf 16040911023) (lf 116558433779736))))) (node (node (node (node (node (lf 1204357) (lf 138548666662936) (lf 1204357) (lf 1204357)) (lf 127005875298467) (lf 13758931085) (lf 9372022478413690945710)) (node (node (lf 1187975) (lf 13893025846) (lf 1187975) (lf 1187975)) (lf 3557187603) (lf 8191327264458147414166) (lf 8523833403)) (node (node (lf 118207768879251) (lf 139652339056726) (lf 118207768879251) (lf 118207768879251)) (lf 7010609527555859234970) (lf 139103322218701) (lf 3490073)) (node (lf 10671579287) (lf 1613893) (lf 1044961022799544484) (lf 3539301))) (node (node (node (lf 13221568645) (lf 138548935098396) (lf 13221568645) (lf 13221568645)) (lf 101716168319113) (lf 14027432081) (lf 811059)) (node (node (lf 14026940553) (lf 126456320278586) (lf 14026940553) (lf 14026940553)) (lf 1387141674136125476) (lf 6510288981) (lf 139104664395965)) (node (lf 10330573011789929414664) (lf 139100906021045) (lf 140202833862875) (lf 3391797)) (node (lf 12013854883) (lf 8412670172895966150788) (lf 8781695141208057757862) (lf 3187075))) (node (node (node (lf 1122313) (lf 139649252048936) (lf 1122313) (lf 1122313)) (lf 102816082649251) (lf 48933972369477) (lf 1859763)) (node (node (lf 46731190542357) (lf 17046683715) (lf 46731190542357) (lf 46731190542357)) (lf 11437260579116744491030) (lf 123709622493337) (lf 1148555360443547838)) (node (lf 50031738724379) (lf 34638576148511) (lf 106389051217826615441096736) (lf 3178821)) (node (lf 125905692565667) (lf 99135754527527676485877768) (lf 128108608659657) (lf 13422362631))) (node (node (node (lf 6198790635083801870468) (lf 102266661453876) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3288719399) (lf 9003002017000365523092) (lf 8523800631)) (node (node (lf 117110136316053) (lf 15034081376) (lf 117110136316053) (lf 117110136316053)) (lf 101717107974313) (lf 14698569883) (lf 3547567)) (node (lf 85837127663781805736230924) (lf 140200551833759) (lf 15369789603) (lf 3473749)) (node (lf 8412526040113556504708) (lf 876623) (lf 1126030764498763946) (lf 17046757502)))) (node (node (node (node (lf 1335431) (lf 98966515908636) (lf 1335431) (lf 1335431)) (lf 8486322024707362447494) (lf 647239) (lf 15973810384)) (node (node (lf 1302663) (lf 125356540198966) (lf 1302663) (lf 1302663)) (lf 12282405043) (lf 9076798001593970114710) (lf 16980598971)) (node (node (lf 100615985488019) (lf 139653010145376) (lf 100615985488019) (lf 100615985488019)) (lf 9224218816401005428890) (lf 121510330736797) (lf 3178785)) (node (lf 14966579351) (lf 55531042021381) (lf 1892455) (lf 3457383))) (node (node (node (lf 11074183301) (lf 100066832859176) (lf 11074183301) (lf 11074183301)) (lf 1044936279962468516) (lf 15101206673) (lf 2056437)) (node (node (lf 5570224147) (lf 13423370312) (lf 5570224147) (lf 5570224147)) (lf 1387141674136010772) (lf 5973385241) (lf 139104999932092)) (node (lf 119309428007063) (lf 12685058205) (lf 140202833862815) (lf 3522869)) (node (lf 1351717) (lf 127008023060679) (lf 1908841) (lf 3383707))) (node (node (node (lf 40134926082057) (lf 1597612) (lf 40134926082057) (lf 40134926082057)) (lf 837765199746654370) (lf 12544182333624451366932) (lf 16980549845)) (node (node (lf 46732801187861) (lf 116561655005256) (lf 46732801187861) (lf 46732801187861)) (lf 11437512784544503480342) (lf 1008925627905638552) (lf 8523849825)) (node (lf 102814874558611) (lf 12819325103) (lf 1013431976714764496) (lf 3342663)) (node (lf 125905692598437) (lf 128106595147913) (lf 128108608430249) (lf 14227767303))) (node (node (node (lf 95117487743109) (lf 13893009460) (lf 95117487743109) (lf 95117487743109)) (lf 11745452199) (lf 48934106587159) (lf 17114783975)) (node (node (lf 117110136283269) (lf 17046683727) (lf 117110136283269) (lf 117110136283269)) (lf 101717107875993) (lf 68725987057749) (lf 3227913)) (node (lf 121506572181645) (lf 12752224440) (lf 8634112179769926238370) (lf 3408215)) (node (lf 30239724216359) (lf 1925325) (lf 69826438324327) (lf 98966247473176)))) (node (node (node (node (lf 873787397950718084) (lf 109961632350236) (lf 873787397950718084) (lf 873787397950718084)) (lf 57727112241161) (lf 1695943) (lf 1007735)) (node (node (lf 927837191354318982) (lf 13087752250) (lf 927837191354318982) (lf 927837191354318982)) (lf 12550856883) (lf 5973401685) (lf 16846250171)) (node (node (lf 6715326495144419672198) (lf 138553901154406) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 68723570860061) (lf 8265136760400524181660) (lf 3457321)) (node (lf 53328528777241) (lf 125908377215173) (lf 108203214782563847118569510) (lf 3309935))) (node (node (node (lf 73735) (lf 11274936360) (lf 73735) (lf 73735)) (lf 1400875) (lf 5704933395) (lf 2056439)) (node (node (lf 10403111059) (lf 14362001475) (lf 10403111059) (lf 10403111059)) (lf 6936804533563976614036) (lf 103971162662587912732344344) (lf 8523735103)) (node (lf 972861642219094152) (lf 16980091037) (lf 140202699579551) (lf 3473719)) (node (lf 29139809902597) (lf 1646665) (lf 7047274569) (lf 11275395112))) (node (node (node (lf 92918464454789) (lf 14228488276) (lf 92918464454789) (lf 92918464454789)) (lf 103915460010125) (lf 121510599237829) (lf 16443416757)) (node (node (lf 99516339626131) (lf 126457259802696) (lf 99516339626131) (lf 99516339626131)) (lf 135802505322647) (lf 6107586587) (lf 3227907)) (node (lf 120407194820755) (lf 12819292319) (lf 123709823844560) (lf 3539273)) (node (lf 99517413499013) (lf 128107668971721) (lf 15638012073) (lf 15033171975))) (node (node (node (lf 112711552966797) (lf 125356405981236) (lf 112711552966797) (lf 112711552966797)) (lf 16040452263) (lf 103367511405016791359471638) (lf 16577781943)) (node (node (lf 1237015) (lf 125358553464916) (lf 1237015) (lf 1237015)) (lf 12416524441) (lf 139103322218715) (lf 3293455)) (node (lf 990878240020267148) (lf 565315) (lf 13134568226422340206628) (lf 3244383)) (node (lf 88859811084653856798556166) (lf 1925339) (lf 17114718443) (lf 109961363914776)))) (node (node (node (node (lf 4630585349) (lf 117658213859356) (lf 4630585349) (lf 4630585349)) (lf 10920940892388331929608) (lf 123709085556937) (lf 1007715)) (node (node (lf 3288473609) (lf 116560715481146) (lf 3288473609) (lf 3288473609)) (lf 12550824083) (lf 5973401673) (lf 8389501021)) (node (lf 48929945346069) (lf 12685107357) (lf 9298167940976408625308) (lf 3178801)) (node (lf 11476967587) (lf 125907840311429) (lf 135805726941383) (lf 3391859))) (node (node (node (lf 1122439) (lf 123156577386536) (lf 1122439) (lf 1122439)) (lf 129204361732267) (lf 14295916691) (lf 2056419)) (node (node (lf 1220629) (lf 15302418532) (lf 1220629) (lf 1220629)) (lf 9002857884217955877012) (lf 123709622509769) (lf 140204310388959)) (node (lf 972878684850651272) (lf 139100905906333) (lf 1843297) (lf 3440955)) (node (lf 95119098552483) (lf 57729259970569) (lf 7047258153) (lf 12214255623))) (node (node (node (lf 92919001391241) (lf 15436447846) (lf 92919001391241) (lf 92919001391241)) (lf 103365704237196) (lf 9003002018649834406084) (lf 974951)) (node (node (lf 99516339658901) (lf 14228774996) (lf 99516339658901) (lf 99516339658901)) (lf 9076626847213796245654) (lf 14832853147) (lf 3350935)) (node (lf 981886983952621714) (lf 140200551866551) (lf 7181492323) (lf 3195219)) (node (lf 6641602578041397330052) (lf 8560262142083443769480) (lf 16846282987) (lf 15436144742))) (node (node (node (lf 647185) (lf 102266795671606) (lf 647185) (lf 647185)) (lf 1466419) (lf 135804250415255) (lf 860249)) (node (node (lf 47832447049751) (lf 123159664394326) (lf 47832447049751) (lf 47832447049751)) (lf 94905178124558541550665770) (lf 139103053766813) (lf 3277079)) (node (lf 2214846487) (lf 1614019) (lf 125909316706469) (lf 3375461)) (node (lf 100617059377319) (lf 14027432133) (lf 17114718383) (lf 117657945423896))))) (node (node (node (node (node (lf 1335429) (lf 139648178307096) (lf 1335429) (lf 1335429)) (lf 127005875364007) (lf 14832738445) (lf 16040927441)) (node (node (lf 1302673) (lf 116560447045686) (lf 1302673) (lf 1302673)) (lf 3959873587) (lf 9076798002144061571222) (lf 17114833147)) (node (node (lf 100615985504407) (lf 125359358771296) (lf 100615985504407) (lf 100615985504407)) (lf 9224227824150620029098) (lf 123709890863261) (lf 3522841)) (node (lf 12819095707) (lf 55530505183301) (lf 9003056068993060733092) (lf 3359079))) (node (node (node (lf 10000375941) (lf 139648446742556) (lf 10000375941) (lf 10000375941)) (lf 128105521160357) (lf 15101206729) (lf 679987)) (node (node (lf 114358941221000) (lf 138550948364346) (lf 114358941221000) (lf 114358941221000)) (lf 1387141674136125460) (lf 53332287332377) (lf 139105000128732)) (node (lf 10330573015638421438472) (lf 103916399599773) (lf 123710025195679) (lf 3424565)) (node (lf 15235080355) (lf 1630279) (lf 9076843046387410583718) (lf 3219847))) (node (node (node (lf 22541666164741) (lf 12081004596) (lf 22541666164741) (lf 22541666164741)) (lf 129204361715875) (lf 48933972254741) (lf 1728691)) (node (node (lf 46732801155093) (lf 17047249022) (lf 46732801155093) (lf 46732801155093)) (lf 11437512784544503578662) (lf 119311307448473) (lf 1148555359906676926)) (node (lf 10404369013426501148690) (lf 69823216705591) (lf 123710025212121) (lf 3195205)) (node (lf 125906229436579) (lf 99135754527527676485861384) (lf 128108608659625) (lf 13422878792))) (node (node (node (lf 7379382255801213173892) (lf 13087703092) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 4228259887) (lf 9003002018649834291348) (lf 7986798679)) (node (node (lf 99516339626117) (lf 15301640271) (lf 99516339626117) (lf 99516339626117)) (lf 101717107974297) (lf 16846119067) (lf 3383707)) (node (lf 121506572230805) (lf 9371806279240076607646) (lf 15772475619) (lf 3490133)) (node (lf 8412526040113757855876) (lf 12175328519692063703106) (lf 68726792478821) (lf 85772107743256)))) (node (node (node (node (lf 1335443) (lf 100066027552796) (lf 1335443) (lf 1335443)) (lf 8486322024707295297670) (lf 778319) (lf 1949904)) (node (node (lf 1433735) (lf 126456051843126) (lf 1433735) (lf 1433735)) (lf 12550840499) (lf 1777753) (lf 17114816747)) (node (node (lf 118208171532435) (lf 126459138850916) (lf 118208171532435) (lf 118208171532435)) (lf 1548349) (lf 139103053717661) (lf 3309863)) (node (lf 14966841503) (lf 97926090784102505085681668) (lf 108203214782563847118798918) (lf 3506535))) (node (node (node (lf 13221666949) (lf 102265856147496) (lf 13221666949) (lf 13221666949)) (lf 1044928033423917192) (lf 8265082710607389065360) (lf 2007267)) (node (node (lf 10134659219) (lf 1597519) (lf 10134659219) (lf 10134659219)) (lf 101716973740181) (lf 6510288969) (lf 1139548161054572732)) (node (lf 119309428007061) (lf 16980091061) (lf 140202699612375) (lf 3359031)) (node (lf 29139809902627) (lf 7896134315035445444742) (lf 7047274597) (lf 3441023))) (node (node (node (lf 79791760533807327459983364) (lf 13423181896) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1053937981860438178) (lf 12544200348022960848916) (lf 16980549813)) (node (node (lf 86321931657363) (lf 117661166649416) (lf 86321931657363) (lf 86321931657363)) (lf 105015777091751) (lf 977398781112287384) (lf 1040481)) (node (lf 120407060603027) (lf 12819325087) (lf 123709958095064) (lf 3375433)) (node (lf 99517145063557) (lf 114912455598217) (lf 15638241481) (lf 14228185172))) (node (node (node (lf 95118293082253) (lf 116560312827956) (lf 95118293082253) (lf 95118293082253)) (lf 12819226795) (lf 48934106488855) (lf 17114783959)) (node (node (lf 6641530511650192507012) (lf 17047347326) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12416622761) (lf 53332555767837) (lf 3162383)) (node (lf 121508719730837) (lf 1556668) (lf 1876069) (lf 3473751)) (node (lf 56628003282983) (lf 1794255) (lf 69826438291503) (lf 100065759117336)))) (node (node (node (node (lf 1089541) (lf 10469629980) (lf 1089541) (lf 1089541)) (lf 57727112224777) (lf 1827023) (lf 974947)) (node (node (lf 1187857) (lf 109963645616186) (lf 1187857) (lf 1187857)) (lf 12282388643) (lf 48934106603545) (lf 16846119099)) (node (node (lf 7895918115861830975622) (lf 139653412798566) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 68723570810909) (lf 9298167940976811344028) (lf 3522857)) (node (lf 10625756950164884652048) (lf 117111478853765) (lf 131407277777063) (lf 3342703))) (node (node (node (lf 188423) (lf 13892911144) (lf 188423) (lf 188423)) (lf 1342130966160039970) (lf 102157552558725185994768402) (lf 2023651)) (node (node (lf 12013723795) (lf 14362894422) (lf 12013723795) (lf 12013723795)) (lf 9002857885867424759972) (lf 123709622509781) (lf 115457101795695841518534718)) (node (lf 972878684850667668) (lf 103915996946589) (lf 8265145767599913156766) (lf 3522871)) (node (lf 55528894308389) (lf 40136939708425) (lf 7047274537) (lf 1409031))) (node (node (node (lf 92919001325701) (lf 14362706006) (lf 92919001325701) (lf 92919001325701)) (lf 846771849111306380) (lf 119311307415701) (lf 1135041811574325428)) (node (node (lf 117108525670547) (lf 138551887888456) (lf 117108525670547) (lf 117108525670547)) (lf 7010591510958326464662) (lf 14967087323) (lf 3252619)) (node (lf 837756402579759250) (lf 17114325175) (lf 1859683) (lf 3195211)) (node (lf 125906229502117) (lf 8560262142083443769540) (lf 1049465172316979368) (lf 15033491552))) (node (node (node (lf 918820095555379332) (lf 126455917625396) (lf 918820095555379332) (lf 918820095555379332)) (lf 16040583343) (lf 119311441748167) (lf 16577650871)) (node (node (lf 30238247673875) (lf 126458065109076) (lf 30238247673875) (lf 30238247673875)) (lf 833265998702641304) (lf 123709890977949) (lf 3326223)) (node (lf 990895282651873428) (lf 581699) (lf 13134550210374361710628) (lf 3318163)) (node (lf 96218610196643) (lf 1053962173398220994) (lf 16040943791) (lf 10201194520)))) (node (node (node (node (lf 2483200005) (lf 123155772080156) (lf 2483200005) (lf 2483200005)) (lf 10920940892388331913224) (lf 14027432137) (lf 1007699)) (node (node (lf 3288604689) (lf 117660227125306) (lf 3288604689) (lf 3288604689)) (lf 6863008549520194945170) (lf 48934106505241) (lf 8389500989)) (node (lf 48929945346057) (lf 16980091067) (lf 1826911) (lf 3244337)) (node (lf 12013838499) (lf 125908377182341) (lf 131407143297191) (lf 3539315))) (node (node (node (lf 1237127) (lf 125355600674856) (lf 1237127) (lf 1237127)) (lf 102815948431523) (lf 14698602707) (lf 2056403)) (node (node (lf 29138736029715) (lf 15436636262) (lf 29138736029715) (lf 29138736029715)) (lf 9002857885867424645268) (lf 123709622509721) (lf 140203773386943)) (node (lf 1269787) (lf 9298010295745849426076) (lf 6510321753) (lf 3162431)) (node (lf 99517145063587) (lf 99135754527527676485877828) (lf 57731139051561) (lf 12214919222))) (node (node (node (lf 110511187435657) (lf 16912842876) (lf 110511187435657) (lf 110511187435657)) (lf 103365704188044) (lf 8117540287063797563540) (lf 974935)) (node (node (lf 117108525703317) (lf 14362001487) (lf 117108525703317) (lf 117108525703317)) (lf 9076653869361651826838) (lf 14967070931) (lf 3449251)) (node (lf 1286173) (lf 140200551866543) (lf 6913024035) (lf 3342675)) (node (lf 8412526040113757855906) (lf 8560262142083443753096) (lf 16040943787) (lf 16912449543))) (node (node (node (lf 647199) (lf 13087719478) (lf 647199) (lf 647199)) (lf 3691421747) (lf 122609976533143) (lf 7919698008)) (node (node (lf 84023517438318590189256710) (lf 125358687682646) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 94905178124558541550665754) (lf 123709890928845) (lf 3326231)) (node (lf 4228128799) (lf 1630403) (lf 128108474179749) (lf 3391845)) (node (lf 127005338443943) (lf 14832771277) (lf 140203773485287) (lf 123155503644696))))))
set_option maxRecDepth 524288 in
private def p2446918 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x196429485f906ae1b2249ec819102619fc247893d104e1b3c365881f104a2904524881514961f9c25684a11036207432685010872148c22e89430722291a525ca49102a109c520848f1032204c3d985550a022514282881b0d12125440e852b0c1e184c2ef85f70b9e175404a805f014e292c03d83a506660f64354825908fe193c0f18135001e03ca525c027005604d423f83d8949329042478819102612a424e881b103a193428084390a4611744a1855507fa291e34483f69483123c520881b148b14042a74a41891e12a440a8967884e154a49ec67f127a207424c881f092a206c24e8815091e206440984270aaa259c51fc5f50c1d250e3268942927b123c40c88130f6619bc49e881f094a1b44257881b104a205421c8687147e14d42978a410bea1b0c1ac860f148710ac04a4a418c9a252c1fb8a0508b928fe343864d0cde206440986c10bea252c353493d8cde14a4247881910261ecc51f892d0d821b142fe835b127a025251fc48f0842154a515c357145528f61d985cd075d28ee1d689fd0c86169a51cc18909c614e251bc68505f928d62bb895792ae0a92519c665068e0b22356c6ad0c5a1ac2518c3950b0128be2b285828e171b8c3854a2d8ce20b6a515c6870d890d861af8361012928a6294866f0d89289e31f8486944b08fc1864a2381be143c326843908c1279e1a689e694431b4447c4a1f883a155250ec6890d160fda50dc64d1433143c50bc3350d55285621384c90aa924d61ac8934942708c40cd823294230d2c16d4a0f83fa0252506c8cb0899282e14e829b0029274e19989d2941315842c04a0783860af2502c4030d4d280e3278339056d280634386a693ff17e4361474b8f261d2a4fec3ad0ce612224fdc43d08c527e632883950b0d07de0de81f7045d27de0fc829705b927d613f82a893e715642d7857693e30d5c33886c293df0df41bf83da93db0aa44f5c9570aed27a6330827f058d279e1a780948f031e043cc876493cb07f44f1c9e306a60b7e31d82de93c70d4c16b49e18dc21ca23bfc7a90efd277e1198231033607924eec1bf056d276e1a8830893b30a4415b49d7887611824eac3dd07b60ff41d249d38d521ac4344894a9373194432185651372118a4e8c495139f10cc22649cd884e184a4e5c66f090d27261d685a68e131e9c38449c78526271606882b89387192c35449c1839a174c11749bf89de129422848b3916600524dec64308b926ee21385549373034c00a49b7887a02ea4dac8950f8200524d9c4c9027526c62e78874935f03942638138935b193c32a88f88df31e9437c49ab92b61c423abc18902b11cbe09187018e5e1eb438046f181060f9c37887a70ead26a61fa8518822f0b6416e818b022d269e1c28462934b143c35549a38d0e1aa23bcc77b0ef1268621c8488933f0a4c06c82b88f171e8c3c547378dca1cda3c3c7870b2126762b085c70b45266e0c280b50229266621c8486932f1ebc399c7a30e6526560c384e8932707c42c8499184be028c309498f8a0e13dc1fb498d8942233a396c6e50e59262e21c848293131c94498c7a90e05232e4b6872a859f24c42fe85f911960b3a4c3c0d3087a11824c2c5b711a9232e2d688d50f8e232c4c185b71065260e17a837112770d5c49d49818f3618a24bfc08300a21bbc3d286e892fb03ac15e497b8cd2164431282ca92f301bc12f46f78e9a1b7604186dd0ded25ce03780a6926f068c10742cf92e6220449885f911aa19a42fa82cf0cde19fc46788cb115a123c4908495119a154c2a7842109e60fda167c2cf11ae25cc44089310bf2235433485fd0d8a19fc3688937091e154c468493b85ea0d6c04a805d127525de0eb858292eb017411849738ce225c61ab86c492df06dc152496d8dc61d9a4b5c281054d25a612f825d033a09424b3c4f309fe0fda4b1c42d0aa10b3e167862b0c96234c49885f911aa16bc32e864d119a18c43e388cb115a0ec44b188cf09062596247867e92c716bc32e8961892a19fa4afc2ef06d525763d6878692b71eb43974959800a003c0f04953834215b236bc00101061b4c3d386f08dab000436b86d4859f0b3c49885f911aa17d432e89530d4d255e39489558f321e024a9c8cb115a25144a588d1119a2546252867e929f10fc246494d84fe0a9a4a5c4f90a160fda4a3c0f505910b3e2d689310bf223542d785b711a620cc35382cf0afb0ffc30942cf915a232c49885f50d4e25144688923102a13ac2fc88d50cba1f1c1d885fd07ee136427c88cd094a251c31b86c506820b3c2c581ad03a221a40668357110209fc15487230e561b9c371872f0ece0b2422580f50866123446742cf8aca1f1c456857d074200941178233059e083a4a4c7a90ec5251e2c1858103a60e824a2c4f50a0a0fda3acc00107ce1b543d08758928714043534941865e1aa249fc3f50a3524f62168552927708c4119819b041d1b7e36f8726927310b430849378f8e232c36888d106b610b404a49318d8e0d6436086c70cde19643e388cb126224d61ad809492671ea439249318c1e182c2168921125f16b433f492d8d1e1a441fb492b86620dba494c5cb040208c2493c38908910fce1f98014924b07c42c88625058d248e27e851107ed24864908499095e233a490c8fd093a234248fc49909621ff248ec8f1093223ca48dc39508b9) (ReplayFast.packedGroup 6 0x14bc2be85129657186c30c8b088e4b12b427580c70e561dec3b3844b0866241439287a90c3219fc2d6843108a21c0c59588d90b6a0ef448b81250ce603d4309854b090d2cae2138b29897a154a470c5ad11c2184c593c66f0826109c210854b090e120c01f837f076224b42fc86c091c316b447f88b70fa6238452a8427075e233c2da8901164b15845884b238a92184a590c7c101292c7e349889512592c762b085630c092c6e2ef824e963306f411f8256962f18ac31781ff0bf6168a58ac06104612c4e037817a8f43018c11846ed8f421bb2588c66d0bf21682587c66d0ad21922586c63f0c621aa24f2c2e913c92c2e244848b087e14e2584c2a71196112a583c40700ed2c16232845f08721342581c2ef05692c060618afc95ff0a9c4c4812095fb049c4c482a695f709fc1654af981860c441534af789f213a257ac5bb0cfd2bce32a84630c8e0af2578c65d0cfd2bbe2e8891295db195415d864708c52bae19682b488cf031c093445f88be18c42334ae980c60f6a276c4ed08952b9e07c80f70dad2b96189896a93c3189c225471593c21c52571c1b71225045e0fc811695c303ec33582c895bf17ac307470786560ada372c6e50e0d2b76499875085470a040db82a31312049a498c93110f5274e343862d118e23bc2b888fb13a6218256dc5590b1d2b661978ad781ca0ae256ac34106e12b4e07582b8959f18fc3168ace95a318fc31684c5159f1554566c3fd08b92b2e0c4815c8dc31b8438a4ac9908a2b1e2de867e9587041405d4abd8b5e19fa358c20105b115c634385710c8218b419786b1108a0bbc55e82b68d6315c434386b1122616f45618571158b0cbc1b94ac385c60bc444988070cc22afe256867e943b197c33f46b18ae21a1c35888d9118e23bc50e863d0c5a0e4c55f4ac183ae0af2358c6870ae224c43584a9d8b86160a358c687118e23bc50e8a9d122615c431e862d0d62100c55fc58903ae218254ec5bb0d0e2afc44984a9071215c456081ad0f0224c405e85710d0e231c47786890c8218b415c82e7100e031454e47818cfe185c30c85770f021132560c687157e224c2b886410c5a2b0417182b6958315c43438930957f12a455b4abd8392218255dc11105b92ae63308892956f198433f4ab5846a0bf2498c33910c11d8e49887629567101c12f4ab182161222546c0b515192aae06684ef15552abe2bb862308992aae2518aaa955b0e244e74aab87121142554c10b05b52a8e1c28450953f01340934a85867a1ab2491c65d122d1a0631e862d0ba6160a2b8c6810ae11b8e063844c8d031a1c463868911de248c3168a9e8ae31a1c43d868d11520a0431e862d104e0c4406682a70e561b8c3b38571122e1a0446c84a9154619fc30c844d070a0e24542891295471a1c46388ef143a18f431685ad0b76244c2c08aa187fa184a340c5c90d0e231c477879b143915c634388c711de287431e862d0cba2a9c46c8571100e12b433f85ad0b5e2a8448945718d0e21ec2b889050d1a22a44138311019a0a041538aa711b21cac3718767118e23bc50e8681108a13040318aa3121a26fc1c2841f0baa0f7a553c65d09522a962da867e9547107437346818cba1a1c46388ef143a1a242db867f094a12a4486868111b12a861c985808ae31a1c46388ef0d1218b42b880cd104e248c54fc6b1067a21824a2c3350d5915c631686870d121a344548a9f050215c23cdc41f0c251b9e2ea86128d0325142648a1e8ae310cc24a865f0d0218f431682a70e461cac37386e30f361d9c314867f13a215c42d683850b02244a54fc8ef118e0c3c1888a9d904e248c3584a9b83f20b6254cc39b0b112a5e0f48592952b01d412f4a9383da0d0c1634a918c7e18b41c884b908b92a3e13681a304a12a360c2815c8e0b1dec3824a8b8c9618f42b189450d4d2a261cc8586950f042c16e4a858b861602541c5610ce60eb42e285a6950319a40f882c694ff198453ec4af0cfd0afe1988372856b0ad431982be94f700dc01c82ca94f316cc0f8821894ef07c42dc821a8ed71ab435484031439079e3d6876a83bf077c00381e694eb02c4539c4dd02b129c617a837094df0e6c22e4a59865e268a52bc32f0d5524f62b083950b8a161a410c65103a60e7c2c348098f66204c40c893d0b5a202440f8a59102a16d441185bb1042158452b842114da209c36588250c96182c2f9894507ee1a2c3534a6d8bf219b449685a10d8214a41d74a6b8a521b02534c52b14cf04242434a658bf21842531c35b0d8529863438a5f8c961a9a52ec64b0d0e15842ff85a30d8617942c181fb03fe0d440e6824c94b717d43044a599012207c2138a57927a29562d6861294a717cc3044a518872262c328839508ba15241eb4a4f820e0252526c5250d81292e0d682a49493158c2c0498381c6118a404c8090da220924a5c63d0d85202640486871295202649e880912971b3c41348098b5a206440987b3148e17e42fe85f5104616dc2d785b51012208440a89830c961f9c35386a90c26252c187831f065e0ffc215881b102220341fb8095018e0a0426b835b054e1b1439586370cde1b8c2c0881d0ece0e144e84a478b5a182a520c5f906ae1b0a49ec93d0cb2196c32e8661104e208c4078a41103e1b44412835713ff1a1c4ff4a41927a1984407865f103a1974411865b104e)) (q (ReplayFast.packedGroup 6 0x209c46c80cd095217045c3cb2b0cfd2e16005803f000600f40798132927f1a6422183e9127e145c02e835306ae0bac21689290c0a183a5bfc5fd0c1d29b60458b7f14d92e0e36587e49643226c5904b7f92560d5c36588ef06ae1f941a5833116fe2e125c0c1ad04b12dfe59d806f085a183c2ef825c96870ba41b94b3980c604f259ac295064e1a541218306965b17d43614b278fd206dc4004a6d81160cc436886cb06de0d5c486472787fe183a095c6d11219022e275812b165a022c424884f09522c9c40587270d96216c4308a6d154e2172593cb2d0116214c426898f0f721b2c43085f5168e1b1c591c93511c310b4307476795ea216a0b4c6cb10c1024e18e851281172cb409584430d321b2c04583e901262204449880f062e033425487bf09d62cac553867f111e16b45a1409382d215cc13f8093102a236406682a70e561dec3b388e1091e125425688cf0fea14a416785530c7e2c9a470c0cd0cc213ac393867f089616b4218843316462382049c4eb0952024c59a87b30e4e1f6c5368aa70fb92cd634c844307d215cc254827f0cc213ac33f8aa7101216b42e085bb019a2d0c1538841121e1cac0e6858b0ef60e143b3845090232a9c4524573862e0c4c4084169863605a428988d882d30c6c2758513012712a413f8661104e0c5c0668727054e244c395877b0ece19fc55384510b5a170448b83850b0a2112045c1690826022c049888511de2ce4330892f166905a65bf81690f8e22b42b988d896ff21fc3df88930ae7263c51f892b085a24d20b4c661095205a43e187e51702263a0b4c33106e612a40b48b8305ea24ac1988b850ae61c9649a842d147d15ce13f84eb0542201c45480c706260a9c2b98725122615245bf8612970b0cc44c788c7126a0d640378968970705a44958331170624d41ac842d00de28fc4b44b838cc22d2c422416982d2106420b88ef06a21b1a0b4c33112560d443f288c702d12e062fa892f0c152dfe2e88b7585ee0dca0b4c98f04861a5412e832702d12cb65968b7496fb07a41184b2d82562ddc22186990da21b2c468888b121a19845be87ff018e2dfc4508b2d15c92dfe28b83310a252df633086990a2e0cc41b982f5107a2dee2e0867e96f317e4305470d8e1a020a5bbc4a9094a2342386c6ef0f4a1c32472c1cd0b1522562f5860a8c3f02240438366891717fc36144858f82225430f889e87df121431c848a87d30fa41f7851a8f0f1324214805f0f0e23925bac6d110b10c2e2fc894b16210c16185864106092ae632d8ab896e7129425687fe96e306dc42d4b6f84fe2a025b6c4a5092a23f25b2c4db09ba0c224b9c65f0cc22222496c42b12e52396053840700de146a1d2c37d07491eae1a0836e8d430c6c289c35106dd04ae22186990da21b2c0958849112621fc3df888511162d74213888d0c3e222432f84950a2619f62e48a648a272af4447412b8d961b44330812b10c221343dc885310b2187c42b8495084e1e8a095c6cb0da2110c34c867d0a2e1f5c472890d066204ac2158b6282571a64221851706621b44365890d16ca241c47287d7147e1a842478495095a23f43ff812b06de144c1a88359080e25a2095c33106e619bc26c84db09ae1b142438935025625ca350c6d10d96243455b85ad0b5e18442fc89088cfb2d9433086cb0cfa244c21386130b5a1a823c3c4d70aa51a86213827f0c2617542e48845122e06dc0f885590d42209c18b82a50c1e1c8c2f587ad0f0d1a860f8892b06822a0430787350bd61e643c685908cfb0a8434c84430f56109c5b286610d42123c24a867d16da24b23d5c3e907de1eac5b5c15f0a3524b6213892d16d6154c29488b696db02140478b3896d7109c51f898f04fe187c40e8317019a184c15385d50b921c8c41d89010c1e1eb40f885590bd61e1a496c8bd0fb624b447f47ab884e105c59a88190baa0cc41b9855309920bda3d1c92f0c251a8621386a10c251c9e18b80cd0ae51a86330892e8c3f12f4496457384fe198415387270e561e8c3bd87ab0ece19fc22584510c3e15cc3504b6985ea0dca5b3c661158d2d9636586d108861a645ae4b63926a0dba5b0c66f0a5212f4513ca270d892d7e2db867e96bb173c3098b35139a10ac28b87d7121a24d44954b5b875a120a4a3c341128d2d6612085e494170aa438a821882d301cc0b48a0b06192d5e08284868b0b07342b0858496ab10cc2254a0f85b60b640838a0e96a70d2c19f4b51805a03ca5a7c4d909ae120a491c65b12452d3620183ff07ad2cee1aa8353012924b633785290aa60ffc214892d16752d2e2e08b49895219fa5a1c5f916862992536c5f90cda170c2b085a3162201041bf841514ca10845364b478a92183a5a1c42d0a922d0a4c2c9850b8216d44204b458b5a1fa42e085b70fea200c2138a64930b26144194b43926a1b1a5a0c2eb06e10d961b1836501292cfe2148552967b042c09d4b3b926a1b1259cc48f092a154c20b85290a5a1f4c04a46c980ba029a363c6c90c6a1b1a59bc693125a141c19f493f87da24fa59ac419082618422c5c58b0c5e1612599c43308e92cc6022821a8a3b173c2c045178a3a0fac28b4b2d89d61b2c48688e50fae22e422186990e561dec3b3867f089616b421988fd0cde2cb452a83ff125a1b14360835906b617e404a890908562cbe55388d0965b) (ReplayFast.packedGroup 6 0x15425f1c5650b112f862e783a097bf194c4884ba792ee217a475c345059123764758013001200443d3483191ba20c23fcc68b0d121fe40048ba697bb109c2a84bdb85022eca5ecc66110c52f5e1a086c297a706dc4fa4ba78ff21a243458ba68e1b0e041c18648832f1c340cb4837906e2f4a5eac1d505692f4e004801300221d7a5e8c33306e514761c9851c979f0e4c2e28580906300244184bcd8aee1e143c1872d12da0aa431386e2974700245d14bcb8842184a5e0cbc109112f264658bbe978f1d6c3944bb58ab216cc2ba486d90da2ed25e2c0f502492f0e4428013001200443cf4bc18226105c2414bbf894e0314277844a9513076c5444bbd871215da5ddc66903e216cc2ac8592955f16fc1c48aae974b00245d24bb994a20aa2023c04704352ede19986ac975300245d44bb580260044004879c9767031c1534bb18522070c15b4baf85221e9a5d6c0f514652eae0bd817901aa05725d4c01100261d725d3c01300221e925d2c013002226d25d1c01300221e32418c013106129760f681eb14b92e86092870114652e7e33282c6973b241c2de883c9737061405a8118973318b431f8460972f10b42aa4b95885a184a5c9c5ff0ace179228bc23f0a2e004a5b6c7a509421e6258ec8070962243257bc01509621e92573c91f11fa12843ff4ac384fe21341538a5192661cc251ec807096623624c6ca3d131a1fd251ec49d09661ff24edc93b0ffe12cc468493b896212bc3fa491d87de121c33983b0923719442b18648918f0a7414d83f09187017c21580a6917f194448d48bd81a62b0a141c283050a1b5245cc65b124608143bb48b78d260c1a02ac055014d22ce34989da915f19442c448ad853a26da43fc62d0c7e118a433c6330c8e1192426c27f059116962d286370b5120c600887b290270df423247f3805601da3e7c3591275121644d84848f97171c52844738cd611ca00ac7d700291e9e3f087a68f4b1ec43d2479f8f7e1e7a3cec7bb0f391ece3e788b28f331f4c3cc47938fba1e4a3c6c7b30f191dee3ed877a8eef1f943bb475f8f6a1d7a3aec7b90eb91d1e3e387468f871a2c57b4415882a28f21fbc7cb07ed1d063e4874086ff010c1bf47a9808224721d9c41507650ebe20a83ae876310541d843ab881a0ddc1d543f78f860fda009c01307ed002600483f6802300441fb4015917200523d3c8c300291e963f980148f3f21fc00a479d90ce00523ccc8b700291e4e45f80148f1b204c00a477b917a00523bbc8c700291d7e41880148ebb213400a4747915a00523a0c8af00290fc61f8801486ff0dfc00a4381870200521bec37d00290e0e1c180148db71d0436d47218e821c8237fc7410dfd0f9e3bb83e681071ddc04140018f260002379c7a70de51b4e3d386d28e871e9c3a346ef8f4a1bba39fc7a50e7d1c5e3a187168deb1ea437a473b8f521cea3a9c77b0ea51d6e3cc878c8c531e7c31446f58f3a18a21bcc75f06f11bce3ae837887cf1d6c1f340838dea020a377c6ef01051b66379808280031b6400046db8db60002507c2ed141d297601b8ae694a319b452e49ef892a28723b5c37d0ed5275625e8a5093730e0c4dc497f93de275201ac03512fd11ce24b847288cf12b42334ad189fe2b42567c4ff159d2a2e1c18a8a947719cc51d4b1b8a22251258ac5d5162916162e3858495ef10ec57b4a3d86fe28f2519c287146510de2e789cc83eb00e40fa437986f210da2f8c4110be114862078520871f0dd41c74051806a0142027c035009d0eae01d83aa820300dc08040ff806e03fa4bbc65312ed2c5e2e58b16933f106458e493d8ca224f249bc655133d0e861be83a080d300f40344065807a0192033c03d00cd10be209842e823300fc08c4115807e045248ec26d126d0836020820c84170104105420980820822107c041041d14e65b6891c882f105c29c43a386fa0e8a4a9c38312a515b61c1856c8a77105c29d4537882e14da1d9c37f07650ebe1bf83ae8c0b106430243b186fe0ec253ac2711635059e0b38a749473105c51c499b807e266a5c8c5590b212e3e45285b5112d2e1e1ab837096bb14a42a74b538ce60eb42d04473886603ec2394ae9875a2ba2369c6d300012cde12082588f5b17ac2c847398f5a1ce2596c63d0b452cae08882da94db14a421384bd0a9926063d68980925b08fc18345178d2a0c1a1f4c05f1259022e045851707d1263e02e86c9027a101c013807a87d3263c40580cd062e13ac2218699054229b43f583e9095a2cac365867f10c216b43388b890afa146a536c2eb06e22d4c1b9498f94da0dbc429884d0d320a8436586d110c221643388b37165a263a536c35702d1145e0458a6d0a2d2d1624a84ad0ff91e1e33b811305b5145e34c84430f0e0fa45c6851706e20ba45ae86711712146c1ff8b870d32110c28d83ff0a2e13ac30985ad16892e1e2478495095a154c29487fc968b15cc5a280c7170d2e2626d84d70d8927864f082a6968b15cc3f38b45019a2e1a5aec5730d961a6422185170a7a13ac4038845171212b40638b5d16562b1c4894b8d86360dba5c5c40704b924fe01f80410fca19c417043e98d32110c1f4851709d60d2c2b983570d961f944038b3b095a031c2168b2b0f451e1e17583710542110c34c82eb170a0fa428b84eb06ae0d2c59d8787127e1b2c5c4c573108a))) (q (q (ReplayFast.packedGroup 6 0xe2425487808aeb226c345868917962e92242c3fb0f8216341d888970b7a121461288a0890b19741fd88970b7a29f21fdc5bd11361f0424288a10d9e1b4445488a713fe229432e855907f615d433f47138bea27c22bac687036e16f424784a50932227444f864d136610e43378ca30d8617d462443fb8ab219740db85bd11361f041a0893506ae025c43e827f03e22a0438987310efe15d44f9867f07f61d0a4ffc6870cda27fc1ac8a4293670c3c17244858b7a294c1878317114e2854172889d0992226c3e0850509ea27bc5d2889f090a109c1b78553031e183c4d985f706cd294e44d8811114e2fec45285c9084e285428284f514a532ae30183590d852fee40888a717f632a644e8501176e212a5fdc5590cba06dc2de80cd055a1c8c4ae867f092a227c32e889b0f82109c30789b30bd62fea653c2ed020e04ea652c64d0a02328e230845d017a0e144f582ac994319bc2414c258cba19fc553849d113a309444f4c9f8cda27fa529ca531749327606082a69937170c64cc561192f192c2c04579836e15e25ffc5c317fd325633f86cf0cc222a4520887c992717cc2b38b5299230bbc1164c8f8be6159c2d14c8982ee05cc20380788b0b15840e685850b06097c0158651080a0e82531c64b18a5290e33e8a6314850b9632682e4990f0d5c1b54b258b862c92518c6511461298e2fc866d14c52e3e32f8b23893a19fa58fc4b30cfd204636588a90da2228444d87c1102222942fc8b230cda17e444d86c3163e259e210860e90231f0436888a10d9622a4408889d0b1a259c44f8c87112e12745c78af0990f1b444508811113a130c21385550da222842138811113a130c44d86cb115213fc2798ba50aa617d45a349678cde14a425b898b12ce0ec2408cc870d9622a436888a1191227342968897191e29944084c8f91361f042168095191b17f43054c89990e1b2c45486d11142226c3e08c89112e323421689350d8e17e44084c8d8d9622a453288a519172a9c44b4c89990e1b444e688a0990f1b4445086cb1152321c44b84270cfa22942d68c890a52227c24a865d125d32265ee89ef0909321e2548c870fe232242d686cb11522e1c6454c898b5a0bac6454c87990e322425485ad05c6322e55b887c990f12a42d688651916228c5068c87105d322625485ad190e20bc6448865141a228c645c5c31021322660b884a990f172c40846d783da07ac36b4c8584260492641c18d022931062c085830c2607641fe83a08c4f06b42c3462592b62574165859301ea0e9c244449f8cd203ec24f83a90c4a11d43138623059631042c946258cd21dc43b787370eb60b2c3128592990314a424183ef0c7e110408a818b0d8916a62fc830b162216a42b48273041126ae10e89ab059931fe2b08565041d31f631c846298f719a40f88a77076e164a3b2c75b0ec928361c48a0c98f30a5c33a820505c1252e33685f9129616aa62cc4390c9a226c280854f0aaa117429183fd18b21a9a397c72f109931de2448483031a02bc08a4c7588060e92585c3ef09122c2c323818f0f0d280e0e48a0298cb31942c04c73827a02bc08c4471886611c2638c3bf0b1e31be4ae874e98db10e422e4c6b8ace1922634c4f908c1319e1cb8982976b06dc5da4c6580620e824b7c27f12dd318e34486a88e030b2c38081248edb10cc225847112921db2630c0c71585317e11381e2941b031c5064c5d93021c8a62dc02d0b0d31663448ba498af0e7c016858a85cb1aa435686891891045e14882e5022d312644d84f9189131560ca812298a71aa43b5863d0b0131460e281d907e5311e15d8aed05260a446234c4f8ac2169a626c64708c1312e4e98a5e9893142c5d24c47873e0df237ec87d0d062242000c2cb058e00040c186fd01fd311613982750d8524b614d892c979b0a740a6830894230a545084a0d836e2f343128623141a0aa25e6c1b717991bde2c8858f03de1bdc1d54a698c8e18ec5344c4383e22a042ca8c418eb61cd261fc4c51872191c3198a15187b117461dc461005e0e8a61cc4ff186f10842aa471384361c44389895b12660b1c1528341185b0c3c1b749b385d6042c61689b2986b06941044c3389e614942a74a4f85d62cec16c82db040e293a618c24b035530be14b829906f930b6175805f16760dc2144c28905161b4a3a1c3bb003a12c4252804f071e1d0c3754c2b894219fa614c4250c1d309e32883951842161a612c66f098a308e294898a984318bc3218462983f18043614bd78cd207c42c885eb17ae0b1a60ec5eb0b1d306e13a82089833075c2c54c1786560dca60ac8590662207a609c80d0662211a608c2b9056a0a4c14881d7181f076c3ae4c0d822211044fe49cf892e273a605c49716a913b60a0819102c1129e25384ec98130d141a186d8980f18c42c04c05921a23644828427097a1552601c8d1075a23f2600c5bd10b52ffe2b089769527039c06a87b291d70a1c54940f9850e03e44754bfd8bea1a3c3604bfb8b2207c443e47078ca6075c3834bf9850e2a025fbc81f066e21625fac4b3119928b61ab8a2c97e70cb4195880a94f70a4c3cf48bb94f61ef23ecc8e711761f643784bf186ae28a25f7c43f0c912fb63278a5697d70a1c1a382c715c207a45418902974f2e9c43c4be985c60dca5f3c6ef0e3b1c7413d4a5d858e29741644be58a52) (ReplayFast.packedGroup 6 0x344c3df88850e49292e1488a7a8f2b020c3ca473d869a092418346df9256212217dc63d0d890afe44586d102db2244284851109fa2f0c6888d0f0c9605b4681862d0c5618bc44587bf110a1b3c44985f50bca1b0c4248241126a0afc4bc8c5f0c1505b64488d0f0a12222c0b684fd0a222f0c68888630c5e18ac31682fb0d9e224a17dc7bf110a17d465c86c10bca1b0c11a8341031e0d4449a887d0c1e0a040518173027e057417d800f0e7a093436f8a4b04bd344e27b85071785343e27e85111a1e1aa25f0c5890b06100c5f0416d82da2122688c4fd0a223414687c6891785089e368889082db343c0b6825d04be06743cf80cf01aa035c44388630116224427e851106e62f0c17b85df044e182a687c16d1a1b00b412f4d0b8476095a684c6cb1125341e368888a9a070c3c68180050d5a13f4424807304be00b40b9892b030e0572681cd031091341632786a89a072edc0398b1b09fa09741218bc296af11045ab46d5836a06bc36a4d018cda16942d0863d0ad227c45d2820885b70bac16d4cff8a5212fc2a74475836e156413f866903e20b2c39887350efe1b843ad84750aed33f62d985590cd207c45e98bc70b2533ee12185f30bc933e627780cd086612445844c078c86301a67bc6511842160267ac9d30c9a13e43534cd585ea01740994c7b8c5e335208bc00d022d30c62b58c3097d7010402185a48ccb19945f544758b7231ea1c3c66708e90dd61ba83868daf00e436b49258cd2249266dc66b1855310e3348c4293930ba44e440b58d2a02d266ac64319a932fe32a8cbe996f002c65b45858b8616122d4c66d0b51045e0078116988f19446234bc18cee2f0228bc29b0a2d2e8e2e38ba2861719b41854af985022be2662c65119b5324e2e98cc494d719bc5354ab18cee2ac254ec561153930463298c1098630a6c6184bcf8ac22f3a4bcc33112f122f622088bc917322e455c4abb8cee2aea609c5c9192529a625f8a6897532fcc6094a9381d62a4a5c9c68f1725214e4298ba8987f1a5461f47f3880a1fca20ac04308290ece02183b28763010c1d84cf38c6a18dc678c26f04ee1792670c32702f605dc039814d0eed23be477800919c12a8e31a862b0c6e297c2758aa30b01314e1978c52977309fc0638bb9059533be11d830699db135c29d47158e2a0a923b2c55908660ea424983890b261d94226447589260ea421985590b620e242bb877d0f06079c3a9896d08ea0f0c22680f5008a02f409c4ceb84860c32674c0a500c9339e1ca8462893703ec24d8c54893f07c424f4ce5810e017408c813a99c713cc27f8012893f16e424f4ce191de004c008877680db01b401180a688f711fc23d83d899bf0d34186819d049d337631b862b0b0532f61008675189d272633a82010b9a272432286370402173465e4cdb872a174c5244cd981d2035c3ce4c4f8b8e313a1d7c043075d335e59d87870129335622e8461005e02bc1c14cd38c8e120a3acc33306d50e2e2b481fb0b450e1e1c3838b0eb1330e1f68cc299a31b0c360818f0a6d333e231846108060e8a666c03f00820b72665c22d004608c22edc5db0c9133260e5823295370a5c54d4cc790be0c4c4234cbd997a0b6411880611675331602d81d383a608ca4eec29113b9330e1fa851499830eb41ed4cbf88c2117406c837c997b00f4020823099770d2c1b54cb986b217f43614cb785322cec04a810d05b532d603082329967192c3b586a90c7a1622658c5250d221b12657c5670be616aa656c297040a0b72655c069027532a609b80210275329601283a4992b0a5c1bf4a0d895616fc5064c85800a003c0f140b587ea177c18680b502b1316606680c30ff52aee14c8aba974715840e981c106fe169a555c91311b223ec555887a903320645d142df861e13ac58442d785be0b5a624c439096e19342808c3c987f1a3434b88dc984b22a418a882697f709bc13981aa97df1a443378bee93b3194c0e389d8938b0a4c17889c4929f0fc43cc837f007e19bc4a74a5387ee0044009838106fe1e64294866f091a120c25f8114853f004c14f49bb80220024077429f802200241fb829f0e19226e26189ba8f830cac15e4575990a0b2a19bc655066e25f21fdc89b0f820fec2ba88a10d9e22a452984af0962225c3f885d516f21f3c5384a5394a622945c7c65d1579294e1fd857511421b3c4548a4f8b962de24d9c10b0cee12ec4d0457594a60fec2ba89b30fe115d65298575171e293c33f4ba58cda32aa5c7c5ad0b76273444b4a539022229a527c4ad195126ce425848585ea2f421fdc82f0b7a0fec3f88811114e12144508575136619fa520c4eb0d5926ce41785bd036e0fec3f8848511422044453815f0542123c25984ad0942225c44e889f0c9a14044d98439194a118422e8559072e229407780af13f915d632f86610cb6227c43e88a913a62fc2242c811114e12c436789d30cfe196432e8c9511490fee41783fb112e294c44e85bd090a22942ba88a9148221f440888a716ce123c24e84af113e31644504a418cda0d5c52786411481293e17582db02162e3c44f457587f6225c529889d0ade226c3e086cf0d96228445384c50a02155462c8c3f085a227c24e8b6710fa19d45274485905e0fec44b8a53113a15bc2c685d7090a22a436786cb1142229c2ba894294a706dc2de80cd0e87)) (q (ReplayFast.packedGroup 6 0x2b7425c83ad169a1462660c65f1216240c453882509620c445698045009a235c2e284b9198136465e086611b221b444458357125621626c9c5c10b7a234a6c8cbc113121a1c330889106ae24ac42f4d8b9b1624526c7c5ad0b01363600481dc93132f04330865d131223dc50c88869b171b444844d89943225ca6c3c6d11b0d26265e086610cba26246c3c9091432222a6bcc39f073635361fb8c358022004c1be49898da22f04330865d186a26244488915143317e44f849898c9a35343268a190cc21974150861b096235e415188d5059a208c02680c3032a2622151cd87018606542fc8c9f13e20d44446888110fa013418882a29b0f35dc4074d798c9a198432f865d054219646bc888f121e0b34480835713e216f421c84b90d8a27b4297850b0bea35f6008801300121e4a6bccd7312e635de1ab8c9e986b2f0432f865d0cb219446bc8d770cc2197c32e86591b0e12c46be8c349b0f360c328890911fa222c2b0843906ae27c432486c50bfe0a6414b852f0012005261ac6510cbe19746b58439186a2354411804d15a6361618789a2986b196461a4d838ca236062858a009aff17fc4f84d7d8cc2197c32e865b02360a841ca8d7b111e24044f88a5f0b9e12e42fa8cf50a1626ec67b4d7b872a326a6bcc6510cbe197432c8a191aef2454481843918692f0632d890d11f62f044e98d749783196c4868bc11aeb1b4448c4bc18cb6197c482811b163a24344918ab90cb219345e088d9009a31ec5698a19104d31ee3268c0d861e1aa25e0c64d087231ec25c83ad0c9230345e0829709f205f43bb4c35997215842fc85c30c92168c4f88c349ae70eb42fc85c91a0135c621586129adf17e45354b5b897a2d6a313c6271ad10b7e30c861b0d0e192c62582df0d5135b62fc88f6948b14a425b8a449ad70ebc59289009ad317e42e18b250c120e9c20d83c4962316b45884d6780261d1a6b2c4bd075a304c69c839111dd358e1b286c50d8614d46b0c5fd0129357e1d884829abb210c6ae88d69ab3356446c4d5d9222283447c4d5b807e356a569c61b15a5356e02082d69ab321144898a0d11f5355e4868509104d35564e188d69aa7066c1044d518bf2168a6a7c8870cd223da6a6c90b10b20ccc4d14b7196e220a2641cc830905352e0e685610b05352619986a89a8f140c209c43915b908fe209823e9393104c4e44c538826314a671c41319c532ce2098cb29377104c4dd4a538826294a14fc413053d32de2098cb699af104c66b4a438826290a585c413161527fe20989fe96c7104c5b14a638826298a004c4130011004620980108027104c0094b3b88262cea1b2c41306c90d862098360926b104c49a4a0f8826283a3b5c4130ed52a2e2098a8a93cf104c4f347cf88261f3a04ac413012935162b08a309a87063c0c584869a0f05cc0bd84dd02b9095e03a8257171600b40bd4a7b882629ea1cec1d9073a162a255c4ab1a0e2eca696c0250745049e2e381269a0f232c6964be78652341a0bec45d005e1182093cba30459027e092812702fa027c5f34d4189c219224f6c6170c3611744f6846099f7159c34a8cfa93db02f41c289ec878704941e180f5074e268256ec4b9117d1d5630d85810b060e140d683c715ba0a92313c0c70c32186c3134751894e2442313c7550ea21cb44a486269a7f03d450844a7836e186430d80c7141a0aa446b88d10e5625b42534d3d8b8634ee2f9860a9a73172421383d68e2b186c38a821e9a6f0fd427c8d309a6b11840178c2e9a671a5448a885f0ace33ea4c4c12713120aa2698c8f9104a143427d88dc9a5f143c27c850b103131ee2b48643075a12e44fe898b178200fc26b8c7a8c4f1b8c15483850c4d34b61c486e29a570c7c3544d298fe6097a630c0fb18c12b063298ac092fb19544be4cdf99be0c2256bc2f115ad032606482ac9a4f071c0ed843d0701349607082b495d703745754b0183460822569c19516012aa632a8ad28ddb19dc55446d9864a0ae2027c04f0dda1b62691c1c916052e7e1438b9e883312ec4c54413882610643074c818cde3202690c1b70435347e1ab86c6815302a41654c918ba2074464840f7851603dc1654957836e255c5da4d1d85de193c4ee4d1b863a0dca68cc1830245145e47a80c7100108fe193823f0a2e097268bc3890f010b3648781b710ed0b16166861b0589345641c85bd11e9344e4c481229a2314a41d74c5f8efe2ed2512c77f13e5145e0068007144a0c9c03a8c5f0a2d343e258867e9a1312c455b4d078d1a269632689a49533071454c4d0384fe2b8262fc00d00de279a19bc1c3066d2eae1c8850d08b92e7e1a38b9e93530fb44d4428389f2142c5e140c981920a0a19ec33d0d161aba512c32702a21a5c4638a2494f70cc40bc806f16c522de3218631087616242c185d307412216063844a8dfb0d4445b46df876212320b6c6df0126224c0b68849176e1b2c44846df82da21245db88910f7e221436f8bab02f51b7e43e816d10922edc44886df10c60c4c14086fd0f7e221405e8ae514f62eae0378baa94f71c8c39c8179027e0bfc1a0892a8dbf21240b68bb711221efc44286df14f605e403789351a1129ee424816d176e22443df8885030e29ec5d5cb631a1129ee0378bab09c6258c6834a658b862992392c15102f10afe2fa86c682db05b468482bf06de) (ReplayFast.packedGroup 6 0x180e27f8503096e35e420dc9bb08c5044e095814b053e14a436380b70d221a3c349863f0c5a1904330865d02ae196c32c8113018e12b42fc83c38a5222945728a6d0e560ec446a87050785044e20d85290d8e23dc44388310c0624fc0898550883712dc6bc8c6c853f052c05b86910d1e190432f81570256196c4b98627127e0a7c0458754853f197c0a580b70d221a3c313865d120225cc31f862d0c7a04ac08d865908360a7c28e84ce883735e422e84c31ad502de330812b0296055c08d82a10cb2106c045898914520d5c05b49898cbe2b743aac4ff11e1106e330812b0296106c1ab871586b60d644b987bf0a52258c04a441b8256106c0a540b7910e10e405b441b8cbe19745148d8912010f0e0268bc509190a7e31e854f0aaa287c29686b908460ebc38a85aa816f12dc29489cb0ca228a41ab835b06a2045405b8b5d1866246c27f829e859b05ec0ba831d02b9052e0ab812b0cb62ae4491814b078623ec06384ad059a209c522892b10c10f0e316865b0cbe241455c87e5096e0f0c41385030836129e2aa842d16750f0e32d86591246197c48284a711b201342e0811b147a12dc30d80c3062e0a9c39587050ea60f0c1c28c3918da34f427988ee894f17141d689d48837196c32f8905096e18b408d8d470a06221451e841a8297196c32f890512462ae40ab812b0542186430d84a711f6031c256808b059a209c5228c2d142e2ecc31986310e561c144b686e3070a052c4c484bd11b2013409280f50b8624ac2108c790812162c01481dc8297196c25388fb018e12b416688270cbe24144918ab90fca196457184bd11b201343aa812511de03d429184e905c2258c0a5871495c7196c32f89050a9e148c3aa88ee948b1f9459d85c317290b3630c861b0599285e32d812b094e23ec25689230c32186c6168bb30e5625b42e186e3070a28224c4c8fb011630da3aacd3d1245106e32d865f120a248c2b08ab90fca15542a7841b0a56148c477898911b2170402689ed0b861d524f6c31310c22cd44544989950610a438ac2070129129e32d865f120a248c2b08ab90cb2194421c84b70c920a6414b85c30eee0e7c62d846282af04ac32c8157094e197432f86610e2a224448a890306ae14a45148cb10c7e1a3c46e888516b63572442c4b7159d1c5633086870e2a14a45228a2906ae0d6c1ac888d110e1efc5068095110210a459447158d0e197c56e8505176e215a253c12b02ae196c30c861b1232244c32f81b70b7a241425388fb018e12b4154872b12da22142758bb710c1129e280864d087212dc4f641578c32186c32c865d0cbe19842538715018e12b40ab86410c5a1a1c349868f0d22224448a89030fc2229c46e83570a521b1c301811317ca13ac2838b0906222092089c42307fa025450481130b2e0b820abc6610cbe2624330865d0cb2192c2b98a1715ba14a451486c106ae0d6c1a8888f0ac217fc5e184f5087e2fbc27480b902ad2b7632f865d0cb225cc480835713e232c42ff8626942f192c2828a008e2b197c38a862d0c7e1a1c347869111f2240c46e8d79096e13fc22e47158cc2197c38a898991222fc448147158cc21c545228a2906ae221a38ac65f128623c2313c0090022004c3cc45738a12285a253c65b05bf24644e9864b1a922182151c501087212dc3248d3518d904ae30c861b0ae6031c256812b05461b4440f82cd89e20c5c58442a38ae612b406386190c360b7c151890b120e06dc154872b12da22142758bb710b10a8e253812b0ae612b406386190c36262432e857302560b7c16684a7095a110c330862705463572166c0c70542186430d82cd10462f2415442df894e15cc25680c70e2a0b7c4854a418022002400980148e2b129c0958573095a031c30c861b13121c54256866115ba031c16fc65b05bd262634386931012229c3a8c4ef06222c2238ac4ad018e197432d82df1229189e5e084a7825615cc25680c70cb6186430d890d1232209c2778bbf16121da4187872d0e2a2b8c154412b8ae6189c34c812b0ea2129c3688906825715cc313812b095a031c32e875113121a4c368890911a222842e0804d15ca1cac3a98d68931304ac330865d1b0d1d46313812b0cbe19743a889091ae623f23a8c6d10c4d04ae32d812a8c4f15cc32f8a410c4e262466086870ea235cc4814cc18ae629043138989088619846608d5d066a28640b64989895a031c32e82a10c32186c48a82cd066a2622660ca41178335cc6c44627948215cc256865f0cba2f0431e862d0d0e24544818d7311ae170402685c30c4d2f06520866117822b7419a864b13452f0632e8915066a270a56eca19112129062b984ad018e196c30c861b12320cd438a8913036e2626154872b12da290444247158ae6196c2b889c28ae72f044c486870ae6288447945739782262434986870cbe197408d8d911b162b74660857310121b4406188e30faa23f44838b9d11422b940db8d730e561ca44ed88d10e0a1b84132c04d0e2a027e10d8265013d330632e8bc113121a1c6c88d8b0d26197c4858903114e2094258831115a601346b988d695bb2f044c4868f0d2235e46c886930d0e18fc31686410c7a198432f811b0cb2330436888fd1116207c450835701862be439587290e0a1b8456e89db11a2363c026812501ea0b842e181e90b0e06b410d4add8b8a)))) (q (q (q (ReplayFast.packedGroup 6 0x27521b2c2a3044e049c32f804d0cb21ff417682010bf2172c20a89390c8a0d92151c2270506049c32f804d0fd220ec0858529097e0a8a113c6610c2e222c3a882268c2f185c3a8c283024e19843c18a4f105914d629a86c48cf70d5c17487590fd50a7e28584768507049c32f804d0cf60a0c1ab8b410eaa1ff2141c283024e19ec330804d0cb225cc3f788910a5212fc5ae808b110e30cc14f467b8cc20a0c33d8227111519ee1418617809a185c093861b86ae2d0230bc7ff0c2b1b44402454190be0cc44124449821612ec4d98ca9016d0a0e10881270cc2013430b86150c361a1c33d87510a8236243c185f9193e35cc1a08351110221f4596888d036e112415288870e4612ec21c864d19461ce414182fd046a2e4a3c1cd77024d15061878541101d1d4650c87ee8c330ccc3f5454185d6321a23bc00900262c72224c5c114690f1e210854c87871a3c34880128547272c31f8d6e825719444c141278cb60134403865f120a2ae408587e50cb20bac093884504022f2455d82dd16760a5c02e8cd507861dda093c65b009a201c32f8905054612fc48684c111b212ec47d848f15720bac08585c10256244c0db8389024e1e0c4b683c70a821122095c65b009a201c32f89051572196415184bb11f612fc48686d1123215c409542a39572196c026880705d6197c482810b0fca04ec15188451792017459d42a38cb601344038ab905d6197c482810b195204dc30c88fb017a04ec02287e50c3611dc3a882a3122616f40db82a90e521b844aa821b024e07a446c89e313910a8e55c865b009a201c32f890502160bac654813708ee1d44108861911f604ec3f2865916a601a405282a30aaa022c48c475185d60d5453487868c33196c32f89051572042c32c89b301a602dc45c82dc88ef02f432d804d100e197c4828ab9021619641758a111152186430d890d16160eb405b88d905ba12bc45c80d3019e23ec3a88826825715842e1864b02560a5c102864908ee169a151c5610fca0a8c64d864b13a604ac5028007074104ae2b087e51936192c4e98a9d00621ddc617812a97930bb410082d693070e7c4c14bc1885619f2245c68f091514d629a809496a715842e28a8316a6017c13a8094977b1a4c5e6444d873e076445743c78c321d4c4b683c7089a011405e8132975700946674b5b8216284259ac6910a5e1b02596c5c30c15288e25d8a22963b00443d24ae3826e04f4084805d01292b76004801100261dea529c00914a52b4e5928c9b075e0f2433e4a6d8d2235e2507c2050b4d0d966668365141d28d60db83890c2e186c51a405380a604f2522c05f0279272602f8094889318641c484a3089104e602b8139078700b411541278c2e049a151c64b0a020a8c63686890d1635e2093c5bf17790136026865d0cc2049c1e1888f09570ba45c343c3809a293c093c65f0786013432d811b0cb22ae449189050402049c47d84b70b96323c2558c390a4623ba255c9c90b960ba410089291996019c0528552824f196c0268ab90cb2248c32f890513922914093891311b2186430d84aa948b0c3c5a1412785d2080455d8126943f24d43634a17896e140c5ae49d58bf227524f6c4ad17e927562e589d4882b16ac20a85a284cb13cc13249d5965a29aa4ddc5ff0ace16aa407cc9f06a221f4188816d82da203a4c4c9030626227a442c8f9062622721e1c8850cba198444783c31b16013417483570eb221724b3c65d0cbe2402442c3c3149e013238ac6450402169c66580b68d771a3c48d46038a162902253c4431a5e34c2211cd790b0d0f0e026865b0236196455c8923163a197c100890505d2272455d88d9078623ec06385cb045a049c0d689130b76345a1e1c65b121a35d432d89d30cb6248c55c804d05d2080408d8b1d121a172c1188c7b008a2b4c1b98335104d055e21c84b91755052e28584f911dd04ae2208648816f0a6464a404d8cb60134422865d0cbe1984420883b105a0d5c3aa804d107a1b44026865b108a198441683570cba210464f8842809b19640958157009a052c32e8661011602dc1ab8973111e221c29484f3053f099434785ff0d8102de045865d0cb232c405b852914521b1c3478d6d04cb13fc25b8ce3001200441bf898a829704ac026814b06ae198438a414b8256013432e814b053e031c13288f6853f04ac0ab804d0cba052c05b8a290d2618fc32c826511ee12b41e14265825601343aa80b6829702dc089c4b716b902de32f8659196219744808973013e189c2fc8966813f1a3c6bf404d816e055c095865b0236186c3f188ed1246244c32f81b70b7a241404f804d0a0613cc41380c3062e0aa439587291aca1c1437088d9147a0992026c65b0cbe241425b8ab90fca129c026409f8cb6197c48280b7122616f40db8923025623ec6ac80c7095a12f41d68781070a34e2026c65b0cbe241425b804d013e148c2a7409f8cb623bc32d865f120a12dc61c404d8cb6197c48285bd036e248c47687e30236186c08982a90e561ca460987050dc2236451e804d013e087a089c65b1572185c30d80bd0186117c413838513da28d205bc1570256052c33080b70d1e1a4408986bb06ae0d6c1ac89730f7e2f0c04a88850846221c04585508227052c05b86910d1e18fc316865d02ae04ac08d82a1053e044c045860311ee1d5629485f90d8d) (ReplayFast.packedGroup 6 0x7442e882329bc30a3417182d8843f06dc10f479588221e542f84ddf8a5219bc5fe8265022537762fa886c9bb724dc6984b2b85322caa3e1c52f0f8537662ea81cd072a162a6cecd9d0f21375e6bc85809bab143427d8a409ba714bc6bc435f8d7e258a127c35f049e0c32611c4b718452d865b0894c81cf039c06a87769ba325a403780948a0f141c27b83f69b9f03ec397443f887e14bc2434dcd809a2b1a6e5c04d095a2bd26e4c4e10a75371e2698d5e97bf2454327887697232e445ef88789b8b21c432789029b8710ac3734dc1895a2af26dfc5b513dd21f613f828110f9366e21f852f1b35296e2e78a5a98bb1a0c62e45338a661b126dec68f10d92ca62138529165136ee2e786089b73108435c4db78b6e27ba6dacbdd099e153a6d9c281161128165028c989acf0fdc6b34db18672270a6d7cb5f108536b632e8b5e9acf00446b34dab904a141c485416189de058268cc6870d26229a212c4250c2505fe0bf8d188de3237c3784d13818e2ecc24b8b6181f6344a35cc6b90c1d1b7e29486350c7e2d8436f4da9881a11c446f4d618d8a1b0c2968d608eaf138c3ab4da7833a29d2378c8b50fa21bc26d2c51f08e533ae34a8cea9a5f10146974bcb97963196632858298bb0a0462e8ae49b471a2c27a8a5e9b430e4c2c54d4d9a6623723d2c00b00061e920bec17d08ba0e446a64c2790ba08fc60d8792901b0e541ed83d7014a01940118021184d17862f0880d064e211a05fc0bf0156048a025c63f0d121a2c0254d9f8d12180a6cec72d0559366e246899b09d1366628684648e331c6411b4d978d2a246a6cac0ed01b200526c8c0c31585363e074817a9b17035c07480149b1305f465f4323851e0c8c5544c3d8c7230f26c3ca4b02f535fe2b185829aef1754509420b8ac2170c54e8581041635be018837c9adb0334249404b9af21172024c049009530c64b78a5116dd014e0718052841b092c61885e504ea08326b5c73b05fd35a62da85af11a517861908323101515b62f081a90ad9359e00480130e1935963f283d89723192c3278874969316ec5a447598cd22e42248c4910eb12ba62e68ae896b719dc5ad4d638d0e286a19ec64b06792a663288a989a970ffc3564cad8caa32b236bc6510dad35163388d62824f19540934ce1847e3382397c04d0e5d2c2e33b8b0a958701345614c61809a19fa5c8c5b31721105632584148e2b18ec38a4ae989822ba2335c66b18c111d62dc847489ab199c26a4bb9809a2ee2629c64b18a522de1f588b68e4b0ca43924c67898e319a51ac06114691e1e325878698370c9c60d4b5b85d62d6a69bc5c31a95348e2e18d44867b13f419e4a998aca2a62426c04d10991b5606e86d4822319dc0884cc18a7a3302517c653145d347610889848c0714043014b358cde2cd2245c66d091526ee33689ba841719d41054b53888634da580c32f1a392bae1958d22955b0bc4575433785220cda525c40516a509b61368b008c470a34525444f8c46113a070c0e101a21e9a543c677150d124e249894d11962ab25d9c27f1765357600880091acd356628286ac9a7b142454247758d2e2f32290c7750a41306e60d8695002134e628286a69a6b017409e4b3f8c96174454585808dab033c36a4a9789922cfa3b2c6370bc91ac61d38a9686f70ddc1bd858e89ab16c43b2444b8866125422544358cea1ac20a3c4d5086a051a698cd31039206fc0e7875c9a6320a40ea81c30ebd28be0e38a2e9a5f00ac1d04d2783b2097a088c4410222121a68bc5cb0c09339e5c584070e4e09c44b44ce385261d72669c2710c09333e34b8151118e0c223a8ca5f0ea2326a392c4fd0e4933062588b730ff532b607289c7056a0ae43238291149e319c3bb46d7872a1b5c49e4ca3872a2bcc36bcd2708c50f163a983c48097012c36b4c9d8526034415d4c698c9a10ec6344c3b987631b256dc6cb10bd07d62d78ada833306640fa4c95839a3372598c1ad166131ee2028078988b0c1c622830c98f313e46bc4c5b81be2022622c18702b12f560708bd4986f18845404c2d82120fba60dc29d029a33ac0084b9183e22e42607c1f1173d2fd6043807894d306e45344bf1838e303a37dc6fb01fd2f962d98b6f0ab21cc4499877f17a6111c2bb4bc98c76334a301c4f90c052d76066894c96ab1a343554b5380560e8a1b2c28f06c92c762d385a10336306a534c38d0aed293e667803108c50f361e683b0946b1754508c42b07b90a163688842819303241428c9c941f0e542e783d693c716dc4a849e1821604da4eac65119cd02de32380b7156127262d68b7c90270e04409498389fa29024b3c93312922782407c51111dd1f9601e89c88f0f173c2c147839a0e061c0b9475989de03345aa475587f6228a36ac0db0f39032636a80c905491d4620184148db301cc3d9428381be0a0a30bc6751959105664d83a100622a721b2c64f0db10b6e34686a88547033c06d87a6852f033c06d87988507033c06d87b2844f232c156420b8ad2283a093c0d901da1c32026c1270cba1984447804d1006248c1ab8a710cba049c330888f009a200c4b3810b0cb2248c1ab82db05d60a5c32082d7188a082a093c661009a19640938283044e0a8c4b987ef105a1efc25f85290bf2172c6b789d512721b1c31f827314ce0252151c659024e089c15183650402)) (q (ReplayFast.packedGroup 6 0x2174365891700d6242408987dd085a258c51f85251afa01c470a80a702620dc22bac80311ee01ac48486cb122e044c67f8901142a0dc417a898513dd106e365891710ba01ac48487dd0aaa153c20d8b970842149404a8d7d0aea1e4a401c6cb122e2174035890902261f742628a2b186630e420d8b971afa02543c9c5f5047a1d9465c46bd86822b0a20dc52d0a9d0d7e2548c6085370bd418f837282ab1a4c36186c502aa29d41838305053a1d5a0aac00f05361d5c18441138226245c51488f716662b42089c06b121228a447b870f10ee200c02687dd02260d041a8893506ae229443e842d111e377c48084a115c21cc44998af90cfe208c2d6850306be1842089c11300d6242451488f709fe13cc6be85f5168e0afa089c06b121228a447b889b022626343598943122a235451488f70e1e21dc401806b121201343ee867f1bf216b44c2890f0c262e54305841b084235842fa85fd0c6e18e466e86bd1afa025441084e9038205543c94a29967a2454401870f10ee01343658917095a19fc2d6808b088601ac48487dd0c262e543058421126a17d42ba8a291afa14946da4b3d8e1e21dc40184ad009a19fc2d6806b1212110c59e890f1bf2273446a4b3d80d62a2c4844967862e13c44b34b338c9a2174567c06b121235241998d591c45250e035894312112a2e3258a8b139a2f2a565c30f06e528ae0358909159e15d23e1c06305f5150e3388a2a852b0bdc1a58295060d14fe17a8063098204f21b0c06305ea08ca17dc4c11679058e1408313054901ae387887705f62e1c42081b7009a1f741b088a505022b2c41183110da22454152872b0e1616f46308c87091e126425784a50a8614fc40186cf1202235447b891713a619bc21c864d197214d421588c300d6058c0b2813f017a1f0c2318a3f18692b2e5998b8710820bec2de870f10ee0134565895111ed2b2e19a850f0d590d86565851306c12ef632686a8970f1b4448a8cb3170d14d633789350a692e1e5c388030d9e245c387887705f601343ee836f126a37e46e188d4970f0bd41b986d1196624524f2c33516d1267e18f8cba86c31b3c48b42fb921e0d8417d41d380ae074a366c5d10c16192c08189e5170e0dc4302899f16760fb466a8dc301a631921b0c70f10ee0d8448a864b1b8e0b6c411831111490d86187870f10ee0c5c1898823114a0d84366891686c3217411f8351177a0d84693879285f7243c17d88231666371e3258b1b066a3892667c4390976118217dc90f05f623542e786d1122a298c659c33310b90bee367870f10ee32cc42085d10da2245432582db114a0a043058613076a14f43ee8917189617d41ff8d7d19ea135c26c88f718ca33e431b82fb12021f3c6e34cb3876a1c3c43b804d1a3a29f2613c3331965249e219892686c3217419387dd00e601bc03a8c2706c2333a5aac15102ed0c961928b5497bf173c518470f8e1e24245ef8b328dfb0a3c37e4bdf97be340e1978d04990f16f46874bdf865e193c71186ad0a16388447b470f8e1e245419782a117be389a387cc87111e340c177870f0cc2210433f85bd130a10dc487470f9a060bc440184a1120212cc46a8b290e1d1b7e33785290dbe1b12681cd0306e50bee31b82fa9c5312dc6404e219c422424713cd591c4b1aa4711c68b0d1235f2710c6cf0ae21aa26f8c6611b7312b45634d8f8cde1b0a643cc87122a34ee1978be8990f340c17186cb190e245a681c32b10b92cce3688914963f01cc6c74ad18d962452565c31b10b91d8619381788837106c420862d0c7a1d841f583ed0ba2375a3b0c5750e1f1b2c48b45758d221a3c6be441b8d32106c108862d0c7a1b2c368891712121a443478d7d0a3a23544c28c611be212a44018ad111ed106e48785bd122a1b2c368891712121a443478d7d084236e4630848f0aa5101627f84f3083509a62e48d3a833319b4635417f8b822c7a094c12f0252122204dc4e31595020e01584050749006e07d80c704fe01343b0876912b6079c39686e51a060b2c59982a9024a048c0bf82690aea006c04d803501060ea438781989c3f01341408685130110d62e58715086938762208105091132ae6548caa9c370ffc2174e1994a2253270bc2cb058e060c07f4e15926a0d7c4704be1800e071c5f045db8d1e176c3614e13813a1e52708c87d054930d61cb83911869307e3478c1e9b2303ec6c84e0f809a197c4384e0d8c8615ac0be494393a6250a109c3f700260024008837d070211720ccc213033116fe2ac81f10b7d382e361826f0bc9382623c83ae9c0f14a45fe4a7789422d9a314c5cf14c516fe31487370595065e04d8196876f2f4c39489550dc216fc0db855919fa29dc1db857693d727ac1554a078522281a702c42b0c21380e19680eb02f533be3168633069a33ba16dc31f05b50a7e27c829e949b1a445264e01848609726ffc31310bd0c06062849a849b0c04137824c9bfb14046fdc04b14bd37e62598af49bef02746904d518cda3542675c0b1016633aa6fac695188937ce2dd8df1896631825e6c5d10c25128e02684a315e9093e3498bcd029a093a5fac1db1be129b60bb817b1bca00a45fa46bb88ca1aec53686489be3071c1c04def8d221a3c008815c9bdb1e4c6f5c5af0ef537a649e81c703b60dfa6f3cb9d0cfd31ae3478c6a9bcb10f421d815c9bc7) (ReplayFast.packedGroup 6 0x1aa2cbc59700d516ae2ff806a8b4f17cc035459b8b3601aa2b4c56900d50806100806a8b4b19b403545a38ce601aa2d0c58d0f9d16762e5806a8aeb171c03545678b9a01aa2b0c58d0bad144e33a806a8a0f171403544db8b9201aa1fbc58d0f51083e2c6820e879b16ac03543b38b4a01aa1d8c5a300d50ca62d3806a859b168403542838bf201aa0bac59d00d503c62c68952811f159c035408d8ac201aa042c58d076501062c68604807f16341d8403d925201aa019c5c300d500362c6867880170d443498d8e80070f3400680030016198401987e10da21f5c0428041007e0fdc27f83ff0f66295404587bb13de1f4c01e808e807f00cc3f086d10fae0034001800b0d961ddc1e68661007d0106020806b0016021401987e10da21f5c00680030d961ddc27984d70f66253c07889ee80870a3c18c88b28083021401987e10da21f5c006800300161b2c3bb8043008226ec2fc81970e4e0fda042c085079a1984046867e81f30d041b5408d80661f84005800d00061b2c3bb85ad01e22de43ee408580661f8436887d7001a000c00586cb0eee021450a87c719fe0232078c0330fc21b443eb85ad0b6a27343e3408f810a19fa046c49d0fa5021601987e10da21f5c006800300161b2c3bb83cd0582010c2478c8116d900ce36f80850d12340c006800b000602343eb85010f6600cc1e6866101e6023c4f787d30f7e2afc3d2408f810a1a240218041001a000c00587b9066615cc4e18caf1bd902360428689006614f4661864d1a921ee2042c0f907ee003400580030dbe03c43d984d709ea005436787770f26129426d808d006629cc275878d079a023c04281130f7609fc0668b09061e0c443548b210c6622ca07cc00d0016000c36f80f10f660ffc282801514aa03e2089c64f14b103c627c8574806703c40068003001600cc00a86cf0eee1b443f08d630f6603e62528ab7079903c60068003001600cc00a86d10fc20cd436787770b5a298c6f685f917d500ce1e68661008601040068003001600cc28385090a061f843d986cb01161ddc36a89bb0bea1e9403584ad154e1f1c213867f0b5a1822019c00b0066000c00687b901e21ddc292854f091e0f3433087c881e31b2c69e87e0806703c43dc8033011a0034001800b07ee356403a87e102f21b2c0ae85130eed03c63dc83cd0cc20034001800b150a1f843658777007f1a3c51f85f5084e29ac52387c716461f4a019c31d061e00fc05e853d02be0f3433082c100860034001800b136a0a1c19a87e10d961ddc19687bb129a1c8c395895b0e0a05d43d280f101f238a408987d316da0d0c07d803282eb0f3401f80bd008600341418cff142a1f4c3e38493154e1f6c59287dc807f02340428003001600fc1f683f5059a1f84542807902f605d4194815c859b00fc1fa83ed011a0214006800300161b2c3bb87b500f20b323dac08d00160cc41b7817706a2057201fc3cd0cc20234006800300161ee401f833102ee026c0ae854f091e1ed43f086cb0eee1f265ee81970f8e2a9403547b59a7a1ee20cbc66d0bf2293201fc3270f6900ce3e480330246065c092403d807a00fc25f82f102751efe01e803f097e04d23c9c043007e10c421987930fa51b5601e800d007e1eec36a82f102651ed60bd817700ea05441fb47938cde12322b9c6350c561aa21e6c821104615cc3c983cd0f7e15cc33a806b008200f43da48238f7e15cc02088210cea01ac33b8659007a0034001800b16da19fc3dac5ad0b6e08c43da48218f7e15cc33a806b0cee1964006800300160ba417587b516da2d7a387c49918c115d628583f68ae715d40068003001615cc00a87bf0e1e1eec02688210eee0d5c6ad82e905d61ed43d28a1900d616dc6874821801a002c00185730d9e00522bac00d0006002c2b980150aea1ec636789d28ae715d43df8041007e15cc320868b0d120b8466683f706d235622b9c5750f7e15cc006800300161ddc4f883570bea24fc65886331a720fda2b9c8210aea1efc020803f0e1e208c3d882eb05ba2e14319857290471efc410865b001a002c00187b3008200f425688230f6a0ba411885d10baa1f6c57a87c69047003400580030f6612b441187c7086e2b1c3ed4823895a2dea410c5750f7e0034001800b10420054367877713a61c3c1ab8a190f76356c035804d05d20bac3da8af716bd20862ba85010dbf2edc3dc45758f7e010c020800d0006002c3f085750e1e1eec36f86cb16da1ddc1ab8d5b12960ba403587b5100716dc63046df808200fc36f4793807a00fc247813a8e1f1efc001862305c633322bac5750fc11b7e17582d706ae2e0a2bac7bf008601040068003007e002c36886cb0fae1ddc1ab894b0dbd106e1288258879b196433f411392b62b843e98a17170501ae42e841b122a2edc089806b1212217420d8915090a2104567864b121e16f432688f70e1e21dc318862d0c5618cc1998d59009a13d42848d7d104603344f78901097e15d41b7837306820bac447827f17a62d9c39184a912b623541648427139a03d42a9860f0912063c2fb85df079a0d9c09a8ceb188915d6089806b121212fc42e841b122a2b3c318862b06661f745b18529152e357a20dc06b12121c3c43b87dd0d96245c20d808b11ee13cc27f8d7d0bea2d1c4708a1e88371b2c48b87dd083624d42ba441b8836))) (q (q (ReplayFast.packedGroup 6 0x17924c1c59d1167169c30540318062242c38ac3330c9a2edc6cf86a88ce70a0418882a489b3123c630441b847e362a041c283116500c6479804d1216020c06384ad083620f4018888b16ce241c3258a4313ea1cac55f8b7b148e25b42db8aa30f4a1b7c046838511c2273c33940318836020c485804d107a23cc2568abf16f616b42db8b9d11a2144c3258a630cda1e9436f808d149a1a9c19a85150062254c26c86488837020c479841b12150b7610085130e2a00f416e80451789208608a818b06dd106e0268abf0b5a106c4838a2b14c5106e0268abf0b5a182c3098df90b5e23442d385c31b86107c52088590d160ccc5db86a909fa1374319857d12d22c1c00381cb083515f649f8308855316b42d786648107242c3ff8083055220f229cc5ad18c10aa6154888b14561112223c43500ba250a19ec94306e10aa617a89e5103e2b2c154890d11e6013413f8b5d0e46256c5b4831f11420d1c5cf833d03d22ddc03185d504610cf6391895b058e19fc0f485ad0462018c46885b50b76241c20a8aa10cf90aa647989e5103e033417a804d0d0e12ac445827f055219bc65c8a7100060dcc1a0805d061e2b0c5ae80f50e4604ec4ad848f058e272433f42a991e623f429c84330d0e1acc06682a9120e192c62586a905b613ac1878db311410aa64f785bb0b5e19e446840838ffe23cc026890b04220aa404185391bce23f46db882081071a1c35988f30cde186c44584470106241c3258c4b0d520cd41b48cc317122904523857c81071a1c3378cb90006186c4458a4311e615bc4e886790982230c215805f01060f641d3833c888f09fc521837306e20c3c19a8341054a207c391872b0e5203344ad896d12aa2dbc1418679116623445bb8aaf120d0cf62de804d177633f433f8789088e2892154ca4304221ffc479804d067a241c5ce89d10cfe14e41548335088a222c1b7834117ca1e4c42c8bb71636260a222c2eb06e50aa602682110ffe0cf45ce867f0a7223cc24a848f1486241c4e883b5121a1f54471881f019a0aa4391872912aa29544508a6b11160bac0858b0b0ce627cc2ac84451c3d29ae391895b076a2e7c5198a6503d203d426d85ca94ab1ffc521804d04220cf45ce867f0a7223cc40f80cd0552125448389d1076a1f544718b5b1116299426d8673063e123c1da88f30d5a0b6c319862b0c6229545a6851494cb1ca44aa86e10e46256c4f9838d009d295624784d716ca120c1a08be50ce50aa64fa82a911160a045ad88a093a301345a488d0867b290c10888f3009a0a8432582db11420a0419e82a50e5625b45238a6306660cd440f80cd14aa1b7c33e8385006227440ee88fd033617244688b7716f529564798a430c960b6c450833d05020a945238a63066a1c8c4ad890d0b6e2a9c63088d1091e14e452686a70c26107c28a84d714aa303c4454a5585d6042c33b8b0b0792301c2434a4d8c9618f434586890a3a2902523c0330b9e2cba521c1ad036e241c61388589477041c16b4a2b86662162155c31105550cf6187831110b2207c4e18b1b067a1a245204a29807e268250fcc85005a03ba027c1f104fe01341658b6f030629e46908267013a013a50cc64d05e22b6250bc4390b46192229ac65515ad000e00185348b1b000c2c64a0980062fd2502c003186927fe0018d6e93fb000c6e8420b8006082a4f3c0031b111b5e00186d69377000c65148138006204a4dcc00315c526d60018d44824f000c093499d800629ea4c2c003197d258e0018cd68f53000c3d44679800619e24a9c003185d253e0018c509297000c62348c78006231a1bec00306f90e0e001838287e3000c1f843f380060fca1c0c00307012476001891c9287000c59d4935800624d249fc00313cd24f600189b88b43000c2d040958006025211dc0cd09e212542198b088293127455240b7816e042c1758ca880db000c19383ff00e6052412b825f047601b404a479f8972120a386c0c318a9188e343804d0cc21e7432780030f3e188c338870c9253320c24446cd865e0bbc1b941978bfa0d64363406b832e01aa2c6c58d0d99248e2c68cd28adb16342b6426984d201aa0ccc19900d510d621a806a922f37a4035491598d601aa487cd5100d52426502806a841b1634106420b841601aa1c5c38b00d5240665e806a8daf1b5c03547518ea201aa47bc58d1a39238658e806a882b105403546178c2e01aa46ac99d00d522ce596806a914b35ec035488f8b1a353a38ac71500d521de5e0806a90bb34dc03548418b1a248a245c48b00d5027e04f806a90472824035482195a601aa3f0cd7300d51f7650c806a8fb72ba403547d7962201aa3e9cd2300d51f3e680806a8f9733ec03547c994ca01aa3e3cc4f00d51efe657806a8f772e8c03547b9974a01aa3dacbff00d516162c2806a8f53290c03545a98b5201aa185c30b00d51e9664c806a8f27304c035478d991e01aa36fca9d00d51b5664f806a8cfb326c035467993fe01aa33acb2500d519ce601806a8cdb2f3c035466596f201aa302c66500d517fe5c9806a8bf72c5c03545f98b1a26122f9c67d00d5175e587806a8b9b24f403545cb947601aa2e4ca8300d5171e3e5806a8b8b27f40354203840601aa103c20700d507fe0ff806a8b3f167c03545998b3201aa0fdc1fb00d50816102806a875b0eb403545c38bf6) (ReplayFast.packedGroup 6 0x20f40f880bd0cba16cc01887d5036e09fc20d8bd312ae282c61887230e521b2c2f3826712b6257437082cb0eb2086c0c18e12802f03c41a482a9002d0d2609f88590caa0b8c1958922802f1ffc160885901e202f4483865d076a1564087883d0b6600c409f844310e606dc20d861b055a2284391872b0d060a0462e873912ba1c2c630895713d610c4365848f15ce17a434e890d06ae2a5c3c2815f09da287c40f86b101de005c013838f04b61d1411a82510e7e0bf413083488d6319dc05780b305c21ac4244481f801e001c077478590b224ac40f441b827e216401883170626207c20d88a081e3241c09f8859006203c43e088730f0a0c5c189881f11420d2c49547c18caa0b8c146832b05711e1615487ff0c36228432e83b50ab2043c41e85b3006204fc47187d5036e0a040b18c6112ae1c8c3958729091e1284573895d0e1625542bb86cb070a1a74486845f10fe0d5c4f889b5152e17ac04b8dd50dee207c06184ec8c3721641a58b8c81e3241c44580f10c362b1c439461b827e131c08d810f107a07c432e83b50ab216cc01888e30faa06dc365890d0c360e142bb877d0f0a256c396871713ea348400c804e8c372164087883d036e00c435088a102c6294409f887f0bb609fc087883d03e216cc56782cb01ea1b0c2f581350eb201143c887171a41176e3158c7c81e3241c078861b10e503c609f89071116261425c84390ab2043c41e85b310b219542318461070a0e5c48b8aa3121a19bc3e081ad038615dc078877d1baa256c56785da930b043c41e865d0b662742078c13f10b2075400a843d0caa00c434c84b9130a118c20189a90a3203c45f748f3827e195442c82b50572075448b461b8ffe222c2ac810f107a16cc018813f054206dc13f8a7705ee23f421c84b90c360c5c061896f13d61c8c1c286cb12b62574231887f121a18ac5eb461b982a0dca223c31b06e504fe09f8b15088e207c47988590062305430d88731616022c2d2828301260dbc1ad8935133a2c4c61480cf1bde026c360413f962a111c09f88730c372fdc523413f962a111c4798b0b103e186c445827f021e20f442c8031182a0dbc045809306822b3c4ce88a10e6204fc34183131ad52c564798b73162a111c60a810f107a2a8c486836f06ae24d444588770cc22dec4684b1591e61ffc087883d0cba1e062db8abe888f23cc22388730f022c3e3ff8ac790b20cac523c2f106e51e060af8859095a0cac5638781035a2c3c12f4781948e241c01880c502be2b1c2d689ef11fa12b4365890d021e1e041c488d115e21f82587c5ad00621b2c4868af109b60a0c3078ad381462c52523c15f148e2b1e256885906562b1c0eb8c19132234a2563c0310d9624340878b9d15e21992223c8f3088e1ffc0268031021e20f425686cb0cfe24343d6c5ad0b6e1992223c031062e0aa44458b5d04fe08ec36588fd121a1c8c4ae895b0236043c41e88e30faa111c4838b9d16ce06dc5bb84a914ca1f82223c66f021e20f45238665158e182c3098aa70b6e07c42f588d112f6130420f80f5087e2902154caa30c36243201ec4470079043e5858859161e241c3d681bd0392072c4398015009a043c569867f091e0aa4490866f1c3a00fc56842a9895617543d08665191a083a087c7ad10b20724439804d037a072c00a8b0f120e2c2c3ff8df311a217546e182a9191a182c309867f012a17d420f848f15ce043c520866f087d2c4665c80028f5b2c3c4838b0b05521eb432c866f16220bd44e84b1196162c4458bc93506e12c4658587ad0cde23f42d286591b862a3e0a488d08f5b21643d6887305de305a3d6cb11151e17544688b0f120e16742ac865d10b22c2c1548df90ffe0bd42558a7100ba222c1a0822b03d20fdc4f4825b0e6a028c3ad87ad0c1d257e195895e962b10042174b11961624d4547859d0baa234432e8b0f120e37e453887fe951f2c3c4838b0b15ee21643328c8d0c16184c32e85f5151e24d42998a7114821ffc20f8df911a12c3e5858af710b207342e8858b179a32343058cdd07fa17d45208533151f028c052825b151e08ba299c6910a652c2e551890c960f0ba465d4af790b200c43508a6a95d3168c1d68c7695c707342e8825904e2182a570c00501b601cc3c1427584ea083a56cc09302a92b5e2e789f892e318fc21c843b19a104563378439001e116c1c883c3197219240018e0d010e14bc21f897102292b4e2d785bb11a221dc49a8a7095a316743324acf86820d44540828711412b1e2fa860a955f32e43d44aa38d9600c254ec20105d22c544a18434952f00c4365890d0bea1a3c6c74a8388060ffc1ef4a7397de35e2514c48f124229cc5144a7b8aca0e0a53accb9012929ce01889210cde29ae365890c8f430bd43d04a55806602344874a438b4a0a0c361496993b6333c4904107820e32aa491cbb11b29245e14882930029242e48b80d90dad180e0c7836c8063242c01888730c9e0cbc52186030a2213f46318a408c07290c4858603006221cc42c8cc3065e193c08986a905b61a2c28a840717161c9c4b489230b8529360198c529487242c018887314570cbc35646039456242c0188873065e1a2430186ac945700c44398d031215289614186c093a32b9c33f403180622162299c9350a6602524cfc2e9133d05f6326860302f92726344808f0b4e)) (q (ReplayFast.packedGroup 6 0xc42ce83c711da0a0c49c893505060c2c68886c6878f00c403588350b3a020c00583b5078e123c24e84a911be236c61c81c313060f2462443c780d620d4041800b006201341e343c995162cfc6d18d78878f167433f86cb0b7623a44738b3f1b46260c6bc8a8a81071b3c476803104ca16ec04188e6871f1b4447442e18b7609962578c6080d701342e0867f009a05fc3fb83b50062123c257849d0952002c46d88df08720994476852900d6042c48e42658d9623a43268501187237ec624406b91be10e42d18529123a04240358e0714a609941e3426792de2f1c3ac410f8822103420585590b620e246384031809a099c0058031119216d453e4031821e236c133800b094a00c44018834821f043c2ac88e70aae2f7a133c10f0ab2239c21b826711da013401f88c90292237c3378c23154e236a133c10f0ab2239c0e186cf0016099c199885084cf368c3258a630d521ab42e786890a0214144648aa7106100c608785590062239a087c04d021e239c2d780150f221cb433f826703861b3c005885106661c5469e88db102e12b406687f7090a111441a8bd31105099e08788e70b5e013400a867f091e1e4439688ed04ba236c13388e90da2002c428838f102e0b8444184ab106a06dc0b186a111310e3e281892b172e24d2170c317129a25bc05e80c3106a1fdc17a8d35162d099e026810f11ce16bc33f88ed04ba236c4e9864d1a92214212ec4a5154e125400588c91652237a087c10f006220d20e1c6cb11d100c62e880310fee070c00586cf11da0bd42d08370838700c43fb804d04ba2324553814911b6237c32884c51bbe23b43658dfd11d100c6018872b0ef2070c005804d027e232412ec5d11399070e207840b09621b3c36888ed11d2192c53089a309d60cd42a28195102d00c6018800b0d9e1b4447688e90c96268c16d833511322be440b4031809a00c409fc4b31549043e02682a10b6e00543c887370cfe123c08787f71a1e2afc25984a10016236c46488df0ca2173c1ca84131a8e10e45248404821f16dc026867f091e084408788db027e237c042849d0692232209fc6510b6e1044206804d087204ac08a803f1366220c13f8c4303e20b2c07a813f134219bc476413f8d960d1c47482db113104562e780f11461043e2528aa7001600c621b88c8802b1034208858e8017002c0878115027e070c32a88730c5a2e7400a80310d9624343dc87a912423182005c10f107a0454483813f0386195443981b70c5a00c400a86cb121a0a0c0058a430fba2cd4450887d068224d4341831302c630a43918a410e722ad42ff41c384ce21cc12e8031021e04545ce86cb121a070c00a813f10b20cac3e087e1148e25cc4e84267802a097426d810f022a2e740e18031027e0134365867f121a123c14185a512e217cc3e783c908c509760878115173a070c09f885904ba25a413382e106e60cac630887285c30454483810f107a0bac5b3888a84cf23443ff8859022a070c483813f1be621cc3e0888b0cc237e212ec25d10b2043c08a8b9d0386099c439832b17d223cc178888b13b62ada133c031021e04545ce80150d321b2c4868c61050624843938b350a31097642c8115002a04fc087833112560dcc17082f105d6222c1c7841b1baa099c3e5897900de0974570819d03c5106e0e18115120e04fc087883d12d22d9a1c7c01500620a0c53542e190b20cc40e18115002a04fc17085a71baa361c58242e190b2070c08a813f05c201bc525826716090b8642c892b0662070c08a8015027e05ec0b98dd509f6099c0c387cb011e05744bc825d1bca02e452785e3142e1342133ce1b0c1d070e0e18af71141070e551890d027e099c43988591b2a070c00a856901da245c32a82830b4a25c432483c305c2183c569832b04bd0b8620f85f284cf00c400a86cb121a099c154c4db0cc9099e00a8281006202f4572810f022a2e74365890d0b4a04fc20d828312e2013433f848f0e461ce4341892113b62cd406f80e304ce18b43dc8a4300060d0461482fd148208d42ff42678c1e04fc13387271599099e08a813f00621a641d1851918d9045600a8033154619944864017893a2ada00ac13f021e20f400b811511fa099c0f481f1111619dc154848f071e173c209839517be33dc62b86450aca0054057811105c2135c1aa8357082d0e3e01f89b313b50aa60878dad1079099e087883d0b6e19744b2810f107a005c2db82a9074e197409f82670693173c1ca8bdf07b6203467b802101e10aa600b81150cba23f442c813f055223442e7839517be12e460c858b19ee155c43981ad017a106c6ce859285530ed4133c26713b619fa133c03f027e045447e8439002e216425d812b04ce00545858565038a19445f1866f0552262c2fa8dd285532a640e2865117c62cd41e18b591af1099e25d84391c3a0414069863b0cde26dc51c891c822b005c087883d08d2199c2db8a8f027e21642e7839517be162c0ec89d101e30e54263893c802f005c483811510e61974468810f107a16cc09f80f10cfe28a444580f508e9045632e801711a2241c6fc8b0e81e32344087883d0b6604fc0a48df90cfe28a447e810b0ffd005e0788907027e216401880171116099c4398655065603940768d9501b2261448b81c3166e208425c86cb121a19bc08a843f18da2acc5204267821e) (ReplayFast.packedGroup 6 0x274c19a82ae821f1a24345810e878b142c232410f821e21b40eb885280971a243458d790c7a012c64b435f82be03ba025c57513a6070c34388410c96012c247892e855f1b3c32584c3055e131402542af8d121a2c6bc863f0c7a192c2618465103e22bc356802d0666077212ec4210a8d043e4e9810f0d5a070e36784c2821f1a243458d79021e16b432586a309b2012a087c63d192d020e0098d8c81031b3c282407f8d161a24008801300120d7c3a3407d89be3502035c4e509ce1922018c66f0a1212fc2414015855e0974035803110d60f9403e808107c20f8c03f865d081a103c04188db078a237c24a84710ede1d6c00a87d90792070c47682ef03a2043c46485d3196a2c5a1e2c3c911d20f142848784878b1014464810f04bb097441a410f87ca01f404083e107c601fc04188db00d61974254810f0fb216d4018886b0822103420582ef192207a46f18595008a0f143c74405897a0f2447483bf04ba20d420289350f090976035865d0106236c2db877911da097433f440580d600c4435895f10a10efe214800a80d7020c46d806b094a12a4464838989b6199a035c3c900d6070c476406b881601ac47385f3119216ec04188db071210341df874f03ce1b5c2d18405055e1084141841a8daf020c46d840f11be197c6d4441b8a122cd45fe841a8be710141e488e90da2109a202c40509b61674464883516f6196c476859b8506183a270c5090a91101630883c909c223a21ebc3ad097a0f5a1c7c42707ad01ae046838f119201ac4358653006616041c788c900d621ac0468033080a076c04183c911d20e841fe860909c30a0c3c24405919201ac43586530b050e463308b7a871f0f2447482af0d9623b421385f28717074464e408381060abe1e4838e83330e5c31c843d08760e0450285a7071500562d7801482eb10e40cc808d14e5020e041886b00d6232421380310ef217cc47640838106239c20285ad0b7a16ec2d788351192109c24284270c220e44213843f0caa1bc40ba859b0dae0f7c50284e109ae137c4eb864913ce0abc6bb46d7887e1bc41e581a7083613fc2a34391884e10fc3788a3507ae0e4430885c30b4e0254293841a8b0f109c21f8523075a1e4c50283d6880b1bc42c386f1080a259446f86f1080a1b5c59188c8802b156400a46d78de210141e481c311da30ac3fb80e505e204f41b8805f1269161e3bc850911d9020e3788587010623222c3c651087e0e542e78a49034e106c27f89bd0a39069e26b84df08b9020e37881a7106a1704202877911da1424041440587ca0f8c1f0808100fe01f432d865f080a23b20d3c6f10dae17442c381a68daf0ed425b8e090dae237a2c3c06b05de21aa0d3c06b10d607443288411081a102c4a580ed01ca036411687f70e8207a40d381fb0966161c32e85b50b2a0e1463783be8f5313cc2a546f18f821ea41e483e507c60f84040807f00fa070c47687d51192052401f86f1087232823eac3c9038623b43d487c3084e15242798a3f08351f3e21c8c3a8f87108427f85488f831ea41e488e90d9623b414187b980161b1c21689348f5312dc262843f11be1fdc46483af0dae239c32f8df88daf05241e488e90cea1e122e6c507087e242c1ca85cd0dae0f6c1eb81d103b6039467447858d9623b23bcc3c903851cfe337850917f905f60be86a687931de41e4803110d60cbc3c286890e7d1e161e480311a0621aa3bcc3c9006221ac327832f0d9e1d164e986a88c0713d4301853a8ccf109c30944058a121bc21e4c3c9119201ac43584050cce23b434383c9119201ac682886a8ccf1d141e488c90cb616ec367867f00d621ac24784a911b6130c333474587ca01f404083e107c601fc3ec83c9119201ac526886a880b0ce442843c9879221ac197864f080a136c21384850d521cfe345841b0d631414356469d8a121b02333c32f17da151c2a584e10d12352c20d461b82fa17fe26186aa8bd313242a342dd8b3a0b722dfc6690b7d163617a858c8bc713ec5aa423b862e08ea2d8c3eb1bad16860268c5c8b2706dc5f2403d85ea00f22aac35115b1052633381488aa717543d0455185ea34d22a7c2eb0f85107e20f8dba82fb10fc0be453d8ba22392265c53d0995134e29e84d2899b14f426645198a7a146228ac53d0a29134629e84d0885f14f421744178a7a105a29bc53d0a6d002e2a9800a8a9b1544005454b8a9e002a2a4c54d0015151e2aa800a8a47148c00544f789ee002a27ac4f5001513ce279800a896f12dc00544bf897e002a25ec4bd00151326264800a8a8b152c005442d885a002a214c4290015109e213800a8a5b1524005452b8a56002a294c52d0015149e293800a8a4b149400545098a52002a210c421001513fe27f800a8a0b1414005441d883a002a281c50300151406284800a89db151c00544c5898a002a261c501001510fe261800a879301ac464803109b600c403588c9080a002c21f83c9106a013421384850a8a106c282843709d9151627a8da309db28544738db90fed12162d38608887f01ac464803111b610141e3c3c7001510de325866c8837004c00880090e810f261e4800b006201ac46484058cf21b3c47643c9806201ac464856713990f1e280889a82fb18fc344868b02f90ca62d183ad06510c2e0268abe81072c8c46f406b8106002c0358835076a))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdc41a983550fca0bec29d4129891e023c090880711b21274254890511f6042c4d9803f05d6185c09b8ca901a61dda047c6d10242201c4498ab9011e139424781291226077446c803f154e052447d8905087209e443d8475076e03d405e89a1026a18ac5d585da83bb201c24784270a8e002c26b81dd11f6140c413820308d214ec0c6820d10f603941788136841b15640f8827f036e0c5c4ab82a50d361c8c4ad898108da0b2a101c48f084e151c47d8503104e0ed425a82b10ee621ec3a5827f036e0c5c1d582a5178e2eea0eec48f0a8e022c43d82f107b904a636881290337109c2e7861282531b4409088071572023c2db84e5091e236401f8aa7029223ec48284390ca204ac0cd81dd0842181c21682030af615fc106854b130e333c291852b0eee23bc04a82470bca190431a8bfb02520dc2106c43909e614b4477891d1316041408486350eee025412385e4840710e40958651127a31b423188af09e614b406988ef13161ddc31a819d0bc9077624784390ca2151c27f84f311de158c0ee8463115e034c4a7886083bb123c005852b0a8e13fc27988ef0c1e17dc04a85df0afe116c0ee81350142096c43041dd891e002c295854709fe13cc477860f0bee025404b85dd0bd6158c2818827087204ac44981f1118a1f8c10880f5020a12043bb891b041a09f414888a9184a0b2c43d86830e621cd4499873b0eb603242ca871f07ca0ee44d582fd04c609ea0cdc6130ca210b40ee854b18da148c295819b1af107762168421087213cc29688ef123a04240cdc0950bee182a047cab90da204844038211051a23645bd848f093a12a448288fb0b4610e4047808d006604ac12481dd09e614b40cd842313162d5c0e3837e83bb092421684390256194401985a30a96261c63685230a561ddc6bc809504061e320cdc421087204ac019808d0b4613cc29688ef08462d5c3c6894f03360772124c0330a8e12140c8408f91b2127448284a911f6123c173808f0a8e13fc27988ef0b4e183a047c43904f221ec48988930d3208442108607085a09242a5852b011e0252124c4390b46140c279852d104e23bc48e898b01ea04242cc8249012909e6072865505e2293c09e8bab15d9092613f81b7062e0a94391886112b608f4426834104f1023e21085a30a4614b447787cf011e18b432a85e504de09b4124823d06de1efc19f847f01be117c696813485cf236424e8905095223ec24785070a8e152c210852305cd141e27f84f305cf22cc477428d8da20e22103c42709b602342428a310aea23ea068cab9051a0b9c543810b13c232a406888b88243048436582070a0e139433f8b7b0b5a16f446c8913011a28c2103c6cb11f6081c48985bd157e141e0268ab910f60b8c1eecc1710c10f5e21384db097a0eb41eb854707ba2d3465242078da2048427280330d96141c46c8b7b0cb2013432f8ab910f6241414682e30c2610b44a18963040e3782283c12109ca141c3334575884e002c2a384d7011623bc43d86530a39048625681210b0d108e3288d7f08450f9e21d84f3117d04860908651094212c408d86cb147a24142e782ad872a104c524819189fe13cc4774121894212cc25684b1091e046c2c385750b6e210436587e3147a24144898427087215642f985230a560ac443d81b7180a140c27f882711de030c18b82ad0e461cac394895d0e0a25542bb860f070a17ac2fb87590b1e025444983a7012e19dc1ec848907ce011407a819102410ac648285f30a4610e42138c0509fe23bc43086550656305c5f4860f112617ac2ef875904b21e240d682b10efe269c4f945f3884e002a2c3c6cb11f515d625084b102361b2c51e890509cf10e42d183ad0f3e136c2c344e58b6e210433f44d98096192c26c89310d51136623888fb09b2274c32684b109bf130c35344d9809a11c447d8b7b0cfe23642d685b70b7a244c1ca87a488e315c425688610666270c35489130c9e16f4630887a883703344df87690e5a192c02689510b5a298c16d830f12d622a2208c4f71011103e2d28a2488170394503440389fe13cc5e142278c96325c2c18385035a089c2284015802a2992027c015009d006e00a801a809300540244375802a0dd21f3c0150ded0f9600a8c0887c7005452e43e1802a0f9a157c0150db901fe00a86ee806b005401a404b87ca01fc15786890d1600240098011009620c455386290e8d01fe03f82af87ca0f8a03fc04b07c20abc34586890c7a192c4188011002621b44ff85810b5a141c03f43e58d121a2c15783e107ca084419980830806211a202c49510e1100e02586a313a6196c20184050d46102c4e98c610b5a1b3c206c4210c25102e24784a504b910164668b7b091e12bc12e44038c7a192c28e43e587ca0f8c20183331051100e1f2863d0ba22a8464b43e5855e1a2c344863d0c960044009883713fe17442c043e38f621ac21f0c3e313a6196c1f085ad065e0abc0eb81c703b6192c3ae89c5157e1faa1e4c4ad07910f8e157804b03ae21521f0c32f055e071c34586890c7a325c4ff801108061ab21e4c65b0cfd0abe34586890c7a192c1578011002600241be8588855f18f432585830b5a162420183fd13a6196c367867f091e151a087cc591011012e34586890c7a192c6bc8589021e142c356864b0d121a2c6bc863f021e142c23282b30096) (ReplayFast.packedGroup 6 0x127457a4151887e109c2a3402b9bf2235a006c2c10d661b3c1878469001a0cb40d18503005605443568cc683530fac210854d031e14ea0a8c6cf061e0b043598469001a0cb401581510346140c5428b1f06e60bdc0d4833703ee06f454a41a98a0606a40bd41f783461b3c18782c10d6611a40068151065a00ac2818a8508b2128433083730cfe16b407d82f7163e24ac05e8337037a2cdc0098ba1008a07dc1b3818f045e0c9c21381fa88b31fb4189880483f707ec365814911ad07de330892f03ed0cde06b8cd906261e9a0d4c92b0a0605dc0c38de506ce11842328ae3087e292a015c50301d6380c0bb802b035224ac19b8075030e204c6f28293158215da0d4c5031c0600ac63d81a8865b187c1b741a98a0603ac0bb846510ce10f44be809b14da10842a6402b81d6110c00380290056219c19641a385821acc23486cf061e003417286cb114d054628184c501be261c2a5809b02ed0036281815106de00342cc893f085a15342a3853b08b22d520a8cd1b0a0616641b7893f085a15342a3853b098a054417b80eb02ed0036281836f0b3224fc216854d0a7637241fa815102ee05e406b80e900de02841f888c719be0c340d481a300fa08bc006859c8d2f132459c4609884e182232cc2f50b3a07fc116461785e20bbc3f445f1811a160a03fc07f0e39113e1478a18871b182c0318275942609d2182c4210741095e189831710c222a4036882684a7148c4774243999608fe0f48ad513d1054e14e857d02a60252065c0cb071a113c53440e781a22112036c31b047e01b41f683f518361ddc0398e0080db0c6c03680e7048623bc34b81510ec201bc03988c70af9090e11f807502f20534686877681cf3384036c31b00da25e449f824280db095c036831b060a094c073406d82a223bc11f814d00da1dda121c23f152a097c12c807304861ddc3ba88ee808f06e402345e7809a2bea251c647052624a219dc9d30bce0cec43d8a1b066a23ec35686a90a02192c25189128677274c327833b0d51179e4e983350d52193c43d88d90bce0cd4314891304d216bc2f8850f11f614042fbc4a518c117a621385e88bcf179c2f8ca8510c1179e27e880e88ab123c22a89130da224644e9864d009a1a9c0a58c870cfe21142d7898288ab1b4448c804b0c9a013424786a7029611542b1892f192d0c0e21f81910a8d095e11f893f00de0c6c0738303029a05443bb825711dd039e11f831b02e61d84073887b0be223bc28685110bcd17c639284fb0bcf246404588fa8bb3174c4fc45778caa001400780d913ce119421f83a28aab07446bf44df8a06209a1eec2ef07b910562ea842707bd0fa62ce82010f190e2e17981d286a7194c179838a85f7036c0678776855f158c11340fd8b6e16f407e891284d7193426f40fd93a6192c62580331212130c27a841511de109c2424071810221bc47d88870ade01c447c89d304d6099c2ec80fc84d70844040886f110e0c3c135889d0622206c42a892b06e615dc49a82f70c160fa42b0426b861e1aa4315855506a215dc3614071810221bc47d869900e2179c44e869306a603f62d9808110de06dc44381f104fe23ec44787cd04ce25bc61885eb0e461ca41a0826b1b1e256c37085f111e20b2c53c8d210f2e03f404e82ae80e316cc040886f036e23ec3e68281062601c4443826712de30c40f889570bb21ca41a283430dc21e546fb8a7880e3020443786990b6631841ab88550da20bec1b7833100e117762c083fd0c110b9e25e82e6865b0cb454982bc8b3714942074599869e0dba2c3c3190aa9138627a850510610c86295800a85cf109c284800a8103020442a40b18a12120a040c08111f202c419586d10d9623ec1b7835706b224d41ad8887085a198451f861313fa16b41734247868224d4540842d0b350566247815881030ce432786a913a61ab4344868b010220c20acccc109c102c60ac858701621a4c1a886c50cde23c4190840f0cba257c52388390ff616dc61540b182b202c4021844705e20bbc12340b189c6062405881590d422bac22382f1048f20e409087fa82b30c8447c868d0b3102c60b380b1048e05622ccc8f9135a1aa22c7c9d31b6115ee0258a5e8aef23d42f587590f221cdc34c821106662edc2bb84f50d62140441886890bea177c6a488fb04b218cc4d68c0f190a37d444e45778d9e23ec089886f0f562dba25ac653096915d60258d488a0f10b400544b5865e120602586a888eb0c741b7446d885a0cf21a9c8f9110a0c5c049881a864f13dc2a642fb864e24d417d80950a521b1c14182bf0842109c41888cd0d22098c0a488f0864f24d417d80950a520dbc195886f009a0ac217dc5fd032e1494307842110621a3c60f823d0ec90b9e33f8071885a123c00585470a121494478851b0942127403887fb11862332158c96500150a362ea866684c719bc28486c4849301841174247847e0c9c549823f02ee05ec0a686d8840f128447841dd8096192c3a84129890a151c00584d70c4d034609088070da204a406885b70b822364264820681a3048440386d101a1041e043810682531b440908807122616f4068c1290cfe013432f887b120a12fc0684129811e0484403848f0252077447d8495120a080e08582eb027602dc02f89430dd90776094848f011e1b44090880705d6109c2f9854709e6)) (q (ReplayFast.packedGroup 6 0x218432d86cf085a1e8a1e2c67f07e220a45bd85bd0b6e213c42d808d0f0d05fe0bf8847078a150e1718370878b05fc1e288468957048441443c586ae21843658d3b10bd05fe42a83c510c205fc4a184ab109e1b3c365885f09860134216857b0a8e216c2478af48957218436584cb10bd05fe42a84ab10be0f14430817f09971b3c1e344358c9a15ec2e783950a1613e4524885282ff0134427843510520dc4175817f0fd510d6026803d05d21fac09f843489570f140b44223887212e411144078a0605421f8c2e906e10676125819d1af216221eac64d1a550f1642a83c510be0f5420388530da20fc423ec4ff08421ae42a643f186ae0fc2236c14910ad101e347871287e3290c13184ff02a2215c0a4884e87ab21541e2885f0ce20d5c34886c50da214921e2c3570d661a1c2a186d513e217d4176885b0b5e0cfc1c3852f0e1e215a1c3c64d10a6142c353433f8d0e09aa19ec49510ad0c8e325850114010bee25b8c6c85db21846c18cf510a50b5e5bd882885ab142c42942d39bf2216a159c63f0d121a2c50283c510a50aae2138548854715942ec4299884e10fc2e68085141d093e600867e8467125425487eb10ae080c4274223875a1714111898a825b03ac0af82a106460a3c2f085e304660a6412781c703b61d7421e814d115a05dc09685030a1a1344429847d1b2d093e14c82a3096e17fc21c82a102be178414780eb0caa1a4c337824f0c9215b437e42a38466213c42d85bb0532123c50e8856849f1a4c2f185a5122a175c127885313fe366214cc23301d6195414c8a4f0c720a8c2c38860853303ac32a81c703b61d7421e82aa846703ac32a82330c720a64155c29708c10a6621f86d105310a8e365829997ce217a119c23310c20a5c14c86cf087d0a66150815f0bc203ac5cc86cb134a217a14bc50f0a060956368885e84670a840af85e1051e1a4c1a886c31b4e0c1a111c18d082d07e649b80ed0eb9079602583350d51073e06889188397131409b41bf8ba608ca0d4c5d1034310b43094185830a13a20b8c52509ea1532081c05d0275015602b8cc8807b1a8c14b803d05da073c37b80550a9e042c33b8a87157600fc15586d905ae27dc323848d005a12fc1ab83f1082d015614b80550db2040c0b881a1035200b438f41a980aa0bb409e41a1839e0bb411885d505da0a5c01e840702e2015436c8103027a06fc0e08443035a2d4436889e51222235c1c3890282e301540e782ed0dee12ac37783710a76135c0b5c94300fb10b42a3405580fa015414c82ed020628b40e782d7080e110c2a984cb02d501f60e782ed0dee101c2218297000e067c0de81c1037e06842a984ab09960dc4236816b1686250c16a86c9035201ec4f281710cae153403e853a80ab073c1768231080e110c14b81cb067a01541ea84cb0859072e0e582a1039e0bb4118829703f21e9c5e885d103c907e6365871c83970a5c10881cb1a621e720e5c1cb052d073e17681f905a60dc20e5c1cf0396211a02ac02900a907e65a1829705560acc34d834b06ae250c01682ed044607e4203844304aa277c19f82fb0d960a8a19fc297056600f45a8858d067d095614b82ed17a2095436486d70da211b236bc9190d9e11b2203c2ed0dae1c9420386dd0f660a64081813b145a1a6c47d86cf097e05aa36ec6d7052e0bb436e44078e4a0a5c17684070dbb00b436e82aa8e4b0bb450946f786aa28ea203c6f7098a101c38fc6cf0e391bde17686d90dbb1b7411846d78baa1b5a36cc2ed02751b5e14b822305da1b5c36c86f7005212ac47d86cf06e21c944a146f7852e1ecc0de88548db30bb414c810315760b5c51688fb0d9e05aa36bc4070dae1b6437b871d89561dda37bc297037a12ac43046d98dae1acc203803d007e26cc17686cf098a135465380df0db20fc429d86ef86e2141c4a146d9852e0bb40de8371128610b44c785468daf0a5c176802d09aa0a5c25581cb0bff1b3c43044d5898a04f2203c10301a60aae176813284430a04155416b92860a5c1768221026600b45a1846d0d9209540b5840684430a5c176822100ba250c16b40e381a6038c3cc429789aa1bbc17686a302761b6414b8905097e1b4437b8918852f1b3c17686d9168617fc0fc86ef0d4604ec09984d506e2250c25f846d052e1b2401381a90d9601ec199890289ab1bbc17686a3026602f42ff81e90db200f436b86f104661c7438f88d909aa2bba38fc7410e3a1a8c1768b43007a1b642ff86ef02661b5c3788371128611a405e81e908da1b24013871f0352135403d83330e8f1b2c46b471f8e3e1d065a182ed0dde1a8c09986d706e2250c0b5872588da1b2238fc6a305da1b6437781330dae0dc4119894308d211b42e886cb0d9224440138bd1080f01ec0d4c40703511c7635182ed0db21bbc09d86d7098a23ec36588f917a2215237bcbd110c11bc603184c902751b5e17686d706e2370c4a146ef8bfe1b761698a708daf11a436c82ed0bfe0dc40fc894305a6017466a86d702750a8e19a82a28db30d5c53846d78996038c06986cf0eed1a8e02e89430d370bb41b845ff85da08ac02e833c8b3310742a340b1896e10e433780b08aef10f41c043378c9a17fa196c42901290c9e026892f044d07ee292854a83ef15342a58427099d0036367800d0c9a1944365850302a2198448888d70347) (ReplayFast.packedGroup 6 0xcbc52387ea8173070c423817d109e072c42f832f0caa0afc1fa84f901710afe35486ad0d120b520e5c6d102fa213c1e981c3108e05f4427839710be072c00f87eb02d2213c39f8857075e0e1a0e5c1cb085a070c423817d109e0e5c42f852d0d96218449a82be83970cf40e5800a87a7161c05c41cb82fa213c0e1884703961fac25b83af10ae0e5c1c3885e872f195419784c30d561a2405c433d8386211c0be81cb0fd6213c19e84b709da382442b83871456217a1c3c09f1092198436581491bf2218433a885a8167027c0598848867b027c42481c3108e05f40e587eb109e198416985470386211c25a885f09fe13cc3658853147e21820e5c655013e0bc407284c50396002c0c6825508c609e44a5832d8afe184a12ac43d087204620bec1c3108e195404f8849065a05d412a817d0fd60bc40728a190a6a072c26a885f06321a5c07a884b1052199c14386830b9e136c1e9885b08c610c42df417d84aa070c423809f109219840be88570532128442d83e70cfd05f612a8427065a070c4238655067a21841c3817d15b50e1e1968255084e0cf426186e70956217a1b2c661190d0cfe0ba85350fd6027c42486550cc224dc15b8bf11a62321c42d42558386211c367886104aa195452c432d8386211c32a843f0d9e21841968a5910bd0cb6368843e85f70cbc58082ef126e1d72111c43915d231a411141758c8e03b40ba424f85e2039452240ed8caa0e5c0768462841b152c2a385290659070e0e18861041a1a1c12782fb10b6027c4248679067e33d41c385f5055220a45b38c3109320d046c7885685531754305420d8386218412782a9049e217c36884071016070c430836510ae0bec42d809f10920db4330820d16cd0bee21a885f0da210fc1b28427141e02143e942ed8b5e19e2127c1c310c20fac14182ed10be213c1fe809f10921b441278935085a1f24308885b0b3a0bea1f5c84f07fa027c424866115490bb642783fd0386027c42486610cfe21842dd85c10b6a216c41485c705d9070e365885f0386132c42785bb0b8216d442d8829009615ec4c184f9070d088e2d1822283871b2c42f81c307d61b3c0a843eb813e2124330884f07fa19fa1c7c5ad0b6a02144278395087e0e3a1f3c5bb0b7a213c1b6c28d10510d9625c8427067b142439f87c309161522179c439096e1182159c4a506d10a5e21f83e685230cf41b441bf8b5a27ba0cfc2f300c606fa06ec65501ba0af2096c84701d61954096885f0a1e0acc357412d8da2008a06ecaf305220a4c1cb875c8047211c203885506d212b43f580dd05e2008c1b64079975a212a014c02901be0a5c00f8b99109e286c42f86d1080d00a6263884f052e007a011c15f108e2ea455682f1004601e442a836910be193c1b289c700520ae203cc937155204b4014c783033e00a43ae4023908e057c5d482f118222ab42478023109e12a41fe8854804704f4011813703162914031893f191225645468d0707d601e217dcb67105107ee04f884910aa15bc5b384a5092a12a42c9885707ae213a0d2c64b03c902e604f8849003e1fac059c66105a602e40598651013e212400f87eb076a1984530885f0da20bec1d7813f0ce902ce6bc80b3017302e443041758522338a05cc6cb0af6217a059c43b073e194400f87eb0d2202e422b81a502ea1924059875d052203bc6b1885f0da207ea0bac09f1092007c3f5866108d902e61cf8651003e1fac4eb8175017206962d2809f1092198409f40b9813e212400f87eb0ca2275c25b86910876149427483b5075e19840d2875d01721aec236c13f01190696328809f1092007c3f583fd0cc2159435d81a516f604fc3e3882882eb1a4421d839f0ca2027c00f83b509a214bc33784e91b3600fc0ba80b90eba069452a43c38c66313200fc01f07fa027c42486610af61d9a00fc3fd013e212433083c30ecd003642f809f10920c5c00f880b001a21821e1c85f07860ed41d7846d0cea05a2236c46d078710e425d847d0ca204ac636898707361d742bd885f0d96153c1e188608a9f1b44365854f10c210b449a826288fb0ff442d85bb08f9153e36886cb0a9e152223ec09f156e21221fec3b5091e127425788570b1a11f442f864d18da15ec3e783fd0a8d163625784c310be11f60b4828b10aa127442b84af091e0ed4284866f131600fc284847d0b56152c2c3c4ff091713cc429447d8cde142459a86c10d1e1f0c429428b89520da200fc69905420c5c00f880a849f1b44521848b0d2211f4429401f998e093a00cc019003e086a054c28b0151153e2848860883f2fcc1b943698da205a41b4809f1092198420f867e89cb36940fb441f8b5a0a344278aa70cc90f1655385ad0cc90da604f88490cc220a436886cb10c219fc2d685c10b6e213c1418608849f024c42541df8cc22d7a0bfc6610b6e264a04fc1df013e2184365885f02fe08ce02589c282ff153c1718847009a0ba44148233049d027e1ab854f05c6211c02682eb0fd60ba4414823302fe2afc5bd85bd0b6e213c42d809f14860a0c348841f10a5077e2a782e3108e013417587eb05d220a40bf81df10c21eb455f41df8a9e0da4187817f05c6211c17587eb018e0134174882904661acc365885f078a13940ef808d0af613ac193456d8af6216a2a7c54f046705fc24784ad0465153e1b883571286))) (q (q (ReplayFast.packedGroup 6 0x172446c41e18ad20e0a0e5c6690c49070e140831119f107060e68002834b284c107419d833a14146d5419d91ba140440c417d8a52002a0bac287068e28da0b4c4b1095a21bc2598869078e12cc43484ad10de128443884b102ae21ec16a868f0d2221b427f8a9082af1b2c43c4061863e01820aac04b0ea104b64cb86b681db2fe443240dd8636000a06cc31b19dd02e635480b38666000a04fcaf90ea901e618d8333114d010e25b898a805301345a54023884e0c1200fc94f000500560e082a2801f1b3c403400d8d12270a001c01f00060054006884f013e2124330800e803f1fac0068003002a00a442a884f0952027c4248661034a1d9a007c1a505a5000e42f86d10006217c0078dff10960054006884f0516215401487eb013e212433085030d9604fc05988610b561a541a885a50d85003e00a800d109e0a2c42a83fd00060c3c04f88490cc2211c075800f05ad005600a8855001a213c145885f0952027c424866101ba1d9a00ac80b00f2008c42f801f002a1faa00fc00d109e008c42f807900060c3c00f84f9057d0056006884f00060c3c04f88490cc237e400a402380f2000c1878317108e008c41482ef13ba07e40074023801a213c1fe8390801f08441778ddb1605003605c885f0da2036442a80b9001e215c001802307ce216c1c785cd001a211a011c0b910be03b40b480b910be010c425800306a2008c423831708ea202a011c0d910aa10fc10680b910be010c425835100060c3c15086550dfa008c12281550c72279a076c0b910be010c42580d910aa003c42b8003061e027c42486610a06202c18b8847051e14d461587ea81b302e442f800f052102e604f88490cc2003c42b80b910aa125433f80d90d9e037442d85bd06d90376001830f0465036643080b910aa003c42b8495013e212433080d90c96216c176867e81b321846c280028173000c187864d00c21b3c4d1886080c3193430d40158902216a007c00f097a17fc00784b910aa13043f5848f06d2217c04f88490cc202e41768abe801f005442f800f02d1010e001830f062a0c4c011880a801f003c42a801510be0acc28482d50d1e1a44005841d10a500560078855013e212433080150fd602e46e080d91052003c021880b002a02e42b78003061e027c2d183ad0ace0374423831110961a3458685c51252266c002829d0afa01844bf40dd875a168c32782ef09460adc15c8d3108822ba206cc00f10aa00543f580b9013e37c442440b980060c3c314885a802b010c4058003061e00544258311148e211a00ac68d002a003c001830f0c520a6c42d882903f6341442340158236010c405800f10aa0ed4001830f013e21243db80b90c52216c354864f108e0c44066884b053620a45b885bd16ce2f4c252801507ad02e604f88490d1a274c1a3884a8087010c3f58003061e02e428086ac8173027c42481a510b61984367886105da343a021c00f02fa211c001830f00860bd441487ab034a07ec42d40439596000a007c003061e003c02189a50c9a1a24345815710a5010e001830f06de000c187800f025a0a84663884b06a224fc43086cf0852140c2a3400f8006202c03c800f02ea211c18b831110be0b6c425400f901601e421c8003061e027c424800f10960c54188885f108e286430d80ed0fd60bec414862906ca216a007c80b00f2010c0074079800619543268847062e217a021c68d0d262b6c430400f901601e4423800f0086218456d8c0d000501e6001830f062e1aa442f400f8872000c18780ed00f2003c3ae893701b20bbc4dd81e101b9003e001830f001e1d5c1df893f060e092c2c3815080f310e404f8003061e14d43f580ed10920cfc177882906ca216c45f89bb09ba0364622875d0aca0672001c00315b6027c42481c3108e09fc05c8855039612542548857109e01e45ae894d054a202c1c381a516e101e605c88550396129424784a9109e027c42481c3108e1c8c4ad80791052109c2a3850509ea214c309860f04d2173c2f5826710b501e605c88550396129425687eb0952213c001809f10920bd414d80790de1072e001809f1092072c5b3882903ca213c367828c83cb027c42481cb0cc22bd20e5c85b0c96000c04f88490386211c05c88550cc219fc2d6857b0d9e0794275850509ea202c42980cd055d000e04f88490386211c13f80b910aa1984430800310ae1254219836910be072c427833d1016033458484eb0cfe0bb42b6433d817221540018857092a0da442f81c3108e027c42481a5066a216c5b3882913ca1fac3d5866a839702e442a800310ae12541b4885f03960e5c40541cb8172215424a836910be10cc04f88490386211c13f80cd09262c2442d84eb0af5000e43080b910aa072c42f85710006213c19e8509154e103a1cbc3971052070c42380b910aa06944f2885b1b961faa1cbc0b910aa12a41c8c09f0722212219ec09f109202e442a83c514fd000e0e5885f0cde0b5419e88291972370c00143878386211c05c8855017a031c29f87ea85ab12f416a433d813e212405c88550cc2129433f85b70cf10b562848263077e24d20e5c1c3108e02e442a808b06d20acc24785090a95070e05c88550386217c14583690566213c24a885703960b9c43041cb95b6070e05c817d82fa0cbc327848110b6027c42488550cc21b346dc882882fb) (ReplayFast.packedGroup 6 0x6c648888f5078e234a07cc2470126047c4ae8759122207c42db895b12f62494161817f04220b0415c8b9f11460c7c04180f905420bda08fc5b71a11024e12380930d961b4415c81df02fe05a43c8873700060cac090811f050e1a84408411f8f562a0207bc04701ee00ec1d5874905121b4c16581b1023e086a15cc5b70cc2156415c4093848e084416082a105ee024c13385b70cc21b2c36882b9922619fc09f84a111a60b9c47f409384fe0c3c18983170d3e03e43be8bb50242202404988a281f3256c07c8a80848f091c3f682ed0572200418a826685730c14194824705da0c5440287ed0b6e084433086cb100e0ce4391894d0cfe316424782b9010a0cf61a4898c86730bb440286cb100e0c1412387ed04fe07c42db866112b62574165859518c20ae423787fc8653091c160821105ee1f9c192c37306370cc400143158582084417b84590fe20c1e2238002860b1854176c661044216dc33f86cf19820b4e4e9864d0171091e2db8661048e19fa000c0a900010a665608002848f0a8c40286d1048e2004151880505320ae4365880685332d144c682990ff50ae617387f5007e12a415c4247854620143ac87910e6e1b2c00186d1100e0cac1b786a1048e0a1c3f842a38c9e0a8c4a042b38d9e0882151c0030d1a1fe4344829f8666339c5db400f853e0a8c400800f0fd216f41108cc1052219fa151c64b00961864354429f800619341998bb70d521a2414f400f844219ec00742958a46152a110c2b70a0a1fe41108d030fd9088615984c30ff614043f382a318b2088424289830b5a00cc26d8801164e1d0c3fa422185a6130c3fd85010fce0bb43f485b713de1ff462c82a105660a8c28287f90c5618c432586a510022c9c55387f5097a183c2f585df06de0dcc17b82d1052a12243f883a704420bee5e381e485db130c3fd828d154e1fd2159c4270fea130c3fd8159100e12a432d82d30c960aca169c5050ff202e2163c5d118c9056634381590d6609ac332865d058d056634385ad05a6056439f826b14021fec3278b4505ad0afe3158a0082b31a1c16985ad02b2103c32e826b057e1fea0acc2d30b5a149423b8421039a0564500864f05af31843f642d389860a8c39f87fd0cbe1acc163415982b21fea163c7fb100e0b1c3fa84270cce16b433f8159968a056439f82a2858f2a9c2548ad116f61fa215fc67f154e123c15587f4854713d415142b981621fea15bcbb700050ace57a88008547141423b42918cb6197440382830522201434389f08523196c403865d0506347c32d88070cbe1ff436885088517280c00141d583aa000a13cc339000507ee4c8800283e70d0c0f989e883eb07d40fd87ec83eb24d421581f50d7e183a0fac93503ea085626483be83eb24d421581f504290916368887883eb0d0449a835106ae219443188770cc20a1c2ac85af0da221e434382450e6a1d6c33f81f5093221bc438866f08321b041d38c1c848b19841638a8103d2154c4154227829221a20fdc169126a07ec434842b171e08564d8861283f705a432e8aa483f307a412441f5891e12941df41e58cba07d20e6c64d1b0105562e88c948253174c0e68360824b12fc21c8278810724445c882da80b307c410885ad042a16f402c80831b2604a448986cf084e04940aa81d78d9624420aac505090a13d456e41258d9e109c2f481510a9a200468a851f01f611cc365877112221b9439b81251466145c451887517220c92094c0831b2616b40f881e9121e18f42d28aae821f075c001408383e202340f485ad121e020c16086cb011d020e0f8805908d217042d681e90106235c1d783b30b4e0552041c08303e202340f485ad121e01642de8215021e246436787d3084e23e4242812909d60794062882503ef13dc0ce41e588961d8c092412991f2046c046846903ee147c23987710dca1cdc0928605017a031c06288a710f22e4441283190a3a2d5446e410f83e202340f485ad121e19f4087839508e223ea041c1f1011a07a42d6890f00b2020c33e8385072a043c47d80fd0676209c20d8c5310f5043e367866681070234330880512321b3c3e988f9092a2e9c213848511f213242f4800b09d6147c26b88dd033a2d3406683a70ed901662e085ad03e207a40418059021e07944678903114a23c421b808d14c615ec18784eb18a60cd4438881d019a0c9c24784a5084e04a20f2c5a30b921e3414840598b7a16b46c9880111fe0a2c26085a306520ecc70e85cb0ad2170c3bd810900b2284404a410f83d207c42e085bd03f21b2c0f24083823607a40f885bd03f217042d681fb010618dc2d188cf11fe21c40908903048a15ec19a88a5061e13ac478810f095a089a041c1fb03d207c42de81f9024217042de81f903ca16b410882a305661e34041829191ae0556325857b0cfa31e40aa40838b92240c325857b0dbe10dc199829101050ace2de8d9311fe1b3c157c4e707ad0a8e2e085bd0b5a09146c988ff122216b4194862f0c7a1aa2122ca6304890a2e2de8d93075a23fa0fdc1e903e216f42d681fb1b2623fc194862f0c7a0a2c4a0891085231b3c27a428b83d207c42de81f9024107ee0f885ad011a07ea092c0fb092e04920e2c1c50005092e009800900220dfa122c8d70b92240a0fdc977000507e62e085ad14aa234c47f83ad05060eca0f2c9051226)) (q (ReplayFast.packedGroup 6 0x21c2000c0610d32021403d8047023607c42db82110cc20b0405488b50fa2000c04b87230cfe1b2c047848f0d42227c4c48e1115ca099c0d681af017a23fc000873503361d6c467817f0952155c4788651089a22bc2c181b9085a181c49a80690d8e07d409a409780c2021405487d1000622d403d8047023607c42db866112b625742f38b6f02fe1d642ca80f503060d042ab855f11fe025c000831712562072000c27f054a25340da8000812f000c3e882110cc20b0439486e10cfe1b2c047848f12561a8444f88eb0336233c25483b911e2086c10e8651089a06b403f85890b06025c1cd81b900d21fcc303813504b61b1c22d80e30a4a090410940a98006011c03d80a9098a19842db814904fe046c16081890f8a00644698651023e1c8c33f86cb011e1a8444b868302c60c4c57281ad017a06c45b78c430e6211ac39d86f505fa155c11a844d0b12096c12c839b03720cc421680768363011c03d86a1112e16dc08d87c50032234c32888ab098a07c410882c1068224ac40a80c907ca025c0d8813501ea179c39a875b02fe155c2c485830372181c36381f58a5a14a412a84608373002c2a38a3f09ae35e20d8c069004a3084226411f8cc216dc0f8811f0cfd062603d804703e216dc33084c9084e283c0c4811f03bd062603d804705821df4365808f0312099c34f8bb48313109c2f484f309fe28fc56e40a98b6e0524023811b03be12543e680190151047e4ad895d0bce11bc2ca40f18ca2190c63380f08153047c0a4807b03be12540cd88cc80c3021403d8047023616dc03087df120604b443c814911ae132421380191222283c054401983e21d640db87910e5a1cdc38b801917a504b6023812b85e2045660b8002815306c447c406180f607c4330811500c204ac0548b9f025a233c44f82db0c9a2a9c478412d8b6e052444b868d063e0cdc4b088cc815316dc33087350eb61d6433f812d0292125446980a9119904b604188fe825701ec213804709921acc09685e90016130c282850109ea14ec478881d0c4e063c0c480cd0d1204ac44f8c0f06223862096c07b084e011c26486b30b6e19842f4800b098613d428f853b031e06244f784e10d1204ac44e8c0f068e1a14096412b863e0c2431982da80c3045403d81f102561d640ef87910e6e2e7c0dc81f510e2219424a8061014107d60dc807b0c9e0f1c050849503e906e602381cd0c9e06e40fac2db113d06e60a48495112e113c050412b80f6011c5c8812b009606e435441cd844e21c20dcc07b009609ac05081df065e1012095c6b311fe21d40a488d30992109c2a3800b065e0bc43014115822a241403d89d304d606c447d4115822a01ec4e9826b023a04ac2bd81b109c20524466842714b506c62db866112c104ae03d826b023f16dc330896111e90476160875903be1e2424a877f014201c45da411580f6274c13588f1022a1aa4356864b1b8a140447f881d0eb203343c8872d17a5045603d89d304d623c4187811511fe15ec19184eb0a0a13d440e86270ac6047443880cd064e12a40cd88ce823b158c4e985f50bca192c2c78be1049a1b1c2968a3e822b0c3c133811310e101ee023821103be123c25284af09321b44367807b010a23c4467890313a604544388bbd061e099c1a488fe822b0bc456240a1810221ba03dc07b03be1b4425784a5091e011c05080a9087204ac08a88d68153194402580b8814323e4041c0b3046501ee36781df094a0b0403d88f5010221bc3ac807118be1e2203dc6cf03be1b4424c84af091e011c2db866100f603d4054803b06ee0e9c1d5874901061cd43ad875911a6244c488866f0c9a274c588898b11860284051847b01661daa041c6d103e216dc33082cb12f6179c14382890f221e2404187170efe06e410d801d13e502a60f885950f221cdc38b82cb0bce047c13e82871a3219bc05483d511ae21e41278b108153229c50c88648107020c451407b88721b3c0ef86d1093212bc247804703e216dc33080a90b2a1e4439b8717023e19bc4e5852f091200fc08e89110c9a274c5118b11039a1aa463388c3066601ea08ec03f023616dc33081b1023a21e40fa89d30d8607346ee411d858209fc45d811c836300fc32a80e508c60f2c17889ae823f046c48987e31232047443d82f1065e32b208ec1f119fa06dc00cc019009d02a621c811b03e20e9c1d584890e9a18ec33786ff122624643ac8a190f2221ec396873704fe2f4c0548e1681ef194417880e515da282423140938656000a023c5b70cc2091c0498d0f008d024e2db8cda808f011c12385b7042219840498121157e19fc07b89ed05ce23c207bc0f7007e0b9c04240f7891e02c419e4093848e011c0ef84b3012603dc32888d71206173c1ca82970826292407cc4ff11b903de261857a8127066c4f64047848e07c42db86610126047c07c8711157e077c25984a103621d643c88737008e0204458886f01ee179c08e8cfc808f16dc33080f90126091c08f8abf03be12cc25081b10e461c44023898d078e240a023c7590f161ebc3c887370b6e07c402384a10966123c33082b91182235c07b84270586140c27984ff104a237439f8919173e229c61f832105da05a414783190e7a02541b7800b012e0d0428f83e30c421ada176c0c319f90b0e259815111ad0ae6261864d05e602f45e98a2b02d1) (ReplayFast.packedGroup 6 0x84133804d118a1f8c11a87230e56088c4ad87050e1625b447d870d08ce05845df89bf0cfe13bc24880bf03020ef400e81650132014401a86eb0dd21c2436986f9028e07cc080423581862be44a688a9133e224a111c9d3009a1cac382867f0446244c52f814b198a260c09f88d884470cec41384550186013408d8df90b5e236454e88930446126c482406d80420134368891909b2321c489404795ca01b2010c02111f6011c0c3c84508e2048e090891880db01b44544047804223ec133804d008e244c6e588d90cfe16bc1eb8a9d030e2412023c02111f6048c45480471766224c06e8b42808f091c1da81231152008447d85d1081a031c133804d0e561c144b684670cfe2a9c1de81dd008e114448c84eb09e2209c23a8235127d091e14688d8830f344c4494123851a099c01088fb018e2f6c3958705024603d4026867f12da0a0457e80450ba2103446c8aa7077a077402386e308a224642d1843109d613c4413818703fe025411ac42d090a094c2a641ff8b461744206852b091a053c2cf860a829f168c04685d1045e1e343dd88ef18ca053c31684e8830f170c0ff88d4808f24141d78b611202224a010c2611226194401088d904ce020c48c8047104e030c0c38ae5129a22a44498199869609520c3c04d0e561c1454f813f03b22112023c651009a0a8408d8503063608d402380d70eee071409f86de808f0c6c1b98047033205dc03781871286025412382f684c30084100cdf311b1066618d817a8043099c0268231122614e40108abd09cd008601083f5084e0c0a010c905087e0664010862b040206442cc88ee840308c448982670f1a098444982011b9a2112130c26704c22d820ccc2311226099c077c04d157900864828231122610fc1338021140a03bc4498b6716c2211405e80c30332137c23040ef809a144c1f48ac8804310fc21383df090a0a8408d819111de117422f8409087a008403a80ee846310fc21386510b9e0e5450782970462292447780850cd9099e258811b147a12b447d83c71232046c51e84b101a20a3442242618186101c41342318ca20ab2050c0c709e20c5c22888cb176501c6050888704fe01c44ab41a5834a08c212fc00704a2058a0bfc56b02fe179212dc5d11afd00be22d802f18e909664338465043b087415e81d50aed02e634480b880070a7c001415582aa000a094c129000509565c6800280ab0154001406d80da000a127c44d0005093638a8002848f2b8c00142419762000a11ec7cb000508e63da8002846b2c7c00142278b0a000a06cc0d900050876503800283eb342c00141df8a7a000a0edcdd90005076642e8002839b0e7400141c9925a000a0e3cc41000506f660c800283731c1c00141b59632000a0d8c9c10005062611e8002830708e4001417f8482000a039c0730005058e12d800280eb01d4001413b84b2000a096c25f0005047e0de8002823b076400141098bd60062076c66f0d39038e269891c815f02cc5b440a98392000a037c06f0005024617a80911371025e2f382c510f20d0436886cb04c621ea047c1690fd901ee00182f106562f5420589c50f4d011e49580028033011c09580018032011c03d8001097e198404b875903be1e443c587370f5e023c43d86cb181e21e4432868d063e0cdc05084a910d2109c005851f06de0d0461b86b6811f025c3ac87910e6e0064023807b000212fc04740978032011c03d8001097e07c42db866110ea025c39a875b0b2a19fc1d380a910f619bc28480b10906028431f84a905aa21a2054c6cb10f215ec261819b014212a44344097803221d4023807b000212fc047887b0d96303c43c8b9110ca012c695408f8a12152c00583ff011e0d041a880ec811f19bc1318b891b790066047827f008e046c0f885b70cc20b043ac81b703be1e443c487370e2e1dfc45d8d2113e60eec00c408f84fe01ec000846903e216dc3308097011e1b2c05787310e6a1ccc499873b0eb61ebc1bd817f0b2a187401d80a9068e1adc071836f061e02cc2a082ff019205140a0852081c70004023807b097e19842db81f1012e023c05787350eb616541d387330f5e05fc30e80a9068e1adc28f83ef02121cc449982f9007615742af837b0e761b2c13f82c106ce098413780e3061e02cc2a08a3701921c62071c097011e02bc05480030002011c03d84bf0cc216dc0f887350eb6165439987af02fe18741a386b70a3e002c37086cb084e038c46b88d300963552071c6610b6e19fc0f883b91702086a054c6610b6e07c405787350eb616541d386cb008e01ec00084bf0152002c1f7842d084e042404a807906de0d3445382e519162272054c6cb0cc202bc39a875b02fe187439987af0a3e02a435b40af8d9609fc5408c0f01530d041b7807980f2000a04bc04700f609fc00084bf03e2198433785090a96002c1ff809705962a0407a8341144d025e284866f0b6e1cd43ad8595074e2f242418b4f0c6218fc39f8d66811f244c160808f05bd01a609d80af02790186001890311fe192c2ba4001800201ec030856f00d207344d8866680d319842db896500c2194c02382f100f6025c108819b03be125404080e5129613540e381db0aee01a4231842d06590186023807b012e0004030812d039a21d426484270bd2002c26b86cb10f6047427f8a3f10d9025e00080470256)))) (q (q (q (ReplayFast.packedGroup 6 0x109c09189350a5a138436a826302420b3a018c1130d0e09ac07f817102721414270801300120044311838107060dfc01880fd092a02bc41b867f0b6e1f5a09cc1130d0e297c2a685e90c1e184c14186bf14e21582089c1130d0e09ac0ac8139029e05840a58613051a16b441c8165861620aa0b0c159029e05c409c81130d0e09ac07f850509c2004c004801110da20dc5e68ad11bd60c2a0a7c68704d603fc210842d084e24d436a812309ea13845538d5c824710b449a8687024504e6343826b01fe04e40a7842d126a1b5413188f7028e048e50081230c5614a453a4147828e13820a7c13902b2044c343826b01fe05c40a5850509c221b46ae8a0d01062b720a5c54d0a8e142426741398d0e09ac07f813909c20ada09cc42705ce04e430985ad029613b415b414b81fe15340a3c9ef01f904e62138b7f027205f404a413985ce109c07f8089041a184c0df80fc82471a1c15f86c4824336fc07e40ff8d0e17d407f86c10c56280409085450c1d04862fa87b901ff17d407f860e820301c441c40ff8a521a1c296842d14020254317862b1c1503f627a85050c4d03de0af81f681d701345ec40e781d62022071c6cb0039037e21c84b913a9011e3378509097e002c2a58197085a108402340d1850601b2062c4f3106d02ae1f0871a80d301740348ce480db151c676800a806b0c6c404401d818a034406f88fb0156246401a8845003a01b443d87e301ce244c07183ed07ea02cc05c86ad0c6213ac07b8d57019a27bc5b38905095223645e98b670952123c0db811b04fe0134391872b0e52256c4b686e112aa032c02785c501ea1eac16440f786761452073c0ab05bd038e06f88fb0156246401a8845003a2d9c24784a5092a241405980e30d6223ba071c4f5052903460558919006a211419d80d11011037e07180ab81ce00d601a828d00da21ec0578919006a007413f80ab098a12fc47d89050476030640482f5064902ae00e806d10f60bd41b883410156244c2e880c10e46256c4f481e9038208b2060c2f500da21ec057891904ae007413f82c1054a25340d680bd045a04dc2a88273031624fc1b340ab85ea0dc41a0837311b201b443d80af1232095c00e827f0582013446287e301560a944a6831b060e06b40dd81b3017a2024454813716ba030434180f503161b6c42683670e62196439d855902920bfc37a814506f102ae46c85bb06820bd4036887b015e246412b80350236007413f82c1009a1c8c4ad8739109a27a433f80f503d212a424e8103027204dc47d8905127e02f406f80d30872247445488090eee14ac341811f06ce0bfc32c8145028202ac2ac80ff0b421bfc1bc4035803a01b443d86d1123200d4489857b01ee24cc39885d105ea2f341ff823f05ea25d43d0842e81ef1744036887b14c60c3c19d88090af6192c00e827f16ba0a9447d81ad04b6052a01ac0f711f612942b786d112320074036887b009a0cec40480cd053622a40e18311120a2d74395867f12da16bc5558035137d03de36880e385a6246206cc5031011007600e8845112600f4062401d912600740e7806d10f601344e980b30042020c19b8807122636e447d401d8da2007448c8021100d0346036887b0b6e16f42e080fd1226236433e87d3070a106c47d40c5803a201a001c64f05b6000a05fc3fb105e0bbc43240a187f606dc339409985ea0bc4415409789fe1532028c3950ca2131c07289fb01ed011e299851a806b0e143ed402589ea0ada010c0b30889000e001812b0545000e01282790c9e1aa4119802101021a2434589d300062b7432d8db8804b09e432786a90d121a2c32080030049008613c864f0d521a2434589d30c8208cc515850b15ba28641598021004b20dc177828a8043130c32d8c86803b008400e8d748043007448c803507ba21ec0108913051a0802010c0211126026442283f10352250a010c01d123200d4330802111f608c446c8651027e0762010c01d123212b401080c5004a01b443d896706161c0c2e085b5108a038c44980a1070a077a010c021004b066c46c4021904e12b42218051003a246408d83b5004221ec02680c7008e1c8c395895b03ce1c14068813f108a00cc06c862d0c6217ec20680e31126040404b842d004a13944824097890a02fc4774025881a025404b8067044a00942c540978a5607fc0a780f503d2025a080cd1b06e2090c1a0861f13d2019c5be40e385d20b7206cc03308860ed404681c6817f151c2a68523099d026600e812280a3007448c8051009a007448c811b011623ec118819111b228f433f813f0b5a22ca00ec01d0106244a00ec09911f611c442283dd10f60134256801d0676209c0ca82b709ea14144778abd1305026600e833b104e0654126401d803a21ec036c3dd108a034448c864f04f21d12028c87b07ba00d6090884480430f740c3401d809a0074187825712320cec4e988270622020c15b88a912261aa432680d911f612b42388845006a008427a88ef157a08f2010c01d061e095c48c833b104e0adc18888a913a61aa406c864d11f611c442280350042145201ac3ed1a961c9c68b86128043007412b89190676209c18888a913a60c3c354864d11f611c4422899f112612b43188633056e030c08d8b6509ae0d0449f8dcf0e5e370c48280f501c500760108d750676209c061806d108a) (ReplayFast.packedGroup 6 0xbe106820b012900b626480630d2e00bc20a4005800a015c115802d027a04cc25f811881b707440e78adc80a7111400081ff12860d54216800b09ae08c44f0816f16d6114c26281ff12860d541a5842d00a6056c0058231034211245588a87117a00fc102837e814b024c5f44013837e07fc112401183ae18f40e881cf04960b32004c17313a6340c0b981e703ae274c00e800909ae0ada004c17303ce075c4e98223041a082c04a8c2903fe0294004824b0022004c0f082cd079a167410440a5800205cc0eb89d303ce088c106801d0a6e07fc1058095185202cc5de89830d5a053c307815f08f211fc052837305ee04d406d80cf02fe0fca0c2c18d030905ce367800082bb05cc0968c8502b909f62ce86128147028c2174237847e08dc356427989b638120d9c439096e070c0bd81b3123905e6037817884db136c304426798b6333a07ec0fd13ad098e62d80d908bd0986208854c84b314b430742578c5a18ac31781f30bca088c137809504a710b4307415f82be1452123c15f0a3103ce0af80f280ef057c03b415b82be056a0b9c173101105e60bc880882ef05dc404406f80de2022039c0731011036e06d880881d303a4404416f82de2022121c31d101108fe19a8808819f033c40440d781ae202206ac0d5101108f62868808846f1444404414d829a202211ac6b306cd08ce359841680831acc02042318d6614ea00ec6c100390896362801c84471b0c00e421d8d8e007210bc5290039084e2d5801c841b0d6c00e420b86b20072103c3630039080e297801c84030d4400e41ff86ae00720fbc5fd003907ce2fa801c83cf0a0c00e41e38d7e00720eec35d0039075e2d2801c83a31a4400e41cf8d1e00720e1c66f003906fe338801c83771a4c00e41b389722662027c1b7009d034630380d08037125c00d41ad8caa096203dc65500f506a62e8838a827f197409f419f83a2067a0d0c4c9040506762e885548337158c12741978b9e36820cac0b30ae5064633b8b2a831302cc2a040b1896602c20c3c525003900e632883ed0b6100de01b80390bce1ef20c0c3f702c505f607a80bd158503b63288297087e0e5421385cf141e292412585b10c8603b20bdc5090039038e368891080b31b4404580e3009a00a446985e905ce200447f8059157d0586367816082e3195423083c3043904360bd880881f706844a1405984fe016406380fb092e2ee410b870081770f3c306408792de29445cf406b8ca2208c1cf85f1011a170c2d38d79087613cc309842d012a149c2a584c5096e115c1d780870a26254c105810d00d602ea043c8e105ee18d4043837082cf039426282f11295059636588f882c300040eb415989fa202203ac075101103de07b88088243000446b40fd89f62022023c2110582057c221800111ae03f40ac801d02c221a418587f5008e04820b0c0fd0cc204ac55f87f482b300043a340fd8002235c10882c10b5a16dc07185a901fa0ebc39f840d1ab9048641988cf075e27bc36585ad0b6e16a400e40b18242235c05880e2824312c400040ed8ca213fc53740b1896612c424781210a1205644f680b1007e03b42a584f309fe3572076c68f0b5603b20acc4b105ce048209cc549083a084c41841218242046c4c684b1091e04e429282aa8273123c25084b102362634090820d06b204e4313841d16fd04e63478c1f0c0218dc07f4121823612844c680b5096213cc27f8627084e28fa055c2fd05fe08dc0a280aa81ff06242f240fd8d22166a05ac4ad040d021e293899480030094000406d931a19fa018c4bf137100060418031000216b4036883f0cce364a036c031000216b42de85bb0cce20ca02fc5af0b6e20fa018c24d0062260c00085ad051a184c0ee842115ba16ec6ae4031800216b42da85af051a184c469842101fa3572000c08701660002006c30b1071000607f86891a0609ac018800d0d5a1aa431786330c56048405a836f06e633c409c806d044211140a3805f06ce063c2f983af029e00040a5c14b110d053e4e4826d0f7d000600085611129052e4f78888828f1514264860f0c2615842d3406d8062007432d811b05ee250c1aa842d12ca01b209cc37306de048434486a90c6218ac00680ff1012340c1358031003a04e411082f712860b441a5842d0c1e184c2f585a70ac212f424483a7079221bc47a82fb013d04e634486a90c5e1ab41b78cf10c66003407f8031088a12fc02f83670c6218ac2958a66816b1a2413581211072340c35486310c5618cc31786ad001a03fc018836f19e227bc41d81650442111425f805f1a860d9a02fc36f127e0d3c216860f0c26169c2ef80b50ac20c3402f816702690486018801d0cb61a24135828d16d208844f6867e81ff14044a240fd87da158c32582c6810f021c15b8505000621b2043c0fd01fe0844018801d0cb60a8415b8083049a02cc2808505028e04e456e8013001200440f183a506fe2afc096822100ee028c17584bf0112021c5e18d6502422d9a09cc4c309c1048e12e8547084e357207ec11301fa0ada090c4a91ab903f607e80030986138434c819d0a020024009801106fe0e0443680f3019a051c25f8ab1026e2f0c07a837306e20c3c35e40ff81fe044e28282b6813302641b840ff906e02bc07ec031003a088432d8abf049a20c2018c0ff0d0e09ac0898031085a)) (q (ReplayFast.packedGroup 6 0x88a062c1b70b7a03345b38743091e125446b8903038605ec0058225083a07440e788dc81372d9c048c48f00fd01c601288430b7a0b04048803511f20dbc017809b01ee01c410a88d709522a9c10980e680e305ec13e4047808e024c09580cf0fd1011e02380710fd2131403f809d01c608742a581f30189038e04e8217030e20dc0e7822103e6095c11181511879027627f825c80ff083408a802e80e3009407180470b7a027403880b7045501c61b780dd0b7a19840db827f01420fec391872912b6257437088eb016e06cc01b81e903e2075c1368223075e18f41e64037858200dc4f4821904360d1403f4047804a011c41c882b0fd2022c0ee85e91065011e0718025013a0b04330836f06e20c3c17b804700e202dc06d821d119a05ec0d188f0808f16f402380b7043a05ec4f78870808f022c01485e9008d0456216850702f60452071c12f01c6185c20f412f8582024401a80e3107220ac3f4808b06de026e01a8201005e026c1b940e3806a033e1b7809d805e02dc129409b80de04340bc80cf025e026c2a5407f813a01fa048c03501222dd406c84c518b60344131854702ee0f3c07141b38cc206cc4a381c88517018c2648c730de1081e075867e83fb06fc0fe820683bb01345a4415b82f6070c0dd815b044a17ac0f381dd00b909f64f7890284b3000443c424b8002240a118c1cf03e6056a110c1f304b105862568dcc826b088440241238002210a073c0f7143a073c0ad890281c7152c09a817b17350096071802481b7136c305402d805a17a2012c161004901661748104804b00941468025051e234c01f8aa702920a5447a402581ce21d441f802503fe092c0df8b4110020c2c47a8059076a10fc213827d0c1e061c0f98add09fe048a02cc0e710ea013402c88d2804b20fc4468025016e08c2012c83f01ce21d446980db004a200206dc04d00b302c45bd4025911a20fc012891101ce21d402c88f5098a02dc06d81d70ac2182a06dc2970a8e097421680db05150a5e39380db0c1e14b400e4295829e23fa147c59d05110a2e017822281c7009407140d181b2131462d80d083c30ba41b541ad8402088a05cc0c7017106962718179005e0dba05cc01b1815009601281a50c9a02e20d2c00111ea12940d280e710ea0134004867f0b5a017c6b4803d05ea0e342a941a5800223d440080e710ea009418586cf0b5a044e0f9860a804b009456e811311ea142c15b4113804a2b7408984a5001206940738c6110e906962d6879b1ad100960d680e710ea0094345804d19ea23d405986ad0d52135c3158225094a00bc33f85ad1ae206920d6c6cf0049039e0738003122104560f0854681cf039c095880081cf1b4408a82ef01ce20fc365824a81cf1b4407341098c26183c08484da81cf0454171888d0cc219fc08a82ef107e0b8c44680b109420a2c47f40b78bd600640f3409181ce02dc06c81ad087e024211ec23d00ea0432145c427055e2b7c00c428983ce182a141c507012906964e98d69034909f611287c301b5081e10382d8849708442d68d9300be109c0f38610845708ac4348231884e183a115c21d02f621c424e8e0f0cfd0826215860e840b075c0f3802f026f004409b41ab8ca6191454481aa83a712fc10b8c2c839305ec0a7821d074e17ac0f281e6837b173c1ca81bc83570a4c5d741a583ce00720c5c17b044903e627980f882e318cc3208a56829b0b340ad83ae826f079c111412585d61b3c082c1ff06e103ee0ff854281e700f4174880515f21c3469f88a680e706240378073127e07243d3829d029a15f2068c09104c502de0738bf301b205c2048ca4b0219008e00b80d10349005e01e82f506e2005c5e685d1085a151430581d3005e24fc13b8235031604dc048802303bd0246328845b127a160200bc0171266024200bc00112220bd41b88341007a224414688d70e621e24079801701f612a447c8125087221e442680f5123a14b429580b681f70004488828d11ae16ec01e8ab71121005e0008911051a235c2dd803d002e2242079c001051a235c2a284bf0c1e09f448185eb07520792048c00112220a3446b84eb1292024424784c5097e23e449389028123000401e889116d20c3c17a8371051a02440d2834f0316229c09b812b050e02f4153887881230bd41b88b69051a03ec0c7818b012232a448e8189025610e422080f281f70004488803d1122198417a8371051a02dc296842d012a00bc49f827704e609bc453860b000a0a1c342859d0ab200fc37a83ef179210c408284830f4e18dc08f81aa81a30dc402080b7085a025413b860b000224fc453802f0a5a10841b9830f1122235c65580f514661cc449980d1122200cc01f8aa711f213cc0218cf311b90346000884312de04ac43c40b786e2002c307817b04ee0c1c11a4041807a042c05b8a87195603443768273085a014c0ff80fb0c1e0fb40208032834b0dc400081e108420694029889083c3002c30784d70462078a0d2c371085a025413b860b0b5a000446b8017802e240a068c10706e2014c07d87270ac2165c54380d0831b15bc2b08001112a01720b9c8431122017435a8c3082df17ac0f24101820223d20afc1d1039e35720adc17b038600720a7c17b0386010a09ec6cb108504ce4f684a90fe90466177811480bb210c00c889080af09dc02081a500ba) (ReplayFast.packedGroup 6 0x15644f983850c1e17ac2c881e503de0e9c1d589a107b21d3407a80450e422bfc10f819304f5026e09a80ad078e0094002821105420bdc04d830709420fec1888009004a240c0b982ae815b04d401280050b7a027e0588c60813737340124073987e01ca04bc0d701d21e9a048c24d10f1022e26186ac80a7014c1b8407d806a0342016c009031e14b411a82770c1d00ae143895b0e72260442682ff015a05140a086f30df5005e17a802c800b00243658001108600ac26282f5007a005c060809d0a960dc42a385e9031e10b404a827304de001403b83a308be034c3d3811f02c500ae00080090cb60094402828d005501c6367800880db1b2c004406380b60f6a02fc0d902a1016603e8caa809f070c0e88203044901361778284801b07dc3054009801a1b4400680250012000c026804f00b203ec448405985820d94448404f8012000c0958804809b002400180318232210a007c1ff15350026006802500120b4c43c804d001e00c46438805009e0494448404f90f216f4027826500e1013e2de8a7f0582084402e85eb03e2156413f88050b7a235c2638dcd0932240c0e1843900da072c39180a0806300c4012800905a621e4026800d1a1e37e42d7807080630024169880500120b4c43c8025001a210c01e889105ea022c2d78a7f11ae018c2a982a90baa09d2007c02500120b4c43c804d001a003c4028c8700120b4c007800d004a00c41478842806321e4402804d0b5e343a007c00918b6030401a836f005e01bc0868b530121002600680250012003c47c40218e5a1b94079400f90f200c40ee80708013003c059800903fe0dba004c00d004a0024075805e801f003c0068025004203ac02785bd00b225444374059809e02bc0108009001a00942de85f7110e00642f5802502020654188806d012d013e0578021001a009441c8009094a16bc103403b819a16cc5e983b719fa1c8c39587290076256c4b686e112aa032c027400f801a009400788f910f2016443c880511f2129404d8df300e1026e077887880b312940608dcd108500de0f380da802700d4222400f804a274c01b821100b2026c03482f703fe004c06780b5001e027c0b08237106102d601a81590349027e11b886c8137003402c8cc1006e1974012800d1b9a321c3f640598012016401b4091806a0804106802f00de057202cc021042200d40b6836f016e016430540378012003401b8cc1171e009202fc5af198219fa01bc037004220e40758009006e0034252805f0cfd016602c856081170b84038c1e701b6235a036c1bb03590166104802e806f08fc5b440318b5e17da006c001001a0164018808b06e100c6045837301260094006806d0116026c0178373061e0834038820b068222443308879006e05ec0188091100900c625f803102fa040a01bc8911206364409a828b006e235c6b688f8813706241b9408b804a0034036889105de0bd4402808b00f221e43308255013e1c8c4ae8df911ae01c433f8abf094223e4481814f02f60e9c1d6816f0439023e0e1818a811701b400682f5100a0bbc43c80250cc20d04100802f114e022c1888d91120637e40bd80b511ad022e017806d001a0bd4402802500de01c42168cdb014e240c114817b0462109413088dc80db026c1b8800d004a0a3c32e80710cfe0bd4177828f011e01b4045828d007e2634058814f0ff5026e04d802f001a00941478071085a1974158409787f6219201bc4c5006d01a601a8372806f0bd4034400d806e003442180250b7a02fc07d8879009a025c009862d03a2073c46e8abf11f213fc33f848f027202c204bc00d017e03ec43c804d006e210c01285bd012d02fe01b800d108600942de88910cc202fc071821d0bd60174067867f091e12b407388f881c719842de8091005d02fe4488661012f05ec615890280e316b42d78288801b00dc08d8071017e038c10e81e703e60dc402f811505c6004c41581d1001a20dc210809681c707fc017882d085a002c30781e70c26017c2b08cdb097a20ea05fc11b004a05ec41d865f013601e408a837104aa03ec05f882b050208ec41c80e31bf210fc419409b813600ba05ac4bd077d01c601b80b500e207fc10e80fb004a16f40978169020904be2de8c61091e17cc05840b5806e01c401280fb02f6383c2de867f030e05ec24784a1016202d40a8809d0442189a038c11b00e204561b8836f01260bda038c0250b7a00bc216809b00e2183c082caf103cd026e21681e30c1d024633f8071891e0efc058406d891e151c2a5842702f6263201bc03700e201b409a80f9112101c641680f90fd101b601b80710fde009407d87ed03fe0a442de82d7091e01b410e80910026152c0f987fb03a213fc23b406d891e05ec0c3806d168a109c3fd8547013a088423b4079806a0dba038c025025601c403c8b4110c501e62de8079098a026c10e854b018a03e61758104818b07cc201409b898a05ec0c3837105d63184444809d093a2f0c440822102a101e603c80911682221a048c04d011625942a5407982f60dc4175814a80e316f40ff8863008f02446304037804a011c4218135025621e4038809b018a23e4262836f036e16f4330830f00f22d9c4b787230e52256c37088eb01ce033c0f8803681cf039c07c854a81cf05ec0c38903093a235c46e84ff0b31033e0eb81cf0426))) (q (q (ReplayFast.packedGroup 6 0x2400d88f900b619dc17486cf03fe003c0c880a30f4d006e0048007016612e400d86cf03fe013c04482471ae202bc0328a828013001c40288790186224401980bf11f21b3c0038107019600241c28731129226fa019c011096200c64018842803f02a4073401b8972037c02482e90036028c1af401b80720644088835503fe069c1194007800e005e0448666800f00440038017094a197403086d11b5d005e36888f9006a00e402484c718b603c4079887f0bb608f407e8647087a359c00f809a800f005c003400d801a025200bcbf3002e040c04480b500e600c41be40078022001c00d80330cba014a00dc0350076041c1748cb512860782004c03b02320024027811311b9002601d8341005e07e44f44007801200cc00382f700d1001e00880350076041c01b86d1100a21e400388dd027601cc2ef83f70176022a003c8910fbe041c01d8035000e006c48186cf03f600bc0274007818e129401a80450022001c08380cb02020e14048813b025a02ac4e7845107ee060c037890309d6022c04a83d1009501161fa8011020e00ec065813b07ee094404582710175002600880330cba011400480538da2016c4024045802200cc32e82430da22014022805300b71e044214053802200ec0838037036a07d461f820f045e092402d81530f4d00ce0198a20806f041c01d805280671b44019807101ee034a019c049012e00cc253806d01ad00ce01c84650c8603ec2bb4031810e04240394011806e0004008402585e2017c4e280a701c2049200bc29301aa0412008c025006e00440198017006e023436588f910860e24018408d806e03ac083859d002e0234050840d0196260c06885fb1a5e0e8406e825e81d716743334033806e055c008c0eb00660042075c1e704d90046094862d011a079c07580108253075c04681e7029900de0128036824b0ad40ea87a6806f020c09286cf048a1b44421803711ae005c01488f880a7014c03941258d9e0a3a077c05f0126029c4e2875f1a623492025c531030a121a015c0731a5e04b200ec1870f51005e00b81e70066182a00bc01700961b3c1354017802e0a8401c80ef0d9e007200bc017014a00aa002cc7f0009047e53d8004823b06ac002411b837a001208cc197000904560b38004821f066c002410d84b6001206fc0df00090146028800482130474002410783820012030c1290009004e009806081e303c400241058532001200fc01f0009040e08780048107020c002410182aa001207dc24f000903de0e2800481eb06e400240f393aa0012077c1d90009005600a800481db067c002404b80960012075c5dd000903a60d4800481cf176400240e3833a001206dc3530009035e5ef800481a72b5c002408d811a0012019c033000903461138004819f2f3400240cd97c60012065c1df000902fe0ed8004816b28bc00240b388260012057c1cd000902b66488004815722dc00240a793b20012051cc93000902860e38004813722bc00240918d020012045c1b1000902262e78004810f0e64002407d873e001203dc583000901d62c4800480e7162c00240718aca0012036c563000901ae2e8800480bf194c002405387260012024c395000900ee2e9800480731944002402b90f2005c0028513011a00cc01c86cb03ce07fc09b4017802e00aa016c0050126304200bc6cb002e001432881d88057001411c8878804b08e4002401d800a03b4019806b0c15005e002808d006600e40eb81e7040a00441d882cd003a022413c8d53075e080c21140138ade0012005c4010145002601a8b06800b01c4002800b00560022005c0090d96005c01a80250002002c1b98045004610b446180a711ae04c455385471a6603da005c0250076084400b812b00f2004c43c804901ee00b40a3800b084e00c2024c03b004a04ac43c85e9006300a446b4025804a00ec2de8030808b01d4039403b80121b2c00b80350012196c012800110862da409a8df9051a048200bc009002e0014015c00102c9005e00486cb004a00ac2de80170063002432d8abf026900ae0368001006201b400b80090cb6009409a8db90056000421386e7108500ae00b8135004a09646e58120802f04ac0368025002e16f412c80cd036e00ac3a1812113de00ec00088910342240a01dc4eb02360014012803b00020f5c481402b804a16f406681b70e8617a4090401780120094365802b0002210c00b81dd024100ae41580af10f10016022800501b217a403e4023927e0952002c0090d96011426280050422000404e80230bd2109c27988dd0c1e09a42f5805d05d6014a011c045098a0014108802b05d6041c5a0802302d500ae090800111821f7c002804500be00942de80090cb6131408d82110886224413f807b07f602843428311068e1c8c3958729156e05cc043895b0e721d4c4aa849d03d607b442682ff120600ac07a8143028a05042d1855b13420dd402480ab074e15e41fc83c080f70114262809d00020014108802504aa24fc216854709e606346a6405f812201ec0498535098605c2022c0090d960114002809101260294045889100be109c084405f826a002432d80b1000a2dec090404580121b2c056805f015a0f1c213843f076a04d40128005036e16f4004865b0186026c0cc80a107f61c8c394828106222574370895518c2128448182af0cee) (ReplayFast.packedGroup 5 0x198c00080070006235c40285b5016219fa009c00105e203bc06d80a900be01ac074811f00f5003e0008699009a0044000805f0206024c12080f5005a04ec096829307ee009c056875e8003000400980f9001e004c000801b0022007400380150bf2011a00ec011000e00542fc803f003a007c4408021004605ec0a48888804707dc011888913de221c26280c50a95008e25f81d30505008610e860f030e085c21684211786008c04a401f802200642f5821d030e05ec10b860f085a108404a8021003e189c011c06d039e03fa010c15f1aba01b407f401d802200540038833154e20e401c84c5003a027441b81f3039e043c0bf821d0ebe08844c3401585ea00541b8401b90c6001c434801b105602dc00f887102f612fc03f821c803f0524008401b8422005404c40138022001c0078001002e19745af8012802f004401f898d029e005a00ac02f085a033a009c011001e0004006c007001220cc09f87e8801301ac0678101020e10b4017800d042e089431e862d00f50006007800100121b2c12c8011000e04841088015003e0bac00d81490025007e008808311821f7c108805d112217ac2f785ed0d6a183c5b7842d0e62008c499873b114e19cc18881af01921c640ba40158022020c014814911f20054009401b800e12fc085804100b1002600086cb001e00442db808310f2001c04f81348003003c0008083027a004403580cf001200f417a810700aa1034216822d00ee060200bc0b102661fea000c011001e001c01f8001016226343fa87e9095201ac08081070ff6103401c8043021a148c23b4001801e1b2c00880010cba001c55288d6802b00e406c82668013033c216806b018201e401a89430011003e04186cf001e03e400886cf001e001c00a85f90da2235c53f8890802b004417a806b06e2182c0f98056801f0044003893b0cba2a9400a40098012003a00ac0070da2235a007c007020e01ac01540098022001c01a80cb020e04b403e813b00de0fdc033822e800f020c00b8011000e1b4432e800900a20bc407688f913c603ba004c01110f2002447c84a500c200c2004c0f101ad001e004800f0da2001c0088843120616dc4f7811b11f1001e00880070da220140048903001e017c042803b01520bbc08e8cb50576005405e88f9099a13bc60587690dca0c0444886cf03fa06fc65b81170f4e021c03140158152017c00a801f0c6e18f432281270575003e00486d1100a240c43c891f006621e43ef8007017e23e427780b9092222443b480210d9e06fa004c0110da2201432e84b1001236bc02f803b01520bbc65a86cf005e013c071811911b9002600888050cba)) (q (ReplayFast.packedGroup 3 0x4006801d000e004c0068005026a004410880010036127c001824b02b6040c0074007802600340028009024500160028011003217ac00080070206024c096800b0c1d001600680130002017c0018843015201ac056860b03ee001403d400d802219740098007001a16dc36880170cfd003e0498014801b0044009800f0019005609d812d0022000402f8007007e053c1188d2f019a01d4128863d0416023a009c6cb0036007c00a801300420044000832f0632229c2dc81f105e21b3c60787350dc22a9c04080e5022a2cc426a40218002000c012401f800200760018890802b1b2c00a401b800e020c46b40158022) (ReplayFast.packedGroup 0 0x405280010256))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446918 : (runProg 6 (evenMask 217) (s2446918,get4 s2446918 0) p2446918).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h22 h28 h58 h60 h64 h80 h88 h96 h118 h120 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2446918 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3954,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z952,(R u101 Z1935 101),Z2847⟩,⟨⟨(R u7 Z316 7),Z4038,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u57 Z1242 57),Z2215,Z3105⟩,⟨⟨Z519,Z4142,Z519,Z519⟩,Z1475,Z2367,Z3432⟩,⟨(R u7 Z716 7),(R u101 (R u65 Z1703 65) 101),(R Z2588 u118 118),Z3780⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3974,(R u65 Z63 65),(R u65 Z63 65)⟩,Z999,(R u120 Z2051 120),(R u57 Z2925 57)⟩,⟨⟨(R u71 Z361 71),Z4058,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1288,(R u60 Z2233 60),(R Z3183 u58 58)⟩,⟨(R Z567 u28 28),Z1531,Z2404,Z3551⟩,⟨(R u65 Z847 65),Z1760,Z2641,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3994,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1056,(R u121 Z2106 121),(R u121 Z2941 121)⟩,⟨⟨Z446,Z4099,Z446,Z446⟩,Z1341,Z2258,(R Z3258 u128 128)⟩,⟨Z602,Z1553,(R u64 Z2449 64),Z3613⟩,⟨Z894,Z1841,(R u60 Z2667 60),Z3908⟩⟩,⟨⟨⟨Z186,(R Z4016 u22 22),Z186,Z186⟩,Z1129,Z2166,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z480,Z4117,Z480,Z480⟩,Z1393,(R u101 Z2316 101),Z3335⟩,⟨Z675,Z1595,(R u121 Z2516 121),Z3707⟩,⟨Z913,(R u37 Z1873 37),(R u101 Z2745 101),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3960,(R u65 Z23 65),(R u65 Z23 65)⟩,Z964,(R Z1957 u118 118),(R (R u120 (R Z2906 u118 118) 120) u128 128)⟩,⟨⟨(R u71 Z321 71),Z4042,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u57 Z1250 57),Z2220,(R u121 Z3136 121)⟩,⟨⟨Z526,Z4148,Z526,Z526⟩,Z1496,Z2371,Z3443⟩,⟨(R u71 Z746 71),Z1726,(R Z2592 u118 118),Z3786⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3980 u22 22),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1016,Z2055,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u1 Z389 1),Z4064,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R Z1312 u28 28) u58 58),(R u60 Z2237 60),(R (R Z3206 u118 118) u128 128)⟩,⟨Z575,Z1536,Z2414,Z3568⟩,⟨(R u65 Z856 65),Z1773,Z2645,Z3875⟩⟩,⟨⟨⟨Z157,(R Z4000 u22 22),Z157,Z157⟩,Z1064,(R Z2138 u58 58),(R u121 Z2945 121)⟩,⟨⟨Z457,Z4103,Z457,Z457⟩,(R Z1364 u28 28),Z2267,(R Z3262 u128 128)⟩,⟨Z628,(R Z1578 u32 32),Z2463,Z3644⟩,⟨Z901,Z1845,(R u120 Z2679 120),Z3919⟩⟩,⟨⟨⟨Z190,Z4022,Z190,Z190⟩,(R u7 Z1146 7),Z2170,(R u57 Z3014 57)⟩,⟨⟨Z484,Z4128,Z484,Z484⟩,(R u96 Z1425 96),Z2325,Z3351⟩,⟨Z687,(R u96 Z1633 96),(R u121 Z2529 121),Z3715⟩,⟨Z917,(R u101 Z1889 101),Z2770,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3964,(R u65 Z32 65),(R u65 Z32 65)⟩,Z970,(R u37 (R u7 Z1974 7) 37),(R (R u120 (R Z2910 u88 88) 120) u128 128)⟩,⟨⟨(R u71 Z330 71),Z4048,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u121 Z1270 121),Z2224,(R u121 Z3143 121)⟩,⟨⟨Z535,Z4156,Z535,Z535⟩,Z1506,Z2375,Z3508⟩,⟨Z759,Z1749,Z2616,Z3792⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3986,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1021 u88 88),Z2064,(R u121 Z2933 121)⟩,⟨⟨(R u65 Z418 65),Z4085,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1328,(R u60 Z2242 60),(R (R Z3210 u118 118) u128 128)⟩,⟨Z592,(R u96 Z1540 96),Z2421,Z3574⟩,⟨Z868,Z1814,Z2650,Z3896⟩⟩,⟨⟨⟨Z164,(R Z4006 u22 22),Z164,Z164⟩,(R Z1075 u69 69),(R Z2143 u58 58),(R u121 Z2980 121)⟩,⟨⟨Z469,Z4107,Z469,Z469⟩,Z1373,(R Z2274 u124 124),(R u64 (R u60 Z3276 60) 64)⟩,⟨Z635,(R u96 Z1583 96),(R (R Z2485 u80 80) u128 128),Z3653⟩,⟨Z905,Z1859,(R u120 Z2686 120),Z3923⟩⟩,⟨⟨⟨Z289,Z4026,Z289,Z289⟩,(R u71 Z1171 71),Z2191,(R u121 Z3038 121)⟩,⟨⟨Z490,Z4132,Z490,Z490⟩,(R u96 Z1432 96),Z2348,Z3384⟩,⟨Z698,(R (R u96 (R (R Z1657 u80 80) u88 88) 96) u128 128),Z2544,Z3724⟩,⟨Z926,(R u101 Z1898 101),(R Z2830 u56 56),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3970,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z992 u28 28),(R u101 (R u71 Z2000 71) 101),(R u57 Z2921 57)⟩,⟨⟨(R u7 Z335 7),Z4054,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u121 Z1277 121),(R u60 Z2229 60),Z3158⟩,⟨⟨Z545,Z4167,Z545,Z545⟩,(R u96 Z1527 96),Z2379,Z3521⟩,⟨(R u1 Z814 1),Z1754,Z2630,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3990,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1050,(R u121 Z2093 121),(R u121 Z2937 121)⟩,⟨⟨(R u65 Z430 65),Z4090,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1337,Z2251,Z3251⟩,⟨Z596,Z1544,Z2432,Z3589⟩,⟨Z880,Z1827,Z2657,(R Z3902 u22 22)⟩⟩,⟨⟨⟨Z182,(R Z4010 u22 22),Z182,Z182⟩,(R (R Z1124 u88 88) u118 118),Z2159,Z2999⟩,⟨⟨Z476,Z4113,Z476,Z476⟩,Z1389,(R u101 Z2307 101),Z3323⟩,⟨(R Z647 u69 69),(R u96 Z1588 96),(R u57 Z2490 57),Z3665⟩,⟨Z909,Z1866,(R u37 Z2703 37),Z3927⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4032,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1177 u88 88),Z2201,(R Z3050 u124 124)⟩,⟨⟨Z499,Z4138,Z499,Z499⟩,Z1447,Z2361,Z3422⟩,⟨(R Z702 u80 80),(R u37 (R u1 Z1677 1) 37),(R Z2567 u58 58),Z3762⟩,⟨Z945,(R u37 Z1908 37),(R u120 Z2837 120),Z3950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3955,(R u65 Z19 65),(R u65 Z19 65)⟩,Z956,(R u101 Z1936 101),Z2850⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4039,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u57 Z1244 57),Z2217,(R u57 Z3112 57)⟩,⟨⟨Z522,Z4145,Z522,Z522⟩,Z1487,Z2368,Z3433⟩,⟨(R u7 Z722 7),(R u101 (R u65 Z1704 65) 101),(R Z2589 u118 118),Z3782⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3975,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1000,Z2052,(R u57 Z2926 57)⟩,⟨⟨(R u71 Z364 71),Z4059,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1309 u28 28),Z2234,Z3194⟩,⟨(R Z569 u28 28),Z1532,Z2409,Z3563⟩,⟨(R u65 Z849 65),Z1761,Z2642,Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3997,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1058,Z2117,(R u121 Z2942 121)⟩,⟨⟨Z452,Z4100,Z452,Z452⟩,Z1353,Z2260,(R Z3259 u128 128)⟩,⟨Z605,Z1564,(R u64 Z2454 64),Z3620⟩,⟨Z895,Z1842,(R u120 Z2674 120),Z3914⟩⟩,⟨⟨⟨Z187,Z4017,Z187,Z187⟩,(R u7 Z1132 7),Z2167,(R u57 Z3010 57)⟩,⟨⟨Z481,Z4118,Z481,Z481⟩,(R u96 Z1421 96),(R u101 Z2317 101),Z3337⟩,⟨Z676,Z1597,(R u121 Z2519 121),Z3708⟩,⟨Z914,(R u37 Z1879 37),(R u101 Z2746 101),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3961 u22 22),(R u65 Z25 65),(R u65 Z25 65)⟩,Z966,(R u37 (R u7 Z1962 7) 37),(R (R u120 (R (R Z2907 u88 88) u118 118) 120) u128 128)⟩,⟨⟨(R u71 Z322 71),Z4043,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u57 Z1251 57),Z2221,(R u121 Z3137 121)⟩,⟨⟨Z529,Z4151,Z529,Z529⟩,Z1497,Z2372,Z3456⟩,⟨(R u71 Z748 71),Z1728,(R Z2593 u118 118),Z3787⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3981,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1017 u88 88),(R u120 Z2056 120),(R u121 Z2930 121)⟩,⟨⟨(R u1 Z398 1),Z4079,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1313 u58 58),Z2238,(R Z3207 u128 128)⟩,⟨Z580,(R u96 Z1537 96),Z2415,Z3569⟩,⟨Z859,Z1787,Z2646,Z3876⟩⟩,⟨⟨⟨Z160,(R Z4001 u22 22),Z160,Z160⟩,Z1067,(R Z2140 u58 58),(R u121 Z2977 121)⟩,⟨⟨Z458,Z4104,Z458,Z458⟩,(R Z1365 u28 28),(R Z2270 u124 124),(R u64 (R u60 Z3265 60) 64)⟩,⟨Z629,(R u96 Z1580 96),Z2472,Z3647⟩,⟨Z902,Z1848,(R u120 Z2680 120),Z3920⟩⟩,⟨⟨⟨Z247,Z4023,Z247,Z247⟩,(R u7 Z1149 7),Z2172,(R u57 Z3015 57)⟩,⟨⟨Z485,Z4129,Z485,Z485⟩,(R u96 Z1426 96),Z2329,Z3352⟩,⟨Z695,(R (R u96 (R Z1654 u88 88) 96) u128 128),(R u121 Z2532 121),Z3716⟩,⟨Z919,(R u101 Z1891 101),Z2806,(R Z3941 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3967,(R u65 Z33 65),(R u65 Z33 65)⟩,Z973,(R u101 (R u71 Z1988 71) 101),(R (R u120 (R (R Z2911 u88 88) u118 118) 120) u128 128)⟩,⟨⟨(R u71 Z332 71),Z4049,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u121 Z1271 121),Z2225,(R u121 Z3144 121)⟩,⟨⟨Z538,Z4157,Z538,Z538⟩,Z1507,Z2376,Z3509⟩,⟨Z769,Z1750,Z2618,Z3823⟩⟩,⟨⟨⟨Z88,Z3987,Z88,Z88⟩,(R Z1022 u88 88),(R u57 Z2067 57),(R u121 Z2934 121)⟩,⟨⟨(R u65 Z421 65),Z4086,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1331,(R u60 Z2243 60),Z3211⟩,⟨(R Z593 u80 80),(R u96 Z1541 96),Z2424,Z3575⟩,⟨Z873,Z1817,Z2651,Z3898⟩⟩,⟨⟨⟨Z178,(R Z4007 u22 22),Z178,Z178⟩,Z1108,Z2150,(R u121 Z2981 121)⟩,⟨⟨Z470,Z4108,Z470,Z470⟩,Z1384,(R Z2275 u124 124),Z3319⟩,⟨Z637,(R u96 Z1584 96),(R (R Z2486 u80 80) u128 128),Z3658⟩,⟨Z906,Z1860,Z2689,Z3924⟩⟩,⟨⟨⟨Z290,Z4027,Z290,Z290⟩,(R u71 Z1172 71),Z2193,(R u121 Z3039 121)⟩,⟨⟨Z491,Z4133,Z491,Z491⟩,Z1434,Z2356,Z3385⟩,⟨(R Z699 u80 80),(R (R u96 (R (R Z1658 u80 80) u88 88) 96) u128 128),Z2553,Z3729⟩,⟨Z928,(R u101 Z1899 101),(R u120 Z2833 120),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3971,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z994 u28 28),Z2011,(R u57 Z2922 57)⟩,⟨⟨(R u7 Z339 7),Z4055,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u121 Z1279 121),Z2230,(R u64 Z3160 64)⟩,⟨Z546,(R u96 Z1528 96),Z2380,Z3524⟩,⟨(R u65 Z840 65),Z1755,Z2632,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3991,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1051,(R u121 Z2096 121),(R u121 Z2938 121)⟩,⟨⟨Z436,Z4091,Z436,Z436⟩,Z1338,Z2253,Z3253⟩,⟨(R Z597 u80 80),Z1545,Z2434,Z3591⟩,⟨Z884,Z1833,(R u60 Z2661 60),Z3904⟩⟩,⟨⟨⟨Z183,(R Z4011 u22 22),Z183,Z183⟩,(R (R Z1125 u88 88) u118 118),Z2161,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z477,Z4114,Z477,Z477⟩,Z1390,(R u101 Z2310 101),Z3327⟩,⟨(R Z649 u69 69),(R u96 Z1589 96),(R u57 Z2493 57),Z3668⟩,⟨Z910,Z1868,(R u101 Z2738 101),Z3928⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4033,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R (R Z1206 u22 22) u32 32) u56 56),Z2203,(R u64 (R u60 Z3057 60) 64)⟩,⟨⟨Z503,Z4139,Z503,Z503⟩,Z1468,Z2362,Z3424⟩,⟨(R Z704 u80 80),(R u37 (R u1 Z1678 1) 37),Z2570,Z3763⟩,⟨Z947,(R u37 Z1911 37),(R u120 Z2839 120),Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3958,(R u65 Z21 65),(R u65 Z21 65)⟩,Z958,(R u101 Z1938 101),Z2858⟩,⟨⟨(R u71 Z319 71),Z4040,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u57 Z1245 57),Z2218,(R u57 Z3118 57)⟩,⟨⟨Z523,Z4146,Z523,Z523⟩,Z1494,Z2369,Z3437⟩,⟨(R u71 Z742 71),Z1712,(R Z2590 u118 118),Z3783⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3978,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1010,(R u120 Z2053 120),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z367 71),Z4060,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R Z1310 u28 28) u58 58),(R u60 Z2235 60),Z3203⟩,⟨(R Z570 u28 28),Z1533,Z2411,Z3564⟩,⟨(R u65 Z851 65),Z1763,Z2643,Z3866⟩⟩,⟨⟨⟨Z141,Z3998,Z141,Z141⟩,Z1060,Z2119,(R u121 Z2943 121)⟩,⟨⟨Z453,Z4101,Z453,Z453⟩,(R Z1362 u28 28),Z2262,(R Z3260 u128 128)⟩,⟨Z609,Z1565,Z2457,Z3632⟩,⟨Z897,Z1843,Z2676,Z3915⟩⟩,⟨⟨⟨Z188,Z4018,Z188,Z188⟩,(R u7 Z1135 7),Z2168,(R u57 Z3012 57)⟩,⟨⟨Z482,Z4119,Z482,Z482⟩,Z1422,(R u101 Z2320 101),Z3339⟩,⟨Z678,Z1598,(R u121 Z2523 121),Z3712⟩,⟨Z915,(R u37 Z1880 37),(R Z2748 u118 118),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3962,(R u65 Z26 65),(R u65 Z26 65)⟩,Z968,(R u37 (R u7 Z1971 7) 37),(R u120 (R (R Z2908 u88 88) u118 118) 120)⟩,⟨⟨(R u71 Z327 71),Z4044,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u121 Z1265 121),Z2222,(R u121 Z3138 121)⟩,⟨⟨Z531,Z4152,Z531,Z531⟩,Z1498,Z2373,Z3469⟩,⟨(R u71 Z749 71),Z1732,Z2594,Z3789⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3982,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1018 u88 88),(R u120 Z2057 120),(R u121 Z2931 121)⟩,⟨⟨(R u1 Z402 1),Z4080,(R u1 Z402 1),(R u1 Z402 1)⟩,(R (R Z1314 u28 28) u58 58),(R u60 Z2239 60),(R (R Z3208 u118 118) u128 128)⟩,⟨Z582,(R u96 Z1538 96),Z2418,Z3570⟩,⟨Z864,Z1799,Z2647,Z3881⟩⟩,⟨⟨⟨Z161,(R Z4004 u22 22),Z161,Z161⟩,(R Z1070 u69 69),(R Z2141 u58 58),(R u121 Z2978 121)⟩,⟨⟨Z459,Z4105,Z459,Z459⟩,(R Z1366 u28 28),(R Z2272 u124 124),(R u64 Z3267 64)⟩,⟨Z631,(R u96 Z1581 96),(R Z2482 u128 128),Z3651⟩,⟨Z903,Z1854,Z2683,Z3921⟩⟩,⟨⟨⟨Z285,Z4024,Z285,Z285⟩,(R u71 Z1167 71),Z2174,(R u121 Z3036 121)⟩,⟨⟨Z486,Z4130,Z486,Z486⟩,Z1428,Z2341,Z3353⟩,⟨Z696,(R (R u96 (R Z1655 u80 80) 96) u128 128),Z2537,Z3718⟩,⟨Z922,(R u101 Z1892 101),Z2817,Z3942⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3968,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z980,(R u101 (R u71 Z1997 71) 101),(R u57 Z2919 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4052,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u121 Z1274 121),(R u60 Z2226 60),(R u121 Z3149 121)⟩,⟨⟨Z540,Z4160,Z540,Z540⟩,Z1510,Z2377,Z3512⟩,⟨Z771,Z1752,Z2619,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3988,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1023,(R u57 Z2074 57),(R u121 Z2935 121)⟩,⟨⟨(R u65 Z424 65),Z4087,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1335,Z2245,(R u64 Z3220 64)⟩,⟨(R Z594 u80 80),(R u96 Z1542 96),Z2427,Z3577⟩,⟨Z878,Z1818,(R u60 Z2655 60),Z3900⟩⟩,⟨⟨⟨Z179,(R Z4008 u22 22),Z179,Z179⟩,Z1119,Z2154,(R u121 Z2982 121)⟩,⟨⟨Z472,Z4109,Z472,Z472⟩,Z1386,(R u37 Z2294 37),Z3321⟩,⟨Z638,(R u96 Z1585 96),(R (R Z2487 u80 80) u128 128),Z3660⟩,⟨Z907,Z1861,(R u120 Z2692 120),Z3925⟩⟩,⟨⟨⟨Z293,Z4028,Z293,Z293⟩,(R u71 Z1174 71),Z2194,(R u121 Z3040 121)⟩,⟨⟨Z493,Z4134,Z493,Z493⟩,(R u96 Z1437 96),Z2358,Z3388⟩,⟨(R Z700 u80 80),(R u37 (R u1 Z1666 1) 37),(R Z2563 u58 58),Z3753⟩,⟨Z940,(R u101 Z1901 101),(R u120 Z2834 120),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3972,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z995 u28 28),Z2048,(R u57 Z2923 57)⟩,⟨⟨(R u7 Z340 7),Z4056,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u121 Z1280 121),(R u60 Z2231 60),(R u64 Z3172 64)⟩,⟨Z550,(R u96 Z1529 96),Z2381,Z3545⟩,⟨(R u65 Z843 65),Z1757,Z2637,Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3992,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1053,(R u121 Z2100 121),(R u121 Z2939 121)⟩,⟨⟨Z440,Z4092,Z440,Z440⟩,Z1339,Z2254,Z3254⟩,⟨(R Z598 u80 80),Z1546,Z2435,Z3593⟩,⟨Z891,Z1834,(R u60 Z2662 60),Z3905⟩⟩,⟨⟨⟨Z184,(R Z4012 u22 22),Z184,Z184⟩,(R (R Z1126 u88 88) u118 118),Z2164,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z478,Z4115,Z478,Z478⟩,Z1391,(R u101 Z2311 101),Z3328⟩,⟨(R Z651 u69 69),Z1592,(R u57 Z2499 57),Z3699⟩,⟨Z911,Z1869,(R u101 Z2740 101),Z3930⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4034,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1235,Z2206,(R u64 (R u60 Z3069 60) 64)⟩,⟨⟨Z512,Z4140,Z512,Z512⟩,Z1469,Z2365,Z3427⟩,⟨(R u7 Z710 7),(R u101 (R u65 Z1692 65) 101),Z2577,Z3775⟩,⟨Z948,(R u101 Z1932 101),(R u120 Z2841 120),Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3959,(R u65 Z22 65),(R u65 Z22 65)⟩,Z961,(R u101 Z1940 101),(R u120 Z2891 120)⟩,⟨⟨(R u71 Z320 71),Z4041,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u57 Z1248 57),Z2219,(R u121 Z3132 121)⟩,⟨⟨Z525,Z4147,Z525,Z525⟩,Z1495,Z2370,Z3439⟩,⟨(R u71 Z745 71),Z1724,Z2591,Z3784⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3979,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1011,(R u120 Z2054 120),(R u57 Z2928 57)⟩,⟨⟨(R (R Z386 u80 80) u88 88),Z4063,(R (R Z386 u80 80) u88 88),(R (R Z386 u80 80) u88 88)⟩,(R (R Z1311 u28 28) u58 58),Z2236,(R (R Z3205 u118 118) u128 128)⟩,⟨(R Z572 u28 28),Z1534,Z2412,Z3566⟩,⟨(R u65 Z853 65),Z1765,Z2644,Z3868⟩⟩,⟨⟨⟨Z155,(R Z3999 u22 22),Z155,Z155⟩,Z1062,Z2132,(R u121 Z2944 121)⟩,⟨⟨Z456,Z4102,Z456,Z456⟩,(R Z1363 u28 28),Z2264,(R Z3261 u128 128)⟩,⟨(R Z625 u5 5),Z1566,Z2462,Z3633⟩,⟨Z899,Z1844,Z2677,Z3916⟩⟩,⟨⟨⟨Z189,Z4021,Z189,Z189⟩,(R u7 Z1137 7),Z2169,(R u57 Z3013 57)⟩,⟨⟨Z483,Z4120,Z483,Z483⟩,Z1423,(R u101 Z2322 101),Z3341⟩,⟨Z685,Z1605,(R u121 Z2525 121),Z3713⟩,⟨Z916,(R u37 (R Z1888 u5 5) 37),Z2758,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3963,(R u65 Z31 65),(R u65 Z31 65)⟩,Z969,(R u37 (R u7 Z1973 7) 37),(R (R u120 (R (R Z2909 u88 88) u118 118) 120) u128 128)⟩,⟨⟨(R u71 Z328 71),Z4045,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u121 Z1268 121),Z2223,(R u121 Z3142 121)⟩,⟨⟨Z532,Z4153,Z532,Z532⟩,Z1500,Z2374,Z3505⟩,⟨(R u71 Z751 71),Z1734,Z2615,Z3791⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3983,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1019 u88 88),Z2059,(R u121 Z2932 121)⟩,⟨⟨(R u65 Z415 65),Z4083,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1317,(R u60 Z2240 60),(R Z3209 u118 118)⟩,⟨Z588,(R u96 Z1539 96),Z2420,Z3572⟩,⟨Z866,Z1813,(R u60 Z2649 60),Z3883⟩⟩,⟨⟨⟨Z163,(R Z4005 u22 22),Z163,Z163⟩,(R Z1072 u69 69),(R Z2142 u58 58),(R u121 Z2979 121)⟩,⟨⟨Z467,Z4106,Z467,Z467⟩,Z1372,(R Z2273 u124 124),(R u64 (R u60 Z3270 60) 64)⟩,⟨Z632,(R u96 Z1582 96),(R (R Z2484 u80 80) u128 128),Z3652⟩,⟨Z904,Z1857,(R u120 Z2685 120),Z3922⟩⟩,⟨⟨⟨Z287,Z4025,Z287,Z287⟩,(R u71 Z1169 71),Z2179,(R u121 Z3037 121)⟩,⟨⟨Z487,Z4131,Z487,Z487⟩,(R u96 Z1431 96),Z2342,Z3382⟩,⟨Z697,(R (R u96 (R (R Z1656 u80 80) u88 88) 96) u128 128),Z2541,Z3721⟩,⟨Z924,(R u101 Z1895 101),Z2824,Z3943⟩⟩⟩,⟨⟨⟨⟨Z35,Z3969,Z35,Z35⟩,Z986,(R u101 (R u71 Z1999 71) 101),(R u57 Z2920 57)⟩,⟨⟨Z334,Z4053,Z334,Z334⟩,(R u121 Z1276 121),Z2227,(R u121 Z3150 121)⟩,⟨⟨Z541,Z4161,Z541,Z541⟩,Z1519,Z2378,Z3515⟩,⟨(R Z782 u32 32),Z1753,Z2627,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3989,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1046 u5 5) u22 22),Z2086,(R u121 Z2936 121)⟩,⟨⟨(R u65 Z427 65),Z4088,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1336,Z2250,Z3237⟩,⟨(R Z595 u80 80),Z1543,Z2430,Z3579⟩,⟨Z879,Z1822,(R u60 Z2656 60),(R Z3901 u22 22)⟩⟩,⟨⟨⟨Z181,(R Z4009 u22 22),Z181,Z181⟩,(R Z1123 u88 88),Z2158,(R Z2998 u124 124)⟩,⟨⟨Z473,Z4112,Z473,Z473⟩,Z1388,(R u101 Z2304 101),Z3322⟩,⟨(R Z646 u69 69),(R u96 Z1586 96),Z2488,Z3663⟩,⟨Z908,Z1865,(R Z2697 u124 124),Z3926⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4029,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1175 71),Z2198,(R u121 Z3041 121)⟩,⟨⟨Z496,Z4135,Z496,Z496⟩,(R Z1444 u124 124),Z2359,Z3390⟩,⟨(R Z701 u80 80),(R u37 (R u1 Z1672 1) 37),(R Z2565 u58 58),Z3756⟩,⟨Z944,(R u101 (R Z1904 u69 69) 101),(R u120 Z2836 120),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3973,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z996 u28 28),(R u120 Z2049 120),(R u57 Z2924 57)⟩,⟨⟨(R u7 Z342 7),Z4057,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1282,Z2232,(R u64 Z3173 64)⟩,⟨Z555,(R u96 Z1530 96),Z2382,Z3547⟩,⟨(R u65 Z845 65),Z1758,Z2639,Z3841⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3993,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1054,(R u121 Z2102 121),(R u121 Z2940 121)⟩,⟨⟨Z443,Z4094,Z443,Z443⟩,Z1340,Z2256,Z3257⟩,⟨Z599,Z1551,(R u64 Z2447 64),Z3606⟩,⟨Z892,Z1839,Z2663,Z3906⟩⟩,⟨⟨⟨Z185,(R Z4015 u22 22),Z185,Z185⟩,(R (R Z1128 u88 88) u118 118),Z2165,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z479,Z4116,Z479,Z479⟩,Z1392,(R u101 Z2313 101),Z3333⟩,⟨Z652,Z1594,(R u57 Z2503 57),Z3706⟩,⟨Z912,Z1870,(R u101 Z2742 101),Z3935⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4037,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u57 Z1239 57),Z2214,(R (R u60 (R (R Z3076 u28 28) u58 58) 60) u188 188)⟩,⟨⟨Z515,Z4141,Z515,Z515⟩,Z1470,Z2366,Z3430⟩,⟨(R u7 Z713 7),(R u101 (R u65 Z1698 65) 101),Z2583,Z3776⟩,⟨Z950,(R u101 Z1933 101),Z2843,Z3953⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446918 ok2446918)
