import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2202838 : Store4 := (node (node (node (node (node (lf 155653) (lf 56628540137507) (lf 14027399313) (lf 3227975)) (node (lf 14027202705) (lf 8781505959783715651750) (lf 1843297) (lf 3441023)) (node (lf 119307280507029) (lf 67624193450027) (lf 1958121) (lf 119307280507029)) (node (lf 35736342732817) (lf 35738356260897) (lf 3178761) (lf 35736342732817))) (node (node (lf 13221568645) (lf 1035927981531652258) (lf 1531274456545656852) (lf 3490133)) (node (lf 29139004497941) (lf 1466419) (lf 7181492323) (lf 123155772080156)) (node (lf 1270031589472165906) (lf 33539064504349) (lf 679987) (lf 1270031589472165906)) (node (lf 123705863938193) (lf 106115624304800) (lf 3277083) (lf 123705863938193))) (node (node (lf 9740205143287027277828) (lf 1044931881915957412) (lf 123159866671256) (lf 3539297)) (node (lf 99516339658901) (lf 12282388627) (lf 108203214782563297027211302) (lf 1572928)) (node (lf 85837127663781805736280084) (lf 35738356244527) (lf 1802428) (lf 85837127663781805736280084)) (node (lf 15235063971) (lf 179227241021511) (lf 3522857) (lf 15235063971))) (node (node (lf 86321394720901) (lf 3288719403) (lf 1843421) (lf 3285391)) (node (lf 3691175955) (lf 99517749035156) (lf 128108608430249) (lf 3691175955)) (node (lf 10805829783) (lf 106115691372719) (lf 70927023611969) (lf 10805829783)) (node (lf 3557105701) (lf 8560262142083443769540) (lf 3473719) (lf 3557105701)))) (node (node (node (lf 1335443) (lf 10847144912193109418018) (lf 696403) (lf 3195211)) (node (lf 1812127763) (lf 35737416622121) (lf 12987084341976450695200) (lf 3244417)) (node (lf 88520954912905) (lf 94905178115550791936065562) (lf 1908945) (lf 88520954912905)) (node (lf 53330676293657) (lf 70922862583841) (lf 3244303) (lf 53330676293657))) (node (node (lf 11074183301) (lf 57727112241161) (lf 972894631594852500) (lf 3424599)) (node (lf 46732801155093) (lf 3557187603) (lf 7047241797) (lf 109963242962996)) (node (lf 12550643867) (lf 4362575901) (lf 1728691) (lf 12550643867)) (node (lf 123708011454609) (lf 1613893) (lf 3522845) (lf 123708011454609))) (node (node (lf 110511187370117) (lf 1400875) (lf 1810643) (lf 3457381)) (node (lf 117110136316053) (lf 1482805) (lf 1071984270166999238) (lf 1884262)) (node (lf 121508719730837) (lf 69823350956087) (lf 70927023595583) (lf 121508719730837)) (node (lf 15235113123) (lf 44535120453641) (lf 3457325) (lf 15235113123))) (node (node (lf 1302673) (lf 4228243499) (lf 15101305045) (lf 3359091)) (node (lf 100615582834835) (lf 11437512784544503578646) (lf 13355992209000575549482) (lf 100615582834835)) (node (lf 12819095707) (lf 140200686117023) (lf 3227907) (lf 12819095707)) (node (lf 303109) (lf 8560262142083443753096) (lf 3391803) (lf 303109)))) (node (node (node (lf 1409359877) (lf 100617059377319) (lf 14295916691) (lf 3440973)) (node (lf 10403111059) (lf 35737416572945) (lf 1013431976714764496) (lf 105563317338136)) (node (lf 972861642219094152) (lf 855787295844155546) (lf 974947) (lf 972861642219094152)) (node (lf 123705863954589) (lf 11806492703664705601568) (lf 3211543) (lf 123705863954589))) (node (node (lf 13745036271621) (lf 10920940888539839889416) (lf 1540295950055653398) (lf 3195229)) (node (lf 46732801122309) (lf 3959840803) (lf 195719646969892) (lf 1490998)) (node (lf 18143888236565) (lf 12685107381) (lf 8523800631) (lf 18143888236565)) (node (lf 1335331) (lf 5704884293) (lf 3211559) (lf 1335331))) (node (node (lf 110512261177481) (lf 102816082649251) (lf 1728667) (lf 3408231)) (node (lf 6641530511650192507012) (lf 1387137825643986964) (lf 1071983720075411622) (lf 6641530511650192507012)) (node (lf 8117414157133615890572) (lf 69823216705591) (lf 115457138711704186634616894) (lf 8117414157133615890572)) (node (lf 29139809902627) (lf 12101532526851584983048) (lf 3391797) (lf 29139809902627))) (node (node (lf 1187857) (lf 91277957943850287122169894) (lf 8523620447) (lf 3252619)) (node (lf 1253401) (lf 105015642742935) (lf 69826438291503) (lf 1253401)) (node (lf 1318945) (lf 140200551866543) (lf 3350935) (lf 1318945)) (node (lf 92370051022980) (lf 6241755205) (lf 3277119) (lf 92370051022980)))) (node (node (node (lf 4630814725) (lf 127005875298467) (lf 1531274456545771588) (lf 3375445)) (node (lf 29139004465171) (lf 106114751733905) (lf 1859683) (lf 1245208)) (node (lf 17044376608787) (lf 35738222026805) (lf 1007699) (lf 17044376608787)) (node (lf 88521223381137) (lf 106115691421873) (lf 3424537) (lf 88521223381137))) (node (node (lf 40133852209157) (lf 128104447402149) (lf 123709622493337) (lf 3408225)) (node (lf 99516339626131) (lf 12148170915) (lf 61029808136231) (lf 109964048269376)) (node (lf 51129237069845) (lf 12685058205) (lf 8523833451) (lf 51129237069845)) (node (lf 6644097059) (lf 13423386756) (lf 3326247) (lf 6644097059))) (node (node (lf 1155085) (lf 1351112876781551652) (lf 53332555767837) (lf 3391851)) (node (lf 1677910035) (lf 103915996995733) (lf 57731273269289) (lf 1677910035)) (node (lf 4228112407) (lf 106115691405495) (lf 17114710238) (lf 4228112407)) (node (lf 3557105701) (lf 110514274869385) (lf 3522869) (lf 3557105701))) (node (node (lf 11879456909) (lf 11745452199) (lf 17114603743) (lf 3416479)) (node (lf 1261025489527685128) (lf 100617260679318) (lf 16040911023) (lf 1261025489527685128)) (node (lf 53330676293663) (lf 7084410014100092207262) (lf 3514795) (lf 53330676293663)) (node (lf 56627600613411) (lf 53331750395921) (lf 3440961) (lf 56627600613411))))) (node (node (node (node (lf 141839281831940) (lf 56628540203047) (lf 15101206673) (lf 3342663)) (node (lf 7674638256168252833928) (lf 1450033) (lf 53332690051105) (lf 3473791)) (node (lf 88520954929289) (lf 94902964506261946789871642) (lf 1958097) (lf 88520954929289)) (node (lf 53328528777233) (lf 70922862583869) (lf 3227913) (lf 53328528777233))) (node (node (lf 10000375941) (lf 1384489) (lf 117112149942421) (lf 3539285)) (node (lf 46731190542357) (lf 3691421747) (lf 6913024035) (lf 1277980)) (node (lf 102815008792731) (lf 4094124061) (lf 13651140118577370775602) (lf 102815008792731)) (node (lf 106113677861009) (lf 869299194305052832) (lf 3391773) (lf 106113677861009))) (node (node (lf 9740205152083120300036) (lf 1044928033423917192) (lf 119311240331416) (lf 3375461)) (node (lf 117108525703317) (lf 12550824099) (lf 131407143526599) (lf 1638472)) (node (lf 85837127663781805736230924) (lf 35738356244511) (lf 2089087) (lf 85837127663781805736230924)) (node (lf 11476983971) (lf 1638599) (lf 3375405) (lf 11476983971))) (node (node (lf 10470137988) (lf 3288719399) (lf 15101304989) (lf 3309935)) (node (lf 3691241495) (lf 103366241058964) (lf 15638012073) (lf 3691241495)) (node (lf 12819112095) (lf 106115691372703) (lf 211114890608736) (lf 12819112095)) (node (lf 2751766533) (lf 8560226109437932765320) (lf 3506487) (lf 2751766533)))) (node (node (node (lf 10872832132) (lf 96218610196643) (lf 5704933395) (lf 3244363)) (node (lf 10134659219) (lf 4362477609) (lf 12987084341976450596896) (lf 85772107743256)) (node (lf 119307280490633) (lf 105016045559963) (lf 1712305) (lf 119307280490633)) (node (lf 53330676293649) (lf 70922862469153) (lf 3260687) (lf 53330676293649))) (node (node (lf 13221666949) (lf 10920688686960707141640) (lf 990909030104334484) (lf 3473751)) (node (lf 29139004465157) (lf 3959873587) (lf 195720049868868) (lf 1474612)) (node (lf 12550660251) (lf 4094074909) (lf 15168323762) (lf 12550660251)) (node (lf 7084274890716363292816) (lf 5167980613) (lf 3490079) (lf 7084274890716363292816))) (node (node (lf 110512261111941) (lf 3959808043) (lf 1810587) (lf 3506533)) (node (lf 117108525670533) (lf 11363464594523139899412) (lf 1071984270166999206) (lf 2080894)) (node (lf 8117288054694580748428) (lf 69823350956079) (lf 69827243663455) (lf 8117288054694580748428)) (node (lf 8338730055520019054755) (lf 44535120437257) (lf 3522861) (lf 8338730055520019054755))) (node (node (lf 1433745) (lf 4228243495) (lf 15101304989) (lf 3391859)) (node (lf 100615985504407) (lf 11437512780695877238806) (lf 1957999) (lf 100615985504407)) (node (lf 12819095703) (lf 105015911309487) (lf 3252619) (lf 12819095703)) (node (lf 3557072901) (lf 22146793548) (lf 3440955) (lf 3557072901)))) (node (node (node (lf 2483101701) (lf 127005338443943) (lf 1728659) (lf 3457357)) (node (lf 7748434236364146507923) (lf 106114751783081) (lf 1013431976714764448) (lf 109961363914776)) (node (lf 972865490711134344) (lf 846779546229620890) (lf 974931) (lf 972865490711134344)) (node (lf 106113677910169) (lf 96718788228421268288176160) (lf 3277079) (lf 106113677910169))) (node (node (lf 22541129293829) (lf 10920940892388331913224) (lf 1540295949250248726) (lf 3277149)) (node (lf 86321931657363) (lf 3959840787) (lf 195720049623076) (lf 123157785346106)) (node (lf 18143888236557) (lf 12685107357) (lf 974951) (lf 18143888236557)) (node (lf 2885984291) (lf 46734412128261) (lf 3227943) (lf 2885984291))) (node (node (lf 110512261243017) (lf 11678343330) (lf 122060556353690) (lf 3457383)) (node (lf 7822122132367603810436) (lf 11363464594523139899412) (lf 1908841) (lf 7822122132367603810436)) (node (lf 2214846491) (lf 69823216705583) (lf 115457138711704186097745982) (lf 2214846491)) (node (lf 2751766563) (lf 114912455614661) (lf 3424565) (lf 2751766563))) (node (node (lf 2214731785) (lf 11879702699) (lf 6510338079) (lf 3449251)) (node (lf 10330320810210796666888) (lf 855784546461073558) (lf 1648378493627318318) (lf 10330320810210796666888)) (node (lf 18144022470681) (lf 140200551866527) (lf 3424517) (lf 18144022470681)) (node (lf 98967120789636) (lf 12249052440094493409292) (lf 3350935) (lf 98967120789636)))) (node (node (node (lf 78582687194285503361908741) (lf 127005875364007) (lf 1531274456545771540) (lf 3391829)) (node (lf 46731190509587) (lf 12953460905) (lf 843875) (lf 98966515908636)) (node (lf 32437673631771) (lf 4362575931) (lf 1007667) (lf 32437673631771)) (node (lf 106113677893785) (lf 106115691421857) (lf 3490073) (lf 106113677893785))) (node (node (lf 22541666230281) (lf 97318121824393) (lf 119311307448473) (lf 3440993)) (node (lf 117108525670547) (lf 12148170899) (lf 108203214782563847118798918) (lf 116561118134336)) (node (lf 51129505521685) (lf 864795044787683484) (lf 8523833403) (lf 51129505521685)) (node (lf 87650737709102135901454371) (lf 14228693124) (lf 3408169) (lf 87650737709102135901454371))) (node (node (lf 1946296333) (lf 1351112876378849292) (lf 53332555702301) (lf 3539307)) (node (lf 30238650343447) (lf 103915996881045) (lf 7047028777) (lf 30238650343447)) (node (lf 6375596055) (lf 106115691405487) (lf 17114710206) (lf 6375596055)) (node (lf 2751766533) (lf 119311039013063) (lf 3359031) (lf 2751766533))) (node (node (lf 10805715081) (lf 12819226795) (lf 140202833862815) (lf 3359103)) (node (lf 1261025489527668744) (lf 104465886920854) (lf 17114718383) (lf 1261025489527668744)) (node (lf 18143888220177) (lf 9371810785588751483038) (lf 3522821) (lf 18143888220177)) (node (lf 30239724216359) (lf 53331750363153) (lf 3506497) (lf 30239724216359))))) (node (node (node (node (lf 1204357) (lf 10846928735012546469922) (lf 123159329702032) (lf 3375433)) (node (lf 1812111379) (lf 3288719401) (lf 70925010313249) (lf 3506559)) (node (lf 119307817394327) (lf 94905178124558541550665770) (lf 1958065) (lf 119307817394327)) (node (lf 53330676293661) (lf 35738356162593) (lf 3162383) (lf 53330676293661))) (node (node (lf 11074117765) (lf 57727112241189) (lf 990910679573217476) (lf 3359063)) (node (lf 29138736029701) (lf 3959857203) (lf 15504007331) (lf 1376296)) (node (lf 10671595675) (lf 4362575925) (lf 1859795) (lf 10671595675)) (node (lf 123705863905425) (lf 106115624206496) (lf 3440925) (lf 123705863905425))) (node (node (lf 92918464454789) (lf 1044931881915957384) (lf 123159866572952) (lf 3391845)) (node (lf 99516071190661) (lf 12550824083) (lf 131407143526567) (lf 1736788)) (node (lf 103914654638229) (lf 69823350956091) (lf 70927023824959) (lf 103914654638229)) (node (lf 12013854883) (lf 1884359) (lf 3391789) (lf 12013854883))) (node (node (lf 253969) (lf 4228259887) (lf 1810645) (lf 3342703)) (node (lf 10256632915856673923090) (lf 1499191) (lf 7449960547) (lf 10256632915856673923090)) (node (lf 14966595743) (lf 140200686117047) (lf 3162371) (lf 14966595743)) (node (lf 3557072901) (lf 8560262138234951729288) (lf 3522871) (lf 3557072901)))) (node (node (node (lf 1089541) (lf 100616656707747) (lf 679955) (lf 3260747)) (node (lf 10403094675) (lf 3288670225) (lf 12987084341976316379168) (lf 98966247473176)) (node (lf 720660063086346376) (lf 855787295844221098) (lf 130857454665904) (lf 720660063086346376)) (node (lf 88521357631641) (lf 11806208975238779502624) (lf 3293455) (lf 88521357631641))) (node (node (lf 13221798021) (lf 10920940892388331929636) (lf 990910679573102740) (lf 3490135)) (node (lf 46731190509573) (lf 3691405347) (lf 195720049868836) (lf 102266795671606)) (node (lf 837756402579759250) (lf 106115557187765) (lf 8523800679) (lf 837756402579759250)) (node (lf 8264866511433774596240) (lf 5704851525) (lf 3522847) (lf 8264866511433774596240))) (node (node (lf 92919001391241) (lf 3959775267) (lf 1827027) (lf 3539301)) (node (lf 117110136348821) (lf 1387141674136125476) (lf 1044962122311188646) (lf 117110136348821)) (node (lf 8117414157133615939732) (lf 69823350956063) (lf 115457138711704186634747998) (lf 8117414157133615939732)) (node (lf 1351717) (lf 57729259970569) (lf 3359023) (lf 1351717))) (node (node (lf 1433759) (lf 7449468967) (lf 14832803997) (lf 3424627)) (node (lf 86871620378770) (lf 105015642841239) (lf 69826438324327) (lf 86871620378770)) (node (lf 14966579351) (lf 105015911309471) (lf 3285391) (lf 14966579351)) (node (lf 99517145063587) (lf 5436448837) (lf 3473723) (lf 99517145063587)))) (node (node (node (lf 4630585349) (lf 127005875314855) (lf 1744981) (lf 3178833)) (node (lf 1220629) (lf 11879702697) (lf 1013431976714698912) (lf 116558433779736)) (node (lf 972865490711117960) (lf 855786745484361882) (lf 974899) (lf 972865490711117960)) (node (lf 123705863954585) (lf 11806492703664705503264) (lf 3375385) (lf 123705863954585))) (node (node (lf 40133315338245) (lf 97318121824421) (lf 1540295950055555094) (lf 3318163)) (node (lf 99516071190675) (lf 12282405043) (lf 1892455) (lf 1523770)) (node (lf 51129505521691) (lf 12953559221) (lf 7986798647) (lf 51129505521691)) (node (lf 6644080675) (lf 5704818693) (lf 3260711) (lf 6644080675))) (node (node (lf 900803498022609028) (lf 12483649698) (lf 1810525) (lf 3506535)) (node (lf 7822230220957683957892) (lf 1387141674136010772) (lf 7047274569) (lf 7822230220957683957892)) (node (lf 2080595991) (lf 69823216705567) (lf 115457138711701987074490430) (lf 2080595991)) (node (lf 3557072931) (lf 119310502125765) (lf 3473717) (lf 3557072931))) (node (node (lf 3288473609) (lf 11879702695) (lf 69825498701855) (lf 3187075)) (node (lf 1261025489527685140) (lf 104465887019174) (lf 1648386740300103726) (lf 1261025489527685140)) (node (lf 35736342749213) (lf 140200551833775) (lf 3449251) (lf 35736342749213)) (node (lf 1368103) (lf 1712209) (lf 3375425) (lf 1368103)))) (node (node (node (lf 10000343173) (lf 819750800968704162) (lf 1531270608053633044) (lf 3424597)) (node (lf 46732801122323) (lf 11879653521) (lf 876643) (lf 100066027552796)) (node (lf 32437539397651) (lf 35738222026781) (lf 811091) (lf 32437539397651)) (node (lf 123705863938201) (lf 869299194305052832) (lf 3522841) (lf 123705863938201))) (node (node (lf 40134926082057) (lf 97318121808009) (lf 123709622395033) (lf 3490145)) (node (lf 117110136283283) (lf 12550856883) (lf 108203214782563847118798886) (lf 123158187999296)) (node (lf 51129237020685) (lf 1564735) (lf 8255266875) (lf 51129237020685)) (node (lf 11208532131) (lf 1630279) (lf 3424553) (lf 11208532131))) (node (node (lf 1946263557) (lf 1351112876781502476) (lf 51132995575837) (lf 3211631)) (node (lf 2080579607) (lf 103366241173668) (lf 15638257865) (lf 2080579607)) (node (lf 86441664369572614550798358) (lf 106115691405471) (lf 17114579134) (lf 86441664369572614550798358)) (node (lf 335909) (lf 114912455614601) (lf 3408183) (lf 335909))) (node (node (lf 14026940553) (lf 12819226791) (lf 17114587295) (lf 3383707)) (node (lf 88520954929301) (lf 855784546461073558) (lf 140203773452463) (lf 88520954929301)) (node (lf 35736342732825) (lf 9371806279240076607646) (lf 3547567) (lf 35736342732825)) (node (lf 56628003282983) (lf 1513254010118275088) (lf 3522881) (lf 56628003282983))))) (node (node (node (node (lf 1335429) (lf 10847144907794660253730) (lf 1728595) (lf 3490121)) (node (lf 3422724115) (lf 4362477615) (lf 12986944728738600452128) (lf 3539327)) (node (lf 119307280507017) (lf 94905178124558541550665754) (lf 16040927409) (lf 119307280507017)) (node (lf 35736342700049) (lf 70922862583857) (lf 3211535) (lf 35736342700049))) (node (node (lf 13221601413) (lf 57727649128487) (lf 990910679573217428) (lf 3408215)) (node (lf 46730922074117) (lf 3557187619) (lf 15436898466) (lf 105565196386356)) (node (lf 102814874558611) (lf 35738221977629) (lf 1859763) (lf 102814874558611)) (node (lf 123708011454617) (lf 106115489988768) (lf 3490077) (lf 123708011454617))) (node (node (lf 92919001325701) (lf 1044931881915941000) (lf 1827037) (lf 3424613)) (node (lf 117108257235077) (lf 6863008549520194945170) (lf 131407143297191) (lf 1835104)) (node (lf 103914386137229) (lf 35738356211743) (lf 70927023726687) (lf 103914386137229)) (node (lf 15235080355) (lf 1646665) (lf 3440941) (lf 15235080355))) (node (node (lf 148437157003280) (lf 7449485359) (lf 1810589) (lf 3482023)) (node (lf 87421443301523) (lf 11437512784544503578662) (lf 7449960491) (lf 87421443301523)) (node (lf 10671579287) (lf 140200686117039) (lf 3195139) (lf 10671579287)) (node (lf 434213) (lf 8560262142083443769480) (lf 3359035) (lf 434213)))) (node (node (node (lf 872488965) (lf 127004935774371) (lf 1745107) (lf 3342667)) (node (lf 12013707411) (lf 4362477585) (lf 123709622460577) (lf 102264782405656)) (node (lf 972865490711134356) (lf 855787295844221082) (lf 1007735) (lf 972865490711134356)) (node (lf 106113677910173) (lf 11806492703664705601584) (lf 3326223) (lf 106113677910173))) (node (node (lf 1122313) (lf 89464347790445215167578120) (lf 1540295950055653446) (lf 3539287)) (node (lf 46732801187861) (lf 3691405331) (lf 1603338648525766692) (lf 126456051843126)) (node (lf 1286173) (lf 12953559227) (lf 1040503) (lf 1286173)) (node (lf 8265006124671624773776) (lf 4899512325) (lf 3359011) (lf 8265006124671624773776))) (node (node (lf 110511187435657) (lf 7181131819) (lf 1826971) (lf 3359079)) (node (lf 117110136283269) (lf 1387141674136125460) (lf 1071984270166769830) (lf 117110136283269)) (node (lf 8117414157133615939724) (lf 34638576148527) (lf 115457138711704186634747966) (lf 8117414157133615939724)) (node (lf 2751766563) (lf 12101532530700077023300) (lf 3375413) (lf 2751766563))) (node (node (lf 11678236816) (lf 7449600047) (lf 1826911) (lf 3539315)) (node (lf 100066162565266) (lf 100617327796375) (lf 69826438324271) (lf 100066162565266)) (node (lf 14966841503) (lf 140200551866551) (lf 3326211) (lf 14966841503)) (node (lf 99517145063557) (lf 6241787981) (lf 3522875) (lf 99517145063557)))) (node (node (node (lf 2483200005) (lf 100617059360931) (lf 46734814781461) (lf 3211601)) (node (lf 15944596496403) (lf 12953460911) (lf 1013430876934635680) (lf 123155503644696)) (node (lf 1269787) (lf 1548349) (lf 1007715) (lf 1269787)) (node (lf 123708011454623) (lf 11806492703664571285536) (lf 3408153) (lf 123708011454623))) (node (node (lf 22541666164741) (lf 92919941079177) (lf 123709622493385) (lf 3375457)) (node (lf 117108257235091) (lf 12550840499) (lf 57731273252903) (lf 139650460008506)) (node (lf 15944730714125) (lf 12953559197) (lf 974903) (lf 15944730714125)) (node (lf 2886000675) (lf 117111478853765) (lf 3309863) (lf 2886000675))) (node (node (lf 900812294652502148) (lf 3288686605) (lf 53332555767885) (lf 3539303)) (node (lf 1237015) (lf 103915996995749) (lf 7047274537) (lf 1237015)) (node (lf 4228112411) (lf 96114251522628260181950494) (lf 115457101795695841518534718) (lf 4228112411)) (node (lf 3557072931) (lf 128106595147973) (lf 3506485) (lf 3557072931))) (node (node (lf 5435957257) (lf 12819243183) (lf 8523603999) (lf 3219847)) (node (lf 1261021641035644936) (lf 104465887019158) (lf 17114718439) (lf 1261021641035644936)) (node (lf 35736342749209) (lf 140200551833759) (lf 3482023) (lf 35736342749209)) (node (lf 30239321546787) (lf 53331750395977) (lf 3408193) (lf 30239321546787)))) (node (node (node (lf 11074084997) (lf 1035923583082487970) (lf 12544200348022960848916) (lf 3473749)) (node (lf 15944596496389) (lf 12953460881) (lf 811043) (lf 102265050841116)) (node (lf 10404224882845128286226) (lf 4094124085) (lf 811059) (lf 10404224882845128286226)) (node (lf 106113677893777) (lf 106115624304816) (lf 3195163) (lf 106113677893777))) (node (node (lf 9740061028098951421956) (lf 792726454291169416) (lf 123159866671304) (lf 3514795)) (node (lf 86321931657349) (lf 12282388643) (lf 108203214755541699262988326) (lf 126456722931776)) (node (lf 85835946946058649289785356) (lf 35738356244535) (lf 1810621) (lf 85835946946058649289785356)) (node (lf 11476967587) (lf 6912811079) (lf 3457321) (lf 11476967587))) (node (node (lf 5167620109) (lf 1433647) (lf 1567305453124812828) (lf 3244399)) (node (lf 3691192343) (lf 103366241173652) (lf 15638257833) (lf 3691192343)) (node (lf 10805829787) (lf 140200686117051) (lf 140203706269886) (lf 10805829787)) (node (lf 29139809902597) (lf 119310502125705) (lf 3424567) (lf 29139809902597))) (node (node (lf 11879587985) (lf 16040583343) (lf 139653010940062) (lf 3408255)) (node (lf 84122774184073) (lf 1531963) (lf 139654017630382) (lf 84122774184073)) (node (lf 53328528777241) (lf 1581121) (lf 3383707) (lf 53328528777241)) (node (lf 56628540153895) (lf 15101206729) (lf 3547567) (lf 56628540153895))))))
set_option maxRecDepth 524288 in
private def p2202838 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x173a3b5c0c708511d8602483b707c91d2614f829700dd1d1e200806e8d9f0a9418c82cc8d77126c256468d878a13841e14555881210c21e7c3d100ee0f3a2a9c5550a1e154a310c53b0609187628a851b0aa1174e37982cc8b4f0784355436d8ce61872091c53106a20ba2019c12306da0c3a000c03300021a922d2c27d048900c628e84b0800300c400086988af318241f545758af2169a105c37106e601ba05cc333061d01ce1ad876a806b11c42a84001800201cc01a807100220054007802f001a02e436786c301ae1a8c16487470e461aec09f85a50aea18743108113022202d410581950ba5082e36c800b00de082c3a44621887a174e21084590d8d02e601a86c3001a00bc00a8011002601c401a80b9025e174c06b86208d1711b4324c3330a81188635584e30ec21d0c3ad86210af2175c19282d48ba7035c32440b9800201cc0098011001e1a8c355832b0d561a8c09f85a50aea174c16a4001800200cc35240018d1a00c400680010f0202e434547838a4a109a05cc72306720b7c16e80b90db11e06006868d00021a8c367c72306721b3a3a9c25d0ea618723bfc46d0efb0cdc2a0477787fe10f424b40018d1a035c01a80310026004400a802f001a00043bb477b86ce0da40374779848a06f412347778c921a62369c35905ed192636186a30d821aac0cd8113021a1d0c059875b001618842bc85d705a20a8c15286b10d6a0d643b2411f842201ba000c03500021b0a032c7170839000601886990026005436984d309c21b24355849b095e19242bb85d50d1a00c403280130022000416a82d106320a8c2cf811e8da71a3406b8071005e0034369843b0ec21a8a369c68d01ae01d403980710026004400a802f001a1b4c35186ab0d8a1d8421e875b0d8e18842b085790d96175c16a82d106320a8415186b50d621db61b782f68ec3044408980b3031a002c037820b0e7b0a5412247038e2e0b4a369c6ab064a1aa2346c0330d1a1a922d1c6790b451aa61cb86a78e9e0b52346c0310d1a1a6234bc491092e05940d5469586ee0bda349c4f70ab5167e2cf80e48d1b1b4c3464691867e0e32347c6ff097d1a3601a868d09c61b0a346c0350d860034017800f002a004403980d7022e1a3434783290d561d1c39186d9016a04443b080928d1f0034017800f002a1a3403a801304861aac194872305c202d4005820f0e7a1b22346c00d005e003c00a801100e200c401a80730d4e1b4c34886930d1a1c8c271868f0d2a0cd4393468f8e0601bc19a829b0d1e1a5c0cb83a68d1f1aa43b6832306ba1a3a381c293048a09f43814775874e058c1cf4773841a0afc17c477185460b423b7c6f3095d1db63548317073d1dae1ae806e8ed31924333861e8ecf08441b082fa8ecb083415f82f28ec709dc3acc16300dd1d2e14a806e8d7315dc2ea46a98e961d622d4c57d0b51172633385c88d4f00d400686a70d721b4c3548723066a1b3a39bc29300dd1aee18b86ce8d4f035c03a80730026004400a800f005e003435d86d30d4e0a6c27186be8c8b19e432246d380ea004c008800f06561cdc16a46bf848e09140de81f28d77138c35d46bd83da0b7235dc72305921af435d86bf03da0cd436946bf8536091a35ec723022e1afc0f686d90da602d418b8111012610f4203841d0c3a15d42d2814308b20cd435e46bf8e46090c12382e105ba02d418b800b041e0a6c39e86be8ec310f4203841d0d8e1d2e30e84590e951d7e20784268ebb0eec1f2475b881210723acc4590841167e2c886770b3d171633c85c48eaf0cd416f4755857602d416f47538ce6171a35dc6a70e721aea3a8c5d50aee1924258474b8aea16940a142cb864e1d2c165874f8dba17da3a6c43b016e04423a5c32707191d2627182428e0f1c1c2d147478d561ce4362474587fe0f9a3a1c43b0d891d061ff84968e7f1044049473d89361cee12e84b10b8e191e33986468e73032421d81108e6f174c2ba85c704b916d633085b48e6b1c741c946fd867e1bf2399c7290c6d15fe21886250afe165407a45db85d203d42ed867d0b291cc603383eb0b0e19dc304472f85ea0be40b580ec8e5b11b42a0463d8c7e18f238ec71d0cf517962be85e48e5711640c284888e5319f433d472785ba0b7c05e86d88e4b0ad417b472385760ae400545df8ce6177a390c4310e3f1a04314c6730c511c7633e85f48bb315f42ec471b8a0612522e8c5d10e3319e42cb47178e12175a38ac0b70822109a389c1a500dd19a633485228b1f0a6c0c983a48087019c02185850cea16022b8c0670ae2163a388c1e705991ba6374841a8e1f0a7402682448e1b0784166470b83120e42384c5790c411c1e33c85f68e0b100c24a4703866a0e7a380c535093607740ff84ad097a1bfe321864f8cfa193a37ec535051607fc1c682e70df717d437cc67d0bb51bde002800903e107060e084a68deb19cc2fc456b8006019c2b386770b0d15a6001856b0ad11bce2ea86f18cce1922377c2a3059d1bb61c685fd8afa17f2375c36506de0cea374c5f70dcf19e430d46e580d201ac1bc46e387621b8600183eb0ad219c430546df8aea174a36ec6790ba11b6e0d0819100dd1b660f681ef00151b5e26f821504891b560df82528da70b7416f81ef016a002a368c0e308e60d1c218852105d11b3e16e82df016a0314366c1ed0015) (ReplayFast.packedGroup 6 0x136c3d087690965006613c88688027029400980fb0b2e1b7437382d100321e7200ac1eb05a1004e009801510c1049e1628127061d21a60e182528e970a743a5470b8ac21c2a433c0390ad5219619383490ccd218e01480d28da70af4369481d83c2207428f851d10c30194168481d83c22072404c5131011217e1ff83e890bb1094213802b0771071629384c909a213840e2821c90b71fac17a82f704361e1242cc2bf0582002a157c0dd01b215aa156c2ad055e159a42bc1dd0f612156290842e90a714bc238854c90a30ad4170484f8fd60e82426c36d0c8e12cc25581cd0a3a0b8c04a841c9097102c20e4849893a203a0a9c34302a60e42423c2b1093e16aa0a9c153060d211613383ea908713b425d48418c16127c2b4483f822e0532144c28906960e3a41ec4dd1077129410c84ca907313bc2a7483786ca0bda0e9c49f03a5208e1d38823074120d615a836505e905ee01d817b01f520ce1ff849490630a9433a41d383a612b2417c569102520b601d818701f520ae18e8829830a0e422b6c3f10ad918d61a2860c8c670ad416f43ed87de0fb4210460f8c1e000c158863487e3106c1f8841c8adb15b4319845e904f02a43ea48258b5a1a0240cc0a906322062411c3630e91208623c86c6903f0ce42a0481d895e193432585d90e120b44290879c90331f541a28818903716fc11948198e9e0e4240bc1d90d51204e1a5834d0ae51e7e051845910261e7a40ac64d095d204e2cb86e70f41204629d83450069203e0ee84ac901b022c07646a1831205f435046f58dea08b2405c6450959202605184590835201e29d8034900b0ad416e46bb89ae1aea401c09d01621b823fec3ad095d18260c581d103be182201ac52f006918062b986010781120e06f84090b9e175c312859b0e12120a2f9c49b097d120e2f9848308351e9626d83ad0f491bf6012815082d305a40b784528d6711d439844a3849a128c0dd428d851a1a7e02d825c8cfb0eb426d84b28cf3009400546778bee1b74386467581520b3a339c6b30c391836145860c8a1f11bc2ae434f869e143a338c24b0ad519be194831b0d3d19b60ee82328cd714c4173450f855607ec12582e70a1e0c12333c2a30c5a0b3c32dc6dd0bb90c5615e836f06290b0e16282c30015196602784010105194e15382a90ad1011602280828c7f127432e4635893e1972318c529085518b615182e88c270a8c173461185561bf22f9c5370ff9000e2f980028b7317cc2dc40678c6a019a2d9c6710b65180633886008af319dc2bc45678cee159a2ffc6770c6115ee33a857a82bb17fc0ae401b8bfe006a2e0c5ff0b81172e2ff85ca8b5b19cc2d6456f8ce615ba2d5c6790b55163633c858c8bd319e42f445858c7e1612303c63f0c59173631f86068b13199c2c445af8cce194a138c67d04e106ee33e81ba8a4719bc29145ad8cda148a2d5c66b0a4513a632d84e88b1b196427443f38c220fca2c4c61307e509c62e68270837716bc0dd415d8b5a05722c2c5ab02b9019e2c680668af7161403345738b12019a00dc57b003515be2b9801a800715bc00146d18a6e1b4237ec31b0df91c0626b87008ff30ddc3fc47df89c61f7a3e7c40f0f9d1d8621d876082470aac0914801893612f23ffc36507491ff620480df0861162e2c580668acf159c00145ef8bfe17ba2f3c67d0bcd1d8e03f87628ff7147c256466988f2157232ec67d0cd1182604e856a87d70fac27986090cee1972011c04d0fca045401180628ff311ec2ae47f7888e157235cc6b9059d19860e2852a882f105c20c458b8cc2162a3fac2a30f291ade225830e8d671acc23886b68fe7137427b850c882f147420b84ae8fe3093c18247ef8812106a3f6c2f705ea03ac08f40d5805203523f5c36306c201ba3f4c2990e6d1f9e1ba837700dd1f9602680828fc7102421947e189ee15623efc29d00a209122b2c6750aca000a3eec0530489160e338858282131294295405580f6007408480548fb70b3c38b841a8c1f183c1f546fb8df60e423ecc0a90fb11ec624d84d70f261ec425647d981f61f5e2e882ce8fab0a9418c82ce8fa70a9419f87be8fa311b421347cf88ca114a3acc2f905ee09f43ac42f385e608dc17047cd88120eb420e87cb8ed212aa250c4a109461b823e4c33f05560e3437d87be8f8f146420d47c583c21dc23e1c1f505f11ebe1d687ae8d73148420d45bf8d7216fa3e0c20d0e5d1efe06f853705d116761df84be8b3319cc2cc457d8afa16722c3c58700cd1ef62e880fa8f7717e42ef87948aef15dc2df45db82fa028c2ed47b9842a0bd23dbc6f5046516f633985bc8f3f028c3cf47b584660e5437ac6f50b791c6618e87188c17182c1f5471982fa0e4230dc7190c351ece25987b18c8a16ea3d7c49b0955120e24180f48f5b07d411647ab831203d23d4c0af0f4f11643d047a5895e147420e47a3875a1d6a3d0c3ad08411e7e0bf803d01f51e76054841c8207040c11f479b841a0bd2306c31b071d15b61f5856d0c19166e31f859a8f330c7c152870c8f2f0ad417c4713832a1c4a3cac53503fe0b9a3c9c4d703fe08b23c4c4650f111e4605482d48c4b19f4312478f857a0d6418745f183460a641d2435780ce0d5c2c586610be11e360b2878b80fe01ba3c4c40f08551e1e19a85408f0b03ac0374781881e109233dc67b0cfa)) (q (ReplayFast.packedGroup 6 0x25c6269896f89ee133a4b6c21511ca2162213c42707aa10aa4b5c36f057a0bf24b4c3a90f1108ce11989678a661b22119c9590466137c27b8693114e1d2c29b86b1042a0dd42678747078525961b28692846714bc36582330a6e1ac41b2853312c71a4c364496188ca15023b6c2bd0ed91cb610c872e85a3118424842338a2a0b2435285a704661b044ac872d0d8a02a416885d50de214444a8c4ad09ae1b2427b84790ab11cb6288851508d21cb416685d50de212b425884db07521b0c21b8780846708cc4ac82c90a26145435286c10d8e1b140c480a90b4e0b442eb85d50dbe166c38485770bf21eac33180d708aa25744af828b12a20e34364833d09ae1eb63d682fa92a30624145895092bf0c5c2a0495d8a6e1ac24adc3b70859218615e852a84671a9443086c10d8600f426d872d0465218635289590592145436086c7031214cc29b86c90d62169c349872d067a0dd416687470dbe0a0c43049598a5e1b2a4abc4fb00dd25560fa833d05f5254e0de821c92a30e3419e8692846707641458232929f13dc26546af8a661aba1e6c3cd09592536232894b881e2172357c5370d5d1eae05487aa929300841dc49478e2e25022dfc4250056109a040c07d01020912119c5150b7e08ca4a2c6c5128711b435143ef89120fbc245493b868a24ea396c317064e1cb43514941875a1e7249dc319072121de23888768c070ce449d40038006180a438c0df10e124fe1df842e927b0ea4259492d8bfa24b21adc35b061d0e760cd839c922f245c16a48ab9156082249dc0c10c6524e6208800a8ba3127c0dd40f781ee17443e2493781ae10d249ac0e905f124ce0ec82d490530c9c414493186620b7a497c0410b0615ca496c33d071d2466155891890c70cd440288630c6524ae32287ae92530784118468f89360efc34787ae8cd70a8c1a4866a924f05f43e449258516076412c46f383c21aec37986ce924707842e986ba924323c447f806e923f1d3c377426784320bd2117c26d04ce08ba2c0c5d101e915962b28580923b02a434c491b814205f4354491986a219aa48bc0ab0ca524562e882d48cc702a420d414f8252053a13dc0670cc5077e47882f5039609ec1bd41d183be07442b449138b7a2182336c4db0cd9244637886ba921f116405784090fb5243609484529217013408648798a5e21e2390c52f0e4122b626f88ac90f311c443c45cd8a661732479c52f11e521ee29b887a90cb14c4432487f8a6621fa447c327111d21ae004886a911b0ddc44644a38562128a3d7c4d50f5d20462b08810913b00ec01b889c8a47179429145bf8b7e0b32448c49b08120efc1d684bf112210722e6c3bf0812126c26a83ad095e190c32586250b9a1c2421983d1083a035c01780950221242612382750441241e06281ef05c1241632184ae8fa3030c3e849038baa1bc436a486981be21a237dc6fb0c2524061d781eb095d1f5e3eb80f48dab126c26a84ac86b70d6c36a831290ff1894327887f0865032e065800a91ff0af4108836b05e923f6252800a831f0cdc0c748fb81461e9a47cc4a5041e132a2d0c2870b4117ce26a85f28f8300243e048f787f6122a2cec4d50936167247ac3ab075e1b82479c471119e146421748f185f205ac17a44ff89fe1432477c021047d23b6303864a91d7104436c852905c123a61dc842891cf12bc04a81cd05c12396120801f04891f0615f87c08f370afc3cd48cb842a0be2048c0911195238e296834b09e2153a39bc18508b21cda35ec2b90d79238615b8331061d237e22a854091bb13ac26748db884e02f400548d98c6e18942aa48d786b20e7a46ac36709f6156a39bc7370911234e37387ee91a30cc416e438580a6091a130c051048d06ce0c58385060a06cc130856a919f158401a45a18b16168439881210a7a0c1a466c331066a1ad41a286c09197059c07648c9857e231e10c82f8918b043c00e8112918700841dd43df87be0f0a460c15f0f1522fe19183068827104c04684528e8310dc3a048bd883a14742554841893a210245dc29905261fac03788b981d60bea45bc0e90e9922d627e83670ab522ce075811291630ea425848af822a058408848ad842a091408a811102c21d2a455c5b30ae522a602983e6859f026416747f383c212ca3a3c7f30e8e229e27b855902de156a092c12508a522961fa850c91470a8c16648a18e3a1c2a44fc1fb03ee15aa44ec2ad0b0d226e29084328e67154439984889133025c2b44897818610b244ac18b072d224e0b680ee912316bc30f488f814205f43dec7bd05a91fee3fd82cc911b05942ae488b803a00a41214889804200b4121488784fe0dea39bc7370c71221615f821905f9195632a843490ef178c2ef86070d0221da390c2f505f20cf406b87210aa5220e29c873091031024217487f8a3a12ea43ec465084d1dae1db876a90f7037c3df852108611aee0f086ba90f3158438585f50c4a1ca443bc4310a3200d2401c4571005213e151870c8e6f1b9c20d419f816215aa0c7c19f109e1fac0c78737073d067e0cf8299074d21d6373862690e702a424187c4903b136c1d6881c90e302a4333486f8516215a3b4c76908312076054881c8c37186c07a486d8cba173a435c2b90f8121a60bf80f48cab181c32a48618bf20e323dbc7b7072d1f660bc8390858b06243ec40a5875a) (ReplayFast.packedGroup 6 0x5561a58731110613b4429412188e20b94078812f0d161ad429d834510220a9418c86870d0a17bc3038307086a02240aa859f024108ce02681990219040620a8561033e2434029823301ae03a40758101020a11c40a985550d4618a434088110d6a0af419983fb00de08441b5830d04a209cc005823f08ce1bf21fdc05309c61d2c32c87790cf2091a119c19f121a014c20a8561009e1aac36484710812054c351823305420b0415f82bd10b21ad400680bf0a760d1418c8811105621b4343867f08ae17bc2d5830701121282119c2f907f60834119411f823e0bea4b8c20d001521b62b0800b0d6a011c29d8345021a05c4399419f8d96067c360476989360eb43b484ae833f1b1c352819f10da180c36286a30192061439a863290db15840cf82b50c061a8c0c2847108121cd416f80950e6d067e360819f0d8d145643686ce833f1aac36586a50a2a25c43518743033d262635a88110e3a24ea4b8c3250ac225c24b7c459015e1ae42fb89728d731b7437386b88a2b1584192851513121ad429d8345054a204434385fd0bde24ec1838171022e1d0c097843f128a25bc061814c93131d0c4c3c33302a210fa28ac3250ac2261435a853b068a0a9428a498588e20c942b082bd0e1a25f619e89828e1b0a2c1c785f50bee1ca436e861d0e19070e0e1897c930704a405c427986d60bec13c830c924b0c9449241c385fa070c186469b86521a6a4c0c467029925fe192828b071d25f617e830d04f2087a496c2150f2e03a415a892c92ef09fc346497385160e5a4b2c331118e18ca47bc459015e1fba2a6c471042a00d42a6833d09d60bd4293868c8307060c47b47a582ea06042b941d183a21e923ecc34d0fb1245e238888090070aa407247a5922e0b323d0c3ad0c8a1b9c0f087a08c1318243ea41b383660e3a3d0c4af082e1e9424e849f1005105e1d686450dce105c3d0489582f21222027c04f056a225410a879712bb03a4080892d8db20b8244ac04f056a1b1c36086cb0ac222543518185125a1d0c2388459091218dc31287290aaa204406b86b50f2e08644638930925b013c36386c1112a1a8c0c286cb0d4a0ad448686c501920b7c39ac3170ac2233419886b505161cd4408490d882a10fa463c0b5018a002a44ac603009d20ae23888070e3e1552027c04f0d8220ac21d81078786085426f84cd0a4e0be4478810690571b2c3638561105620fe351882f88e2054a415c43f00a60424075818d118e0432104c1b904111d3e3a786ce8a2b204434385fd0bb217bc49d838f0faa1b3c04e80b103650fee082895c809f1aac36386c10d961a942b08471009e0fec2b083330d6a204434385fd12dd013e36386cb08e21aac36086a50ac2013c1fdc6a302a610ec0cfc19f0d8506d6415871d1021067e2388185064e158414581d9072e1aa42fa85f70bf602ac39486dd0c7a1c34245861d0ca60fec40941538d561b142048514809f013c08088c6809f1aac36086cb0d8e1584027846d02a21ad429d82a506320d1440886870bfa17bc49d830702e220fa0a8c46d00c30af4019847f081e2432027c6ab0d821a9436586c70ac21b14204804f0d6a14ec152831910221a1c33f85fd0bb217bc2d5828912761f541668153036a062c04e819e809f10fc36386c10d961a94192856108e21b1402786c508e21584145806101ae155431786250bfa22540434061857a25744b2806108ce0542027c3250516013c06b80e90aaa099c496862e809f0af44ae8965009e0432043c1d90516173c2fa870d05aa0e3c04382a7016220ba463c0b3017e2164463800a92e31a8c0c280af102f0a2c40b49698d6a0764367874f0c6925964b2803300dd259610d836b05f925760cc875892a30c9c16a48bb842a0ad425281ed03bd13f635e82df09fa0b7244bc4a512f91fe600f802d07c51cb6004872c8f5302f4067800a8d2b0f441e7803e8a2b02bc39b407980f2259a289c0eb0d29144610a88ba80f3257403c896512b113f6014800a8847068c0c9810500de086c17d426790b2099c00543e98346064c037407980f2257203fc4670d4501e64ac86c100fe01e2119c10d010302fc059800a80ff01fc36382330d32259c3fc84fd009a042203fc1e704661a644b3832500fe02040758107820e04263a586d68103259c10a82f90a4e13dc346407f92ce085411986990a22145446280eb09fa01fc02686c3078625c44a686c5075a12bc326864b0bb21c2416987a9012a25dc351407f84661a644b38215118a03ac27e80e90a2614542708053048a020403f83e9022a0ea404a810905a60194362410989c2085444b82ed076e108c084800a918b0be417d88c510b113f610a897b00de149c27e868c912f1e6c17a800b0a52222c1db8428890b11b444b40798d82256416486a50b4e144428a80790d8e0c9416685d50de2254203cc2c90d4a169c4b382330d32144c28a84f70d260c942ac833d06ea1f9c16685d50dbe111c22786f10bf225a4362890f12e61a8c36181990e8e0a0c03c838d071e052c24280950fb525a628889610dd612c4061896892fb0864266497b8fce1fb20d9c179036525e6027806e92ef066408a48c5808e23140888763005208fa4bac5e70c4125ce288897291bb07d41de88dc92e7136c3fe496f866618d435a468d89a21a3426540cb89be25ba05dc0bb0195))) (q (q (ReplayFast.packedGroup 6 0x2541fd42918ac2054424283490d8a1a8c22c818508e2102439587330c6e190428d86f90c4a17f439b86d1072a02b41488262890b02fc3584027804e0ee21e0c93d0f11054636386a50d8205441e043fb856e24c20a8c0bf02a10f0622b83c101820ce416f82b707f5115e2b086c08783115c360400380060f0222bc6ab017e1ac4228c2a3064a19dc4bf442f825226021fdc6b510221c74306426385ce0ba4070889e82bb0ed4257415186921ac205fc0330d95021e0f382d4809f0ad40ae828904c500ce3608033056a021c02780bf008e01340ae8151042a1e5c49080e91176002a0aec053008e032417081ed127223a20a8c087017e013401982b5009e054405a80e90eb2043a0a8c087017e00cc3638053009a011c15a86c902ba002c1068920817f00cc15a8087009e0a2413180bf042a0542131c0c905c2241c36640bf817e013c0438033078a0ad427182630eba07bc12340bf8d8e013c04380bf00650aa613186d9048d0a2605a80e90221098e3a5829d01d61d6445940bf8d9211c436180bf051202d415480d701d609e43a5826285531dcc0054289915e04443a580d701d209e4131c1f50db208fa05fc0c503de22bc088874b01ae0aa411f40338d8e1b0405f804f010e00cc2b086a308e206141448471042a231407480d70ac2098c31b848908aa0fec17a82670a5216fa1fdc48908aa085446280eb0212013407f806f0f0625da131c4710c4a1ca421885190a9905464788108817f013c0438033042a04bc46280d701d203ac05f86c5128a030c3e881510f0614a4346888705e902fe23882150ac2102421886290d02204435a82bd12421c84026819909d6045434680bf11f90556199808988ce1502019c6ab009e021c0448053006611441e285610d46061419383fb01d203ac13186b5068a204434385fd07260a0c271815484c723fc03784e304c50fee029877302221d340c6c0c7001505560c68779001500ce0438089009e00cc08cc0c308da1d7a019c6ab00a610bc36486c50936102401986b50a760a94412881080670af447f8333006601bc0cc83fa81130b9407886ab02aa04640444155809e1aac0aa804f090a0ea42b086c90d86126c26a83bf08e2079c072890482ab1aac36486c30d8a079c2e640898d921b0c35a80890d45046636486c30d46046406b815488a3158441f442f81d202cc088415d8d861b140ae86b4859f0a9428a42a983ea09e2072c625126e039213cc59d077e1952139c3910bea17dc39486dd0c3a0b32131c40107cd021e36380870d8107460ac8430810f021c36486a503a20ad413180c904e5098e23885610d8a180c351818508b2122431b872910221ad415a896506620b7425281bf0a56114418941d18d4a098c13c86a308e215843558327030a08cc2fb86dd03a21714193828b03b21c3434f881284f3054425f42638d4a098c13c86a284c71b14355856104c509e635286ab0ac225a435289850d55021e04386c683a3074415482ce810f021c360415387de1cc2043c087097e1a92043c0870ac2054c06480c30d4a12843554153857a1a9404385611262054422b86aa810f054c04380950ac21b1435a847110221a1c34285d90c7a1cac35180c10faa1aaa0a9c087012a158436284710812054c30187370d45054e23886a50ac21aac0a9842f0d45021e04386a50d560ad4139c60305be1a8c0c28734810f021c35286c504e61ad2043c2c90ac220bc362804f057a1a9419286a3066600cc238827901ae155431786250bfa1584119818b010d09e615e8111021e09e403d806e897f1ad42b088110d0e17f431a44a18d46061419386ab012a205a22bc6a3030a08cc2fb86450d761aaa0a8c33302a110be15e8561012a0c940ec82d50dbe17e44be897e83870af40e1428982a61a8a139c5610632204434385fd0bb224ec14487d90c121b3a131c185064e25ba128c5ad0bd508ce192897283cb1d3c49d404f809e1b2a0cfc4e30e961de20c6c0eb00a61d2c122824705e20bbc3fc84010fd9057640883bf0d0a181c48b404f809e1b1a090c74b047d03963948120809f1b0407282b5033e2574072819f009e15840c6874308e2180c351872b0c6e1ca4408815d0d6906363648561056a1b0c21f8471077e032416f82e10db21cfc08b86030d460cc446686b5100e14ec34386850bde181c42a88be82bb0cc431986bd118d039607286c082431894327842f0a3214742a88955097d040602380bf046604340c6806e81cb013c08086ab0d921d0c36183bf08e2039406b84350c521a0440886b50232261c3514119877e11c421a86290d020462072c6c5009e1b243a186c3077e0b9407881210d4602240aa86b481130c9c0c28471077e158429d834510220a9439986870d0a1a0c22d85fd0bde181c31e85af07260c1c21a842f0306046c044851d01c9055623883bf057a057434286830c0e16bc217851d077e0552072c0e50b22164c2bc858b09da098c260415d857a11c41df856105ca03c408c815d067a0d341a582fb03ea07942c9858b030618dc32785f283cb0efc072840d085e18ac2d785f282bb11c41df85610aa223cc28b862b0b5e055626a87c3097d04660c28471077e158421a862f0c4a18dc0c1848907de04641a681548233176419385510c3a154c29c84f10e62182c0ae811902720b4c0ea81e50ad1) (ReplayFast.packedGroup 6 0x8543ef83948057115c19c86a3014623341ff86a509c6122415a80f10a86105401582e103de012c3ef83c507760f8c017823d0a1a13fc275853f00da09fc08f81ab01ae20cc079846f0b2a1ca42ab404b842208d427f402b88ae0ce420a82b501e20b6c130802b0502034a015c02b00950a06034808b05ee1d640b7853f1065012e1ff84e300960f141f1401b80ba07a401c801b102909de30f86f10f5d0986271874b02120844120410989c61d2c130806e81ff085426f888b10b20be447880ff021109561cb85470975077e0ef892c827b0ad422b81df05c204f4361843d09ba0ffc1c9824909f20bd413b850c8493086c10c871303e2007c08a413d8d4a136c1d683c7056a077422b81df0662180c35183c30812092417a88f106f613e42688499095e192c38487cd0e7604f420c42498d4a136c1d682b503ba0b8410d82190e2607c400f810d01ae03ac037840308c21254237855511da12ca0efc8c705b6086425281de841f095414041cb918e129418b8095118e0b643d1820f0396092430c448d895622f428f851d09820c1a228c90911110aa6029843d078a0aa2153c04d0229081624d83bf08120b9432787290cba12342f988e3054e164c2da820481cb145c327845101c9128626a86c8891b1024172862501ca19743f184771005077e15a81de872710f4389810f022a03ac4bc413b82760dfc2a182b50d92085417c80e90db224b40a988bb118d077e0a981de82771a940ee828b0c061a8c19484db075a1024259864d0c9617f43848393083a04ec20c43b188ba0ec420c44218652060421044898a76121635a84758662115e230854088a3152c25d4421851e0e4a1f6c3ad09aa126c20483bf07da0b840e684af0ed2190c22e864f108615e21f6c095118e1e8c17181b10c32081439488e28553138c3a24289856a1b0c21e805309c60a241544397881224fa1cac2f511e21d2c037827f0a190b8e26a8890837f231c0df830c85bf1b6435242918936135c4074187830e161a124c24912e9054e15b88d080ef150c1bf841500ed04a638f861c814f029c148407780ee1b1a046c56d0f8d01de16f808d00ee0b8a090c8f1024101de19c86a3119a116405181890ac2114403b85fb0c7a06242b08153025101de2fc85fb0b3218f403b80fa82a7158423a859f0e6618e437387c6825312342fa85f70bf21ca4373859901f610841f68394811b054c1a2833d05be023422c86b50d4604a4470408d85c6054c1a28349067a0b7c35886b511c20234352828b072d023615a83fb011a13f21cbc8e1022e06242b0845707920ca41cb87070281115e47080a3079304a4351439587960f220a9c8df05c615840c483950d0a18f40a9439585c60b7c22b86410c7217f4373870b06361ad44678519072a106a20bc4db082d115e2b0818902a50f261fe86170c2a15e42bd853910710b7e16f86aa85c702c434c426b84d612f216fc1830d810a4601b80fa845f0a2c0ec86a70719053e233814e83ab17242f6418381621a6436386c50306116419281e70d8e15840c488190d6a1a8c05482d50dbe17e4385833d06921ac415e898283670ed43ce418381621a6436386c50ac202a40c483250d7218e40a9c471091104663b788a2816302c436540bf857602d417040b18d8e1b040d980b1019200d41fd822f017e054c08c86b1069215840c180530e72045406b8171072217d437c872905d2048c3394183836602c4064803507f602fc35883490306075208cc3170232032416f8529056e1f44337411982321a6a117c153006a02fc358822f0d560d240da84a10ad508be3518035016210ec0d9818388da030c19c81828367054c355418385c60b7c0f783b90c61054e1928153090a0d242b080b108e20f240718183030a20a437d85f50bf61894394863d119e23cc2a9848b0a720a420c1c4150d462514061875e82a702c4242832508761b0c0c1856106920f24071847102a5060e2428561069202c419283c901c211c415186a30186060c0d986b48307079c2a6827282a7061441486fb0bea17ec394863d119e154c0c1853904da054a0d9c8110a361a1c0f585fd0bb217bc0d940b18d8a1b0424280b1069200d42b583390662075635181b50d6902c635584850692115c01a83c901c2038c238834903aa1be43128729045e19ac48b85530972019626f86c8802b02c41da80650029167e23a8894836714ec18c893b03661b3a00ac0b10029164608580470b171c8c170403186da191c01884188ad71af446382e305be0aec36c454d82e210ba04ec09d1095146e367867b1021075619285cf0bea1bbc451838f0162075414782870ad508be23883490df21894394822f0cd6245c2a984b90d9110be199842e88a306141948390806b1b1c01a86c0852309b425c83f8806b114414880350a2a1aaa0dac5610369145606484bf88ca1d7a1fcc4f307d619941fc857089430cc435a44518d4a1584242834908a10f2643b862c845f1be431287290c26245c46e855283c707fc400415d923e0e420a8c1e302b901de03b848c806b1b1c36086a5017e12fc21d81510d461ac43618457030a0d2423884db094217d42fc85fb0df2189439485bd0c7a1b4447980350c3a154c0c1848b07de098c1e4888303c608ba260c139083112fe14886c689430a2c194838e85231b0414886a4872b)) (q (ReplayFast.packedGroup 6 0x1e42a1837f01621b140f08325006a1754378867c807f000435580790a860dfc34c80b1096a126c025803f0d620c94033804f00a6138c42f83a903ce1d44451404f80021aac36284b509360c94027406780f20dfc05883250d8a10f4027c6c309420eb40f38118807f000435580790a860dfc34c80b1009612d4154803f0d32012c11184b500021b1435586c309420eb42e683bf009e07ac0eb86050c321a5404e8564807f1a640258223093612d400086c50d5601e42a1837f016210f436184a1075a0efc02786050c32190c1e883cf013a2404257803f03ae1592027c3bf093601e4312864f04aa0efc03c80e50409012e34c80010d5601e42a1837f01621b1435281e1064a00d448885d4809314ec16740358d9e0b5435a8095015e1a8c0ce842e804f009c0a540338936148c3ca4001859200042a1837f00661a6436286b1019214c40244033859200042a1837f006a1a6436286a5009e10e44ac8032806b0ad416480010a860dfc11186990d8a032417083fb00961b2401a8959016211a438a842d0f0600b4124826711e20dec13f84d109960f5c1e140358a8610e44ac8034809703242a1837f0a5a01260588439097d00062a18959037e1aac02481510d9201dc22b83310d6a0ce4351831709121a642a1837f02621a940ef86b105560004147838b050e012c2f585df0246246407180670b6e04ca025c2ab0c420c1c126824f04ae047408d80670ae61cc42db856908ba012c05685dd0b46050a000c07708ae0cc435a837f0a861a6436486a503be1ac415584df06721a8c18b8489000217ac2f685e70bbe17242fa812312320e340fa8171026a092c06b83170d3209640e6824300a6164436181cb021d04d63d285b30267102410381b90b5900061558621060e092c126811d023600041c687a5026616cc2b4804b03d209742e485e080030aac310824d049617d42fc86f90246012c2d885b70ace019c056805d03d20ed4000856e82631b2403b845706621ad419c86a3062e122434c854306fe088c145813d0d620a2c09885eb0bce177c1b685f5024624641c6817503020384204889f015a0ed420e413183ba0aac1458621060e092c126824f023a046c09d851d03b606043d28131026a04cc398856907661d4c20f41db83ba0a2c1c685f50bee1be42d185c512320a3444f85930e6104ee15583070236077414581db071a060409d41db855607f42fa413d88ae0c5c09e4151896a01dc22b83310d6a122434c81510d620aac0ed82d084a3190c0fec4090cb9076e22b83310d6a0aac19c86a3062e122414587950c2217742f085e90aee1884183824b049a04743d2856903b61e4a0a8c4b500ee0ad40a886a5051212841df849b075a056c373864511ce1e8a0adc6510c4e12ec2a3888082a301dc22b84d705160cc435a815b109207f415882b302a107f626b884903ba126c24481fd0bd616f42d6822d081607e40a8415b88ae0a2c18b86430c9a056c37641fd88ae0cc435a83390d460c5c2448621060e0934127811d02a3126c26b81dd095e0544371415b88ae0cc435a828b03fa179c19c86a3062e12240ba81810936077409d82b10566056a0fec24b03fa13c4138415b83ba15cc2b483b500ba1cea09dc621060e092c126824f023a04cc2c385670e620ecc39d40498d5606fc02486b1027601dc22b83310d6a0aac19c86a3062e12240ad82e50bea10841c8838f02ea0a1c2b880670cca16dc12886870bca17bc02542518a9e13cc27384e50c42102412842e585561be42f38729123218842a7826d09ce012c27985b90cc9056e15586350bea17dc37c85e70e52168c0918919069e1884183854f0aa2056c0fb84e7023a13cc1f5865f0cca117402f85690ae202b40c08142827701dc22b83310d6a0aac2448699096a04ec168c6a505521b0c24d84090cba190c3d7413b85561eec31a40498d321aac0df859d0d6a01242b683290d9214ec34c82b505ca01dc09d82230512128416885510e3e0e5a168c3ad0a761a6423b82d10bea17dc2f386e70c8a1232168c38f0722108414387a50b0e16cc1f6413b8a761a6403b86a50c1a17d4394855108de04ec36183ff087a0b4209dc6a50c1a24ac2fb4049856a01dc2a1837f096a04ec36184dd087a0e4c3cb82f511e203a41bd827f1076231c005804905c200b442f43938432086c46383928b3b1aac23a8076837f0d1435a83490d561a640df86b083930724253404b855614ec02589188b27017422e80ad0285160e35286990ad61aaa2b6c6a30c061aaa00dc09f0035154e26a87688a9714cc2a541e38a6a078a131c53704c50ebe26d87a080370ebc00d422f864a08ba167c079059d041e21e81068a9b0c9440b42798a6609e22a5c4d50d1d14e6193891a8a3f01e433341b5868a06d20f1c4d703c5146e297891689fb0afc39644c18a6e21c218ec31d124d12f60f087b085c714cc171414f8666053a1cbc533072d12e621d876a895714cc2ce43e18346242a1cac0790c5908ae03c861284130cd435e40418b66160c32980410cba082411541bf857a0cf44668633037e0b72182c17d014603d2046c5390a32023216cc7170f45061e0be80a30c361e8a0bbc177030d0a061518674836f0eb426d803d051607743d9866c83571fd432d884e823f11ac32440f387c2230c1f3404b860a06dc103402b8056) (ReplayFast.packedGroup 6 0x1a8c2358497092205c4237822f071a1a9414184e30a1a13ac046855680b31b1401586ab064a04c402480ba80571b14015852f00ed00ae36280490a5e00aa024c6c500020124355813100b20c943c8405980020cf41a286b5057a260c35185d70b361b1418280d705ed01263628543119a115c4ac8076805f1b1401383c70002150c05c85610d8e2564204802f00561aac09880a9064a1e442e785d70baa1b7c312859b0e1217242fc86630f3a0fc422a83b501761a8c0538171071620cc237843101b2016435a88410091016612e8059029d029e3de80a701e902ee20480010f22175c384879d076a02a436f85f90b36009c1e3817d111e0c14053c38d01ba01d41178287008500ae01383ff00020dfc15a848908ae0c5c19883390d6a1a8c0be80a70d4a138c01540a78002028c0be840905160e342fa85f70bf21b9c423859907e20c1441680a701b20abc3078841049613bc2c6402f8d8a009c05c85610d8e10242a1895907fe000419e838307120e1c2a480bb0d5604c405487910f7a15fc2e785d70baa00bc06b86250e1215dc440879d077a0ea41f184d309c61eb435240bb868a1ad42b084750d8d02e600080f101760c5c05c40bb8d8a009c000854306fe02ec3558079030602a42408409025204c407287910d46173c2eb86df08d61ca438485f9011a0e442a8817108de20ca098c1e70d5504a601383c700020cf41a2834d06961ad415e812913061a8a094c17d0152079c2a687910a72223c2eb828f0e1206cc02140bb8d8a000407880bb02521a8c19c80b8825300040be80a3072217d42fb85f90dce166407d80f502521b1c40480768253035c373872901460ad42a1848908ae25642a7833108121d6c06c86b507e20ed4307884709de13b415786c90076232c35240bb800203c446680b988ae1102058c0df08e204a2042c03d027900e61a2813a804f000404286ab004e1b1c0c485611312009c36384710ac200040c480850d5600e419281e704e500e636183490d620cf400080f1010a1aac01386c70312158419281e7007202e4351402788ae000436180850d5604c435a814b0d8a11a429d834501621b0c35586b502961b14152831907860dfc19d81e70d9e173c37c85e70f7e0c1c358811702a21b2426f8215112e133c26680bb09f2149421586db004d05460f389030d9d052e2048947104d04c604286ab02621b1422b80010d860c5c19986a303ce05f4050888f05aa175c2ea859b0de203d406f86b1057a103c2958499079a12c2098c0010d8610244a083250c4617640f38790810b02c42a18959010a1b1c03b86c502620cc419c86b5036a1a8a098c4710ac2000409a86b10692037c094c8770f7e04a443d408581621b0c00080f108ea1ad41a2853b0262115c18b83390d4605f40a586b10556037c3e487bf050e0a3c2ef85e30bd6166c310830701f203d4126811b010a219a0a5c469056a052c47582e1085607bc1dc414b819e02f4435800a826b0ad4393413188ea1ad41a280b10d8600042a189590d8a115c19c86a30146061c3d180d701be188c37386b10bfa0ad446587190d92128424d83bf02b502c636180010d4a00f426d81310d8e06242b081350d560c940584135800204c436381890d861a9401e81350d6a0d140a541358d4a04c4363800103121b0c0a8856101e2111426d803d026a0a2c0ee87b4826b0004078833d069223843588091026a22143d484be826b1a9400081890e6a070a098c6c300021a9401e815d0d6a0d1422b81310d560a2c09a4131862e00f419c86a302fa04c20aec6c30d4a000401e84750d56169c447811f0d45054635286c3000206dc362414b863604c209ec1d90f7904ee4508810826b078426d881b0267078436741318516244c336412381421ef201cc47101421ef416a80390bae17542cd863d0de203d41f7848b01b221041e584b081730af419980b9061a024400c82fc81630774058409d81be1be4312809c820f028428f40ff82fa0284193815c81cb05f405086a7072102c614587b6813b226c3df40678b7e236a01ac34901be21e2000c0010d56079c01a404f83ea1be41154041816e063201ac69900021aac03c854306fe02c401a843908d21c5402780410096014c0058741032a067a027c699006a000435580790a860dfc058846908720104352804f0d620a8c1a484bf0e82025406181710d460a2c165404f80821a6401a80010d5601e42a1837f016211a421c87150096002c25f84570e82030c38980fd042e0bec1b5833a8097031c4ad404180021aac01a80790a860dfc34c80b1087211a44a5403f805a002a01ac0010d5601e42a1837f0d3202c401f86c900821a9426f8035087a0ffc027850d0e9611840ca8776806b000435581e700021aac03c86c50d32150c1bf80b1007e0104352804b0d620d2419280350b9e1be411581f50bae1c2439486c3075a1b2426f83c30812133c20c84eb09f2115438980670a2e155c237871a80cf0004355869900f2150c1bf80b10d8a0c943a8803480971b2426f80ff020e085445688c5008e03a41e188970015010601f86c500021aac03c854306fe1a6405881e1064a00d42e785d50dbe15dc2e485f900961b0c14584610eee09740b8819d0e260e3411986a304be1514146805d0812204c1a48040809f13e43898461092d012e00086ab0d32)))) (q (q (q (ReplayFast.packedGroup 6 0x474338415d866a0e9a0adc1a3074d055625586ff0da9041e06f810682a30c94043414f863e052e1528922828b0284434413f8ede0b4a09ec4010a1904ee238843482530a940f3831f0599049e17a87df0fcd0496002800901ce07cc05a810c8043008422840ed82c203b2065c2b505e902e613d84f4807316fc42c4035807200d4352800f0d8a0dfc05c89610dd60cec2ae8693081e113c43081c9062902e600786c501e20ad443587a905c207bc475852b0172032c2228465084e02c425340cb90d61ea4475887c817311a425f842b086e0ee2058c215019500e601a86a306521ac405880390d56027e0508869024a165a01cc00f0d8a258435180b109021ac407883310d6a02e41e380df0a6e05f418e833f05560a1c17485e30b3621a407c809f00720336239811b0b0902e6232840f027502c60be8329001e1b1435885430d8e02e406f8469081e11e4229811701621ad419886ab054602843eb40b18a6e05f4194831d067e0aac17485dd0df2168c2f485f506060e4412682570ac604fc344809f1131012611e858a806b0334352800f0d8a049c355803503ce11b407880490d6a1b3c2ea86f1081e02c43a5812906ea1f9c207813b09c61d1c02884010d920f1424d88b107c504ee222885c8253156c34984fb0a06140436483c500de126c36a84b10d860ea407f4049801e1a2c3624035806a01ac23c8048824f0ce409a40cd801e1b14093832506361aac35a80cd07f5049e35881270d560394355800f0d8a1ac42e786f90d161f4c35a4127801e04bc4a2881e824b1b74072c1e7114503760f386d48177126c45840b188fa0492054c2870071003e00780bb0162003e007804280931b6c231870480270eb43e5400f81ca02a402486c708b2028c0be8013001e1a4c27b83750ab211bc093828301b9049e27b84590e8e1b0c47d879f06da1a9431d84df114a121a007c0a900921b1c22c80a302fa004c00780dd871a234c2fb400f8d9202a402486c708b2028c0be87ef05160a1c14786230c3e15f42d486f1060a03ec0a187af01ba003a072c0e5015100d63f380348093049c05480a308f21f841e286c9082a03c423084790cd201242ac83770fce1404281807b0922110c1f183a907761d6c3fc861f04c21bc414886a481cb028c00986b101ca037c29b85db060a0aac2cb86b50dce0cc446f87ee824f120405480130d6202e4072833101be14dc35a82ab0bb502a63518467024e04a432486b5104e173c2eb87090152166c36f85f90bce0a9400986c703120b143d58409071a01d406c80dd07e21682093c1270d4504c615182a50d5904a605386aa824f11ac23c855909f6140c36d8494814f029c351409d8a6e027208fc16306f103fe02883e281cb1aac26086b0819f0dbc17a40499066110c24940138026010e00086ca807301d41458042802700e40098381031205f402480a908120cf435186c70aba11ec06786b50682209c15281770bae1f6c2ff870907e2117a067c0f10666049c07680ce8073004c0c4817d0d461b1c358833f023e1ad2009c049064a012401c80a900f2102419e86b10aba11bc2bf80d701b2033c35a8827054a173c2eb85d50026189438486f111020fc41528079067a1a4c364849b0cba14f418086e103ae174425b84ac819f25ac00c844f062902f60aa86a281770ca435140b988ae1b1a058c3170111012602486aa811b111c2a04049867a012439280d708121a4c046855d12ce1a8c23780bc809302c419e80bb0092029c3508409067a1574237857f01461a8a024c33d017610242ae804908de02e405ec17d014615fa05dc6930d5d02e634e833f090902c606f86b0814f0ce4044408d86721fdc2a04077839e07e4251406188b20502007c00f008500e6054828101be160201ac55d0ab611ec4ab402f85620934310402b815e2542013c4e30a19000601786b10a620d2400080270d8e1584058402788ae00bc35883490056105400080270d5600d423489450d8e158407f4035805e1ac418b8001006a009c355802f0d62000403b86a30142037c43240278056119401786b1062e00040138035806a1b1a013c00106721a8c0be83310d6a0c5c01786b10056009c078837f086e12fc1ff8741017a033c248869702ca01ec005819f0f920a2c352402f805e1a8c04680a70d8e00ac20a89450002150c03086b5063600e2053c6c70ac200040c4833906661aac35a81e703c902360158415005e2514351845700ef009c0158437097e05143a0402f805e01dc35586c70ac200040be80a1064e009c1e381e705aa1aa407285d7051e0a1c1a6863d0af61854238848b07de0ff203bc02b065225843638001066200e435a4067825a1f3a017c00102fa04bc015802701e20dfc2348437097e0ffc22b80950e821a5c248831702ca01ac20784250b7e0ea442c802f0d5604c416a85d50de212c402cc4990a5500be00080f1101a0c5c01580270a860dfc16d88cd0662019c130837b09fa1a9417d86c9051607740fa84d70dea0e32015c6c5000200ac35883490a6201dc01786a300921aac19284c080930ce422b402f8d6214c41a4800100921aac151802e8093000429880770692115c19886b5055600be06f85da80571b1401380010a860dfc017804900561aac03c818301520c9424083ff02621e442e785d70dbe1ca438485f900b2) (ReplayFast.packedGroup 6 0x1b2c2878278831b10043fc416190b2007c36080010d960c544b880ce828f2084082c34f06d5040e1e181e480870f440214023834a008a074c5290fd9035619380c7022102d6029834d078902ce07f802d02110116121823f053a141c3f3855a80470d6c19c8022804b0a740d28349004a0112040c3631171007e0598103003e1b0c06a80b50101035600f86c300a6058406a87eb05e21f7a06ac0b3003e1b0c029816101d61fa40ce40b38446040c05982df0d5606e424d801f0d86014c0e686a301d21ad408286c501aa1024057816100ce173c2eb817d0e121b2c47b8365028d0416081801f0d86105408280b504e1041600f86c3087609fc10882ca81d302cc00f86c3020603a40058105005210ec47f827e820b040c05983590d46088c16f801f0d86014c06a8161020a06320b0c76707d20432082c6c50812088c08180b305be1aac0dc853301ae051c23888f710ea10c2074c103003e1b0c05ac1bd059502ce00f86c300a6040c0e680b5116e03a435586c50ece0fa4149810d012a02cc35188f70c46176403386d30d69019e1528160803f040c0e681b900ce035c07587e9003e041429983bf093613540a486c5064e1ffc365813b1016189a0c6c1b30d9505261df87e311da03f624d84d50ff9007e00f814903461fac03380fd05fa03a408181cd03721e6c01f84290319007e081801f009a1fac42c87ec831b1734362414980ce05243f5818d028d05260a4818d822a019c07587e90ffe06e4081802900ce03ac3f480e901ae073400586cb077e1de409d84d30c4e126c4054149822a019c07587e9079e0d241ad81490045051e07587e907cd019e3b383e9031a044c0818067028e0bec11a83e6828f019c3f5829902061d9c1f4818d021a00a41e7834b0fca051c031406782061d9c1f4818d021a00a442c8837078e0e0c02080c3016e1d941b1835906da019a0c6c103046e01343f582fa820706e4081818d0416083414782a7021a0a6c18783a506b2091c2698095062e09c436188c70d6a1aac24d83ad054a04fe0f3813e854f082c081804d04760b32149c053069a044a147c20b04220a3a105c103031a082c3f4839911710a3e07582f10be201ba081c293020509fe1f482a70f0a043a138c0410d8906e613881b8841708fc081804d0599047e2ac855d0fce082c13f811e850f0a3c143857286230c641a2835a825704ac18843ef881a0384218429385260fa21f6c24f04961cc21f3c1a707490f3e14d83cf073d0bce0e1852a84af084c39e40b5816a03a417941a1834201ba12ac25704a90f86281855e87af0a740da43d1856a144a1e7c7eb035206321e6c5e7070d0f2e08e86e0832f065c0d4806e878b0d141f3434b86920d2c166438b8352065c1c543b3856a14aa1cec91d0d89034609780d084e709cc4114397889a14aa1c9c19700dd0e461a4877a871f140c2ac438b80de1d2410f850c87130d340d3835a870f0c8c0b840338a6a00ca09dc52f02750b2e27182ca81cb0c94072404b8876012a1c2c52d0d950e0e240843e8703120422041ad890206b20d7c481035d0dee240844486eb1204202436d890211fa1b5c4950d8d0d6e24b86c6834b069436341a983521b1a0c8c1910d8d065e0cb86c6869f118436341a7834e1b1a1a6c43d0d8d0d2e24786c68693100c363434587fe1b1a0d0c1a10d8d0ce623586c6864f10e43634319886e1b1a167c32b0e210b2e14d87dc8233213c2ea85770b9e1be40f0849b059e135c1658118859f126c0f084d9075a0462081c3e90422040c3b341b9859e06e218ac0e90ed90c3e2718384861b0b0449a42a783460a9a12ac74904a909d613a895285e70ad43b383e107d21fac179810c82ef081c14d87df0fd605da168c59501f109ce168819383261d220f8c335100a18cc01486f703e2218c07e8272860b072c2ac430380ca077a180c1c10a55067e197819f06b21e3c1d0829311810a0e14183a482e300bc0b842fd8a520fa40d183610fd90bae10a82bf0a550b96039830e85a3208c1cf836107d10b3e0bb804d0fd50b363f583a4810f0cac04342cb876a01d2132c2830f2504063c2810082c30c841694159874209d40b0878a80eb07fc151807905d61fd40ac87931252099403a892e82e30c8c0b842c5865624ca159c3310a8103fe271840101fd0aa627d83670abd06d625a81b482ef05dc3644289929e1b22010c4b5004102c605886c8850323e4364427b91961b22139c8c90d9109c628886c884cf108c364425f912e1b2212bc8b50d9109563a386c88493229c36441c5838a1b22119c85b0d9108be41e86c88437086c364421384261b22110c4c70d91086610c86c8843f13e4364421789861b2210ac4a50d91081e10a86c8840b138436441fd89ba1b220f5c4b5043d07a625a822083cb134436441df899e1b220edc4cb0d91075e26686c8839f132436441cb89ee1b220e4c4c50d91070625a81c0838712d425341bf896a0f120dcc6d70d9106de1ac82bd061904161f481050ecd06d6200806b09c613fa0d9c29b0ffe23541f4419f865e235a0cec3370739048e01e812281b7036c0b980f482a70adc0a9844b06b5065614d839e831b0e9c1d083630fd1061e19a880483071bdc05f418182fe048a0bec079054a14ec32e417789be25b43dc4175874e0e7c0d1807282e314ec18386210236)) (q (ReplayFast.packedGroup 6 0x21a061c0c30d45049e192832b024e1a8a0cbc4e3027903d629e863e8043001c010409781b2025c07a41918bfa172c1c6828d04ba09641a183410b0e017c127857881ef028406f803d01ed048e0ec8122806714ec1a882ab081200ca0c3c6f1101d048e0bf832b02450406196807281c7038c080404f809e173a039c18702ea0a7c03941878742064c0ba40ff8546248a00bc4d7002d02ce0c3824480d301a407f80b30775026e205809b083501d6373864508361474407401783fe078c0f086570bb217942e087c5002e01d2095c1c1072d02761a281fd071500c61ae812a8007027400180310d561b2c00087870d81054e1a28388806301fc00186ab013a1b2c00086c1066a25840a986b5064614ec1a882ab08aa14c4113822503fe07ec1a78191049e00c4146825d00be00e41f586b30bd219fc2ab40318d8a14ec15585310b86171c204865d095200c20c8c62103aa09620a9c0030d56027436580010d8204a619681528007027436582a300021b04113822500061b1409389610d460c5c19782cf0d6a173c2ea83510bce17240c84003813a1b2c00086c103fe136c36182a3045207dc2048197002a06640c786a3033611c4001862f0bb204a43e286b5012a10ba001c5310a360fbc0014199868a069c1a6834f06b5065e20a8699073a037c07b4191807209720c7c32b121d02760ff822909a607d426d86c30396077c1de818f0d32156c2ac8249067a064441080df03120274168418f83fe136c36181f509a6072c0ef8289042a14940c786c504e21194213418f83fe136c36181f509a6072c0ef8537077a0a2424c82250ab61564124833d08de208422388810c5e189c2fe85e50c8a12c41da818f03230954360418f844e063c4af838c831f07ec0c5817902b20ab4131418d842a002a0a2c145014224520c3c77903d105c623981d082c30aac1a8862082b305e40c5858682ab09bc1354045808a1ac20a0c3230a7622fc01783ca826b06440d04103842a08641178102824f1b143bf86c08243006c3584101868e0ba2076c1a3053e020a00bc011002e08c2074c159073d0356154819706d5033e15a852b03860ad4004c009038e1cba026c4650f0100e602e805b004b0aac0b8402389da093c27485ef0c41006e3528025003603a400d86a501aa00940228023037e07d40c38335046e08e40f781350c661b141c080950eba0b8c361401b8d4a035401280cf008a008c09082110ffe2234037807b003606fc026401b80361b141b282110ffe03b408081f50d860d941bd855d08de111c13c80d7007220da090c6a500460114067802501aa006c34c86c50d5608440848337065e1a8c35a81270d8604840da83a500de05940af87ce827f050c0a0805d027d049e05081e700ce175437880dc82430f5c3f5410992c21b12076c529082203b417b401b8d56084434c810902020d9400d4109833e1ad40c786a300e30c84152890e80371b2c0cf86b5031e1a8c190833d0fd601c41eb801b0d850406084839307490356012804500461a9406a86ab02021b141ce812105ea0d6435a82a50fd61f7c361849b09aa049a09fc05f0795048606a81010d56008c1ce86c50d4a033c02282a1057a216435a88e502421b0c269849b024f0eb418f813e8243216427188e4820303543528025019e0114011869902020bd416082fb01da0e92084c1a907490406355833d0fd60d941ac80710d961ad43ef818f12c21b0c351831700370284152849b03ce1354169801b079a173a06ac6a5004a0354362833502690356352802501aa07340228835070a0ad406582f90fd6035c0a487df0d8503a619a83ce81ab061c01240cf8d4a0a6c012c0230d32009436040b1805a23ba045c5d70baa1c2437888bc808b1a940328207008a0ad413d88f10e96090416f808b01721b0400086cb0162049c1e140b9866a18ca022c6a500ca081c0118699004a1b0414d824111ca1f040f94025800200d436540238d4a008c10380650339008e352801f0d82033c35a831b00021b2c0df8023004a1b0c02984e3033a084402286ab03ce0a94026806906ee25ec074885902021a8c05a84b90d8902d647b80af0e050136271874b021201bc0c686be808b1a9401286c309c606741068211037e007c36080010d960f44130804d00de07bc1dd80fe804b1a9401281f5041a01143558161009b0ad402088eb06022142022c4ab0ca2191406e4025878e1a9401180cf003e1b0400086cb061a009415a82bf10b21aac02381e7008a00fc014804d05f6231408687e70706066419d8960809b14cc06b82ed02921b143fb8630804b1a9400f86c100021b2c1868023019e14cc35a831b12f60be417a8071009a035c19e8121039a0b7c35582a509aa0efc0aa80dd0c86179c312887f086610d4136851908e61fc405c4023837e14cc00f86c100021b2c05a86c301aa00944bd82f9009a0a741a480d70242008c0e6832702921b12012c01f0d8200043658859008e011401287e705f6156c0758956833b007c36080010d961c3c4bd87e710b20bec47280eb0e9502d627180b481ab07d400f86c100021b2c06a897b053a0d24011832702c3152c36240d583ea12ac3288645056a216417786ab008e03540f380fd0d89033e00f86c100021b2c15e876d11fe033c1b7816112f6035c07581f5040e06fc05986c30002) (ReplayFast.packedGroup 6 0x21c10f82170766074a043c02500620064039802f074e0e7c0b1854100fe07f401e850d027a03540d6827d0eaa021c0ed4073874e0e7c0b181fd00e614341ee811f01a901ce10f82210fbe01ba017c03d12c2150403f8019005e0374038402f92c200f40388175005d00662a08449089601fc012896103fa00f414d829f052e141403980d30032076c29380b8803301a400c821d036e01c2069c0c50a4e0ad415c821d03b5031616e87570dee00a406940738e920a5c2a0844900fe00c44b0803d00e60fa41d0816b021e01c406287550016063415c852a81ab1004285877500dd02e617280708063258401281fd0a8201fc22480b9003200c403480d5036e00f4139838101e610043f580cb00e1035601281fd02f60872034c2150cc100c605c8961004a084c018806900dd00c614d80190a8201fc01e8031032a058c0ae80708173258401281fd007a077c28180f301720b2c1c040b9804a25840fe81df0a0603cc01e80b904e60e0205cc02512c207f40ef850301e6150422581d70a4e085410f8253062601fc01e807102e60e02038c6c50d6a01c435540ad8d4a1ad40a986b0814b1a9435a86b102a61aaa017c6ab0d8a1a9434c88730d610096012802f00731aac19a8960805f009401e80790d86258418b832f03aa1ad40f382a5014a027402282cf06a214ec2e785d50bce1ca42e48161117e00e4017824f0496045c08e811b04ba23d43e7846f0aae21141fc845b0b1102960128961065e1ad415281e703aa0c5c361803d014a1ac402281230d3202b416985d50de2103c20a83c105d609c2056c0250d860294358896103aa00f402281230d320cbc35a82a503ce0c5c04a80ab097e0f04321864d0bce172c1468387067a0d541338283017502964b0832f0d6a0a940f381d5062e0b3c02ac3510a76173c2ea85e70de222fc01780d5023a23d425940258d86009402a86a5008a0a8c14d803d0d8a0eb404581d5014a065c1ce40a583ce04d43b8408b83ce02bc3d3832b0e05015601286ab0d4a006c19a8787053602e40ae8055073e058c08f812903a5022635583350b0500963618223013a022c3628147014a02b405186ab01121a6419a83ad0d6204040ee884d0d6a17ac2e3832306a20a34012414d80fe1502052c03d0d8a11640ee80a48117022c04a86c5073a0eb4057819b0fe6075403f864d029a17641e487990d69022e0f3803d0d8a0eb440e808b014a1a643e284590d62075413940758f0e115403a419783360e9a05cc29b066a02e41fd815d0eae0e7c0d1816303a504f60fe813c812302443e7816d03a101460cf8302809f134c0cb833d0d621a9402886c3037213540e5844705660f0c3558303009e03920dcc6c309aa067a028c1b90e9606ec037819700a2053c059819e83e307842e987f283cb250c3af41e383f20f2a013c74b004d04be097833a835b04bc0d641af825e06ba069c12f01a5018e0978062825b04bc096414d829a1a8a0cdc19b0d45076619986a283ab0cdc35141d38a860df20e8c54306d9072e2ac86ca838f157436541c58ab61b2a0e0c55f0d9506f623e86ca83770dc436541b986e61b2a0dac3690d9506ce1b386ca83530d7c36541a586ca1b2a0d0c4fb0d95067e0e586ca832f0dbc36540bb864602ea012c323004900e61918038804714f40114119801e0462071c53701c505262998148829f0a740cb411f80ca095a074c2050fb900d61bf811f01d2003c362868b0d6a00043658189006a0a2c192814f071a17dc36e8132829f00043658035067a053c4b140e983120004365803505160c9435180a10dbe17e41c6833d00021b2c01a80a10baa1bc435d896281970ad406580e905ed067619288a281430284162417d83ba127c12682b103a606ec113825882f70a5c067839e82e70fa41d3850503be071413a82dc819f087c13e81de8007000c0674153863e033a06cc6ab065a0adc06c40898d5602240cf41478d46022619b808881bb0cbc15e835901b31adc2a040cf909e196c48c40bb84ba096402f83ec813b136c3614087866a149c0c6875700520b7201ec087019e1b2c05d8699007a1b141a7811f0f0e1aac06e86b5063e20c42eb87090b9e14ec1ce834501b2027424d840902f9036631282a500f20dac23784090aaa03641f8801501ea183a06ec34f023e0cbc2a04087869e047c3c380bb0d5600f41ce81e70d8a037436186a3075a021c09ac08b0bae175438486f1033a12c207bc601110103761a7877d023d02ee1a7811f0efa0d3c08f81530f0e00f435180858d561b0c36280af05b2066201ec11f069e00f40a98327129900f608f8961065e0c5c3bf86a3069e1e1c06786cb0d321aac35a81e70142019c2ea86f1007a1b0c18c8311009a02ec04e403d8142079c03385d50de215dc2eb859b01ba04d4352803d010a05ec07b84db0cda08c40b981d3050a22aa09ac223008a0d44083411f819e06843654105849e1b8206ac49d0959033e410834f019e03541c883e0819f20841c7855d0d82047c067800f0d3206940a340cf823e033c0d28104819f047c0358305028e04d406786c512c20c2c3e740cf8dca1b144b0840f019e0cea08fc34f023e0daa0d3c8930219068e10f8527042601940ed41a180021b02087c10f07be0432060c09501821e9c351419f866a07c4411419d8a3a12a420e4199815e))) (q (q (ReplayFast.packedGroup 6 0x48429a801b061e02cc16d806b00da06840d78027038204341fa846f01ae2364243402b801600f422c800909c6014c11181210a6a0aac00d800d0652061401482950e961d8c0b5800f021a07a404a84090362106c30c862301ea16a409f4021819200f40048223003615ac19880250f120ee400381ef004202c428081e904fa0712014c5a5016500960cf803103961b940b7874b00de01f410980e906e900561708723008e090c086823f0ec6141c0e2400f8012014c271824504861d2c36c812502ca058c0e3400d8d5600d434c800b001200f435581e7044600343628121033a17543788961025e003c032819f00620a0402780410781003e0f38223024206742ea86f1001e1b54361400f8936014c21d84e3037e22c41f2400d8446048435582a3031d002e05386c10d5600d434c86ab03ce1b040048223007a048407285cf0baa1be4378800f045607d4005841508ca030c3c4875f07521d0c25883c309360142005c6c10446048407285cf0df2003c11585d50de218940f386c500160034101820101ca173c37c83950dbe17e415183250812038c07080150ad2159c14381590719003e19f80bd0d69003627186c500f2067c01881cb029e11bc0b7806f11020ef4067400b8446048436180fd00620cf411581f507860142004c6a5001603c401e86c1006a003c01b86ab0d8a029c4b083310d6a00343588025081e14ac00481c2804b1b040c48035001e1b1435580a712c20cc435a832903ba0a2c018833d071a17dc2fc85c50b32097412c805d00be093c1268056801b0a2c18e400b8d321b0401e8029030a00940ee800b01922584198800d056a010c4288183007e04b409587ce801b258419886b506520a2c35882ab0d2217d42fb86f90b8a0a3407180ba80171a643608029065200f40c280250d8a11640268183007a1164194818503ba0a2c204802b05661ad4005829103221932005c40906520774145819f0062040c19e800b071a00342fa85f70b8a1b9c322825901360ec40be810480570ad401e8459030a00ac2238085038e214419e80950dd20e32026c1dd05161ac44378031067a0e342fa85f70c4a105c36181fd033e072c237803102de1ac4015853711020acc1de80cf06f100ae0cf8447039500a605380258d8200a401e86ab00561b1434c8961025e0bfc4b081dd0a7e103c012843b009612fc02682c3012a0ea402c875102a1009603c8329007a06140ee828b013a00942fc85c7071a2494146833d04d200c425e829112460d5c32185210c4a05c2015c329030a0a2c01580af08b2175c36f85750bf201840a1838d00ba016c02f833d0062055c01585d50de215dc2e7864f00f20ca40ee828b0936135c08c8155045a21240f1835680531b040ee86ab0d3201fc20a80c300521ad409985d50de20f040f28743013901fe35586c5007a1b04192807903ba0a2c03f854103b21ad415281330de6173c2ea86df0c4a17242fc82590496020c0cf83c7038a072c19e846f071a062c0bc80f6807f067c081803f0f1102162248300810303ac04081eb057e0bda041c6c3013a0eb40f8407d833e0194286402b83c200aa039c129056501c63a4815a80d3069406540638532001202bc0970dc101160d281c4806f00dc00784650d8900de078803705720aec005800f0d8a1ea431883b70a5216fc01dc37b007900de01a86aa8063067c0e2402f853e0e92016c2b903d100a623281d90a81009636f86470ff5007634c800f0d8100160da81b300dd000e0028003033e02340e540198d6a0c7c355400580320194001819f038a0e6c19a81d5036a1d240d9806f027a072c0d28447089a00740028063077214240418057010a02dc3c4401d807a03bc042885d06f6142400e87891292043200ec0c70216018c07640198006067c0e2833503aa06d43a481b300de04f40d281cb0a1a01f422683c303be01a410e86bf048e00b401487890109000e0018019066a0754197802503fa00bc3a4813d0a1a01bc018801d011e077c0fa8213014900c610d822f06c2083a017c019066a0754197803d005e05b40b387cf00e100be017840f00e500be0368031003207541978317004a05a40398045005e0ef42138095010e00f401c86b50d4a1a640f382a5030200dc01d408f87a60f6c026408788760fa402683d9022501162c78044805f000c01281fd03be07d4018816900e600641978039015a073c29382f6803b01c401e40038a0600640ea8317004a07f401e8073000600bc00e80870072079c34c81450d61021e12f893910b2024429581c905f100761db83e3003a1e22017c02500e600f400c81d5066a00c42828087000600bc1978317077a085c1ea840f0f1214ac04a82a1011e03440068699007200ee0bf81e705aa1ef42e785d50d6a1a9401d85e70c4a17243788387027605f41a982ae805f12fc026840f076e034420981d102d205941d24003810e01cc2828019043e00c40ea832f062e0094025843b07d2018c0268659075200bc01c81310d6a1a94358800303e1021e039801900620cd40ea832f004a07f40438045087622a2022c2230032075418b803d0072011404f8698810f05dc1108217081e0b2c213852b011e034400382c680e700f400c832f03aa0cd403840318a7e0062017c8590465006601880250a82112400c83a7073e058c039802f0252) (ReplayFast.packedGroup 5 0x1b5432186470bce0c1c0a081390756002a008c4e300a61afc0df8760801b1aac003800500021b04001800d0332003e2ea86f10521003601e86ab000e0cac0f38121054602d2003c0050002051c3604005800a000c0034005800e004419a8069000a1e1c35884470e0213ac0e540058d4a001c00880130412003c34c833500d20b2401e803905361b140ae839f000a06cc03d81e900521f7c269800d0d85004e19a814c80230044355800f0026135c24d86990142061c2ea4013828e001a008c03d000e003c35581e70d320484008841512c2049c0a281d480231a640f3839d0d8a120c3b8400f800e003c19a8017073e064c1d0400f8022003c003803d0d561b0c009832b002a1b144b0832f02961ad200ac1e708b2022c2908552802707540cd86ab03ce258413986c50d620ebc00985bb04ca0e8a008c00f0d861a9409086ab03ce1b541518007002219342ec82ce801f00540038335001e09cc358400f800e003c00a86a50f0e0cd4380844709d6070400bc1b500e2001200ac007001e0054355832b0d4a03fc35880170342011200bc1a507d200bc040806e802b001c00783c70d4a1aac0cd80f103aa09cc358801709d6004c1d181c1037a1d22009c6ab067a06a400c81aa801f001c0078053003e0a6c2718029000e0a6c1cf8335000e007c358829b09c60e7c18781cd00a600f435586bf05460c5c29f804b016a1b12007c053003e066c0074011833607541d08063032d003e14d84e300520e92006c49b002623ea005c05f07ee0fca004c25b026e0c22003c6c1001a002c01e8009000e0ca40c282230d32007409086c512c20cc406f86b50f920aac19f87bf0bc6166c07c88690022025406680a9078e00ec25f4007801a002400380150d8a03244758021052a1d2c0078025008e0122012c0090ad6088c00d8025017e071c3c681a6804b1b6416b812501ce057c0494015800e1b0c01e8009001a088c00d856b0662009400584590056005401680bf05c21c8c0e281c7008e06840d3878d004d00b60e68553080e00c2013c415007a0024111801b0ad60cc4012800b004e0e0c016403183da0b5c179402d8446006c08a8111035e01ac01882e1005a08fa018c0d7039a0522013c383115d005601386c2801f1d2c0b5800f047608f400a402b84ee0302013c00b007a116420a80090446006c2b58331004a009c023872305c207342a984070601009e111801b0dca003c0d783830229003e0b581630219001e00680070d8a1d0c28a40078012138c029803d001a088c00d856b0662009435a800b030a10540158027052a003c0f480070776142c0df83e2804f116427180530446)) (q (ReplayFast.packedGroup 3 0x7fc01986b501b20cf403a88570bba165c14282e701f6036c44e400b80021b0419a814d0d4a006c14d815d073e01cc0b181d300d606b2004c00500021b0400383350006042408082730d6a1ac400282ab0a7614b424d825101e20b241488088800f00343558007000a0004360810900060cbc35a800b03ce003c033809901560a94002853b0656079c35d86430c9a179c03b85cb001215a4146824b070e0d542b9400b8d56001400086c1001a042419786b50d8a001c195812106a2002c083869880170014090835100021b04352829b0d560a94001803d000e0cac0f380110d86135402a87710156001429d849b0046) (ReplayFast.packedGroup 1 0xf40048699000a0004360800705920cd401c8109029a05fc005822300061ac415a80c48007000c26b82c9066a053405180050a5a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2202838 : (runProg 6 (evenMask 217) (s2202838,get4 s2202838 0) p2202838).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h44 h58 h60 h92 h107 h118 h120 h122 h123 h124 h126 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u54 := (R u118 Z2753 118)
  have u117 := (R u126 (R u120 (R u118 Z2781 118) 120) 126)
  have u114 := (R u126 (R u120 (R u118 Z2790 118) 120) 126)
  have u102 := (R u126 (R u120 (R u118 Z2793 118) 120) 126)
  have u86 := (R u126 (R u120 (R u118 Z2794 118) 120) 126)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u22 := (R (R (R Z4014 u60 60) u86 86) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u43 := (R (R (R Z4144 u60 60) u107 107) u124 124)
  have u50 := (R (R (R Z4155 u60 60) u114 114) u124 124)
  have u109 := (R (R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103) u117 117)
  have u45 := (R u109 Z2276 109)
  have u125 := (R u126 (R u121 (R u109 Z3137 109) 121) 126)
  have good : Claims4 f s2202838 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z932,(R u120 Z2056 120),Z3645⟩,⟨(R u71 Z370 71),Z1177,Z2435,Z3883⟩,⟨Z576,Z1462,(R u120 (R u118 Z2886 118) 120),Z576⟩,⟨Z772,Z1609,Z3351,Z772⟩⟩,⟨⟨(R u65 Z65 65),(R Z969 u67 67),(R (R Z2143 u44 44) u58 58),Z3713⟩,⟨Z452,Z1235,(R u57 Z2499 57),Z3973⟩,⟨(R (R Z621 u5 5) u45 45),Z1506,(R u57 Z2928 57),(R (R Z621 u5 5) u45 45)⟩,⟨Z799,(R (R Z1655 u92 92) u128 128),Z3446,Z799⟩⟩,⟨⟨(R Z163 u3 3),(R Z1018 u92 92),(R (R Z2272 u107 107) u124 124),Z3764⟩,⟨Z478,(R u121 Z1277 121),Z2620,(R (R Z4076 u60 60) u124 124)⟩,⟨Z675,Z1555,(R (R u126 (R (R Z3207 u122 122) u125 125) 126) u128 128),Z675⟩,⟨(R u65 Z847 65),(R (R (R Z1788 u3 3) u33 33) u39 39),Z3515,(R u65 Z847 65)⟩⟩,⟨⟨Z284,(R u7 Z1132 7),(R u126 (R u109 Z2358 109) 126),Z3823⟩,⟨(R u43 Z509 43),(R (R Z1338 u92 92) u122 122),Z2683,(R u43 Z509 43)⟩,⟨(R u71 Z736 71),Z1584,Z3274,(R u71 Z736 71)⟩,⟨(R u50 Z879 50),Z1865,Z3577,(R u50 Z879 50)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z943 u3 3),(R u57 (R u43 Z2067 43) 57),Z3663⟩,⟨(R u1 Z398 1),Z1187,(R Z2458 u44 44),Z3889⟩,⟨Z583,Z1472,(R u120 (R u118 Z2897 118) 120),Z583⟩,⟨Z777,Z1616,Z3385,Z777⟩⟩,⟨⟨(R u65 Z69 65),Z980,(R Z2167 u122 122),Z3719⟩,⟨Z456,(R u57 Z1245 57),(R u50 Z2544 50),Z4022⟩,⟨(R u109 Z635 109),(R u22 Z1514 22),(R u121 Z2944 121),(R u109 Z635 109)⟩,⟨Z804,Z1712,Z3458,Z804⟩⟩,⟨⟨Z182,Z1023,(R u109 (R u101 Z2307 101) 109),Z3780⟩,⟨Z482,Z1288,(R Z2641 u123 123),(R (R Z4159 u60 60) u124 124)⟩,⟨Z697,Z1560,Z3221,Z697⟩,⟨(R u65 Z856 65),Z1825,Z3531,(R u65 Z856 65)⟩⟩,⟨⟨(R u71 Z320 71),(R u7 Z1143 7),(R u126 Z2367 126),Z3833⟩,⟨Z522,(R Z1364 u28 28),(R Z2722 u54 54),Z522⟩,⟨(R u71 Z745 71),Z1589,Z3321,(R u71 Z745 71)⟩,⟨(R u50 (R u22 Z883 22) 50),Z1870,Z3591,(R u50 (R u22 Z883 22) 50)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z948,(R u121 Z2100 121),Z3674⟩,⟨(R u65 Z424 65),Z1199,(R Z2482 u128 128),Z3945⟩,⟨(R Z596 u92 92),(R Z1497 u125 125),(R u57 Z2920 57),(R Z596 u92 92)⟩,⟨Z788,(R Z1629 u28 28),Z3424,Z788⟩⟩,⟨⟨Z152,(R Z994 u28 28),(R (R u43 Z2193 43) u44 44),Z3743⟩,⟨Z460,(R u57 Z1253 57),(R (R (R u50 Z2566 50) u54 54) u58 58),(R (R Z4047 u60 60) u124 124)⟩,⟨Z653,(R u126 Z1533 126),(R u57 Z3012 57),Z653⟩,⟨Z811,(R u50 Z1729 50),Z3500,Z811⟩⟩,⟨⟨Z186,Z1060,(R u109 (R u101 Z2320 101) 109),Z3786⟩,⟨Z487,(R (R Z1312 u28 28) u58 58),(R Z2646 u123 123),Z487⟩,⟨Z704,Z1566,Z3234,Z704⟩,⟨Z866,(R Z1842 u44 44),Z3564,Z866⟩⟩,⟨⟨Z334,Z1151,(R u43 Z2388 43),Z3854⟩,⟨Z546,Z1384,Z2824,Z546⟩,⟨Z758,Z1594,Z3328,Z758⟩,⟨(R (R Z913 u86 86) u114 114),(R u37 Z1910 37),Z3610,(R (R Z913 u86 86) u114 114)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z958,(R (R Z2138 u44 44) u58 58),Z3707⟩,⟨Z446,Z1225,Z2488,(R (R Z3957 u60 60) u124 124)⟩,⟨Z600,Z1501,(R u57 Z2924 57),Z600⟩,⟨Z795,Z1634,Z3434,Z795⟩⟩,⟨⟨Z156,Z1000,Z2262,Z3759⟩,⟨Z472,(R u121 Z1270 121),Z2613,Z4067⟩,⟨Z659,(R u126 Z1545 126),(R u57 Z3116 57),Z659⟩,⟨(R u1 Z827 1),(R (R (R Z1761 u97 97) u102 102) u114 114),Z3506,(R u1 Z827 1)⟩⟩,⟨⟨Z247,(R (R u22 Z1098 22) u54 54),Z2342,Z3803⟩,⟨(R u43 Z497 43),Z1320,Z2657,(R u43 Z497 43)⟩,⟨(R u7 Z722 7),Z1580,(R (R (R Z3258 u123 123) u125 125) u128 128),(R u7 Z722 7)⟩,⟨(R u22 Z875 22),Z1848,Z3570,(R u22 Z875 22)⟩⟩,⟨⟨(R u71 Z363 71),(R u71 Z1167 71),(R u109 Z2411 109),Z3875⟩,⟨(R (R Z571 u28 28) u44 44),(R (R Z1391 u92 92) u123 123),(R u120 Z2839 120),(R (R Z571 u28 28) u44 44)⟩,⟨Z768,Z1600,Z3337,Z768⟩,⟨Z921,Z2026,Z3616,Z921⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z935,(R u120 Z2057 120),Z3651⟩,⟨Z386,Z1182,Z2439,Z3884⟩,⟨Z577,Z1468,(R u120 (R u118 Z2888 118) 120),Z577⟩,⟨Z773,Z1610,Z3353,Z773⟩⟩,⟨⟨(R u65 Z66 65),Z970,Z2152,Z3715⟩,⟨Z453,(R u57 Z1239 57),(R u57 Z2503 57),(R (R Z3977 u60 60) u124 124)⟩,⟨Z628,(R u22 Z1508 22),(R (R u57 Z2929 57) u58 58),Z628⟩,⟨Z801,(R Z1656 u128 128),Z3452,Z801⟩⟩,⟨⟨(R Z164 u3 3),(R Z1020 u92 92),(R (R Z2273 u107 107) u124 124),Z3775⟩,⟨Z479,(R u121 Z1279 121),Z2632,(R (R Z4111 u60 60) u124 124)⟩,⟨Z678,Z1556,Z3211,Z678⟩,⟨(R u65 Z849 65),(R (R (R (R Z1813 u67 67) u97 97) u103 103) u107 107),Z3527,(R u65 Z849 65)⟩⟩,⟨⟨(R (R (R Z298 u69 69) u86 86) u102 102),(R u7 Z1135 7),(R u109 Z2359 109),Z3824⟩,⟨(R u43 Z512 43),(R (R Z1340 u92 92) u122 122),(R u120 Z2692 120),(R u43 Z512 43)⟩,⟨(R u71 Z739 71),Z1585,(R (R (R Z3285 u56 56) u60 60) u62 62),(R u71 Z739 71)⟩,⟨(R u50 Z880 50),Z1867,Z3578,(R u50 Z880 50)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z944,(R u57 Z2074 57),Z3665⟩,⟨(R u65 Z415 65),(R u22 Z1193 22),(R Z2460 u44 44),Z3939⟩,⟨Z587,Z1476,(R u120 (R u118 Z2901 118) 120),Z587⟩,⟨Z778,Z1626,Z3386,Z778⟩⟩,⟨⟨(R u65 Z70 65),(R Z991 u28 28),(R Z2168 u122 122),Z3721⟩,⟨Z457,(R u57 Z1248 57),(R (R (R u50 Z2562 50) u54 54) u58 58),(R (R Z4031 u60 60) u124 124)⟩,⟨(R u109 Z641 109),(R u22 Z1517 22),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u109 Z641 109)⟩,⟨Z805,(R u50 Z1724 50),Z3465,Z805⟩⟩,⟨⟨Z183,(R u22 Z1025 22),(R u109 (R u101 Z2311 101) 109),Z3782⟩,⟨Z484,(R Z1309 u28 28),(R Z2642 u123 123),(R (R Z4166 u60 60) u124 124)⟩,⟨Z700,Z1562,Z3225,Z700⟩,⟨Z859,Z1831,Z3534,Z859⟩⟩,⟨⟨(R u71 Z321 71),(R u7 Z1146 7),(R u126 Z2371 126),Z3835⟩,⟨Z525,(R Z1365 u28 28),Z2806,Z525⟩,⟨(R u71 Z748 71),Z1590,Z3322,(R u71 Z748 71)⟩,⟨(R u50 Z884 50),(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39) u45 45),Z3593,(R u50 Z884 50)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z950,(R u121 (R u109 Z2109 109) 121),Z3675⟩,⟨Z436,Z1213,(R Z2484 u128 128),Z3948⟩,⟨(R Z597 u92 92),(R Z1498 u125 125),(R u57 Z2921 57),(R Z597 u92 92)⟩,⟨Z790,Z1630,Z3427,Z790⟩⟩,⟨⟨Z153,(R Z996 u28 28),(R (R u43 Z2194 43) u44 44),Z3746⟩,⟨Z467,(R u57 Z1254 57),(R (R (R u50 Z2567 50) u54 54) u58 58),Z4058⟩,⟨Z654,(R u126 Z1536 126),(R u57 (R u43 Z3013 43) 57),Z654⟩,⟨(R u1 Z817 1),Z1730,Z3501,(R u1 Z817 1)⟩⟩,⟨⟨Z187,(R (R (R Z1072 u69 69) u86 86) u117 117),(R (R u109 Z2325 109) u125 125),Z3789⟩,⟨Z488,(R Z1313 u58 58),Z2647,Z488⟩,⟨(R u7 Z707 7),Z1568,Z3235,(R u7 Z707 7)⟩,⟨(R u50 Z868 50),Z1845,Z3566,(R u50 Z868 50)⟩⟩,⟨⟨(R u7 Z339 7),(R u71 Z1158 71),(R u43 Z2389 43),Z3861⟩,⟨(R Z568 u44 44),(R Z1388 u92 92),(R (R Z2829 u39 39) u56 56),(R Z568 u44 44)⟩,⟨Z759,Z1595,Z3332,Z759⟩,⟨(R (R Z915 u86 86) u114 114),(R Z1931 u54 54),Z3613,(R (R Z915 u86 86) u114 114)⟩⟩⟩,⟨⟨⟨Z61,Z961,(R (R Z2140 u44 44) u58 58),Z3708⟩,⟨Z447,(R u120 Z1226 120),(R u57 (R u50 Z2490 50) 57),Z3962⟩,⟨Z602,(R u22 Z1502 22),(R u57 Z2925 57),Z602⟩,⟨Z796,Z1635,Z3437,Z796⟩⟩,⟨⟨Z158,Z1002,Z2264,Z3760⟩,⟨Z473,(R u121 Z1271 121),Z2615,Z4070⟩,⟨Z665,(R Z1547 u86 86),(R u57 Z3118 57),Z665⟩,⟨Z833,(R (R (R Z1763 u97 97) u102 102) u114 114),Z3509,Z833⟩⟩,⟨⟨(R u22 Z261 22),(R (R u22 Z1101 22) u54 54),Z2344,Z3809⟩,⟨Z499,Z1331,(R u50 Z2663 50),Z499⟩,⟨(R u7 Z723 7),Z1581,(R (R (R Z3259 u123 123) u125 125) u128 128),(R u7 Z723 7)⟩,⟨(R u22 Z876 22),Z1849,Z3572,(R u22 Z876 22)⟩⟩,⟨⟨(R u71 Z365 71),(R u71 Z1169 71),Z2418,Z3880⟩,⟨(R (R Z572 u28 28) u44 44),(R (R Z1392 u92 92) u123 123),(R u120 Z2841 120),(R (R Z572 u28 28) u44 44)⟩,⟨Z769,Z1603,Z3338,Z769⟩,⟨Z922,Z2029,Z3618,Z922⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z938 u3 3),(R (R Z2059 u102 102) u103 103),Z3652⟩,⟨(R u1 Z392 1),(R u22 Z1183 22),Z2451,Z3885⟩,⟨Z579,Z1469,(R u120 (R u118 Z2889 118) 120),Z579⟩,⟨Z774,Z1614,Z3382,Z774⟩⟩,⟨⟨(R u65 Z67 65),Z974,(R Z2164 u122 122),Z3716⟩,⟨Z454,(R u57 Z1242 57),(R u121 Z2529 121),(R (R Z3996 u60 60) u124 124)⟩,⟨(R u109 Z629 109),(R u22 Z1511 22),(R u121 Z2942 121),(R u109 Z629 109)⟩,⟨Z802,(R (R Z1657 u92 92) u128 128),Z3454,Z802⟩⟩,⟨⟨Z179,(R Z1021 u92 92),(R (R Z2274 u107 107) u124 124),Z3776⟩,⟨Z480,(R u121 Z1280 121),Z2633,(R (R Z4137 u60 60) u124 124)⟩,⟨Z690,Z1557,Z3215,Z690⟩,⟨(R u65 Z851 65),(R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107),Z3528,(R u65 Z851 65)⟩⟩,⟨⟨(R u7 Z304 7),(R u7 Z1137 7),(R u126 (R u109 Z2361 109) 126),Z3825⟩,⟨(R Z514 u3 3),Z1341,(R u37 Z2712 37),(R Z514 u3 3)⟩,⟨(R u71 Z740 71),Z1586,Z3317,(R u71 Z740 71)⟩,⟨(R u22 Z881 22),Z1868,Z3579,(R u22 Z881 22)⟩⟩⟩,⟨⟨⟨Z35,Z945,(R u57 (R u43 Z2080 43) 57),Z3666⟩,⟨(R u65 Z418 65),(R u22 Z1194 22),(R Z2461 u44 44),Z3942⟩,⟨(R Z593 u92 92),(R Z1495 u125 125),(R (R u120 Z2910 120) u128 128),(R Z593 u92 92)⟩,⟨Z785,(R Z1627 u28 28),Z3388,Z785⟩⟩,⟨⟨(R u65 Z71 65),(R Z992 u28 28),(R Z2169 u122 122),Z3722⟩,⟨Z458,(R u57 Z1250 57),(R (R (R u50 Z2563 50) u54 54) u58 58),Z4034⟩,⟨(R Z646 u69 69),Z1527,(R u57 Z3010 57),(R Z646 u69 69)⟩,⟨Z806,(R u50 Z1726 50),Z3467,Z806⟩⟩,⟨⟨Z184,(R u22 Z1028 22),(R u109 (R u101 Z2313 101) 109),Z3783⟩,⟨Z485,(R (R Z1310 u28 28) u58 58),(R Z2644 u123 123),Z485⟩,⟨Z701,Z1563,Z3232,Z701⟩,⟨Z864,Z1834,Z3536,Z864⟩⟩,⟨⟨(R u71 Z330 71),(R u7 Z1148 7),(R u126 Z2374 126),Z3837⟩,⟨(R (R Z541 u67 67) u107 107),Z1379,Z2817,(R (R Z541 u67 67) u107 107)⟩,⟨(R u71 Z749 71),Z1591,Z3324,(R u71 Z749 71)⟩,⟨Z892,(R u37 Z1906 37),Z3594,Z892⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z952,Z2117,Z3689⟩,⟨Z440,(R u120 Z1215 120),(R Z2485 u128 128),Z3951⟩,⟨(R Z598 u92 92),(R Z1499 u125 125),(R u57 Z2922 57),(R Z598 u92 92)⟩,⟨Z791,(R Z1631 u28 28),Z3432,Z791⟩⟩,⟨⟨Z154,Z997,(R (R u43 Z2195 43) u44 44),Z3756⟩,⟨Z469,(R u121 Z1265 121),Z2594,(R (R Z4062 u60 60) u124 124)⟩,⟨Z656,(R u126 Z1539 126),(R u57 Z3014 57),Z656⟩,⟨(R u1 Z821 1),(R u50 Z1732 50),Z3503,(R u1 Z821 1)⟩⟩,⟨⟨(R Z189 u67 67),(R (R (R Z1074 u69 69) u86 86) u117 117),Z2329,Z3791⟩,⟨Z491,(R (R Z1314 u28 28) u58 58),(R u50 Z2650 50),Z491⟩,⟨(R u7 Z716 7),Z1569,Z3236,(R u7 Z716 7)⟩,⟨(R u22 Z869 22),Z1846,Z3568,(R u22 Z869 22)⟩⟩,⟨⟨(R u7 Z340 7),(R u71 Z1161 71),Z2392,Z3866⟩,⟨(R (R Z569 u28 28) u44 44),(R (R Z1389 u92 92) u123 123),(R (R Z2830 u39 39) u56 56),(R (R Z569 u28 28) u44 44)⟩,⟨Z761,Z1597,Z3333,Z761⟩,⟨Z917,Z2011,Z3614,Z917⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z964 u67 67),(R (R Z2141 u44 44) u58 58),Z3710⟩,⟨Z450,(R u120 Z1227 120),(R u57 (R u50 Z2493 50) 57),Z3963⟩,⟨Z605,Z1503,(R u57 Z2926 57),Z605⟩,⟨Z797,(R Z1653 u92 92),Z3439,Z797⟩⟩,⟨⟨Z161,Z1008,Z2267,Z3762⟩,⟨Z476,(R u121 Z1274 121),Z2616,Z4072⟩,⟨Z670,Z1553,(R u57 Z3123 57),Z670⟩,⟨(R u65 Z840 65),Z1765,Z3510,(R u65 Z840 65)⟩⟩,⟨⟨(R u22 Z264 22),(R (R u22 Z1102 22) u54 54),Z2347,Z3820⟩,⟨(R u43 Z500 43),(R (R Z1336 u92 92) u122 122),(R u120 Z2679 120),(R u43 Z500 43)⟩,⟨Z728,Z1582,(R (R (R Z3260 u123 123) u125 125) u128 128),Z728⟩,⟨(R u50 (R u22 Z877 22) 50),Z1851,Z3574,(R u50 (R u22 Z877 22) 50)⟩⟩,⟨⟨(R u71 Z367 71),(R u71 Z1172 71),(R u109 Z2424 109),Z3881⟩,⟨Z573,(R Z1393 u123 123),Z2850,Z573⟩,⟨Z770,Z1605,Z3339,Z770⟩,⟨Z924,(R (R Z2034 u39 39) u56 56),Z3619,Z924⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z940 u3 3),Z2064,Z3658⟩,⟨(R u1 Z395 1),(R u22 Z1184 22),(R Z2457 u44 44),Z3886⟩,⟨Z581,Z1470,(R u120 Z2892 120),Z581⟩,⟨Z775,Z1615,Z3384,Z775⟩⟩,⟨⟨(R u65 Z68 65),Z977,(R Z2166 u122 122),Z3718⟩,⟨Z455,(R u57 Z1244 57),(R (R (R Z2537 u97 97) u114 114) u117 117),Z4019⟩,⟨Z631,Z1512,(R u121 Z2943 121),Z631⟩,⟨Z803,(R (R Z1658 u92 92) u128 128),Z3456,Z803⟩⟩,⟨⟨Z181,(R Z1022 u92 92),(R u109 (R u101 Z2304 101) 109),Z3778⟩,⟨Z481,Z1282,Z2639,(R (R Z4150 u60 60) u124 124)⟩,⟨Z695,Z1559,Z3219,Z695⟩,⟨(R u65 Z853 65),Z1818,Z3530,(R u65 Z853 65)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u7 Z1139 7),(R u126 (R u109 Z2365 109) 126),Z3830⟩,⟨Z520,(R Z1363 u28 28),(R u37 Z2716 37),Z520⟩,⟨(R u71 Z742 71),Z1588,Z3319,(R u71 Z742 71)⟩,⟨(R u50 (R u22 Z882 22) 50),Z1869,Z3589,(R u50 (R u22 Z882 22) 50)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z947,(R u121 (R u109 Z2096 109) 121),Z3670⟩,⟨(R u65 Z421 65),(R u22 Z1196 22),Z2479,Z3944⟩,⟨(R Z595 u92 92),(R Z1496 u125 125),(R u57 Z2919 57),(R Z595 u92 92)⟩,⟨Z787,(R Z1628 u28 28),Z3390,Z787⟩⟩,⟨⟨Z141,Z993,(R (R u43 Z2191 43) u44 44),Z3724⟩,⟨Z459,(R u57 Z1251 57),(R (R u50 Z2565 50) u58 58),Z4045⟩,⟨Z652,(R u126 Z1530 126),(R u57 (R u43 Z3011 43) 57),Z652⟩,⟨Z808,(R u50 Z1728 50),Z3477,Z808⟩⟩,⟨⟨Z185,(R u22 Z1032 22),(R u109 (R u101 Z2317 101) 109),Z3784⟩,⟨Z486,(R (R Z1311 u28 28) u58 58),(R Z2645 u123 123),Z486⟩,⟨Z702,Z1564,Z3233,Z702⟩,⟨(R u22 Z865 22),(R Z1839 u44 44),Z3563,(R u22 Z865 22)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u7 Z1149 7),Z2382,Z3841⟩,⟨(R (R Z545 u67 67) u107 107),Z1381,Z2821,(R (R Z545 u67 67) u107 107)⟩,⟨(R u71 Z751 71),Z1592,Z3327,(R u71 Z751 71)⟩,⟨Z904,(R u37 Z1907 37),Z3596,Z904⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z954,Z2126,Z3690⟩,⟨Z441,(R u120 Z1217 120),(R Z2487 u128 128),Z3953⟩,⟨Z599,Z1500,(R u57 Z2923 57),Z599⟩,⟨Z794,(R Z1632 u28 28),Z3433,Z794⟩⟩,⟨⟨Z155,Z999,Z2260,Z3758⟩,⟨Z470,(R u121 Z1268 121),Z2604,Z4064⟩,⟨Z657,(R u126 Z1542 126),(R u57 (R u43 Z3015 43) 57),Z657⟩,⟨(R u1 Z823 1),Z1753,Z3505,(R u1 Z823 1)⟩⟩,⟨⟨(R Z191 u67 67),(R u22 Z1079 22),Z2340,Z3792⟩,⟨Z493,Z1319,(R u50 Z2651 50),Z493⟩,⟨(R u7 Z719 7),Z1579,Z3237,(R u7 Z719 7)⟩,⟨(R u50 Z873 50),Z1847,Z3569,(R u50 Z873 50)⟩⟩,⟨⟨(R u7 Z341 7),(R u71 Z1163 71),(R u43 Z2401 43),Z3868⟩,⟨(R (R Z570 u28 28) u44 44),(R (R Z1390 u92 92) u123 123),(R u120 Z2837 120),(R (R Z570 u28 28) u44 44)⟩,⟨Z764,Z1598,Z3335,Z764⟩,⟨Z919,Z2022,Z3615,Z919⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z966 u67 67),(R Z2142 u58 58),Z3712⟩,⟨Z451,(R u120 Z1228 120),(R u57 (R u50 Z2497 50) 57),Z3964⟩,⟨(R Z620 u5 5),(R u22 Z1505 22),(R u57 Z2927 57),(R Z620 u5 5)⟩,⟨Z798,(R (R Z1654 u92 92) u128 128),Z3443,Z798⟩⟩,⟨⟨(R Z162 u3 3),(R Z1017 u92 92),(R (R Z2270 u107 107) u124 124),Z3763⟩,⟨Z477,(R u121 Z1276 121),Z2618,Z4074⟩,⟨Z673,Z1554,(R u126 (R u118 Z3204 118) 126),Z673⟩,⟨(R u65 Z843 65),(R u43 Z1773 43),Z3512,(R u65 Z843 65)⟩⟩,⟨⟨(R u22 Z267 22),Z1129,(R (R Z2353 u45 45) u62 62),Z3821⟩,⟨(R u43 Z503 43),(R (R Z1337 u92 92) u122 122),(R u120 Z2680 120),(R u43 Z503 43)⟩,⟨(R u71 Z733 71),Z1583,(R (R Z3262 u123 123) u128 128),(R u71 Z733 71)⟩,⟨Z878,Z1853,Z3575,Z878⟩⟩,⟨⟨(R u71 Z368 71),(R u71 Z1175 71),(R (R Z2433 u103 103) u107 107),Z3882⟩,⟨Z574,Z1447,(R (R Z2858 u103 103) u117 117),Z574⟩,⟨Z771,Z1606,Z3341,Z771⟩,⟨Z926,(R u120 Z2054 120),Z3620,Z926⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2202838 ok2202838)
