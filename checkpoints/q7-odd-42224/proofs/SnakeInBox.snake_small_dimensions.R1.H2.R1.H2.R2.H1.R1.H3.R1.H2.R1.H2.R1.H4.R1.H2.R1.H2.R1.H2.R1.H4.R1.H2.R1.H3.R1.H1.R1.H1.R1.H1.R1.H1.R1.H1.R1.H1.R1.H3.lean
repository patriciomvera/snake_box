import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2478461 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539315) (lf 57349) (lf 57349)) (lf 32438613270563) (lf 5436448837) (lf 16175177905)) (node (node (lf 1187975) (lf 13087473688) (lf 1187975) (lf 1187975)) (lf 11215908654132681342992) (lf 9076770979996205891734) (lf 1711436585126035516)) (node (node (lf 153933305790472) (lf 139649520484396) (lf 153933305790472) (lf 153933305790472)) (lf 94905178124558541550600218) (lf 1843297) (lf 3375385)) (node (node (lf 1351717) (lf 16913031292) (lf 1351717) (lf 1351717)) (lf 46734143692805) (lf 132506789388489) (lf 3424585))) (node (node (node (lf 2483101701) (lf 3473791) (lf 2483101701) (lf 2483101701)) (lf 1417261) (lf 647239) (lf 2056403)) (node (node (lf 5436088337) (lf 12483526714) (lf 5436088337) (lf 5436088337)) (lf 3959840803) (lf 9150562459341049888920) (lf 17114833121)) (node (node (lf 10805813403) (lf 139650191573046) (lf 10805813403) (lf 10805813403)) (lf 35738356244511) (lf 15772475619) (lf 3178789)) (node (node (lf 11342749829) (lf 15033172047) (lf 11342749829) (lf 11342749829)) (lf 8412670172895966150788) (lf 109412288176133265261609002) (lf 3424597))) (node (node (node (lf 581639) (lf 12886007872) (lf 581639) (lf 581639)) (lf 1062946280693907596) (lf 8855446076609906966672) (lf 16712130793)) (node (node (lf 10403111059) (lf 94569274638376) (lf 10403111059) (lf 10403111059)) (lf 30239992635415) (lf 68725987057755) (lf 1144052860462170304)) (node (node (lf 86441664369572614550798358) (lf 12885450816) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115691405471) (lf 1044961022799544484) (lf 3359023)) (node (node (lf 88859811084653856798556166) (lf 126458065109076) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 44535120437257) (lf 132507057873069) (lf 3342687))) (node (node (node (lf 6198790635083801870468) (lf 15436144742) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 16040468655) (lf 186922681647172) (lf 8523833403)) (node (node (lf 47830433718291) (lf 100067101294636) (lf 47830433718291) (lf 47830433718291)) (lf 101717107875993) (lf 69825498701915) (lf 3547567)) (node (node (lf 123705863954589) (lf 1597519) (lf 123705863954589) (lf 123705863954589)) (lf 1441187619047604256) (lf 9076870067985174806694) (lf 3277119)) (node (node (lf 57727112241161) (lf 139653010145376) (lf 57727112241161) (lf 57727112241161)) (lf 876621) (lf 69826438324327) (lf 3424615)))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 1106053) (lf 1106053)) (lf 10994736874783114616866) (lf 7315497029) (lf 1007715)) (node (node (lf 1302663) (lf 116558433779736) (lf 1302663) (lf 1302663)) (lf 132503030849705) (lf 136903762043093) (lf 139105000063196)) (node (node (lf 119307280507017) (lf 13087719478) (lf 119307280507017) (lf 119307280507017)) (lf 1126004372998078618) (lf 1585320401457250336) (lf 3490073)) (node (node (lf 24741763391493) (lf 13893173320) (lf 24741763391493) (lf 24741763391493)) (lf 55531042021381) (lf 128108474212521) (lf 3195211))) (node (node (node (lf 4630814725) (lf 10201653272) (lf 4630814725) (lf 4630814725)) (lf 59927477755949) (lf 1695943) (lf 1728691)) (node (node (lf 14026940553) (lf 13423050824) (lf 14026940553) (lf 14026940553)) (lf 1466531) (lf 6241869851) (lf 17114734817)) (node (node (lf 14832345229) (lf 109963645616186) (lf 14832345229) (lf 14832345229)) (lf 69823350956087) (lf 1876069) (lf 3375401)) (node (node (lf 125905692565637) (lf 15436734566) (lf 125905692565637) (lf 125905692565637)) (lf 98531217785703672605851654) (lf 16040943787) (lf 3359063))) (node (node (node (lf 1630343) (lf 13422362631) (lf 1630343) (lf 1630343)) (lf 3288719403) (lf 5704933395) (lf 136905775325369)) (node (node (lf 1286291) (lf 11274838056) (lf 1286291) (lf 1286291)) (lf 1396146124410372118) (lf 68725987057741) (lf 1135043461647171776)) (node (node (lf 14966579355) (lf 13893107776) (lf 14966579355) (lf 14966579355)) (lf 140200551866543) (lf 61029942616103) (lf 3408183)) (node (node (lf 127005875314855) (lf 139652204838996) (lf 127005875314855) (lf 127005875314855)) (lf 12101532530700077023240) (lf 139104396091621) (lf 3473761))) (node (node (node (lf 1207006482650996740) (lf 2031751) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 12819226791) (lf 14564368581) (lf 17114816747)) (node (node (lf 84023517438318590189256710) (lf 13087637548) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12953526425) (lf 69825364451415) (lf 3326221)) (node (node (lf 8265006124671490523280) (lf 14362001475) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 565315) (lf 57731273269289) (lf 3408193)) (node (node (lf 10920688686960707141640) (lf 139653278580836) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 12175328519692063703106) (lf 132507192090855) (lf 3228009)))) (node (node (node (node (lf 1204359) (lf 3441021) (lf 1204359) (lf 1204359)) (lf 102816082665643) (lf 14027432133) (lf 811059)) (node (node (lf 1695919) (lf 126454038577176) (lf 1695919) (lf 1695919)) (lf 132504104607917) (lf 136903762043033) (lf 1720444884832075870)) (node (node (lf 1270064574955216914) (lf 116560447045686) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 68723839311931) (lf 6913040483) (lf 3277083)) (node (node (lf 95119098552483) (lf 16107765832) (lf 95119098552483) (lf 95119098552483)) (lf 112713432342661) (lf 136904835670185) (lf 3342667))) (node (node (node (lf 13221601413) (lf 11275395112) (lf 13221601413) (lf 13221601413)) (lf 90673421238059478307651596) (lf 53331750395977) (lf 16712130775)) (node (node (lf 7674638256168252833928) (lf 14362574934) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12282388627) (lf 14832853147) (lf 16980582625)) (node (node (lf 2214846487) (lf 117660227125306) (lf 2214846487) (lf 2214846487)) (lf 34638576148511) (lf 59930162274341) (lf 3522857)) (node (node (lf 30239321546787) (lf 2031823) (lf 30239321546787) (lf 30239321546787)) (lf 8486430125394151096454) (lf 68726792478821) (lf 3490135))) (node (node (node (lf 22541666230281) (lf 14227767303) (lf 22541666230281) (lf 22541666230281)) (lf 4228243499) (lf 14295916691) (lf 1121531562716496056)) (node (node (lf 1253509) (lf 116559507521576) (lf 1253509) (lf 1253509)) (lf 9076653869361651925142) (lf 123709890863261) (lf 3227907)) (node (node (lf 1318945) (lf 125357211287616) (lf 1318945) (lf 1318945)) (lf 9371810785588751483038) (lf 13208337187768711561254) (lf 3522871)) (node (node (lf 8486285992611741450374) (lf 16644751446) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 7969930299079227113608) (lf 139104396091565) (lf 3375461))) (node (node (node (lf 112711552966797) (lf 17046757502) (lf 112711552966797) (lf 112711552966797)) (lf 26941189365801) (lf 1540282755446358086) (lf 16846119099)) (node (node (lf 118209782145171) (lf 116559775957036) (lf 118209782145171) (lf 118209782145171)) (lf 16711622809) (lf 105785658228184424664121374) (lf 3260687)) (node (node (lf 87650737709102135901454371) (lf 15302418532) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1614019) (lf 136904835916005) (lf 3547567)) (node (node (lf 10920940892388331913224) (lf 139653412798566) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 1925325) (lf 9372026984762365821102) (lf 3260783)))) (node (node (node (node (lf 1597603) (lf 3359103) (lf 1597603) (lf 1597603)) (lf 102816082649251) (lf 15906611405) (lf 2023651)) (node (node (lf 2214731785) (lf 139648178307096) (lf 2214731785) (lf 2214731785)) (lf 8855301943827497287824) (lf 136904298930377) (lf 17114718399)) (node (node (lf 120409073885339) (lf 126456051843126) (lf 120409073885339) (lf 120409073885339)) (lf 1423205656064114732) (lf 7181459491) (lf 3391779)) (node (node (lf 125905692565667) (lf 14227767375) (lf 125905692565667) (lf 125905692565667)) (lf 125908377247941) (lf 7315742819) (lf 3211601))) (node (node (node (lf 1105927) (lf 12214919222) (lf 1105927) (lf 1105927)) (lf 130303739076749) (lf 132505178579145) (lf 17114783927)) (node (node (lf 10109185075051814371347) (lf 1966236) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 1515685) (lf 14698569883) (lf 16712081633)) (node (node (lf 6375596059) (lf 16107651130) (lf 6375596059) (lf 6375596059)) (lf 69823216672799) (lf 13134568224772871192612) (lf 3391789)) (node (node (lf 56628540153895) (lf 17047347326) (lf 56628540153895) (lf 56628540153895)) (lf 57729259987013) (lf 68726792233005) (lf 3211615))) (node (node (node (lf 79791760605864921497911300) (lf 15033171975) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7449600047) (lf 1744981) (lf 8389615707)) (node (node (lf 1745029) (lf 16107503656) (lf 1745029) (lf 1745029)) (lf 12953526455) (lf 9298167940976811344028) (lf 3350935)) (node (node (lf 35736342700049) (lf 138551351017536) (lf 35736342700049) (lf 35736342700049)) (lf 35738356260897) (lf 9076870068535266394278) (lf 3522875)) (node (node (lf 26940786663461) (lf 126458870415456) (lf 26940786663461) (lf 26940786663461)) (lf 8560262142083443753096) (lf 130307497500845) (lf 3506533))) (node (node (node (lf 647185) (lf 100065759117336) (lf 647185) (lf 647185)) (lf 26941055115281) (lf 119311441649815) (lf 1711436586065690716)) (node (node (lf 1253401) (lf 126455380754476) (lf 1253401) (lf 1253401)) (lf 1531963) (lf 140202833862871) (lf 3211543)) (node (node (lf 15235063971) (lf 1966275) (lf 15235063971) (lf 15235063971)) (lf 1613893) (lf 132506789404841) (lf 3227975)) (node (node (lf 8560118009301034123400) (lf 16913465468) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1925315) (lf 16175194321) (lf 3482023))))) (node (node (node (node (node (lf 155655) (lf 3252619) (lf 155655) (lf 155655)) (lf 58826892337187) (lf 6241787981) (lf 16175145169)) (node (node (lf 1302673) (lf 109961363914776) (lf 1302673) (lf 1302673)) (lf 97318524526761) (lf 9076798002144061472918) (lf 16980599021)) (node (node (lf 1261025489527685128) (lf 102266795671606) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 94905178124557991190806554) (lf 53332690051153) (lf 3408153)) (node (node (lf 24741763391523) (lf 17046683715) (lf 24741763391523) (lf 24741763391523)) (lf 55530236715013) (lf 132506789388457) (lf 3457353))) (node (node (node (lf 4630585349) (lf 3506559) (lf 4630585349) (lf 4630585349)) (lf 59926672416811) (lf 778319) (lf 2056371)) (node (node (lf 5436219409) (lf 12886179904) (lf 5436219409) (lf 5436219409)) (lf 3959840787) (lf 9150593986187708924056) (lf 17114800369)) (node (node (lf 10537361549) (lf 105565599039546) (lf 10537361549) (lf 10537361549)) (lf 69823350956091) (lf 15504007331) (lf 3211559)) (node (node (lf 15369314469) (lf 15034081376) (lf 15369314469) (lf 15369314469)) (lf 1630279) (lf 16040960235) (lf 3473749))) (node (node (node (lf 1122439) (lf 1597447) (lf 1122439) (lf 1122439)) (lf 1062944631225090188) (lf 1728595) (lf 16712130777)) (node (node (lf 14161207443) (lf 100066832859176) (lf 14161207443) (lf 14161207443)) (lf 34638307581975) (lf 68725718605909) (lf 1144052860462039232)) (node (node (lf 12819112095) (lf 13087801408) (lf 12819112095) (lf 12819112095)) (lf 105015911309487) (lf 1062975421309026468) (lf 3178801)) (node (node (lf 100616656707747) (lf 16107864148) (lf 100616656707747) (lf 100616656707747)) (lf 57729796874249) (lf 139104127639781) (lf 3375457))) (node (node (node (lf 7379382255801213173892) (lf 1966087) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11745452199) (lf 1531274456545771588) (lf 16980599019)) (node (node (lf 30238650343447) (lf 102266124582956) (lf 30238650343447) (lf 30238650343447)) (lf 136901614297257) (lf 69825498701911) (lf 3178761)) (node (node (lf 123705863938193) (lf 1695939) (lf 123705863938193) (lf 123705863938193)) (lf 1441187618913386528) (lf 1908841) (lf 3326271)) (node (node (lf 26940786647049) (lf 16107995236) (lf 26940786647049) (lf 26940786647049)) (lf 745551) (lf 69826438324271) (lf 3457383)))) (node (node (node (node (lf 1204357) (lf 3375485) (lf 1204357) (lf 1204357)) (lf 10994736881380318609451) (lf 5167947789) (lf 1007699)) (node (node (lf 1433735) (lf 117657945423896) (lf 1433735) (lf 1433735)) (lf 97318390276241) (lf 123709622509769) (lf 2089087)) (node (node (lf 14563877001) (lf 109963377180726) (lf 14563877001) (lf 14563877001)) (lf 1126004372998013082) (lf 1585320401323032608) (lf 3522841)) (node (node (lf 55528357437477) (lf 116561655005256) (lf 55528357437477) (lf 55528357437477)) (lf 97926681079912863791333380) (lf 136905372803273) (lf 3244363))) (node (node (node (lf 1122437) (lf 1277959) (lf 1122437) (lf 1122437)) (lf 59927477723173) (lf 1827023) (lf 1126035161941164210)) (node (node (lf 11879587985) (lf 1278031) (lf 11879587985) (lf 11879587985)) (lf 1466515) (lf 6376087579) (lf 17114734785)) (node (node (lf 990879889489084556) (lf 12482895930) (lf 990879889489084556) (lf 990879889489084556)) (lf 69823350956079) (lf 57731139264581) (lf 3408169)) (node (node (lf 15369281669) (lf 1966159) (lf 15369281669) (lf 15369281669)) (lf 98531217821735768159698950) (lf 15772442795) (lf 3408215))) (node (node (node (lf 1122313) (lf 13422878792) (lf 1122313) (lf 1122313)) (lf 3288719399) (lf 6107619411) (lf 16712016089)) (node (node (lf 1745043) (lf 13087604776) (lf 1745043) (lf 1745043)) (lf 1396149973036613654) (lf 68725718556749) (lf 3162371)) (node (node (lf 12819095703) (lf 116561118134336) (lf 12819095703) (lf 12819095703)) (lf 140200551866527) (lf 61029808136231) (lf 3424567)) (node (node (lf 127005338427555) (lf 123159664394326) (lf 127005338427555) (lf 127005338427555)) (lf 12101532530700077006856) (lf 132507057823949) (lf 3490145))) (node (node (node (lf 95118293082253) (lf 16912449543) (lf 95118293082253) (lf 95118293082253)) (lf 16040452263) (lf 990910679573217476) (lf 17114816731)) (node (node (lf 84023517546408279781031942) (lf 109962706092076) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 16711688377) (lf 52232909938719) (lf 3162383)) (node (node (lf 1335331) (lf 14362894422) (lf 1335331) (lf 1335331)) (lf 581699) (lf 57731139051561) (lf 3440961)) (node (node (lf 10920940892388331929636) (lf 16108011622) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 1695949) (lf 140203907735787) (lf 3359083)))) (node (node (node (node (lf 1335431) (lf 3473789) (lf 1335431) (lf 1335431)) (lf 102815948431523) (lf 15906513101) (lf 679987)) (node (node (lf 927837191354318982) (lf 16107372568) (lf 927837191354318982) (lf 927837191354318982)) (lf 132503030833297) (lf 136904298930389) (lf 1720444884832075838)) (node (node (lf 102815008792731) (lf 117659958689846) (lf 102815008792731) (lf 102815008792731)) (lf 68723570860077) (lf 7181475939) (lf 3326235)) (node (node (lf 11342749859) (lf 16644636744) (lf 11342749859) (lf 11342749859)) (lf 125908377215173) (lf 8855486620552901755048) (lf 3391821))) (node (node (node (lf 1351813) (lf 11543085063) (lf 1351813) (lf 1351813)) (lf 90673421238057828838834188) (lf 53331750395921) (lf 16712130743)) (node (node (lf 1204243) (lf 15033663584) (lf 1204243) (lf 1204243)) (lf 12550824099) (lf 14967070931) (lf 16980582593)) (node (node (lf 4228128799) (lf 123157785346106) (lf 4228128799) (lf 4228128799)) (lf 69823216705591) (lf 13134568226422340206660) (lf 3195179)) (node (node (lf 56627600613411) (lf 16912449615) (lf 56627600613411) (lf 56627600613411)) (lf 8486466157489704943750) (lf 68726792478765) (lf 3539287))) (node (node (node (lf 40133852274697) (lf 14228185172) (lf 40133852274697) (lf 40133852274697)) (lf 7449468971) (lf 14698602707) (lf 2056315)) (node (node (lf 1745049) (lf 117659019165736) (lf 1745049) (lf 1745049)) (lf 9076626847213796245654) (lf 139103053717709) (lf 3252619)) (node (node (lf 35736342749209) (lf 126456722931776) (lf 35736342749209) (lf 35736342749209)) (lf 9371810785588483047582) (lf 13208364209916567142438) (lf 3359035)) (node (node (lf 8486322024707362447494) (lf 138552827412566) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 8560226109437932765320) (lf 132507057627309) (lf 3391845))) (node (node (node (lf 918828891648401540) (lf 10470227992) (lf 918828891648401540) (lf 918828891648401540)) (lf 35737416622125) (lf 1540282755446358038) (lf 9372081034554964132026)) (node (node (lf 118209782210711) (lf 117659287601196) (lf 118209782210711) (lf 118209782210711)) (lf 136902151184537) (lf 105785658228184424395685918) (lf 3293455)) (node (node (lf 11208532131) (lf 15435874371) (lf 11208532131) (lf 11208532131)) (lf 1630403) (lf 128108608659657) (lf 3178821)) (node (node (lf 8560118009301034123428) (lf 2031856) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1794255) (lf 9372022478413690945710) (lf 3285391)))) (node (node (node (node (lf 873787397950718084) (lf 3383707) (lf 873787397950718084) (lf 873787397950718084)) (lf 129205167022243) (lf 15906480269) (lf 2023635)) (node (node (lf 3288473609) (lf 11275567144) (lf 3288473609) (lf 3288473609)) (lf 3959873587) (lf 136904298930329) (lf 9408965512754617893054)) (node (node (lf 120409073868947) (lf 16107618358) (lf 120409073868947) (lf 120409073868947)) (lf 1564735) (lf 15504023779) (lf 3424547)) (node (node (lf 15369281699) (lf 14228774996) (lf 15369281699) (lf 15369281699)) (lf 125908377182341) (lf 7315742763) (lf 3342673))) (node (node (node (lf 73735) (lf 12482723847) (lf 73735) (lf 73735)) (lf 792728653582860428) (lf 123709085556881) (lf 16577781975)) (node (node (lf 1237139) (lf 2031772) (lf 1237139) (lf 1237139)) (lf 12349489316) (lf 9224371956933029675162) (lf 16712081601)) (node (node (lf 4228112407) (lf 16644522042) (lf 4228112407) (lf 4228112407)) (lf 96114251522628260181950494) (lf 13134568226422339960868) (lf 3440941)) (node (node (lf 56628540137507) (lf 117661971955796) (lf 56628540137507) (lf 56628540137507)) (lf 40136939708425) (lf 13429720636300764741676) (lf 3244383))) (node (node (node (lf 92918464454789) (lf 15033491552) (lf 92918464454789) (lf 92918464454789)) (lf 91277957943850287122169894) (lf 51132995625029) (lf 8389615675)) (node (node (lf 954848893111255172) (lf 16644374568) (lf 954848893111255172) (lf 954848893111255172)) (lf 12416639145) (lf 9298167940976408625308) (lf 3449251)) (node (node (lf 53328528744465) (lf 139650862661696) (lf 53328528744465) (lf 53328528744465)) (lf 35738356162593) (lf 8781695141208057757862) (lf 3195197)) (node (node (lf 22542605918217) (lf 16107962464) (lf 22542605918217) (lf 22542605918217)) (lf 647245) (lf 139104127393965) (lf 3539301))) (node (node (node (lf 647199) (lf 102264782405656) (lf 647199) (lf 647199)) (lf 35737416605713) (lf 9076798002144061571270) (lf 1711436586065690684)) (node (node (lf 18143619768329) (lf 16107536428) (lf 18143619768329) (lf 18143619768329)) (lf 34638710399019) (lf 140202699612375) (lf 3227927)) (node (node (lf 11476983971) (lf 2031683) (lf 11476983971) (lf 11476983971)) (lf 46734412161093) (lf 136904835915977) (lf 3342663)) (node (node (lf 8560118009301034107016) (lf 17047683198) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1925339) (lf 16175194289) (lf 3359091))))) (node (node (node (node (node (lf 286727) (lf 3449251) (lf 286727) (lf 286727)) (lf 58827831877675) (lf 7315529805) (lf 16175145137)) (node (node (lf 1433745) (lf 10201194520) (lf 1433745) (lf 1433745)) (lf 106114751783085) (lf 9076798001593970114710) (lf 16980599005)) (node (node (lf 153933775577096) (lf 105565330604086) (lf 153933775577096) (lf 153933775577096)) (lf 855786745484361882) (lf 1585320401457348688) (lf 3424537)) (node (node (lf 55528088969251) (lf 17047249022) (lf 55528088969251) (lf 55528088969251)) (lf 55531042086981) (lf 136904835899593) (lf 3539273))) (node (node (node (lf 2483134469) (lf 3539327) (lf 2483134469) (lf 2483134469)) (lf 33538393350181) (lf 909391) (lf 1859795)) (node (node (lf 10805715085) (lf 1278019) (lf 10805715085) (lf 10805715085)) (lf 1499315) (lf 1794139) (lf 17114800353)) (node (node (lf 14832345243) (lf 12482797626) (lf 14832345243) (lf 14832345243)) (lf 35738356211759) (lf 15772442787) (lf 3227943)) (node (node (lf 11611185285) (lf 15302516836) (lf 11611185285) (lf 11611185285)) (lf 56630687899719) (lf 15906726059) (lf 3490133))) (node (node (node (lf 1237127) (lf 1105987) (lf 1237127) (lf 1237127)) (lf 1062946280693858444) (lf 5839167571) (lf 16712130745)) (node (node (lf 14161240211) (lf 102265856147496) (lf 14161240211) (lf 14161240211)) (lf 1396149973036711974) (lf 53332555767885) (lf 1144052859925168320)) (node (node (lf 10671579287) (lf 109964048269376) (lf 10671579287) (lf 10671579287)) (lf 105015911309471) (lf 1062977070777794724) (lf 3309873)) (node (node (lf 127004935774371) (lf 16644735060) (lf 127004935774371) (lf 127004935774371)) (lf 12101532530700077023300) (lf 130307900350637) (lf 3408225))) (node (node (node (lf 1155085) (lf 1966215) (lf 1155085) (lf 1155085)) (lf 12819226795) (lf 186923151433796) (lf 16980599003)) (node (node (lf 47830836387863) (lf 105564659515436) (lf 47830836387863) (lf 47830836387863)) (lf 136901614297241) (lf 53332690001951) (lf 3178765)) (node (node (lf 8265006124671624773784) (lf 14227767363) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 12953575609) (lf 57731273498697) (lf 3350935)) (node (node (lf 57727112224777) (lf 16644866148) (lf 57727112224777) (lf 57727112224777)) (lf 876623) (lf 69826438291503) (lf 3506535)))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 1335429) (lf 1335429)) (lf 10994736881380318601250) (lf 7315628109) (lf 1007667)) (node (node (lf 1433759) (lf 123155503644696) (lf 1433759) (lf 1433759)) (lf 132503030833321) (lf 136904298930391) (lf 69827243663455)) (node (node (lf 1269787) (lf 12214460470) (lf 1269787) (lf 1269787)) (lf 1126002723126591642) (lf 8302034753247350751392) (lf 3195163)) (node (node (lf 55528088969221) (lf 117661166649416) (lf 55528088969221) (lf 55528088969221)) (lf 117111747322053) (lf 136905372803241) (lf 3260747))) (node (node (node (lf 11074084997) (lf 1278087) (lf 11074084997) (lf 11074084997)) (lf 90671650296583557193433100) (lf 1958095) (lf 17114800375)) (node (node (lf 14027071633) (lf 1695900) (lf 14027071633) (lf 14027071633)) (lf 12550856883) (lf 104576584825608357357961242) (lf 17114603713)) (node (node (lf 1302559) (lf 13893058618) (lf 1302559) (lf 1302559)) (lf 69823350956063) (lf 59930430971973) (lf 3424553)) (node (node (lf 8412490009117514285188) (lf 1966287) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 127008023060679) (lf 9224444023324234498218) (lf 3424599))) (node (node (node (lf 22541666164741) (lf 1105999) (lf 22541666164741) (lf 22541666164741)) (lf 4228259887) (lf 5839151123) (lf 16712016057)) (node (node (lf 1286297) (lf 109962437656616) (lf 1286297) (lf 1286297)) (lf 7010591510958326464662) (lf 139103053766869) (lf 3187075)) (node (node (lf 14966579351) (lf 117660629778496) (lf 14966579351) (lf 14966579351)) (lf 140200551833775) (lf 13208364209916567371846) (lf 3473719)) (node (node (lf 127005875298467) (lf 126458199326806) (lf 127005875298467) (lf 127005875298467)) (lf 119310502109321) (lf 132507057823917) (lf 3514795))) (node (node (node (lf 95118293049477) (lf 16912539772) (lf 95118293049477) (lf 95118293049477)) (lf 16040583343) (lf 1761367) (lf 17114816699)) (node (node (lf 118209782161559) (lf 11543371820) (lf 118209782161559) (lf 118209782161559)) (lf 12416524441) (lf 69825364418591) (lf 3211535)) (node (node (lf 2617548835) (lf 15033172035) (lf 2617548835) (lf 2617548835)) (lf 680003) (lf 1621353596925313064) (lf 3506497)) (node (node (lf 10920940888539839889416) (lf 16644882534) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 1679555) (lf 140203907735783) (lf 3309933)))) (node (node (node (node (lf 1335443) (lf 3506557) (lf 1335443) (lf 1335443)) (lf 129204227498147) (lf 15906480325) (lf 1666398938913718322)) (node (node (lf 1187857) (lf 16644243480) (lf 1187857) (lf 1187857)) (lf 132503030800529) (lf 136903762026697) (lf 1720444884831944766)) (node (node (lf 120407194837147) (lf 123157516910646) (lf 120407194837147) (lf 120407194837147)) (lf 68723839311917) (lf 6778806307) (lf 3522847)) (node (node (lf 125905424130211) (lf 138551887888456) (lf 125905424130211) (lf 125905424130211)) (lf 117111478853765) (lf 1925227) (lf 3457357))) (node (node (node (lf 1613957) (lf 11543830572) (lf 1613957) (lf 1613957)) (lf 90673421238059478307602444) (lf 53331750363153) (lf 17114783975)) (node (node (lf 1812127763) (lf 15302099044) (lf 1812127763) (lf 1812127763)) (lf 12550824083) (lf 16846151899) (lf 16980517089)) (node (node (lf 6375612447) (lf 125356808634426) (lf 6375612447) (lf 6375612447)) (lf 69823216705567) (lf 13134568226422340206628) (lf 3309867)) (node (node (lf 30239724216359) (lf 16913129596) (lf 30239724216359) (lf 30239724216359)) (lf 1646665) (lf 68726792429645) (lf 3359067))) (node (node (node (lf 40134926016521) (lf 14362001415) (lf 40134926016521) (lf 40134926016521)) (lf 4228243495) (lf 14430134419) (lf 8523849851)) (node (node (lf 1286277) (lf 123156577386536) (lf 1286277) (lf 1286277)) (lf 9076653869361651826838) (lf 121510330736797) (lf 3285391)) (node (node (lf 53328528793625) (lf 16107700288) (lf 53328528793625) (lf 53328528793625)) (lf 1581121) (lf 13208364209366475784230) (lf 3391803)) (node (node (lf 8486322024707295297670) (lf 139652339056726) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 8560262138234951729288) (lf 139104127590605) (lf 3424613))) (node (node (node (lf 253969) (lf 92369177608216) (lf 253969) (lf 253969)) (lf 35737416622121) (lf 1540278906820018198) (lf 2072701)) (node (node (lf 6715326495144419672198) (lf 123156845821996) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 136901614182553) (lf 105785658223678075989245982) (lf 3326223)) (node (node (lf 11476967587) (lf 15436636262) (lf 11476967587) (lf 11476967587)) (lf 1728707) (lf 136905372803303) (lf 3227973)) (node (node (lf 8560081976655523119240) (lf 16913399932) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1925327) (lf 16175194349) (lf 3309935)))) (node (node (node (node (lf 1089541) (lf 3408255) (lf 1089541) (lf 1089541)) (lf 1053937981860438178) (lf 8707854109071898083468) (lf 2023603)) (node (node (lf 5435957257) (lf 11544002604) (lf 5435957257) (lf 5435957257)) (lf 3691405347) (lf 136903761928345) (lf 17114833145)) (node (node (lf 981871590655615122) (lf 16644489270) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738356244535) (lf 15772459235) (lf 3506467)) (node (node (lf 11611218085) (lf 14362001487) (lf 11611218085) (lf 11611218085)) (lf 7822338331541218279556) (lf 7449960547) (lf 3375445))) (node (node (node (lf 188423) (lf 12483354682) (lf 188423) (lf 188423)) (lf 1062946280693907620) (lf 132506252353737) (lf 16577781943)) (node (node (lf 1269907) (lf 16912711804) (lf 1269907) (lf 1269907)) (lf 1499191) (lf 1810525) (lf 16711950529)) (node (node (lf 6375596055) (lf 138550948364346) (lf 6375596055) (lf 6375596055)) (lf 106115691405495) (lf 1062977070778040516) (lf 3457325)) (node (node (lf 56628540203047) (lf 123159530176596) (lf 56628540203047) (lf 56628540203047)) (lf 44535120453641) (lf 132507057873125) (lf 3277151))) (node (node (node (lf 110512261111941) (lf 15301927012) (lf 110512261111941) (lf 110512261111941)) (lf 11879702695) (lf 1531274456545771588) (lf 8523833451)) (node (node (lf 1237015) (lf 138549740404776) (lf 1237015) (lf 1237015)) (lf 12416639129) (lf 1826911) (lf 3482023)) (node (node (lf 53330676293657) (lf 13422362691) (lf 53330676293657) (lf 53330676293657)) (lf 1441187619047702576) (lf 9076843046387410583718) (lf 3277117)) (node (node (lf 26940786663433) (lf 16644833376) (lf 26940786663433) (lf 26940786663433)) (lf 630851) (lf 9298226494919463764140) (lf 3359079))) (node (node (node (lf 647215) (lf 105563317338136) (lf 647215) (lf 647215)) (lf 35737416572945) (lf 8191327264458147414166) (lf 1711436586065559612)) (node (node (lf 1261025489527685128) (lf 16644407340) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 94905178124558541550665770) (lf 140202699612319) (lf 3277079)) (node (node (lf 15235113123) (lf 2031811) (lf 15235113123) (lf 15235113123)) (lf 55530505183301) (lf 136904835915945) (lf 3375433)) (node (node (lf 1400875) (lf 139654889193596) (lf 1400875) (lf 1400875)) (lf 1053962173398220994) (lf 16175177961) (lf 3391859))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3187075) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 32438747488291) (lf 6241755205) (lf 8892402629997261095088)) (node (node (lf 1695889) (lf 13892780056) (lf 1695889) (lf 1695889)) (lf 132503030849709) (lf 119311441764553) (lf 16980484317)) (node (node (lf 14563877015) (lf 12214362166) (lf 14563877015) (lf 14563877015)) (lf 1126004372998078634) (lf 1585320401457348640) (lf 3473689)) (node (node (lf 55528357404707) (lf 13422420040) (lf 55528357404707) (lf 55528357404707)) (lf 46734412128261) (lf 136904835899561) (lf 3162443))) (node (node (node (lf 4630618117) (lf 10200743943) (lf 4630618117) (lf 4630618117)) (lf 33538393350157) (lf 1712335) (lf 1859763)) (node (node (lf 11879456905) (lf 1597596) (lf 11879456905) (lf 11879456905)) (lf 1532083) (lf 6376104027) (lf 17114800321)) (node (node (lf 10805813389) (lf 13087752250) (lf 10805813389) (lf 10805813389)) (lf 35738356211743) (lf 8634112179769926238370) (lf 3326247)) (node (node (lf 15369347237) (lf 15435874383) (lf 15369347237) (lf 15369347237)) (lf 98530627489893313900199942) (lf 16846282987) (lf 3539285))) (node (node (node (lf 1368199) (lf 1597575) (lf 1368199) (lf 1368199)) (lf 1433647) (lf 6107603027) (lf 136905775456441)) (node (node (lf 1253523) (lf 105564391079976) (lf 1253523) (lf 1253523)) (lf 1396149973036711958) (lf 68725987057749) (lf 1144050660901912768)) (node (node (lf 12819095707) (lf 12885549120) (lf 12819095707) (lf 12819095707)) (lf 140200551866551) (lf 1892455) (lf 3359031)) (node (node (lf 100617059377319) (lf 138552693194836) (lf 100617059377319) (lf 100617059377319)) (lf 12101532526851584983048) (lf 139104127639725) (lf 3440993))) (node (node (node (lf 24740152582149) (lf 2031623) (lf 24740152582149) (lf 24740152582149)) (lf 16040452267) (lf 119311307530437) (lf 16980598971)) (node (node (lf 47832447000599) (lf 11543273516) (lf 47832447000599) (lf 47832447000599)) (lf 12953526441) (lf 69825498701855) (lf 3244301)) (node (node (lf 8265006124671624741008) (lf 14228676692) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 1597507) (lf 57731273498665) (lf 3375425)) (node (node (lf 57727649128457) (lf 138553766936676) (lf 57727649128457) (lf 57727649128457)) (lf 876635) (lf 13503516619794991923246) (lf 3539303)))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 1597573) (lf 1597573)) (lf 96218878664867) (lf 100344827939109294114897932) (lf 811091)) (node (node (lf 1695903) (lf 125354526933016) (lf 1695903) (lf 1695903)) (lf 106114751766673) (lf 136903762043081) (lf 69826438225983)) (node (node (lf 1270046982769172498) (lf 13893025846) (lf 1270046982769172498) (lf 1270046982769172498)) (lf 35738222026797) (lf 1859683) (lf 3244315)) (node (node (lf 10773348923200854310916) (lf 123158724870216) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 125907840344261) (lf 132506789159081) (lf 3293515))) (node (node (node (lf 13221568645) (lf 11274616839) (lf 13221568645) (lf 13221568645)) (lf 90673421238059478307651620) (lf 1712209) (lf 16712130791)) (node (node (lf 14027202705) (lf 14228357204) (lf 14027202705) (lf 14027202705)) (lf 12282388643) (lf 14967087323) (lf 16980582641)) (node (node (lf 2214846491) (lf 116560715481146) (lf 2214846491) (lf 2214846491)) (lf 34638576148527) (lf 57731139018789) (lf 3457321)) (node (node (lf 1368103) (lf 2031695) (lf 1368103) (lf 1368103)) (lf 7896134315035445444742) (lf 1941613) (lf 3473751))) (node (node (node (lf 40133852209157) (lf 1695879) (lf 40133852209157) (lf 40133852209157)) (lf 7449485359) (lf 14430150867) (lf 16711884985)) (node (node (lf 14295474329) (lf 13892911144) (lf 14295474329) (lf 14295474329)) (lf 9076653869361651925158) (lf 139103053766813) (lf 3195139)) (node (node (lf 14966841503) (lf 123158187999296) (lf 14966841503) (lf 14966841503)) (lf 140200551833759) (lf 13208364209916567371814) (lf 3506487)) (node (node (lf 6715398561535624495238) (lf 16107880534) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 8560262142083443769540) (lf 139104396091597) (lf 3539297))) (node (node (node (lf 112711552835717) (lf 17046683655) (lf 112711552835717) (lf 112711552835717)) (lf 1450033) (lf 52232641372183) (lf 16846250171)) (node (node (lf 100615985488019) (lf 13892943916) (lf 100615985488019) (lf 100615985488019)) (lf 16711622825) (lf 105784551419033653416149022) (lf 3244303)) (node (node (lf 2886000675) (lf 15033983072) (lf 2886000675) (lf 2886000675)) (lf 811075) (lf 132506789404901) (lf 3522881)) (node (node (lf 10920940892388331929608) (lf 138553901154406) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 1794253) (lf 140203907735727) (lf 3211631)))) (node (node (node (node (lf 1597587) (lf 3539325) (lf 1597587) (lf 1597587)) (lf 129205167038635) (lf 13758931085) (lf 2056439)) (node (node (lf 1140957193) (lf 138548666662936) (lf 1140957193) (lf 1140957193)) (lf 7084346957107568115856) (lf 136903762026649) (lf 1720444884026638398)) (node (node (lf 102814874558611) (lf 125356540198966) (lf 102814874558611) (lf 102814874558611)) (lf 1423172670715281452) (lf 6913024035) (lf 3359011)) (node (node (lf 11611185315) (lf 139651399532616) (lf 11611185315) (lf 11611185315)) (lf 125907571875973) (lf 7449976939) (lf 3178833))) (node (node (node (lf 13221798021) (lf 12214255623) (lf 13221798021) (lf 13221798021)) (lf 97318390292621) (lf 12396576851988690042896) (lf 17114783959)) (node (node (lf 3422740499) (lf 15436316774) (lf 3422740499) (lf 3422740499)) (lf 1515699) (lf 14967070875) (lf 16980517057)) (node (node (lf 2080595991) (lf 126456320278586) (lf 2080595991) (lf 2080595991)) (lf 69823216672815) (lf 13134550210374361710628) (lf 3375405)) (node (node (lf 56628003282983) (lf 17046683727) (lf 56628003282983) (lf 56628003282983)) (lf 44535120453701) (lf 68726792429613) (lf 3490139))) (node (node (node (lf 40134926082057) (lf 14362402902) (lf 40134926082057) (lf 40134926082057)) (lf 7449468967) (lf 8043744303020015894674) (lf 8389615723)) (node (node (lf 1745053) (lf 126455112319016) (lf 1745053) (lf 1745053)) (lf 9076653868811560468630) (lf 139103053652125) (lf 3326211)) (node (node (lf 53330676293663) (lf 16644571200) (lf 53330676293663) (lf 53330676293663)) (lf 35738356260913) (lf 9076870068535266394310) (lf 3440955)) (node (node (lf 1384489) (lf 125359358771296) (lf 1384489) (lf 1384489)) (lf 8560262142083443769480) (lf 139104127590573) (lf 3457381))) (node (node (node (lf 385041) (lf 94568200896536) (lf 385041) (lf 385041)) (lf 35737416605737) (lf 1540282755446259734) (lf 68726792364093)) (node (node (lf 7895918115861830975622) (lf 125355869110316) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 9150449853405433495704) (lf 123710025195735) (lf 3358995)) (node (node (lf 12013838499) (lf 1966147) (lf 12013838499) (lf 12013838499)) (lf 1859779) (lf 132506789404873) (lf 3211591)) (node (node (lf 8560118005452542083208) (lf 17047617662) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1794243) (lf 16175194345) (lf 3342703)))) (node (node (node (node (lf 872488965) (lf 3441023) (lf 872488965) (lf 872488965)) (lf 1053944579064422562) (lf 663631) (lf 2056419)) (node (node (lf 3288604689) (lf 12215091254) (lf 3288604689) (lf 3288604689)) (lf 3691405331) (lf 9150593986187843240088) (lf 17114833137)) (node (node (lf 981886983952621714) (lf 138550679928886) (lf 981886983952621714) (lf 981886983952621714)) (lf 35738356244527) (lf 15369789603) (lf 3522851)) (node (node (lf 125905692598437) (lf 14362992726) (lf 125905692598437) (lf 125905692598437)) (lf 8412634141899923931268) (lf 7449960491) (lf 3391829))) (node (node (node (lf 319495) (lf 12885426183) (lf 319495) (lf 319495)) (lf 8707655931444491223180) (lf 8265082710607389065360) (lf 16577650871)) (node (node (lf 1728659) (lf 17046929534) (lf 1728659) (lf 1728659)) (lf 34638307680279) (lf 53332555817045) (lf 16175079617)) (node (node (lf 6375858207) (lf 139650460008506) (lf 6375858207) (lf 6375858207)) (lf 106115691405487) (lf 1062977070778040484) (lf 3522861)) (node (node (lf 88858040197222780681601030) (lf 125358553464916) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 57729796874309) (lf 139104396091627) (lf 3318163))) (node (node (node (lf 110512261177481) (lf 15435874311) (lf 110512261177481) (lf 110512261177481)) (lf 12819243183) (lf 186923151433810) (lf 8523833435)) (node (node (lf 30238247673875) (lf 139649252048936) (lf 30238247673875) (lf 30238247673875)) (lf 16711622839) (lf 53332690034775) (lf 3514795)) (node (node (lf 53330676293649) (lf 13423370312) (lf 53330676293649) (lf 53330676293649)) (lf 1441187619047702560) (lf 9076870068535266164902) (lf 3326269)) (node (node (lf 57727649128487) (lf 138553498501216) (lf 57727649128487) (lf 57727649128487)) (lf 745549) (lf 1957999) (lf 3408231))) (node (node (node (lf 9961593105864873607174) (lf 10201096216) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11215841098488869093392) (lf 9076798002144061571222) (lf 14020088513050138345532)) (node (node (lf 153933775577110) (lf 138550008840236) (lf 153933775577110) (lf 153933775577110)) (lf 94905178124558541550665754) (lf 9371954918371161129118) (lf 3326231)) (node (node (lf 8338730055520019054755) (lf 16912449603) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 55531042054213) (lf 136905372803301) (lf 3408201)) (node (lf 32438747504683) (lf 1679437) (lf 16175177937) (lf 3424627))))))
set_option maxRecDepth 524288 in
private def p2478461 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d623a9c81b0ea529de0558a7696cb147c0bf46e381e20b42149c81b0dc50a1e149828701251fbe10983068e1f19bc18346d18222001c368870e8f130fa42f3878910121fba5b1c47f0c4a15625b0c63f01e60b4227cc4f90d352c8e591867c96972d2c04982ad008a011c1664b4b925a2d2a3a1c5cd0a89186e27684e914b90ede28283b708e1120e40d874288fb11f430d848296bf195433e4b5d835e0b12378c63b075a120a185c7f30de10c16185862306092d6e499893f09c624c21d0c37107412d66222845e96af10b4214855e96ab177c349434f86f20f3a1a6c34d069e024a5a9c67d0c1611725a8c44508e92d3e2db89e2969b146c2ab44db8b0214f226cc4db07de13625a5c83d01252d2606e84dd08fd17ce28d851d0be52d1e2d4821c968b0644109823a9687084c0bf44df8896137c2384b41902219e259fc6550d291b2e40386cb000d1dd64018774967b037c0804b3b8c6a1eb6291862a8db7141c36d87ac96731204241845309fd1e463c883e8966f0bbc3284b358ca2162c3624b33835e0b5a524c2df14912cc60818adf06c52cbe21a83c8965b16a43034ab796522adc33e4b2b8f8e142a594c4c708bd287650e8b1c964f182c22f4b2581c6037c5084ad986222b623cfc79f078e203c3bf4afd86fe2bf2591cab708bd2c860d98550963f070c52c4b1d81ce0b1a58dc3a50aa129fe33c87d794fe1f5a382c8050e091c2e08286e18dc21c2a376c6ed00fd2c6606b88be8e5f01c412146dd8dba1cba58bc1c9059d28663118617002a02ec50c82d304d20b4258ac6230c3e14fc32682ba9427284c0f8472d900a1cb2589c56f0a7d2c461b08a1394261cb2587c2ef05752c36509878094f329e42304b0b81e20b4a3c5c78b07d12c2635789f6960f2264582c0cd117d2c0e39787f90e0d2c060828a3394661e7a57fc44508b92bf6288853295f712743284af982ba03fa570c0c115c12bde29b8af58c1e1182579c37f08c92bc607682d095df0de42324aed80ae0412575c1c3059d2ba60c481f08f1b0c3c1ae46d587d21b543c64ae780e20912572c621071a121c2354ae381aa22fa570c145023d1c263e6870895bf284c3824add8a3618ec1d685730ab905a6317857b02d12b6e0dc82c4953b2a7433d4ad98cb60c7433d8a2306b92b5e01e803f05912b5632a84e3098e1a54569ca9b0cf92b46304867a959f06e42b481ec959b057452b867a8f531aec35188a3065222fa258c81b0f51047605e84b102392b2e15382ba8ec301fc19d86f10fe61d8227bc4f708a611ea564c32906b92b1e50d880a8b4f169c3154ac58512024a3c3c51d0a791b36366878707d12b0e32a867a9583168c2f8826d04ce0c1a0b4c3ad150e18942ae416582ca020c0b44099813602641b044b78b2e16742994149829212dc27f4abf888a11ca55ec5110a9d2aee33082fc9573183434a4ab790221e8640287a0956b0ccc1634ab38c1a19f21a5c34b0126044c1a28308869708441a54ab1819a226a557c3930a792ab622384c308c52aae2cd8538955318fc168488991122a9e06b8872954b147c29f4aa38f120fa21a5c343060d0d261a4834b01252a86109830c8db31bfc1f486d90f210d0619f8340953f138c34a42838506024a54ec695153729344054a99867a0b4254bc6330ca12a56109823c9527146c29e4a91832e0aea547c5af0c0d2a362e4853e951707240fb4a8983460aea543c3ad0c761202542c6550b6e19ea3e8c7d10aa12a0e305867c950318bc31883b294ff1fe44094a7d8726150253dc37106e60f521a0c341012529e63eb87f90f450b5630e82d494ef097c0a1809294eb109c21483d68e7b1fe439e47d3901e1f4a539c193057529c615482ba94df0f5c1ea841107411b6e36d87c694db11142304a6b851a224a534c6f90e1b20243864739901e1ce2527ca4f0f3d299e2c286508e672024399496792ce006a532c8531336024a3eac8050fa9249e493883d0035298e52687c294c3286c3944a5f8a3e15023a3c74710361c0252ec07f07d21bb452dc8090f11296616782d3029603da233c62508ce150252bca2306c529563b687cb8f9a1f2a529c2f114a3125c328480d8a0e2034527c80f0f8928de2278480903328dc40c47e1900a1f823a8c6e10ea1293640d881894971f84402881e94930a941684a478cce18aa522c145018203d2521c81f0e9720143a54a41854a0724167855d0abe148413685f0947f0b7c3284a3d903e28ee40287ac947305741b04a3790361d9a51ac44f08f528ce40787028ff7185433e87fb1036202a371c7fb0c29016603f80590dd6201c3714a318ef61bd603f86d90de928b62bf8a2c945f17340d3853e945b173429f47a582ba0d7a36fc6df0f4928ae122824102ea087a513c15d144d28a6511835e944f0d7c512c67d14471da4510c80f1019287e06b88a88fa31f443eec81b0fb928763b38a1b90361d1a50cc01b03a2285e05d82d2942b05e42934a13900a1daa508c00700fe1b3c40486ec8da7001c368c6d30da1283e3fc87d68edf1b843b74a0d901e1e7a505c00707d21b44401878a8daf001c36c86d68e871d1c163427f80fe09fc37588070e85058e0ce82ba82c3058c0b08092941315e40e481f8940f0dfc22e43f987f2006a502c1b90a9e18441624a0381ce11d2500c4730c260b1a4ffc39308d5) (q (ReplayFast.packedGroup 6 0x2ad456b80df01c622941004065910201941f58087011e0fcc039812b0192047a032c0650da31abc49c406585360c74032887711f21e32032c065063a0a6c358869d0d5e106c3b3876b14361d4c5268705163a211436885a511d623d44bec15d15d921164ea89e1091e057457689968b4b0c74422829b15b6198455a86930d2a037c07185a492c7005c00c87b690cb1dac3828aec80cb258c03286af10c9258e43b887b04ee0c3c14d831d06ba23e63b38a1b149a1ac4446869d1132198455a869512f204f427184e1016a044453480e880cb1ac434e86af00ca24e2423c62508f51eb658e82c5058e211c498406585360c7420d87670ed21dac50d8753149a28343828b1d15b6019436889c913aa27844f8815d0f2b15ec4b146d1863a0a6c56d8b1d0cc22ad416286930d2a037406f80e3035e06d42d288f302d223e22d2c661061e25e455d84ab040a044438887950bcd019618e841b0ece286c4fb831d05362ad458e8adb058a037445381af00ca23cc36889ca80cb19840328621106a137434a88250ede106e3c688fa80cb1a242d787ad0c4a18a422a8375083616940bf818111f609dc187897906ba04343b4812b0e72019411a47ad89020ec4064837305521eb220dc45308aa0dd400c841b0256043447d897984ee0c3c1ae82ff0eaa1da2368c30f0da11e3613b878c92eb0ccc14d8ab510960b121e8c3ad07a125c600c8017124d25be00c80170fd1258e1d6810501fe012c06e83d5150e0de42218460909706d44b1432f865e2112368c15d1095080614d866115760bfc34a820109561b424b5c019002e1ffa4b3c051009a0a6c50d82c5108a258e0d88ac092c30e04232495f91461acc45e49438e0a2caa484c1b1030607b2474c42114620eaa465c89d061e2282453c62f0c622732440c8bb117a21b635788b890c315c428d885d8a8214fc20a80609097212c18e88e3125209dc42bc05706c6214e56f810490970d7c3b3876b14361c1407f8105009a015c028895d130e24a4422829b158206c4162484781ba06bc0b44845853606d4162476586ce1d94508470f84261c3c00c48438ce212ea41ac47d08fe18ec1d84831856a0acc1fb48298ce220a4184434582260d14182428f855a0d1c3368306850b0a1414788308527145414948318682024c0898304905b0acc186455b8ab618642af482982360fda40dc4e3167d203e2e685c100321f8a404c63d1481201e0088a188037219400d480590b62012401c86d1005200641488008fff21a43ff47fd90721ff23fcc8410ff11fce42989668fe3215c3f947eb90c21fc23f4c82d0fd51f8e42e87e88f9b21c43f147bf90621f323dbc8350f7d1ec642587b687fb213c1fe4765909a1ec201cc0390ec90dce024837286cf21141b3439d88520e721d9c42907650ebe21483ae876310a41d847b5909e1ed21d5c42107550ea621083a8874f10841d343ab86d60eaa1d4c36b07510e9e1b583a687fb211c1fe401980320ff2007c00f07f9005e00b83fc803725e400d480592de006a401c98100352006440801a8fff25f400d47fd9212006a3fcc94300351fce4b5801a8fe325d400d47eb914e006a3f4c97100351f8e4c2801a8f9b232c00d47bf91d2006a3dbc95f00351ed64b1801a8f63258400d47659086006a1fbc3f700350dce1b9801a86cf0d9c00d437586ea006a1f6c3ed00350dc61b8801a86ef0ddc00d47638eca1d8a3afc7650ebd1c9e3b287268e271d9438946ff8eca1bfa374c7650dd10fa63df83e880ff1efc03f47958fe61fc23c9c8030fd11c9640187248df7200c37d477990061de23b8c8091545001e40480068eb720243ad46eb900e1baa0b8c77102e105063b881408e631dc4398473f8ee21cfa38fc8050e3d1bde40286f68f0320143c0471d901e1c7238cc80f0e311bce40786f28eab203c3aa471b8f9a1c6a3c7c7cd0f61103e3fc840e8f071fe43f147418ff21e0a2d0c81b0b4112b640d84ac84b7206c12d471590361c5205cc81b0171185640086148e3f1ffc30a471d8ffa18522d0c7eb0b4112b63da84ac8e371edc256440f8f2a103a38cc793081d0fa63c783e884b71d0412d41718e3e05c238bc71d02e11c5638b81708def1c6c0b846f38e3205c20a0c715028102e637b80b880ff1bcc03f46eb8dd601fa377c6ef00fd290616d8a409433005c50c4ac1807a2c921a5c2ad06951e26212878894f710b45604a6f94f629ba02cc03b00b105a62478168956b0a6c55a41bf807e06fa0e0c03f038110de20f843687170da41c545e7884a179a27ac42309e913be21184ee89e3108c27843ab80820eaa1d4c04107510e9e02083a689e7108c27940eb807a03aa074c03d01d117ce21685f294b70d1c52d4a498c662922540c2a915210e761b98a8080c30dc41ce404380860182031c04300c510fe213843e8883109c22040f7808a03da07ac04501e9074e02381d283a3011c0e841cf808e073a0eac04703a913fe21584fe88af0dd422b439f86e20e7a2f8c42d0be128561bb8a148a4f0ddc29343b386e60eca1d7c373075d0ec61b983b084cf099c5a3411d824a04720a4c42b029129160228a4496e32c9c33e4b6f8c760eb42ab4b6d888a039c239430b861601fa52dc6390cda1a6a367c4ef07d2296c3dc40078d9e001a5b5c37f078d2da60dc81ec96cf085411e47598ee2) (ReplayFast.packedGroup 6 0x1b3436b877305420a4c1c54bd1883e108c284440788be101c2304bcf820a01344ba46f9816a03ac37c870d02212f3656d8880979700cc4654bc986da0da42304bc782a60c841af4bc584fa05641b04bc382a604f407f4bc1888e129c22f44ad888e12fc27084ac826b04cc09a8694977f10942118690866b19842738334803b007446e88db177b1abc46c4bbb8bbe15625dccab50e8e2be25c9c0d50f7d206607384e31725047e16f830f16f6230444d803301922a043df401d803a047c48f8897127a27e44fa86bb12b218cc16f8ae11032265435186b913fa277c1918b9b82ba21941af48198b161ae432889df0d46123c0ae89fd13a60c8c5cf881906bd2d5602b8b9a8b4b12642d24ae1861e2dec47f88bd00cb06940cb806494d305cc01980648d43037418d8a48883702ec52c411f803a106c08f4683888e12fc22f4335866a1a5226dc38f09b5077e1bc841c823f29a448e82a5127626c44d78867112a25ec4f986b50d3e27744fd83230cc2047c47e82770d421d9c3b4876b149a1f4c3968b9f13a218fc45d81df0c3e188433186650d0625ac1ff8ae113ca062c0b48b5513da159c349869503e217842f2805113dd2d560e68b550ac615dc0f8805713252b8631f886915c215bc2c083b109462e22570c53f0a1f066c0b441df8d1226c42d785c90b7e173c4f2896b0316114c45d862b0a1e14d40b485670a4627b208fc5d111761a2433189b10cca25ac30b82a503be01c409582b902d20324570811f0e5e051c0bd82d696ab2d542ac4bb7811a020c14c4bb5809604125d9c6630b861a225d8c16911751a86187878d06c60c8c0ae89fb0d42277220dc41b175f1abc4e14bad846a08bc03482050d9a1b925d5c1af01ba0b5a4b7c00f12dd2ea6316863312412e9e01e803b02012e265c48480974b0cac19686ee97471f4c3bf4ba1941a2bca5cfc66106462a7a5cec18b0a692e6e15281ef035e0b4c06e810097330b3c169814b172f02ec07b4b9582ba22ca4c2c90f0032003c00b87fc883700744c386b30d621a743578939123625544fb89db05be0a943308323172a273c54f88250ede106c4c281a505752e564aa89f706462e544c882df0c662c945bf89eb13c614442b389db0646198416f8863135625dc5bd8181006626143b387690ed6293450687d30e0a1a543498af70a6a25e42f085e5081227ba5cac9db02ba0b7c5bd803315da1c243b689858836261445c4b93888a2be45c8c473171f12c43804b8d941a11925c5c17303a12e2607984ff08f52e1e06487f8970b09a40e84b838cc22a7a5c0c51b0ae214fa5bfc585091e19425bec18116f70b7c5bcc2a505752dde0d382ba96eb155c2ae826b0be12dce3488a3d08e12dae25f84c50f212d8e21a843113dd2c9624785a58af6194200ec01d0b4a2c921d4c6ef0ef20ea25a3c1b90ace2cae2888550964b27e44ac86bb13e925c6007897095af15ec2ac45a5803a1694534496b801e25aa551c07f06161cd4388820902220c0a534c95714831adc4f949ef89c2139c52e497980a2056c08245a5803a16924b3c44901be02e24b1c00f12c5229e00b87e28f2b112422f45a58d661abc4aa401d803a24ec44a89f90f2a23f418e878d0ed61c143b38a4d0ea6286c4d7897b0b4a27ec35089dd02ba0c7457c896702091e5600e82bd06aa0bdc45d81df950205a606a80c90ffd007600e893d02d223fc44b831d05361e343b38a1b163a274c3b5870503be123c246899512fa277a0efc897063a0a6c3c6876714362c7452681df13be1a944fe8661156a25e434a80df01c612ac08884ef0e261f020efc31d0f1a1d9c50d876b0e0a1da4506815d03be0a6c58e8adb13de274c3ca89c682d305a44e348818cc21a4c18182530b3e216e03f87f50bcd077e576899482d322f406a81690c9e0324540880282d3088444b888114d20c7414d8adb13de2c744e989b312fe21ac55a82c501ba06bc0b4899514820a6c18e82c5035e2ad406e86610d162b6c58e88a706aa14040ae86c50aea077c1b08767149a1a4c34a85df09ba2d8a0efc05705360c7416281b5156a038c56d8b1d04fa077c4ba88e910b522064408a6993fa1a8c4fa4881910229064ef86b913e922063a5881f063a198434a869314361d9c3a787090e921d5414d8897136621ac0ae84e709c20d8413e827500fe0c2c39a871111020c0c2cf820902d601960648802803b007443680650da12866312855680cb01944c3c6af1125019606a86af00ca193c4c2ca811195260654088f981921fca032c6af0d3a1ac411080650e921d3c50d874b0eaa1c243b3881f13ee0c7414d86610d261a5421289db02ba139c270836104fa09d4431807f06161cd438888810606167c104816b1197032400d48818222037c07f40658d5e1a744fb831d05362b6c58e86af0d62198455a82c515ae037407181af036a270c03289db02ba0d8413e81df03ba23a44d58977139e27ac42581691322216e08283810e0e21163a083c680cb229c35787670ed6293438287810d261a542ef84dd00ca057442286890c3e188423f89cd15da15642bd898c908b175c4e789eb13c605a423e89910746015c100c56b16d5019645386b110b6272c4ec847f0c4a11541ba85590c9a2a0200ec06501aa2284032801d10e6227434e88bf063a0a6c357841b0ece286c52687531196))) (q (ReplayFast.packedGroup 6 0x40a20dc633054a0b4c66f83bd08da0a94319883d0835154e6568b5a878715f42af43bd99de24a4368893d12721a8c49f86550d76248c66f887b0d7224cc0ae8cd912620b7c51a864b091224bc2638a270cfa202c40b88150fba1dbc37087cb06c6142c283826f0d1e2bb4462810500960ef41e18a0903f224dc0d78552946b0b7c67789290da224f449c86a3127e195435d892319be21ec35c893302ba33644988633125a20f441d892512561944657858d0afe24dc1d888c5126a2ce402b8c6b01ba24bc081844f146a1c043828b8909ba29343b587c7094a1a4459f8509183a304c2f0832d08622972677c9391262123c2c58a3e989f313c1e54ced891e16443284cdf995a337a675ca4b0aa5337e67186d1127a337c24b892f092212744948cd919ce33a63518938956f11142638ab699cf24c42228933098e24fc5ad86550cfa202c408881509621e84672c7cb076e1172671c92319c31aec49c4cdf99be24e2653c4c7194d337e31982e50ca224cc368893d0d761a8c2c5857f124624fc494893519b219546358ca699bb0bc457d4cdb967e28f423b4a5f8afe297a514cac3065228a266cc2df18e5335e5068b2899ab0c541ae45fd8bfa1a2264fcc9f08ed334e344861f0a7d0536240847b029a02ec07a4cbf8e9e1d2c3c7881f197d295652a8508967311f42408b390c52053c5b04cd18766123c1d84cbb970232ec29e4ccf8dd61b940344a4f949e1172666c44508e132e665c892e9997113c2354cc98dda1d6c18c4cc78a4218aa662c0e719872c7430984729983183c29c4cbf88e6182c54f4cbd8c26212a65dc03700c132de2b28511196d249e49388a09973057443d80cf819e228265bc7ab0f5e1f4c3a087830a6e0f1c0ed85508fcb1f942a64cb58afe24e23f2c7e50fc21e3c40f84710c1631c2659c58d127132c649b8caf8aea24e2656c6b9127132ae2c5893899532f944504ca781a624ba5c7c473171e03fa652c53f0a8a186423486509947035c4504ca1949a2a7a64fc78f0fc932765c28a4899371d043e441a9833206a41fc4c9981ba137441a4a1394260d8a64bc583151932561938c9382ae0d7a639c31118e52cde2c88b36992318c42448a34991f0bbc6454ac584c62b123f7c2b30fdd323615a81170611315e58e8c5716d92b160bd821c852b0a545624c8b833a2b2a54cc2ad153128c62a7854d036e28c2644c7090f9603fc5a48506946328c41d34c878f061d32642c035073d320e306869289d70a9416e82d2889b11d423b844d0da613aa640c2af05620dc2275c78b09d61bba63fc0e501c2284263ec29d053e001a63dc56918f618443078adb18ae11c263dc1b90aa21f9c3f287510f1e2b6c309847098f31b6c5b64a5794ae1a0263bc327064a1bb263ac7050f8d31ce18a88e31142249c0cb8be4930326045bd4a0f98d216dc50788130cf531c6271869098df06040f44c6d88ca1a0c1bd8a5c98d7131c33e88110f422bca634c5b71739319e317855d0aae09ae13581ce98cb1184519ca3302011d0e0d3874298c70dfc2b585330c1e1172630c51f145d317e17f80b518bb0bf417f859b02221c4c3c84c5b888e130c61e867c98b3161424c8a3e98af1e3c3a74c5588f6110c5944b7f8c622dfa3f5c8b701aa1faa629c89f01aa1ff251fc633147d31460788455150d310e2638c430cf1313e3a087a2989b11145944c4b86660a6c5c18a431639311e263867910221e843ea8c468f031e044084c4996f600cc0cb8b86988f2dec0c085350c1e2ca2465cb7b034a065c4654af595ea14ca513c4c7144d3116510867c988720443d08464988303243e64c3f941a29b261ec8110f42117261dc5b314b930564d08c14987309dc56647eb916e03243f54c378a3628ba60fcc13183d30d626e8b3e98670bdc15d4c31826204f4283412f864204bc1af48f981aa23e2617c2a308921c72616c257049e07aa097c12f05fd30ae1278788985326444e78add13d50cc614d80e30661309e3c585150da530965938678984709dc610c15d06c5307e60e8a5d02a60cb41af4c1d84ea0cac1ae47338e661bb257bc0570715249e15d82ab0552249a3f6c7d3141a0e240c68af68e8b0a6c56d45bb86661a4a140c74505010fa62dd83e90fd9306e2f18692983321bc4c18a5c982f218c4bb8a5c982b21644b68a5c982709f40ac8362982305540718102981f04dc17f4c0d9166032406a8804981706ac0d3819b18131edc064889c980f107c2118504980b0db41b4845c97d314545f446778b5e19dc57785429807146c2b9853e98032e9c5e48a5c91db23b441988e714b92ffe5ff86d315d301345744bff830606c40f5484b858a212c1634bfd82b21bba5fdc51f06ed2fe6026818d03e12fde06a880297eb07c40b681ee97572eac0f7433186620b1a5f9c9b50032003c00b880297e3137434a4981834a0ae44c048a797e2229a5f7c5d10bb62fba5f8c5c90baa2fbe4d68019001e005c00d48a793c626942e78019001e229a3b9c5d10ee52fb647d85c911ed2fae19c83370dd92fa60c2853497cf0a9416c82ba97cb0324493c0d5124d2cce18d8b3297c701440ac810497c3065c573801897bf1a7c4494bdd819203544004bdb86461e325ecc24f0d252f5e25f850697ab00f401d810297a7100c20084648ee7175c4f146cd86ea0ddc31542938f22) (q (ReplayFast.packedGroup 6 0x296466e8109075e2a2c2ae81a10326187c3664a17854a072450b496f854e0c22456c8ad12dd0b563178cb4859b0b5416647e5874a138c3f286090c1e2dca2e7c9b10b9e16fc4b54c2784ca09a40bf4c1f833629c25b3c5c116cd1b4606f829f0da20b225e2c6570b6219ea5c8c513184d2a2e1708a8a96b709342858507014604fc3774b25849e092c2a74b018ade30da54dc4d70b9e1a22541c5e90a422dba531c5e90a42156249bc28d15cd249e28d8add04d62dba08ac1150975231654d8692819f033c46282ef124e033c49b88c4942312243284a0384de07e249bc193195124c632b85b30cf524ae3de84f4925300ac031492585de31ca429ca21141a131c5418b289077307c3d947af810a018a272c5e114b905560aa84e51722040a3d6c1b503622842368c1db020118463178b24819f033c671441b81ce0e9420d84750c26183c1648c870aa1106e3d987af0ea21e0c16486110aa10ef634184f4819f0ef44818a6310a624a406783bd12061b4449e883b124a24ac20d83a3194624bc49c8ce9127e195435c893316b605742638a271262238c18a83ad09ce24dc5018bc506c209d437686f50f362c043d687490e9e28843e586790a16101421b4b018c2631f40268b011651280e1de890303721b4449e865511c61384492892b0ece1da43b68a1b0fba293451087cb0f5a1a4c33c850b0c22178420285510ace0fa23edc44514051eb606783bd12062b6c3d689368837214c49487db019e03e41de8cad1262123c674893f18aa228420d4c55877a240c368893d0caa18c43a4881d0d262cfc2ef84dd08f611f431280dd0aae0b2c0dc8936883728344978ce9127e1b4449e8655019e315426e869510461f2c20d8cc382ba32e262accad126224bc368893d0c62214c494848f12721ae462a89329973131c2834cad995a33ba659cc7d0dd932b66568b5b8da224f432a868b077a240c06780e708da24cc5ad8be5953e209441187510f1e330a56ac15d153e040c370882494c72b5449c49358c2611d2429cca310a5238e34a8a630a0d228622784890c620532429c85304ee238c49c87db019e1ae4499815d114232c449a8c6117c932c602b8703020924d6368893d125e131c5d08934974716c40c28a0a90a7033c02b89390d7224cc0ae8ba310a532ae3498a430595329e07383a516a1214e4298a38983f1b840804a6183de298416547db8fb632c241ec4c314b91f6e2b180cf077a240c41d8925125606e449c858b0afe24a449a805717461f6c3b787510e622f1416282cb03da07bc14e829f01c6063413a8a108fb7158c49c858b125215fc49a8ba30a22033c02b8547107a0ec41de890303721b4449e883b124a24ac3ed87e7104a153c2a883a512621a8c49f8b3f0bca178426e8c91125e0dfc57e85370b6a06340c28c1f03de09f44f786b91265307e394872d14361dac1658bc515812e8e1de890315ab0ca4351893e92870c9c19287510e6207b40f7818d030a09f456086ed05eb31f416440cf85ea24a46558ce112860bd4494887b05e233743188cad019d2b4e2bd8cdc928718b443d82f5125224e42c58cdc819f24c449f8933077a240c368893d124631cc19480cf15aa24ba2a9c63119d90bd643d8c1f118a154c17a43c58a662e8c1e2449b8cb2137c4a1867c85eb33a449f849b194e0bd4368893d0caa0ef44818ce112460ca41af8cb30ca218c449889390d7224cc54f8ad30da224f42638cb8994f0bd466f485b8b0e194224dccf1092224c424b892f088a1b4449e849b1266131c49f8ce7077a240c32a883b12561e743d084b1149a20443e38abf08e22cfc3488679194e30c41d283370b2e10d442d4cf1892224c424b892f088a1b4449e849b165224ca2a9c87b183e23143b38a4d19c60bd41de89030da224f4674893f06522cfc6738cb30ca218c42a94ce78922126c5ad4cb58afa1942653c9330da224f4248849716b624bc2638504983f21ec178887b195a24cc60f8931092218c41da83bd12061b4449e883d0ca2329c65a893519be24e42ba86a30d7624dc1d8893f124606e432a832918d619f4497880b146e286c06e82ca99bf1b4449e8c7319c532d660f8931092218c465a8650983f307c49b8cdf0c5e24e42ba865099bf11b424d8497125e24e4368893d0d461aec6738c731245336631785710ca131ee13e815f06c5307e6778ce112460ef44818cad06521a2c1d2846d16b631ea4a1ca210f551a864a18104877b0ef420dccad12650ef620d86a1077928d6195832d14b91a86368893d099228d220dc6d1127a130451a43bd883614041de846d19be21ec31986d1127a20ec492892b183e231417181c9126e33c4497859112520e9449c86bb0d46248c49f8b5b19b2057432a86a10f661f3c40b882508ee14245618b3f0d22039421a859706562972350ccdf10f60574368893d19b21dbc370835f0d4203fa2c8c591195d33c6368893d098e28d651a8938983f307c677cce9127d307e60f8ce2995f12543284c1f877a138c368893d0d16140466f887b10762494495835519b205743628c1f146a04142638057125e24a42c58495147d106e16f841a983f195438087030e0a2934510876b0d222b0c2cb8c1e946b14041de846d19be21ec368893d0d761a8c491893f16b633640ae8655101b203433e464b949a2cfa2afc35f15be) (ReplayFast.packedGroup 6 0x138434787dd0ede1f2c23d850b07460eb44f885110a9a159c2d080a31841316e25e84c715ca244260cc30b0dfa03aa60bc9d50652244a4f8c9f1065224625f9c9e90652245a325c7a50c961d9a5f7c655178a2b0c33e85b5098229725f6c6cd07f20fdc3394bdd8b1632ba5ddc5cb0b7a2fca5d4c0c914e62fda3f0c5110372159c2a887e70fc21d4440f8b8995722b6a5a1c2b30a4606445a14b1182061d1c1654acf962207ba4a1c1b900ae250c0dc80570ea21cc456d82cb159e07bc14e818d04fa09d45604b638f4e11825adc1af17752afe2e985c117e5210e08c8842876f18bc65d414b8afa052a08dc0110235042631e810884b310a4216855a8143131c32a867d1016293463884b1088a138c40887a108ba20543e583b7153e096455f813b084a00f42838505014210043758cfc85270da41494b57980a31b20fbc58303ed2c7e5e88b5a8c9300ec3244b1386d2349a587c42316c5030e31e80c28f5b00fc3d64b0786da32f2581c03d18fd186e211861a8ecb00e43b249ef884627ba57ec31519692b8e4db8c1895c326ac60b4a8383ae0072537c63f1711203e2e9880e8e1f0acc387414b85c6052a4b8c013163d24de2e98936924f15cc493496b8cb2316a4b3c29f12cd201e0058806823719c408d49638aca2bf24adcb5714e9253e17182d482130b8c084493b8a362c4a1e1c62f078512b632f84ac89b7172c26d45a58c5e1692496c31115c123a602088e8901318fc40448f98c7e34aa3b9ccf1129d1d3e2bb8a828e43035c47c4709819a2f72368c5c717dd1b2e3b98bec8c8f23bc4b1462d925a25c230cc9b112d518560248cd0873b01241ce43b380920eca1d8c0490761005e067893a801f26e40078016831f063c67941ed82062c0c0f4418f8c5a2ea4583863113aa039c0c7862f13e218540dc89b710de260c30c864705920b2c19283270d961c1c36e864903da07a42b1856704ee27dc4f48a2f1201192602886488d9704045f18649809a32ca323c62d175218bc4f8863113aa2c1c30a8cdf132e34ec4e480e710e20e743a4874f141a1c24536810115f20de402589e1093219041ea46158c5a237c31684ff117d0d3e3a88614831f18b40c788df03021874587418f8c5a22fc3168ba90c5e27c431889d5160e337c4cb834f13d218640c086470a820e5c1bc81b91a7627240738445136e21bc4c1861d0576032417587cd12b605ac63284610c9201343ce87a7031e286c37087210da21b2a324c1830312319423080510f3a1e9c50d86e10da20b2c0038c76869f060430e834f0c920aea1a7c62d0c5e27c469d89c9175218c44ea8b0719be265c0eb864701ce1114438839d15c614a407c8a6f0096010c63280a9069d191e0c0861d0c8e0aea583c62d160d34fe30c858514f934f610b830c9a77035c31688be942f196c18e8a169a731f5c33f4d3795be03fa66fc1b90ad2106a00bc9b90032005c3e645358ed60d8227fc2ef019229cc259c0d50f990cfe28885650a69053e0a784b309fd087619f830d02ea0872414c4e318ad046e08d82b5002a002c1fd882919be0c3269ac6190a7d34ce15887fe9a6318fc06047878b121e1a52ccd1f14b132ee28d855716ea0fc42d18cba875f01241d74d2f86f216bc6214343855a071c1a182ce989f313c22e4d2d80b607ea017c58d034600bc0fb802b0b1a018c042847903aa147c52f853f0b9601825b9cb73103928463188a10965715945954b1f802a2c7a494c479125134ae22a80f1090934a60d0802b03f5052e319814b0ca12c6e21a815f0a150a262b28511163500be2c6862f0ca2068c5c0851b0c0217d42e5854103f6155c01783af091201820fbc1fb03ee0a243008aa503a9349e1be8383141524a649481f68d2319543484d25916a03546854d2381b21fa2690c3a501ce327c2a64b53941a28845a94d1f808a011c1694d1d81ae22d20fcc0d7117100b60f9802d03f12c7e1578b1e95d70abc5754d1b81760b4207bc1c905a5030606080f68b4314443ee865514ba1bbc2d885e10b421c942aa816f037d346619585e50d25345e5658c729a2b03544514d1391f222ba539c2a914e534465fb88bc9a1f0ccc5c14981930222ba686c8af130223c2685c7e3019222d2684c66712dd341e44f80c91a0e0aa46294d07913e032415d819318a534165ee8872951b068c5464d0393be340635789da99ff0c545424cfd8f2e10da67dc9f50d3a27da1e9c60707a633e620a83a099eb33d467bc6bb0d6627d267ac9550d5e2562679cca912b61a8c4aa4cf18d721af44aa4cef93d61aec4a94ced8b6216d43c84ce98ff2339e35d801a99c711ac065837099c316ac66fc265043932d606488a28fe32adc3f84cad97d61bb4273869499531a9c35d89f6929f253c35d89da9947252c35d89c298ab006c06488b8986f035c4514b7394422a125abc3eb084e10a434c83ce96172444563c0d7113d2a2e62e8ac2828b017c0fd40f7828a03da50bc29b06222b6c563867c8d3300bc1d045a7855e0dca23cc1f3014e07da061c2b1059e09b434c82d3018611e42d385f090130ac458544798c4e148416786990be1052e0e4857d0786156423c862705a504262be865103922d5c15282d3059e01140a58a17021211e41e1855d0d3209b430f85231012024c366829500b62822084c1c9054a0b4c022857d0ca2)))) (q (q (ReplayFast.packedGroup 6 0x269445385cd177623bc12c890f0d4626e412e82878d76252212fc0c90f69097613b83150509096647781d50d76252413b83150d72268c1f983f507d62b3412e402b935a0fd41f5852900561abc2ee406388520244216862f0aae096429181ce805714a400581d70b5e26b4427842907e602440438427085a1b4455f82870caa018c4d485750c5e155c12c8523039e180412f8a3f051e06942b583770056262406583d2851f213c5bd81a50d720ddc4d180cb188e266a031c5af0ace018c3198631121e267c0dc8345051e262466f8340851f075c2c580d3051d0d16318899f0a5216bc4cd8349068a26221a4c511074a1f444b143458b16190c4ad40638ace0a1c32a852903ae1aec4a480631312162c66e86b9110e268c0ae828f1336256c62384c7091e243c4cf84e318f10a3e2148087084e12541e78a75072a010a031c2870d7625242a386550a52075c214842b051e266c648899f074a1ae44d184e300c6243c19487e080c7213c1fa8b7b054a018c50a81a5032e032c1ba862a851f0a3c35c89a2851f131c53f8962850f1a8c4dc406396f60b7c0d28197100e1ed2005c9ad119e018c00541f78142266c2c882891311018e4d8858d051a067417782bb03e6187403141d587e60fd421583eb085a196c32a862d14b626e2005c8cf001626c2085c27b14b9018e2148091085a189c15282a90aae0752005c287135a002c017c6af1369002e35d894905de0fd41f586750bba1a8c4dc858d051e23bc4278091062a068c00581d5001a297c01781f70c62267c0d180870d72268c050899b1a7e034c031402f8346216c0fb8469079a042c017428f885210b43178b4c8017068c2c681c30c021ae40fd8d2913461ed400586a3137210a4043842b0c6623e442d899f0142266c5ee849700c50a1e4d683f507d60a3c2ee81a307ea0fac2ee8583050e26c2147c28f13590d060698886851f1abc4d8428b8af20962143c2ef0c0207ca142cac914462b0a141c2eb183d00ae085802b0085097e0488b7b039d097644380cd1159090617589b08477284465783ae838b126424683ae83330c542638a56828f0c5466a8a23150902be1778a72814f084c0a380af032207141a080af0692174c1458955032202bc1a485d30b8e246c0cb824105660aec1788213028e08ec0c88523038a0a2c05785d90692174c2f880a702fe06bc1378413001a004c418819901ae33e42d7834b1386224c12e8cb50bb6264212ec89313860f441ec89cf13b6039c2638af9184a1c0a120c1910b8e0a2c0e282b3032e03346194239819a224a0c8c0130426051c0578191068a08e414385d3048108e61098191051e0d2c33a828b032e2dec36041918026084c0a38285015e004c109814704ba097c1418a770b82064411c8243022610622e0c147042602bc12e834191b2174c1a0428384262d1412085d311b1097e12e80130426051c182811304720a0c14388d884bb084c15981d704be074c12e87ef0c3e171212fc213028e0a0a12ec0cd002602bc1a580d70426051c1a0826f0636075c2d785d3138625545db889304be27cc12e84578d4a276a1d0ccdf13210976263880e83a709740e940af8426051c1a080af0026003441880190b82051c109828512a902be009800d106200642e089f30026003441880190b82051c1098013001a20c400c882d022608e446c819906aa1c3c18d866f0a4a035c1d082b3002a065c465823b02fe17c46138cbd03a609bc05380af035e033459d889308ae2b3c1e88cb4959f18d44f9862b08ae1a941e889db1322057402b8ace901f28e461287688be308ec0bf825d0531176e02b837f03de1cac50687d315e91766009800d1062084c0a38199002a065c121880f13c50f6624c857b07b1171e15982130a4607342e2c19702fd16b63178ad688331064095426184c217c21e8c48f07a10d2e009800d10620d242e38abf13e90d2610981470683065c121428b8026084c0a38285850a0a0e0cb823a84db039c2774147802600344188071028e1c3a0e2c1c5168508e60098b4505160a0a0ccc199048617142ec41478426004c0068831056601c4035801906820d24292882d0cde051c1a58353184e09b411c85ac8b8f176c2e3801891af235446688d311ba230c46b887509c60e940738cda8bb3176400c425f84be32ea668c8d913c6159c4f54cbd84260acc0098c27047632ee1428352996b278c2b589909967124424e83ae991321bc352885898ff2484352891498ef27ec4ee86a913e52cbe4f486a313c5015602a8b2e89a70ccc16244cd899a134c4c24aa18cca1a22418c1190ce220c45504c718cce2ecc34485d51309305e60b891a98db04640954c65898e1192612ca0d14423092416c66f1059316e2de853e982f1aec48e49f18ce2046418445a186520c8c4818667123e27c419485a109c6057428387c5141a227c5ac80d712212c2e29681f093e3131c58545a186520c8c48186670cde19c44c2868b06aa187c28085a1122e136c36245a186521a2c60b85a112391cbe04e81048b430ca419189030cce247c3378671130a316c0ae86530c2e188424785a1062a227c47080d5019232243fe88150426065c33c85af0e5d168624783290646240c333891f0cde19c44c28c5b02ba0ffc4868837120e0cb4195868b0ca6185c310867d101a202c40b881509ba) (q (ReplayFast.packedGroup 6 0x50c1a949b193da15a44c949ad84ee3352135c55d0aae05cc13549a9854e291a3dac4e3098e1ed440d48618a36319c2ae800d02e621824d2c5df035e156a0e7c789048e073a4cdc3890a6d240e50d8a4d1711190e0d5819b0f7d11de194832312050b863bf83c681db2c1417080ec884304941864351872616241ea4047808a011c044808b059a0d141a841078c861942076c4971086041c51f84770cd21b142bf858b076203b40698420921f0a943198a49059e03740d782e488430334458889b115e22dc45a88a9121e266c210447790861abc214c0cd1171108621088ae812312c4048847685cb0a241d28c9e81db18cc17280ed0851053e0a78308925b14442b38c6891df0ab447748cf89c22f5a38fc71f0ead203e2e8824483f70a540fd4477949a11da083c10705c30334170880794e6233a23bc4b10fba11c4305860f0d2a11dc2a844858886182c5f884848e671a4c68c85e113dd041e582810709d703344514107820e125e06688b2820f201c421849713461ccc4d280cd101e18cc16e82a5125a0aec00b810709d62622399c49d0c6603343998017134a2e7c411878f0843243c21049a5819a124445849a3819a22ba275c17309d5267e2f08b568e670b7415282bb020e13ac0b9873293370dfc65b4989855a0d145c282d08a0b19542718b5f101a126c40a815702be1f2c52e84310a09256e45d8497115d25261ac850686db0dac1b6896909c611c247cc6890b921b1a477c8f911dd243e45b83a5115123e616b817b060d23be16b830704c60742467c0c701a21fa2399c2dd054a347c33380c701a21b32104c73304110f3628383cd097e1dc2456c32d192510862718ccc875310841d448a7807a01045a88854910f1bbc5d2827506c1216e4e98b9f1279213e34485d10d8d211e0ab85069087033445d4831818e03443ff482d81ae2712407c0a11179201e066863d018e034408384eb039a1fa23e8c7d70a7509862ae855b0a4209823dac445103a208c506878f19c90ede2b883b68e1f188422986e38b9e1a220c9c19303421ffa360cc0f18bd19a651f86438aea1b122f8ca730be20aea2ffc663198d177629185dc887310e42ff864195421862316c0350a811806334866b003117c601987fe8b7b172c2de861888af1a8c22b45dd839a15721a6c093069a2d82269c5af09a5176e1ae8b3303d1176661e8b5e855f0abc37187fe8b8f04fc3b045c5826e1be226bc4cf09ae18622e0c5c30a850ac631381c90aba00b415845a7868e0ab416b459188aa18aa158c2b10b4d158622984ba89a70de4549439b886e14121ccc39b07320ff61fe80f500320dc2240c51f0c550abe1578d3280930114024848088f70ec423d42cd808a011c16644878276040a23bc1af06360b32216c5ed0ab110ae2cd83e88807057452a835e814f113c201400b8016029a0c8c00b03210d2e005834a8853002c59c429580160a52213c00b17c100660058018869b002c1a6441980162d2a049c00b012505860058160882700d42354403890e27fa1fac6630cca18621f9c45310850fae36588ff0b9a27d21ecc6670d110f4e388811087a327b44e8899315ba27921e6c507080614221b2c6e10ede0b4c16780dd0636040c1b0804b14050d1615682d2852f138c65f428b85c62a5a143c1af0055097e16d8a8882db05b4164425d88062972120c3651595087610e830883ef1bfc5b541d5859e34c416640f5819222b2047c57b1715021e51c8767143612c466240638a2a1c52017c17b039d002e4d8802f00160bc4443400b805e26c4214808f085603e4322864f0016021c4cf400b801626b4213842d136200bc326860704de1a8c4dc86af136a195435c89a300c6252416f890f06520f3451c408788f611f422a82df01e9018e120802f936226b41438345134a26c400589ad084e10b4017858d0c0e09bc14686af0d721a8c47789b5134626e418a85b7028e33fc32a828506360c8c4058acd121e005c3ee88870c660a2c15689a9059e0b440d780ed03ee267a017c9b1135a00bc4678345134a26c400589ad084e10b4043890f0d721a8c4d189b90caa0ca403189a90a22159c1ca88ef03aa09743188641133e181c54f826f104a1dbc5644063936226b42ba806283ab0ca432a8345134a26c44d685110ace0e54477825d03aa26242c58caf19ba266c513888683ab19541a289a5136210a421581d518d6267c648899a84bb0fcc1fa83eb1a2e097445641d589c60e943f0409181ba11da043c9b106aa002c4d68091010e109c21681d50aea181c12f829683ab0d144d288cf1352159c28881d5072a23bc12fc2a507e60fd41f5825f11590e5618a8a0e868b021c00589ad084e10b44d8857f0c0e024435d8345052e1abc4da86a3137219544a486b9134609bc214842b072a191432782df145e0bc44878625110e0ca423d815d06c2267c1e6cca10ecd0e56043800b135a109c21689b10afe181c04886bb068a0a5c51781a70c4e0aea1a2c9ad136210b4213800b0afe1aec4a486b913461abc4da860704de0fac14688ef062a0bbc0d18345110e30843b48ca510a6266a1a4c3290c950d160d185451a6a337452980d100c10a2e0e4828a868318fc578428f908e158212fc0c901aa2a443da425d832e069412f425983720b2a015c29b09a5002e4d8800b0b5e26b41f983f50056) (ReplayFast.packedGroup 6 0x9bc4bd899313a202b42c783ff05c20c3c00b8667054e0fcc2e786190d122cb421042e186c209bc285842f0dfa2a240eb88fd05da06742e88693047a194c59684d7109d029659d815d10ce021405287cf0f8a1f243b78a0d0f4a0d840cf88fd044e08a4378830f002e2c9c47182e108620dec20740a595122cec0ae8867010a075c46786fd0a0e142c58d843112f602943b387690ed61d4c506819f11fa0b8400b8661061e1ccc4f6880713ca1e541bf845d12b6184c62e42e189c627444bd84dd0cce0a9c1f98a9b0c322c9c39989ed100e18ec2ff8a0713c9067e0cf8af313c902960ae850709c627444bd850b0862137454486750f4a0d8405281a9861e09cc00b8b0f0cce0fcc2ca8a9b0c31021604288da822f0c645ec827e814b1bf417683190d25021659d815d0cea219c04287c30f9e1f14526876f141a2a243d2836104ee09d413e897b11fa0b844c980a5097a13144278319078a1a52052c99311fa174459d815d10ce03b4208811709ba138c0528abd13c9045e1ff88690d2a194c33087fd0d12005c1bc838509ae133c08b89e503521702208c8fd0ba225ec54486750632238c1e289ef0d12165426b43198cc2197432f83190ebe1e42170cb3b010a10443e740859676057443380850ece1dac3a98a4d0e0a25f417084bd098a25e4219c99312f60f3426e84e313a21c3c1e28689109e173c47e83f30976005c0868661061e0c04349820504a627ba1e2c4e313a225ec30f86530d261ccc2ef83c513d90f365e885090d2a10dc32e83cd0f310f76200840512b50b8659d80850ed6057428586fd0ece2934382897d12f61da450688cf17a2219c5e98979015b10dc3cc87970ee21bac32e8c1a814b264c2c088fd014a28bc28e84d6810b2cec0ae886701da1e941b0826f04ee09d413e82e1097a1314056808512f623f44f785d1109e1654332842702d10f162bb8b6e814b23e45d9861f0c42185c33280a50b02136c5178646814b128c475898d160211ea042cbd10cea142421b87990f2e1d6c3758319025a0be45418167010a02944bd88fd079a17442ca8a2a815b2cec17084c5097a05741b0827d04ea09dc3d28bd110ce02b4219853b09ce138c28186f507ba1a4c4bd89e513de1ccc2b5837f0b2e167447483c48a7719d429d86950cc20c6229dc75f07ba1a54219c82508231b844be43dd897a194c32e884f11ce2daa056c0ed076a015c33a85c911f22d1430f86530cce1a545a18a830c0602b420842e182ba0d8413e827504ee1e944678bd110ce19d437e85070a160c2c375842f0eba1e5c18c866105c210dc1ee83e108021014385853b08661a4c40f895b13c914ee4f285670a761f6436f84648e1709bc2e489930b02181c2ef8693171a2072170c66102ba0d84217805708622d0c385897b0cc21a4c2ef843100ae219c13e8275085e138c13b826f0e6623a447e85d10c0e158c4f2837f17420b825a1c15d06c209f413785c916862d160ae870b8e1620925a1c8670d26177c303856f12f61ccc4f64b2d8b7e2cb21f9c4cf07e5202605d8c9d10112cee07688930d5e2ce60768894966717240d1858319a52bd618d832910f218cc15282df15e3292416782bb017605cc019880087371bd44f7879b07352b5e06f86d6821724c40854acf8bc61e2a566c04d02092afe2678c6c957b0e142324ab18cba286c52682c50d2617840e04aa18cbe138434a49498cbe13844a48694952f16142a2853f072e2fea076c0ed16092a562db8a28951b269434945c18a3a1702508ca8d1421201e2bc8806952332146654a8d8b1a1b1221fc95b102103a62638b5f102a1f2c37e88110f420ca44058a4d102e1dbc50d843f02be03a4543c6131651256e3ea87a119821172423c0d1018e200a403c51b151903a616280e9058d1bf6273884685db0d84285824f12b5057e0af83610146142a076c0ed019a0bb22ebc0c70fd10bb6176880681d32a2422f860b01d21a4c37e82570615067e0cf85d7150e135c28e8c970d8d2a2621284230d2d2a1e66985830d8d03b60768496820f18bc0834a7f8d5e246a53bca1b12062d2412c44338bce1e243fb84330de929d650d8a4d058e326459f4a55935a2f6c49e40ed81a603b2527c3970a8903b607684ea940f110c50340ed81da2ac2074c445089203a23fec8e30a0e182c527449182ea1ff2076c843092203e407680cd105622944578a7509c622c4318886d117a0bc445c8651166a15fc4548a55116929d606688af01da0ca442182f110da22f42638b3f104a20743b78a21135a2d7c44e8c73054e0aec06380d114b7065c3f44a55898e19541948ba10e921f1458d8a550cf220443d087d518c5295627184e709c2108c2d885b513de1e440da86ff058a0b2c14f80e8948f19840158a430d29285635789e2856b0ebc4304117856a045c69e80f4941f06e455e4a03865e23a24ffc1b90055266e125824f19060b124adc0a304fd1ed60cb8a948de3057c13d83608c5306344cd428f833606ac3ff414f949a286c1d686f101ba18ec16582c7035e183455c869309ba177c14741498de22a1c0a48629029d03b607680cd113d127604e850a8923033445980cd11460334076884309221274436889f12b622f445888a906521ed221fc03d007e0b2a208c53d082210fa4dcc031073d26d613b814690c318bc2b888608287))) (q (ReplayFast.packedGroup 6 0x1abc62a40f58cce08840ae8bbd04ee0d843b583190e0a12f407f868901ba0a9c333863305be2dec1698047006605cc0d686cd0b86175408d80f486331db43e5815d02c60f120a4c1490c1a1ccc4f542659512212c0fa860d1959008e039802306360ca419180cf02cf0a9c33383071a1202f408b88e10fde314a08bc63305be2dec023803302ea1b32011c0731676008c0528bbd015e02ae43686af023d02960ae897904fa1c1429a402381da2cec0398023097e131425e815d0cea0c6433080ab03ae02bc17780a506ce341c14d8bb90782038c06f81170ece286c3a98a4d00562a24349869504ae1ccc18583d31101045e0ae83c10f4a0d8408b882510461d443e5802b17a2092c13f41179512045a055c66105f219d4076801d02ca048406480d507021d9c5268b8304ca02ac0b386af176d0e060768165177a19840ae836104de0fd453f8c4b04ca20943708751020a077401542658d2a137413283810cca198c36884270d5e006a1c0c6890d5e1b442b089ce86cf229406480d506cd0c6606786af10da0c3647d82278016047e06480d50035026644d88c1001603245c9402382ba008c05f8099061a057a05fc76b0eda1c143e5849d0209008e0ae802310660f04415883705be2a0404dc0c901aa00e2011c09b019e057405f83610cc2238c27184e70846047c3e187cf0f8a286c52686e1141a1a4c08280ff08ca093c01183690dde1bec113827f12ea29fa113c2bd0f2a03aa08fc09b019e057405f83610cc2238c2738423023e075c17780a50632341a052c0af16f602940198c08823f0574285809b019e02fc1b0866111c6139c211811f044e230c18cc27f049e092c3498a430055089e0ae80bf0cc2238c273842302ba0d8413a830b0e22138453f829b1772037c0888227009a04143808a1b0ea629345e6411f82ba02fc1b087a50cc2238c27184e709c2108c15e811f04ea221c18586fb0e220ffc0758af90e021c0c5268a0d08ca2f4c1b480ad07020c621ffcb7b006602cc06d83f584ca1abc46543198df6138c27384e10846198407581110da62be415087010e061d4c5268a0d11022f4c39942658d5e23ea113cbbd04ca05741b08a7f04de139c270842304ea221c18586ed0e22044411342658d5e25da113c7790536138c27384230cc2089c3d686d30e921d343a587550f06207c44083030e66145c0fe8431074e15442b38a150d961abc1ff823d11f502fe33088e309ce1db43e583c48137057418c816304ca02fc051809b0d410c3663a810484cb1abc431416389ce1bf447187c5141a2c9a05fc319054e199c17c816304ca02bc1778c8f0576238401988190f6e23cc05e80bf0c6234241868ce1135109960ae83f50f861f3c3e28a1b149a1b84506810508ca2c9c1b4826487eb05745e883c50f4a0fd45de426580461a4c127826487ff1abc0d388fa82c70c6415386670c660b7c5bd804700660ffc05781630d9a02ec05e80bf068a0c344d485ab15890ffe20787c30f9e1f14526876f141a2a243d28b270d260ffc127827e881f05745e883c50f4a2ef41ffc2f907eb19d41f9c27519910f1628588cf0ece1da43b58a4d141a1c1404143c1807a00ec01f8b1086a7057427386fd01c6238c3e1860d09050c660ae836105c31d9c3b4876b0eda293450687050f961bf4285872f0a16233c04142659512089c376408397aa2a24082846517a60da4041422794fe2ef40facc7d1095007e00f8cce80e701cc191831b002e199c68488bb02321b1c2e781250d1106a61538306814b0a9416d8162810b2e9437d822680e701cc45d4083878202b2039c6c7010a2cec0ae80a5097a067c47e8073104a1dbc37087a506c20c3c13780170cce0a9c34485fd0b7e173c08d811903260c345628bb503e901ce04280a5097a067c03988fd166627944bd89af097e131459d815d10ce03b40d489930d2a2a7c34984dd09ce274404187670ed21dac3b687530e721c143e5843300ee09ec1768017061e050c2cb8b6b0f121bfc2888c2f18ba0a6c113c0eb15f1050e11a80970209020e26e87a50de20c3c1e282e1002d01ce329866115361a2400b85cf054e046c08c85f11a120c3416d826501aa0d4c0a1808300e62afa0d4c8fd097a2ccc4f2886902ba0ed41bf84a303521a5454f84dd13a21c3c41a82270ed61e94187801705db199c170c3f30dc5089e06e870501fd06a659989e50ca6182430586890b5e29e429c419f833a213c49b83f4814b2cec0ae8867010a0294412881d10461dbc50687cb0f4a0d840af8bd10dfa141c285826f033e264c17688fd04e61bac3cb8bd3086d067e27189d112f613740cf81a911f9029659d815d10ce02140eb8a89014a0b843e187cf0f8a1f743b78a0d0f4a0d8413789930b1e0bb447e86f1061e089c1148273002e199c54d831907fe137427384e30dde27443bc879307e60e9c2e786190e9e27b420786930bbe181c217871906f20e143c389e4881f1824305868d08ba15341c2856c87ff1a543058406863325ec0ae8867164e238c54f84dd13de27442ca83f30c310bb62c7819d0ba20bb4064824500da1ffc5b3812908710b860ae88cf0dfa142c17087690ed628343828bd312f62a240ae88670e5e02b2176c19d051a174449b823d165a135c32042e182ba142c217850709c6137437e88cf1512219c3d2836102be) (q (ReplayFast.packedGroup 6 0x1f1452686e1141a28845df8c050f2a2d7c33c8315057600cc605868316b22be423283eb01d610242d886d8800b0ca417782df118600143e787c50dc228844bc8329098e2d7c18a88e10652227c41c890d120e20dc0ae8323002e0cb4195868b1236043c1f08bf2800b0ca416f815d0646005c18d84c70caa1164661850b09ba138c21789130c62001448d8035012a2c6c485848f0b4201bc47080c5862a19f45118c2080df20e4153896f0fde0c1c5228211042e11fc23e8093018a12e40898373130a136403785d30722107201ac4c702ba142c4678329121a241c41b832d065603a44708323002e0ca466184e3122618c441c890d120e20dc0ae82a7065a0cac18d868b07a6246c5f9857f18c228bc3a1861f006a1b3405e896e81d306642028c3a800b131c0ae850b085e0ca416f890d120e20dc17788c30646005c196832b0d1609bc13e827711c20f4c48d8bf30afe116a000c4c70caa1a2c1aa8459079a03b4000882708f6221417782a3014219f4445880b102e204440a8553149a1dbc3d087cb01d2220c349815f06ba22b443c85df049e052c4cf88908003131c32a815d144e0f1447183110846139c00b82a7061a0aec0198c0b07d60fcc0018099014a000418c87cf14721b8413a8ba7021d000e6458a7318110006263815d0a160f1432a83f30066238c27084e7084602940418a3904ea0f4c0008003000a20cc415819701921d921f9c8e7032e0d9a1f5c8b511ee002c685430d8d160d5422c83cd0caa289c1888017078a0bbc1868098866b092c1278caa861b0574345835508b2008c1e682ef066a0f04263830d0f8a04445068c04861b0fac32a8a270622005c1e2830d11710fae32a8a270622005c1e283eb11ce2294005836687d7131c0ae850b0d160d5422c8023079a0bbc19a83c10caa289c188801711c6139c21183c5090609bc13e827507e60f4c32683c1085e11641f5845b116a002c692445b834e133a1f5c89d07d623da1f9c655080a100462143eb8dd61e5c21b83b501aa032415c885d0a3e1eda19ac2df066a230a1f0c57f09ad0cd616f815d098e227c1e288e11072241c41b8655144e0c4406788e309ce108c362864d09ae245c19a87cf0ede28e413e83e0866b057432a84c711c6139c2118a2706220cd451c815f07c309d40874335898e19540ae850b11c6139c2708082803b0f3401182df08f625fc43588dd123e044400e430389c620a45b68143947a2ae2088c15d0f861f3c50d8a4d0ede1b8451c8acd04c900761e6864d00461b1416f891f11ba26cc4bf847b02ba03b446783f3019e0f8425e84c5003a050c0528303117a23fc262829b0cc226cc435897f02ba12b41878a3904de09d408889e707d6069c093824486070cc4521833482231f4c3aa830b14ba1c442898c2f0e3a044422d8aab06050c3e3b3876b093a1c1456641438536198413b8a55061e1d9c3b4876b14361d4c39c8705156a1b04566814317590f8645e829b0cc2057446789b310d625fc2858353090609dc13e827511fe12b41f089e718c21d0c064803510050f863e98a0d0eaa1bac3cb8795174210dc1f0840508022a8c28a8538895b1d243818bce87e705744678023079a0b7c48f89b310d625fc1f987a50ece1dac50d8a4d0e0a2b341328483098a12b2132c27d04ea09921f9c023079a0b7c1f9891e899f17345178607047a08442f943f385f2057446789b310d622f41f984c50842133a26bc00b145e03540648376899f26cc435897f02ba23fc13b83610ece1dac3828acd095b029424eca4d1436212c132860d053e0a7434986d3159d0fce1a9848304ee09f41f9448386a6057428588cf06c2020e3b587050ed228343b38a4d02ba0294041447b879a03b443a8af508f50a8e151887288f7008c1e680ed112e0814439847b10f203a4151c315054631ca23dc2a505761c240cb819b10ee26d4447420585be03b443c889710e603a418a831110ee0814067445f88aa03c423f443f8caa1d9c3b48a4d14421a4c33c85df151d10e620888fc884f2bac5d84421801603245fb441185a622ea207c8bb07ff23f41698016821f131c32a86ed0e1a0f4c3e187c5141a28843ca8679021e16d42d884ad14b90f4e37a879b098e1954467850b07a6297421b85b107eb0dfc1eec43f0cf10f4e2da83dd16810f3601186c2878b195418a8a2685a7002c0b442a390ee08160058708822f0c6c1948323122a033c15286671a1203d418340238046340408b41f790762d420a4cd3706c1045e01189dc817f002c606407381922962011c0731676008c05f831b06520c8c0678667054e34241838a7f01eb02f408b40bf82ba03d40678661061e0d7c3b387690ed61db43a98a4d141a1c143e58a89066a2e0c46780bf057a18cc15282df16f603fc06e86f905a60bfc18081730c260a8c102836708be07dc07540bf82ba0c3c1af876d0f96233c3b5870517aa19843b38a4d0d262e0c19a8a890ea6286c53f829b156a00ac55d82ff04ae081406f8111020a1c44389830b017e02940298b6b119225a44ae82ef0aa503d615380f502922ef4052804c82930bbc15d8033078901360ae83c11032199c13b83610ece1dac3b683191436293438287cb098a2a2408280ff15da013406e86af12ee273c4c8884b079a123c0a440f594fe2dec01983c5177a029407a43c5815e) (ReplayFast.packedGroup 6 0x15fc606804d83362a9201ac001116602fc47a401d80020c8c49982a70652245418d89dd000b0b7c5bd863314920b3c01980bb02e62012000c68b06aa0004002801d006a013403289f902ba219c0c0897b135e236c45d816902d629cc16d891d0606274404188fd013a1d9c3b580a5149a1c1425e84bf098a03fc08280df0042001c36987230f16197434a869309ba178c4f98ab105da0a6c00b40a582ba0b8204ec15d0f4a08941b040838d8e1744146819f02520912032c68b06aa11640008005003a00d402680ed13f2057443380a500ca12f4262808315060594093809d0ece1dac3b68753149a1c143e58aed086627ca04ec1810f4a28e4137822511fa203c4f940838002007401a804d06aa1a2c00289f900ca131425e80a502ba219c36380830ece1dac3b68753149a1c143e58aed086622ea041c7a51472089421c4065814a0574433808302c60c6408287a514721c043818705044a293450687c71512252459384650a16141c1b48bd3015a23f44f9873306fe27b458089e4809b0d5434580ed112a00d6026803505de00145de88dc809b019401a804d019e02cc0ae82df05de0074002800106aa1a2c076845914fe027425e8a8302ca048406480d501561d9c3b58a1b0e0a00ac0ed810481571a2c1aa878d070101360598065003a001434580a5018a1abc43680ab009a0d2c47d409d82ba0f04041809d020a0da45c68702818b00d405982df14fd02ce032803505be0074002800110d625fc4d9891f0166033c0ae8111119e029404e84c5061e28e40f181d9020a1d1c01540b3800a00d4032801d05be247c0ae897f10d6044446789b30002029404e84c5117a0c3c21087a51472089447f409d814a05740418319020a28e4380870314362934506826500521192032c3550d1603b40028987112d00d6002800103020aec15582a90156344200ec323002e00040028035003a0ca403288db05b62472032c68b0002001418d803513f234243338355082223f40c589e51176049447c40398f962f4200ec181003a2de423b403586520c8c34580cf003a0bbc16f891f1186227c18d8d0906aa0464092816718e2062c5f9403180620182002c655000200d401c809d000a289c1e28064800b000401a8039013a001418a8323081d0016196832b0652027448e89af05b6001446d409d82ba131c32a82ef05be027451383c511c60c4421184e1019e026404181050e021c0c3828a4d141a30943e38693180a119428585970a6210041f4409d86520cac1968477121a230c002831511c2021644f80c90016314a002c15d098e02845af881710221dbc37087a1182630843ca81e3000a040a01cc68b06aa03b444a80350cea0d543458204806b00040c080390069020e05281e3063228e201cc655007100d601a83550d162ce2037c31500cb0c4420740358caa00040c08035007300e468b8a2680730c8c5658016806b131c33a80010d160d54076882710fe0a8c0508b5f1116202c0748a4d110600740678323167e131c5af880b149a1954191869309c220543e58b1b10221e843a98b2908ca184c1bd8abb0e66094c2cf8788803b060456540018d160d5422c8023079a000401a82ef05be0074194891e806b1a2c1aa84590046000401a88dd175222f201ac68b06aa03b422c8023079a000444b8035117a00e447f806f00c900e6067803902ba1a2c1aa878d0ece1dac526870510b6041407480571329019603282ba80df03241548bf680b70aec0648033032e2fb201ac68b06aa116401183cd000203b444b803902ba26cc4bf886b054e016c25f84c5117a00d406482bb0066200c052834b11fe09dc51c8149061e037448f86330689016e345835508b2008c1e682a7000203b444b803902ba26cc4bf886b00b61f0c3e787c5022229343b786e1141a0d8413e827704ea0aec47f8033032e200c0b18af9164e02cc54f800480b71a2c1aa845900460f3400080ed112e00e40ae88cf0dfa142c28384e313a603a44ca805b11fe09dc0418a3880b70a9c5bb89e7174232c201cc31b06460ca449e891f054e18cc16788bd006b0a9c53482ba800b00f460c4003862a31cc15d80990066000a000c68b06aa11641e680ed00020c6c1918329002e0a9c002847b10f20bbc3198af0800b1a2c1aa8459079a00041918017065a0ca418d84c70caa008c076815d000a01bc661850b09c600d4051809d163600e407580c500b500e61aa803900b60c5433e8a231825016e47980e911d500e615382bb0066069c0cb8039020a1c0c3838a0d184a1b745858464806b330c27184c702ba2f4419683290caa00d418a867d102e204437087a117aa1e5404240359986138c1918017054e0ca418d803501d6230447988e10c622d8468f82d106862bac07884190f6e23ec0d0805b0b1a07ea075c2a719160aec46988c30066065c31882d101e21efa01accc309c605741918017054e0ca418d84c70caa1a2c1aa803511e6238431882d1059e03740d780e911d6015c08181ed0e060d5c62240e98c62123c59a40358646005c15382bb032e0d9c3458323002e0a9c15d8033034e065c01c815d17a20cb4195803506ae0f4c4298703174d00e618d8bf30fc618cc68d40358646005c15382bb032e069c019815d17a20cb4195831b006a18cc16880bb00720f4c3f1406f854e131c32a87c30f9e))))) (q (q (q (ReplayFast.packedGroup 6 0x2b2c1838033017a12421c3c62d10b904c609881350c1a0b1a0b7c29b0cc205bc0154139870e119209bca4d143604e409b8ab9058d045e223871a821709cc085403b86aa045a00fc03b003d0e6e603839a82170c5408543cd8ad6250a07ac2a501e90556260849a822f045c4f040e581ca0552061c6b90185025e1998a46803f025c00f436f86de2e42002c2a500090ea62b38a0e808301041d443c58c7e117a1e1c6390b4d0f0631e85dc84770e7411d4263882e26e2017c263005d03ce31e89ec808b01140798092876f2f0c5e08c00844f089c45c4395819e22540678842844f0c54188822711f50e06609883d16bd0dee06789f2844f089c49c4367899616d433c436194b622721abc58705de068c494434b823e22e219ac1a316f50bb6194865505621d9c3b48a1b149a28845a982cb0d262f1426582ec85630ca432a8ac906be0cd41a5415f8b6e057c0a98a28819f0ac406740c385c6030a011c153004506fe39281be819f033c45c80af023d033e00086b1019d0d2e0ac827e83831e9c40b8a6d09a62b0a0afc0e7065219540a38cff066a09ec40586ef14361c9458e82cb053a070204fc3290caa329c3d987ab14761dbc510881f06ba0d7c5618b5f167e1a4c68c809f0b2e057a1a2c15314b90c663c28825078e11bc59f430f8f6628ec3a8881f151a0b2a186c5b50b6230aa181c6d719d90bb612b878885c320e444f84d711c10986073805704ee26b41428a6104c21d9c2dc85b3036a286c258861b14010ac635c8000852b1cc413b8ae905290abe2d78ac2852b1dbc370873118262fd4581810084bb1d4406e825883e7094c0e2c0570ece1df44058c13178e30741e58b5f178a0972067c0010d72033a097c15317f9033e4fa812f11b207cc0e28315062223ec06781fb844e22e20e2c54700021a2c22c829512360abc0e281fb11720ca44d588630caa19ec142827711f6020c11380ce855f0ca445c89771356218c32a89e305462d3c2da85b111f6089c067808304a619f43b384c3183a304c5e38ae085470ca432a867b14520a14405881102a6056413a8a1b149a1f5437a86ed03ea1a4c3fb8389031a179c2ce8538852b1a2c22c82df038a16944f18991196a0dfc093819284a70a6c32a8a1b0ea6293419782ff0d262cfc255878882df0bf40b781c083f716bc15c8b80838b18bc66c81fb038a0eda097c12f13e9064602b81ee825f236409789eb12ee26ac43182f105be224c48d88b9040a0c5418888fb019e064408f420583720ca432a80010a02081460e835f1826054c37a877b0f820894129880b158619f42658a5d0b2e1664349882510421d443c18259140a1554073826d8ad20e9a129ca1b120609b412c42258986111c59142058caa1d9c3b48a1b149a240c51082590d2619f407380e30bc2132c26186ce825f27d446c8205135625dc4f5891b065206e445c812f0a520894067802b142e0a6c3a48a1b0996130c3aa8a210ece26b4639865505fa10ac5614225854e094c15d412f865227ac0f988b9037225dc4d588630caa278c112851111f60a54067802b142e0a6c04187491436132c2618755185e1d9c6398655158604bc62e429581920a9c0c8824f057509961538b76840b081446c426182b2014c598420593d607cc00089f50caa18cc10280cf064622e446588fb04ee1e34112876b18b21c1439689910ad22d52102c0f908b2081447d822511722dec129cc1f1795093e019801a844b33444f182238a220e52102c63311962dec019819701b602ec4c441fb8932299a0f9c429112507b635a89f2838f068c5bc41c38346160c07c83b5038624a20a2c58f052a05140e381f2828b163c14a81450125070e0e18bb083b718fc57582ae83b316bc0268bb0833f0c5421c419391f6059e46588b882cb210c44a416399fe16dc40887d512c5057e265861a8297194435c8592829316943d8412799fe16dc0c587d0824b15a446d41118b6a186a087c67b10221f544b189e481db132c3b840c3839215f4319894f091a07141e1826101860ac452c40eb898619f2062c19311b502fe44d81a10fd102d60d18642816714442b38b9c815b18f458b40ab82e61fa200ec6550eaa288455d82230cf5000600089dd0002007446a8035815e3032011c1590dd9007600089dd0002008c01a818b13ae060c0c4818116f6245400e8d02813b1e343b38065943629340158b5b0d25007613b801d06aa1a2c0768001111a25b442c89a1062a335414287670ed216bc2d985b9143629345108b81167e2d7c4ec84a704b22b5c3c840358002340c0008c0d06aa1a2c0768001111a0074459865511ea008c0c08b7b122a25b442c89a10016033c188829b01060272011c68b06aa1164000801d0046277c32a8035019e0c440558a5504ee0192055c00101563032041c80b0106286c0d8802a8157000447a868b06aa116401189df006a033c18880ed111a007432a896d10b226840b5819716f6245414d8083013b2d7c33d84cb09860274052c76714361d4c3608ab4813b16bc188896d10b226841ae8bc7183a304c13789db14ba08f42d8817d145a275a041c29b06221954405881714361d4c526876f156a0cbc1988abb05fe2cfc3498c13016a167c2558aa2806b0d543458001003a116401189df0caa00d413b89ad062a01960a3876913ae288433d85af13b6) (q (ReplayFast.packedGroup 6 0x2ae31785710a36155c1358c670a7e150423382b30155052e02786550296122420a42d5931e272c48a8cdf13b108fe2448039075e0ca4196832b1186242c483883712262454153805702ba014c48c862f0ae2146c2ab826b1702119c2a080ab8b4618ac338839880a7138c1d285690156014c3f28431086a1392027c2ad091203e4027403581ce00d2109c111039900d650d84b100690736214800304b603e40e680cf137a0d5c0d182ef02ba06bc68b81f5002e0c8c1af8767143600ac19a891083eb0bbc0d18aca839b10a4001825b039a005c1918311019e262c4de8b9b11a107360e680cf131626f4468839f0afe2e6c18a88f1115e318439041cd86360ca4067898b137a2344488805705be29240ae826501ba23c418a8277166106f620e88f082131d9c1af40398caa2efc4d0882302ba00e2001c0030606040e06b88bc8007000c68e8302806b24d458e4003806a0c4400b8103062a0a9c00182ef0131040e01a8311002e0c54181825b021206f407c88a10762122434583550222041c06b80f911420e8c2448631089e012444f88a9172a22cc41588a5113a22ac02b856b039a09bc08184bd1996104c16082b9042608fa081c0570ad6073413e8275065219541a988e30dda137441a80dd02061c043838a1b0e820e0c0fa42c18826338a0e6c32914721d9c3b58a750e0a1cb408182c103dd06f632a8111082a052e06b814a83770f3414b808703ba0b2a0a5c89f115222cc02b83cc821300d4181831516f6030e06b80cb01b20d82055c4df09821b6a029c50919360f22027c63305be2dec06b80cb14b20364055403d8196348a01ac30304b600f4061803501f222841d88489031a0bbc16a4035818600f4181825b009e014c01a805591aa234c46184e30691014e0c6849305de0b541d4404f8222013c01a88cc809f096c027803584b6014c20a845b0069014e1948ac6809f23540ae85110aca015441788c911a6230c07383a5065228a420d855f06be16d42d881bb037a013c029876709621132061c03d0606096c0618109143d030e345835502960d9407c868b01861ae44f5414b8d16151c1d8811106d1042601e830302960ea4084818c8187030c0c6c0d71135052e12d80f90a8e052c16f845f082a138c487831b0c95052e249863305be052c35c897101bf0364065801a807b0c0c50f803d04b60c0c02b81cd01be1224227863100920444563832908be05743258c990abd037e02b8655075e0444187830d031a061406f8ac7079a117a187c969120e0f344b6430d80ae15ac1dd830d0aea19541b68ac70652039c1e684210abe0c3c42c87671016054c0ac8c1d0cf62f142da8c150c36112c239430d9236276c4bb89ab10c60c321ddc85f134e25cc4ec830d12310ea606b88b681bf244c4ce885501be272a1b6c913133a215418689ca839b0734181868b06aa04441b2c48906d20b9633483b0839b00f4181863304b603e415282df01b2032c06b8b990fd2073445b41118d7207e201ec25b0caa0c0c07c8547076200f445082e512ba2124485898d0652039c12c874914361d2c5108767103e19ec5e28c13183a044459f42e584b6105466f8ac680ab1094211899d1a42243201ec303143e0c0c31985470762075c345803d09120d941b4403d84b60c0c2b383a90776105422f83a509c6192c01e82e500a90da6244844f192229bc1f784af15210b961b48cb706d900f601e803f05c9117e06b88b288b7138c325441581ae22c21ddc425133a1f944d043a98c66151c0eb849306cb0b7c0a5430386060bbc214825b019e0e7c4c589c7137e26f40ae8365122222bc1ca88f1033a10ca1cac31515290d962c6825b019e343417781d7054a000c31980cf0b6e33fc405881710221f743b786e106ca1f541af81af03920c6c4e08a490a22159459580dd0a660eec081430384b610a40678851133225944c589c7137e23444de80570caa10ac4788981122222bc1d48415031a06141ca80df865205742af864b1452037c2708302882b26f402b89c70caa10ac47888af0ad625944cc8851061a0e561888415125d0e0e1c183c6861b0ca40ae8655072a192c5148a130d261384186443385760aa439043cd8652039c56a43a986520574067898b0ad6195402b8965133221442a383cd19be06e41d887850fce20944dd8b1107522cfc68c863101ba037c2f084e1090a2c3c1a783cb053a2c4a215c3150b6e30e2214c6b9073d10860738a1b07c22694165441d915e10560058720873f033c4e142638a3a316a11fc263073e105411f44198a3615bc49d853d078200de01b837088231a3c2a6420999d61a4a0dfc27704fa08220aac1bf0f1501561958569074a1f9402a85e10992141202ac3a50fca05542f08a3500aa2c3463d434f8a220d3c56d4395904a20743b78a2118f6325460e8bee84b7096c069839484a70d7414287670b6a16c41294395872a268c12d40f38c6603ca111c5670445096e1ca8888836f07fc0db85e504b5101634986950bce0f9c2cf859d09de2aec222871e82df0a6c50d8753149a00ac55d869304ae167c0b785e70e4e1fda1f9c5b50a6502b616d80ac81ef0b6c31e80f6859b0b6c1f9863f057629cc16680f100661b32200c5ab02fa149a1f9c2db15510fae46d8a7302d10f8650d8a4d19062c721e9c31b065211dc68482a70cce) (ReplayFast.packedGroup 6 0x17340d3816901aa147c026854300c2181457340b78caa0c8c1888a2717b61d9c3b4876b0ea62934510870515862d7c498840d09861dc43dc8aed02a6008c27781ff15720bf2056c00304b6236c4c989c5117627cc02b802d01f227441d784a1015a23f42e6844511b6264c0d38b0113da26c40b483a50a3e150c1bc879f08c102b6001825b13f2195402280170646236c1888a2713ba27cc4c9802d135e219c4bd8bdb0ece1da43b58a4d14421c1459f869315862d7c49884dd09d2177c20684bd0ee22bb40a880230a1a346430189ed01e62d32022c0910089025e34080538b7216cc3c8404580a6000c46d802d13f2264c4e2804508da096c4f982f900ae19544d7886712f6103c18a8277135a289c3b387690ed6293451087050e5a2b0c5af89310b5e103426187710f722bb40a9802309de346434b89ed04ae31bc49d4045800627e40298993005a27441d788db11760be432a89af12f6103c18a8277135a1d9c3b48a4d14422cfc3498ac316be24c427485af081a1dc44f98869135e219c12d804500461794064841913d9014e02980918006040a029c0031326096c4e289f906360ab417c88db00ae00b432a89af10ce25ec0cf88bb081e09dc0228159019205a4029828f0a3e27441c3863f0ac60894048881712622b0c2dc8a3481231b843988bab0201014e00189c5088a26bc4c9886704b627e445d802d0656015c32a897b019205a406a8b23051e147c42e84c30996158c51a8295102e24c2022c85711b500b6001802d0002049a016c00313ca140402980170122049c0eb800313f20c441918655132626bc433897b04b60dfc4b5802d123a0114052815302b2025c1428ac90b6a16c43b38a5d149a34640b7409786220c8c32a80c502de202c5428367178a09fc36a824b0f7a13bc04b40a585360c44191865514520d7c2da80a4808b0c441bf896b01ce027c055815f178e0bb2016c0ad08da0a9416d800313f2264c12d837f062225ac4f981d7064626bc43380f9016e2f1c1af835d02b209bc06289ed039215e40228a09005a1eba062c6550a2215940b1827f1a32292c59240b78caa26bc4bd825b0ece1da43b58a4d14421c1459f8367178a1b543de8bc309dd02b615282db000627e44c9825b06fe0c440eb8323135e219c07c89d101562f1c1af835d02b2055432a856502c60e9413f85e504960822055cc3f0ed10246001899313f2014c00b88db04b625ec43389af13ca024448e8127062215ac191837f040a0a8c4b585b50b6207ca048c2bd0006049c0018053002e0c8c4f289f904b6264c02b856b0622140432a89af10ce25ec1bf896b038a1d4c5268091015a11b405b815302b2195459f869309de1eec3de877906160eac2f180ab0da902de188835f0abe1da42e28a210fda0bfc1b38bc5016e0a8450540ad84b6000c4c989f9062226bc2b5837f10ce25ec4b581c5149a116402b83230caa03e44e884a1088a2cfc34985d909ba13b425e84cb015a0544286842f07961e143bf876f0fa6288460e84b7070102b6188832306be157c3b7831881230dfc4b580570ad619540878d19167e16d42d887710f72008c1af855f0ede0c6409e84ee80a7000c4c98053012224740eb850113f2279421c832904b619544d78867062a33fc1ca81471016054c0ac8273149a22ec03f830b167e1a4c3fa87bd015a057c2f383e709dd02b60b1882c8123014c00189e5000627e44c98091015a049c16d863f06860ab44f98045029627b2022c2db03ae03dc0e4857901e201140628478815b0b6c15682bd03ae000c4fc8655132626bc4bd825b01f2274464588fd0b6e33fc40588110fba29343ea8b3f0d2613a4056815593da03cc0e48b98815b14442b28d1905120cfc2f08533030e0df40aa409185b60ab400189f913260c6c05689ed012227440ed814b01b22712048c2ad063602b44f685650a220b6c1d28c8b11fa33fc40587dd082202420a5c1630871014e00188db0006264c4f28053024f2714081c0d7117502ae1be85b5078e1e0433d409d8caa0156111843880a715ac4fc837f024e10e2023c0cf138d000e0018039819e040c4e340038006096c3458355039a084c01c81f5002e24940238053064603e422f87a50c961d9c2718a1b12260a1c1ab405385de2842027c4e317c9011e07c868b06aa18cc1718a11008e25c42c3828b034611a406c80cb06ee150201cc213039a1954001825b01f21a2c1aa804f0072005c19183110156014c31888a1076215c428d86c5160201543d287670ed6019438288c312fa242a02ac323122a235404e88f480a70c443458355075e0154029814a81571a2c1aa80ab05ca18cc2278049146e324453780f1095e12d4665841306e23204240403981f21a2c1aa823f0072113c31888a1076215c428d8107054e18ac337867107320ae42a04039847e1a2c1aa83af0072014e31785710a36155c13586c50bea2e0201cc0f90072235c16a8655082a138c54f864b104a208c18a87510f1e331448d857f05c100e601c8329065a0cac461890b120e20dc48989151232015c0ae8052847f28fc06b857f1171013e10981cd0006096c244804f0156005a0a5c31106460b543d2864b0ece138c50d89130e8a2732055c18d06220c8c22f815d0f4a1d9c3b58a4d0e0a2e7c576898c809f12241d7804f015603e411f814b11ad))) (q (ReplayFast.packedGroup 6 0x219c4d786f50ef60e9c3e083110caa1d4c3ee8a4d1462154459f85e1036613bc0df84ab06010126001848b005a27cc21e89e510d20c6c1918329002e2474153803913da012446d82db03b62d840d08144809300b404e4039875a31442bb83c1079e0f5c3ff83910d3100d601689f90a0200e4016825b123a0ca44e880e7135e219c02481d7006a10e400b831105362ad462b8a1b09da1d9c158403584b6039c194802d135e219c18a8a8502be202c50d83e1006a152c1654049805a247419488bb11b626d402483fe807300b401c804f91b60b6c1f588ba807300b432a804f064600e400b805501e5013e0168501136a10e400b8049862200b44e8865512f6012402787670ed21dac5268a210e5a2cfc349836715862f1427480ab0f1214b42988c2c809f00b44e88655135e219c4bd8003076a096c6098c1d178e1bd437780410f821fdc0278367178a0e02027c80b102212c452687a116a2101407082a10da60e245364049805a096c4e884450caa26bc433897b00060ed40248c13183a2f1c37a8b230986132c3c88bc50bc22312024c5110ace111432a87670ed21dbc5268a210fda30bc5b18b3f06ce2f1427482928077195401689af10ce25ec12d8367070100e6152802d13a2096c32a8003076a0c8c196832b002e067c21c827704462a140c5880b102e12c43b7873118260d8c0208b5101ba03ec2ed402d800600e424a802d03ae0bbc05780cb01ae2cdc30e80bf057500e6067813d005900be31982a500e500b6016818d000600bc01684950c62113c024803900762dfc05382b90d0e032c54b403b84b600e40168003092a00bc357803b01f222841d683a3089e18c405b89e31236053c4f5403b807200b4017863100061abc5bd82a501be113c0bc862b0cc619943428ae5003100be001802d092a013c01c825b01f2023c08480d90d5e00bc01d891b139e138c07380868077013c6808038805f00b402780390006096c345831b065200ec23b85a110720a9c183802f0152133429085a90b5902a615384950d5e02a41ec8a7b0b59042646a88d31186138c0a140d980721abc01680d704b603e4001802d092a023c02789db01b2246c4e789eb01ce0a5c12c4043892a010a06cc329113d02de02780390006096c345831b07a600ec23b85a1054e0c1c32284011351023e31982df16f60a9451f8b99011a023a00ac2df002a2022016c02d0071013e3588038808b104c235838d07f900e601c810900060114247825b01f21a2c1aa8111024a228406c804f06220c5400b80990006096c07c88a1075a0e8c227848f0c62035c45a889f116e02dc0a7c7e1168e13743f3825d08fd036607483930d8a036406582b914be0dca027c003008a096c07c83550d16123c0848111024a22841d6844f0c62053c027889a829f035c092404f84b62e5444f88b70652013a05bc00304b60c6c1948477122a0a9c05b85a10fde18ac18382170a4d052e1d6814c824b04941888017062a033c0de41258d16096c0018045091e04241aa81110caa033c468899912ca26f4488815d06520d7c32587670ed613742738a1b149a1c140a786931382179456d86490209042635c81f90851013e53b8108808f006c0cb88fa808b000c12d868b06aa011424a80470222013c4ef88dd13a6247c07384e30652021e14b82cb058e021c30683cc809f096c32a8415158e0ca4073804f08bd021e0ee8086822318cc16f8b348153189429182c0808f044402240438b0a0e4c1ea83cf01520364021404584b6011c32a8125019e26ec46889110652039c214804509c606ea092c25b01f218cc5bd82df054a2e640b98124811b0b7c31982a5173202341348b97149102de32a842b1139000e0a580b7000600044e241438652039c14b8b1d02863312001c003016e07b20a5c0b7020504f645780d5019202bc3f94125819e344a05bc0030d5e07e40164045819e26f2016c0cf175d000e001802d016e011447e812706f622ec2c1809f98c205a2022c003008a2474016809f08da02dc09389f906f603c62c1825b065222ec03789af10ce25ec0d1826301e203dc087c76914422b0c2d7804d02d103de32a8a2706be0d740a9815904e60c2c37a87bd00a613bc54e40f1894a25ac30c8379018b172c2a240b7805a000c022891d11b602dc47e812704b627e403789af10ce25ec102837b160227b205bc0031326096c46d8057008a247419489f900de19544d7886712f609dc4d687670ed21dac5268a210e5a2cfc34980b7053a0a7c5598ac312621034253878b17fe1b4c09281890f1206d40f440b78006011448e832913f2195452686930bbe286c04f802d15b60b144f681af0a3618ec2ac856f13e502b648e832913f2195412d88db135a1d9c52686930bbe1da4510806f135e219c4bd820506f62b0c5af893113da15bc2d785b90986146c31d8559009a073a04fc003008a2474016899313a20ebc056812704b627e44bd832900de068c433837b013e160c4f684211276202c15740ad84b627e44bd891d00de219c07c835511b60bdc66f89ed117602b447e81a716020dec21940ad865226b43b384210ac60982048cd1904fd0186156825e808b000c01680451326018404889c480c3096c1bd82db03850116048800313f2011400b825b11b600b44c989af10ce25ec4e289f3117602b423680b711fa) (q (ReplayFast.packedGroup 6 0x37c01380290465037e3c886e9141601a40b5823318a62df45d840ab8156205a010c06304ee093413d8001064e037c05688110f422d6440a87cb10221e8440b86e100422f5465c80eb8dea1f041de40ad80aa02b42dc8680812f023c010809f0dea015404b4021902a0a9c18d80d9011e027c37a83090f820434279809b00a6032c153831b01b20c1c04f808f10221e8440b80210272202c153831b01b20c240868967011e1bb404f800702d602fa010c6f50e7e1b8411080210f21037e193806304ee093413d80010986132c05688170dc21cfc02cc4c701b2023c02c40d98cda032e4f080c593ee1ae44fd40598dea132c26184c704420a9c18d809f060e1e4402980218b2a2b140fe80f901fe041400f823300422b0402c816b030e0ed405f88df13f60d5c4f440bf981a1a945d840ad84f624c45718ae1015a042c05bc6a310cd02b6351897a81571b8407f40618ca619b433d88df124216dc03089e8815302a446a86a911b102a62db80a90d52245403089d681532d3c030891a813f25b44c186a912ed026604f809880c70a9c18d800100c6091c126832506c61da43b58705013e026421c885315da063c05482df14922dec1678005017600cc0b9814903a102a6470889f122a002c35c811e814f2a4c02687ea80c7018c193813f014a10e4000808303f602140cb86b9181902165bd8084814b214c3e28cb881371964261811680c7000404f809905f202740318761106620ac005809a80c70004031886710de1a8c431406380020c6c04f8099013a0be4185807f0dd61bd43de87350f2e1dec05280a71016205c40887dd0ede1b843d087d506c603fc0828acd15da2f2416180e7057e078c0f38ac1074e020c0b580631a4a02a4304860f0a3208942038a5c815305ac15386f70aa207f43f58307160219b44fb40a78002027c04c809d06161ef43758797014a10e437a877b00aa13c405483630ece1da43b584b10fba28343828b6d179203fc0828acd15da020c16182bf15820e9c056816b178a195c05385191a4a19ec0c081e50b5e2e042a887ea81530c2c3de805509e210e437a877b013e026413780a901fe1c0438184b10fba28345b68bc9010602b45e286570cf616bc3da8d25034e2e043f581b9015502a6137805508721bd43bd809f01320be416180e7057e020c05487010e061f745068bc9015602b652e84cb16e102ae5e286570cf616bc2cc85970f6a34940d38b810fd61554136854e8153039c02a86f50ef601fc39a8105159a2bb40f18091074e2b04053820b14ba132c33e8609164e1b7c38b40a782d62f1432b85191a4a19ec0d385af0b2e166c5c081710fd61f9c2aa40a5813a000426388530e061f1407f8aed1986142c07384f507be10da031c1e303ce018c5f485b10415027e21c8c8f015e302406a889c813b2f8c56f8c12812325ec4c186a312ed023e6448866810f288402a8a0d0cfa1a045a98c050cae102436a4083920223d435488fa80ab1964075404991661aa445c403b977e19544d94039817a036a01acaad06de14dc5d185328063105c018402d871e031200ec2a505ba0d02000c02d020600b44e289f300061ad40004003805a040c01689c5000200b401a88bb000627cc2c08083006a00b44fc89c50076012448e806f0caa26bc4bd8039002e0a6c02a88db003a1d9c3b48a1b0ea6288455a82ff16be2b0c25484cb0d8100760168049123a00e400b829b04b600ec03789f3159200743a48b1d01e1015601689f9138a00d4024803b03ae02b402a4039805a00ec12d8049117601bc00189f30b0219544d7886712f603e41aa808705ee068c0b4851f009a00e42a085af094a0de433d881710221dbc3d08a6d01ed021e153850f0575012601688bb000627cc2c080490107027c47e4049805a012446d82db038d01260248017007600b4037800313e616044d687670ed229345108ac30b5e01542458073186a0f12039c04d051e293c3ff4055935a1d9c526802d167e096c4e8806f0ed228845af84cb12621dac3828a0d0ede09dc00189f30b0226bc0e08be3076e06dc4f64049805a00ec45d806f000627cc2c0843900c2236c08789ac807700b44f9800306360c8c1948017123a0ab445d89f102d200e62c0851f0336136c1318618806b00b44e28001005a27144f98003087a27944fc803508da122c0248039123a22ec01d88db00aa23f421c819d002e24dc03989ed0c760eb43a784f70c3101ce14d8311005a236c4f988fd051a000c2c7825b0caa26bc4bd851100e61d9c3b4843f14361d4c5108c2f0986132c1988a8a80e70a6c188825b0caa00b44d7886715920d7c5e38159012209fc41282490eb20bf202ac25b0caa00b44d7886712f60c541ca8a85028e09cc0a981590046202c40b88110dea29343b787a10fee1a4c07b83e70986111c2f385110ff601cc63e403b84b600b448e8655135e219c4bd89b50872005c1888083040a0d9c5af8bc504a6130c13a827d068a029201cc0490006122c236802d138a27cc21e89e5007227b445d803b00a901ce1c48aac80ab236c16d83ea80771444280802d0caa26bc433897b00060ed44da85670872005c188803b0ece1da43ee87d3144230bc314836716be2f14261878b0ef21b4c1d38b2080770c442b3851104b6304c60e835d178e01544058bc50075015600183b5005a) (ReplayFast.packedGroup 6 0x9645d891d0c720a9443489af10ce25ec00b865b062219d41aa80f9001e27740ae84c7101a19f426e880b102e204434d84b10ede1b843d086c90f2a17e42fb85f50bf617b42f785eb004a236c63d8acd18461bbc47e86d302d628ac0e8806d00d60b5c3ff80ef012500964f68639054a116416d802505a2274424f83b301ba111423a845d074a0de41e78992804b0a9443482db03b60d340d08d2c801f00042808c76801b0c6c00688ab135e003c4d08001031e26dc336884d07ca0f8c1ed807d00f601e41538c8d004a23b43f78074804b057421183150149003e00086a5136d0036000800d062a003c3368901117e008600580d51881003e00683150636000401282a706360034184831508b203e4007889d004222ec04281a50071008600788bb0f5222e2007c31b001e1fbc01082d280471a8c14c40218d46047a007c2a7063600341838315001e2384010817516f623f2010cc8d0041003e153831b001a0c240898c8d021a0c1c007831506b20004192832700460084419801302d605f404980950dda23f40c788e710660a9c04c862b08862ca43ce87a712ce1b84566800680470a9c6468307062a0864010400f801a0c5418d8001004619b4007887113c2240445f81610422048418240238636003418a80010045008606a87b6801b0004006815102ba0084007831b0045003e336866f0ce2278448088bf001e002c2688071025602f425940238046009648088bf0fde32342594023810610e43f786a518190086006835b02ba05640a9800106aa008c01280f9004e11b418d804b03ae0a9c18483070182008401485af0b6e01245248c7e809322ec48e89f313ca323431c88ef051e24ea014c31b01f211b4153804b0612030402482f9011e1d841288255088a014c02a89310d02132c3b8878b00521ee43ba87370e7613c4258872d0f4211cc23880fb14da07bc0f4852f077206241c54053888a205c40886e10e7e1e84118822f031606240c180530996102c22e405380d21b9c3ba86d301c229b457b8100804f0c6c013804b854e185c3368921117e27ec16f82cf01922dec01981730f99009e11082a706360c24183802100b231dc16f81d500c2009a012c023001a0d6c0ae815902a60be418d8001064a012c031808f12620154073830b00fe1bac3de87350dca13c45b687b30f561b843a8873f141a00942dc8c00804b24c433d86810c1a132c164802503620832025c08f06161bbc37a86ed0f7a13cc06c808f054e027c1848307021a07f40298067053a060c0d8822f0e6e1cf438a881315a1008e006815d063600041aa80970046012a03ac0d50d990096118822f004a01a2031c46d064a05740ac81530002202c2588b6d114e0c2c3de84f107be0f9c0314023863600341ad832500ea039c2368001012e05740ac8153054e02441848307021a07f401185b90b66018c02a8a5d15c2305435c886680c70c940ac880b102e204425886e10f420edc5b64023800202440ac81530046015449886810996297457080b715c5008e4058817143612c439f88a7046208bc0978023004a018c63e816c80eb00040ae815902a6023c09780750045025e33688df00ef22fc27f89fa80eb023c37a830b0f7a13cc04782a701b202440658309060e02fc08681fd02d6019c029c05300aa026c40a406780c6015449880ed0d01018e405881712ce1cfc3698231004a08ba030c5a91589009e22b802680530a9c17c831b06120c1c06081fd009208c41178791004a1ba43b1806100d1009e4ee89d10c6e13e2006c063001a019c1b18769144224c402a876d0f961dac3968705141a009c5ea8acd0052131c0cc850b0f2a30145a985b700a61b5c3c587750716015c1df8bf480cf132c2dc8a5680c301dc03a833a809325ec524890680530a9c18d800106aa036418483070052012202cc457123900a60008063001a0d8c3b48a21013e023c013893100aa0c94193805914ae16e401440598002018c00683630ed228840478027126201542658327064a000404f8029813a2972013c063001a0d8c3b48a2112621d9c258802910a611b45108055063600041aa80f9004e0c9c5b680e709e22d443dc87bd06d61dc42658086805300341b18769144201543b687cb00c60c6c00083550052018402584c71972021c09f892a80970a9c18483070093008422b8c76805300341b18769144201543b687cb00020c9c01484c71972021c4954029864e0c940008063001a0d8c3b48a211262015450687390ed61d9c153831b01b2023c065809f06120c1c08681fd12ce02fc0b5804914ae19f404b85b90c16282c0338463005208b2024c2a70636036418380cb017e086400983090e0a016404a809302260122013c2a701b20c2418380c1004202fc0bd83c3123a02bc4614021924203d44fd400d8042018c13b824d04f609bc17c8001004e003402580ad027e0292025c817102a1b843e58bd50b8e32e2006c2a705f20c6c22c80f901b2023c065800506120c1c3b0812d0276047405e80bf001a004c10c821b01b6024c08c81230242006421d80b1009603f43818a0d144219f4340860b0b5e077c2314027849a0be418d84c70986132c06c808f0196027c3b0813b01560a9c18480bd060e07f408680ff0e021c0c39c8a0d0152009a002c9dd000a2452013c9310cf6183430580b908c2)))) (q (q (ReplayFast.packedGroup 6 0x2441a408981aa032408f82eb008e29c2040cc171209004e27381350a0d00463f48801000a035c3f940098132022c044808114ca023c009801100120272047c869002600240088ce680df01bc04740498a8e012202ac055011d00562a3801480cb0194047410184d6023a07fc2b5011d03f6430808e81f70f0404740f78a8e074a07ac5470c2903ce5ba808e81e3184404740ef924e023a076ca63011d03ae66c808e81d3300c04740e39702023a070cadd011d037e0e5808e81bb0eb404740db8bd2023a06cc523011d032e2b8808e818b18d404740c18c76023a05fc62f011d02e62bd808e816f15cc04740b38aee023a058c55b011d02b62ac808e8157157404740a98aae023a052c51b011d028e2a383b0814315bc047409f8aea023a04ec7f9000a1c243f4409b80ae2da204cc0d70026002400887e8812f006410f4095912623644e783a11235024e32c84c10cf1024615d8627070d023e4f6808f06aa33ba047c953116e035c06689c1000a2242028c15b00a2142c05181f0810f009c4ab407b80f624b2041cb73103501ee2db8d3880b719842dd40538ad20642013cd15128220fc67a877319e6255435184eb10fa020c4828c37129602144a684c700a61954357805b004e110c22a8b2901b61fe43ce87a70f42002c0cb80af00f6286c52686e11022248c463895112f20d9c0368333065e27bc59f405b8c62193c451884101921fe4154800b00b5009e4a08947107e33d43b98cf319e2255435184eb10fa020c4828c37129602144a68631098e014c11086550d5e21040a683a3010e2cdc1d680e9118e254c15b82b9004e0c6c1998339066e248c04789510b9a2c5454b80bd0611023e2638b470fce1f7c3708a0d144225e4341836700da2972013c4c70caa29dc3ce880b16521a0c23286790c26009c204859700b20fa2043c3a309d621f44a283b11602041c4a882ef15e60dfc46387a300ae15ac422408391463124029407b8a3e28b2029ccf112aa1a8c2758cf319ea19543b986af11ca01ec451808700a6241416f8b7b186e2bf40c080d512961fe404184c702e62544033802f01d22512043c8a3015e035457e87f880a7035c46384eb10fa0af447286551296131c042894d011e18c44a880530b6e019c33c89451022123c2c587d512b602cc1bc8953075a021a047c94b0afe035404180c90ff20ae40268d2f14bd02361bc8c42810b138c2228b6d19ae1eaa03dc07b120a25544728cf319ea19543b982bd010a254454288111146035c4a58079129a023405780d5170d023631884eb098e1f5447289510b6e231c02980b318d6256c4a9894506f215d41d6848f010f0f3c0a585f91431021661b895519e61dcc67a894b098e2d7c451881101aa1e8404180c90ff20ae45778a5e8107032460f87f880fb1f5c496407b91ca30dc6798cf50caa2554351877319e21abc4a584c700f2228c4a682df16f6032407481810066251403387f9183e254203cc773014233ca03ac75b062d01be3178ad280db195c2d8867880d328345108b7080cf16dc1fa404985be0a9431980491731018e275887c80c300044e480051131015631a842c80a72544472818b118d012e33584ba805305cc0bb82ce804304cc243400d81ae270a002c00100420014006893f062227f401489fa801b008400088bf000200844fd8b090042000400289fd062a003201cca2b00d6024a012c4fd02290086010869d004a008601c802113e900e601082270009008601086a313f1008600286a300dd00360108900800b003400089f7000200344fd86b913c2057400286af06be014c4fe40278372184c3078adb190e1552006c027007227d4351800c80730034002803900961a944598b9500a9012e000818f000a1a94351804b002e196c51389da80970b7c1528d1f0cda0d1c1838c8d16f605d403a4049811a074201cc039001a012c351891b0092276a01cc00d00961a8c48d89db000a00e420f84230805016656d8c87168d01561af805390a61da2025c6a50019003e539811e801b003c00289dd02ba0d7c0068768809300140ae8a2706be183450e4039800a00040ae84c7144e0d7c30686590ece1da43b68a1b010e1f2c16387bd1986038c27a400d93f2214c4ee4005800a003400089fa800b0004002800d13fa00a63578cfa804f1a74012c69f13e500360028001001a33ec4f9400d8d461a7c4fc8005800200340028653004e24fc18f8321063a24844fd8001004a24fa013c0490052009c0068017009600e435188d880970124014800d002e0c44002865312f6219c4ee88db02ba131c33e8817102220543b786e10f421f2c6108acd0f2a2c7c369816b17610126352800e80530014311831b004e003400b83110c2e0b6c57582d101ba00a460688530e062be2014c31b004e0014352861705b6109a013c00d002e0c74013891c800b003400b831f06420c740028001124227ec00b865b004b0c4401289e102ba131c33e880d102220543d087cb00522adc4ea402993c2131c16f89b710de19d41aa846d01d2265c58d80ea804b00040624005801a005c18e8321063e0c6c01286a50052001401cc6a302ce196c18889db11f6131c5128c22800b0a940008025031e0b7c1678a49002e1a9432d8311007200145bd80bb006605cc3f840398d460a9416688d880530c74013c6a31235) (q (ReplayFast.packedGroup 6 0x18c01f83b5022e00d40f081b50152039c271844501ca2e3c0fb815b008102a60dc8009017e158c03182eb0ca200fc247814a807f06e400480bf0ac6018c08b86bb014e0d5401a81af007e0af40eb8cb501fa03fc05280cb08da04bc6548c2919ea25dc2638655015220745268a0d00d230940968c0b0ced02a6175805b0d26005c18d8acb050609940d5837304ce02f418240a780c606e40048055057a029c17580bf0ac6075c35d823b015232d2053c063001206e4175813080c700d40048055004e03e40308001163100d602a80a7006a018c07b40ab93ee000401340358012029c01a81b9017e158c0888892814f00d4004856303720af40eb80a70002224c01382f3015603ac65a40ab817e2bea031c00100c5029e01a805513ed00d60dc800900aa0af405380270002226405f856303ae33745298997006a15ac59740a78d76002600489e50ad6264c4f980550ac606e40d78843112a22ec05580a713a102ae4fd800112ae1adc4fc810b010a20b2041c3330626020a053c0d90225022e35b89f880cb039c5198b58801327cc02a89fb001200040858956801301544fd810d0caa00240dc80a50ac628bc071808b002e0c4c45d80a700ca202c34084c71059019652680651a1e03044e840a78ac60762045c0a502360a3c09d85410b5e0de462181268013158c0dc81af001227cc05285bd155e02aa004c9f3037201544fd80b1138a04342b185bd0116021444a804d018e029c004813a811716f40dc805513f602c44e2810d098e195433a80a50a5225ec2b181af007e0af44e883d10182038409780ad01da28bc02680e3014e04ec133800908aa04e40638673112a04840968a4d0d221a4c26e831b01162914182410d80aa27ec000895701b729044fc40b180aa27ec000813d12ad02ae053839901da036c06083af016101560dc81af00aa02ac0a640c5800a0592055c14f037203140d7856300aa0294055810d02b219441788155037206bc086815282b3158c327823b138632cc0aac0051125053e0a786a7004d05461748c1f1061053e0d780550372053608689f280ab06e42b181af029a27cc02a80d981b22ec20a6c14d0ad6053c35186a7004e0544449800502a705244e14151837201ba0a7c6a3132105364f2814d0d4e25420a6c9e50d4632d468e81b9137e0014037888e82971aec4e741498d4607e2096c0570e521e7440589610cf219f42d785b30b7208a411580a703d20de40d8812c828f131c33c4145867201c404f82f4828715ac1bf8a0d0fa61fb40a1400380ae15ac1bf8c4f07961dfc50687d30fda000a0a1c00308b904d614880e28127131c50687d314421e54049813480cf1954263818b00cd04b622e8449088e037a079c19501e5011624a8044800f001c096406d80da19e42da804a8007183c22483f3000504b6038807e81e7147c09640e3828623ea054c0a5015203cc08085a301c504c624a8130828723f435186bb12020004472413f80022c1209ec10b13e502662288098825f06bc2b185df0a920304097413b814a14fa01eca81007904ce099890082730aac2c840af8da602bc0c2829d03621bca09ac06d17d219e430485330c520e1406f413382662c64030413385e2031c0688a810f99032e065812f814a02b2096c58914f904a62db8680824706e402b809b00a624240c4827104f2008a07bc0d3113100d603782f101d5000e001803481bf000c505401f8006007a057c00306dd027e00187ac812f000c583407f8006212a038c00317d501ae00187708097000c3c8403b800601fa01cc0030f1500be00186ee804b000c4ba402380062b0200cc001010d002e04380cd00760014000889900162f7c44b400b8032033400280d501922004005887b032e0004012802316f62252011c8750cb60c442d782a9032e226443c802f004600e43a48a210cf500e643c829b063a2b6c06c8b5d02fd009600280af112900660668005004a29ac00c8005019a2252017c2a9032e30ca00cc02501aa0324066800510020aa40cb800111322dec00c869d112d0066002800b10f621e418e887500022264011824302520062011c65b06220a6c18e81fd02f605f404f4019801621ec32d8879053621d411b812300e201ac011817f16ca189406c8525111e0d3c00c8445009613ec445402381ee037c0114025819a001406a80c91002002c43d81970002226411e824515ce07f40bd820f042a05f409480970c0200e401284530d12225c188865b025a21d444a802f10f20c7414d809f85fa1d5c3a58adb1126027c02a412d950200141778894807721dc00288e4800726bc0978999025a26cc00184c7180e1f0c526803b136e1a8c4d54131817e02e43284003825a26bc08b8457000504be06b88aa8007251c00189b6825b04b44a389af00021a744db412d8d6e26aa095c1330261026e2b4809a805f0b7c0174125862a308a090c5010945047e280844082171afc085411d8d72042a08bc6bd02150456356810a8227030406e80aa80cb0ccc032411185e62942085c10b13b9043e28f8104821b028405280548217043408540eb81d632cc07e410d88be26f400287728217125c4464109874603743ed89ce806f0344063801a8013002401b4039801200e2083c00906e104160048376820700241fb409d80120fe204cc00906e9023e00483ec8117) (ReplayFast.packedGroup 6 0x5140c280228007000c009c2d9000e01045d8400381320034032889510ce25ec02984c70002001c04b891d002615ac0178057000610d43a487030e5620746088b3d00762fe402440138132219c4bd8065112a247402984c7012e004c00480250e922834612852d08c90096003800d0056018a009c053013200340008007012e00e400987c30f9e1f1450d86e1004900e60298099001a00040038097104a20743708751004b28343f680248027025c04985b50b62014c0068099010a131c32a8001000e004c0258a0d14421fb43ca8b290d0601b4309806b0072037c3af8777015e0c5c1d382fb040e016c02c87888097003404c80070e921c0c4bc839b065e0cdc18b8aa1009501463958749001a026400380510076020a049c0530132025c04987490e0602640068655028e20443d080530002001c04b8c430712009204cc00d000201dc04340458132011203bc1170279014e003800b001a0004043803380ee00761738032800f00740038052803b001c085802700f20032003c007001a000400e808b8cea019e0378014803b33d44f94007804e049c04e800d0116195404b85b7004e051c033881113261e843ea892d189a02cc4e880dd000e007407d8bb0800f003404b809d011616dc32a814710221f543d080650152202c40a87cb0002021c03e8795102e1cc450d818b07ba0e2405580a7150e027c5f48051000d027e04b85b7001a19540a3880b00ca02a440a87cb102e00dc370818b07ba0e241c2881100ce02ac05380090a56286c16282c9066e25e41cd802304061bda04ec00d0002021c03b804f004e00ca045c00d0002021c35b804680c702c400b404f85ce01da017c37f005d011e4fc802713e900ce5398bb0801b00340198ca913e500ce061800c802301c404e400d8022003403280b88023004405f801f811627ca008c0110196021a008c011154e034c008401d923a009c48d4011813e0074008804e803b027c04380bd0136011c04b80330192062c13b82a5098e16dc18a8063002a02a40cc88171022009c16e81570ede1cfc39887a119aa08d4117831b04a2007416789d1035e2bfc0f48385003d027e04380cd11b6025c04d80470066247426380c904ee062c2db8063062a2b6440b876f0e7e3354117831b03fa02ec00b403380ca00ca023c047013d02ee05d81a8819b009c00a40c98016059204fc065013e02e606680c8813f019404381550191025e06789e48093027c01d81ee804b25e459480250092025a01dc0b90075033e01389e2800b001404d40cd804e02a40028956813b01d404e407b80f627e2065c0050191017e1ea83cf00be047a064c06f0135015626a8054818f046402a4047822a011a061c6ab008d02fe34e8046817b18e402340bb8cda011a05cc337133501f6013807c812b003404a40b1801610e2016c581005902b64c98027132102ae433802710c502a644a80271125029e4bd802712ed026e4e280271385022e34f80468113002c4e24083813e07aa03ec4c7011501ee1898016806700cc4ac40798002255a03bc01111b501d606a805480e3032402a4011804e0042023c04713ed01be06b805480cb033402a4063862a04a2025c75f0095003e02b8b3d001d01861ce80f50ca1015645d80271171012603a8070808f27ec013c6a30092009c00088bf0092009c351804701ae0182024c2eb0092002c3518047000222640c7811d0d5e27f40308bdd132e0574000807711be219409240498d76009a023c6a30d7604fc0134033912e00144e34011801a2362005c00b0d3a00cc024400b8066004417882eb00c2002c02340498d460052008c0490022010438485d700823412024c01101aa034443940118066004400280270d660122008c03300aa004406a88ae80ab00cc06488af000a03244af8005006619d4024c0270d760052008c0f90082004467440338186116402482eb086600ca024cc3702920004099404780c2252a01ec9f319f627cc0678cf4806700f4071402984420872010c24501c5006e0d280e2802b27cc4e189f500a601544fb80ab05d600844f982eb000200344f18033123618cc014801700de01944c880630172038c00d8a8117ce06940248015008d00a619e8a99159600a405d824e80cb28fc0378991091e273c03c831300c901be00688d900ce064a019c9e313e60bac32a84c7001a2364019801700de01f4449801b01c6019c04183131322273c03d80f080fb131c00688d912ee218c04289cf0c62194424789910286000c02b87490e061dfc21a8201182227fc5014033806601be031806480670bac565803300ca0af44f18655098e003446c822100ce2d3c0d689910cf205e4405881109621f5449680bf020201bc084889280cb022445c406393c61954263800d11b2019c5a789910cf201f405c405593e61a9c4aa88b91386001411c405393e6115c4f98117015500be5068c6480370ba406380d11502006a010cc1f0695003e0dc80570136048c02989090312096413c82710da60084017400d9172003c1738955019a224c002800c8017002c451403b80760a02020ca8101c500fe2e680e2806f293450d84e7067230c409b812b028100d61748c1f006d00260048063014e0d54651800900c606e405f856305d6045c32886b3006a01540f0803f091e01044fe89d5098e0192020c1b90012))) (q (q (ReplayFast.packedGroup 4 0x9c033401d80de2714018801d005700dc5f3401b8056006c011401d80de271400e8030807701c4029401d803a01da014c0c7061200a4120403985d200fc423401f807601a200ec039003e007201cc01d148201e200ec06f138a0074018c0c512ad007600e80c313e5007600e89f9006227cc037806d00ae013401bc037176100c6018807f112900c602d8655123a01bc4e2806d010a274402c8063006e16bc0468038804300c40104063818201b402d80dd0202018a000c10f000100b601680008107302c000407f82a2000201ac035000101ce079800080db0294000406b81220002031c0e90001016e05b800080b303bc000405781420002021c0430001014e039800080a3098c000404d870e0002025c0b500010126026800080830d44000403f983e000201dc677000100e62a08000806f066c000402f8b020002015c397000100962a180008047151400040138a3e0002006c03f000100262c38000800f0e4c00040038b0a00060378001000e0222000c00700160034000808701b6001c005800d0002255c0098099098e003432a80030cfa202c50d897b00a6219c0328895123a008c004802480470264263800d0caa025c33e8817101620543e58053006e20443d087950dc2293450d8a2100022c8c4bc84650c260e2403f8051066e) (ReplayFast.packedGroup 3 0x1cac00740078006002c041801313e601bc0068135000d0026027800300e200fc025806f00ea004403587bf011e040c0048618802f000c056400780420092001c0030d662904001c065002e045c00c80170006009c1758061002a000c0138007092a010c020805f00e601741f783f100aa011200bc13d13e6049c4fc801b003a005c03d80291016286c01140298cb600bc263867f0b5e00ea011c0190056305c01989ff0185007601b802f00a200b400e8618803701c400d89f2802701c400980750209006e041800d005e0124011801b020d007615383fb0ce200a200cc01d0062013400c80be809b00743598031803a)) (q (ReplayFast.packedGroup 2 0xac000800300721adc01a40038032000400180a3008e1adc04a89f3007a228404d400180ee019400c8017001215a433a800301460d5404081b90152106c0008007004e005445089ce800f00fc5d840018156029c00382eb13e601bc4e2807d00160ae4506807100ea000400f8c24801700642b487490e06) (ReplayFast.packedGroup 0 0x32800100de00140544001810e000c67b800080070004013808a8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478461 : (runProg 6 (evenMask 217) (s2478461,get4 s2478461 0) p2478461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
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
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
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
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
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
  intro h14 h28 h44 h56 h58 h59 h64 h74 h90 h94 h122 h128 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478461 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3841,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1028,(R u37 Z1906 37),(R u128 Z2900 128)⟩,⟨⟨(R u71 Z319 71),Z3947,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1206 u56 56),Z2220,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),Z4016,(R (R (R Z570 u10 10) u28 28) u44 44),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,Z1471,Z2435,Z3432⟩,⟨⟨Z864,Z4100,Z864,Z864⟩,Z1727,Z2685,Z3654⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3884,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1076,(R u37 (R u7 Z1971 7) 37),(R u121 Z2940 121)⟩,⟨⟨(R u7 Z343 7),(R Z3964 u14 14),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u57 Z1253 57),Z2273,(R u128 Z3293 128)⟩,⟨⟨(R u74 Z679 74),Z4049,(R u74 Z679 74),(R u74 Z679 74)⟩,Z1556,(R u121 Z2525 121),Z3488⟩,⟨⟨(R u90 Z904 90),Z4118,(R u90 Z904 90),(R u90 Z904 90)⟩,Z1763,Z2722,Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3910,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1126 u94 94),Z2061,(R u128 Z3083 128)⟩,⟨⟨(R u65 Z424 65),Z3980,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1355,Z2332,(R u128 Z3312 128)⟩,⟨⟨Z728,Z4065,Z728,Z728⟩,Z1582,(R Z2591 u122 122),Z3536⟩,⟨⟨Z940,Z4135,Z940,Z940⟩,Z1831,Z2783,Z3757⟩⟩,⟨⟨⟨Z188,Z3930,Z188,Z188⟩,(R u71 Z1165 71),(R (R (R Z2141 u10 10) u44 44) u58 58),(R u57 Z3118 57)⟩,⟨⟨Z497,Z4000,Z497,Z497⟩,Z1428,Z2385,Z3339⟩,⟨⟨Z788,Z4083,Z788,Z788⟩,(R (R Z1631 u28 28) u64 64),Z2646,Z3610⟩,⟨⟨Z980,Z4152,Z980,Z980⟩,(R u37 Z1876 37),Z2817,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3868,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1046 u5 5),(R u37 Z1911 37),(R u57 Z2923 57)⟩,⟨⟨(R u71 Z327 71),Z3951,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1215,Z2252,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z581,Z4037,Z581,Z581⟩,(R Z1496 u94 94),(R (R Z2460 u44 44) u64 64),Z3437⟩,⟨⟨Z876,Z4104,Z876,Z876⟩,Z1732,Z2689,Z3663⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3896,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1091,(R u101 (R u71 Z1997 71) 101),(R u121 Z2944 121)⟩,⟨⟨(R u71 Z367 71),(R Z3968 u14 14),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u121 (R u90 Z1270 90) 121),(R u37 Z2285 37),(R u128 Z3298 128)⟩,⟨⟨(R u74 Z696 74),Z4053,(R u74 Z696 74),(R u74 Z696 74)⟩,Z1560,Z2541,Z3508⟩,⟨⟨Z909,Z4123,Z909,Z909⟩,Z1788,(R u101 Z2742 101),Z3716⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3915,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1132 7),(R u57 Z2074 57),Z3088⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z3985,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,(R (R Z1365 u28 28) u59 59),Z2343,(R u128 Z3316 128)⟩,⟨⟨(R u71 Z746 71),Z4069,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1594,Z2601,Z3574⟩,⟨⟨Z952,Z4139,Z952,Z952⟩,(R Z1843 u44 44),Z2790,Z3761⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),(R Z3934 u60 60),(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,(R u71 Z1172 71),(R u74 Z2158 74),(R u121 Z3142 121)⟩,⟨⟨Z515,Z4004,Z515,Z515⟩,(R u90 Z1432 90),Z2394,Z3380⟩,⟨⟨Z810,Z4087,Z810,Z810⟩,(R u37 (R u1 Z1666 1) 37),Z2657,Z3615⟩,⟨⟨(R Z991 u28 28),Z4157,(R Z991 u28 28),(R Z991 u28 28)⟩,(R u37 (R Z1888 u5 5) 37),Z2833,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3876,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1051,(R u101 Z1932 101),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z332 71),Z3955,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1223,Z2259,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z4041,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,Z1504,(R u57 Z2490 57),Z3446⟩,⟨⟨Z891,(R Z4110 u56 56),Z891,Z891⟩,Z1751,Z2693,Z3670⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3900,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1100,Z2022,(R u121 Z3028 121)⟩,⟨⟨Z386,(R Z3972 u14 14),Z386,Z386⟩,(R u121 Z1277 121),(R u101 Z2311 101),(R u128 Z3302 128)⟩,⟨⟨(R u7 Z710 7),Z4057,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1565,Z2560,Z3515⟩,⟨⟨Z919,(R Z4127 u60 60),Z919,Z919⟩,Z1814,Z2758,Z3722⟩⟩,⟨⟨⟨Z158,Z3921,Z158,Z158⟩,(R u7 Z1143 7),(R u121 Z2100 121),(R Z3102 u122 122)⟩,⟨⟨(R u90 (R u74 Z480 74) 90),Z3990,(R u90 (R u74 Z480 74) 90),(R u90 (R u74 Z480 74) 90)⟩,Z1390,Z2370,Z3321⟩,⟨⟨Z758,Z4073,Z758,Z758⟩,Z1603,(R Z2618 u59 59),Z3579⟩,⟨⟨Z966,(R Z4144 u60 60),Z966,Z966⟩,Z1866,Z2794,Z3775⟩⟩,⟨⟨⟨Z293,Z3938,Z293,Z293⟩,Z1183,(R (R Z2191 u44 44) u59 59),(R u121 Z3150 121)⟩,⟨⟨Z535,Z4008,Z535,Z535⟩,(R u90 Z1436 90),Z2406,Z3386⟩,⟨⟨Z833,Z4092,Z833,Z833⟩,(R u101 (R u65 Z1692 65) 101),Z2675,Z3620⟩,⟨⟨(R Z996 u28 28),Z4161,(R Z996 u28 28),(R Z996 u28 28)⟩,(R u101 Z1892 101),Z2856,Z3822⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3880,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1060,(R u101 Z1939 101),(R u121 Z2936 121)⟩,⟨⟨(R u7 Z339 7),Z3959,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1233,Z2266,(R u128 Z3246 128)⟩,⟨⟨Z635,Z4045,Z635,Z635⟩,(R (R Z1525 u14 14) u26 26),(R u57 Z2506 57),Z3479⟩,⟨⟨Z897,Z4114,Z897,Z897⟩,Z1755,(R u37 Z2706 37),Z3690⟩⟩,⟨⟨⟨Z88,Z3906,Z88,Z88⟩,Z1121,Z2049,(R u121 Z3038 121)⟩,⟨⟨(R Z410 u10 10),(R (R Z3976 u14 14) u56 56),(R Z410 u10 10),(R Z410 u10 10)⟩,(R u90 (R u74 Z1328 74) 90),(R u101 Z2320 101),(R u128 Z3307 128)⟩,⟨⟨(R u7 Z720 7),(R Z4061 u56 56),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1572,(R Z2566 u58 58),Z3528⟩,⟨⟨Z926,Z4131,Z926,Z926⟩,Z1821,Z2773,Z3752⟩⟩,⟨⟨⟨Z164,Z3925,Z164,Z164⟩,(R u7 Z1149 7),Z2117,(R u57 Z3111 57)⟩,⟨⟨(R u90 (R u74 Z486 74) 90),(R Z3995 u56 56),(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,(R u90 Z1421 90),Z2378,Z3328⟩,⟨⟨Z775,Z4077,Z775,Z775⟩,Z1609,Z2642,Z3596⟩,⟨⟨Z971,Z4148,Z971,Z971⟩,Z1870,Z2798,Z3782⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3943,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1194,Z2205,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z546,Z4012,Z546,Z546⟩,Z1447,Z2414,Z3424⟩,⟨⟨(R u65 Z847 65),(R Z4096 u56 56),(R u65 Z847 65),(R u65 Z847 65)⟩,Z1712,Z2680,Z3645⟩,⟨⟨Z1021,(R Z4165 u60 60),Z1021,Z1021⟩,(R u101 Z1899 101),(R u128 Z2893 128),Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3854,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1030,(R u37 Z1907 37),(R u128 Z2902 128)⟩,⟨⟨(R u71 Z320 71),Z3948,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1209,Z2221,(R u128 Z3186 128)⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4034,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1473,Z2437,Z3433⟩,⟨⟨Z865,Z4101,Z865,Z865⟩,Z1728,Z2686,Z3656⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3885,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1080,(R u37 (R u7 Z1973 7) 37),(R u121 Z2941 121)⟩,⟨⟨(R u7 Z344 7),(R Z3965 u14 14),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u57 Z1254 57),Z2275,(R u128 Z3295 128)⟩,⟨⟨(R u74 Z683 74),Z4050,(R u74 Z683 74),(R u74 Z683 74)⟩,Z1557,(R u121 Z2529 121),Z3500⟩,⟨⟨(R u90 Z905 90),Z4119,(R u90 Z905 90),(R u90 Z905 90)⟩,Z1765,(R u101 Z2729 101),Z3712⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3912,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1127 u94 94),Z2064,(R u128 Z3084 128)⟩,⟨⟨(R u65 Z428 65),Z3982,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1358,Z2335,(R u128 Z3313 128)⟩,⟨⟨(R u71 Z739 71),Z4066,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1590,(R Z2592 u122 122),Z3545⟩,⟨⟨Z945,(R Z4136 u56 56),Z945,Z945⟩,Z1837,Z2784,Z3758⟩⟩,⟨⟨⟨Z189,(R Z3931 u56 56),Z189,Z189⟩,(R u71 Z1167 71),(R (R Z2142 u10 10) u58 58),(R u121 Z3136 121)⟩,⟨⟨Z499,Z4001,Z499,Z499⟩,Z1429,Z2388,Z3351⟩,⟨⟨Z799,Z4084,Z799,Z799⟩,(R (R Z1632 u28 28) u64 64),Z2647,Z3612⟩,⟨⟨Z982,(R Z4154 u56 56),Z982,Z982⟩,(R u37 Z1879 37),Z2821,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3873,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1047 u5 5),(R u37 Z1912 37),(R u57 Z2924 57)⟩,⟨⟨(R u71 Z328 71),Z3952,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1220,Z2254,Z3211⟩,⟨⟨(R u74 Z587 74),Z4038,(R u74 Z587 74),(R u74 Z587 74)⟩,(R Z1497 u94 94),(R (R Z2461 u44 44) u64 64),Z3439⟩,⟨⟨Z877,Z4105,Z877,Z877⟩,Z1735,Z2690,Z3665⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z3897 u14 14),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z1094,(R u101 (R u71 Z1999 71) 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u71 Z368 71),(R Z3969 u14 14),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u121 (R u90 Z1271 90) 121),(R u37 Z2291 37),(R u128 Z3299 128)⟩,⟨⟨(R Z702 u94 94),Z4054,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1562,Z2544,Z3509⟩,⟨⟨(R u90 Z910 90),(R Z4124 u56 56),(R u90 Z910 90),(R u90 Z910 90)⟩,Z1791,(R u101 Z2745 101),Z3718⟩⟩,⟨⟨⟨Z141,Z3916,Z141,Z141⟩,(R u7 Z1135 7),(R u57 Z2076 57),(R u128 Z3095 128)⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z3986,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,(R (R Z1366 u28 28) u59 59),Z2346,Z3317⟩,⟨⟨(R u71 Z748 71),Z4070,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1595,Z2613,Z3575⟩,⟨⟨Z956,Z4140,Z956,Z956⟩,(R Z1844 u44 44),Z2791,Z3762⟩⟩,⟨⟨⟨Z287,Z3935,Z287,Z287⟩,(R u71 Z1174 71),(R Z2164 u122 122),(R u121 Z3143 121)⟩,⟨⟨Z519,Z4005,Z519,Z519⟩,(R u90 Z1433 90),Z2395,Z3382⟩,⟨⟨Z811,Z4088,Z811,Z811⟩,(R u37 (R u1 Z1672 1) 37),Z2663,Z3616⟩,⟨⟨(R Z992 u28 28),(R Z4158 u56 56),(R Z992 u28 28),(R Z992 u28 28)⟩,(R u101 Z1889 101),Z2834,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3877,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1054,(R u101 Z1934 101),(R u57 Z2928 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z3956 u56 56),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1224,Z2261,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z628,Z4042,Z628,Z628⟩,Z1509,(R u57 Z2493 57),Z3449⟩,⟨⟨(R u90 Z892 90),(R Z4111 u60 60),(R u90 Z892 90),(R u90 Z892 90)⟩,Z1752,Z2696,Z3672⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3901,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z1101,Z2026,(R u121 Z3029 121)⟩,⟨⟨Z387,(R Z3973 u14 14),Z387,Z387⟩,(R u121 Z1279 121),(R u101 Z2313 101),(R u128 Z3303 128)⟩,⟨⟨(R u7 Z713 7),Z4058,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1566,(R Z2562 u58 58),Z3519⟩,⟨⟨Z921,Z4128,Z921,Z921⟩,Z1817,Z2762,Z3724⟩⟩,⟨⟨⟨Z159,Z3922,Z159,Z159⟩,(R u7 Z1145 7),(R u121 Z2102 121),Z3105⟩,⟨⟨(R u90 (R u74 Z482 74) 90),Z3991,(R u90 (R u74 Z482 74) 90),(R u90 (R u74 Z482 74) 90)⟩,Z1391,Z2372,Z3322⟩,⟨⟨Z764,Z4074,Z764,Z764⟩,Z1604,(R Z2619 u59 59),Z3589⟩,⟨⟨Z968,Z4145,Z968,Z968⟩,Z1867,Z2795,Z3776⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z3939 u14 14),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1184,(R (R Z2193 u44 44) u59 59),Z3155⟩,⟨⟨Z538,Z4009,Z538,Z538⟩,Z1439,Z2407,Z3388⟩,⟨⟨(R u65 Z840 65),Z4093,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u101 (R u65 Z1698 65) 101),Z2676,Z3632⟩,⟨⟨Z1018,(R (R Z4162 u56 56) u60 60),Z1018,Z1018⟩,(R u101 Z1895 101),Z2858,Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3881,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1067,(R u101 Z1941 101),(R u121 Z2937 121)⟩,⟨⟨(R u7 Z340 7),(R Z3960 u14 14),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u57 Z1248 57),Z2268,Z3263⟩,⟨⟨Z644,(R Z4046 u56 56),Z644,Z644⟩,Z1553,(R u121 Z2516 121),Z3481⟩,⟨⟨(R u90 Z899 90),Z4115,(R u90 Z899 90),(R u90 Z899 90)⟩,Z1758,(R u37 Z2710 37),Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3907,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1123 u94 94),Z2052,(R u121 Z3039 121)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R Z3977 u14 14) u60 60),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,(R (R (R u90 Z1336 90) u94 94) u122 122),Z2325,(R u128 Z3308 128)⟩,⟨⟨(R u7 Z722 7),(R Z4062 u60 60),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1579,(R Z2567 u58 58),Z3530⟩,⟨⟨Z932,Z4132,Z932,Z932⟩,Z1822,(R Z2776 u56 56),Z3753⟩⟩,⟨⟨⟨Z179,Z3926,Z179,Z179⟩,Z1151,Z2122,(R u57 Z3112 57)⟩,⟨⟨(R u74 Z488 74),(R Z3996 u60 60),(R u74 Z488 74),(R u74 Z488 74)⟩,(R u90 Z1422 90),Z2381,Z3333⟩,⟨⟨Z776,Z4078,Z776,Z776⟩,Z1614,Z2643,Z3599⟩,⟨⟨Z973,(R Z4149 u56 56),Z973,Z973⟩,(R u37 Z1873 37),Z2799,Z3783⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3944,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1196,Z2217,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z551,(R Z4013 u56 56),Z551,Z551⟩,Z1449,Z2420,Z3425⟩,⟨⟨(R u65 Z849 65),(R Z4097 u60 60),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1723,Z2681,Z3651⟩,⟨⟨Z1022,(R Z4166 u60 60),Z1022,Z1022⟩,(R u101 Z1901 101),(R u128 Z2894 128),Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3861,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1032,(R u37 Z1908 37),(R u128 Z2903 128)⟩,⟨⟨(R u71 Z321 71),Z3949,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1210,Z2222,(R u128 Z3187 128)⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),Z4035,(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,(R Z1494 u94 94),(R (R Z2456 u44 44) u64 64),Z3434⟩,⟨⟨Z868,Z4102,Z868,Z868⟩,Z1729,Z2687,Z3660⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3886,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1087,(R u37 (R u7 Z1974 7) 37),(R u121 Z2942 121)⟩,⟨⟨(R u71 Z362 71),(R Z3966 u14 14),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u121 (R u90 Z1265 90) 121),Z2276,(R u128 Z3296 128)⟩,⟨⟨(R u74 Z685 74),Z4051,(R u74 Z685 74),(R u74 Z685 74)⟩,Z1558,(R u121 Z2532 121),Z3501⟩,⟨⟨(R u90 Z907 90),Z4121,(R u90 Z907 90),(R u90 Z907 90)⟩,Z1773,(R u101 Z2736 101),Z3713⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3913,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1128 u94 94),(R u57 Z2067 57),(R u128 Z3085 128)⟩,⟨⟨(R u65 Z431 65),Z3983,(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R Z1363 u28 28) u59 59),Z2340,(R u128 Z3314 128)⟩,⟨⟨(R u71 Z742 71),Z4067,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1591,(R Z2593 u122 122),Z3550⟩,⟨⟨Z947,(R Z4137 u60 60),Z947,Z947⟩,(R Z1839 u44 44),Z2786,Z3759⟩⟩,⟨⟨⟨Z247,(R Z3932 u56 56),Z247,Z247⟩,(R u71 Z1169 71),(R (R (R Z2143 u10 10) u44 44) u58 58),(R u121 Z3137 121)⟩,⟨⟨Z500,Z4002,Z500,Z500⟩,Z1430,Z2389,Z3372⟩,⟨⟨Z807,Z4085,Z807,Z807⟩,(R u128 Z1639 128),Z2650,Z3613⟩,⟨⟨Z986,(R Z4155 u60 60),Z986,Z986⟩,(R u37 Z1880 37),Z2824,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1049 u5 5),(R u37 Z1913 37),(R u57 Z2925 57)⟩,⟨⟨(R u71 Z330 71),Z3953,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1221,Z2255,Z3225⟩,⟨⟨Z599,Z4039,Z599,Z599⟩,(R Z1498 u94 94),Z2483,Z3443⟩,⟨⟨Z880,Z4106,Z880,Z880⟩,Z1749,Z2691,Z3666⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3898 u14 14),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1097,(R u101 (R u71 Z2000 71) 101),(R u121 Z3026 121)⟩,⟨⟨(R u71 Z369 71),(R Z3970 u14 14),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u121 Z1274 121),Z2299,(R u128 Z3300 128)⟩,⟨⟨Z705,Z4055,Z705,Z705⟩,Z1563,Z2553,Z3510⟩,⟨⟨Z913,(R Z4125 u56 56),Z913,Z913⟩,Z1799,Z2748,Z3719⟩⟩,⟨⟨⟨Z155,Z3919,Z155,Z155⟩,(R u7 Z1137 7),(R u57 Z2080 57),(R u128 Z3096 128)⟩,⟨⟨(R u90 (R u74 Z478 74) 90),Z3987,(R u90 (R u74 Z478 74) 90),(R u90 (R u74 Z478 74) 90)⟩,Z1388,Z2361,Z3318⟩,⟨⟨(R u71 Z749 71),Z4071,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1597,(R Z2615 u59 59),Z3577⟩,⟨⟨Z958,Z4142,Z958,Z958⟩,Z1859,Z2792,Z3763⟩⟩,⟨⟨⟨Z290,Z3936,Z290,Z290⟩,(R u71 Z1175 71),Z2170,(R u121 Z3144 121)⟩,⟨⟨Z529,Z4006,Z529,Z529⟩,(R u90 Z1434 90),Z2401,Z3384⟩,⟨⟨(R u1 Z814 1),Z4089,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u37 (R u1 Z1677 1) 37),(R (R Z2673 u56 56) u60 60),Z3618⟩,⟨⟨(R Z994 u28 28),(R Z4159 u60 60),(R Z994 u28 28),(R Z994 u28 28)⟩,(R u101 Z1890 101),Z2837,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3878,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1056,(R u101 Z1937 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z334,(R Z3957 u60 60),Z334,Z334⟩,Z1227,Z2263,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z629,Z4043,Z629,Z629⟩,Z1515,(R u57 Z2497 57),Z3467⟩,⟨⟨Z894,Z4112,Z894,Z894⟩,Z1753,Z2700,Z3675⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3902,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z1102,Z2029,(R u121 Z3036 121)⟩,⟨⟨(R u1 Z398 1),(R Z3974 u14 14),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u121 Z1280 121),(R u101 Z2316 101),(R u128 Z3304 128)⟩,⟨⟨(R u7 Z714 7),Z4059,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1569,(R Z2563 u58 58),Z3524⟩,⟨⟨Z922,Z4129,Z922,Z922⟩,Z1818,Z2770,Z3733⟩⟩,⟨⟨⟨Z160,Z3923,Z160,Z160⟩,(R u7 Z1146 7),(R u121 Z2106 121),(R u57 Z3106 57)⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z3992,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,Z1392,Z2373,Z3324⟩,⟨⟨Z765,(R Z4075 u56 56),Z765,Z765⟩,Z1606,(R Z2620 u59 59),Z3591⟩,⟨⟨Z969,Z4146,Z969,Z969⟩,Z1868,Z2796,Z3778⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3940,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1187,(R (R Z2194 u44 44) u59 59),Z3158⟩,⟨⟨Z540,Z4010,Z540,Z540⟩,Z1440,Z2408,Z3390⟩,⟨⟨(R u65 Z843 65),Z4094,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u101 (R u65 Z1703 65) 101),Z2678,Z3635⟩,⟨⟨Z1019,(R Z4163 u56 56),Z1019,Z1019⟩,(R u101 Z1896 101),(R u128 Z2887 128),Z3824⟩⟩⟩,⟨⟨⟨⟨Z35,Z3882,Z35,Z35⟩,(R Z1072 u69 69),Z1957,(R u121 Z2938 121)⟩,⟨⟨(R u7 Z341 7),(R Z3961 u14 14),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u57 Z1250 57),Z2269,(R u128 Z3291 128)⟩,⟨⟨(R Z647 u69 69),(R Z4047 u60 60),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1554,(R u121 Z2519 121),Z3485⟩,⟨⟨(R u90 Z901 90),Z4116,(R u90 Z901 90),(R u90 Z901 90)⟩,Z1760,(R u37 Z2712 37),Z3707⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3908,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1124 u94 94),Z2054,(R u121 Z3040 121)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z3978 u14 14),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,Z1341,Z2329,(R u128 Z3309 128)⟩,⟨⟨(R u7 Z723 7),Z4063,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1580,(R Z2588 u122 122),Z3531⟩,⟨⟨Z935,Z4133,Z935,Z935⟩,Z1825,Z2780,Z3754⟩⟩,⟨⟨⟨Z183,Z3928,Z183,Z183⟩,(R u71 Z1161 71),(R (R Z2138 u44 44) u58 58),(R u57 Z3116 57)⟩,⟨⟨Z493,Z3997,Z493,Z493⟩,(R u90 Z1423 90),Z2382,Z3335⟩,⟨⟨Z777,Z4079,Z777,Z777⟩,(R (R Z1628 u28 28) u64 64),Z2644,Z3602⟩,⟨⟨Z976,(R Z4150 u60 60),Z976,Z976⟩,(R u37 Z1874 37),Z2804,Z3784⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3945,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1199,Z2218,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R (R Z567 u10 10) u28 28),(R Z4014 u60 60),(R (R Z567 u10 10) u28 28),(R (R Z567 u10 10) u28 28)⟩,Z1469,Z2424,Z3427⟩,⟨⟨(R u65 Z856 65),(R Z4098 u60 60),(R u65 Z856 65),(R u65 Z856 65)⟩,Z1724,Z2682,Z3652⟩,⟨⟨Z1023,Z4167,Z1023,Z1023⟩,(R u101 (R Z1904 u69 69) 101),(R u128 Z2896 128),Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3866,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1034,(R u37 Z1910 37),Z2908⟩,⟨⟨(R u71 Z322 71),Z3950,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1212,Z2251,(R u128 Z3198 128)⟩,⟨⟨(R u74 Z576 74),Z4036,(R u74 Z576 74),(R u74 Z576 74)⟩,(R Z1495 u94 94),(R (R Z2458 u44 44) u64 64),Z3436⟩,⟨⟨Z871,Z4103,Z871,Z871⟩,Z1730,Z2688,Z3661⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3895,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1090,(R u101 (R u71 Z1988 71) 101),(R u121 Z2943 121)⟩,⟨⟨(R u71 Z366 71),(R Z3967 u14 14),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u121 (R u90 Z1268 90) 121),(R u37 Z2278 37),(R u128 Z3297 128)⟩,⟨⟨(R u74 Z689 74),Z4052,(R u74 Z689 74),(R u74 Z689 74)⟩,Z1559,Z2537,Z3506⟩,⟨⟨(R u90 Z908 90),Z4122,(R u90 Z908 90),(R u90 Z908 90)⟩,Z1787,(R u101 Z2740 101),Z3715⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3914,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1129,(R u57 Z2070 57),Z3087⟩,⟨⟨(R u90 (R u74 Z469 74) 90),Z3984,(R u90 (R u74 Z469 74) 90),(R u90 (R u74 Z469 74) 90)⟩,(R (R Z1364 u28 28) u59 59),Z2341,(R u128 Z3315 128)⟩,⟨⟨(R u71 Z745 71),Z4068,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1592,Z2594,Z3572⟩,⟨⟨Z948,Z4138,Z948,Z948⟩,(R Z1842 u44 44),Z2788,Z3760⟩⟩,⟨⟨⟨Z259,(R Z3933 u60 60),Z259,Z259⟩,(R u71 Z1171 71),Z2145,(R u121 Z3138 121)⟩,⟨⟨Z503,Z4003,Z503,Z503⟩,(R u90 Z1431 90),Z2392,Z3375⟩,⟨⟨Z809,Z4086,Z809,Z809⟩,Z1659,Z2651,Z3614⟩,⟨⟨Z989,Z4156,Z989,Z989⟩,(R u37 Z1885 37),(R Z2829 u56 56),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1050,Z1931,(R u57 Z2926 57)⟩,⟨⟨(R u71 Z331 71),Z3954,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1222,Z2257,Z3231⟩,⟨⟨(R (R Z620 u5 5) u14 14),Z4040,(R (R Z620 u5 5) u14 14),(R (R Z620 u5 5) u14 14)⟩,Z1502,Z2488,Z3445⟩,⟨⟨(R Z889 u26 26),Z4107,(R Z889 u26 26),(R Z889 u26 26)⟩,Z1750,Z2692,Z3668⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3899,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1098,Z2011,(R u121 Z3027 121)⟩,⟨⟨(R u71 Z370 71),(R Z3971 u14 14),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u121 Z1276 121),(R u101 Z2304 101),(R u128 Z3301 128)⟩,⟨⟨(R u7 Z707 7),Z4056,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1564,Z2557,Z3512⟩,⟨⟨Z917,(R Z4126 u60 60),Z917,Z917⟩,Z1813,Z2753,Z3721⟩⟩,⟨⟨⟨Z156,Z3920,Z156,Z156⟩,(R u7 Z1139 7),(R u121 Z2093 121),(R u128 Z3097 128)⟩,⟨⟨(R u74 Z479 74),Z3989,(R u74 Z479 74),(R u74 Z479 74)⟩,Z1389,Z2365,Z3319⟩,⟨⟨(R u71 Z751 71),Z4072,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1598,(R Z2616 u59 59),Z3578⟩,⟨⟨Z964,(R Z4143 u56 56),Z964,Z964⟩,Z1865,Z2793,Z3764⟩⟩,⟨⟨⟨Z292,Z3937,Z292,Z292⟩,Z1182,Z2188,(R u121 Z3149 121)⟩,⟨⟨Z531,Z4007,Z531,Z531⟩,(R u90 Z1435 90),Z2404,Z3385⟩,⟨⟨(R u1 Z823 1),Z4090,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u37 (R u1 Z1678 1) 37),Z2674,Z3619⟩,⟨⟨(R Z995 u28 28),Z4160,(R Z995 u28 28),(R Z995 u28 28)⟩,(R u101 Z1891 101),Z2841,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3879,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1058,(R u101 Z1938 101),(R u121 Z2935 121)⟩,⟨⟨(R u7 Z335 7),Z3958,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1229,Z2265,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z631,Z4044,Z631,Z631⟩,(R (R Z1521 u14 14) u26 26),(R u57 Z2503 57),Z3477⟩,⟨⟨(R u90 Z895 90),Z4113,(R u90 Z895 90),(R u90 Z895 90)⟩,Z1754,(R u37 Z2703 37),Z3689⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3905,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1105,(R Z2034 u56 56),(R u121 Z3037 121)⟩,⟨⟨(R u1 Z401 1),(R Z3975 u14 14),(R u1 Z401 1),(R u1 Z401 1)⟩,(R u90 (R u74 Z1317 74) 90),(R u101 Z2317 101),(R u128 Z3305 128)⟩,⟨⟨(R u7 Z716 7),Z4060,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1571,(R Z2565 u58 58),Z3527⟩,⟨⟨Z924,Z4130,Z924,Z924⟩,Z1819,Z2771,Z3739⟩⟩,⟨⟨⟨Z161,Z3924,Z161,Z161⟩,(R u7 Z1148 7),Z2112,(R u57 Z3110 57)⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z3994,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,Z1393,Z2375,Z3327⟩,⟨⟨Z768,(R Z4076 u60 60),Z768,Z768⟩,Z1608,Z2641,Z3593⟩,⟨⟨Z970,Z4147,Z970,Z970⟩,Z1869,Z2797,Z3780⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3941,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1193,(R (R Z2195 u44 44) u59 59),Z3178⟩,⟨⟨Z541,Z4011,Z541,Z541⟩,Z1445,Z2409,Z3401⟩,⟨⟨(R u65 Z845 65),(R Z4095 u56 56),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u101 (R u65 Z1704 65) 101),Z2679,Z3644⟩,⟨⟨Z1020,(R Z4164 u56 56),Z1020,Z1020⟩,(R u101 Z1898 101),(R u128 Z2890 128),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3883,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1075 u69 69),(R u37 (R u7 Z1962 7) 37),(R u121 Z2939 121)⟩,⟨⟨(R u7 Z342 7),(R Z3963 u14 14),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u57 Z1251 57),Z2272,(R u128 Z3292 128)⟩,⟨⟨(R Z651 u69 69),Z4048,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1555,(R u121 Z2523 121),Z3486⟩,⟨⟨Z903,Z4117,Z903,Z903⟩,Z1761,(R u37 Z2716 37),Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3909,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1125,Z2059,(R u121 Z3041 121)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z3979 u14 14),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,Z1353,Z2330,(R u128 Z3310 128)⟩,⟨⟨(R u7 Z725 7),Z4064,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1581,(R Z2589 u122 122),Z3534⟩,⟨⟨Z938,Z4134,Z938,Z938⟩,Z1830,Z2781,Z3756⟩⟩,⟨⟨⟨Z186,Z3929,Z186,Z186⟩,(R u71 Z1163 71),(R (R (R Z2140 u10 10) u44 44) u58 58),(R u57 Z3117 57)⟩,⟨⟨Z496,Z3998,Z496,Z496⟩,(R u90 Z1424 90),Z2383,Z3337⟩,⟨⟨Z778,Z4080,Z778,Z778⟩,(R (R Z1629 u28 28) u64 64),Z2645,Z3604⟩,⟨⟨Z977,Z4151,Z977,Z977⟩,(R u37 Z1875 37),Z2806,Z3786⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3946,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1205 u56 56),Z2219,(R Z3183 u58 58)⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),Z4015,(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,Z1470,Z2432,Z3430⟩,⟨⟨Z859,Z4099,Z859,Z859⟩,Z1726,Z2684,Z3653⟩,⟨Z1025,Z1905,(R u128 Z2899 128),Z3837⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478461 ok2478461)
