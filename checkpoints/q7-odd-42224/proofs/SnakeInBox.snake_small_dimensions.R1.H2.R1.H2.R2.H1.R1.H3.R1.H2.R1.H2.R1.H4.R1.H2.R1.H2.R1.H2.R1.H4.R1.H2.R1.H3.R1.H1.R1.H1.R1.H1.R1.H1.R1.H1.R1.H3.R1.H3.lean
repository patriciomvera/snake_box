import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2478461 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3424627) (lf 155653) (lf 155653)) (lf 11068532859376786292772) (lf 6107619411) (lf 7449976881)) (node (node (lf 1433745) (lf 94568200896536) (lf 1433745) (lf 1433745)) (lf 12282282134) (lf 9224371956933029675162) (lf 17249050845)) (node (node (lf 1261025489527685128) (lf 136350985551916) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 175926223028272) (lf 9445746396616225063072) (lf 3277079)) (node (node (lf 55528357404707) (lf 17047249022) (lf 55528357404707) (lf 55528357404707)) (lf 128107668971721) (lf 128108608659625) (lf 3539273))) (node (node (node (lf 4630585349) (lf 3473789) (lf 4630585349) (lf 4630585349)) (lf 16040468655) (lf 14295916741) (lf 811059)) (node (node (lf 14027071633) (lf 139648178307096) (lf 14027071633) (lf 14027071633)) (lf 16980074653) (lf 139103322218709) (lf 1153061709118554334)) (node (node (lf 1810589) (lf 138550679928886) (lf 1810589) (lf 1810589)) (lf 1728707) (lf 13134568226422340206628) (lf 3326245)) (node (node (lf 88858040197222780681601030) (lf 15034081376) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1794253) (lf 7181459499) (lf 3539285))) (node (node (node (lf 1630343) (lf 11543830572) (lf 1630343) (lf 1630343)) (lf 35737416605713) (lf 123709622509781) (lf 17181909208)) (node (node (lf 1253509) (lf 16644276344) (lf 1253509) (lf 1253509)) (lf 69823350956091) (lf 69825498701855) (lf 1157564759124213952)) (node (node (lf 14966841503) (lf 12885450816) (lf 14966841503) (lf 14966841503)) (lf 125908377215173) (lf 13208364209916567142438) (lf 3522861)) (node (node (lf 26940786663433) (lf 138552693194836) (lf 26940786663433) (lf 26940786663433)) (lf 7315628109) (lf 7315693613) (lf 3440993))) (node (node (node (lf 92919001391241) (lf 14228185172) (lf 92919001391241) (lf 92919001391241)) (lf 3691405347) (lf 123709622395033) (lf 16980598971)) (node (node (lf 84023517438318590189256710) (lf 136350717116456) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 106115691405495) (lf 53332690051153) (lf 3178761)) (node (node (lf 106113677861009) (lf 1597519) (lf 106113677861009) (lf 106113677861009)) (lf 8486466157489704943750) (lf 7047274537) (lf 3473729)) (node (node (lf 1400875) (lf 139653278580836) (lf 1400875) (lf 1400875)) (lf 5436448841) (lf 7449960551) (lf 3539303)))) (node (node (node (node (lf 1106053) (lf 3408249) (lf 1106053) (lf 1106053)) (lf 15906250925) (lf 14295916691) (lf 7315726417)) (node (node (lf 1695919) (lf 10201096216) (lf 1695919) (lf 1695919)) (lf 11585104751532957909034) (lf 68725718605909) (lf 69826438225983)) (node (node (lf 14563877015) (lf 105565330604086) (lf 14563877015) (lf 14563877015)) (lf 175926222913568) (lf 6778806307) (lf 3473689)) (node (node (lf 55528357404677) (lf 117661166649416) (lf 55528357404677) (lf 55528357404677)) (lf 8560262138234951729288) (lf 136904835899593) (lf 3260747))) (node (node (node (lf 13221568645) (lf 3383707) (lf 13221568645) (lf 13221568645)) (lf 12819226791) (lf 52232641470487) (lf 2056403)) (node (node (lf 3422740499) (lf 12483526714) (lf 3422740499) (lf 3422740499)) (lf 12953428125) (lf 139103053717709) (lf 1148555359906676926)) (node (node (lf 6375612447) (lf 13087752250) (lf 6375612447) (lf 6375612447)) (lf 55530505183301) (lf 130307766132933) (lf 3326247)) (node (node (lf 127004935774371) (lf 15436734566) (lf 127004935774371) (lf 127004935774371)) (lf 1794243) (lf 16846282987) (lf 3473751))) (node (node (node (lf 40134925950981) (lf 12483354682) (lf 40134925950981) (lf 40134925950981)) (lf 4362477609) (lf 123709622509769) (lf 8523849851)) (node (node (lf 14295474309) (lf 100066832859176) (lf 14295474309) (lf 14295474309)) (lf 69823350956079) (lf 105785658228184424664121374) (lf 3195139)) (node (node (lf 53330676293663) (lf 13893107776) (lf 53330676293663) (lf 53330676293663)) (lf 125907840311429) (lf 1071984270166999238) (lf 3424567)) (node (node (lf 89464347790445215167578120) (lf 126458199326806) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 15906611405) (lf 68726792429645) (lf 3539297))) (node (node (node (lf 6198790635083801870468) (lf 15033491552) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1499191) (lf 8265118743802991411352) (lf 16846250171)) (node (node (lf 100615985504407) (lf 102266124582956) (lf 100615985504407) (lf 100615985504407)) (lf 105015911309487) (lf 1585320401457348640) (lf 3195149)) (node (node (lf 8265006124671624773776) (lf 14362001475) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 44535120453641) (lf 8121032805) (lf 3178821)) (node (node (lf 10994520702001000833058) (lf 138555109113976) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 5436416017) (lf 7449927727) (lf 3211631)))) (node (node (node (node (lf 1335431) (lf 3506553) (lf 1335431) (lf 1335431)) (lf 7449485359) (lf 1744981) (lf 1657385143260479536)) (node (node (lf 2214731789) (lf 13892780056) (lf 2214731789) (lf 2214731789)) (lf 12819325099) (lf 68725718556749) (lf 1720444884026638398)) (node (node (lf 14563877001) (lf 12214460470) (lf 14563877001) (lf 14563877001)) (lf 1153027620231053472) (lf 15772459235) (lf 3244315)) (node (node (lf 25841275035683) (lf 136352864600136) (lf 25841275035683) (lf 25841275035683)) (lf 745549) (lf 1117020816129425608) (lf 3211601))) (node (node (node (lf 1105927) (lf 3506559) (lf 1105927) (lf 1105927)) (lf 35737416622125) (lf 1540278906820018198) (lf 25233924200)) (node (node (lf 10403111059) (lf 13423050824) (lf 10403111059) (lf 10403111059)) (lf 2072749) (lf 9298167940976811344028) (lf 141304358969569)) (node (node (lf 6375596055) (lf 116560715481146) (lf 6375596055) (lf 6375596055)) (lf 55531042086981) (lf 129757741859012) (lf 3457321)) (node (node (lf 127005875298467) (lf 16913129596) (lf 127005875298467) (lf 127005875298467)) (lf 1679437) (lf 7315742821) (lf 3244381))) (node (node (node (lf 40134926082057) (lf 1105987) (lf 40134926082057) (lf 40134926082057)) (lf 97318524526761) (lf 119311441666201) (lf 8523833451)) (node (node (lf 1237015) (lf 109962437656616) (lf 1237015) (lf 1237015)) (lf 69823216705591) (lf 140202833862871) (lf 3293443)) (node (node (lf 53330676293649) (lf 125357211287616) (lf 53330676293649) (lf 53330676293649)) (lf 1630279) (lf 1071983720075411622) (lf 3359035)) (node (node (lf 97318121824393) (lf 125359358771296) (lf 97318121824393) (lf 97318121824393)) (lf 778319) (lf 110016824868412175078228012) (lf 3457381))) (node (node (node (lf 95117487743109) (lf 16643981319) (lf 95117487743109) (lf 95117487743109)) (lf 1396149973036711974) (lf 8255152219) (lf 68727732019293)) (node (node (lf 118209782210711) (lf 109962706092076) (lf 118209782210711) (lf 118209782210711)) (lf 140200551866527) (lf 141302345490653) (lf 3244303)) (node (node (lf 2885984291) (lf 15301640259) (lf 2885984291) (lf 2885984291)) (lf 12101532530700077023300) (lf 66527500738601) (lf 3227975)) (node (lf 102815948431523) (lf 114912724066449) (lf 110621361574202983892762670) (lf 3375473)))) (node (node (node (node (lf 873787397950718084) (lf 3375485) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449468967) (lf 1531274456545771588) (lf 1007715)) (node (node (lf 3288604689) (lf 125354526933016) (lf 3288604689) (lf 3288604689)) (lf 1532061) (lf 123709890978005) (lf 141304358887647)) (node (node (lf 1270064574955216914) (lf 123157516910646) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 680003) (lf 15772442787) (lf 3277089)) (node (node (lf 56628003282983) (lf 14228774996) (lf 56628003282983) (lf 56628003282983)) (lf 876635) (lf 7449976939) (lf 3391829))) (node (node (node (lf 581639) (lf 1277959) (lf 581639) (lf 581639)) (lf 4362477615) (lf 999917878962176198) (lf 25233924200)) (node (node (lf 14295474323) (lf 14362574934) (lf 14295474323) (lf 14295474323)) (lf 1564735) (lf 53332690034775) (lf 141304224751809)) (node (node (lf 10671579287) (lf 126456320278586) (lf 10671579287) (lf 10671579287)) (lf 97926681115943859833552900) (lf 61029808136231) (lf 3260715)) (node (node (lf 8486322024707295297670) (lf 123159530176596) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 5436448781) (lf 59930565189677) (lf 3318163))) (node (node (node (lf 92918464454789) (lf 1695751) (lf 92918464454789) (lf 92918464454789)) (lf 106114751733905) (lf 136903762026697) (lf 8255135803)) (node (node (lf 47830836387863) (lf 117659019165736) (lf 47830836387863) (lf 47830836387863)) (lf 69823216672799) (lf 140202699579551) (lf 3449251)) (node (node (lf 123705863954585) (lf 139650862661696) (lf 123705863954585) (lf 123705863954585)) (lf 98531217821735768159698950) (lf 57731273498697) (lf 3350935)) (node (node (lf 127555161366694) (lf 139653010145376) (lf 127555161366694) (lf 127555161366694)) (lf 1827023) (lf 139104127590573) (lf 3408231))) (node (node (node (lf 647199) (lf 17046683655) (lf 647199) (lf 647199)) (lf 105015642742935) (lf 14967087323) (lf 208915598770268)) (node (node (lf 18143619768329) (lf 117659287601196) (lf 18143619768329) (lf 18143619768329)) (lf 9371810785588751483038) (lf 8302034753247350751392) (lf 3358995)) (node (node (lf 15235080355) (lf 16644595832) (lf 15235080355) (lf 15235080355)) (lf 114912455614661) (lf 7047028777) (lf 3408201)) (node (lf 1417261) (lf 1728595) (lf 1076488969238724782) (lf 3482023))))) (node (node (node (node (node (lf 286725) (lf 3539315) (lf 286725) (lf 286725)) (lf 11068532859376786292748) (lf 5839151123) (lf 7449944145)) (node (node (lf 1695889) (lf 100065759117336) (lf 1695889) (lf 1695889)) (lf 104465886920854) (lf 1810525) (lf 1153060609606910172)) (node (node (lf 153933775577096) (lf 138550008840236) (lf 153933775577096) (lf 153933775577096)) (lf 175926223028256) (lf 1859683) (lf 3375385)) (node (node (lf 24741763391493) (lf 13422420040) (lf 24741763391493) (lf 24741763391493)) (lf 8560262142083443769540) (lf 136904835915977) (lf 3162443))) (node (node (node (lf 2483134469) (lf 3506557) (lf 2483134469) (lf 2483134469)) (lf 11745452199) (lf 14564368581) (lf 679987)) (node (node (lf 14027202705) (lf 11275567144) (lf 14027202705) (lf 14027202705)) (lf 1581229) (lf 139103322218701) (lf 1153061709118554302)) (node (node (lf 2214846491) (lf 139650191573046) (lf 2214846491) (lf 2214846491)) (lf 1859779) (lf 13134550210374361710628) (lf 3211559)) (node (node (lf 88859811084653856798556166) (lf 15301640271) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1925325) (lf 109412288176133265261609002) (lf 3359063))) (node (node (node (lf 1122313) (lf 12214255623) (lf 1122313) (lf 1122313)) (lf 4362477613) (lf 119311441764553) (lf 16712007896)) (node (node (lf 14295441541) (lf 16912711804) (lf 14295441541) (lf 14295441541)) (lf 35738356211759) (lf 69825364451415) (lf 1157563659344150720)) (node (node (lf 1318945) (lf 13087801408) (lf 1318945) (lf 1318945)) (lf 117111478853765) (lf 131407277777095) (lf 3178801)) (node (node (lf 57727649128487) (lf 139652204838996) (lf 57727649128487) (lf 57727649128487)) (lf 6241755149) (lf 8389501005) (lf 3473761))) (node (node (node (lf 110511187435657) (lf 14362001415) (lf 110511187435657) (lf 110511187435657)) (lf 3691405331) (lf 136904298930329) (lf 17114816747)) (node (node (lf 84023517546408279781031942) (lf 138549740404776) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 106115691372719) (lf 53332690051105) (lf 3227913)) (node (node (lf 123705863905425) (lf 1695939) (lf 123705863905425) (lf 123705863905425)) (lf 1646665) (lf 66527500755017) (lf 3506497)) (node (node (lf 32438747504683) (lf 136354877866086) (lf 32438747504683) (lf 32438747504683)) (lf 6510223437) (lf 8523735147) (lf 3359083)))) (node (node (node (node (lf 1335429) (lf 3424633) (lf 1335429) (lf 1335429)) (lf 1062946280693907596) (lf 14698602707) (lf 7315726385)) (node (node (lf 927837191354318982) (lf 13087473688) (lf 927837191354318982) (lf 927837191354318982)) (lf 11585104751532957909018) (lf 53332555767885) (lf 1720444884832075870)) (node (node (lf 88520954929289) (lf 12214362166) (lf 88520954929289) (lf 88520954929289)) (lf 12953575601) (lf 7181492323) (lf 3490073)) (node (node (lf 10773096719422698307588) (lf 123158724870216) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 8560262142083443769480) (lf 136904835899561) (lf 3293515))) (node (node (node (lf 1155205) (lf 3408255) (lf 1155205) (lf 1155205)) (lf 16040452263) (lf 52232641372183) (lf 1859795)) (node (node (lf 5570256915) (lf 12886179904) (lf 5570256915) (lf 5570256915)) (lf 16980123821) (lf 121510330736797) (lf 141304359002361)) (node (node (lf 2080595991) (lf 109963645616186) (lf 2080595991) (lf 2080595991)) (lf 55531042054213) (lf 1062977070778040516) (lf 3375401)) (node (node (lf 100617059377319) (lf 16643981391) (lf 100617059377319) (lf 100617059377319)) (lf 1925315) (lf 16040943787) (lf 3490135))) (node (node (node (lf 22541666230281) (lf 12885426183) (lf 22541666230281) (lf 22541666230281)) (lf 3288670225) (lf 136904298930391) (lf 8389615723)) (node (node (lf 1745053) (lf 102265856147496) (lf 1745053) (lf 1745053)) (lf 69823350956063) (lf 105785658223678075989245982) (lf 3227907)) (node (node (lf 35736342700049) (lf 116561118134336) (lf 35736342700049) (lf 35736342700049)) (lf 125908377182341) (lf 1071984270166999206) (lf 3473719)) (node (node (lf 10920940888539839889416) (lf 136353804124246) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 1695823) (lf 68726792429613) (lf 3375461))) (node (node (node (lf 7379382255801213173892) (lf 15301640199) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 34638307680295) (lf 1794139) (lf 16846119099)) (node (node (lf 118209782161559) (lf 105564659515436) (lf 118209782161559) (lf 118209782161559)) (lf 105015911309471) (lf 12986944728738600452128) (lf 3326221)) (node (node (lf 8265006124671490523280) (lf 14362894422) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 57729796874309) (lf 7047258185) (lf 3195205)) (node (node (lf 10994736874783114616866) (lf 139654620758136) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 6510223377) (lf 8523735087) (lf 3285391)))) (node (node (node (node (lf 1335443) (lf 3539321) (lf 1335443) (lf 1335443)) (lf 3154468903) (lf 1531274456545771588) (lf 1657385143260282928)) (node (node (lf 2214731785) (lf 116558433779736) (lf 2214731785) (lf 2214731785)) (lf 1126004372998013082) (lf 12839366271999406669900) (lf 141304358985967)) (node (node (lf 972865490711134344) (lf 13893025846) (lf 972865490711134344) (lf 972865490711134344)) (lf 1597507) (lf 15369789603) (lf 3277083)) (node (node (lf 30239321546787) (lf 138551887888456) (lf 30239321546787) (lf 30239321546787)) (lf 876621) (lf 1049465172316979368) (lf 3244369))) (node (node (node (lf 73735) (lf 3539327) (lf 73735) (lf 73735)) (lf 3288719405) (lf 1540282755446259734) (lf 25233924200)) (node (node (lf 14161207443) (lf 1278031) (lf 14161207443) (lf 14161207443)) (lf 2072733) (lf 9298154428528259072156) (lf 141304358969537)) (node (node (lf 6375858207) (lf 117660227125306) (lf 6375858207) (lf 6375858207)) (lf 55531042021381) (lf 129757943210180) (lf 3506473)) (node (node (lf 127005875364007) (lf 17046683727) (lf 127005875364007) (lf 127005875364007)) (lf 5436448837) (lf 8389501035) (lf 3277149))) (node (node (node (lf 79790579942186610048679940) (lf 1597575) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 106114751783081) (lf 136903762043033) (lf 8523833435)) (node (node (lf 30238247673875) (lf 11274936360) (lf 30238247673875) (lf 30238247673875)) (lf 69823216705583) (lf 123710025162911) (lf 3326211)) (node (node (lf 10625756950164884619280) (lf 126456722931776) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 56630687899719) (lf 1908841) (lf 3391803)) (node (node (lf 128104984289447) (lf 126458870415456) (lf 128104984289447) (lf 128104984289447)) (lf 909391) (lf 139104127639781) (lf 3506533))) (node (node (node (lf 253969) (lf 16644104312) (lf 253969) (lf 253969)) (lf 1396149973036711958) (lf 6241869851) (lf 1711436586065690716)) (node (node (lf 6715326495144419672198) (lf 11543371820) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 140200551833775) (lf 141302345490641) (lf 3260687)) (node (node (lf 2886000675) (lf 15302418532) (lf 2886000675) (lf 2886000675)) (lf 12101532526851584983048) (lf 57731139051561) (lf 3260743)) (node (lf 1053937981860438178) (lf 123709085524113) (lf 140203773485287) (lf 3408241)))) (node (node (node (node (lf 1089541) (lf 3391869) (lf 1089541) (lf 1089541)) (lf 7449600047) (lf 186923151433796) (lf 1007699)) (node (node (lf 5436088337) (lf 126454038577176) (lf 5436088337) (lf 5436088337)) (lf 2072763) (lf 139103053766869) (lf 141304358887615)) (node (node (lf 1270064576834289691) (lf 125356540198966) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 811075) (lf 1876069) (lf 3178789)) (node (node (lf 56628540153895) (lf 14362001487) (lf 56628540153895) (lf 56628540153895)) (lf 12175328519692063703106) (lf 7315742763) (lf 3424597))) (node (node (node (lf 1122439) (lf 1278087) (lf 1122439) (lf 1122439)) (lf 35737416605737) (lf 999917878962176150) (lf 141303956185305)) (node (node (lf 1745043) (lf 15033663584) (lf 1745043) (lf 1745043)) (lf 35738356244535) (lf 69825498701915) (lf 141303956119745)) (node (node (lf 14966579355) (lf 136351925076026) (lf 14966579355) (lf 14966579355)) (lf 117111747322053) (lf 13208364209916567371846) (lf 3309867)) (node (node (lf 1384489) (lf 125358553464916) (lf 1384489) (lf 1384489)) (lf 6241755205) (lf 68726792478765) (lf 3342687))) (node (node (node (lf 110510650499205) (lf 1105999) (lf 110510650499205) (lf 110510650499205)) (lf 864788446912544912) (lf 119311307448473) (lf 17114833147)) (node (node (lf 47832447000599) (lf 123156577386536) (lf 47832447000599) (lf 47832447000599)) (lf 96111964126363120197550110) (lf 8265145767599913156766) (lf 3482023)) (node (node (lf 88521223381137) (lf 13422362691) (lf 88521223381137) (lf 88521223381137)) (lf 127008023060679) (lf 57731273498665) (lf 3375425)) (node (node (lf 127554691580040) (lf 126459138850916) (lf 127554691580040) (lf 127554691580040)) (lf 1958095) (lf 130307497500845) (lf 3424615))) (node (node (node (lf 647215) (lf 17046757502) (lf 647215) (lf 647215)) (lf 104465886920854) (lf 14967070931) (lf 17249050875)) (node (node (lf 1261025489527685128) (lf 123156845821996) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1581121) (lf 9445746397716005191840) (lf 3391763)) (node (node (lf 124256223805603) (lf 16912449603) (lf 124256223805603) (lf 124256223805603)) (lf 128106595147973) (lf 66527500509225) (lf 3424585)) (node (lf 59926672416811) (lf 5839167571) (lf 1144045712696787118) (lf 3539313))))) (node (node (node (node (node (lf 548869) (lf 3252619) (lf 548869) (lf 548869)) (lf 11068532859376786243596) (lf 14430150867) (lf 7449944113)) (node (node (lf 1433759) (lf 102264782405656) (lf 1433759) (lf 1433759)) (lf 104465886920854) (lf 53332555817045) (lf 2089087)) (node (node (lf 10805780631) (lf 139649520484396) (lf 10805780631) (lf 10805780631)) (lf 1441187619047604256) (lf 6913040483) (lf 3408153)) (node (node (lf 55528357437477) (lf 13893173320) (lf 55528357437477) (lf 55528357437477)) (lf 7969930299079227113608) (lf 136904835915945) (lf 3195211))) (node (node (node (lf 4630814725) (lf 3539325) (lf 4630814725) (lf 4630814725)) (lf 12819226795) (lf 990910679573217476) (lf 1666398938913718322)) (node (node (lf 7674638256168252833928) (lf 11544002604) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1581213) (lf 123709890863261) (lf 1153061709118423230)) (node (node (lf 2214846487) (lf 105565599039546) (lf 2214846487) (lf 2214846487)) (lf 1613893) (lf 13134568226422339960868) (lf 3227943)) (node (node (lf 88859811120685952352403462) (lf 15302516836) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1794255) (lf 16040960235) (lf 3408215))) (node (node (node (lf 22541666164741) (lf 12214919222) (lf 22541666164741) (lf 22541666164741)) (lf 3288702993) (lf 136903762043093) (lf 140754200363224)) (node (node (lf 1745049) (lf 17046929534) (lf 1745049) (lf 1745049)) (lf 35738356211743) (lf 69825364418591) (lf 3162371)) (node (node (lf 35736342749209) (lf 109964048269376) (lf 35736342749209) (lf 35736342749209)) (lf 125907571875973) (lf 131407277777063) (lf 3359031)) (node (node (lf 57727112241161) (lf 123159664394326) (lf 57727112241161) (lf 57727112241161)) (lf 15906513101) (lf 8389500973) (lf 3490145))) (node (node (node (lf 110512261177481) (lf 14362402902) (lf 110512261177481) (lf 110512261177481)) (lf 3959840803) (lf 136903761928345) (lf 17114816731)) (node (node (lf 100615582834835) (lf 139649252048936) (lf 100615582834835) (lf 100615582834835)) (lf 106115691372703) (lf 53332555735073) (lf 3326217)) (node (node (lf 123708011454609) (lf 14227767363) (lf 123708011454609) (lf 123708011454609)) (lf 44535120453701) (lf 66527500754985) (lf 3522881)) (node (node (lf 32438613270563) (lf 138553901154406) (lf 32438613270563) (lf 32438613270563)) (lf 6510223433) (lf 7449960495) (lf 3441003)))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (lf 3288719399) (lf 14430134419) (lf 7315529777)) (node (node (lf 1187857) (lf 109961363914776) (lf 1187857) (lf 1187857)) (lf 11585104751532957843482) (lf 68725987057749) (lf 1720444884832075838)) (node (node (lf 119307817394327) (lf 13087719478) (lf 119307817394327) (lf 119307817394327)) (lf 17248559295) (lf 6913024035) (lf 3522841)) (node (node (lf 10773348923200854310916) (lf 125357748158536) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 8560262142083443753096) (lf 128108474212521) (lf 3342667))) (node (node (node (lf 13221601413) (lf 3441023) (lf 13221601413) (lf 13221601413)) (lf 16040583343) (lf 1540282755446358086) (lf 16779067602)) (node (node (lf 10109185075051814371347) (lf 1278019) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 16980123805) (lf 139103053717661) (lf 141304359002337)) (node (node (lf 6375596059) (lf 12482895930) (lf 6375596059) (lf 6375596059)) (lf 46734143692805) (lf 129757943210210) (lf 3408169)) (node (node (lf 127005875314855) (lf 16644694136) (lf 127005875314855) (lf 127005875314855)) (lf 1925339) (lf 16846250155) (lf 3539287))) (node (node (node (lf 40133852274697) (lf 12886007872) (lf 40133852274697) (lf 40133852274697)) (lf 4362477585) (lf 123709622509721) (lf 8389615707)) (node (node (lf 1745029) (lf 105564391079976) (lf 1745029) (lf 1745029)) (lf 34638576148527) (lf 123710025195735) (lf 3252619)) (node (node (lf 53328528744465) (lf 117660629778496) (lf 53328528744465) (lf 53328528744465)) (lf 7822338331541218279556) (lf 1044962122311188646) (lf 3506487)) (node (node (lf 10920940892388331929608) (lf 138552827412566) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 663631) (lf 59930162339885) (lf 3391845))) (node (node (node (lf 1207006482650996740) (lf 15301927012) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 30239992635415) (lf 6376104027) (lf 9372081034554964132026)) (node (node (lf 100615985488019) (lf 11543273516) (lf 100615985488019) (lf 100615985488019)) (lf 140200551866551) (lf 1585320401457250336) (lf 3162383)) (node (node (lf 1335331) (lf 15033172035) (lf 1335331) (lf 1335331)) (lf 44535120437257) (lf 7047258153) (lf 3227973)) (node (node (lf 10994736881380318601250) (lf 139654889193596) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 101553310987325458780586000) (lf 69826438324327) (lf 3309935)))) (node (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (lf 4228243499) (lf 186923151433810) (lf 1657385142991847472)) (node (node (lf 3288473609) (lf 117657945423896) (lf 3288473609) (lf 3288473609)) (lf 1581243) (lf 12839492374438441861196) (lf 141304358985951)) (node (node (lf 50029859659795) (lf 116560447045686) (lf 50029859659795) (lf 50029859659795)) (lf 565315) (lf 15772475619) (lf 3326235)) (node (node (lf 56627600613411) (lf 139651399532616) (lf 56627600613411) (lf 56627600613411)) (lf 745551) (lf 1117020816129196200) (lf 3342673))) (node (node (node (lf 188423) (lf 10200743943) (lf 188423) (lf 188423)) (lf 35737416622121) (lf 122610110881943) (lf 3080313)) (node (node (lf 1253523) (lf 1695900) (lf 1253523) (lf 1253523)) (lf 16979959965) (lf 9298167940976408625308) (lf 141304358772929)) (node (node (lf 10805829783) (lf 123157785346106) (lf 10805829783) (lf 10805829783)) (lf 97926090784102505085681668) (lf 1892455) (lf 3522857)) (node (node (lf 6715398561535624495238) (lf 17047347326) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 6241787981) (lf 7315742765) (lf 3211615))) (node (node (node (lf 79791760533807327459983364) (lf 13422362631) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 106114751766697) (lf 123709622493385) (lf 8523833403)) (node (node (lf 47830433718291) (lf 13892911144) (lf 47830433718291) (lf 47830433718291)) (lf 69823216705567) (lf 140202833862815) (lf 3350935)) (node (node (lf 10625756967207516225552) (lf 136352327729216) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 98530627489893313900199942) (lf 7047274597) (lf 3522875)) (node (node (lf 128104447402121) (lf 136354475212896) (lf 128104447402121) (lf 128104447402121)) (lf 1712335) (lf 130307900350637) (lf 3539301))) (node (node (node (lf 385041) (lf 16912449543) (lf 385041) (lf 385041)) (lf 1396146124410372118) (lf 6376087635) (lf 208915598884972)) (node (node (lf 7895918115861830975622) (lf 13892943916) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 140200551833759) (lf 141302345490593) (lf 3293455)) (node (node (lf 3422871587) (lf 15436636262) (lf 3422871587) (lf 3422871587)) (lf 12101532530700077023240) (lf 8121032777) (lf 3342663)) (node (lf 1053944579064430763) (lf 1008921229322191048) (lf 140203773485231) (lf 3441009)))) (node (node (node (node (lf 872488965) (lf 3416479) (lf 872488965) (lf 872488965)) (lf 11879702699) (lf 119311307530437) (lf 1007667)) (node (node (lf 5436219409) (lf 136349643374616) (lf 5436219409) (lf 5436219409)) (lf 12550774941) (lf 121510733455517) (lf 141304358756543)) (node (node (lf 981871590655615122) (lf 126456051843126) (lf 981871590655615122) (lf 981871590655615122)) (lf 1614019) (lf 59930162274341) (lf 3195173)) (node (node (lf 56628540137507) (lf 14362992726) (lf 56628540137507) (lf 56628540137507)) (lf 1695949) (lf 8255299691) (lf 3473749))) (node (node (node (lf 1237127) (lf 11274616839) (lf 1237127) (lf 1237127)) (lf 26941055115281) (lf 972895731106496662) (lf 140754200363224)) (node (node (lf 1286297) (lf 15302099044) (lf 1286297) (lf 1286297)) (lf 35738356244527) (lf 69825498701911) (lf 1157564759124410592)) (node (node (lf 12819095703) (lf 138550948364346) (lf 12819095703) (lf 12819095703)) (lf 125907840344261) (lf 13208364209916567371814) (lf 3375405)) (node (node (lf 26940786663461) (lf 126458065109076) (lf 26940786663461) (lf 26940786663461)) (lf 7315497029) (lf 8389501029) (lf 3375457))) (node (node (node (lf 92919001325701) (lf 1695879) (lf 92919001325701) (lf 92919001325701)) (lf 864788446912512144) (lf 136903762026649) (lf 16980599019)) (node (node (lf 47832446984211) (lf 125355600674856) (lf 47832446984211) (lf 47832446984211)) (lf 96114251527134608856825886) (lf 9371954918371161129118) (lf 3514795)) (node (node (lf 106113677893785) (lf 13423370312) (lf 106113677893785) (lf 106113677893785)) (lf 7896134315035445444742) (lf 8121032807) (lf 3408193)) (node (node (lf 1044931881915957384) (lf 136354743648356) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 1712209) (lf 1135037413930401964) (lf 3457383))) (node (node (node (lf 9961593105864873607174) (lf 10470227992) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12752183462) (lf 16846151899) (lf 16980599021)) (node (node (lf 153933775577110) (lf 125355869110316) (lf 153933775577110) (lf 153933775577110)) (lf 35738356162593) (lf 9445746397716005126304) (lf 3211543)) (node (node (lf 24741763391523) (lf 16913031292) (lf 24741763391523) (lf 24741763391523)) (lf 128106595147913) (lf 136904835916005) (lf 3457353)) (node (lf 59926403964965) (lf 6107603027) (lf 7449976937) (lf 3359091))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3375481) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879686315) (lf 14698586323) (lf 7449747505)) (node (node (lf 1695903) (lf 105563317338136) (lf 1695903) (lf 1695903)) (lf 1531963) (lf 68725987057755) (lf 69827243663455)) (node (node (lf 10268893321) (lf 102266795671606) (lf 10268893321) (lf 10268893321)) (lf 1441187619047604256) (lf 7181475939) (lf 3424537)) (node (node (lf 55528088969221) (lf 116561655005256) (lf 55528088969221) (lf 55528088969221)) (lf 8560226109437932765320) (lf 128108608430249) (lf 3244363))) (node (node (node (lf 1122437) (lf 3359103) (lf 1122437) (lf 1122437)) (lf 16040452267) (lf 1761367) (lf 2056419)) (node (node (lf 1812127763) (lf 12215091254) (lf 1812127763) (lf 1812127763)) (lf 2072769) (lf 139103322218653) (lf 1153061708313116862)) (node (node (lf 4228128799) (lf 12482797626) (lf 4228128799) (lf 4228128799)) (lf 46734412161093) (lf 130307497681093) (lf 3309863)) (node (node (lf 100616656707747) (lf 15435874383) (lf 100616656707747) (lf 100616656707747)) (lf 1925327) (lf 15906726059) (lf 3424599))) (node (node (node (lf 40133852209157) (lf 12482723847) (lf 40133852209157) (lf 40133852209157)) (lf 35737416572945) (lf 119311441764505) (lf 2056315)) (node (node (lf 1286277) (lf 94569274638376) (lf 1286277) (lf 1286277)) (lf 69823350956087) (lf 105784551419033653416149022) (lf 3187075)) (node (node (lf 53328528793625) (lf 12885549120) (lf 53328528793625) (lf 53328528793625)) (lf 125908377247941) (lf 128108608413863) (lf 3408183)) (node (node (lf 10920940892388331929636) (lf 125358687682646) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 15906480325) (lf 7315497005) (lf 3514795))) (node (node (node (lf 110512261243017) (lf 15033171975) (lf 110512261243017) (lf 110512261243017)) (lf 3959840787) (lf 9150593986187843240136) (lf 17114816699)) (node (node (lf 118207768879251) (lf 100067101294636) (lf 118207768879251) (lf 118207768879251)) (lf 140200686117047) (lf 1585320401457348688) (lf 3178765)) (node (node (lf 8265006124671624773784) (lf 14228676692) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 57729796874311) (lf 57731273269289) (lf 3547567)) (node (node (lf 58827831877675) (lf 139653412798566) (lf 58827831877675) (lf 58827831877675)) (lf 53331750363153) (lf 8523735143) (lf 3178861)))) (node (node (node (node (lf 1204359) (lf 3473785) (lf 1204359) (lf 1204359)) (lf 4228259887) (lf 8043744303020015894674) (lf 1657385143260479568)) (node (node (lf 1140957193) (lf 10201194520) (lf 1140957193) (lf 1140957193)) (lf 11585104749883086422042) (lf 68725987057741) (lf 1720444884831944766)) (node (node (lf 119307280507017) (lf 109963377180726) (lf 119307280507017) (lf 119307280507017)) (lf 141300197744817) (lf 15504023779) (lf 3195163)) (node (node (lf 1368103) (lf 126457259802696) (lf 1368103) (lf 1368103)) (lf 647245) (lf 136904835670185) (lf 3178833))) (node (node (node (lf 1613957) (lf 3473791) (lf 1613957) (lf 1613957)) (lf 1450033) (lf 1540282755446358038) (lf 2039929)) (node (node (lf 1237139) (lf 1597596) (lf 1237139) (lf 1237139)) (lf 1417373) (lf 8265136760400524181660) (lf 141304359002305)) (node (node (lf 4228112407) (lf 13893058618) (lf 4228112407) (lf 4228112407)) (lf 55530236715013) (lf 127558718603460) (lf 3424553)) (node (node (lf 100617059360931) (lf 16912449615) (lf 100617059360931) (lf 100617059360931)) (lf 1053962173398220994) (lf 1941613) (lf 3178845))) (node (node (node (lf 40134926016521) (lf 1597447) (lf 40134926016521) (lf 40134926016521)) (lf 91880723694654925561987088) (lf 136903762043081) (lf 8389615675)) (node (node (lf 954848893111255172) (lf 11274838056) (lf 954848893111255172) (lf 954848893111255172)) (lf 34638576148511) (lf 140202833862875) (lf 3285391)) (node (node (lf 53330676293657) (lf 123158187999296) (lf 53330676293657) (lf 53330676293657)) (lf 8412634141899923931268) (lf 1071984270166769830) (lf 3522871)) (node (node (lf 10920940892388331913224) (lf 139652339056726) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 647239) (lf 68726792233005) (lf 3424613))) (node (node (node (lf 86321394720901) (lf 15436144742) (lf 86321394720901) (lf 86321394720901)) (lf 34638307581975) (lf 6241869907) (lf 2072701)) (node (node (lf 118209782145171) (lf 13087637548) (lf 118209782145171) (lf 118209782145171)) (lf 140200551866543) (lf 1585320401323032608) (lf 3211535)) (node (node (lf 2617548835) (lf 15033983072) (lf 2617548835) (lf 2617548835)) (lf 57729259970569) (lf 66527500738633) (lf 3211591)) (node (lf 96218878664867) (lf 123709085556937) (lf 69826438291503) (lf 3342703)))) (node (node (node (node (lf 1597603) (lf 3219847) (lf 1597603) (lf 1597603)) (lf 4228243495) (lf 186922681647172) (lf 1657384043480219696)) (node (node (lf 5435957257) (lf 123155503644696) (lf 5435957257) (lf 5435957257)) (lf 1532077) (lf 12839492372788973043788) (lf 141304358985919)) (node (node (lf 50031738707987) (lf 117659958689846) (lf 50031738707987) (lf 50031738707987)) (lf 581699) (lf 15504007331) (lf 3178785)) (node (node (lf 30239724216359) (lf 14227767375) (lf 30239724216359) (lf 30239724216359)) (lf 876623) (lf 1925227) (lf 3375445))) (node (node (node (lf 319495) (lf 10201653272) (lf 319495) (lf 319495)) (lf 3288719401) (lf 119311441649815) (lf 25233924200)) (node (node (lf 1286291) (lf 14228357204) (lf 1286291) (lf 1286291)) (lf 1135012671697289372) (lf 1826911) (lf 141304224751841)) (node (node (lf 12819112095) (lf 125356808634426) (lf 12819112095) (lf 12819112095)) (lf 97926681079912863791333380) (lf 61029808365607) (lf 3195179)) (node (node (lf 8486285992611741450374) (lf 117661971955796) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 7315529805) (lf 68726792478821) (lf 3277151))) (node (node (node (lf 79791760605864921497911300) (lf 13422878792) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 97318390276241) (lf 136904298930389) (lf 8255266875)) (node (node (lf 30238650343447) (lf 116559507521576) (lf 30238650343447) (lf 30238650343447)) (lf 69823216672815) (lf 140202699612375) (lf 3416479)) (node (node (lf 106113677910169) (lf 138551351017536) (lf 106113677910169) (lf 106113677910169)) (lf 98531217785703672605851654) (lf 66527500755045) (lf 3277119)) (node (node (lf 96768366002312) (lf 138553498501216) (lf 96768366002312) (lf 96768366002312)) (lf 1695943) (lf 139104127590605) (lf 3359079))) (node (node (node (lf 647185) (lf 16912539772) (lf 647185) (lf 647185)) (lf 1396149973036613654) (lf 6376087579) (lf 208915598884956)) (node (node (lf 1253401) (lf 116559775957036) (lf 1253401) (lf 1253401)) (lf 7084410014100092207262) (lf 9445746397716005191888) (lf 3326223)) (node (node (lf 11476983971) (lf 16643981379) (lf 11476983971) (lf 11476983971)) (lf 12101532530700077006856) (lf 8121032745) (lf 3375433)) (node (lf 1053944579064422562) (lf 1008921229322190992) (lf 140203773452463) (lf 3457393)))) (node (node (node (node (lf 2483101701) (lf 3441021) (lf 2483101701) (lf 2483101701)) (lf 11879702695) (lf 14564368595) (lf 811091)) (node (node (lf 11879456905) (lf 138548666662936) (lf 11879456905) (lf 11879456905)) (lf 16980074669) (lf 123709890928845) (lf 140204578824415)) (node (node (lf 1319069) (lf 136351656640566) (lf 1319069) (lf 1319069)) (lf 1630403) (lf 13134568226422340206660) (lf 3309861)) (node (node (lf 56628540203047) (lf 15033172047) (lf 56628540203047) (lf 56628540203047)) (lf 1679555) (lf 7449960491) (lf 3490133))) (node (node (node (lf 1368199) (lf 11543085063) (lf 1368199) (lf 1368199)) (lf 3288703017) (lf 999917878962077846) (lf 17181909224)) (node (node (lf 14295474329) (lf 15436316774) (lf 14295474329) (lf 14295474329)) (lf 35738356244511) (lf 53332690001951) (lf 1157564759124410560)) (node (node (lf 14966579351) (lf 139650460008506) (lf 14966579351) (lf 14966579351)) (lf 112713432342661) (lf 13208337187768711561254) (lf 3391789)) (node (node (lf 22542605918217) (lf 136353669906516) (lf 22542605918217) (lf 22542605918217)) (lf 5167947789) (lf 7315693645) (lf 3408225))) (node (node (node (lf 110512261111941) (lf 14227767303) (lf 110512261111941) (lf 110512261111941)) (lf 3959873587) (lf 136904298930377) (lf 16980599003)) (node (node (lf 47832447049751) (lf 126455112319016) (lf 47832447049751) (lf 47832447049751)) (lf 96114251522628260181950494) (lf 1843297) (lf 3547567)) (node (node (lf 123705863938193) (lf 1695811) (lf 123705863938193) (lf 123705863938193)) (lf 8486430125394151096454) (lf 7047274569) (lf 3440961)) (node (node (lf 127555161366664) (lf 138553766936676) (lf 127555161366664) (lf 127555161366664)) (lf 53331750395977) (lf 1957999) (lf 3506535))) (node (node (node (lf 1302673) (lf 92369177608216) (lf 1302673) (lf 1302673)) (lf 12752183446) (lf 14967070875) (lf 17249050861)) (node (node (lf 153933305790472) (lf 126455380754476) (lf 153933305790472) (lf 153933305790472)) (lf 1441187619047604256) (lf 9445746397715736690848) (lf 3227927)) (node (node (lf 55528088969251) (lf 17046683715) (lf 55528088969251) (lf 55528088969251)) (lf 119310502109321) (lf 128108608659657) (lf 3490121)) (node (lf 11068262641749675245580) (lf 5704933395) (lf 7449976913) (lf 3391859))))))
set_option maxRecDepth 524288 in
private def p2478461 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x141429d4bdb864a0dca5ecc9c3019623125ebc75f0e922dba398c5830c791b6e36d873097ab01f43c788150dd92f4e50e830497a3201c31a4a35946a18da5e7c8070c6d087610e81f4979b06b413e4bcb8c621f3459d4af595ea1cc25e4ca23039d1cbe406872e978f1adc4ec4bc5839e2f0e1838a2394461cba5e0c3e5029e0ddc1838bbf94461dea5dec3e509dd2eee32d8bb08f0f1e1c1cd4bb9817a23125dbc7310ff21c225dac10314ab29543cc4bb395961cb25d8c2b311892ebe282851e975b163c5d5c4650c852ea6195856b0a492e9e0a780fc974b14142e085209747148c5d0c61f082d2e7e1958ac6973b0ae413e4b9b88a619025ccc45f172f162431e4b9580a2040a5c9c4630c812e46075827e971f16042964b8d8ac618da085c10b03ad2e2e0d3827c97130d1c2984b878306073a3c4c7b30d9f0e6c3678788970b088c0bb81f696ff014431c8b7f01fd2e0e31c8b8181fa2dfe408870b8f8e1c2a5bec3450a5d2dee140827d01a20ae45bcc0fd16ef0bfc5a5ca230e0d00a65a581db0a5a14bc1e3802906992dd62bc83e506e92dce075828096e3143c1ad857f0a992cce2c18b3296df066c1384b6d848617145b44b6b8b0207625b4c64f05762d9e33a8b65947e0c025b1c035006e09d25b0c30d05220ada5afc5210c3219d25aec55b0336071a542c61d15092d6e0a78a990ce91e8e41487a296b3058412c83108d8f026c0e381cf042e01f437686c70e2e1e3c0a9805107d92d5e03e82df16ab1bcc3f5875696a715a42de8a0c96a3162c0ed4b4f818a21f25a6c50f068215fc2974b4b869614ba266c4cd081610e25a4c0e901152d1e06288b6968b0b1c1804b438e8a20625a0c5a90c591e0e363878307352cfe0758aee967b179c25e8690967714142904b39849a0fac30b4b3786c2161c1ae4b358c9219d2599c35b15de18ac2a6416b858e179c2b08a0282cf059c03f816a812b0254049830696630fec2174b2f8a0a14f2596c65505112cae30e868e965315ec31c4b27903e1e6e406879a964b0b441394b238c3a19da590c0bd11452c7e2f3860e963b0a9443e4b1b91262c66065887c962f144c2964b15959a185a3c2c78507352bb6576863496271ab4588c4d10d492c3e25e868e961b0bb413f4b038b1e2c0a585c8a3017a21fa584ca7f10312a9e24684ee8faf2a9c3eb4b078356022a582c6ab0c792c0e2328644960317642964aff8a1e14ba57ec7f50db31b64405863095f70bd413f4af9835a076a57bc65b0d051dce3f5877295eb18cc36d880e95e720243184af18cce0a4a577c35b08792bb6512830895d719242e58674946728cc29f47658eca0c22574c64f0ced2b9e30d867695cb1fe44104ae384aa077a570c3410a5d2b7e0d3828095bb0b9c3514adb80320c7418f838895b31f443fc879c95a706ac5694ad7834e09ea56ac13701152b4e171827a94130f541eb838a8f9b28243e64ad184a6022a567c6170a4a2b363f98acb903a1f32564c6d90f812b1e1fd8416949718cc51283068ecb1d9452586328e1f205c387473f903a1cfa548ca910f31290e52187cc958b03144a54737902e1cda561ca1b1011259e4b3801895831adc3224abf88ca116c4df4abd8aba18ca3e7c80d0f9d2aee494884900311ce638987eb0e712ae64dc89c30d6226fa55bc46508a2272a55ac58d03b52a165428300956715f431e4ab18d162abe53f87bc955b1d143954aab82760472554c4450c812a9e41487f0954b0b443474aa38bd21784550c07d07361bbc54fc8170f092a7613e8281027a03d220ec62b083a14ba54dc57d0c7d2a6651f8308952f1d8c3e2c7c70f892a5622e8642952713a440dc81b152320743df4a8f880a10f2546ca3d0fe52a2e3088a898d162a1e53f87f0950b209c3464a59860e209e52c882694d71d94535868e8fb720343ed474f8dbe1d3a541c58b0a592a063e58a7f9052209a53ec7db14f720344164a798cc218b253bc80d101529d628785810a9529ce29e8a719462201a537c139016203ca536c5e70c2129ae36f883294d320b43a4c80d0e91299e0d6827d0a9a153c28a822d0bf529962178a63905a298640687a694bf101c3164a5d833614f252dc14f060d2966414875a94af101421c4a55903a1c123fec7fd0c49294e03e80570dda20543704a5181b603f2527c53d0c4209d237bc7750dab01f436a86f6949b01844464a4b8dbe204a524c325082d291e22989888f3f053c18146dd8dba1e7a520c14f1481291651f8302948720743ae4a41860619dc51fc75d147b207440d4a3b88ba190251cc0bd116128de06588b0946b1d144034a338f9628c641487d6945f066c17f8271145b1d6c3a2c8290e8928ae0578280945318dc513c303144b202c511c80d0ebd2886003807d0d92205c37746cd800e1b2e36686ca943f1fe43e84a1d8dbe1d9250dc81d0f312866003839b0d9620143c346d790121b5c3cc8414942f0eb42594a158cea284e40d86d7101218d2508c5af0a591b4e00386d50da5283e3278674941b19d43198a0b9036282640e88088e871bb440a8742940f198c33283ae940b24ac49b89310656104a1d5c3ab0031280e0cd853d1403188413849ff81b610c24fec19f0bd214f24fdc0df097e0b144fcc42f0c4609ca4fbc55d123927d61a0842493e715a42ae89da93e30aec4f7c2430601) (ReplayFast.packedGroup 6 0x22c411d825f05760144180875b0ebe1d143978b6f117e15e40e78185117a222e2be850f10df14bc296886d878e0d3242dc85b057623a4495823b00a20c24434cb4b0205216e181875b0ebe1d1438380fd02060114028804b12b6260c495885b04be2ff40c9827090c32c9413880d1031e2cca42ec185039d216e12f819704e1214e2f9854890a308e42d98aa0909f1b543dd48458a2218b2052c2ed15e1016602c80a4908316f446e483b897a30aa363c1270d8d20a62bd8b7e803321a400c481790ee205a40ac83710292036439880c900b21144024803909a200a40ec86112cd200643288008fff21bc3ff47f990761fe23fbc86d0fed1f9643d87e48fc721043f147c790ae1f1a3c2c3d7166d0ebe42e83ae8eb3216c3c2403180621d6218fc041063d0c4e428831286c30f5c1b0435d87ae0d721afc3d706bd1ee642e87b886b30f3c1ac4357879e0d5a1aac3cf06a90d6618b835886af0c5c1ab4355862e0d521d7c853075d005e00b83ae801b00341d74015802a0eba00cc96f0031205e4be8018902b222c00c480d92f20062402c90d0031200e4a18018900325ac00c47ff92ea00623fcc8af00311fde4b980188fcb260400c47e391de00623e3c95d00311ee64b180188f0b258400c4759909e00621d4c3a900310c7e18f801886270c4c00c4321864200621cfc39f00310c7618e801886470c8c00c47298eb21ca2390c7590e411c563ac87148dd71d6437546e58eb21b921cdc7b9073501f63dc807c800f1ee40034725900a1c9237fc8050dfd1dc640287708ed7205c3c246c9902e1b223b3c8170ed51ba640b86e88ddb205437647358ece1cd23a0c7670e811bee40686fa8ef720343bd46f9903a1be2378c81d0de11d4e40e87528f571f1c3d5477f8f8e1dfa3eec7f90fed1e2e3fc87dc8efb1fe43be46f590521bd2056c8290159189640186248df7200431246f98ffe18922d1c7e50b451bd63f185a287371e2c1cd40ad8df202b2378c6fb015901f637a807c8ddb1bb403e46d18de201f2003c6d1000d0676193819c8d8f0f3436342dd84920b725fec03517f900a60068028980f0c6c6034a538066294a599c44f166532162ab8b3a966f0c7c59b4b2584be2c9255ac0671569069601b81a4834300dc0d041a3806e068a19bc315066d17c61e985f089970f4426544c787a2131a264c3d109910ce618a8338866b0c5419a40578066015a02ac03300a9014e019805286b300e41ac435780720d5a1aac03906a90fb61e683ec81c700d407140e1806a038263cc2ed18f10d3618e834c80d300ec034406b807601aa1fbc3d507ed0fd61ea83f481eb00f407a40f3807a03ca0dbc03f036d17e61ed85f8836b00fc0da41b9807e06e226ec3d909b9103e190840e869f0c741a745fb87b617ea26dc3d909b50d8618f836086bb0c7c1ae435f863e0d7a618c227186129be01e8a6e9907179c5974c8197fe19da63fc4d109f531f61ad854898f70fec06d842e8de71bcc03e4c798cce1aa23f5c68d0c2208dc34586110266092c16dc7eb05b531de1ad8932953f131c1cd8a9f0f691b26364800694f71d4c40e882a9017202c53d868c98eb066c0e54c738c1e185c2f1824b15411d563b387548ea320a43a84c718a2605ea637c0ef04fd1ff641487fc8e230c9420946cb8232001c365871098db29fc4034c6b896e10e2634c0f104fd319e0d5827c98cb13443544bf397e619da631c0eb087d318601e803f04f5317e3248a0b8c66282c3394c5d898a130c55047178e2e01f262dc4e706ca10b238bc6ed102a1c5a62cc6490ced1c7640b871c98af063c1384b5586b610fa16ec23704960b743f5cb5500f91bce3f586f298ab24d449f84bd1265314e068827495870fec561863498a30c942994c4f87f61052626c3db07ae153a583c27f04fa03a45834c4b8bbe1a32624c2e505c6022a568c25915a116a635386a507b616a413e81ad0bf1311e17982f5011531163d18806942f0e8c50b479990162024406881d103e1e64621c6771883186c2094c3f87f610c261ec3e50c2d30ee2bb8632896b143c2a444b1896a0e842584c3980be076a61bc1ad16e130d63248a07942619da494c6671252281a619c0d1096e10ea618c5ab03e530be03281dc985b100425c842c9857192434746c5902a1b14003476d900a1db2614c5690c61309e30a8c25901620343fa4c2381a20d442184c2181a210c2371c8050dc52b0e5618412983f0dc421687a30eed2b2627487a795921e9a60ec43d087e102c26e4c1b889610ea60cca311031305e29f8c1594621caa3c6c78d073528b65f28a2d0605304e3608640982304045a5830896bb14142ad8b5d17661482607c3e706e92b56140827f04522b52606cc05164e19da605c3fb0656302620b8ad90a3d06762af832d180e14fc29d819d0bc22862603c50b0a1a2862602c48d0829300e15d825f05fe30065168be497ff186c20a4bfd81ae034c5104bfb831e0a025fcc30106120734093814b0332066c5ab4baf86562eba5fbc32517eb16bc2984bf3964e10525f8c6bb17df112c3204bed831e07325f1c58b17c52fae33a8be9951a185a5f3c1a715392f9606d827297c716f44f047438b1614ba127c24f0e8601f2572c51f0fa32b943e8470d8b7a19d2383c80d0e0d1b7e36f870c97c3090c3b246ef8dde01f25efc35317bb)) (q (ReplayFast.packedGroup 6 0x335e15988a8991f286c20d4c8b87ca18543fd86df172921ee64983088cf7216c33d887a98472b343084a6b81e2137421c487b8d72322a33dccbd04921aac35b8cd719b619ec6758cdd10f60ac433f82b314d6162429685330a260d1406780af16fb09fc1408229036d21ee12486ab0d6e2df415c82c104fe09f44ec89e701a2063c2b0887a96fb1aac35b8c8f19da1d6c2b08a7f13a6272457889e68cf7092466d86ab0d6e19ec158867f10ca29ae672814f06121d6c3af8a7f0e0e2e9c068827f057229ac57889e1030a2412578c655161d29ae4e3818511f12196287857d0a5919ee1248cdb0d561adc33d886505720b0413f827d13b22784068818f0ada21ee0e387330e162e9a432c2490d561adc66f8a6b0b06323c3ad875f0f4629fc397886507f62df443d8af113c12df632a8b0f0d1a27442ef856d038e063c1408c230a9d219643289c715e315b40e3818f14562a72535c6ab0d6e26244c58a6b132919ee35586b70a1e15f4677867b05720b0413f827d177621ec0d8862d01662df4190467b8afa323c3ae8a1b0a1e19ec33f862d15e214aa535c655058212f45358c8e99df11a43214cdb84921adc66d8ceb19ba113c673864319de33940a782b306122dec3af8707174e034413f822919e306dc009800b019d33be2a982490d561adc67682b9058209f44ec818f029e071c36d8761061133b612486ab0d6e323c3ad875f14fe1c1c39781c7031e0a040688ced19d22e9c4ec4ced974e274a675c6ab056633ac16088c499d71aac35b8c8f0eb6324c53f89d913a633a632a8c9499cf1624671c44f0c853376355898f132a179c32a82c10d1a209c6474cdb84921adc66d8cdd19ca053c1848c931976338a672c9d1030a0ac447d4c938ebe1c1c6494ce3931a061415888f099bb336c12486ab0d6e1ae466f8cdd0aa6160c4c58995029e0b04183875f0e0e1cbc0e3818f050233860688ba699bb32ec66e4cdf84921aac35b80510af2073c39986db0e161d8464782c119262762647c6b7191d3376124898b132a26340a782c10ada190c183875f0e5e071c0c7828104fa03c421b82f9045a153a66dc50f0afa19fc2964c8f8562323a66bc2490d561adc48c8923029e195416083070eb61d743af8a7f15961c1c3978c95172a24744878cd7161e245a66bc5830d56113c1ad8cc3123615b466b81850562239a66cc5490a9a08ac2fd4cd7838e073c0c780430a9a0e2466ac503064a148a661c35b0a1e2dc42a4822b1985334e3458a6308592b3e11f85c107ca2b3a668c48509161e32667c5af0bbe1842666c6550582332e18088271929332625b8cc787ba13f2662c5e30ed5330e2fd8cc18b4a14b265fc35106e132f6159887c9977113c65cc5830c8532562f3868c90b7216c64a8962996f1b443b88356996b066c2ad8cb099671dec3fa4cb18a0a14fa4b1c957054a258a5bfc00d16fd25ce0068972995f12ec2608aa0995b012c0a68102995701442bc81ce9953154c2bc854906b62642653c10301fa012c5fe4c9590b63252056c3ff01a602b2652c3ff0829328e35c86ab12b13286159897c992b0acc4b14c8b856622aa5d4c017002a0034401485b90b627a4599c2b311811ce606380b7101907ae08c873903d5216e42d893d16c6240c44f82bb04be32243ad874517ca27343af87071666113c22589931926275a599c89f0576097c644875b0e8a2dbc4f2875d159627045998ab30c7a277c2c1818513262cee2e08ba896670aec12f8c890eb61d145f28a7f1666275c35889ed0caa2c94645868f01a6035c23b8119098e1c543dd4b33857632243ad87450ebe1c1c3ae8a1b029e325412f8be516de27944e68b3313811a6621f843d0d322cea64fc583193b113c31e4bc180a209242bc8bc0993721a41834c9980a203fa64acb9513252d8e15788c290c31df4384485b90b60ad44304b3b8c5615224bac0b7103923be1f18aa090c32cec42dc861018e22a4430801b10b621f445286ab118a0aec12f86b7191e1d6c3a28a7f0ea225d242dc861003621f4452885b16c62eec34182bb04be32243ad874516de1d843ee823b0c7a325447782bb1912325e3af87071176053c5ca88b0992b154c2d7850107ba185a5b1c2bb19121d6c53f87510e8a097c4bacb2516c6034c06b88ad12e9218615988609927053c5ca4c918c5610e2599c5831665323e64488fb191b053c1248306976701442bc824917522ecc0e74c8b84760c0414587530eb9322611d830090c309a44304c8792d609c25d2c44f11612dfe00b801515752cee15888c2966f005c00a87f896670d6c08180fd008603441c48aef15e30c941fc84169303160c4c9497980a22dd2430c8a3114a229c430887d12f2258a4b5c19712d525f615388aa92f3230442dc23b10b6117c22788a9117622e40a78c0290b708ec454825f05760c043ad874517ca22e422588bb029e216a4bac25f0caa2cb4145868f03ca1b2e23b86ca90c321844b14973802e0054406496f8f2e1ef420d84ef064a0f741c6496b83262ff24b3c1851675258e45582a71185258611f861692bb185c39787f492870f3c37b835890c32184453490d830a2e92477c583117d22be121861690c322bc45288a9118221f445188c30476097c15d83010eb61d145f28b6f117222fc2c1863d0d56218446248af914a22a4460887d1146) (ReplayFast.packedGroup 6 0x193c31c828f0eca204c404880f0296287436f8a1b147a1f746a086750cee170c2d98489190e364e6848d47154125c6479883f11da2a82435c9a312e221ac5504d31822e34c26c8c6351b1f28941804d8d8582289e51386349b17090c4634d89881618b26c3c5e10a7536161268aec97032e0431a4d838f4610c26c0cd810d9a2e1e0228b869b0305f40c981c69aff09c44b582729afb13443534d7b82961b426aac71b0201347e1a68d0d8a2614c2642c045030e073a414c61b0cae19646a5878c8cf7031c40b41178cf615dc08b47938bbe31f44e646f1944a18d20fec14f15d9045e33d81fd113e270449e89630c72204c50e89af12f621d4124830111860aec1578921022e240a2e3c1cf02de07321c9c1a50399045e31c88130e8208fc3b2814b143a350414786ed0dce0e4c4048acb101e1f746b2807d0fda1bc43b486d519120ae46aa8a1b0e6a201c2e3878d07fa045c20b8183066e0144414871b9a1a07322e3c5c70e350e4e11f83930b6a079c1008203030601b2378c23f0b8206143088c851a3e17c229bc2cf04e50646173827e822f19641cc8391049232ac0e381cf008a012c29b861507da1e4c3c786ed057a064418386cd01f2099c08b86f08a6f086403e86d10fda17c429b81950ffa099c366401597aa0fb2006c9b1002e003400a881683fb344465e867b03fa335a6bcc3250a6108f611e81ce9aef08ec6ae4d7381a209fa0fec577054e0ac46ba8d73194215dc31c88091436204c36f8d6d03f935ce15984df1ae632826bac23f049223aa6b9cce50ec935c60bf85209adf02dc0638aba9adb012c0a581029ad705bc0d24cc58c2e33141f586ee9ad334e420a8d499a96352200fc1c7003e07326b3c0b7018e20522f2c6c90d9a1bbc2f287869acb0b046444d339a66097c4854d63890a13a26b0c50d0a7d357e01a8033020107f62bb82490c72203c3ee828f03fa321e1e683d30c290a3e15f8145149507f62bb863910261b7c39a8a1d100e1d441248d4703fa0e446a586230c360fec1ff828f06011c6e30b8495876a0ecc20d428f9a120aec15e86ef0de61c3c380811901c60a3c07f80450d9205c40b981c683fb15dc31c88130dbe342440787dd0e6a28744038d4703fa0ff424a841b1a8209242bb863910261cd46a886df1a12203c3ee88070e8a1bb43798d5f0e02321c41441fd8492351c20a8417092a19642398301049235443a882bb057a1bb403e86ef0e361c9c6af8051065632ac0e6816f0d9206940c682670ffa0a3c29b81fd0c21357e3c78769066e0fb430b85c11abb0ac415988a4892b12543d98d410de5292e2bb82491495356e36c87c09ab30c84191862c9aaf0f341e884ec990f188c1fd83ff01c60aec6434d55829e354e1248aec9aa3011401281ce9a9f352c3b54d4d87c6122c2734d4b882a0eec20b4d498d9e1ecc24a47af9a721bb437987af0f6e131c1fd8ac7082a0eec24a4d4786320c5420b4d458afe330a6a1c145057e0c0a6a0c235057a0c0269fc6c90f6a131a69ec24702960c1a69dc145026203f269cc3fd08da105269bc6ed0dde1da436483ff082a105c1dd833682ab1c5c0aa4d3587a60f443454d3386320c6c3fe42d58caa130416a4cc58c2e18441f18cc485a7195416985eb0d1919ee33d8d3196f6238a697c5df0a9534ae417878b0a753326260894296f70acc451485b858233a233dc85b0cf62dec4f44c93992e209c1814b7b924224f444f89c1192618fc32085531a56255c1248d2f1326014467b87810f421eb45bd89df1536279443d89d7089627341fd8353199121ee124814f10f52dee5bd832b13ae112c56389cc9a5f117c2c489d716f6277a687c1b7002603d2649c89f1a1e27b435986b112ae275c124814f06121d746498a1b13262dec4ef8ce7139a0fec2c4841711860c9405b80c70a5e144c40b4b7b92ae09240a783090ebe1cbc2b68b7b031e071c0c28b6396c6240a687cd0f047e092448182a312ad343e342889f1a56255c36082c1060233343af89e50e0e1cbc6968d0f132534b622f8cb89a570a944614d2981a2349e15c827e9a4b02bc54e4d238e4a069233dc67b166534862f3868a9a3f16c428385209a3b0ff4242841485ab0b543474d1b867a15fc2954a8b8ac2179c5454d198a42071c281818f0a95345e54386108e731ce44604d158f1a036436a467b8cf63442689c4b7085d344615988b69a1f01442bc8cf89a1b063c0688284975325245d44d0b929e112c4a64b37801a2cda684c035006603fa535ca6b0879341e2428aa09a0b0d44681c5df0a91340616482cb0da133fe565877899f708ec452496780a222c233dc67b10b6259c6504cc9885a33241ba4cf78e6a1b7c67c496792ce335a67ac14f0611259e65e896719bd325e32a82c1161d259e64b824905620acc320863f0aa633d43ad875d0ebe29fc56587070e5e33e40288cf717761a0c2d78cfb0aa611a42c18589114a22fc4b388bc99fb06142904cf78c7e190412486550582333467b8cfb88be22c267cc1cd031e0a0406880fe99ef11a42c189c9161e274a67ac30105720b0413e8bbb118a1a0c3518545045633ce2d285f899df063c676c27d050204f4675c0af01e9325e12482b30c82112c2278ce5192e0c22672c14f1175337e15988a699bb244c00b800d002a201266dc249029e324c183467b8cf6))) (q (q (ReplayFast.packedGroup 6 0x14ea74fc53b0fbe1f6c3d5882d085a3a7630d8e349d37286c3d24c0b8ab214146054e9987f610445024e9784920b1c5eb8b449adf35bc4544e95869614ca749c9311d2302ec0668aba9d1f115c3204e8d86a624ca745c0c512613a264988e87819622a2724c3531c913a163d587de9d071aac3514e818d56190273fc77d0f8539f61248caa9c7738ec3504e7b9446073273cca310a7d39de287854c97932f241844e75920e193c4904e73858a38f60a4830297a724c44658935126e09242468e3d0b7a221433c8113104a050c5e94e718b1e190a737c3050c2e39b63ee87609cd728fc33a4e69888a295a733c22904561a8a732c6b117dd088e364876f06a907ce11181f29cc72f944368c7a83e705dc0f94e61865614141a98c0b158e1e5c3ce8a310efa14ec2ff83709cbf308c28f4e5d831e2e7272dc3551cb31dc43c346f78a7a14ec0cc86f69caf1c2c3e280fd186613a237bc6f706a904d609a80f29cab1e2c3a54e53805e0d3a5a4c61d0d1916e6624827d04fe06cc5a445078b72141a728c40108062862727c0d901aa2882726c185047e17045ae4e4b84c2098c3644e498ace3924310861f16de21b42164e49833614fc3f087df0e9e1eac5b786230859391e339864b0c9a1e32722ca990cf138fe44281951a2b37a449245f58bea1a8a5fcce2f1b9d06564988e3f032a24d2536cb35051f2a34308419594da09242a9892d124e211c14789370b1215f4495893900a2345430c86490c9a24fc63f8933032a287439a8bf8832b0d4c02887810f5a1f841b98375187e14fc29d832d064e0fa406a80d9032a179268ac92d124e211c5f789331a2a371a147ca6d0aa624b449388470b7a390c4958e030656186428f87d5143e2b2c50e88210fe60a3a721c45f0c8129b612485530c761ac449f864914da24dc2c4857d125624e402885e71b7a287439a86df168a33e44834dbd8ff620cc30a868b07ba36f2536c6490aa616f47018b35125620842c187dd14da24e2720c19b039938fe4988e3d829e1234124887b061224ac3ae8589147a24dc2de86789c77177c29d4e399c5e172c71bca1f104219d271ac4bd0d15387633a8a8d0c1d34561a985c51c3619d470e83dd07c20fa440c861f080213f43d18a310a7e14ec25b81990bc234542194dfd8b7a37f2719c7a314fe10b4682868a9c63106c68e8327154138be2e58cfc9c5b207c715c79b1c1138a62a685491c4f08ac0da4e25889618f252ac41714aa03fa711c32b0ae6388628f861f0825387e14580a70b370a24145859b02321c543c64df387fa12246f9867698ff1ac42258c7e9c3b171470d867507ba206427e87a3096e10b270dc5c5047e2faa70cc5891c2f117c321486d8f561d322fbc50f0a9a15242fb81b500162194436852e9c2b2a1c30a4e1387f23012558cab109cd37ae45f80c71bd5201645380c71009384606387c695df03bc2068aee97331ac45cc4df7891a37dc3394e0f879a0f3c6438cb306e938361f5814d154d2a8e30b861107d60f8c5514e0b891a0e02704c3fb1809381e168825f15e229a45f24cc987ca15e4339881f1042208c3bd87dd0f8a2dd430b860f09ce08dc12585e719913816359863e9c0716f4700c32b0cea37fe40f879b0f9e2e865d0851e9483123452043818c9e053c1248a990ced0b3e27e838109f50b3616782cd0da137f6327824916b507be2bb81ee9bf70c942974df9947a19da6fbc81f0f36106a6fac23b03f931b663686349be7207c3cd84129be3193c503c48d140d37be3278a149bdb08ec5ad4deb917e02dc3ff483794ee18d20f7c1ef106e37a615288a89bcf08541014dc19b623702283c50719f9379649b8b711255378e13187fc9bc331b43474975824a04c42744123857e048c18146f9818e25d2284c2650a121be26efc26707fe1be26eec2190422071a6edc18d0395048e091828a9bb3141c28f453784be035c29b4dd78c3e14fa4d3c3d3079e140c287853b134d375650d86df1b25374e41c88ad154137462e28dcf854623a26e6c26f0399372e06b80fc9b932ffc339483783de34c441b85c51b8f23a46e2c2af1151370e11d8cf49b8308d4550814505960c0a11ac23505920c026dfc7870ee22a842628354906f07bc4988d31124a221431c880f0fba202451e8813143a24b44938847051f09243088db10cea19e418483010c961934248814504362a820f7cd31051e224c0f788370c7136f625b84f897472b2c50d8333030e2e8a6ddc48d186920de4048a3d0c9e19d4390c5c51b4907be31c88870c9e202451e867710fa122433a83c1102628746a08a1b0e6a22444478835111220dc2d982490b8a16f43c6876b06120c0444088990e420ae415d82bf11061bbc04680931ace073c2e381cd0a2606340c78025050a05ec56381ef112a03c40454db9854a22da6dbc25f16dd36d647b8db3855e22da6d8c2471b5f052c1844dad920a0abc4624da991760abc47d428f9a620a3c6d44dab828e035c08047898f12124a6d4c64f0c72202451e86750b8a369e6d08da5854a0a8c452412b82560a2a6d1c8bb016e031c00c4da191d60abc4554d9f8922170c3394d9d8136185a6cdc3cd07a2139a6ccc319062a104a19bcd51066d365e1e683d30c1d35c62848d709b2b143c2bf852c851f0a3c3278639101222dc51e86750b8a0abc47b428f8492) (ReplayFast.packedGroup 6 0x92477b8300850b0bec66b86850d82390c424828506be151c13e4285850a09f2269cb0916690a160ae88850c761a1466b893d0c920bec3608e43050a03bc068892b0aa6063c269893114ae101427a84f1084a00bc55d81a70362232c49c80510492179c07f86df1b79134e2a98cd7127a134c46585850b1624e449b85bd1a572cd43e88bae89a7335c49e86490aa601447018249039a24dc39687330e6a15f451e870b127219dc08085e70906050c6de428585f6134a0aec15d0d761ac423189250c86390c786815d0d76249423186431c8624ac2a98cd7127a1ac449f8649108e249c496828512720d4c2f38365126e162c465824914da16cc6f985c31c563174669868b0c3e34aa715c04f07d231cc65986149be7179c16481991833325453e854086cb16f45ef8c1916690a160ae86b1127e1aec49284630c86390c495855319ae24f43248847124e24b42be8585126e232c2de8249166a29b45f588190bd6178c1f483e10f4629fc62e8c2b05720b2c5508401085a10bc1b280d11be60a14749415d99ae24f449a815d08ca114c31d845d125624cc498848d07f638ac49286b3127e315432483e509ce2ac43de87bf0bce286c49c8e990a1e38ca715ccd7127a24d40ae845d12621234229893308ca24ac4238927125a0f9460686190c961934715881f0f8219e427384ef0b5e16f42e184bf02a224dc3c686d510a23bb4783c86512713bb62af83530bd23aba606c3fb091a3032693c81f0f363012639c55f06a60dd25e9c7c5060b316c209415d926a190c182815d124a13ac0758cd710921b047848bf106be16241be858f19ae24f46938bd297e303ac783843e89d7154c66b893d0b0615f42c2892b126e232c1f285bd049213ac5f5415d81d624bc3598c1d1e160572182c6430aa624d466b893d060a24e42c1857d0b0a24ac49b88cb07ca16f4275893507ca24cc66b893d108e249c49686751c3a2fac40c8821104608441248a7f0fba1f1449286b3127e31545878edd09ce049c247848718e513ae66b893d0b7a1864324893f0d6624941248bf10c2d0c1649986430aa624d466b893d1dda186430d86490c96193449f86b3124a13ac49585890b1e24dc46585bd060a2fc63f98acb1c5d13ae49f86b3124a190c2a98cd7127a211c493892d07ca0d4c752893117e212341b8837506560c9c49b858b119609240278eaf0bd22a840a484bf09d61e9e3d3842c9ddb190c2a9893519ae24f4776892b07ca0d4c745848d07f63bea787c48d1d153bee33b8819103e208c3d1877b0f8a10c41ba84ef01a2010c77d4eed8aa6335c49e8eed0b12163c49b88cb0b7a19d4546830497bb15542f38bdc990715546414d03992a1a3468189389e1b24cc07584d39e1a10fc269827f050208a417c4f0d90920d7c785c54705012f7e2f38bde9c87335c49e8d2d0b12163c49c8937119616f47214f0981d6101421d8f078d3a09fa782c5bd126d3bb62c18eed12713c0e0a78ed6950314142f38bf915021a2a780c5831a512d365a689369a5324d466b893d127e192453f87a30c86113c22c893318aa24c41fd8b0f1a5210ba77ccef918553bfe028856706a6211c493892d029e040438187050e121e8c5188a3d0efa30b4218843306ea186c30f84bf09c20f7c1f3853b1542335c2cc867312793bf625e84bf16ad3bee0a181129df3298c2194ea38ec21f743af877b0e5e162c46582490aa63a8a74ac5131092123445489311d2a02e41914ef78ec21f743ae8a3d0eb629fc492824919ae24f44238927125a1a143248b350d8219dc2d783c10b6616f449b8865127215842f38c950c2a1a2c16482cb08da2a841f48e191255291659a82c714893bd61a880430aa60f741b4892b0b12117c49b8385064a147a721c2490aa6390c358893f1de7179c53643058492141471787cb0f9e1e8c1824e2f9c5e371a182c617108e249c496875f103e19e433a84e108e2139430d842f154604bc1824eed84d2335c49e8589126e16f4282858f119611942a98847125a24945fc87cb0f9e29fc3fa8eed1de324fc777c6b30c81344e1fd8d130d493bb62f386490fd52fe666b8bf912792fc666b893d12620fec3bc8a1b18090576229892f109219045f886b3183a0d7c1be811302ba22a2142c1b105093bae19580cb12613b9e21e8ee708713ba63488a871d513b9e09f80af01e53b9664a86190a7533163af87c10fea20b41838691161e05240a885eb0bc6194c5508cc511de0f042734eb58e9a1d243d5882d1d69307621f8c1d028231a2771c3530a813b860d38d6e94cb09f414082b901a2299434846e78dda1b9c0364edf8ad6143c49b4edd87ca13b276dc243060d3b662d788649c2b0b242f582391c2a1a426a6c48b064e3534548ca9108253b1e3288ec69daf09241844ed587f610b2769c22f03bd3b461b8853b14621dda767c865126d3b3606881129d9705441844ec9880a1092763c65315413b164428ec3817a22a2760c0d1087d3afe30f853a9d7b14543164ebb9272154c424835106be14ec2c48505126d23be1f588ee9d73036c5f28623085d3ade518853a9d6b10bc30d8b0e9d67163c31f4eb18b0a18fa757c7d70c293ab654b83069d5712dc3504ea987ca15e430a4ea78b821842752c0bf11513a8e2c4857d125624e41f280510c2a073429c8b749d43179c58f87d78fae)) (q (ReplayFast.packedGroup 6 0x17944988baf0fa61b74195834f0c81179605c8a3b1552212474880bb17cd127e30b861107ba177c28086a3093e24a227ac58b0c7d10a65f4867886cb0cac2b583630b7a146c208848d140a1e743cd8a1f103e147c30c8672869f335c49e8ac7083624cc246844b12690ce653f8a311272335c49e86490bce1a2c75d8c6a82bb163c2c2892b181624e205cc339126a1aec49280b91256390c19c89350172385c49540b98172232c770834e817302e44988cd7127a0ce449a86bb124a1ac449f815d110a211c493892d049215e402884f5057233dc13e8825031e39ec40d40b98bca24ac2148339126a115c2088cd7127a1ac449f86490d76249405c815d110a249c49686430aa60d94465824900a233dc4128e930cee2cd42e1878886cb154c66b893d0b0a162c49c8365126d179619c893508ae1aec4928e430c8510a619c893508ae335c49e8339126a1ac449f86490d76249405c815d110a190c2a98e43125610a449c857d126e16f459a88250bca161446545e58492014467b44298802130c2f3835319a50ce621485e506712a0616482cb15411fae2b085e90c29179626f80b9084e05744428cd7127a123c2e183e30fd6208c3e284e709de31540a785e48fd7335c33c893c8bcb1acc4924429817205744428cd7127a121c32684b9085224940a78a92885310a44958cd7127a121c05c84010972193426f86b3127e17943f58e351056286c60289311dee2a0446547eb927e335c49e85e70bfe24e433985831a5220622f2c93f09be139c55887bd0bce3c0449c442999ae24f424380b9097219341f284e71bf21efa19cc34f0852232c0d68939017217944988ef712560d4c0c784df02ba22141348cd7127a211c493892d0fd62494360814f0d0a38bc3c087e1104a3a4c3c3876d1dda0f941b88c730a7e008428283389def163c6e84eed8aa6157c321845912553a4e2d98e929d4308e44288aa11d27192c33a4e2f943a1b7c181830901fa093411c80d916ad1fae3f5834e8bcb02e426f842702ba221466b893d07f6123460287970f421e6c53f8a1d0f8238342f28925169b1acc49f8c550c9234822f2c0b902ba22141348847125a053c181830909d208e477e4429869e063c05c815d110a335c49e8847125a38bc49f86b3124a09240a783090eb61d743af87611462286c38387dd1ada040c07e8051008a034406c80d5125610a42f289390b062d342b689370a1e09fc321869708b218b47098930969b335c49e86110c0716bc2de8ece8bcb1584603853c8853092418487630f8a1d843ee875d1596286c66b893d108e249c49685e502da180c2148c051d25180e4238927125a13b427485ff0c0612345518d7112622d3449c4a8195023742717ce2f124a02e425e8cd7127a19240ae8885108e249c4968ea1029a051c5448b35103229fc3458ea38bd6178c5504ea199ae24f405c86491c5e24940ae8885108e249c4968ea115122cd2750c4bd103220944118a7f0dbe1f1434580fd09da17ac2f180d911dd38be66b868509be37ce17d86c09ba311643214a93952619da6e0ca7f18552a0666b893d0c92154c2c48583126e2a0449c4d25804e076a1a7c34f0501332666b893d0b7a154c2c2858f127224ac28283e506a63a825fcc3e50abe2c7a544ccd71ba224f23f5ccd7127a1acc49f86490d7624d405c81a7035a24e42f38e351056286c7048e92869f057405c842710923492142c5850a9d03260c78540817324cc14289250d6624fc05c8931019224ac22787eb0c85032666b893d050a2494359893f0d7624d40ae8885108e249c49680c9119615e41a740c999ae24f40ae8885050a249435d89350d6624fc3248dc1126e03243218a890abe24e428781ad0a9a10dc1404a8999ae24f44238927125a0d3e6e883e5091a1924339881f1042208c3cd87dd0f8a183c70684ef0bd6178c0a38e308193335c49e86490b1637cc49b40b999ae24f44998285124a1acc49f86490d7624d442484450c86154c3f5892b07ca02e42c58585126e24e41af85bd0bce295c58f84b7151102e64998285124a1aec49a86b3127e111432187eb12560f942a9840519ae24f4324815d110a21244658051017215f449c835f0bce295c53584b708f21a2c2128831064a1dfc1bb40b9919624ac4998405127a24fc3248847126e164c2de8cc90906109445480c901720d3c55d83a10746145c336862c8fd7154c66b893d0c9224941348847125a339c2a38583126e232c49c85bd0a0a179c5fc87cb0f9e29fc3fa87ea9be7335c49e8dc18b7a0cac6fb4dbd8b5e157c7834c518b7a15ac5f54547889e39c2142c2850a8e13ac49a481b8c922cd433b8d9f0b6612246e045478a8e24dc142815d110a190c0a78cd7127a113c222892b12620f942468aa70f7e286c51e86790cee16bc30d8c510825151e1428cd7127a057444285bd0a8e24d40a78643089e1114495893107ca1234553881b0cf1151e14284eb8896190a142ccd7127a057444285530c760a1449f86b1126a053c275893909a6232c12483090eba3a8c56589370a0a38ba269c9390aa6335c49e88490b1e162c495835f126e16f428284d31262295c20284b71dba1efc5658a3d0a3e19e419284830849134e2de83e5175e2a9c3e287d2850b335c49e8649050a0ae427a88cb0b0a162c49c8937192a16f426944f585f6) (q (ReplayFast.packedGroup 6 0x22140ce892b1b8a24dc739c589175537166e28cd70b7a24f26e2c19d125622145d58e17124a335c49e89291196092405c8907033a24ac4428847124e24b42a985890b0624dc49c8d29126a301c6e287e10fb2287451e830909ca19e26e2c92d124e211c66b893d0172241c49488cb1c2e24941248885180e0f8c1ee85050336067449584650a7a14fc2f083511b8a147c1928e87070a24c4021848d039a19e471dca3d0e5937163ea87cf143a207c6e28e2f890e19e270bc885033a24ac2328ef11252232c0ce892b0172241c66b893d0c9236f42a985890b0624dc49c85bd0336179c282853d0fb228f433a4dbd910a06745d5892a925306744958bad11090c165848c94833b22140ce88cb060a24a2572c51f19fe0dc21b2c56b0b7a0cac246836515b319e430f8ae4925324a41b18d29126a36f44928e0518162a2435985530b0a162c4988e2f127224dc56c8bae9b7b335c49e8dbd125202e44838847124e24b47398e3b058639e4184824d1c2e373c33a86790c9a123e2478ea09cf302e448382c307ca335c49e8847124e24b417e81511c2e154c6e78c069c2f0f9466b893d1d26211c493892d0c7e190c54a8e1708a624c43bd8933091a1f0427386790b8612fa6deccd7127a24a41b180b9120e211c493892d103e2084411877b0f361f3c3ee87c51c5e1ac449a83e51b7a38ec1618e8b0c862a5473d845312620bf40a88933091a0fec73c84e70826192c19384be9d17154c2c2858b127224dc5d78e889cf7335c49e8a95154e24c273cc3e519ae24f41b180b9120e21244238927125a301c62886130aa6157c49b85df0c8624e4229850f06ba152271dc301163f090c6e349298172241c66b893d127e19244948e3b166a206458f8a7f124a0b1c73c868c9c7724a43218dcf99ae373c49e4b1f90421f7458f4dcf8b163c1262ac58b0c8524a6494845d1262335c49e8463126a123449f8c550c921e5c3cd8a7f103e1f0434586730bfe373a494c4531266117449883fb19ae24f42318c0512690c16442819d11961d6c3ae875f0ec21d8c3d18a7f143628f43bd87dd0f8a0d8c71d8925060a3814359858b12521902182ccd7127a24fc58f845308c6117462a8933126a24c424683fb06092c7e3208643163e161449c4b1f8d7624d41f2855f15122c7a71dc0b9120e335c49e8e3b127e19241638c2b0d1a315473cc6431c8716142f3893898ab114c2318c549c770d8c70b8e2f8c8213d44944e1799ae24f4358893507ca36f478786789b7b335c49e85af0b7a24dc2c58dbd0a66219432183251272114c74683709bf316143214dcf926a335c49e845308ba3154498848d09cd24a666b893d08a6118c22e8933126a24a44984c078c2e10a45f587fb090e123c3258a1d1b891fae50d8412833b22140ce893308a61904442819d180e24d449984530c86335c49e8f0f0fd624dc2a983e50b7a10a4124823f1b9e24923f5ccd7127a06744998453180e24d478786430aa615f449c83e50fd62494359893f15122c8e3248673151a2c7a3f5cc07126a067449984530c860f9405c89070afa24e40cd8cd7127a3c3c2a98847124e24b412484290b66170c3f58b230cee18643268dc50eb61d7c3a28a310e5e09c413a89fd039a04bc0278aa09b8b0c041848e730586314e0a88aa08fd709240cd8819104a20843a28a1d0e6a1f741848e73039a007c3f5814302a2010c37781131c96314a603c19d1266114c05c8907180e1aec3588925127e31ac49c8b751b8a24da603c19d173624ca0cec1bb06c602e4424842706ba067449c8c07126e385c6fc8dc50c8137e60ce893901720d8c0dd8849084e0d7460389371d1624d466b8df91279385e49b8cd7127a118c22e8935126237e61fd83649b8b1aec3588925127e02e44838cd7127a19242de82490cea28fc5a24c078afa143c5ba8e2908ba002c4374b758afa190a0cec0b9120e335c49e8847124e24b40cd856706a606744928dc51bf224fc694893516ea117449883fb180e19dc59186190c96193429f87e10fb228743a78a1b1ce62dbc20982c3064e2a841238eca980f0fec1a98819103e1e8c518879b086230b429f841301ba0cb41938c0696eb335c49e819d124a02e4483819b0ace0d4c6e28df9127e34a449a8847124e24b41f282490852170c2d98b750cee3bec40c861f1cf12dd61f283530ace186430d853f1d5e1f7c3bf8b749a53118c6944df9833a249405c8c6b120d371605c8907033a24941a985670336335c49e8ea51262123449a84631a5224fc32482c71833179c60c4d298d62190260fc32b183d31ae1638e970bce0924542419d833a3a2a605c6b314750676635819d126a1aec320419d87f60d4c2b3842719ae24f426f848d033a104c1938c0b0f5210b47778c5498d7118c49a845d12620fec66b893d0ace06746024c0b926a0d4c2b380b9120e066c4238927125a1df43c5853f0a82142c5ba4be9947a1e925bac35307ca2dd42f4804f097e1e9e3d384e6897f12fc25c8aa0833b0fec49a83530172241c4238927125a1e5c3ce87a314621df42188c2d01ba0f940ce8370956303441404a05896e38ea2f2cad9069d065630c851e8173371468a8ec3110a179446580b90c7e335c49e82fb056e032c090811f032924a62468e988bcb02e475889390c7e163c49584f5126e335c49e85bd0aa6) (ReplayFast.packedGroup 6 0x24f43248703126605fc0ce80ad1256113c31e8acb069e10e421e84b701a21a3c41988310e9e1f1413b8273155a066c3108935127213cc6618383126e0c942de856d0a3d0d3e51e8931154e24fc66b893d0c9206744238927125a0d3c25b868f1066287440d4aad829e1e821a7c703126618ac66b893d154e24fc32480b902fe02b4495844f120e10fc0688d03069e20cc49c874f0a9a063c13b4aa78e0624cc0bf819d015a24ac2278cd7127a1fa449a814f04920c1c3ae876314361f145568931091a2a9c3d083dd096e0e0c21c832507f2104a556c0b9033a03dc2278869880a3b9a3d0c48d09d11c0e056892b02fe0674381893f0f421d143ad87e9191a24d23f4c45f04d51e8605c8907033a036c0bf8cd7127a211c493892d17ca09dc0c7819b032e24e42a6854f0a1e177c49b85bd0ada092430887fb143a1cd469e8307190a051472586ee8e0702e4483819d01b605fc66b893d0c9209241a789390f4209dc0c7854d0a9e143c2ef89370b7a15b438147a18172067466b893d0c9205fc48380db069e24e43a4882d1a06145c6b7434f83360d3c64a40ad849202b2301c14f161e040436f88328bef188c21844f1880a111477340ad8af202b21a7ca6904ed046e06d8353187d02b60ce80b9120e335c49e80ad1262046c161834f08ae111449a89331afa036c77f85af0b7a3b3c49c434f8172241c08d82c7127e0674028817f19ae24f431e86b1126a053c1f28d7d182e16bc2de87c9126e13bc74a852c823702b4498819d00a205fc08d834f088a18f43588935029e21a452d434f81720674483817f00a20d8c66b893d109224cc1ae80db069e17dc0c7819b0ff624e42a6854f0a1e177c49b85bd0c21046e17d817f033a014405689310172241c49f811b033624e4278818f19ae24f432485f710661a342ef854b0a2e3a422fbc0510dbe03fa278ccd7127a24fc324819d0172241c06880db126610142228a8f087618f41a884b70d821a3c2788831084a1dfc5ed411b833a02e44838cd7127a07341a7872b0e5e034406d8a7f0ebe24cc6158a5b080a12dc60d8934815b0674028817f0172241c66b893d124e24b40568cdb126a17dc49f86490c0607341a7872b0e5a1ccc397874514fe286c385877f0ebe09c4346811b1a7a09842f58bfc8c0702e44838cd7127a19240ce8051031e066c49c86030e06177c2a7854b06a2140c287893706560dcc67f851e8e07345c34645f78822067402883630172241c0dd8cd7127a2124358863d089624cc1ae80db069e063c0cd89390bee15342a789370a06177c19585bd1cbd0d3e0e68aad04ed02b60ce80510172241c66b893d108e24b415c82c3058e0b1449f8dd90f021f243fd80ad0fd21bbc1f48e0d0c2e18541ba89350b66177c2f883530d621a9c2688932815b02e4483819d00a20b1c49f817f015a0734399870b033a014405c890701fe2e5406d814f126624d4225826b8d6218f208dc19d065a03fc1b98417069e2b1c068835107f210f449940ad8e1e249c42380b9120e06740288dd90f421e04163893f058a10441b181bb0336064c137826b127203fc38187090db639f405686c9030e354449b837306a217da056c3ff015a1054239811a82ff067405c890719ae24f44238927125a154c0bf89390b0615f4495893700a216f41248b5d05860b1445480cb12620cac65983e107d237346ecc6df0e6a073413780fe9b9b0cac3d087d51c4637646dec489154132ce30b8cb306ed35f61248051029e0f9430b87fb182f1b7c39a8dcd02012d760bf89390492335c49e857d126e16f40ce8583125601442a980b9120e249c4968b5d039a321460b875d0ebe1d8450d8acb0e0e1f7430b83e912d63a2466b893d0b7a067402880f70822388c0808483028638fa60bc19d02fe24e42c1892b00a2154c05c890704922d740e681970afa24dc64285c7108e249c4968d3d060e25ac0a288a90dde3bac36480cb12620ffc52a4b5d84921cbc517c75f060105fe05c8907033614d42a9819d109209240bf892b06be01440e6872b0e5e1d14518875f0fea05ac49f8b5d0c422dbc13a82b901a2036c4998a2f0bbe3aa449a84d1089610fa5aec19d0172241c1248553033605fc4958051039a1cac3a28a3102d624fc397875f0a7a14fc2ef8353126628bc15c8300945f0674184814f126a1ac46be417f849202e4483819b0aa6067466b893d108e249c49683630b1224dc2de850516ba061c0bf8a2f058636f43a58821182e09d470bc61d0ce903ee02580fa982f066c06980db17fa1b24025876f039a0d5460b4dbd8172241c51782c50586162449b850519ae24f42de82490336154c0ce8847124e24b436d8a1f0fba36f40e6851f0c2e192c326804b1b8b0ecc5504a2f8b1224dc2828cd7127a16f412480b9120e066c2a9819d1b8a18745b78a2f0e8e1d2c0a78acb0db61e2c3ee8935039a14fc77a86169b8b335c49e8589126e16f412480b9120e066c2a9819d125224fc6de87610e9620841838a5b04ee19cc0a1893501b6120c63f89329b7b162449b850519ae24f42de82490172241c0cd8553033a1b6c50f878b0fba073429f86171dea2d6c49a4929992a179c68b419d8172241c66b893d033a24ac49488cb1c2e24946e2893f0c920b1c6de85530b12160c49b8939049232542f385bd1a2d39e62c18baa9b8b))))) (q (q (q (ReplayFast.packedGroup 6 0x8bc5a2875d143628f433b83c108da1b3c3db83650172241c0ce8cd7127a09dc13880db01ae188c49984c7180a32320eec0b9120e057466b893d0c920ce402180ad1196067433a88190e8a0d3c11781dd031e37a449282c7148a03e413b434f99ae24f4247815d0c9219d441087dd103e1e6c4128a1d103229fc19c80ad119602e44838b45124a1aec49a834f1262382424689330a8e37dc495836d06de10a2247c0ad1196057466b893d0c9202e4483848f124a0b1c2dd8a7f0d1a390c31f45bb82ba02e4483848f124a0ce402180ad11961d6c40c8b450bca3b4a247c15d0672010c05688cb091e16ec40c81df0bcb335c49e8649015a232c6e786748b7702b44658eb11272335c49e815d0c920ce451885bb0aa6162c6e7858f1c8624dc4958bdd06d238722ddc15d091e134e05688cb0672010c0ef448f815a232c758893919ae24f41178a890bce29b42a9863e86cb063c0ed415d927e02b4465815d124a1acc1b28eef0c7e3ac42a9858b1b9e163c49c89371256123c4988b4d06561792247c0b9120e1acc0ce8cd7127a2aa422b8933126a036c1a983e517d6185c30d8d830fe10d9649f815d124a1acc24789331cca0d92247c0ad119624fc49286b30c7e3ac449c80b9120e163c4958553045e0ce4021819d066e063c0eb415d963e0572135c2c504d6121c247449f8c9616ec33a426b8cee19e4326885082bb335c49e849f0eba057449a826b14aa24c2135c15d126a06740a7849f0ebe1c1c05c890704d61114528893284d7057449a8643015a232c05c890719ae24f44238927125a154c6e7858f180e0f94495415d893e1d843ee875d15960ce405688cb02ba24c422b826b0aa616142c58dcf0b1e24e449b892b0a0a185c1b6851e893f067467a89350d621c0c0aece6502ba24ca19cc4d3093e24cc19c8ae712610ce624f893309a6399419c893e893f02e4483819d01b637a44928a211822050c07f84d31bd2249451080b9120e1c2438387dd0ebe0c0415c82c7127e127c0ae8930893f1ac405688cb125e115c31e85531b9e127a269cde9124a28840ce80b9120e24d40a783090ebe1c1c269893301b60402269ccd7127a37a44928935033a053c05688cb144202e44838927125a109c62e8931088a329c2c284d2994f24b44938cd7127a02e4483819d144237a44928935084e3174646c93118ef11143214c5d829e0c243b187c50ebe1c1c3ae8a3d091a1e846d584ef1c8a19dc1db86490c96193436787b709950d9649a80ad1196067407b80b91092206c498863f0a8e0d94495434f909202e40ce80f7015a232c35d881b126624d466b893d0c920d3c71a89390bbe390c77b892b06ba0f942a48edf0c2d305e013806a97b715544944bb599ae24f4358893f16bb16f459a4b4d815a232c2a985851b9e163c49c8baf12550d9605688cb19ae24f42c58365126d2b9e05688cb0a8e24ac66b893d08962fbc3218c550d62154c2c28dcf126e24fc6958938954f1f4459a4a55947a286c2468ae71809288658f8d1482bb02b446586b10c7e162c6e7815d126d0ce622b80ad1196335c49e84050c8616146e7833910322cd22f6c5ed154127fe05688cb18aa190432189370d66332449f481b888a206a4b7c24d10a3170c428481b9dee190c2c2835f09e11ea63da84c88e073a3c4984609832e064c51040f3827e03ca279c32b14a90d3e66b893d0d762d32056c0ad1a290cde06d8353066e10c4311861f04ea395429f43378f5a1ea43a7878b04ea188429f417f89a210e421f8629081a03cc09e86a4815b3a24423892d0172241c1a782c50586182436a8775124e335c49e819d02fe02b449582c7127e1fa449a814f0dde13cc19b848d0e06036c13a819b06ae30fc74d8c4e8e07211c49680b9120e0d3c16282c30c121b543ba892719ae24f40ce817f015a24ac163893f0fd224d40a7848d12660d54227863d10361c0c0218045174e329c4b780d104de28c436d89390ac2358240dc7bb0e0a1c1c50d87c1155a1d9e68e84ca8e07040c0ce46db86b61a62304c19d017205fc056892b120e0d3c163893f0fd224d40a78cd7127a091c0258e0d0f921b7c60b81010ac2034406d89391266113c1ad8699193d0cde0ce80b902fe02b44958907069e0b1c49f87e9126a0b141618cd7127a211c493892d0e9a1f14706814f091a1d343e284ef155a1d2c36d8747147a286c37786d50ece09241f18e470b7a16cc304876b066e11d420944f38c46392c0228bb518090d3e7438931069e0d44056892b02fe067405c890704921c0c49f87e9126a296c279875b089e1e8c49983fb13fd1c0e7438931069e0d44056892b033a02e44838cd7127a211c493892d0c921c0c553893906b6206c4994aa7992a29f40b5481b8c92036c61f82770f5a1e945308197143a28f44168d3d1b3e1a3461585e318b91c0e66b893d0c923a1c498834f015a24ac0ce8847124e24b43a387450e9228f43ad882d1b3e34f43468c2b192a178c2f5893918ba31da279c249033a296c3ae8a1b1d0e24c466b893d1c263a1c498819d19ae24f40a7848d14b61d743b18a1b1cae313c499434f815a24ac0bf819d01ee02e43818933089e2a9c49f84f309e20d3a279c0b9120e335c49e86490e8e20ac3468c2b0bbe12dc21c843f0c5603442a48277033624e21a7c9310172241c553893f19ae) (ReplayFast.packedGroup 6 0x253e4ac86b1129d3b2e1e986ef0d92092400f4ec385a209c275fca7718753aee75588089847179c6114acf86562b3a505c48d14150536246841a81f7053407d4eab943628f46e44ea5819624526e0c9e1058e246a694c79f1b821d6a5b0cb931a52030405e80b51b122d8414b83a903623a8e28b8225827a09f40bd822505f10ea66ac83ab075219b25b0c7f90362145c13e8b6102f51c5e38b81529d4312dc63c44f389e6277a74fc299118521762b9885c9d3b2f0c0e64d2f831e34ba74dc6690b4e0a4a295c62b0a55057e040815e9ad3351c6b44dbf862e36fa715c24b1c552b3e0c28ace9ca30c5c7284e358cce198c3328b7e98b712343248677103229fc71a87a307f612f4216881f0f36104c41187c518b62c3c10d8b31025e0f4c01a84e909ce026c36887710bce0d5a662c4bd198939861268ea09a6f351c69b4607879a181a718cd991c611ebe1e887ae82bf01040af4aa3990e2a8a6b4c3d11ad136fe1e88dbe991715e46454e2b8af238aa567c579159d38fe18a8e3e9cb70f4c75148ef879a23ba25fc3d1097d182601b86089c9f00d47274caf87a232ba728c3d11cb524ae007892a8b770c542dd4dd3863239426c3c55f1cc132a64598dd2822f06ec08b4c398aee32a256acd8915a900a661c8028967f114459f4be780222f9a5efc55517bd0c162bf8304975f15645d74d2b8b1a34aa68dc50f1a35250e01c89428df3032c37c4d67817a359a429c51510a52dfe4978b7e92e726b44b9478580821e121b0c04106c10d7e020835e9277025449d46d387fa0ffc36987750f1a0d546c34b518ac209240e3462597ca1d3c31247eb80ba2d440ef821f03711de63f5877890c321840804a178336159c19b460d931a34944e346078c1a181a0afc5f906be0fcc27f84f702be285a74cc4bd1cc53a5e04d80990c253a563d18a311d7e10c273bc1ad1ced21ce4d688730b1a3a1c37ac2590de90b86170827c9cb712f425d8e5a9873163461c4e918b1a14aa73bc5811ced3a36281861f149214ba745c1f704152a766c48a9c9d13143c2a48cd90b4a21921aec04106b93a1e6248c69011539ee04f806b03b50ba60d582e904f934962af85e70f9933a610485a50bb9009e00580271a4a00bc0ef852f043e143c0dc4b09961233a2737c5170352152a72fc32b174132c62ac8cb097cf004c5f34c17813e305a723c3e702a213ba721cca112ad38fe194832f143138de25e8b0f0c3610b260bcc1703b504f6140813d04f9389e5f48674994f22f40638ca69c4703343fc4df78cce0bb4351485790ae22c405b80c717ce1f1a681c2991a05168e2f081e70b4537a605b80c70f71379632d86a50d4208b42fc83a3075a169434182b3095d3786207862c9bb304fc6754dd78f561f4a6e7c14f07ca39ba6e6c5df1d5536ae05d80cd10291f5e3eb860e9887286c51e8c429a07340c33a4d89807a00fc1404d83819622f26bec0b10149096e0ec809f04b535be0d582f304f935862de8e3715213546057827e9a7b375c2184d2b80be0d141c34d27835a0a0207ac5c5166902c605880f497b7179c2de855517b6184415c87f104fa28c40c789369a2f0b242f7868c9583117c5604bdb8c9216f45ed4d038c9e025267fc5551985332633d88c2998716f45364cb38bbe184a52cc29b012a325c1608a58994f1fdc05b88bc986330c40524c8d9a4e19e262ec8c310ee02dc0638be7102d1f6e1fd84bd0fb6179c0c78a6497bb252c12188f6976b254c12188fe969b254412188fc954f16f45538a908fb7179c49b87df0fb60344416827f05722cf25a0c35b07112cde21280bb06392c7e4a782a51175200e40180b711552b9e606880095c71aac31f4a918b7a2a2628285550a4129463218a510c7d24ae624892a94a3117c360492b9256022a515c3db07b21a82510c94b13ff032c45547df897a179c49b87df0fb61eac4168e9d085d24de28285550a7924ae076827e924b032c45348b58b1e019c0ef46f580ca077a303c8ef0c0e1bd207ac13901e921460d882808bf7009c089409f83b2027c0ed443784fa08b434d8281016610dc5a085fa886f145413e869b0bf5043e2c286431d6206b4626828104fa21440878437050a1a6c533410f835a0a0401e85850c862a740878af890a306b45154849916a2cda40dca9109cd1f361a984bd1d3e186430f8cd28e1318d41638de08e0718d44048a1b180a186c50346c58cca3622269c62109a618da31ec3e509cd179612c82531892022c141c0e9050516ee36287690669134e3e68520891f03a4089436f812a18e449d434f8e4a1b4219cc095127615dc19c81ad11950ce604a893b0aea15a46f243058a1e2dc47138c7c832b065433a41dd812e024c276419d8aca18ca0aec46108aa07ba05cc807171902b65388540812b335c49e815d0c921a1405688cb0172241c24780950aa616142c58dcf0b1e18ec49c89371256067449286c1058e0c145da419d815a232c0ce80f70172335c49e88490d7624d44ff83e512662c8c40d848d1261025619c8043015a232c66b893d03ba025449285c515c623a204ac1dd19ae24f40ae86490672067405c8907108e249c49682c7069e1d6c40c8b45012a0c0c33b8e89028a0f042448ea0869f057405c8907058e077466b893d0c920ce402180ad1196249c496874514fe30ac346859909a6)) (q (ReplayFast.packedGroup 6 0x244a4b7c9ad074a18dc4098a1d1292090c14b88f492932d141808f151369235601688d487ab08d44898637101228f44098a1d100e1d444af88590796193c12f82bb024628341ea867689fb1d4450e8a3d05160c04091867708e639821d2c3d707b6154c2ae8a08832b16f411a891312be21641e585691852201c40988090e8a28745658a3d04e60c0418181950cf20494126823907762a8211ac3db07b20e9c1d2839d09fa2dfc63c82fb0cde08d42a98949135215742af89ad14a226124a4c02d11aa06b46264235874e0e941ce84fd16fe0a5c47a85c51e3a25244d48235141a26b24a4c3a7074a0e7427e8b7f052e23d42e2824307b60f6463c8ef313691ee62f3866d848626c227ec28709fa269401688d5074a0e9c1ce866d034e37a4424466d81120e9c14080af1b1e0abc06381f518e21ee227ecf1d0b7a19d440f87cf103229fc01688d509fa26a42aa850510b6147c4da8a0d135a19b44cc832b130a163c2a387e9133a30344d0466d805a23541eb83d91cd2031405d80cd17ce1ee227ecf1d046a2d4c4d644f986a610b21eac28b060211cc4b74235805a23540d68585189901a62e18678805b0f5447a82351292092403489ad005a244c61d8813143a0e941d3839d06020aec51943d5846a25241248f1100d226b401689131876203c3ee8809147a204c50e857712be21641e585c5060219e430b83091d2619d416182c5076a026c3268aa084bb031c42442359e2201a44d68c3b101228f414a82a3125e23d40aec64f1de100b679183a51e323c4433783a7046a0a1c33680830376022417d825d0492189c78e8f0f00d226b42bb83d507b20f6c61d8a0d102620242d785bd0b8a287451e89a511ea0c0418486770a5a14c415c814309061a9c36184f902ba165479281b10f7207dc016820a846b092417d8f191e223c7403489ad0cde15dc4af885907960f541ec839d1c6a26d435f8c3b141a204c40485c30b66287451e8301061208d433b82cb0286120c27e89a1090e314a78ccf19129209247888f1d00d226b42bb83d907b630ec50688130b8a287447a830105720a5c49782c10d5226d278ccf111e3a01a44d68577054623d42e28a0c9e1f0e941d3839d1a0d3c3612483009de3171433a4d8f873a0e941d388488db31b644164c4f905a29dc55e4c07897a2cc254fc483189d22463288653076e2a7a3e4c34f0349072612485771b1e18e2034c3a5074e0e7478783a5074e0e747868068836b032c15b4069925e06d44d48f19129209243e4806913421ac466689b480d3193c0e489a5036a26a42b08f19129206ec79088f51c360f944c28589175601a44488e0b133107260da89a90ac23c644a48249074a0e9c1ce85051de226d40e4892f0c9e38e478f41c987b20f6c63c82971226393447a41b5874a0e9c1ce8f1f074a0e9c1ce8f0f1e2e26940c285c10ada3c644a4824907ae0f6c0da89131e3a19d471c8e1b104a207c28187350f9e15442a48525031e160c0e4836d130906d678b89a50ada3c644a482490f9206ec4af8859079609a40da8f0b0b0626d44c286b113420f946034f07934a16f41d283a7073a3c2c4da8f150d620c044d0875d147a3c1c33c4d07816e2122645c5e70ac208fc4d8c5c514d91f261d283a7073a21243208f3913421f244ce8f19129209244d88913145612f41638c8b1122296c3ad87450f463ae2645cf1912920b1c3e4899d097a09244af88590796119422e8985133215e41f28d251dd20fec70a8cc51352178c3a4877b14c23c5c4fd89a506560ddc40d8d4d009e341a4d8c0bd0c7e3ce44d08f1912920f641ed88911916116479a85830b1226d44d28c791bca24bc6fe89b099173ce44d087c9019611a23e4cf19129209241ec83db0c82113c2298985112215e40288cdb029e0ae464586a7136a0b1c34489130f923b7279cc11f07aa0f6409084fc9e6f0a5449d4f35889e11642c1899d133226a43ed858913491f2667b87c8964f0cac2de8413164e19ca799c1431a6139b673686149e2f15f478b4a2b936a022404383d907b61a9c515866705ed3cc606884329e1f3c3c4d84f1587b20e741ed8f149e5f03941404f2d9922154278fcf1f11e93cae2e58a0c9e53054436a4f27833609da792c3d707b6189c2a84ec384be3b0a791c9491e330e941d3839d1e3128ce14b8b7e941312d44d4438395962eba0dac3d701120f6c2a48c4d0a2e06d21a1c50506a628cc5d7406987ae020c1ea8459070628241a180689e430e941d3839d1e3f0abc4244f1d874a0e9c1ec839d07b6193c3248b7f18f226d278dc24115413c6615288489e233c444d84f1787ae0f6c25a4f1585720aec71a86a89e27053c5134bcb8aae2f2a788c39d074a0e9c787c2b310913c3614c88489e172d1451f8b349e0f12347834f0984c6034c13a4f079332032c4244a838a262a0a58ac56b07ca2c52306c9db0c1a2742782cc771ba20d72174c13d05d2022a780c45f08960d7277fc48d1c893bf62c18c7c9df704bc07e4c2398462a22755c48d1d552ede02881cd176e03fa0f8c1f10a2e06c40bd4ef9836209f2691cd231a013bd6364879107d93bc62f38cc29ddb27742de89e89713176c5c44eeb9da615ac46e4edf8baa3b7a770c8db11a2236447188c911be21fc25e835301b63be276fc5db002d3b4e2b6857913193b3e229846506b9) (ReplayFast.packedGroup 6 0x359646c82b11ac93a0e160865506be16e445c8b0f10621eac71ace83116d257e3d18f3112bd2cf62f38a3114fe24dc72e8b3c9c2722fc69288b09acb26dc4e38989159e23e2648c7db1179301e1248ccc8b7303ac2dc4a2991f23494478415b82b63ad2428c0eb0b72214405a82eb81820c7a0adcc4902b605a405a80bd0182031445f82eb0c6a201c3d18c0701a2214471a42eb81d616e4428831e835f091c0a88aec82b73ad478b80c502d2056c0d782eb137e24ec4f482c1091a316c62c89cb1032207c0758a7f0f3630ac25b8e1308750bae05e8c90835f056c62480bd0562228c2b28633102628744548d651149056e624829b02d2056c78780bd183a22e20adc53501d616e46c4828104fe2df41af81af05720bac04580630226050c0ad88a30aca28a26b1c09d09d92f4e25d8d62819328c406442f98b162f7c4e8416997a602d405e80c102122b7c3fc4137826e05a417c4f39992e0d4c41887ab1bd1006606080189e6b0c0c180809904621c5a4afca7f12bd3c9605e88be9e4702d406088009e430a6c454495f8f4628c4216861b0c3e1a3c4af853e9e3f2cc478ccc450c691a1e30c86870a792f4e5dc8bd31e2f02f44554bd397a63ad605e88ba97a72c845e98eb508ba3c4478c8f171e3b02f460e4f1988ca18bc05e829b12763c5c64b88310f563a0e7418de89e2f02f422988b89e2b03144df4f11817a22da75aceb51e1f02f45a34eb59d6a31246dd8f07817a230a76fc0bd11713ad605e88c1017a18d44038a7f1d6a109c14d8c689d6b02f445c863510262874075827f1d470ae46bbcd7706013a26460845d116d0c6618b831912d212f42164e8781261c5a741c8bf1cf70d4c45840638076018a736c2490aee33123c2c323045a1e12603c8b7180e22e271bc23b0611324664888b699f70a5c67d83009c6b02d406087f89c3f03445984b9d835a2e745874de9897a3b5265bc3cf196d367653f87a3062e38dc4b44d8f806a00e461f8862958720443e2880714fe1e8c25e8b0f1c6e2b0c27386510ca60d5c1d98e58992336ec4614c699172325c4544c53865a104a626c14909d1312605e88c0988f02d4060880c9867032c4df4c1d98b6230a5e9c0bd17a52bc625e8af114c62cc25e9c0b50182042414081b10ff12f1e1fd882b1062286c3d58bd2967f15f4744412b8256387a577c1ad1d452b4628b8ad09343004c4d04711817603346ac403f88a200fa26cc02f0a5d06ce3318665002d016e2418710807f03ac1ad8b3f15de15fc5b88b5510a6102c01f81b303621364190808b00b609723e4c0370f912dfe4a1837495f703a457d45e5835a179236dc34b0a61055e0b0815701150e9633284d70d41039e2c0845106b6019c5b886db071206a407383a49683176c2ea897296470b0c11c8300960f097468380170fed2bde32d8e8295ab095c0eb4ad183621532541c08b093a31a2533cd89093a0fc2528c1a703b505a6040816894670ae42ef84b70d4d28ae6c4849d04fa09fc0d980e90115018e031808a851f0a3c33a4a1f84923aa2504c5850b1e0d7a4dac2c112751e162a887850a9526c6224858706b632442a645158be614542a849ad8cc621121bfc50f0c590d36208834d06fd26a62208ec9068f0d2c1a385d7875e341c00b831c895312a42eb8af6934b144c31649a183622a724cec03d008210f20afc15f011526664ca858f11c926164e88baf13a524ae241892a929f253c35d86b313b125be068895f831e0ae413d494992922f1c4f649498d561ac44eb492f93861aac4e0492b8b5e2bda489c24319e903ce079843885d313bc23684ca800f001c17448f5800e2b4246ac0071dbd179600385e490b3001c495460b800e3a1a2dcc007183912b600385b8802f001c00b44ab800e312224ec007188d0fc60038b0687b7001c56a438d800e299a045c00701150cfe02f833f1681016e02d833f07e20e32014c58100510f6607e8c331db90f5e017842487ab287c28f40298a1e00a473d43cb8b0a160c46843a78ada14821d2c34506390e764f489d7089627321bfc9c1118612ac24e800c869b12b424d84a910910bde2c28a94846b12f475a4195975e2b34307418b8d6e2fba003c0071e210446736830681571adc320408985760c02043c7251a01020e04b8614805b05441268308800f001c791402787ca157c2468b22800f08d44898083135a00b432482fb1456001c47a8243004e3c1a016c00711ea090c11a8913004e26942de8675104a28744a4400791aa020c4d682351226009c4d285bd05f60f5c044808707b20f6c14b892f05ee193c33a88190e8a001c4d482850b0a063c2a486270d523b0c4da4007846a244c14b892f0576193c12f8027134a16f433a88190ea20a24145881f0f9e07e4016895f10b214142aa8a910a3e1ff401281710156001c38f818a810708d44898027134a16f44af8859079615a46148a0d10262024407861d0c32192c3268a1d159628f43ee851f032a19e41dd82c3058a39845508d9d061101ae3058300804f0bec33788d50112021c04183d907b60e942c58235004e190c1d3829705ee0d340ed811100d629441bf86a90c4e14ba1a6c8d50b16190c0138f1701120e740dc8179150614bc104842303be0dfc1a643a79e2e23542c58089074e0e742ee825b150606e21d2c9ad074a0f54497896f046a))) (q (q (ReplayFast.packedGroup 6 0x1de62e08243162a2cea384c1a90a991b5e0038cde826f04dc75a468784c6182209bc0c5026d18f61a2853285d7179c1754137826e3c5a2dcc56b06561de41b84137826e2c82223c6910d1e194c72d416b87f60ffc0704137826e111c42880bd116e05ac60984bd11720b1c2dc88bf16ea32ec36b88bc8b7318f4343861d16dd05ae05e88b710a204dc223816a852328f462c416b915a22cc41c82c7052222e41fd816b117e2dd432188bd0492154c2c18cc511621d2453089fb0b710a4645688b31072109c124816b117e32ec14888b08d0f179c2b08c950c7a29f4501463d8e9220b43a5878b033615843438c948b730b1c44583e506563ba46a681511036121472d445b86ba16e20b5c2c70bce1a44419882f0e9e1e2c0b54291858e15e444583e51dd205240a88e150bce178c4a186d507ca334431e87bd0f8229fc3bd868f06e20c9c76341d5833615942a08a4f06a23b020e0c19b165d04de78b844701ee214416380bd1182228c41c88ad116e18d44038809102229fc51e87c50382230c324848d107630ac34688b9026e12dc25d84c1117e07543be41c1817a22dc45188c110a2070445c84bd052107062238851017a228c45b88c10c6a201c16380f7084e04dc45f81c1117a116c25b81d50daf22c456784e18562229222dc8c10e12195479041c1817a03dc42888a3118222dc2138137117e18d44098a1d100e1d141638d45116215ec27084c103823b0c22d44e1918218d44098a1d058e1c2432a845b99f622a2148c2c70c6a201c3a2879d1b3a29fc3478b2b0d22186c328827107a6065c36b845b19a1061e0c3829083ab29fc3a284e080ab007c02a41c190221dfc4048a1b102628740cb81c11b320752270c35b16aa03444c241d587a220443bf8813143a065c0c981d50383138c2708307048e07045bf41d5900e1d143ce88110f8a202450d8e4703aa1bbc1398e4b0c46314a4f9c21904e104de09b819c930b09dc139818f0c3a2cac34684b70bbe3cb2428c0070fb302f445345ef812e13ba22dc7d91495111e05e88bb017a22ac2f7845b088e104405e800710a1222e1248ead1db921464538e89114620e445988ad117222c41638b2914ee39b22f7c0bd0bde22ea3ffc57f0f0b143c58045ef817a22ac05e88a3017a001c3c2862f08a611943ff88a71d12230c45c88b1058e17ba3ffcecf08ca114c31788a71d1222e445882c7097a392445f85b9117a2b3c6ae47d982923ca23c2c0bd000e1e14460863510221f144048a3d100e29fc4538839115a22dc46182c70c92123462d8c2b0d1a22e425d84c108a21df64588e470ef91e1605e88c1017a1e123cec035006e09da3c2c635102628743c282c71aed1e1600388a68b7315f42dc41d590221f140ea477d8c92367c72d41d59c8e25d437786d103aa1bfc00080e08137026c38b45ef897a12345e3883a87ab1e7430c83d48b73143c714800b1115148e04c8d6286fb177c0c7854e85f3109c31a88070f4629fc6ce8de9161e0f3c1ab86510ca62b0c3b7848b0ed50a46199852283ab202450d8d99194a1b220cac6550e1104de2b282c7026d05a616382c1120d04de4098735100e29fc518874503362dbc7938a03140214fc1318b2b006a0f4c2f783170982038437e87011c961bcc123801e8077090c5764007977205a409b80c5000e39c462a8df90c860d7c32085b90d82183415880bd0076274c4dc898b138a23ec17c85c10fb22b2c4c2403b8aa628a41be89c9136e262400cc5e707ca17040ca40079e2e04dc0b480190076017403080c503aa21440d683f1050204f400380e501162bbc3c241d5816a05a409b801900ce0d7c2dc804303aa0a444ea89d31372262c4e289d10aae0d4c195863106e60e2e3be880e8523019c030805d00760a441c589e3182a20340d38006871712f43ff89bd0716261a3ffc3f1057227cc3ff81a715be001c0688af1127127ce25e838b14710a4602e8801020e2b7a0eac06700ba00ec083822505020c8c0ea886e803304dc0b480c500320a442c38af88523294442880c5052227544dc898b138a2744614880914362e7a148c1ad10a20d741c68553050203446248edf14e22f3a00cc01902d204dc05a8d8905220d8405089f313a227544e9855d0bce18c4403880f146229fc3ee893710b6063c49a81d7000e08bc12b86110b8223ea4f9cedf1e4a12f44f987db137e2af459e880693e727744dd89f307f6179c55e8a65100e063c175ca3114fe14f430c8d20852303ac2dc8adf05d500661af8169026e02d42dc829113aa274c4dc898b138a158c1a98631100e1e8c61f80d115be0062148c169026e0d7c2dc80b50522183476f8f251a4a1f6c4c3429181822b6c112c1a71716144c112829102f52b6e40087c71a4a1ffa4afcb3112bd0e2e2b18353071529c625e87a314fe10bc30d8b9c94a3160457c495f88660d4c4c343db94e218c21c5c95f0c610286033858d14a20e2c1c4834515b6039408980a107b5257e4af8806982b26444df8f39127528a651488fe826f04dc75a415b982a150209bc15b02d2190409b86c09923141471c4137817a0314455815b02d202f4321829b1aca160c2c4813711720df645b8c91117d04de32180eb0b7209fc1be8137022535960ad8169053602541608655017a3a0c5ba88511aca2c3c4158a1b017a22dc45e8b9f1161) (ReplayFast.packedGroup 6 0x112c7808285086e2a72611c5851bf23c041c64bff891219da26ec5e70abe13725cec5e719fd2b6e2de8bae94d3171477944dd86a630fc742854088eb06142e08c2288370b1c3ec42258a0a156c67e40e3852e0a64452400781c613740718007044a2462193c23115b5001e071868505f6001c44b832711760a6449a864912da267c12f841b0eb61d743a28751147a2c9429b828b0cee19d406984730922166a20dc0e30d0a0bec0038897064e22ec14c893504be192453488fb10ce267c1808d430462090436a87bb08361d1c4158be51856131c23a8b2d89122fca20dc6490ea628f459681fb0ce90896071841b11b61a1417d8a6911f62e743ae8a3d15d627441128da2973b038c1938a6913de23ea20dc0e3083629a447d823b173a36444ea4b9d81c62e7426ec4dd13ad2e76071841b14d223ec11d88bb16ef0c043ae8a3d155f17146814a7182961bba534c2af1175167e644875b09371d1453f8ec31a5e1a3220dc0e3064f0b0449a8117853222ea071c0e30836045c6a88bff064e2e7216acaaf1db9045e071841b14e2025408b82fb0d0a001c6a682d50822126a16ac65512f626bc4718b77124229a412f82d5139a151c4c9879f1a921d6c24287450ea229fc5928b2d05161a34069859e96ef230c05b8cc90f3e2b7c3af80d116ab1c1c5d3411794e2045c6a8449b8566059c24d41178836038c17d8685000e10443cf8b7716aa120c08b811f02cd354607182fb0d0a001c6a6ccbd113d29c607183268837038c34282fb000e106c5384c4d8f8a355a538c2c705820ae45388885127a2e761598b9c94e30a6c626889e8e2b18d440986df174d106e1608095064f0a6c74f40e3864e19240714327864e19bc17d8685000e1c52193c649064e038e0718a40864f1234337868505f6001c41a888918b6316444a881919c229fc4468c69012a0b04615848d18b2206453f8649058212ec41187c51c8e207c3cd841b064e29c26a4c2c10f3e1d8c3e28e4716a933ee1578902998b0b04148ce9f1279038e2468649029e0a4427780e3013a3312071caad097a12340a78d5705960b1c3248677104a207c36f879b1abe32940714ce1889e304a668c2b91b8235443fb4291891a0a443df4cc58cee28fc67a4a69897a3a6463d8a6394c62caa16ac53714d20b52634c29910f9314e20680ef087531364f489210c6a204c36f8ce104fd305614e88c28cf702dc33d4bff9e2627a25e9cb7f11952f1e4608901053a24ea5d2c29d12051c5644f8dbb11390e8630e861b14ca09c46a583a10d211c4e34786818c3619443298d4917fd17be0a587ae89370acc41c88ad1166357414d8095058219540a783030eb61d8c3a2875114fe1f1416a8c690d1a2f4c24d88a704be2c9476180d3165a0a2c10c81e702321c4c38a86f319a217ba24dc29b012a0b04181875f0e0e35741598681021e126c45f468185360acc33788a31a62040c3408051174a19025cec14f118236344544b558ec61f140a78b5496ef053c656824716ed2dfe451829d118d17be3af87630e0e1f142f7810296ab13bc5e9875b0eba1d7c53f8a1b0e0e357c20d8bff092a0c5453846ff9c9635fa00ec01d0dcd038e68086ff01c62e9a59ec61b1a952a5e54b8302965f0b0458ac29b01292be63ae830095e30a6c442481b8dca1e5217cc58b05f1167e08c859f103529c63468a710d1d2b6e24f8f1a959f01140814ac387fa0ffc08c448b89160f8c2774a7d835a096a538c4c11cb5299630d86511ad1001e0038bb894c302d406087e48e13161428b870894b3066c5a84609809e18224c2c76f06ad21462e58a4488cf002c23347eb8bce28c453f8ee489bb0acc45d449b84863332233c58b0fd5001e0038eb48743086476341959c2622e20b5ca271181001e0038411168e02fc0034019832a151c7348a8f18aa04fc26e83a10936394c76440079e220064428800712ae316c233894c800f214400c80f7000e05ac2338f1d1399206e38a8cd0800f001c4908c5b122e119e2298c1282d7123462c88230f8a206c40f879b058e206453f8825143a1d143ce846702d6188c60248518032001c78b8c490fb20b1c07b8635100e204c40488110e8a29fc50e8a1b0f8a1e747838c05091a188c42846d7817a229200cc0191a21065650486428033006465041378b8224a200cc6d7058e04dc0ca89851bf2006415988b9117e0a6c6ae82431a4a025452c88b115e2050c0338ecc803304dc0ca89851bf2151c3218c550aa60acc45888bf117a00646ae498588a6119476782b30536357445888b918d220c441787ab0fba38d459f8975917a22be2b585c107ca22ba4a1c8b10a8e22e2288c0c109c702f43fc41959a22065465042f98a22174c296419585f21b5c15988c1026e0ac415982c7144e138c0a180d10226019c0ca4851858e119c40d816b84e205ac139481b89823132233c151060e114604e84ee85f3344465082b10dae1144233836318923b7c31a880714fe1e8c3a282c7097a0be46f48691165614e413844518dae11446248195858e03dc05e819509c718d44038745164a3c820cac29b144e22a440d84e30329206e1638635100e29fc3a2879d10221f144048a1b12ea206c0b582710c46105240dc8110f8a204c50e81511c8e0c1c12088f082d71df420a861b02d61a3438082190de51df61e983d10d21)) (q (ReplayFast.packedGroup 6 0x1f746b1870d16c52d8617d829716c2277c47e8b4d01ea171478588251236287418082b91716329a5b0cb6115663a7c14b86850c9216f46ff898f184623c448782431e152d8614b8299118615542f3866d11490f2e0c98007079602540c980071a322d8444c89db08c637e25b0cd190326001c6a482c10caa001c26f889f106a223c5b08c849a33064c0038cff1566346267fccff1131346642d882b147a19546428a390caa216c4158a3d190a2b2c5d785bd1e0d3216386889e87970f2c559c45f1ce10f2e14b83cb156602f46fc88bf190a264c4c688f104862e72642c8c3117a35944524b7b93ca3c2c48e43838abe0e0a559c685113e223444c88810b7a090c6b28f0b1136308c44143cb88c6227c4468d771131064e1e58b7b0796001c0c9845f0155064e00383cb03261a1435b8ab305660a6c04a8509980e22fa1f4cbe51171064e1f48249131a21544ad8ed31a46001c1e584df0a12243c1638b450eb61d7c3a2875114fe1cbc6428d19012a195412f85371d862c943478be50516064c06984771a7d346615088b08a1309244c6885512b6260c7698d23000e0f2c35b862f0c7e164c5f785351aae2cbc1fd8d7b06020114025875b0eba1e8c53f829b012a195416985090d1e393c2628cb7187d0fa67698d23079637ec1e583e9056622f21f4c32b058e014412483011c1e1d743af8ba30ef60ddc1b9831707d234626fdccdf1da62cbc6e0c0511af709246e04d239a460f2c00386b71725348e65e83ca9567348c559445b88b6112c5594cd399ee1e02625c99b07f60f3c1e983d119a51d2631287490a0620b462585489a0b0abc4734bb7917e0a7447f4a85991233e43af4981816e3842365c2af11711a26500853e825304a438b4437828a35ea1c9c5c707250f2e1e58685000e10dc4718689176e38d4490824906021d7c3bd86cb13be15f42878981139a35144c98b3f0af201441a88dfb06e52606180875b0f461d1406d8be5187e341454246cb84920c043af872f0eb629fc3a8874512f621d42b68c851302025432a825f0a6e3b0c592828b0d1e064c06986ca9303230c4c085c1174919ee33d88c287d30924180875f0e5e15b4642877b0eb61d14028832b06ee17fc1f48a851afd26064618981174934662b6875d15961d6c3a2832b07d2147c3108d7e9303061468c8bb3130134662b687610fba1d7c397875d159609240c28d630b82177c68c4e35849234bc69689931da638560288dc1945e33e6383872f19f12ede124868505720b1c490827f04fa34bc69680d1031e264c7698bb68d130f2c344889e999f2194667854a8d133c1c1e5c43707961a226afc60106011a26344800699a30a24508c17303451a2632486851a5e34b46f443cb8c9210dc12483cb079a0f4c69a88dd105e154c2b687dd1346184c2878a10879710dc1e5868897db209440f88210e6a1e6c3ee81cd0836185a18ac3150636147a344c24906021d7451e80f5166a16bc2de8865092b23f420cc2af11790f2e1e58495086d0ffe2b68825103e208439a879b0f9e1f7464281cd1ae2185c02580150dde124419886c907fe106224ac2c70a6a001c26f849519a2246c2be8ed9058e001c26f8535092a246c287884305960b2412486490d0a19d440c8825103e208450e879b0fba36c436a8bed0f2a15e44878d450d12245a668c00709be14d424a86851a5e3342344c3fb1c661a243098d4b07d934be5ba8d239e022cfa5f6c6490cea207c3cd88250e6a29b45f585df08362fb42a544958b7a1252668c2b9117a09f40d880c719a1125612486490cea209450e8db1103e1f3c3cd873505960b24163856d1ae22fac20d81cd006e348a20dc033092a00521e5c43708360f2c43f4b618c9220644128a7f143a1a346158301060617ac094824d0e2d0f2e003862f0796357c697884111923c2c1218dba883710dc20d8b6104920c043ae8a3d166a16bc2de886519fd2d8612483010eba28f459a85af0b7a219444c47d98fb2220a20dc2c716c2106c4414b61858210dc003809505f60a645b0887c990f01440e644c78f76131a635c3ed0c252a1e3248d9f058e2d1459183030cee3a4c12681451b790ff624483fd17e5005602580510029237669a8a87190d056e01c8033006e056c0e6443791ba10dc47189e518d6248221bc8dd0c9210dc46488df058e32544158a3d01ea36ea51fc2af118d10de46e8249086e247449b88ff0b8a3c2a49bc2af117d10de63585610bce19b421b88e691bb28fc47188df0bce19240038dc10cea20645188a7f10b6325404a82b904fa063c49b88dd1c320a5c46888c70abe19b251fce1513ca22fc14c82af012a23fc1608c89147e03d270ac249199a025470a8e9e88eb158423a4e158bce158433680e2810f021c0d04ccb8492332a21bcc07086d384e0d387389c030a644604dff8ad6380a26ec27d01a2063c26e4de991a223744208eeb1c0137062e28dbb918e367615788a29b1b312444e4d77865616f42b58dff1669359657585cb103e1f3c5d743839ac617041c187f29ac7090c7534bfb94622fec6584d5f88c62dd25f4cbe908610f2e47083cb08c6190a6abc9cb1a5a26226a8c46318a935262318df91e4934be17d800706c619bc231864316c2164a627cc4f192933fe05e88bc99fb0c5c18d853a99930fec27c4437852e0252142c1ad1bf2) (q (ReplayFast.packedGroup 6 0x20fc47689711cc203e60a58aec80d719240b480f91b1a1c8c302867502b601aa302c819104a29fc50e868d0c0a0c02391c6490c661c8c40548dd817a0a5c45247d984862d9407a47238c66204c50e8d5f141903e600282b905820b1c16482cb0bfa18d440387a30fb203e441a8b911b1d03e631a8c35091203e20f8c2af11d103e64048a3d1d2619246cf880714fe34d407c824d1cc232a405e888881f3202451e80f50c92201c53f8d351026287400384df01f20c2438b808d03e20fc663083f08bfb0b040b48e011275056e3ad875f14fe29dc34685fd0c6503e600384df0bce15743198813101e28743ee830901361852002c169000e137c0ad800511c627a42bb8633100e202453f8a1b0e4603e446e85eb0d1a2996532869091bb238c43a897b135e05a44f480f90aee18cc4098a1d04920c1c0a58145000e137c2bb86331012286c4038a7f0e271ebc38947ab8d1a1a3c3c9c5eb0f5d03e616382c1127a0b2c164816913d215dc319880f0fba20245658a1b10261cd450e88070f4609244f289af10ea001c26f8db1061234043928c1512061eac4ef850f0726014420d80f9132632dc30a857f187e1e4a3d5c5c11ae2185c0d2841b03991c8e4ed80058c9205a40028723107a233c4708635100e204c4048a7f143a286c51e80f51b3e2dfc46582c10d1e34e43d54723800a19241248723187615dc409880911ba287436f8a1b147a0c0416582c90c92367c62c8e931b6212246c94723849205a4460872306021d7451e80f5055e2402391c8c1058219b614c893a800b2c2c324815b000e09243368857187615dc409880911ba287439a8a3d0602146c26f82cb05920b1c3248d9f01ea09241848c591d26122443681cd039e171c0d287230e3a1dac002818c90db00cc74341f1913621f4440888503e2359a42bc169113a05a4624466d8cda15dc3248a0d0b7a33fa336c169000e137c4ee8eed0ada26ac43882490c92330c59a8beb0bd6209450e886d0601056e0b4800709be215c0ad88e310ea25ec4d789e90ac209240ce85e7100e204c4078a31143a1f7430a8611076e19b430c86510ca614f43b5819908320c22336c19d1012286c4098a1d100e29fc6278d211a2e0b2c6d887ae82b719240b485e702b623842ae8c4f0cda0b045e9415b8bce19240b485610492056c33688dd180e2f1c61d8c4f100e204c404880f05920b2c5188a1d147a1f7467e8d9f0c2216cc6d88dbd18b1215e42b89db9e0e227a42bc5e702d2215c470855d0cda18cc4638807052e29fc42d88ca90af179c3248169000e137c2b0824902b619b446e88570c66201c409880f14fe28743ee8c951a2e1854436c2cb01360c2242bc901052e301c49d43838922172433941938bce330c124808682d3064c1c18007073a05a23d5c3030d1a05140a58e5a82d31eac0b481930706001c342885705f634bc4f2893711fe2ed42e28b7a90af03dc2c5828509d62f9c6f547ab8d0a001c0c9838302d23544697889a8f2f2f94436811a82d3064c1c1800702d20e7635b84f482d3064c1c1858b000e13ac003819307060e7442b89db0f2e05a43d5482b96862c923d5c383000e2a1c3d58e1913251eae06d83fb0c923254419882b106228743a78a3d0f560c0c591879d1b3e31647498c7b0862052c2448dbe950f3864487416990ae0b1c0b48299114d276e6a88e191119215e2c58ab30c8635442258856873b064c1c18007073a112c62a44dd8a5a21bc2ed85d504b90e761ce80f706c60e0c0c984dd0f2e276c538818f066d29c62c58c16866f157c1a983371832192449049db858e05a449082970bce157c33688e68f2f2734431899b12d2245c32482c7192a20cc4158a1d147a2a1a26ec79709ba0d4c2af87eb0eb60e0c0c98301045e090c2c580e303b202540c7865518311e5e4e685e70abe19b4365439d83260e0c2c5800709d6064c1c1858b000e0e743cb83531aa2227c44186490abe0b1c60c87eb031e1d6c0ec822f16891e5e6a88894873b064c1c180071aa2227c44a86490abe13741a98cef18310e0e1c1839d0f2e276a1cec007073a1adc758819289bb0ae426e827e8f2f0e0c1ce82fb05620a6c5a68ccd01290e0e003839d03260e0c35b8eb1056622fa3a5c45f0e610e0e1ce8797000e1adc5f78193000e29c41c18aa71302243c16385e70aaa2c5430e865517ca02543a5829715812c56163868d105e0ac4560c7dd1ac623c2553c98113110e0e538838319be036c08d87ad0e9e0a6c592809494e3001c35b8193156618fc2a98a7105622cbc47882430b8224a432a8b1494e31c241c1c5e705620e0a3cbc797073926062c78ac08f2f001c3cb819287070e0c47c47978d6e2acc5c9888d0bce0ac41c188808e130fec5cf87090f2d1d2614c80948d971b2c47c470986a61e8c6108bfa850b0a147584419828a29c2043c5550bce16f43248b35154e2e7470e8819049a08e41e68a3114fe320c346803702de0b1c04343cb8e4a06821cec3cb0326001c5b08095073a10644ed8df91e021c24653441985f6333420c8b4c873b02541608655032618bc00384df0d0a32144c089e50b0a308c6fc89211e020e7412f83fb0e922f924c0c095058219540c980070e1a20644128a7f143a1a3418085df0c0a380c559898f116216147378980990b025432a85e710b61554415882f147a) (ReplayFast.packedGroup 6 0x1f8e15c80cb11460a5c13f88a501a21f8a340c68111711f8e11d8ce512ce30423c9c405099a21144d446d38abe15844684609866e064c36986088bef036c2fb46d388ae3152304c33703261c8c369893b0f2627bc16087e304920c043af87610e5e1f744638609121d231e124850f0afa01442bc88c68fc70b0422b835f180e247412f8249168a1d6c3a28b2517ca034454787e28f271b4c19b84570f25231e0e6818f199d1e4e0c9864316ea154c4638d9d0f25231e0c98b750c86154c49d87230582231a4c7c0cb114917de3a287a30bed1b4e19b819308ae190c5ba82970aa61b4c3c948c78c9209246658301131e1d7c3dcc05119f11b4e07186d3053222fa3c9c8df0f72231a19bc33703261a1417d8793154f1b0427a4793866e1c8c3c9893b05822a9a3c9c793154f05a44c389b919b6235a3c9c2b9058e05a44c389b911ae2454028827f029e0a5c06888f70476304219bc1930e462a1c49d82c101ee0cdc0b48aa711ad0cde3c9858b01ee1a140b4898714e2063c69784eb137a0cdc4db47938b16192414284eb02d2261c4db89bd0f2629c242bc85711ed2a9e3248685199634bc4de4a8782d229ee14c88b694cb063c64148318c9234d44cf8831029e3132415c23b1791064e4158193148b032c461482b9056360c0c945f78bee2f924edc3d7166d26d61248979177e296a2dfc0cb114e22c445d80510b7d121e6168487159124962768e7f06e9214605d8e229057064c39189b5148a20ac07b84f106be11146fc89ee905729144da8193010e20ac4f784571bf2276a415c72310a233940a789c512320a646d480db127620ac5754851924a180c3408850924b0b1c4924851923221446d44a45936a064c04389db021e27be06588a2936b064c4da8a3693b7032c45f49b583261c8c06585bd0492276c59a8185104a229450e8297136a0c024edc5bd1cfa38ec59a47ef819622ea340c4bd1a51180e06588b8853f05a44e089bb11ae26e4324829f1b6916fe16380db0c050a7e2e58dec83271a040dd872302d2217c4cb8987138226ec324856b0b7a064c48a82c70fb223dc14b893b190a1c347858a45103208e42df419382d2270434282fb053e064c4de46818fde1c8a1bec0db0e8a1a041be82768fdf1fbc0b489bb11ae06146da4857853a22da3f7c169130e27044dd88d71cfa1cb451e8aeb1b691f8e12489c9122e182676c8f0a80930124304436d8b8206143ae875f0ec22b2c39787dd0a4a073c1b686168e471c8c06288571e221c8a3c9c18f06a6157c60c478588ae02aa394c3c10b35156e2ad8c908e47215c58d46d38ac21ee2347ce5d038d195e63488848b931ca43f743b78b92147a035c0050cae0edc04d806a825327bc6ae409b8582335a035c1290c6a202450d88130dbe34246a381290c6a204c50e8723100e29fc3be880914361b7c00384df000a19bc04d806a8b7f10dc3a287510e4a16fa340c74514fe2d245f24657800a05a459944d986b61124796439380a20e4a223c18517650e4e1348d5507261c9421b42d384ba005c6ac42a189b221ba14fcc230d823ac2094c1290ebe29dc31a885682530a7c1508169000a111c00384df05a627bc15a8301060623cc474883f11ce093411c825f0caa1c5c340812885a722cc46088390c6a22a4403865514fe0b4a14fc1691b1a1bc4002844713de0a7a2dfc25f0caa334476145b5866216fc71042a18b6a0a843af8a7702d218d462445fd8b021e12094c77d11d220fc09442a1876e195c2da8447000a05a46248c6d0602090c15885fc82531954094429f85420a7c452465790ae1bc432b468194f6048a32bc5b5088e1e4a2fec68505f623a442d88ff01822bbc05a87e28b6b001c26f844702d222742da8635110a19544478835100e204c53f8a1d05a70b4c094c68f06060c0404c81288b6b17f4002447587f61b4a00ac3cd002900ce11f8474803b00cc00e45a38b6a168a04dc6490d0100560198014811f0f3404d4019888a006200ec08f00390d0e2ac83428b47195c2d141ef837607ba0e0c55b03810cfe2c3833e936300e465b48918b022bfa3d5c51317111e4e1808249164117f6150887c8bd701840eb444785823b141dbc29b00090ce619c8938806f00cc01b883d04920e862bb81cc81eb184430a83b707d900f601e80f1011501ae3478d3b0f5500160b4806b13d203d44d7897b10ea331400289210c6a204c50e87230dbe001c26f83a1028a372a1d0c6351012286c4038a7f0e8a0e843d54005800a01ac07a8cc502d227a431a88130dbe03dc2f589e5035a0a0406885fd088e109c676444782d227a431a8813143a0c1c0a28723101e1f744048a1b100e29fc4bd8875000e1e4c3478b3d088d1e4e4e689e5135e25ec26f84b71362264c2ba87930d1a184444886148f2721d43c945fd845e075c02180fe8bd701ac662816913d218d44048a1b100e29fc00384df0bce299462745e393be30dc4c940f593b601ae324806b01ea17f431a88071026202453f8a1d0dbe286c51e8d3518561a346cf85e30bd61c8c540cd3b1a72364a391c14b049a0c1a2fec0f50fb205a448082af118103d616085fd0c6a202451e80f50e46371a405c0d1187d1c8e035815b82b617f2302caed02962a020adc6490c6a202451e8d9f01ea201c53f8d3505960b2461a8489052e18d44048a3d1d26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8043098023077201b4374879106d62b1a335c29910710e3615c85bf071918261018201004601b21ccc5cf029e052c0a282b9058618241cc809b093e01a438987ad1baa1e921ccc4270586053c0a58145000e20643d18c7b1b1e1bcc3db84c907220e64161814b1032209440f87a30dbe1e6c5408c7a8c13001c2df814f071907ce2d581f28c0b01d410d8c6a86d701d410d86130c220dac1f645cf81c60ae400386090c0a0c243ad875d0f4628f404d849f0b9e171477f86750c8e19ac3898299118a22ec45388c104fe1ac40688d128e27001c1628c7b01b6132461f87b5062e1daa335c2b9000e0e32334c9d518ca272a1c6c28705320e3446288bb0b3223022e7c4910b9e3912330c6d50f761d9a306c5cf0cf1182657686058486038a2dfc667053223122ccc6b116210ef61fe8d4b15410b2e160824906121d743af8a1b147a1c1c04d8e9300d2364a160cd6d169636c2108ca3d0136286c33b86791886366432583bd0d9d01a6248806882b7239c5e688fe813719345ff40078596006431a8813143a0b041818145060202640ad880714fe026c4048a1b000e137c43a893d0caa1a3410885be8597006431a8813143a1664160c15b003218d44038a7f0136175c1608847124e24f461a84890922182416580190c6a202451e849f064e1812304c15b0582371a0adc09b003218d44098a1d02b60c0c3048875028a0c0404c880714fe202450d800709be305448182310b7d182600c8635102628740ad8599860605141808099100e29fc04d85d7101228f450d86df0c9230d459a868d0912124410885991b25056e04d815b1d3d180e14c8ca88baf34d432489ae8137006431a88130dbe342400c86351026287414d809b0602001c4038a7f060602640a284df1aba08c43378809143616fe3be8d470e2513362668cdc8a1301ac23c44bb81ca207224dc00f0012205223ccf1111250f9e42b893087af24e45e688ca871b24cc14c88b886773adc4034019803211e217cc0cd01760b260d3880c853f2c5c31e880c822f036c25e8116836b0f5c212833b0bad05a66d88aa0822318ac28b89da810b33b40428229010f33ac13f40198032021c2278e71022104de2f38d6282230a7c14d893b05660064043844f0c86160c28488a2810f00643918111053e021c73884590cd601ac14d89b7026e24ea088c01902d2116414f80870e460a6c1588643165e24ec2c181b5022204dc4e9429f80320a7c2c78dd105910a7e17c829f00320df622c83378b12190a17cc29f0032339c0b4c0870e4605a44db89b9026e0b5653d893a853f0b5414f801908b2190216ac685010e37ca14fc723053e021e16a8785010d06d66038d8b1999021e16a80191c3206d417c893b16c6006419b81bb1a5a032c45e8087117d0cde32a82c11b760924180875d147a1c3424a41b585f20bec0fc81b485f3006422f829901c622f44618243173a32e445f42d58032117c543893b05920ac435b816911ee1cc41218ccd13790b26543893b058205a44e088b7055e1f6447b423580a219a209bc2c10f25045e11a8be514c63ae200cc11700322cca088c9c513921e7c413885a80330b2408881170d0a1e1400c811702220b243c2868506ba04dc2c582f901960b542878cd885ab065445d4137822e044416487850c121c8c14d893b026e26244c58c97029e20cc50e82b11db623c209bc78506ba0b5409b833719be381c30143378b0a271448c837d0eb604a209bc2b1026d0b561ae8685056204dc2c2838c826f195430685bf0ad6170412181371b9e274a164c661022d044641582d50976045c08887230c1203dc342818b066e24ec32a82c909e20d7c2be850f16020f9c3cf875b0ebe1d8424d872f0fba231c48742c9888a0b2428ecb7506bd0cde202833714f213c4287835e82231c8c08b82d50976062c3048685106205a44dc82490af20f944da814f02220d442f38b3f137912ee41587230c12211425d80cb0f9a22c225dced31062014403582491376217c4b289b914b6053c1f28bc10ec22f144458111065214743ee84c109762ce472d484585aa062c08b483180d6261a415c1690fc727bc46b42d58c12045c391829b1276198416a8a368f27053c64942d58f261f8c46c88db097a325c0a782d48fc71e4c33087cd81960144672824919351e4e3c286608e3722e44538a17117d19ae0b489b88cd308ec5e1885c8cc305a46884337880a11143308a790a1e0d7c19b84a10f25182608b82c10bdb0a6c49d45bf945223ea2cfc0cd01762032243c669108911f636f87350e3603fa08bc11708f301ac1ef441d830a20aa1efc9bf019623020c9c18f14e1045e08b8169148a270208bc1930c12045c17d8685154d045e304811707bd0f9e160891911b6167c47d42c9880a26745478e6914d603bc23c847d05910f7e34282fb18250cde202899d06be2a3c7348a6b015e11e433582c99d920f5c31685130639045e304833703261c8c2228117127627bc16087ef029e1e7c3ad875f14fe1c1c64b8b951311045e222835d022e0f9c07b82c91dc2045c32485bf088a180a164c44510620d7416382cb05922324487890b1086245c48c8051029e0f7c48e83e78afa143c2a48865083a14bc2d2862d0cd60d1a1efc4bd06a6159c24389250f9a0f7c1f385ec8d03142c29d4117888a1f8c08b80cb0d01) (ReplayFast.packedGroup 6 0x21c44d582cb11c20ae4332866312e60ec40b486471182129412484d109be181433a88251042287436f87dd0612050c16083930bbe1a4c66386128727278c12489ab10e2189c26c8c3907262642160c2bd049219d44128a1d061210dc39282bb057e158416041698e5a1cbc51e875f01363a4c0b442cb857201bc5c5827f01a20b2c6d18a550e0a2e9a165c2b900de09fc5c582cb1ade03dc39c82df8d6216a426a8cea85970ae40378b8b1cca1ce2037c02312760aec48f802b0c8e0aec23e802b0cc60aec3328cdd0762210c4858911057e0af432384df0d6201bc46482cb0296183416f809b1d262a8216fc2bd086e1c9417e82bb057e0b0616088250e6a16cc1478beb17da17846b586c68597232448882ca80df13d431f891b0b1e37fc487402b8046001c015806f127e0af415f81fd8c6a001c49f864f12fe26cc43c88131012287451e809b0cee231424886e9055e2412037c02b00de0af415f864f05be052c31a8809147a026c33a8e9300d217140fe415b957a18240ad42df95da193c31a8809147a026c33b86750922093412185b303fb32a4157897082b709a45e6893702b502761e78ed5133501be04e82690056008c423892d00de24d40a781fd041e0b7c099847f0f410b7e246814f000e2d5c16f875704221d743df845119e901be04e82b90056008c03784cd0436083c26f8927125a001c33489330c6a202451e809b1d2601a43b587b509921bae6b98f1e8cd30ce41b7880f0fba22a430881f18b8a07c219cc55d067101be04e802b00460ae4093812f02663c7c454893309a21aa46a988cb179a2e2c13f89391ade03bc2ae803d0bf22aec5768be10b4a16ac037822f041623a2266c023125a211c04e82b9000e09a40158b570296249c49688470cc2354c55e83d6813b00ac266809d057637c448c409d899a00ac0118847125a249c483893505860b1431a814f091a20443e284ef101228f44098a1d19ea026c33b8799013a192c6e244cd8056133431a8807102620243d18a1d147a363c334864f057a0afc15d809b0cee34cc48888a709223414374c49f064e36bc55046698056133431a88070f46363c011892d124e241c16182c50cc1133601582b909a21aa407c864f057a0afc15d89111216210c5a9891b0cc218e42bb84cd119119864098809143a28f404d8e9300d217ce5508e611b5d13364fb85750be62244487833d08920d6c26646098c9e0a7e2e28a1481f3008c423892d124e241c16182c50c6a202451e80690c6a202451e809b1d26398407c8aa08057008c15c893b057a0afc15d802b000e27ac49d864f053e0ffe4ec814f091a19dc549881f10461e6c3e283ff181a273a1ffc9d9091a26cc43c866f05f6109c67089951c8e198214fc007124627ac13e818f12fe26cc43c893b0c9e021c4e783fb118a0abc482829f0c12239214fc6eb1245021e26f8007136613ac2a980870492231415789050b8a2fb433a4087800e23944cc858b1bfe2782015c02312760aec15f82bd05720a7c043866900561ba41ff85cf8c9e382c124899f12da219c47d89c50b8a0fec2e746e984fa063c1fa83ff83f2382c6d443f58c9e382c124899f12da219c47d85c50cea0ffc4e88ce7131615e45f6402b853e24ec043864f0dd200ac389864f1176016660688b8805709fc20882fb01ee03bc15780cf02ce00ac451800b0a8e35bc01e825700b20fd41e283a31d151ba614f893b010e193c33782fb0dd20adc389c6eb11b2303446d46eb816e0852374c93b0c9e19bc17d82b704fe03bc10a88db147e053c2468a930486171433b84b71042208c35487dd0f8a177c3088bbd0aa6338c468421597160852335c27f0d4a10d4320466985720af415f82bb010e193c23ec919029e123433b8825143a0c2412188e7055e229a043c0f70b321ac435284b709aa021c48b88a708fa3412306c8c90aa615e43f4890e88fb193c358847d11920fec421890b1222182611d85c50b9d11f627a863f1d62246c2c7891d0e1a243c40c87a319910a7e460893b0c9e19bc17d829f13aa053c2468a93096e1b0c352429f923e24ec157829e8837092433a8825103e1e6c5f5841b08f918164d5887112ee170c2d982c185820ff4550429f935621c44bb864f12020a7c4e583fb0c07171412185cf8cea01b454c429f9202137c4d588710cde109c33485df0b8a090c33a8825104228743ee86130c220a7c4708db117aa173a14fc27f01de0a7a2e7c5610ada15e44f189dd13220fb42f98d950762177214fc553179a35bc4f185f90aaa157c2d289dd053e2642036c64f0cea207c3cd88250e82052c20c86e9077a080c0368608877b193c0f383bc877306c439c40238772008a23fc8370f810ee614c88b287333c6476a438d88fe2aaa10ac0c7100a31846ac402381c6008c2e782fd029605141438007071a0a6445688390c6a17145ab8813101208543a08a3d0136127c1b3878d0dd618221c6c0230b9e052c0a282c30c6a202451e809b093e0d9c301436b92d2218c550436789221832011c02301c501b624883bf0825008e2e782fd029e052c0a28287000e0e642e2838d07f619ac5ab80230136127c034806d053222b2036c21504361e343c186cf0dd61e3c3db860909921cf439f87a30fe610b4309861106ce1812011c21504361714412881f10421d043cd87dd0406)) (q (ReplayFast.packedGroup 6 0xa2c14481fb0602026c33a80d3042605cc1cb81ea85a70c046a1822683f7097c00a8635100e204c40487450ea2287450d827304e214dc181830101a608340a584190daa1c3c414828b02322b0c239841483d707ec0f54211802a001c108429184863642108c14f091a2904181861d0c9a1d6c3ae87630e8a08443e282730f6e2ab406b84ca844f01a404d8e60842b287451e802d86020d9c04d8326802b00b4003801503d32ec44f640319dba0134018405787d613ba018c84f099500b60168057006105a65718e810b1e11a202bc2b900ae07a4159816919ca2bb412184e082d3001c5dd86ad02d21a92105c5ab044e17e20f4c2b30536229c15d88a880af015c07b82b9084e001c5dd81e9166504061d7820a81f3004c0bc862d08f6103a02bc2b3114e0aec2f64031805a005415c8031020218d440480f91ae63c7c4618057029e085202bc2cb002a230c43a8057002a0af414842cb82963612148ca1b0f5d0a1e62e88e2842b2bb41218cfa83fb05e40098de08203005449080db058a0b0c43a810109be18d440988091e3e1b7c50d85ef01f9040600a892101b61c544eb4031802a00b421389e90062085433386650cc6003408088c3057209fc068801503f9040600a82b9084e001c13e818f04fe034420880f713ae2524320863f08be154c4c988c3055e1294481824300da238c02881cd0e661c2c799810080db01b413f4215802a230c00a89e90572001c13f80d101ee08540fec2af120607f4489421584fa09fc4eb89490d4a1a8c31f8e6709aa151416f8d0e80630054018892080af0a6449e4031802a0aec148402d806200b402b41e98d5609fc6ec86a480af0acc45c402d806200b415c800717762c4c02b82b319c9015e15c82bb00ae07a466f420b9a0e0b4a0f4c27f01a22e02077c56d030a071a02bc0071776337c59986ab0cd500c601682bb050e005415c841101ee273449080570cca198c006803113d207a44718d530286053c6988071918612944eb40318cc6189c00a82b908220bec07b8e6513ae09f40c781e911c6082c018887b04920abc349899319ea240c77e8ce70ebe27944ef872f030a2d4202bc015139a00b415d82bf057a0a1c15c82fb00ae18bc07784df029e1b0c03886a28417059c2588d3081df00544e6892112f626bc43a82b9082203dc4eb84d10d52177c038814302960bf420c88c30dda0abc3c7890303d2238c6988577090618e44098809101e1cd450d87dd170e329407a86c900a2171a038c92110ee354c471827f179a2e2c6b78a8301de27942fc88170aba16ac2d28be10eca240c1178071041507a65c5867a80af005401682bb1242273415c805704fe03440f488e3049233d40fecb550ebd07a6490827f01de08544614057939a275c2cc89e8805b00540fe82b9059624f4499893b162624d40a7802d120e0ce41588be111d100b649d8935029e354c423892d000e0b0c1628635100e204c4048811143a1b7c50d87c5005a244c67a807d0e761bcc3db86d10dc6040c68e8313099607a476e800300ad0b2e14d82ca86271bcc3db8d1d0206351c26584ed1dba294c01084170c36187c30342cb802a3a7a0fec65b0cce24f20f8c0e304861714722409d87a202720f7c6b11d6105fe0938efa82b7163c3f440f9825e04cc78f408781362862015c64d0c9617ca011c99b06d5005615c8007004600ac3238015127e0af415f82bb1246021c0fe89ea810f001c1ff827d031e001c49f897f136621e404389cf07f6231415786031209005600a802b0cc61994323862700460ae407c817f057a0afc0ad8635082203dc4048a3d0cee120c0f881ef0437050c6a941f190261cd401b88d3119e19820adcb5318c22e2c13f8d6f01a2056c4048a3d1d2601a404d86750b5e171410d80ef03e20974583831d0a61086e40387a30d963c7c61f8d8f07a20c5c33041f1950603bc046839f018e32a20bfc0f900460054015864705720b2c454817f0436083c0f8828e859715742bb83d682ff008c493892d108e00541b78661024e2f846e340f9802a00ac33186650c8e189c07c82bd057e0aec5a98cdd1222242c421891b0c12198447386390bb6154c29640f981f200520b4c4b70dd501be225817e80db35bc16f4015804624ec15f82bd0056191c15c806f05960054036827d031e05a470588bb055e0fd42e74169800e236c469883d029e12345498677103e208c3cd87c51c1a1bcc3db8169181a23620b4c4270ecd01b64ea8e0b11c100c613f863f0c8210d4353822b0a8a17e200ac2cb00560ae4037802312760afc15e864709be0e4c036827f0d62034413e863f0c82063c2a9845f0582092401883b1002a22b441c88b3116205a464340318492198c332864704ba06cc68387c700621d641898051083607342e18168802b154c1d882af0492005467b8c11104a052c04d86751d2617144b84015802a014470d88f0858323644688de907f62a6c46f88a306a628fc21885c51c4d01b615c8023005624ec15e82bf00de0b2c1c984df0cc61994323897710e226ac4b989cb11c20ec41fd82490c0a19d420d82c1104a15b42bc89e3143a27744c883091a3601b45a089008727137c165806f004624ec15f82bd0056198c33286471cca25dc43889ab12e623841d8860507260b041dc89e28727008c49d82bd057e00ac0378e6512ee) (ReplayFast.packedGroup 6 0x22e46c388b0806300b431a8813143a0054094402d802a03dc01680d5118600c41578903008608ec08c89d7029e0bfc3af8707020601444c980d91976268433d40d9802a08ec0a782ff0ebe1c1c081805113261d843ee875d1596286c0dd897b10ea27942b0815b13be339c2c489cd01b2053c11d801516f1036606880d904fe0a0468e82f3154606dc2d78b1682b7158448641198476005435886410c7e117c2a9899300a22a1207dc5c1088d010e06a88c3006200b4157890301ee238c02189d712261d843ee80fb0a8e317207dc993115e277c53881a70cf5010e06a8031005a03dc7328286808317045d78a43060100c606a88c312f626bc43a802d002a248402089d7029e00c41248cdb0606264c3ad875d0ebe1d143d18a3115961c1c3978acf023227942c180fb139a113c64e835b0d32034413b8c11031e07140df804316e215341c48cd513bd03ee06d8be513f609dc07d86868233092400a819b0ac22dbc7938a031d3a098c13080d70bd2012c765403181aa00b4461804113ae053c490897b135e005400388e3053224f412f83030eb61d743af87630e8a286c56587070ef61f145f2848b139a151c4c983e5177a121401885350232277c2b5832b1cbe0dc42d88e5906b104664618299127a097c5f289cd0a8e03dc62b8a708063248412f8be5135e21d44f2853704e2067c01881028083248400a86b10232238c1248041127a097c0ad89cd01b6300c7318be5028612dc3a3874d14361c2c64c89930fd22a7c167415b91c61ac4490841101ee3894268806f0aa60d440af89df03e2279464f854313260e943508051065618a43318c1b001a034425281ef028631fa020c0151242046447186b1082203dc02089cd02b61fa45cc858313be27947268ba482b7248406d83fb11c610444c98a1700a2279422d84f282331ac414c8e6502b63ac449e89cd13260bbc4f240d5805a005406a811903f6084c45d8ce50391084e0fd80150d62190431f845f0aa6370445841fb8c5e005410982991276193c52081fb1b510a3633382ed0cd5084e31786b1053224ec327863f0aa6190422f82af04261d743af8a3d049233e40288ef111e1084e00a8f0c810b02140db411981aa005408c8213115a20e445988a701b63c343ad875d0ebe1d1451e870717ca09dc74980690136098c13081970f0e1dac3668419159d084e08c802d0426005414681eb12310a36003801505a604b43a44213823203540dd8007005a005420886b1051a3c343ad875d0f4628f418b82991cea1c34109891a862f01a404d891112163a4c36787b709be0fec48e82991cea1c3448d8b99121e0d4c6648431058304c4264428d8d62137c00a8007025a0254146874b0a6a005418b895b1306215478682c10eb6011402587450bee1bfc4c2431780a20b0606d80151e1a1d7c38380fe851b036c1468f270e8a1d6c786428d86262eda08cc0d5005a104407b828d1166229c45c8119114e06ec31786b100de057c02088bd049224ec2de8b6884272e6422d41f196de395465a41ef90c20dca0afc6b11732116c1af40d5805a005406a88a302be07bc10988bb19ca1234520864f03e20252109c10f117e1ac455984f511621c2445e421185da09f20f7c0151172250c73288bb19ca123454b8bbc82bf0354016862f002a001c453815f05a60c4c4528297127604b6327812c82bf035445388b31172057c08cc21111750356016862f002a084c14c893b0c9e29041938317084e18bc14c893b0c9e00541fd86b10c82117c0f7883d119e234c6dd85c50582035408c41ef8d620abc0f784f5063623fc478870911f90c5e3178015053224ec3278a41062e0c9e6d4831b84862dda18bce650d62236427a8ab3138e37fc4c44213805a18bc00a8007051a0a6449d864f1482084c18b812d11910c5e35880150c9e2904003863f02b613d42a9812d121e380c48d412d87f6036c12f82731cc618943a383d1063604b2189c2430b8a0c043ad875d0e8a28f470b8be485df097c3cb428d805a18bc00a8299055e24ec3278a410426057c48b8b6d11f1084e6d48b6d123107ae0a781c9860629543ae415f9cca00b2020c6670b321ac4712844b09a201bc17882ef0d4201042a1815e805b005401681c9118627a41578903051a00b40e488e301ee005446189e9055e240c0f5842718b907ae4e6824306021d7c53b8abd0c7227942ba85690bc5072600a81eb039222b441c88b30c6a204c4048a1d147a089a0e4c1eb042600540e4428d8de23222109c2af053207ac00a8317051a0bec6dd88ed11e620fc1098abd0c7235bc47f855314f90a3600a829083f717147358c8883d7005446082991276193c15781eb1201046632780150cea2064412881f0ea228743cd83030602350c0a5823108321c3c1de828d165a04620f5c2430b8a2d9a016c02d10ea26bc4bd88c313d2248414c81fb127900b61898015064e229c4568839116618d40b581eb102620240a288a9143a28f401680e2864f0a641578015062e07ac14888e6862f0a44474431391820a64157890112762db448f42df8a2635e2096c75314360a2c1448477025a16842648d4f0f69089e1818301028a089a169c015029e2904181861d1801084e00a88131012287451e82d283d7193c00a825f0c6a201c40988090e8a1d446998a1d147a1e7413982710a6e))) (q (q (ReplayFast.packedGroup 6 0x1502103c24b0399080e2ed85d5175107ee2b38c8683e7081c14941f181b61e8c2fb8e95146610ca0f7c299115507b652f834683d70d2467481de83d3192c2db86728393286c51e8c80838b285c4db41bf83ea05ea0cbc649100e204c4048a7f143a28f434683010c022cd20c9c4050c5901ae58c806b1125062e2f08680810b021467641879e2e221a0b4c0191386001c450416788a631520afc4451d91056e217842d01be26c2077c23f01dd04a62e58b5e82330aec6db40fb8cc63af206cc665090103563278633100e204c27e880881a7097c15d8be481630b0c03fc231060100ae036862f000e0bec4e0807f0d86001c015806d11ee259442f89970d0a0bec26f8bdd0b8a18d401d82cb0522204c40481450e8228f424f86750cf21934327878916ae0f0c6f3402b80da001c47b896510be265c17d80d313722f74058802b136d02c65b6831315da18d416182c501b100ae0038b6d1262199c2e284d1005603ec354402b800e259442f89970bbe18d44098809101e287451e87dd16460c2433a86790c2605141da802a80ff01b400389c100fe18d44048a3d023223dc07b8be70b8a0a4433a82b90c8e193c13f86a3016224c203fc11900da001c4e088f71b1235bc541807f01aa182449840d58cce0bb435286a318de09f426b81f301a904660368007138223dc4b2885f132e0bec48a80d313722f745b689310076051408c89b7062618d416180d99026202420c8a1d0e8228f439b80d88233199c58880fb85720a42069c14f15da18d412088131012287451e826b0f3d01b603689ef023101b6043811900da03dc06980fb17ce0abc42840fb888a10145548c77133a282407d8e68823b193c49d40d3810e0464036811d127604a406982af19ca229c096c2bb04be0c0c3ad874507d104a607b844518ee2824434411d852e01b208cc06d000e36ca055c3470a61021e00383de80db01b4451808700da02ac35886ab023103ee34a869d17161c42055c06d114604a408e80ab01ee2f9c07d865b1b121c4208cc119117504a60438aa9023b01b400388b6816302c461840ab80da228c07d808700da001c07b88b7114a229c0558243029e047445c829b180624ea08ec445160a282427840fb80da021c07d8119800e22dc46188a50b8a090c48987610fba3bdc45883e5115e185c30988bd0aa6157c2ef8f05096a22fa07dc007015722dc06988ba810f2304036c2b300da001c08c406d80da001c055406d810e03ec036811d0b8a17044ef406d8196001c4e080fb010e001c17d80f717ba01b44dc8b5b0c9e19b2036ce6506360ae4036411d800e0bec2c58d6f04b6069c37c410f876a1e2207dc2b301f6001c75240fb810e043c07d4119819623da087c007021e032c4e0410f800e043c0a783030eb61d743a28a3d019603dc46b82991276097c327870d17ca26ec4db82710a8e064a087c2bb0cd903ee0438007053224ec07d891501a6246207dc0fb13ae2db447d40fb800e03ec06988f681f7001c5b680d31381036624f85c50cf219d401583c3040608140b881ec81a71ac474740ab8196235a043c007186501be46a85308063102c26b843a805b19cc00ac619074d001e003802d03d200b400388c5055e24140378007005a25fc4d98879002a18d401888131012051410a406f805a001c0f4802d000e005403781eb13b101be016800703d200b4003808711ca092403789cf13d625fc4d980151e1a1d6c3ae875f147a1c1c397809b00d23a4c462876b0156248c06989951c3227842de8d0281a715e43dc40ab8ede1d1400a80db0bee03647938356810f00b400381e9005a001c4f5806f139e137c4bf89b310f203dc055808712460a1455989e7132a0d4c0698adb13c1034e0168007132a157c4f580f714e2162c0c780d30eb61d745188a1b1d1a14fa069c02d000e005418082431b59021e0168015000e04b418980d280df00b400389eb0896137c4bf89b310f2005407b806f17de190c4a485530156021c47282491e1a1d743af8a3d0f72265470c8d2d13c2279c0ad870d0c9e034e071893e810f06ec1428c5517c6034c4cc406f884e137c016800713d625fc4d98879002a248c0438949015603ec4728f0d0eb61d743af8745146228f4383872f00d23a4c04d876b0ede03644ca8355021e35144f0856d0e1a1864037410f9246279c2b0819b0d1103661248007136621e42bc805101b2073207dc44b1ce213ac62a8df9132a2f8c069c9e1175e279a043c02d000e2fbc4f5406f805a001c4bf89b310f2005478685bd01561d740378d710a3e061c51e80d306623a4c04340d9832e10645ca40d5814a0a6408e40ab802a1f543e78a1d103e089a037c75b0eba1d1451e82730c3a1c32021c5bd1c89010613f828105e633c2018c015144d00b60168015006201046728a2711821aac00a88bb19ca289c46082fb01ee059c016866f082218fc18187610ec61f743e2829b1aba010c4518d3110f6120c45884e90b0612dc6f24043917605a4213894309ea25d2020c2b3005900c601680150d5a0acc01888c11aba010c12180ab0c7e117c2a988b10082385445140418156117c4588243073a043c45e8041117d010e35682b31aba10444538043114601bc45e80fb1c9a22c43a588be80df228c07b8b9902be116c458806f0e35010e356839d1d62062c4c088bd117e) (ReplayFast.packedGroup 6 0x260a301c44b0c81180606087588b9b0f441e783cd0b9915be1cb807700f601e41c78395056632a21c5c3cf079a15bc195838b06e117f636c868a8bf3134463145f787a20f3c1cc40f3875e03ca016c5bd0059138635984e08acf1924795436d8ad60db21c4c567071116c62d883b68427158410944df89be1b022fac4df0d7912be26f84ae88d3137c23444ff89be1b0a1fbc4df07ed136e26f84da83d713fc0f544fb89f607aa27bc4f703d5140628081ea82c7058c0f5416582ca07aa0acc15903d5126624c81ea888311040f5444d889a07aa224c44903d5118623081ea87e70fcc0f544d589aa07aa267c4cf03d5134626881ea8947128c0f543ef87de07aa253c4a703d5128625081ea88c7118c0f545f38d5a07aa2f7c6bb03d517b635a81ea8897112c0f5445788ae07aa2f5c6b703d5179635881ea88ab11540f545e386d6265a2eac0171a0e09743ac45cf891a366a1c5c38b0c6d117e22f81ea87ab0f5413e45cd87f6307a2ccc62f0b3207ac3378007091a251c6cd86b30f7a26cc53f85d68b930f441e783cd08a6118c2e445598ab2268a22ec3d1079e0f3422e845308c6265c2e4c99b03d612341fd87a68b630f4c1e783cd0aa6162c4d185a18b7a14143eb459993561ac435d8595936600644a3455987a60f3c1e685050ab20cac768425787a20f3c1e680510ace0dd43bb87a3146210b430f82568b2713e46228b8c880315941e983cd0492309c0ce4257879e0f4c29d401595960052079c35b0802004c079425184ae0944045410b82ae06ac0858ad2879714142af818b196214ec3c38219079516461ad8ee68b0f0394586458580c2299a2c0cd81039a012c36843139876204c50e823f0aee001c189454f86de14b228ec4530a3a13aa233c6c5068d07ae2c0854e80bb059c233858b00ba1d0c1ae824103d60e322c1c6490ac2171411f89288b031fbc4dc8007163d15fe317864f1e6d07b61b783bd071a0fa434981ed0a5d15f60dd806c8aa3061459d454f9d6a225a2a6c23b0c66204c50e87350d1e3222183ca25185108e611c82c3060d152e2218ec88a9305e413e4545835a0f7a2a1c061022514de1e1862c8a6b12ac188430f861e0a0c2794519835a076a28bc353187e375c5d74515809a303a086c7a3146234f2004c009021901be004806e82230024088450f8012276a050c00901411216004848481cf002407341578012055a27ec0090e2113ce00488f4875300241d444f18012182a1ffc00907fd0c76004831c8647002419143ab80120eaa190c009064112ae00484aa893b002424e408b8012022a275c45317e21902272c36f077a14ba270c63b086913660048d58887b1114079c0f3087902e6246856b065616f456c80b8817f02fc3fc44cd80222052167c535059d0a4e29a8292841714d410541c39cf2070a120c241038503ee07d81c2810b14d404241db83b6070a265c53519e5010629a8040899314d438d41118222070a25acdf9038512c673b81c2895b17f40e141958a6a0652233c53508cd129652881c289371ffc0e1448b967e070a242c5e5038512064d081c288fb28ac0e140e781ce070a01fc03f038511ee53a81c288ef2f340e144738a2a070a1bfc37f0385116e44881c288a32b440e144479a4e070a19fc33f038510ee77c81c285ef0bdc0e140298052070a21bcc7d038510d666c81c2886732ec0e14305860a070a20dceb1038510665ba81c2882b38cc0e144019c52070a1ffc4ad03850ff66ca81c287eb21940e143e990a6070a1efcb6b03850f5e5b881c2835306a40e141b18362070a1adc35b03850f562a281c28787145c0e141ad835a070a1dfc5350b250ef62be81c2877316040e143b78b0a070a1dac58703850ebe2c181c2874f15fc0e141b78a6a06da1d2c5350bf106e629a81b8873f15440e1439d8a9e070a1c9c54b03850e362a481c286df143c0e143618a6a0d821b3c5350b210d7e29a835e86b314d42ca41f19536070a05cc32b091a2c9c1ea84128023001c1b7400f83e202e2004c009001e00443fc80bd00220024007849b06ce2074003835910990e260288c7486e72f2c012851e86df1be43fc4359854a0d621b5c0070a110d9e06583598022002400787f883ef005c0fb434f8fa21c321a4c5c90be10ce61c680a4805b208c3e9802c864f1234574431b891a16f46e4410d82ae043456943178c9a0ff2189c10f1c6d0c0e2e2896085ff195455242ef88b23bba169c44f0c810b3e320863f08ca164a037c407084201ba165c57104ee2bca149c01301ca2df20e1c1c3054a22fa0e1c1c312a50a460d385eb14cd070e14888be814f193c15d825f100e204c40487450ea228740e18a3d04e60a2c0918a0d0cee029c239872883870aec12f8a1d0e9e1d54044830304e20a24091820d0132070c1a78a108523032c05e89bd000e226a143c6b30d49043e319880f0fba202451e85c51d26283433c86170c9a1394087406f8c5610240378320850b1cd450e8301038e073c093821710d909de51e8acb030a04a20f8c56306a607c2135c48d1d7618d2131c1c9101109864ab80cb0e06252a101c2030a61076e033858703b509062878b8e826b163431e4105880610046e98e3f076d038613a8271025e0382057c105015e04d2118c6630be9089e3158519036908562e68205077e1492109c5e90332)) (q (ReplayFast.packedGroup 6 0x1143a8873f15961f7410082150a4a358c0f281e703c616ec19a85df04ce1da457b8397067a0ae432c8115051516c64dd85a114f624c44df8db311ee19042318abf130e22bc3f98a3d02ba15ea1fcc3f9085d16862d08a7b126116864dd857b0b37193c5a944af875a12ba26ac2bf1c790bd617a84d50d49166612f82bb17ae3c3221cc4d108710ac615889c08b2b0e9435045818c7e154c67c457b9a222702178c3db0381071622f844b038a261a0f9c4d10d4904ee12882f10d5204ec0f9456f88be112c1ae45598c92313a24cc407093227d2299c7730f6d14ae19a876d060913ee087830889e320243968249195614244498b29137e2ae423a4199833212fa259c45f172d11fe2ef838c88f7024c0aa447588c619021e5c36b116d005e00b83ca88cf005c2c04313802e0c4a142c0170509029e00b80a6821f005c0874105802e041222ec0170f91035600b80d48893005c50c4049802e012221fc01710d9007600b801c886f005c79a4435802e3b1a16dc01705b5104e00b8716881b005c23a424f802e093a205c0171cc1100600b86e68257005c09543f9802e374a1f4c0170b350f4e00b8e3087a3005c37b42cd802e0b320aac01702a90f3e00b8d7e879b005c69b43a7802e2a821cdc0170f110e6600b839a872f005c3c14395802e1b3a1c7c0170ed50e2e00b878c86eb005c36a4371802e1bca19fc0170ddd01f600b807c867b005c3764321802e25aa182c0170f0d0b7600b86d08543005c16e4257802e2ff210fc1ad08f506e635c84f482cb2eec0b282b3116e0dac65041658cba197c1a386270cfa14c2073c3f30709032605e82af015f220400388ea813b06cc316407b87ca0ddc3bf8811157901e612c86f5149a077a03bc5e90466185201fc2a5114d008e24682630c61005e1e683d100ee01e403d838f072a0e5c2b789af0c0e265c04e89ab0046005c246803f09ce154c2ab87bf10d6286c51e80e7064a14cc2d78dc8802f02744d583cf07a2181c4cb80c9002e134418289b2802f005c1ba8982802f02744d58023072e0e541c7807b00f201dc1e983cf02ca2444057886b002e15940cd80ad054102be04e84671355005e12b8947064226cc0118607132e001c44788d300ce05940578449002e15bc2c68ab503be087c0dc80bd0a261b14297833d06f212cc27b43218c0e178a0b2c449002e181c4cb8c530642234c19f888f000e251c0b2835b89e212ac633416587e605940f5433f81d62b7c3004321804602744d582570802251a12bc39700ee01ec03c838f072a095a150c09d1356067401140af889210e41508911089210fc00b862b07f202bc27d8483013a26ac011855d0c0e265c1cb8395071e01ec03c807707a62af423388071012203c43587451462286c3ee81d50826365c46983250b5e3a42150c4490c0e265c1cb8395071e01ec03c807718c6223c003894704af0a946544023813a26ac0118467134506a6323867481cf15bc4d78607132e12342e78c8f0f7d00fe04e89ab0ade26bc30389971ab6173a011c09d1356008c4c1803f11a615ec1b8403f8046181c1b783b90541008e07388d3074e0e5c1ca838f00f601e403b803f00460d6c1eb81a904ae112418289b307d2134421c840b081a0c8419f85d4860b02744d5856f08b9039e04e89ab0ade11fc1cb807700f601e41c78395013a26ac01f802306b6181c4cb83a70ade26bc1e983cd07d215dc31c8811101e1f143ee85cf0c1e112426885af087214ac205833d0ba900fe3038997013a17dc4d54017813a26ac2b789af0c0e265c1cb8395071e01ec03c807706ea260c12b846710d6005c2f689b30c92175c625882d14ee18c455e85530c0a0dbc21a8cc1086d005e4a3809d135615bc1ba898304ae1afc01f89110c6a201c5188745072e01dc03d8079071e0e5430389970bee008c2688007111e1184233886b07a60f3c00b855d03aa1504469818f1569005e1ad80e7074e0dbc1f48439060a14b4297840b078e005a01fc607132e001c447809d13560f441e7803f01930e644cd403f872e01dc03d838f072a01e404e89ab08ce21ac1e983cf01d600fc2ae8abd100e03241404375813a26ac3038997072e0e541c7807b00f201dc1c5837510d511fe4d9845d98da175a1bac09d135615d41b84257813a26ac2b789af0c0e265c23f85ce813b181c4cb856f135e0f4c31785a11306117404e8595091a16c46cd88d30f7a1f0c53f87dd0bae26cc3598a1f128d027622e85530b42260c30389970ade26bc1e783cd0ab2234c12b848d1b361ef43e087a30ef602741ba8b9b00a2223a12bc5a1130615644698397072a0e3c03d807900ee17242cc85a113060e5c1ca838f00f601e403b864104ae112c01145c988ba154c2d08983072e0e541c7807b00f201dc2e48603004516660f8886a88bb18fc30389970ade26bc2cc888f08ba190a2d0c607132e15bc4d785cd0b4216645d5888e8b9b18fc2d0c5530b120ebc2d089a28b93181c2e689968ab3181c4cb841b09ea156212bc607132e15bc4d78257111e17243204609875e190a233c56915fa182207dc40501f60dbc23346098ade26bc1e983cd0b7a15a43074595935617bc2f285948c0f032c459437187a60f3c1e68631100e20444078a310efe1f744d3837117ee183a2d0c56f135e0f4c1e783cd0b4118162ae857506b6) (q (ReplayFast.packedGroup 6 0x30944574079889a17e2039c20b0d5231e43318b84805f22e460e88c4804706544624009817e069c0048f23004601cc03c8113005e02fc0d38453188d042e55b8a471321041e2ae8106801301e403980bf0046044c0048463034e311c017c02300f2065c01780bf04fe0c2c0ef85530572063c0e281078bce313c074c6310c3229ca061c06708c2044a03cc06109560fc2011c0bf0356008c03c40bf804605cc279830b050501e6074827916b2022a004c02f0046065c0048a3b09ea2c0c03c89c3132a278405c89ed055a231203ccd25130e1f6c4c6400980e600bc0118197001205cc188818f034e12ac05f8078801300bc0cb84f3061603a456b827b031e002405fc55d0c62201c53084bd05d5002603984f301d2008c185827b03a20024247407380e6042a004c009062213cc0748ad7188d01e60cb802f13d634944c88067004603dc0b0825916b201e40eb82790b1a044c4ee87db157d00be0118a6705ce2d62011c21f034e008c01786b3188d00be10f81a714c2087c0d38023005e17bc623402f854e068c10f81a70356055c05f80231e46065c01789e918aa34944ef89930fb63bdc4e0402f8c92068c10f818f034e06ac0ab80bf1e4612f40cb8d251a4217d44178c550f1607bc03388b5091e13ca011c1970346087c0d58157017e0d840d381f3005e008c4e740bf81d6150c1ad4023832e06442f686af17e203944e6855d1002008c06189b6805f07cc0d1821f0356055c0d3826104420394074810709e6077c2a9802f0f8e265406185ed0d5e261c0118992805f068c10f81ab02ae07cc1308221020e03a427981df0aa6022c0728197084e0d840d380a1005e17b43578271018602fa138c631101228f450d80c10fee205c18d881c805f109c1b0802f0fc908860c88221022509860f98197043e069c0c781ff01a2064453041ff86a6158c13841f3832e087c0c781f303fe0344074810709e6077c2a9826106a609c60868bce84c3087c0d581ff01d2022c0d1810701ca03440f981a7031e065c060842706c20c743e3838501420fcc3ef87f683ff087c0d58157034617ec0d381fe83e7087c0d58157034e068c13081130bf602d4030835b100100be017838503e60fca130c21f034e03ac791421f861e075c03084ab020e09ea0ffc0b509c507ce31782a70be907be4c68c831329068e186810904fd065e0d6848503ae01841ff417383ae042c0308534807b12c4252821f088e11dc1ae8061045a00f20b7c441080a10e20acc16302b2022a0adc007082214245dd412b89a204ac24e81f28257058c1f981ea8007000c07b812b02b622ac31a880710261d4450e82c710720a6c6ae88a9086e195412f812282b70a9c095c8c30c6a202451e880714fe1d443a28649115a316459a83c102b60244168825f164a0bfc261812a82b718d41638196822f0984455400380060b4416380919a2a0a540f7407384a6055a029cc5b1c8501260628b1880072f4408b84bd084e1d143d18a7f0f3a0c644fc8b0f0d222cac06f80dd0c36194c32885df04e218d4216818f043220441a885390efe1f141ce88ef0aa6139c039833d00fa056c21a86e10e4e0eec1bb804900a6000c0d14073897a29fc587863510221f1432987450f3a109c3d183190d2219444fc80df165609c410c861b085a14e447784e709da063c2ef8351073a154c40787dd0efe204c3a080dd107601cc14f81dd01220ddc1dd8395072e0c1430b87b30fce125c195832d0ba21b340b7817303fd01ce03984bd084e18e44038811101e1e8c53f87c50fba0c64587829f0c36194c328842d11de0d5c273876f071e0f0430b429f897a148a123c2471c8103fe07e847b01fd0a4e1ca87b685170fec1a985b884cf06b41704235877a0dbc1c942078096081a110c067132908562c68ae083fb06b410f83b90a8a04f4110825104b5079e2e5867883cb0aec12f8a2c83c70d041b7852e838b2f644628bb91142001c1528958828b118c62a412189421a0a08fc5e714623a543f5896f0a8101162b18b8d06a60cea015c02b138636cc02288b70566270432488f7053e2702015c045116e0acc4e08db311ee259405e88931b72252c015831311ad043e087876481f316bc1fe40459b72252c07c8915008a26fc27a88d71b662f740f886410c7e16244c3819b1e22224c0e281fb144633d207cc145137e011431f8589130e36cc47b84f511ae08fc32083bd0aa60bec00c89c301f2224c02885810ebe207c46b823f1126014467b87e10f02244c22589b7010a33b41a98c730026002c0c780cf0a820a64090811f0bfe340c69840f9808a18fc1de864109ea36cc06082931736207405e8109161a09fc14082b705e605940fe80f9075a1652015c1bb0055052e2c7845f0c89011602281459b72252a082c505020a12fc27c40458b4226fc4dd8db311ee00644e18a7b126216c4449857d11ae06142b68045138237f413b811509e2261a022c5b11126168400c89c3137e15f446b89bb0ada36cc47b818514f624c412185c110be25940228115130e39f4396873f1596080410282150a4a078c19781e5046a052c0a2840083cb26ec6d988f70b4226fc53d89310032270c2d888930afa235c4b2885f008a045415c82bb15ee245431f83bf07a9045622f8640808b15b40c282430b82053c67a841d0eb61d743b0836d0096) (ReplayFast.packedGroup 6 0x1ac44342e5991228940ce42e3947a286c1988c41070505d62a081750a75084e2b085e707ca0fac1f184bd09820f442858caf1ca2084a170cdef01210b462f7863e8593001c6c642ad8af22232154c57911610126024809e854f001c44c429f87860c8a143c895000e26da129c1850ae608fc1f28252825b17141818a8d0cf101260968297012a0a1c06580491186120c1c0428f9236263415d8bc0850f0a1c096862f018a0a2e036887e850f18bc096857d009104b615189fe80e3053c096400d801a128c038400d801a129c42440b18b8a1842047c50b0b4500ee31a8813143a02c440787dd0b8a090c2ba803b0602043c30b82c5000e023a0bfc2430b8a204c404880f143a28f43ee80b106020c2424f806901360ae416286a9074e177c74b40ff82fe03fa141c4a11d9213442f98a5706f213da014c1ad005109e62d2838c84e31234339426d8cb61fc4136892b187909b61f287bd0fe2139c6e68a1e83230d4c3d18a31140a3322052c6b305ce029434f813f09b60eb41d28e6704f904fe09f819084b3066c3a28a3114ba293c2868256834f16f461e419986de0ef41c641758a160662082cb23033e1d6a03bc77105b9017e2f385610336171411f85830c220b5c16c87f10ff61d1439a8f0908cd005e0dd88ad117a09644608255118616f4327805f0bde052c301841b116222e4282855506a6096c45b834306562ebc1fd87cb15ca145c59387fd14620f84244826d02ea005a02fc25904aa230c32788bd0b7a2304456883904e236943868819103e20843d18a310ef61f3c3ee805f118a1acc70282ef1816106c5548553116221f42828d611172147c1f2835303120604194807703161454082405f8c9e1c3440c8a7f1462017c15c82d1034e229a02fc05f10760edc63b88b884e322f42de88b7091a02e43398e2d128501ce1a985550a0a0cac039828a84cf141419583310819098645b825b88ae190212cc2551186193c5a988bc84ab0bec65041518292054419f421f8c56101420484070a5a14c41a3834106960eac1ae83590362087c63841b588b206d2129c5c112ba32aa128c00b123d08be22a849884530b0c4f9419f94621d144fe819f05862802110c2c504e5015e0a8805680ab01541d040d58c9e0aec12f8a0d0b86035210fc5ab073d08760a78b3904ae2e0a10ac5f30951082e2d785290a4e11fc30741418d421a8c0a084da83ef192c326830483eb201c3a28119014d06f637e824b037a0cfc07080df04e9076e1ed81d38aca2972089c3fb08c202045248112834f11dc532827c8343110476441978a7614fc10c81a0802718b427e801302f22a720bdc513042905ce23081728273116430440af8bde190204fc09f054a229204fc09f01ee02bc4c788f6826b192c2f0828e81e316f4076c48d1919029617382870d4e198c1d2822b04f9027e36b8880810f0fec25e841480e724ac57240659afa2c32030c2e715ba1a9c33284da80bf2c240ae400b80160a94460400b80be0184005889d11c2255400c800713d626fc0658d6f00e6084403281d919da167c2028087056e027c4d6851318e21eac36281f6813f0d9c0ec4087880a196c316851306cd01ce470800b113a255400382f9137d01964708955003227ac6b7805f027a022c03281d680bf002c44e808711c2018404f8991054e13cc17280ed13d609f427982e5171609641298859101a006c4f48255120208bc0e9805f13ba06442aa85c505ca21c44bb80d101e204fc09c89cb00e616a405285ed1276193c0ae828f17d6358440c85e90bc20fac1f181810f4612fc1fc405f85ca2e2c42c880d00be21cc1a2813506c209fc1c3813f078a16a41fb85ec81db13cc07682e504fd03b64f485e704aa24042e284f305ca08bc07680f102720d8409e81a7101a2f6c4ee8d2b026a0f7430987f3147a0f142ee8e9b02ba24ea04fc8e1013e13cc709813c813f002c44e88e112aa001c4df82f9001622744aa8007137e238400c89eb019604f41088251056e196c04f8ced09fa10144d2409f92aa00644f588e100c235bc1b1836704b501860058061113a021e043895480c3238404f80611321027e0d683b504fa0b9425584f3185d0186470800b00c2099c0d6809f13ba065c23b82a705ce0b8c06680bb19da0ea420283c302f614dc2d681f4813f06b423b83b9013e12aa0cbc9bf11c20184480847705ce27ac0ed87cf032d076e195856b0b822e843cd8197854e207c5ae89e880c30aa4460400b841623840048955003227ac0758427001635bc1108061035a076c797835d037e2032030cc4700c227741108f15082200244aa801913d6069c148819718e2163410e83a30b4e347a030c0eb084e0d84480800912aa3c541fd801913d6299c030851b0b8214142aa821f188e2b7c14880a302120e141928c08844300244aa801913d6161c1648210837f0f0c23981be843f26444ee83670b820d941a1400b8016311a105c8e1188e00244aa801913d616140d38ad514cd07ce6ae88c282c70d445588c3e8227022c031816301ce044c1a8880a82e709e4114808b00c605ca0f7c0191771077e0ef80bd018a0f2a0efcafb177107462e08a89159a358a0d5cd4b1a72068e1c787a8832f027c53340eb816a3b7c0758adf0a2105ce0b1811282c3155428285bd0c9e0d3c28f415788c6179432040bf957a))))) (q (q (q (ReplayFast.packedGroup 6 0x18bc0c64031818a18bc065814102aa3574024803100da03cc03d8405088a18b433180ba80f718bc03d80cd00de038c49d8d5d01b101ee317803100da038c49d8d5d0156055403d804901e618b433180bb0c76021405680d9918621f40aa84951bfa228a05dc1b50c8610941a383be8157038c317828b01f603ca03dc15f00f618bc51d803100da03cc3168663004202ac06680bb099a190455484590202050431780d8820318fc5f383be80f70554018806d1476040403d80f3004204bc0afc41f0c8104be3178a3b025e116431f83bf028315f443e41018202198c0d98d0704ba1332080c62d020210142d2814080db199452f40318c4e18bc27e8179019600c451d80f30c822aa422c8ced10fa01c403640d9851601c645884c910f900c631380f302aa1aac02480bb018a13f4038844502be00c42a486430d3a39a41bd835e80631114315843d06be089c26b803114de0362038c62709fa05e403840fb927616644534071818a032c317815519da038c49d887d00e2229a079c0f3018a033405d829f099a06c4240827d03261a5c55440f381e619bc0aa804901f5010e124804281f70554079862f0196229c062887d029e01b4071893b03ca22e4202844502be164419280fb1bfa0a3a008c011018a36aa008c0cd01760042079c0f30c5e0446071893a81e718bc0628d5d113e15f406288e302aa03cc2228d5d1242227c4e6814f03c903ce0dd81550c821aac0248921113e04440a78f0303ca1d7c3b189cd0e0e1f1420280f307b2264a0aac1550bca096c0108da5115605542f2847500421794015800710f906f6064887c836f0a9c4a841559b4a05546d0819d8c5e096c320846302d10556317815500322f6431785ef02aa006406488c482ab17bc78b862f003e27fc0aa418d803236b2056c0ad0a5905560b4894a82770064455412f878e0f24212411983f206fa04fc13b013d03d6158809e81c307e45ee406f80de027a06ec49b013d036e26e809e81af12b404f40ad91aa027a04cc7ab013d025e0fc8d74810707e42ee407d8412027a03dc5db013d01de0fc82b680cf176404f404f853a027a025c04b047900e611683a4806b075c0ec806706cd00962f3855d0bf9007e06488aa8003066c03b8035004a007c0008ec31771007e2b2862103b5000600f84b7004a01ec01a819b0aca09d40978637100e28c453f81d30c321a2c49f8001052a2562000c5650c6e201c53f84b71462074c30c868b10262874000802505de01ec03b80f703360b0c04c8dac80430abc04f401f806a01dc000801f089a15940104025806a01dc000801f089a1594268802187b6075200fc5650c66007c17785650336013c0e6823f0492008404f8237039600d403b80f7100e20245188a1b19fa074c2a08a4f0c42143401c80dd037a1b240128ac705462b12027c2ef000201dc07b819b0aca01f40ce8807101e28c43ee8541009e18541b48055103603d203ec01f049208fc04f808312ae0ad44554021813e2734155894c803f007c010819b0aca30ec4038a31101e1f742a0807701ee0004409873500fa020e11f8da480fb013c30886150b860da41f6881b00a9013e1258082804315940cd8c3b10261cd40e6823f013e0a8c00fc565033601dc07b807b1876204c39a880f0fba201c5188541006a293c097804f0072074c28686190a0633f44048a1b036e00044a6895100fa037421589450bfa007c0e581cd049635d415082cd0d9a0094056401f928a30ec40787dd10261cd401086110c2a007c2e180971de9008661d88091436092c6ba82a1059a1b3401080ad958e252c1a0822f0405013e01c82c3049218540e6809706d2013c02a40998aca08ec71b843f039901f61a980ad171901ee01a856507b6280a027c6e305b900d62b28a348003066c2b282ef033a201c408874514621f145278cfd03a615045018035025e143403d82c3000203742158249003e073436681dd05b900060ce88070e8a15945188a0300f6074c28686210336293c09780350a82070440787dd10221f14177807701ee026416182c70336000417e8151038e007c38e818c8003066c027837100fa0dd43db87010e3e1dd406b80e106aa00041b48dda809f013c123409984760262027c097009e035c299835481af0ba427640999d5218541aa83eb0eea1b9402a407b833a201c51881d30c3201dc03d866f140e045c1528b4680f732844b140778aca18e44038a31033615943a28a4f023233f406d807705de150440986df1e1200d406b81d30a1a280c111820f058a0d541c48051013201ec012825881b7066c2b280db07b628d4527407780ee046204cc099172901de0cd85651876201c40982970e8a28c436f8735149e081c03b803501ae01440fd8103046e0552178c5f3005501de2b2819b040e1d145188f0919fa074c2a08a4f0a1a00e4111835501ae08dc03b42ef8aca2bd2162c775195a0dd214bc2490336201c4098a31033e1cd467e8207003e0962111c1fb003e088a08cc565163a221c14b889f0c72201c3a2811915e10a5e58e8887106a22240cd856501aa18cc4428807102620243a28a31143a1cd451e81d31406186416282c3052e19dc04f823b1c6e073458d848d087d08ae1f683750f2906de2b282f082ef0d4c57b86a50bbe12dc757861f09f101961088df700ca08ac0bb81b685d7) (ReplayFast.packedGroup 6 0x1164011c87d116e001c4be4017804e230c7408017114601042b0802d0c5e0d8c1f28049116e3a24554887d1172008c0388051115631cc1248cd28093009c461897d08220f941b180271186196c00b88a30082158401688ad1072092413680070f4628c443e8b9b117239ec6648177096e1a842ef822d1c5605d426583a5076212bc3414041804e230c02088b7005a18fc1d788b103e222f400b88a30062061402484750ef23282024c017114600b40f888bd0062061402088b70c7e0ebc4588b3b0faa1cd411f8cab10f901060168a3b10fa00c412d8139116207c445e801704a6228a016c027118618bc35c86ab00e5009e01688bd004e0ef40f88041009222dc78281ec809300c401688bd004e07c402086b31156106401f85c5002e228c11f8007091a21f433c81c3104222c415487dd1879010601688bd004e10640f8803f077a0dbc01885c5002e228c11f88c50c92010445b82711032208404387dd1172339c45882a9187901061de8f05091500fe2f2856f0915009e00b88a30ac200b445e80310b8a08fc3178027007e18fc3208589116230f43f9804110fa3aac7444041802e228c018823f0b8a00fc2b0802d117a009c31f8589116230f43fa877b0fe628f43fd8a1d07ca01446e18c73115622e42bf8aa904e222da01fc027005a22f40188017114600fc0ab863f0c82096c2c4844b116e22c403888b907f60d4c0328041012a03445f4815c807f009c00b88a30ac200b445e80310b8a08fc4568839118a06742f388ab0c22180c3f888b9009221f4168805f0b1200fc73d811e804f18bc01385e50bde01ce09d88c4804f005c4518561005a22f401885c5047e01cc43e8027118a1acc4558dc3000e1d8445b87dd187a0df44584027805a22f401885c5002e228c11f8649151612dc25e88b919ce22c41af80271cd222da039c02d117a00c42e28017114608fc03988c50c922a2c25e88b919ce03144588027116d01ce01688bd00621acc0628e73115622dc458835f091a0f94042402d8062171400b88a3047e15b40c2802d15221f543e78a1d0e821cd440f8033118a01cc35985e5115607445078a591e06177c4548201114e21f463c858703c20ce2039c017114600c401680731162061454887cf103e1f5450e851b0c820b3c22f887d1b8602960ae809080e7005c4518031030a00b454887cf0fea15b428d823f06c6069c1df863f002e228c2f28033118900b600b88a30ada00c42e2823f0c5e01cc016887d038622c405288ab0032231413b85e50fe630f2052c02d10fa070c45880730bde02e45a3402d802e228c0188185014a22c409c8609086622dc22f88b9091a00b436e8e08814b005c4518031030a15b411f8cab04ee1cb2039c017114600c411f863f075e22c4039887d00a2217400b88a30ada00c411f872d0e5e2b2c3fa8551034e0982039c6410c5e11d405c8e888093109c3178019115639cc0ca8463015d008e359887d002e228c26480a50091005e01188bd0c5e005c4558019118a15f443e80ab00e60edc17b8ae3116e230c05c80ac80e7005c455862f003223142be887d018a008c45e8017115602ac3178019118a15f443e88b700e602b65d688b080e70f9405c88c30d562e6c03988b88157005c455862f003223142be815710f9005e17d8023002e0242017c29b1185008e055802f004606e4461402f8bde13d2011c023005e22da011c0ab0b16381463b8f05015a3bdc01140ad86de10640f884e104f20fd2017c0ab0b163814462866f05f606ec41c848d005e316c62c81671286206440f8821104621f453f879b0fba1f145de8e0d028e02b427280bb864a0532056c3e50c92179c2af8027192a18542e2820f049d02ae2c5862f11560064462857d10fa059c0a28bad152a2b8c458835d116e230c1f2848d0062021612185c50cf210a4410855f0fba32cc0cc405f80be00c203dc635118101b606f822080cb0a340324061913e001c4e0405d911a001c4c3404985ce018409f86a6806336940188049005603244558031009200ac0648d5d118600c4024802b02aa1234317800710fa2e6c45c83fb01c604745f94049806218bc024805d02d2369a02ec04900621acc6d0805d0062001c6da4059921224540038882809303dc02486b90d5601b40c34049817a230c02480bd01ee36940c3806d114e18bc05a80c1017a00c40aa808500f6038c739851d1276193c02c88b6810b207418f84d909d6191c573407b817a22f405e8031116e01ec0e1862f01c624ec327870d103e1e6c3e78155091a02e4606810b0c86154c2da85bd062a02f441c862f01c624ec0b083330a0a0554327870d0172303408586430aa62064518816d081a03c203dc155017228e2036c62f03dd0126317811100f600c46d2804900bb06f44494049806202f445b80b5017a02143fc807b1b4a061c02486ab1e0e02f415d8155064e209450e8f0d04d201b402e8513117901b615d8155064e209450e8f0d0c9e097c40c8751051228c440f80bd017201b4458408580f6031c060887c80f7021401880ab00f6031c45b40ab806202dc45b8085800e369a03dc0f700620084067405d804222f46ae80311b7639cc2c5805d10dd00561248f0316b600543ae406d8f9e146c5d68bab0386233c41e85530a0a210437d85210a3e05c41998266806336944ff80310093)) (q (ReplayFast.packedGroup 6 0x1340cf8256805f005c46088ab0c6a204c36f800d000222dc062801110fa053c07e80d1005a2b7c451402d802e23040068001116e031443e8df511550036455800d1186005c460800300270004456800f8aba00ba006c8ab0006005c460800d118a18d44038a7f10b63c82006c0171182000c0b280010aba22ac45b802d042a17cc2e988490536101c11788a911620d7c0b788b90026229c082800f0019004e1af816f02ca0314009402d8be6048200dc14f04720872001c001116e22ac00b88c1115a20e400188a30c6a204c4048a1d147a006c0f980e31152193c50781f50cee16bc45384831e1a1c3415c88bd04fa0dbc298821f0362108c287401b8006228c455801b115200b415c82bb114e00ec13e402d847600b201dc8ab000222dc0d880108037005c4608635000222b414d88c3000b204c50e823b0aee13ea001c0171182001445e801b0b7a000c01ac0e31bde22a2001c01b000600044558017118222b4017c243021d006e00288bd1156005c46088c303e60a6c12188a90036229c23b82b9005b28bc00b88371181006e1838088800b22ac00b88c1000a230c0f9829b048622a40fe88a70de20222002c3b90a9e000c4558017118222b441c866f000a038c03e88a907be03540d688a6800b0ee41b78001116e14bc2a783c700ee020c21084868007000445b80171182154c2b48575117a078c45840018006006c00080051b4a22aa000c8c500360004013c0e31151000601388ab000e21f400b88c10c6a202451e8813143a000c4618001115a20e43278a0f014e367c04d8e930e1a16bc453838b117a090423e88a3011a3c346a082bf06e9009e6d2801b802e230431a8809147a000c461815d0036001c048401b802e230431a880f0fba202451e8813143a000c4618001115a006c0168027115500b62e28243013601a47498301061209ac1ca8399024e1c643f6815300ea17c474b40278006230c51e815d052a22a200dc0031186005c4608635101228f40ae80050121000e14d8ca10cde07cc4548017118218d44098a1d000627c44534003802e230431a88070f461044650836b118a001c43e866f03e6000423e80810006228c22381ad01d6030407287f902c60462001cca1000e21f40008017118218d44098a1d1942030405a87f91d4610ea000c0231156005c46080030c6a204c50e80011186006c4f88d5c803722a4000802e801b005c460863510262874403874510720aec12f808904e605ac12681250825000e01188ab08220dac46280011186056c003887d002e2304453801b0be6000c45185650c6a201c4048a1b001a22c41af807911720fec2c981910a1635a2001c001118617cc45380231156001c43e815b002e230420880c101d635bc5338159016a13641488adf014603440848abd03d6201c00184b70f46257a00dc0171182229c00088c3004622ac208836b118a001c43e829b115222b431a880914ee286c00d80271aba03ac1fd8d4b1a3a023c1c74027804622ac00b88c1114e0004461829b115218d44098a1d09aa228c0d78d411aba005c46085650c6a202450d80231156001c43e883905ca153415c8185030605f45c8827f04fa22e4068818f03fe0f3200dc017118218d44098a1d09aa20e400d88a3035e350419f401b9aba299c046833f057a01fa006c02311560004461815b08220dac46285f305ea001c43e8461025622e41b083fb00360034045806307e6039c02d8500801b230c2f982f304621a94267800d10920fbc280401b802e086c460400385ea202450d88070f46044c001849d1cce1a9413d84b71c3d000e4048a1b100e1e8c089808a8003006c00b88c104d6006c00b88c1004622ac003887d115a20e401388b9006a229c31a8003100e204c40487450f461cd451e802d0cf219d404d84910c3a192c036838f03462cc406880011146030c0a1840b15d90006000819b04520cfc1248d5301260e8201ac02706c222e401188ab000e21f400b88c1005a118401a85570aca22f405088a2806b008c455841106d6231400b88c1003618c440388090f4628f4507867511520844586818f01a203a459885df1d4100b601188ab08220dac00b88c1003622b44588e7b0ac618c440388090f4628f46648c3f0cf219d404d81310922192c0d14027804622ac003887d0822009c1af802d114e01e41b588c4805b005c46080231156006c45885630c62202451e8a0f1152001c43e88ad107200ec46e4027802e230401188ab0036001c43e8427004e229c31a8809147a283c454880714620d8c20888ad10720dac33c8675118a1244323861903ee13443b883550aba05fc29f853b031e066c2ef88a3013e2ad401a402783be2e440b98b728037006c00b88c104c618d200dc5c5002e230431a88091436006c281861f0a0a22f45248bf48037008c4558017118218d44048a1b10262874403867101c622a424484910b5e001c43e8ddf004e188c132802d082e006c1928333117a14c405a8d0d064500b643e8489092216bc4568839089216dc45e80c1082e02d416f87f8804f1d4401188ab000e21f445681230ffa0fa41fd82b9057622e45c888a680470bec048802304aa230c00b8def1181008e12a87211185005e01388c30c5e005c462801912f9005e016802711863a0400b825b08c6008a00bc02711863a0400b88b108ca) (ReplayFast.packedGroup 6 0x1a44a28a710abe063c746853c80d3117c738402b896600c440f879b103228c43d1894509ea157c4668c8b0c82112c4a683fb06a613e4218818b026200aa028c069012e2cd44a784b300a22512034c09701ee1cac39687a3146228f459a894f0966251403481f1010e02242ef80790352020a03cc4b700f233244a64089929e180c771894c80a301441b1806901ee07340c78087046a07c42ef8a6d129d021e0c7819b1de624244a7813d050219042258cea810b1a1426f40838d420712040c6a5038901fe2f281c480fb1a6c0e2407b85da071202ac6930389013e2bb80548057351c0d540298b6604d2010c49105c5005e324868c802b0dac000400f8002252a002c55f1879000e26781c4800315ec0008017137e000c4b2800f0041000e036802b0006005c4df8015000a270406e80290ebe29dc31c857711ae19fc120402980f6071401585f3122611e2002c017137e24c400a80031426193c07c8674800701ec0e280810052261c040800311ae01f400b89bf0aea01fc4098a1d1dae3c340938735000a09244b2885f00a236c41d085c70002085c027845d014e24c203ec893002e26fc4c385750006235c03f8813143a3c3415c808300fa2452041c9870102005c4df800311ae00142ba807f12ca217c05383e680ff005c31c89be80530bc44e04005802e26fc2ba807b038a259401585f31382001431c4003930e005c4df80150aea18e40018987002e26fc2ba8639101228f400a83b901020dbc4b283e10052035c12080db138216bc2358e93073619e2014c017137e01ec0e282f100fd002600480288007116c0018240810300ac00b82fb004613fa03ec0c104fa09fc0d884ba802f01ec3178017157200aa00bc03100f6005c497802a802f005c51e8aaf0001005e03e88d7002a1d743f98dc3002e224c739898680fb01ec0e2862f0afa11e200ac07b038a0bec4dd807d010226fc070802b125e179400a898707ca020c6284015810226fc03d81c5002a235c2be8bad1125005603e8081137e01ec015892f002a26ec2ad80838c9e0b5200ac081137e01ec0e280150d5600aa00ac9c1010226fc03e89bb0b8201ec0e2802b0bca005446b857d096a224c2328987115e1fcc0008a3d1a05005604089bf00f6071401585e500fa26ec2e082fb01c215b40c28277002a1fcc44981a70386261a040c9bb00fa008c2b4807f9382090c4b2810e80fb01f401889be80fb03d44dd80e30b3624c203dc57b003218bc17d802b0d0a19bc35f407989a2071203bc2fb000201dc05e81b680ef032c4dd4075847609dc57c407380420002038c56d113101be49d806d85320002034c5791289019e40f879b017614ba032c01312a1018e030895680bf01744a2405b850e2532026c945002e255a024c11712a900be01788cc808f031c0004045816e0002020c353021900ee3f18013119a001c5854035891a19e2017c0070fc500b611f86490b8a09c454585610bce20644108a310fba084c30a4009801207f200bc23f0b8a005a013c48d07ca04b2011c2b30001006e0658000802f15e461e4013854a0002008c0bd000100362e081851026202439a8acb01de37742838d7106920692000c0230001000e192880f0fba20443bf8cbf04150006455800d117a00044628027002e230401680030aae203c3ee81368003009c00688bd0b82000445b88ab001a22f40138013002e2304017802d101228f40f388110f8a2b2c00180bf116214142ab88ad0a42147c0c48011069a165c01d80351172110c00d403b800222dc0a78b4e806b13bc27483b3097214aa00dc001116e1014062887d029e395a008c0171182003445e80030a0a155c455802f005a2024565851f064a000445b8027017e22c42a588ab004e003445e8003005a202456582251146000445b801b0022229a00dc8ab002e2304013800d117a000c01785050aae00b44048acb0a4206040c4880f0fba204c50e8001116e22b4062801b10f900be0098027001a22f400188ab000222dc016880710121d145658a3d03ce230c017803511720894451829b002222a406288a701a621f2009c013006a01042418027002e230400688bd000614142ab8001116e22b441c802d100e20245188acb147a0894290851f06e6060419283bb007606841cd849306c622e43d88e7b008a1c9436681970b3a100c6f14041804e005c460800d117a000c28285571156000445680bf005a20245658a3d0a42147c0c4803b87760cd4295876d0f62127c24b4011818a2f9c0084035804e00342e088bc805b005c03d4013802e23045e880131186196c00088b7001a22f44558003002e2304013846b090600b4202862d005e02fc4588443044e143a017c16f08820a0c1af40139156000c00b88c10026009a016c46f08e2000c00688bd0a0a005c46087fd0f4611b41c880270aae000441c88b909f218c4217880901522b2c2e085210a3e06240c085ba804f07cc00688bd0b7a005c4608003001a22f42ab8a0d0c9e009a006c017118200340168067118616bc01a402d801a22ac00b88c1000600b44628635100e29fc071885b115100b600688ab000222dc0168513002100b600088b70db6004403780990139003601788a7002e2304455863510261b7c403800d0006000445b88ad018a0044016887d02da228c0a7817b020603f44588563008e))) (q (q (ReplayFast.packedGroup 5 0x2e42de800d0c72204c4048811101e1cd450d8a3d00421f143ee80371b3207a41388e2f00ae18440fb838f0dc6013c10c83a702a213a40998a4a803b06142e0856d091a09dc03a81e7008604b4396882502920f8c07781cf0e82085c00e8204808300ac024402f8ad2014a005c013001500360188d8c8017006c017801100a6003c03980071a9a00340058b530c9e195a005c0071a9a172c44e807f08363acc121864100ba112c5d782870faa002c1a18517143a220c13783008017001c6a681bb001616f40a5805d083615ac1958baf02c21f2c020893a805f008c0298da112ae172c1708066803f007c007400d80220034017887e801b0034008805300e601441658d4d0097001c019400d9c860044029805100e6221c4a0884b012e00cc2b881851d7e1fd405885cb179618e426988071026202400687450dbe1cd45d1804b038e37741e7832101fd0146008806700460144030c01b00c10146008806700e600cc029800700e20142023c0470999019e015895480a3061411d80510faa20940944051943a0a14184404180f6014413e80d1031e0102032c55d0bce2af461280b080a701dc032405180f609fa00ac01b002901360358001800e000201cc00700360002001c003007100ce00d800e80572884018802b00660ef41b7804d1942255c2e2806700690136019802b00d100ce0158ca10122255c3278033128a10cc304894d181a117a019cdff12a100b60238802805700b4019802b006201342278e71119a014c65189570b8a00d440f87cf044a0142029c2d3005501364a683fb006600c401189570b8a03b2016c033005a014c4a6402d806600ac01889411096113c738802d119900ce015845f006639c44664033809a00ac22f80310066014619b8950809b00ac22f894f0c8100ae03c8087009a253c01584f51199013604380790062104402880851942255c026848d03921fca01cc08300720202028cf17129a11a40288c55119901464a28353030e00c44bc877b0c821fd4651804c8057328401889570b8a021c0c3802b00a102160438079128a157c0c380311096233427a808519460f944ab85c5091a00d42148091103e208c11982450c9e1e6c3e28e1d177a17840a383d2810f01e44a289511b0e253404280b91c8502164a7860280f32514018807912a217045d780870f9e207c3fa8bf90c8217ac59a895680f301e427a808919420212044c0310bd6255c2e2802b1669021e2e08baf0f961f3c51887f517be2fe4685402d805a390a03cc8cd0062025c01189450abe29a44ab4069877a07c401f8642805700c478b881f0f362064518802b129e179c64588cd0b16) (ReplayFast.packedGroup 4 0x41a005c0070aba19242e28a0a8013001c2e2855d0c9215642f380651b3e183c16b82d9048a08aa003c023004200743178033005e190c31f8013002a001c0608ecf08a20e3402a807d00161364059827e800f006c0178013001e00840158007005a002401d801d0c8618fc01f803100c6017c1568026805b008401781c300260064240802c805f0044010801b006218bc009802b00c601645b6806e801300f40d68009005e33b2023c2c1187d00f628c803c8043011c011801b00420044024402d808200b2024c01b002601cc2e2800f1bde01b40488007110900860098020808f006c4df801305922552005c37f001500f601e800a807f00fc00540098012002a021c9a5001500de27a800a80670dbc005402f87ae002a00ec3bd00150066673800b801601ca00ac01900cd002e00a800b005e0072005c00b0032004c033401d8016159c02940158026002c00a8e428017004c01180730016014c00e8037002201842e5826b00650076033801d0376002c029804304a2004400d800f00b2018c05c805d0a8e2f9c02040438036019c039824300a6170400780070022227c5b4806e803b008c00e4041808a011a00ec01d009600da00ec01d1632031400e40378082002a00ec05300162c2c020800f003a00860088062803b09242b6848d003a)) (q (ReplayFast.packedGroup 3 0x1600980070016003400d8243001e171401a88210fba005c002805e802f004c00d800f002a002c000800d0b8a00d440f879b113a30141fd801900b5003600a800d0072002a00ac01b001600040248d4c8017004c003802b12aa157401189570c66202451e80a51b4d002600982eb0072004c00f82eb0036003c0138013000e00542ae8631101e1f744048a3d100e29fc3d1884b0bce192400580650042005c0ae85fd003a091426282db0236002200fc0130036013400f40278046018a001c007075a000a012c7a30526011c76a4021800e17143248065189e009462f8233048a04cc2368375098d0076003820d041e) (q (ReplayFast.packedGroup 2 0x1400d800f0002222444e8d4d00fe090c08a803700be21fc3698029002e016c1a9831700062214327815d1c3620641f08024800701140058041002e002400280150036000444e807f0b7e010c001840e802f001400a800b0036000444e800900fe180a002c0130036005c0028062802f002c00d80011979) (ReplayFast.packedGroup 0 0x88013000e00240058015001a)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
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
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h28 h44 h56 h58 h59 h64 h74 h90 h94 h122 h123
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u89 := (R u94 (R u90 (R u74 Z1320 74) 90) 94)
  have u92 := (R u94 (R u90 (R u74 Z1326 74) 90) 94)
  have u82 := (R u94 (R u90 (R u74 Z1331 74) 90) 94)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478461 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3837,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1098 u30 30),(R u57 Z2076 57),(R u56 Z2863 56)⟩,⟨⟨(R u71 Z321 71),Z3941,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2325,(R u94 Z3200 94)⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4014,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2487,Z3427⟩,⟨⟨Z871,Z4102,Z871,Z871⟩,Z1861,Z2677,Z3660⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3877,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u71 Z1165 71),(R u74 Z2152 74),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z369 71),Z3959,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u94 Z1536 94),Z2367,(R Z3258 u123 123)⟩,⟨⟨(R u94 (R u74 Z697 74) 94),Z4048,(R u94 (R u74 Z697 74) 94),(R u94 (R u74 Z697 74) 94)⟩,(R u101 (R u65 Z1703 65) 101),(R Z2563 u58 58),Z3496⟩,⟨⟨Z938,Z4119,Z938,Z938⟩,(R u101 Z1891 101),(R u37 Z2719 37),Z3715⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3902,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1196,Z2250,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨(R u90 (R u74 Z480 74) 90),(R Z3977 u14 14),(R u90 (R u74 Z480 74) 90),(R u90 (R u74 Z480 74) 90)⟩,Z1557,Z2392,(R Z3314 u120 120)⟩,⟨⟨(R u71 Z751 71),Z4065,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1752,(R Z2619 u59 59),Z3534⟩,⟨⟨Z976,Z4138,Z976,Z976⟩,(R u37 Z1913 37),(R u56 Z2766 56),Z3760⟩⟩,⟨⟨⟨Z184,Z3922,Z184,Z184⟩,(R u57 Z1250 57),Z2267,(R u121 Z3138 121)⟩,⟨⟨Z515,Z3996,Z515,Z515⟩,Z1580,Z2437,Z3351⟩,⟨⟨Z801,Z4083,Z801,Z801⟩,Z1817,(R u56 Z2654 56),Z3617⟩,⟨⟨Z1023,Z4157,Z1023,Z1023⟩,(R u56 Z2023 56),(R u56 Z2807 56),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3859,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u94 Z1117 94),(R u121 Z2100 121),(R u56 Z2871 56)⟩,⟨⟨(R u71 Z332 71),Z3946,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1469 u30 30),Z2335,Z3231⟩,⟨⟨(R u74 Z576 74),Z4035,(R u74 Z576 74),(R u74 Z576 74)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u57 Z2497 57),Z3436⟩,⟨⟨Z883,Z4106,Z883,Z883⟩,Z1868,Z2687,Z3666⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3881,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u71 Z1172 71),Z2183,(R u121 Z2940 121)⟩,⟨⟨(R u1 Z401 1),(R Z3964 u14 14),(R u1 Z401 1),(R u1 Z401 1)⟩,(R u94 Z1540 94),Z2372,(R Z3263 u123 123)⟩,⟨⟨(R u7 Z714 7),Z4052,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1724,Z2579,Z3506⟩,⟨⟨Z947,Z4123,Z947,Z947⟩,(R u101 Z1898 101),(R u101 Z2740 101),Z3721⟩⟩,⟨⟨⟨Z157,Z3908,Z157,Z157⟩,(R u56 Z1200 56),Z2254,(R u57 Z3106 57)⟩,⟨⟨(R u74 Z484 74),Z3982,(R u74 Z484 74),(R u74 Z484 74)⟩,Z1562,Z2406,Z3319⟩,⟨⟨Z768,Z4069,Z768,Z768⟩,Z1757,(R Z2641 u123 123),Z3575⟩,⟨⟨Z993,Z4142,Z993,Z993⟩,(R u101 Z1939 101),Z2770,Z3764⟩⟩,⟨⟨⟨Z188,Z3926,Z188,Z188⟩,Z1341,Z2271,(R u121 Z3149 121)⟩,⟨⟨Z525,Z4001,Z525,Z525⟩,Z1590,(R (R Z2458 u44 44) u64 64),Z3373⟩,⟨⟨Z808,Z4087,Z808,Z808⟩,Z1825,(R u56 Z2658 56),Z3632⟩,⟨⟨(R Z1044 u5 5),Z4165,(R Z1044 u5 5),(R Z1044 u5 5)⟩,(R u56 Z2030 56),(R u56 Z2813 56),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3863,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1139 7),Z2117,(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R u7 Z336 7),Z3950,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u94 Z1475 94),Z2346,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u74 Z587 74),Z4039,(R u74 Z587 74),(R u74 Z587 74)⟩,(R Z1657 u92 92),(R u121 Z2519 121),Z3445⟩,⟨⟨Z918,Z4111,Z918,Z918⟩,(R u37 Z1875 37),(R Z2694 u120 120),Z3690⟩⟩,⟨⟨⟨Z88,Z3885,Z88,Z88⟩,Z1184,(R (R Z2194 u44 44) u59 59),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z424 65),(R Z3968 u14 14),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u94 (R u90 Z1544 90) 94),Z2378,Z3296⟩,⟨⟨(R u7 Z723 7),Z4056,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1729,(R (R Z2592 u82 82) u122 122),Z3512⟩,⟨⟨Z958,Z4129,Z958,Z958⟩,Z1905,(R u56 Z2754 56),Z3745⟩⟩,⟨⟨⟨Z161,Z3913,Z161,Z161⟩,Z1209,Z2258,(R u57 Z3116 57)⟩,⟨⟨Z493,Z3987,Z493,Z493⟩,Z1566,Z2414,Z3325⟩,⟨⟨Z778,Z4073,Z778,Z778⟩,Z1765,(R Z2646 u123 123),Z3589⟩,⟨⟨Z1002,Z4147,Z1002,Z1002⟩,(R u37 (R u7 Z1973 7) 37),Z2778,Z3780⟩⟩,⟨⟨⟨Z285,Z3933,Z285,Z285⟩,(R (R Z1363 u28 28) u59 59),(R u37 Z2284 37),Z3166⟩,⟨⟨Z538,Z4005,Z538,Z538⟩,Z1595,Z2464,Z3385⟩,⟨⟨(R u1 Z817 1),Z4091,(R u1 Z817 1),(R u1 Z817 1)⟩,(R Z1839 u44 44),Z2662,Z3645⟩,⟨Z1054,Z2050,Z2832,Z3826⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3873,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1148 7),(R (R Z2142 u10 10) u58 58),(R u57 Z2923 57)⟩,⟨⟨(R u7 Z342 7),Z3954,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u94 (R u90 Z1532 90) 94),Z2356,Z3245⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z4043,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,(R u37 (R u1 Z1677 1) 37),(R u121 Z2532 121),Z3472⟩,⟨⟨Z924,Z4115,Z924,Z924⟩,(R u37 Z1885 37),(R u37 Z2703 37),Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3897 u14 14),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u56 Z1191 56),(R Z2217 u123 123),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u74 Z473 74),(R Z3972 u14 14),(R u74 Z473 74),(R u74 Z473 74)⟩,Z1553,Z2383,Z3303⟩,⟨⟨(R u71 Z742 71),Z4060,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1737,Z2613,Z3522⟩,⟨⟨Z969,Z4133,Z969,Z969⟩,(R u37 Z1909 37),Z2760,Z3756⟩⟩,⟨⟨⟨Z179,Z3918,Z179,Z179⟩,Z1225,Z2263,(R u57 Z3124 57)⟩,⟨⟨Z500,Z3991,Z500,Z500⟩,Z1572,Z2427,Z3333⟩,⟨⟨Z791,Z4078,Z791,Z791⟩,Z1791,Z2650,Z3613⟩,⟨⟨(R (R Z1018 u82 82) u92 92),Z4152,(R (R Z1018 u82 82) u92 92),(R (R Z1018 u82 82) u92 92)⟩,(R u101 (R u71 Z1999 71) 101),Z2797,Z3786⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3937,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1384,(R u101 Z2304 101),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z551,Z4009,Z551,Z551⟩,Z1603,Z2483,Z3401⟩,⟨⟨(R u65 Z853 65),Z4098,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1845,(R u56 Z2666 56),Z3653⟩,⟨Z1076,Z2064,(R Z2855 u120 120),Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3841,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1100 u30 30),(R u57 Z2080 57),(R u56 Z2865 56)⟩,⟨⟨(R u71 Z322 71),Z3943,(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R Z1392 u92 92) u123 123),Z2329,(R Z3205 u122 122)⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),Z4015,(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2488,Z3432⟩,⟨⟨Z876,Z4103,Z876,Z876⟩,Z1865,Z2681,Z3661⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3878,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u71 Z1167 71),(R u74 Z2158 74),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z370 71),(R Z3960 u14 14),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u94 (R u90 Z1537 90) 94),Z2369,(R Z3259 u123 123)⟩,⟨⟨(R u7 Z707 7),Z4049,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u101 (R u65 Z1704 65) 101),(R Z2565 u58 58),Z3500⟩,⟨⟨Z940,Z4120,Z940,Z940⟩,(R u101 Z1892 101),Z2722,Z3716⟩⟩,⟨⟨⟨Z141,Z3905,Z141,Z141⟩,(R u56 Z1197 56),Z2251,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R u74 Z481 74),(R Z3978 u14 14),(R u74 Z481 74),(R u74 Z481 74)⟩,Z1558,Z2394,(R Z3316 u120 120)⟩,⟨⟨Z758,Z4066,Z758,Z758⟩,Z1753,Z2626,Z3545⟩,⟨⟨Z977,Z4139,Z977,Z977⟩,(R u37 Z1914 37),(R u56 Z2767 56),Z3761⟩⟩,⟨⟨⟨Z185,Z3923,Z185,Z185⟩,(R u57 Z1251 57),Z2268,(R u121 Z3142 121)⟩,⟨⟨Z519,Z3997,Z519,Z519⟩,Z1584,Z2439,Z3353⟩,⟨⟨Z802,Z4084,Z802,Z802⟩,Z1818,Z2655,Z3618⟩,⟨⟨Z1025,Z4159,Z1025,Z1025⟩,(R u56 Z2025 56),(R u56 Z2808 56),Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3860,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1125 u82 82),(R u121 Z2102 121),(R u56 Z2872 56)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3947,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1470 u30 30),Z2340,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z577,Z4036,Z577,Z577⟩,(R u94 Z1634 94),(R u57 Z2499 57),Z3437⟩,⟨⟨(R Z885 u26 26),Z4107,(R Z885 u26 26),(R Z885 u26 26)⟩,Z1869,Z2688,Z3668⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3882,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R u71 Z1174 71),Z2188,(R u121 Z2942 121)⟩,⟨⟨(R u1 Z405 1),(R Z3965 u14 14),(R u1 Z405 1),(R u1 Z405 1)⟩,(R u94 Z1541 94),Z2373,Z3291⟩,⟨⟨(R u7 Z716 7),Z4053,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1726,(R Z2588 u122 122),Z3508⟩,⟨⟨Z948,Z4126,Z948,Z948⟩,(R u101 Z1899 101),(R u101 Z2742 101),Z3722⟩⟩,⟨⟨⟨Z158,Z3909,Z158,Z158⟩,(R u56 Z1201 56),Z2255,(R u57 Z3110 57)⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z3983,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,Z1563,Z2408,Z3321⟩,⟨⟨Z775,Z4070,Z775,Z775⟩,Z1758,(R Z2642 u123 123),Z3577⟩,⟨⟨(R Z994 u28 28),Z4144,(R Z994 u28 28),(R Z994 u28 28)⟩,Z1958,Z2771,Z3775⟩⟩,⟨⟨⟨Z189,Z3927,Z189,Z189⟩,Z1352,Z2276,(R u121 Z3150 121)⟩,⟨⟨Z529,Z4002,Z529,Z529⟩,Z1591,(R Z2459 u64 64),Z3380⟩,⟨⟨Z810,Z4088,Z810,Z810⟩,Z1830,(R u56 Z2659 56),Z3633⟩,⟨⟨(R Z1046 u5 5),Z4166,(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R u56 Z2031 56),(R u56 Z2815 56),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3864,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1141 7),(R (R Z2138 u44 44) u58 58),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u7 Z339 7),Z3951,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1499 u89 89),(R Z2351 u14 14),Z3239⟩,⟨⟨(R Z597 u92 92),Z4040,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1659,(R u121 Z2523 121),Z3446⟩,⟨⟨Z919,Z4112,Z919,Z919⟩,(R u37 Z1876 37),(R Z2696 u120 120),Z3691⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3886,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u56 Z1186 56),(R (R Z2195 u44 44) u59 59),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z428 65),(R Z3969 u14 14),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u94 (R u90 Z1545 90) 94),Z2380,Z3297⟩,⟨⟨(R u7 Z725 7),Z4057,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1732,(R (R Z2593 u82 82) u122 122),Z3514⟩,⟨⟨Z961,Z4130,Z961,Z961⟩,(R u37 Z1906 37),(R u56 Z2755 56),Z3746⟩⟩,⟨⟨⟨Z162,Z3914,Z162,Z162⟩,Z1213,Z2259,(R u57 Z3117 57)⟩,⟨⟨Z496,Z3988,Z496,Z496⟩,Z1568,Z2415,Z3327⟩,⟨⟨(R Z780 u14 14),Z4074,(R Z780 u14 14),(R Z780 u14 14)⟩,Z1773,Z2647,Z3591⟩,⟨⟨Z1003,Z4148,Z1003,Z1003⟩,(R u37 (R u7 Z1974 7) 37),Z2784,Z3782⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3934,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R Z1364 u28 28) u59 59),(R u37 Z2285 37),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z540,Z4006,Z540,Z540⟩,Z1597,Z2469,Z3386⟩,⟨⟨(R u1 Z823 1),Z4092,(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z1842 u44 44),Z2663,Z3647⟩,⟨(R Z1072 u69 69),Z2055,Z2843,Z3827⟩⟩⟩,⟨⟨⟨⟨Z35,Z3874,Z35,Z35⟩,(R u7 Z1149 7),(R (R (R Z2143 u10 10) u44 44) u58 58),(R u57 Z2924 57)⟩,⟨⟨(R u7 Z343 7),Z3955,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u94 (R u90 Z1533 90) 94),Z2361,Z3246⟩,⟨⟨(R (R Z623 u5 5) u14 14),Z4044,(R (R Z623 u5 5) u14 14),(R (R Z623 u5 5) u14 14)⟩,(R u37 (R u1 Z1678 1) 37),Z2541,Z3488⟩,⟨⟨Z926,Z4116,Z926,Z926⟩,(R u37 (R Z1888 u5 5) 37),(R u37 Z2710 37),Z3710⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3898 u14 14),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1193,(R Z2219 u123 123),Z3095⟩,⟨⟨(R u90 (R u74 Z476 74) 90),(R Z3973 u14 14),(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,Z1554,Z2385,Z3309⟩,⟨⟨(R u71 Z746 71),Z4062,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1749,(R Z2615 u59 59),Z3524⟩,⟨⟨Z970,Z4134,Z970,Z970⟩,(R u37 Z1910 37),Z2762,Z3757⟩⟩,⟨⟨⟨Z180,Z3919,Z180,Z180⟩,(R Z1232 u120 120),Z2264,(R u121 Z3132 121)⟩,⟨⟨Z503,Z3992,Z503,Z503⟩,Z1574,Z2430,Z3335⟩,⟨⟨Z795,Z4079,Z795,Z795⟩,Z1799,Z2651,Z3614⟩,⟨⟨(R (R Z1020 u82 82) u92 92),Z4153,(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,(R u101 (R u71 Z2000 71) 101),Z2798,Z3787⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3938,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R Z1388 u89 89) u92 92),(R u101 Z2313 101),(R u94 Z3188 94)⟩,⟨⟨(R (R Z567 u10 10) u28 28),Z4010,(R (R Z567 u10 10) u28 28),(R (R Z567 u10 10) u28 28)⟩,Z1606,Z2484,Z3403⟩,⟨⟨(R (R Z859 u82 82) u89 89),Z4099,(R (R Z859 u82 82) u89 89),(R (R Z859 u82 82) u89 89)⟩,Z1847,Z2667,Z3654⟩,⟨Z1080,(R u57 Z2067 57),(R Z2856 u120 120),Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3854,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z1102 u30 30),(R u121 Z2093 121),(R u56 Z2866 56)⟩,⟨⟨(R u71 Z330 71),Z3944,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z1393 u89 89) u123 123),Z2330,Z3211⟩,⟨⟨(R u74 Z573 74),Z4016,(R u74 Z573 74),(R u74 Z573 74)⟩,(R (R Z1630 u30 30) u64 64),(R u57 Z2490 57),Z3433⟩,⟨⟨Z877,Z4104,Z877,Z877⟩,Z1866,Z2682,Z3663⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3879,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u71 Z1169 71),(R Z2164 u122 122),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z386,(R Z3961 u14 14),Z386,Z386⟩,(R u94 (R u90 Z1538 90) 94),Z2370,(R Z3260 u123 123)⟩,⟨⟨(R u7 Z710 7),Z4050,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1712,(R Z2567 u58 58),Z3501⟩,⟨⟨Z943,Z4121,Z943,Z943⟩,(R u101 Z1895 101),(R u101 Z2729 101),Z3718⟩⟩,⟨⟨⟨Z155,Z3906,Z155,Z155⟩,(R u56 Z1198 56),Z2252,(R (R Z3104 u92 92) u122 122)⟩,⟨⟨(R u90 (R u74 Z482 74) 90),(R Z3979 u14 14),(R u90 (R u74 Z482 74) 90),(R u90 (R u74 Z482 74) 90)⟩,Z1559,Z2401,Z3317⟩,⟨⟨Z764,Z4067,Z764,Z764⟩,Z1754,Z2627,Z3572⟩,⟨⟨Z980,Z4140,Z980,Z980⟩,(R u101 Z1934 101),(R u56 Z2768 56),Z3762⟩⟩,⟨⟨⟨Z186,Z3924,Z186,Z186⟩,(R u57 Z1253 57),Z2269,(R u121 Z3143 121)⟩,⟨⟨Z522,Z3998,Z522,Z522⟩,Z1585,Z2450,Z3359⟩,⟨⟨Z804,Z4085,Z804,Z804⟩,Z1819,Z2656,Z3619⟩,⟨⟨Z1028,Z4160,Z1028,Z1028⟩,(R u56 Z2028 56),(R u56 Z2810 56),Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1135 7),(R u121 Z2106 121),(R u56 Z2875 56)⟩,⟨⟨Z334,Z3948,Z334,Z334⟩,(R Z1471 u30 30),Z2341,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z579,Z4037,Z579,Z579⟩,(R u94 Z1636 94),(R u57 Z2503 57),Z3439⟩,⟨⟨(R Z889 u26 26),Z4108,(R Z889 u26 26),(R Z889 u26 26)⟩,Z1870,Z2689,Z3670⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3883,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u71 Z1175 71),(R (R Z2191 u44 44) u59 59),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123)⟩,⟨⟨(R Z410 u10 10),(R Z3966 u14 14),(R Z410 u10 10),(R Z410 u10 10)⟩,(R u94 Z1542 94),Z2374,Z3293⟩,⟨⟨(R u7 Z720 7),Z4054,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1727,(R (R Z2589 u82 82) u122 122),Z3509⟩,⟨⟨Z952,Z4127,Z952,Z952⟩,(R u101 Z1901 101),(R u101 Z2746 101),Z3724⟩⟩,⟨⟨⟨Z159,Z3910,Z159,Z159⟩,(R u56 Z1202 56),Z2256,(R u57 Z3111 57)⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z3984,(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,Z1564,Z2409,Z3322⟩,⟨⟨Z776,Z4071,Z776,Z776⟩,Z1760,(R Z2644 u123 123),Z3578⟩,⟨⟨(R Z995 u28 28),Z4145,(R Z995 u28 28),(R Z995 u28 28)⟩,(R u37 (R u7 Z1962 7) 37),Z2772,Z3776⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z3928,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,Z1355,(R u37 Z2278 37),Z3155⟩,⟨⟨Z531,Z4003,Z531,Z531⟩,Z1592,(R (R Z2460 u44 44) u64 64),Z3382⟩,⟨⟨Z811,Z4089,Z811,Z811⟩,Z1831,(R u56 Z2660 56),Z3635⟩,⟨⟨(R Z1049 u5 5),Z4167,(R Z1049 u5 5),(R Z1049 u5 5)⟩,Z2033,Z2817,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1143 7),(R (R (R Z2140 u10 10) u44 44) u58 58),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R u7 Z340 7),Z3952,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u94 (R u90 Z1527 90) 94),(R Z2353 u14 14),Z3240⟩,⟨⟨Z612,Z4041,Z612,Z612⟩,(R u37 (R u1 Z1666 1) 37),(R u121 Z2525 121),Z3449⟩,⟨⟨Z921,Z4113,Z921,Z921⟩,(R u37 Z1879 37),(R Z2698 u120 120),Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3895,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1187,Z2203,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u90 (R u74 Z469 74) 90),(R Z3970 u14 14),(R u90 (R u74 Z469 74) 90),(R u90 (R u74 Z469 74) 90)⟩,(R u94 Z1546 94),Z2381,Z3300⟩,⟨⟨(R u71 Z736 71),Z4058,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1734,Z2594,Z3515⟩,⟨⟨Z964,Z4131,Z964,Z964⟩,(R u37 Z1907 37),(R u56 Z2757 56),Z3752⟩⟩,⟨⟨⟨Z163,Z3915,Z163,Z163⟩,Z1219,Z2260,(R u57 Z3118 57)⟩,⟨⟨Z497,Z3989,Z497,Z497⟩,Z1569,Z2418,Z3328⟩,⟨⟨(R Z782 u14 14),Z4076,(R Z782 u14 14),(R Z782 u14 14)⟩,Z1787,(R u56 Z2648 56),Z3596⟩,⟨⟨Z1006,Z4150,Z1006,Z1006⟩,(R u101 (R u71 Z1988 71) 101),Z2786,Z3783⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3935,(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R Z1365 u28 28) u59 59),(R u37 Z2287 37),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z541,Z4007,Z541,Z541⟩,Z1598,Z2471,Z3388⟩,⟨⟨(R u1 Z825 1),Z4094,(R u1 Z825 1),(R u1 Z825 1)⟩,(R Z1843 u44 44),(R u56 Z2664 56),Z3651⟩,⟨(R Z1073 u69 69),(R Z2058 u120 120),Z2847,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3875,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u71 Z1158 71),Z2145,(R u57 Z2925 57)⟩,⟨⟨(R u7 Z344 7),Z3957,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u94 Z1534 94),Z2362,Z3247⟩,⟨⟨(R Z647 u69 69),Z4045,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u101 (R u65 Z1692 65) 101),Z2560,Z3489⟩,⟨⟨Z932,Z4117,Z932,Z932⟩,(R u101 Z1889 101),(R u37 Z2714 37),Z3712⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3899,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1194,(R Z2220 u123 123),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u90 (R u74 Z478 74) 90),(R Z3974 u14 14),(R u90 (R u74 Z478 74) 90),(R u90 (R u74 Z478 74) 90)⟩,Z1555,Z2388,(R Z3311 u120 120)⟩,⟨⟨(R u71 Z748 71),Z4063,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1750,(R Z2616 u59 59),Z3527⟩,⟨⟨Z971,Z4135,Z971,Z971⟩,(R u37 Z1911 37),(R u56 Z2764 56),Z3758⟩⟩,⟨⟨⟨Z181,Z3920,Z181,Z181⟩,(R Z1233 u120 120),Z2265,(R u121 Z3136 121)⟩,⟨⟨Z509,Z3993,Z509,Z509⟩,Z1577,Z2432,Z3337⟩,⟨⟨Z796,Z4080,Z796,Z796⟩,Z1813,(R u56 Z2652 56),Z3615⟩,⟨⟨(R Z1021 u92 92),Z4155,(R Z1021 u92 92),(R Z1021 u92 92)⟩,Z2011,(R Z2803 u120 120),Z3789⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z3939 u14 14),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),(R u101 Z2316 101),(R u94 Z3193 94)⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),Z4011,(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,Z1614,Z2485,Z3424⟩,⟨⟨Z865,Z4100,Z865,Z865⟩,Z1854,Z2675,Z3656⟩,⟨Z1083,(R u57 Z2070 57),(R u56 Z2860 56),Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3858,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u94 Z1104 94),(R u121 Z2096 121),(R u56 Z2869 56)⟩,⟨⟨(R u71 Z331 71),Z3945,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1447,Z2332,Z3225⟩,⟨⟨(R u74 Z574 74),Z4034,(R u74 Z574 74),(R u74 Z574 74)⟩,(R (R Z1631 u28 28) u64 64),(R u57 Z2493 57),Z3434⟩,⟨⟨Z880,Z4105,Z880,Z880⟩,Z1867,Z2683,Z3665⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3880,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R u71 Z1171 71),Z2170,(R u121 Z2939 121)⟩,⟨⟨(R u1 Z398 1),(R Z3963 u14 14),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u94 (R u90 Z1539 90) 94),Z2371,(R Z3262 u123 123)⟩,⟨⟨(R u7 Z713 7),Z4051,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1723,Z2573,Z3505⟩,⟨⟨Z945,Z4122,Z945,Z945⟩,(R u101 Z1896 101),(R u101 Z2736 101),Z3719⟩⟩,⟨⟨⟨Z156,Z3907,Z156,Z156⟩,Z1199,Z2253,Z3105⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z3980,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,Z1560,Z2404,Z3318⟩,⟨⟨Z765,Z4068,Z765,Z765⟩,Z1755,Z2630,Z3574⟩,⟨⟨(R Z992 u28 28),Z4141,(R Z992 u28 28),(R Z992 u28 28)⟩,(R u101 Z1937 101),(R u56 Z2769 56),Z3763⟩⟩,⟨⟨⟨Z187,Z3925,Z187,Z187⟩,(R u57 Z1254 57),Z2270,(R u121 Z3144 121)⟩,⟨⟨Z523,Z4000,Z523,Z523⟩,Z1586,(R (R Z2456 u44 44) u64 64),Z3372⟩,⟨⟨Z807,Z4086,Z807,Z807⟩,Z1824,Z2657,Z3620⟩,⟨⟨Z1032,Z4161,Z1032,Z1032⟩,Z2029,(R u56 Z2811 56),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3862,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1137 7),Z2112,(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R u7 Z335 7),Z3949,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1472 u30 30),Z2343,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z581,Z4038,Z581,Z581⟩,Z1641,(R u121 Z2516 121),Z3443⟩,⟨⟨Z917,Z4109,Z917,Z917⟩,(R u37 Z1873 37),Z2693,Z3689⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3884,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z1182,(R (R Z2193 u44 44) u59 59),Z3052⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z3967 u14 14),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,(R u94 (R u90 Z1543 90) 94),Z2377,Z3294⟩,⟨⟨(R u7 Z722 7),Z4055,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1728,(R (R Z2591 u82 82) u122 122),Z3510⟩,⟨⟨Z954,Z4128,Z954,Z954⟩,(R u101 (R Z1904 u69 69) 101),Z2753,Z3742⟩⟩,⟨⟨⟨Z160,Z3912,Z160,Z160⟩,Z1203,Z2257,(R u57 Z3112 57)⟩,⟨⟨(R u74 Z488 74),Z3985,(R u74 Z488 74),(R u74 Z488 74)⟩,Z1565,Z2411,Z3324⟩,⟨⟨Z777,Z4072,Z777,Z777⟩,Z1761,(R Z2645 u123 123),Z3579⟩,⟨⟨(R Z996 u28 28),Z4146,(R Z996 u28 28),(R Z996 u28 28)⟩,(R u37 (R u7 Z1971 7) 37),Z2773,Z3778⟩⟩,⟨⟨⟨Z284,Z3930,Z284,Z284⟩,Z1358,(R u37 Z2281 37),Z3158⟩,⟨⟨Z535,Z4004,Z535,Z535⟩,Z1594,(R (R Z2461 u44 44) u64 64),Z3384⟩,⟨⟨(R u1 Z814 1),Z4090,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1834,Z2661,Z3644⟩,⟨Z1050,Z2048,Z2824,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3868,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1146 7),(R (R (R Z2141 u10 10) u44 44) u58 58),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨(R u7 Z341 7),Z3953,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u94 (R u90 Z1531 90) 94),(R Z2354 u14 14),Z3241⟩,⟨⟨Z618,Z4042,Z618,Z618⟩,(R u37 (R u1 Z1672 1) 37),(R u121 Z2529 121),Z3469⟩,⟨⟨Z922,Z4114,Z922,Z922⟩,(R u37 Z1880 37),Z2700,Z3707⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3896,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u56 Z1189 56),Z2205,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R Z3971 u14 14),(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,(R u94 Z1550 94),Z2382,Z3302⟩,⟨⟨(R u71 Z739 71),Z4059,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1735,Z2607,Z3519⟩,⟨⟨Z966,Z4132,Z966,Z966⟩,(R u37 Z1908 37),Z2758,Z3754⟩⟩,⟨⟨⟨Z164,Z3916,Z164,Z164⟩,Z1220,Z2261,(R u57 Z3123 57)⟩,⟨⟨Z499,Z3990,Z499,Z499⟩,Z1571,Z2420,Z3331⟩,⟨⟨Z790,Z4077,Z790,Z790⟩,Z1788,Z2649,Z3610⟩,⟨⟨(R (R Z1017 u82 82) u92 92),Z4151,(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,(R u101 (R u71 Z1997 71) 101),Z2796,Z3784⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3936,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R Z1366 u28 28) u59 59),(R u37 Z2291 37),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z546,Z4008,Z546,Z546⟩,Z1600,Z2482,Z3390⟩,⟨⟨(R u65 Z849 65),Z4097,(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z1844 u44 44),(R u56 Z2665 56),Z3652⟩,⟨(R Z1075 u69 69),(R Z2061 u120 120),Z2850,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3876,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u71 Z1161 71),(R u74 Z2147 74),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z366 71),Z3958,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u94 Z1535 94),Z2366,Z3251⟩,⟨⟨(R u94 (R u74 Z690 74) 94),Z4047,(R u94 (R u74 Z690 74) 94),(R u94 (R u74 Z690 74) 94)⟩,(R u101 (R u65 Z1698 65) 101),(R Z2562 u58 58),Z3495⟩,⟨⟨Z935,Z4118,Z935,Z935⟩,(R u101 Z1890 101),(R u37 Z2716 37),Z3713⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3901,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u56 Z1195 56),(R Z2221 u123 123),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨(R u74 Z479 74),(R Z3975 u14 14),(R u74 Z479 74),(R u74 Z479 74)⟩,Z1556,Z2389,(R Z3312 u120 120)⟩,⟨⟨(R u71 Z749 71),Z4064,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1751,(R Z2618 u59 59),Z3528⟩,⟨⟨Z973,Z4137,Z973,Z973⟩,(R u37 Z1912 37),(R u56 Z2765 56),Z3759⟩⟩,⟨⟨⟨Z183,Z3921,Z183,Z183⟩,(R u57 Z1248 57),Z2266,(R u121 Z3137 121)⟩,⟨⟨Z512,Z3994,Z512,Z512⟩,Z1579,Z2435,Z3339⟩,⟨⟨Z799,Z4082,Z799,Z799⟩,Z1814,(R u56 Z2653 56),Z3616⟩,⟨⟨(R (R Z1022 u82 82) u92 92),Z4156,(R (R Z1022 u82 82) u92 92),(R (R Z1022 u82 82) u92 92)⟩,Z2022,Z2806,Z3791⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3940,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),(R u101 Z2317 101),(R u94 Z3199 94)⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),Z4012,(R (R (R Z570 u10 10) u28 28) u44 44),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,(R (R Z1627 u28 28) u30 30),Z2486,Z3425⟩,⟨⟨Z868,Z4101,Z868,Z868⟩,Z1859,Z2676,Z3658⟩,⟨(R Z1097 u30 30),(R u57 Z2074 57),(R u56 Z2862 56),Z3835⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478461 ok2478461)
