import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 15033491552) (lf 286739) (lf 286739)) (lf 6936768500368374268044) (lf 118761551593620) (lf 8523800631)) (node (node (lf 11879456909) (lf 100067638165556) (lf 11879456909) (lf 11879456909)) (lf 12148056213) (lf 53332690034775) (lf 3195149)) (node (node (lf 14631026843) (lf 13422420040) (lf 14631026843) (lf 14631026843)) (lf 8523309111) (lf 1908841) (lf 3350935)) (node (lf 99517413499043) (lf 5436448837) (lf 130307497500845) (lf 3309933))) (node (node (node (lf 319495) (lf 100065759117336) (lf 319495) (lf 319495)) (lf 1071953480082866342) (lf 136904298930377) (lf 8523833451)) (node (node (lf 5704425491) (lf 102266795671606) (lf 5704425491) (lf 5704425491)) (lf 16711606425) (lf 53332690051153) (lf 3473689)) (node (node (lf 10805829787) (lf 15435874383) (lf 10805829787) (lf 10805829787)) (lf 46734412161093) (lf 132506789404841) (lf 3457353)) (node (lf 127005875314855) (lf 15906611405) (lf 110621361578709332567638062) (lf 3252619))) (node (node (node (lf 110511187435657) (lf 98967321215016) (lf 110511187435657) (lf 110511187435657)) (lf 91880723694654925561987088) (lf 14967087323) (lf 139104060407996)) (node (node (lf 1237015) (lf 12482797626) (lf 1237015) (lf 1237015)) (lf 3959840795) (lf 123709622460577) (lf 3227943)) (node (node (lf 6510092321) (lf 139652204838996) (lf 6510092321) (lf 6510092321)) (lf 126457663250566) (lf 1925227) (lf 3473749)) (node (lf 11879653543) (lf 53331750363153) (lf 62129856716849) (lf 3539325))) (node (node (node (lf 1302673) (lf 139649252048936) (lf 1302673) (lf 1302673)) (lf 8855301943827363070096) (lf 68725718556749) (lf 3252619)) (node (node (lf 10330320810210796666888) (lf 15302393920) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 139101174472885) (lf 15906676933) (lf 3391797)) (node (node (lf 11476967587) (lf 16644866168) (lf 11476967587) (lf 11476967587)) (lf 7969930299079227113608) (lf 62129722466349) (lf 3408225)) (node (lf 1053937981860438178) (lf 6107603027) (lf 1085498367919390896) (lf 12214919222)))) (node (node (node (node (lf 872488965) (lf 15436144742) (lf 872488965) (lf 872488965)) (lf 8707709976289488437388) (lf 52232641372183) (lf 2039929)) (node (node (lf 14026940553) (lf 109963242962996) (lf 14026940553) (lf 14026940553)) (lf 3691307031) (lf 69825364451415) (lf 3244303)) (node (node (lf 1279072873855795220) (lf 15302459464) (lf 1279072873855795220) (lf 1279072873855795220)) (lf 11732696716321784971294) (lf 66527500755017) (lf 3473729)) (node (lf 125906229469349) (lf 6241755205) (lf 9298226494919463764140) (lf 3309935))) (node (node (node (lf 1368199) (lf 109961363914776) (lf 1368199) (lf 1368199)) (lf 35737416622121) (lf 1117015867454554312) (lf 8255135803)) (node (node (lf 5704458261) (lf 12214460470) (lf 5704458261) (lf 5704458261)) (lf 12148088985) (lf 12986944728738600452128) (lf 3244315)) (node (node (lf 14966579351) (lf 16644694136) (lf 14966579351) (lf 14966579351)) (lf 125907840344261) (lf 136905372803301) (lf 3195211)) (node (lf 1384489) (lf 647239) (lf 140203907735783) (lf 3449251))) (node (node (node (lf 1155085) (lf 11274838056) (lf 1155085) (lf 1155085)) (lf 132503030849709) (lf 1810525) (lf 8523800671)) (node (node (lf 47830836387863) (lf 12482953274) (lf 47830836387863) (lf 47830836387863)) (lf 12617998506) (lf 1013431976714698912) (lf 3424553)) (node (node (lf 53330676293649) (lf 16107044950) (lf 53330676293649) (lf 53330676293649)) (lf 44535120453641) (lf 16040960235) (lf 3408215)) (node (lf 1400875) (lf 101553901283135817486237712) (lf 13577312605488510992432) (lf 3441023))) (node (node (node (lf 927837191354318982) (lf 11543273516) (lf 927837191354318982) (lf 927837191354318982)) (lf 3557187603) (lf 123709890978005) (lf 3326211)) (node (node (lf 1261025489527668744) (lf 138551351017536) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1135012671898681516) (lf 61029942616103) (lf 3522869)) (node (node (lf 1400995) (lf 136354877866086) (lf 1400995) (lf 1400995)) (lf 8560262142083443753096) (lf 139104396091627) (lf 3514795)) (node (lf 59926672416811) (lf 6107586579) (lf 974931) (lf 12886007872)))) (node (node (node (node (lf 1409392645) (lf 16644104312) (lf 1409392645) (lf 1409392645)) (lf 385067) (lf 12618104419007622332438) (lf 206716307161192)) (node (node (lf 5570207763) (lf 12080300084) (lf 5570207763) (lf 5570207763)) (lf 12282405033) (lf 105785658223678075989245982) (lf 3358995)) (node (node (lf 1302559) (lf 138551887888456) (lf 1302559) (lf 1302559)) (lf 12953559217) (lf 66528037642281) (lf 3178821)) (node (lf 30239321546787) (lf 6241755149) (lf 62129856929839) (lf 3441009))) (node (node (node (lf 40133852209157) (lf 123155503644696) (lf 40133852209157) (lf 40133852209157)) (lf 26941055115281) (lf 1794139) (lf 208915598884972)) (node (node (lf 3556941829) (lf 123157516910646) (lf 3556941829) (lf 3556941829)) (lf 16711688361) (lf 1585320401323032608) (lf 3440925)) (node (node (lf 6509830175) (lf 17047347326) (lf 6509830175) (lf 6509830175)) (lf 125358017413317) (lf 136904835899561) (lf 3342667)) (node (lf 57727649128485) (lf 1695943) (lf 140203773485231) (lf 3187075))) (node (node (node (lf 5167751181) (lf 116559507521576) (lf 5167751181) (lf 5167751181)) (lf 106114751766673) (lf 68725718605909) (lf 2089198)) (node (node (lf 84022336846697872777953286) (lf 138550948364346) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12550750362) (lf 1925349) (lf 3309867)) (node (node (lf 123708011454617) (lf 15302656096) (lf 123708011454617) (lf 123708011454617)) (lf 12101532530700077023300) (lf 16040943787) (lf 3539287)) (node (lf 10994736874783114616866) (lf 132506252353741) (lf 132507192107241) (lf 10201653272))) (node (node (node (lf 3288473613) (lf 11543429164) (lf 3288473613) (lf 3288473613)) (lf 3959840803) (lf 139103322218709) (lf 3482023)) (node (node (lf 7969714099905612644488) (lf 704579) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 8523358267) (lf 13208400242012188368966) (lf 3473719)) (node (node (lf 29140078338083) (lf 138554572243056) (lf 29140078338083) (lf 29140078338083)) (lf 745539) (lf 139104396091621) (lf 3424615)) (node (lf 59926672416781) (lf 1531274456545771540) (lf 679987) (lf 13422878792)))) (node (node (node (node (lf 4630814725) (lf 17046757502) (lf 4630814725) (lf 4630814725)) (lf 16040468655) (lf 123709622493337) (lf 8523849851)) (node (node (lf 1677893651) (lf 131953475846196) (lf 1677893651) (lf 1677893651)) (lf 12953510041) (lf 140202699612319) (lf 3277079)) (node (node (lf 253979) (lf 704591) (lf 253979) (lf 253979)) (lf 565315) (lf 136904835916005) (lf 3211591)) (node (lf 56628540137507) (lf 15906513101) (lf 69826438324327) (lf 3539313))) (node (node (node (lf 40134926016521) (lf 136349643374616) (lf 40134926016521) (lf 40134926016521)) (lf 35737416572945) (lf 8255168603) (lf 16980476124)) (node (node (lf 83418980840614172431630340) (lf 136351656640566) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 1116998272919437464) (lf 123710025179345) (lf 3457315)) (node (node (lf 4362346521) (lf 126458065109076) (lf 4362346521) (lf 4362346521)) (lf 98530627489893313900199942) (lf 136904835670185) (lf 3342673)) (node (lf 10920940892388331929636) (lf 53331750395977) (lf 9372022478413690945710) (lf 3416479))) (node (node (node (lf 253969) (lf 126455112319016) (lf 253969) (lf 253969)) (lf 132503030800529) (lf 6510321749) (lf 3162371)) (node (node (lf 86871620378758) (lf 13893107776) (lf 86871620378758) (lf 86871620378758)) (lf 103916399665325) (lf 1925283) (lf 3211569)) (node (node (lf 2617548835) (lf 138553498501216) (lf 2617548835) (lf 2617548835)) (lf 12101532530700077006856) (lf 62129722712109) (lf 3277151)) (node (lf 102815948431523) (lf 132506252353681) (lf 132507191877809) (lf 11543830572))) (node (node (node (lf 5435957257) (lf 131952938975276) (lf 5435957257) (lf 5435957257)) (lf 1387137825643986964) (lf 1135030266232520916) (lf 3211529)) (node (node (lf 6107389979) (lf 16107044931) (lf 6107389979) (lf 6107389979)) (lf 8523358255) (lf 13208400242012120989734) (lf 3211583)) (node (node (lf 29140078338053) (lf 139654889193596) (lf 29140078338053) (lf 29140078338053)) (lf 1925325) (lf 139104396091565) (lf 3359083)) (node (lf 11068532859376786243596) (lf 121510599237829) (lf 8121147479) (lf 14228185172))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1867783) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8707709976289488486564) (lf 120960574849172) (lf 7986798679)) (node (node (lf 14026940557) (lf 102266661453876) (lf 14026940557) (lf 14026940557)) (lf 103366241058964) (lf 69825498701915) (lf 3326221)) (node (node (lf 6241394709) (lf 116561655005256) (lf 6241394709) (lf 6241394709)) (lf 8523276335) (lf 66528037642343) (lf 3375425)) (node (lf 125906229436579) (lf 6241787981) (lf 139104127393965) (lf 3211631))) (node (node (node (lf 581639) (lf 102264782405656) (lf 581639) (lf 581639)) (lf 1450033) (lf 123709622395033) (lf 8523833435)) (node (node (lf 46732801122323) (lf 105565330604086) (lf 46732801122323) (lf 46732801122323)) (lf 12953493673) (lf 53332690051105) (lf 3490073)) (node (node (lf 14966595743) (lf 16107044943) (lf 14966595743) (lf 14966595743)) (lf 11953832472922519257092) (lf 136904835915977) (lf 3490121)) (node (lf 127005875298467) (lf 15906480269) (lf 110621361574202983892762670) (lf 3375481))) (node (node (node (lf 110512261177481) (lf 100066832859176) (lf 110512261177481) (lf 110512261177481)) (lf 91882494582086001678942224) (lf 14832853147) (lf 139104060407996)) (node (node (lf 30238247673875) (lf 12482895930) (lf 30238247673875) (lf 30238247673875)) (lf 3959775259) (lf 1013431976714764496) (lf 3309863)) (node (node (lf 35736342700049) (lf 15033172054) (lf 35736342700049) (lf 35736342700049)) (lf 1646665) (lf 7449976939) (lf 3490133)) (node (lf 15637749927) (lf 62127843385361) (lf 62129722695729) (lf 3359103))) (node (node (node (lf 1433745) (lf 98967589650476) (lf 1433745) (lf 1433745)) (lf 3691421747) (lf 6241820749) (lf 3260675)) (node (node (lf 1261025489527685140) (lf 126456722931776) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 139101174472877) (lf 130307766132933) (lf 3424565)) (node (node (lf 1351843) (lf 16913301628) (lf 1351843) (lf 1351843)) (lf 8560226109437932765320) (lf 68726792233005) (lf 3440993)) (node (lf 1053944579064422562) (lf 5704933395) (lf 1085498367650955440) (lf 12482723847)))) (node (node (node (node (lf 1409359877) (lf 16107044871) (lf 1409359877) (lf 1409359877)) (lf 1433647) (lf 65426780905495) (lf 206716307161192)) (node (node (lf 14027071633) (lf 12080242740) (lf 14027071633) (lf 14027071633)) (lf 11437512780695877238806) (lf 69825364418591) (lf 3260687)) (node (node (lf 1279072873855795212) (lf 126457259802696) (lf 1279072873855795212) (lf 1279072873855795212)) (lf 1581121) (lf 66527500754985) (lf 3506497)) (node (lf 125906229502117) (lf 7315497029) (lf 1957999) (lf 3342703))) (node (node (node (lf 1630343) (lf 10201194520) (lf 1630343) (lf 1630343)) (lf 62125695688745) (lf 1008925627771322520) (lf 2072701)) (node (node (lf 29138736029701) (lf 13893025846) (lf 29138736029701) (lf 29138736029701)) (lf 16711590057) (lf 1585320401457348640) (lf 3277083)) (node (node (lf 1318945) (lf 16912449615) (lf 1318945) (lf 1318945)) (lf 125908377215173) (lf 132506789388489) (lf 3244363)) (node (lf 22542605918217) (lf 778319) (lf 132507192058031) (lf 3473785))) (node (node (node (lf 3020038157) (lf 109962437656616) (lf 3020038157) (lf 3020038157)) (lf 132503030849705) (lf 53332555817045) (lf 8523735135)) (node (node (lf 47832447000599) (lf 123157785346106) (lf 47832447000599) (lf 47832447000599)) (lf 12617998490) (lf 1013431976446263456) (lf 3457321)) (node (node (lf 123705863954585) (lf 16643981398) (lf 123705863954585) (lf 123705863954585)) (lf 57729796874309) (lf 1941739) (lf 3424599)) (node (lf 58827026571307) (lf 101553901350691461298487312) (lf 13577312605488510795824) (lf 3506559))) (node (node (node (lf 1187857) (lf 109962706092076) (lf 1187857) (lf 1187857)) (lf 3959873587) (lf 139103322218715) (lf 3350935)) (node (node (lf 10268893333) (lf 139650862661696) (lf 10268893333) (lf 10268893333)) (lf 4362559543) (lf 57731273252903) (lf 3359031)) (node (node (lf 1351717) (lf 138553901154406) (lf 1351717) (lf 1351717)) (lf 630851) (lf 132507057873069) (lf 3539297)) (node (lf 59926403964965) (lf 1744981) (lf 974899) (lf 548871)))) (node (node (node (node (lf 2483134469) (lf 16912449543) (lf 2483134469) (lf 2483134469)) (lf 385063) (lf 12618104422856248573974) (lf 25233924200)) (node (node (lf 1812127763) (lf 123157382692916) (lf 1812127763) (lf 1812127763)) (lf 12282405017) (lf 140202833862875) (lf 3195157)) (node (node (lf 2214846487) (lf 139651399532616) (lf 2214846487) (lf 2214846487)) (lf 12953559201) (lf 62129453998121) (lf 3195205)) (node (lf 30239724216359) (lf 7315496973) (lf 69826572574823) (lf 3457393))) (node (node (node (lf 40134925950981) (lf 15302066200) (lf 40134925950981) (lf 40134925950981)) (lf 62125695672361) (lf 6376104027) (lf 208915598884956)) (node (node (lf 5704425477) (lf 15302311990) (lf 5704425477) (lf 5704425477)) (lf 16711688345) (lf 123710025212121) (lf 3490077)) (node (node (lf 35736342749209) (lf 14227783764) (lf 35736342749209) (lf 35736342749209)) (lf 125358554316997) (lf 136905372803273) (lf 3178833)) (node (lf 57727112224777) (lf 1827023) (lf 140203773452463) (lf 3219847))) (node (node (node (lf 9887797121270329483268) (lf 11274993704) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 132504104607917) (lf 6241869909) (lf 2089182)) (node (node (lf 84023517438318590189256710) (lf 139650460008506) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 106115557187765) (lf 1876131) (lf 3457325)) (node (node (lf 123708011454609) (lf 126458870415456) (lf 123708011454609) (lf 123708011454609)) (lf 12101424440460528091144) (lf 1925291) (lf 3440987)) (node (lf 10994736881380318609451) (lf 132506252353737) (lf 132507192107185) (lf 11274616839))) (node (node (node (lf 5435957261) (lf 123156845821996) (lf 5435957261) (lf 5435957261)) (lf 1482805) (lf 139103322218701) (lf 3514795)) (node (node (lf 1269787) (lf 15033172035) (lf 1269787) (lf 1269787)) (lf 4362526767) (lf 13208400242012188368934) (lf 3506487)) (node (node (lf 29140078370853) (lf 139654083887216) (lf 29140078370853) (lf 29140078370853)) (lf 876611) (lf 132507057823949) (lf 3457383)) (node (lf 11068532859376786292772) (lf 1531270608053633044) (lf 1666398940255895602) (lf 1105999)))) (node (node (node (node (lf 1105927) (lf 92369177608216) (lf 1105927) (lf 1105927)) (lf 11745452199) (lf 136903762026697) (lf 8389615723)) (node (node (lf 29138736029715) (lf 136351522422836) (lf 29138736029715) (lf 29138736029715)) (lf 16711688375) (lf 1008928926708908190) (lf 3375385)) (node (node (lf 253975) (lf 15033172047) (lf 253975) (lf 253975)) (lf 581699) (lf 128108608659625) (lf 3227975)) (node (lf 88858040197222780681601030) (lf 14832738501) (lf 61030076833839) (lf 3359091))) (node (node (node (lf 40134926082057) (lf 138548666662936) (lf 40134926082057) (lf 40134926082057)) (lf 62126769446953) (lf 6376087579) (lf 16980476092)) (node (node (lf 117110136316053) (lf 138550679928886) (lf 117110136316053) (lf 117110136316053)) (lf 1116998272919339160) (lf 123710025113761) (lf 3178789)) (node (node (lf 6509830169) (lf 131955623329876) (lf 6509830169) (lf 6509830169)) (lf 98531217785703672605851654) (lf 8855486620552901755048) (lf 3375445)) (node (lf 10920940888539839889416) (lf 62128917192781) (lf 1974385) (lf 3441021))) (node (node (node (lf 385041) (lf 131952670539816) (lf 385041) (lf 385041)) (lf 132504104607889) (lf 68725987057741) (lf 3187075)) (node (node (lf 1253401) (lf 116561118134336) (lf 1253401) (lf 1253401)) (lf 139100906021045) (lf 128658297356450) (lf 3244337)) (node (node (lf 2885984291) (lf 139653010145376) (lf 2885984291) (lf 2885984291)) (lf 119311039013061) (lf 68726792478765) (lf 3318163)) (node (lf 129205167038635) (lf 8265082710607389065360) (lf 1085498367919587536) (lf 12080021511))) (node (node (node (lf 3288604689) (lf 136350985551916) (lf 3288604689) (lf 3288604689)) (lf 1387137825643986964) (lf 1135028616763703500) (lf 3227913)) (node (node (lf 10404369013426501148690) (lf 16643981379) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 8523358239) (lf 16040927463) (lf 3244351)) (node (lf 10773096719422698307588) (lf 1925339) (lf 132507057627309) (lf 3391851)) (node (lf 103915728511147) (lf 120960776315076) (lf 8121147447) (lf 704519))))) (node (node (node (node (node (lf 1335431) (lf 1867911) (lf 1335431) (lf 1335431)) (lf 8707655931444491223180) (lf 990910679573102740) (lf 7986798647)) (node (node (lf 10805715081) (lf 105565196386356) (lf 10805715081) (lf 10805715081)) (lf 1499191) (lf 69825498701911) (lf 3162383)) (node (node (lf 6241394701) (lf 13422477384) (lf 6241394701) (lf 6241394701)) (lf 8523276319) (lf 62129454243913) (lf 3408193)) (node (lf 99517413531813) (lf 7315529805) (lf 9298240007368016167116) (lf 3244399))) (node (node (node (lf 1122439) (lf 105563317338136) (lf 1122439) (lf 1122439)) (lf 26941189365801) (lf 136904298930329) (lf 8523833403)) (node (node (lf 1677893637) (lf 12214362166) (lf 1677893637) (lf 1677893637)) (lf 12953493657) (lf 53332555735073) (lf 3522841)) (node (node (lf 10671579287) (lf 16107823216) (lf 10671579287) (lf 10671579287)) (lf 11953868503918561476612) (lf 136904835915945) (lf 3539273)) (node (lf 127005875364007) (lf 8707854109071898083468) (lf 132507192090855) (lf 3408249))) (node (node (node (lf 110512261243017) (lf 102265856147496) (lf 110512261243017) (lf 110512261243017)) (lf 91882494649641645491191824) (lf 14967070875) (lf 2089087)) (node (node (lf 47830433718291) (lf 13893058618) (lf 47830433718291) (lf 47830433718291)) (lf 8254873627) (lf 8302034753247350751392) (lf 3375401)) (node (node (lf 53328528744465) (lf 1867862) (lf 53328528744465) (lf 53328528744465)) (lf 44535120453701) (lf 7449960491) (lf 3539285)) (node (lf 11879653513) (lf 62128917192721) (lf 62129722499121) (lf 3383707))) (node (node (node (lf 1302663) (lf 100067101294636) (lf 1302663) (lf 1302663)) (lf 3959857203) (lf 8389369941) (lf 3285391)) (node (node (lf 1261021641035644936) (lf 131954281152576) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 139100905971885) (lf 1062977070777794724) (lf 3473717)) (node (node (lf 11476983971) (lf 17047519358) (lf 11476983971) (lf 11476983971)) (lf 8560262138234951729288) (lf 13429734148749316948012) (lf 3473761)) (node (lf 1417261) (lf 6107619411) (lf 1085497268139327664) (lf 12483354682)))) (node (node (node (node (lf 2483101701) (lf 16107233392) (lf 2483101701) (lf 2483101701)) (lf 401455) (lf 12618104422856248672326) (lf 206716307161192)) (node (node (lf 1543675923) (lf 13893009460) (lf 1543675923) (lf 1543675923)) (lf 12282282134) (lf 105784551419033653416149022) (lf 3293455)) (node (node (lf 1279072873453092876) (lf 131954818023496) (lf 1279072873453092876) (lf 1279072873453092876)) (lf 4362477601) (lf 57731273269289) (lf 3522881)) (node (lf 810742502202319010) (lf 5167947789) (lf 62129856929895) (lf 3375473))) (node (node (node (lf 1122313) (lf 116558433779736) (lf 1122313) (lf 1122313)) (lf 62126769446959) (lf 1117015867454554264) (lf 68727732019293)) (node (node (lf 46730922074117) (lf 116560447045686) (lf 46730922074117) (lf 46730922074117)) (lf 16711590041) (lf 12986944728738600452128) (lf 3375389)) (node (node (lf 2214846489) (lf 16913129596) (lf 2214846489) (lf 2214846489)) (lf 125908377247941) (lf 132506789388457) (lf 3260747)) (node (lf 26940786663433) (lf 909391) (lf 140203907735727) (lf 3506553))) (node (node (node (lf 5167521805) (lf 11274936360) (lf 5167521805) (lf 5167521805)) (lf 132504104607919) (lf 68725987057755) (lf 14093884496544902529118)) (node (node (lf 47832446984211) (lf 15302344762) (lf 47832446984211) (lf 47832446984211)) (lf 103366643761306) (lf 1013430876934635680) (lf 3522857)) (node (node (lf 123708011454623) (lf 16912449622) (lf 123708011454623) (lf 123708011454623)) (lf 44535120437257) (lf 15906726059) (lf 3473751)) (node (lf 32438613270563) (lf 123709085556937) (lf 13577312605488242360368) (lf 3539327))) (node (node (node (lf 1140957193) (lf 11543371820) (lf 1140957193) (lf 1140957193)) (lf 3691405347) (lf 139103053766869) (lf 3416479)) (node (node (lf 10805780629) (lf 13422362691) (lf 10805780629) (lf 10805780629)) (lf 4362559535) (lf 61029808136231) (lf 3408183)) (node (node (lf 24741763391523) (lf 139653412798566) (lf 24741763391523) (lf 24741763391523)) (lf 745549) (lf 139104127639781) (lf 3359079)) (node (lf 26941055082509) (lf 51132995510293) (lf 1007699) (lf 1105987)))) (node (node (node (node (lf 4630618117) (lf 16912539772) (lf 4630618117) (lf 4630618117)) (lf 7449468967) (lf 123709622493385) (lf 16712016089)) (node (node (lf 82814444134824463330082835) (lf 15302295604) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16711606453) (lf 123710025195679) (lf 3211543)) (node (node (lf 270367) (lf 14227767375) (lf 270367) (lf 270367)) (lf 12953460897) (lf 66527500509225) (lf 3227973)) (node (lf 56628003282983) (lf 14027432133) (lf 62129856897071) (lf 3482023))) (node (node (node (lf 22541666230281) (lf 126454038577176) (lf 22541666230281) (lf 22541666230281)) (lf 35737416605713) (lf 6241869907) (lf 1711436586065690716)) (node (node (lf 5704687637) (lf 126456051843126) (lf 5704687637) (lf 5704687637)) (lf 16711491737) (lf 123710025212113) (lf 3522845)) (node (node (lf 53330676293663) (lf 123159530176596) (lf 53330676293663) (lf 53330676293663)) (lf 1630279) (lf 136905372803241) (lf 3211601)) (node (lf 57727649128457) (lf 1958095) (lf 8855513644349823500462) (lf 3375485))) (node (node (node (lf 11543904397) (lf 123156577386536) (lf 11543904397) (lf 11543904397)) (lf 132503030833297) (lf 8389369947) (lf 17114710238)) (node (node (lf 84023517546408279781031942) (lf 109964048269376) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 106115557187757) (lf 1925351) (lf 3522861)) (node (node (lf 1008911880453079184) (lf 131956428636256) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 12101532526851584983048) (lf 1941613) (lf 3162463)) (node (lf 10994736881380318601250) (lf 123709085524113) (lf 132507192074449) (lf 11275395112))) (node (node (node (lf 2214731785) (lf 15302230060) (lf 2214731785) (lf 2214731785)) (lf 169328347856932) (lf 139103053717709) (lf 3547567)) (node (node (lf 3959676955) (lf 1867843) (lf 3959676955) (lf 3959676955)) (lf 4362526751) (lf 13208400238713586106406) (lf 3522871)) (node (node (lf 24741763391493) (lf 138555109113976) (lf 24741763391493) (lf 24741763391493)) (lf 12175328519692063703106) (lf 132507057823917) (lf 3506535)) (node (lf 11068532859376786292748) (lf 12544200348022960848916) (lf 8523817079) (lf 1695879)))) (node (node (node (node (lf 73735) (lf 94568200896536) (lf 73735) (lf 73735)) (lf 16040452267) (lf 119311307448473) (lf 8389615707)) (node (node (lf 46730922074131) (lf 138550545711156) (lf 46730922074131) (lf 46730922074131)) (lf 12282306713) (lf 1144036915530023070) (lf 3408153)) (node (node (lf 6375596055) (lf 1867855) (lf 6375596055) (lf 6375596055)) (lf 680003) (lf 136905372803303) (lf 3375433)) (node (lf 88859811084653856798556166) (lf 15906480325) (lf 69826438291503) (lf 3391859))) (node (node (node (lf 79791760533807327459983364) (lf 139648178307096) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 62125695639569) (lf 6107586587) (lf 16980345020)) (node (node (lf 12080840853) (lf 139650191573046) (lf 12080840853) (lf 12080840853)) (lf 1116998272785121432) (lf 123709890961617) (lf 3309861)) (node (node (lf 4362346513) (lf 136353669906516) (lf 4362346513) (lf 4362346513)) (lf 113263121064070) (lf 9150634525732254580904) (lf 3391829)) (node (lf 10920940892388331929608) (lf 53331750395921) (lf 62129856946257) (lf 3473789))) (node (node (node (lf 9961593105864873607174) (lf 136350717116456) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7084346957107568115856) (lf 6510321741) (lf 3195139)) (node (node (lf 18143619768329) (lf 12885606464) (lf 18143619768329) (lf 18143619768329)) (lf 139100906021037) (lf 15906709733) (lf 3326257)) (node (node (lf 2886000675) (lf 15436906598) (lf 2886000675) (lf 2886000675)) (lf 128107132035269) (lf 68727060930637) (lf 3342687)) (node (lf 102816082649251) (lf 8855446076609906966672) (lf 1085498367919587504) (lf 12080701492))) (node (node (node (lf 5436088337) (lf 138550008840236) (lf 5436088337) (lf 5436088337)) (lf 169328347742228) (lf 1135030266232471756) (lf 3326217)) (node (node (lf 120409073901723) (lf 16912449603) (lf 120409073901723) (lf 120409073901723)) (lf 3959873583) (lf 16040911015) (lf 3277119)) (node (lf 10773132750418740527108) (lf 128657491869900) (lf 139104127590605) (lf 3441003)) (node (lf 130303739125925) (lf 990910679573102740) (lf 8523800679) (lf 1106006))))) (node (node (node (node (node (lf 1327238) (lf 15435874311) (lf 1327238) (lf 1327238)) (lf 8707709974640019669132) (lf 47834326425623) (lf 7986667575)) (node (node (lf 11879456905) (lf 12080144436) (lf 11879456905) (lf 11879456905)) (lf 3691405335) (lf 53332690001951) (lf 3211535)) (node (node (lf 1279039888104259596) (lf 123158724870216) (lf 1279039888104259596) (lf 1279039888104259596)) (lf 11732696719620588290078) (lf 62129454243881) (lf 3440961)) (node (lf 125905692598437) (lf 5436448781) (lf 8855504637150434525356) (lf 3285391))) (node (node (node (lf 1237127) (lf 10201096216) (lf 1237127) (lf 1237127)) (lf 35737416622125) (lf 136903761928345) (lf 8255266875)) (node (node (lf 3556974613) (lf 109963377180726) (lf 3556974613) (lf 3556974613)) (lf 16711688373) (lf 1585320401457348688) (lf 3195163)) (node (node (lf 14966579355) (lf 16643981391) (lf 14966579355) (lf 14966579355)) (lf 117111747322053) (lf 128108608430249) (lf 3162443)) (node (lf 8486285992611741450374) (lf 663631) (lf 140203907735787) (lf 3424633))) (node (node (node (lf 756688309946753158) (lf 105564391079976) (lf 756688309946753158) (lf 756688309946753158)) (lf 106114751783085) (lf 122060556427418) (lf 8523833455)) (node (node (lf 30238650343447) (lf 116560715481146) (lf 30238650343447) (lf 30238650343447)) (lf 11585104749883086422042) (lf 1013431976714764448) (lf 3408169)) (node (node (lf 53330676293657) (lf 15435874390) (lf 53330676293657) (lf 53330676293657)) (lf 40136939708425) (lf 13355992209000642732074) (lf 3359063)) (node (lf 8560081976655523119240) (lf 101553310987325458780586000) (lf 62129454063665) (lf 3408255))) (node (node (node (lf 1433735) (lf 102266124582956) (lf 1433735) (lf 1433735)) (lf 3557187619) (lf 8389369933) (lf 3293443)) (node (node (lf 1261025489527685128) (lf 136352327729216) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 864795044787683500) (lf 1892455) (lf 3506485)) (node (node (lf 1368227) (lf 131956831289446) (lf 1368227) (lf 1368227)) (lf 8560262142083443769480) (lf 132507057873125) (lf 3490145)) (node (lf 26941055131661) (lf 5839151123) (lf 1007735) (lf 12885426183)))) (node (node (node (node (lf 4630585349) (lf 16643981319) (lf 4630585349) (lf 4630585349)) (lf 7449485359) (lf 12618104422856248672278) (lf 25233924214)) (node (node (lf 3422724115) (lf 116560312827956) (lf 3422724115) (lf 3422724115)) (lf 12953510069) (lf 105785658228184424664121374) (lf 3326223)) (node (node (lf 1279072873855746060) (lf 136352864600136) (lf 1279072873855746060) (lf 1279072873855746060)) (lf 175926222913568) (lf 66528037642313) (lf 3547567)) (node (lf 1368103) (lf 7315628109) (lf 69826572574827) (lf 3408241))) (node (node (node (lf 22541666164741) (lf 10201251864) (lf 22541666164741) (lf 22541666164741)) (lf 35737416605737) (lf 1117015867454455960) (lf 1711436586065690716)) (node (node (lf 46732801155093) (lf 12214517814) (lf 46732801155093) (lf 46732801155093)) (lf 12953395353) (lf 1585320401457250336) (lf 3391773)) (node (node (lf 4362346527) (lf 17046683727) (lf 4362346527) (lf 4362346527)) (lf 116561924391109) (lf 136904835899593) (lf 3293515)) (node (lf 26940786647049) (lf 1712335) (lf 140203773485287) (lf 3539321))) (node (node (node (lf 3020005381) (lf 13892911144) (lf 3020005381) (lf 3020005381)) (lf 132503030833321) (lf 6510321755) (lf 17114710238)) (node (node (lf 47832447049751) (lf 131953878499386) (lf 47832447049751) (lf 47832447049751)) (lf 103366643761306) (lf 1892581) (lf 3195179)) (node (node (lf 123705863905425) (lf 17046683734) (lf 123705863905425) (lf 123705863905425)) (lf 57729259970569) (lf 1958123) (lf 3490135)) (node (lf 10994520702001000833058) (lf 132505178579145) (lf 13577312604388730732592) (lf 10200743943))) (node (node (node (lf 2214731789) (lf 116559775957036) (lf 2214731789) (lf 2214731789)) (lf 3691405331) (lf 123709890928845) (lf 3449251)) (node (node (lf 14563877013) (lf 14227767363) (lf 14563877013) (lf 14563877013)) (lf 4362559519) (lf 65427854647335) (lf 3424567)) (node (node (lf 29139809902627) (lf 136355548954736) (lf 29139809902627) (lf 29139809902627)) (lf 876621) (lf 139104127639725) (lf 3408231)) (node (lf 59926672416805) (lf 1531274456545771588) (lf 1007667) (lf 13422362631)))) (node (node (node (node (lf 2483200005) (lf 17046683655) (lf 2483200005) (lf 2483200005)) (lf 909359) (lf 136904298930389) (lf 16712007896)) (node (node (lf 1220629) (lf 126455917625396) (lf 1220629) (lf 1220629)) (lf 12953510057) (lf 140202833862815) (lf 3227927)) (node (node (lf 2080595991) (lf 14228774996) (lf 2080595991) (lf 2080595991)) (lf 106115489988768) (lf 132506789404901) (lf 3342661)) (node (lf 56628540153895) (lf 14832771277) (lf 69826572574767) (lf 3506545))) (node (node (node (lf 40133852274697) (lf 131951596797976) (lf 40133852274697) (lf 40133852274697)) (lf 62126769446957) (lf 6241869851) (lf 208915598770268)) (node (node (lf 46732801122309) (lf 131953610063926) (lf 46732801122309) (lf 46732801122309)) (lf 864791196094234776) (lf 123710025212065) (lf 3359011)) (node (node (lf 2214797329) (lf 15302557780) (lf 2214797329) (lf 2214797329)) (lf 56630687899719) (lf 132506789159081) (lf 3244369)) (node (lf 10920688686960707141640) (lf 1712209) (lf 9372026984762365821102) (lf 3391869))) (node (node (node (lf 13691388045) (lf 15302197288) (lf 13691388045) (lf 13691388045)) (lf 132504104607913) (lf 68725987057749) (lf 17114710238)) (node (node (lf 100615985504407) (lf 12885549120) (lf 100615985504407) (lf 100615985504407)) (lf 139101174472891) (lf 1892515) (lf 3178801)) (node (node (lf 1335331) (lf 136354475212896) (lf 1335331) (lf 1335331)) (lf 12101532530700077023240) (lf 68727060930667) (lf 3211615)) (node (lf 102816082665643) (lf 132505178546321) (lf 132507192074417) (lf 11543085063))) (node (node (node (lf 3288473609) (lf 126455380754476) (lf 3288473609) (lf 3288473609)) (lf 169328347856916) (lf 1008927827197329612) (lf 3178761)) (node (node (lf 3959644179) (lf 15435874371) (lf 3959644179) (lf 3959644179)) (lf 8523358263) (lf 108203214782563847118569510) (lf 3359035)) (node (node (lf 29139809902597) (lf 139654620758136) (lf 29139809902597) (lf 29139809902597)) (lf 1794253) (lf 139104396091597) (lf 3539303)) (node (lf 11068532857727317475340) (lf 1531274456545656852) (lf 8121147495) (lf 14227767303)))) (node (node (node (node (lf 188423) (lf 98966247473176) (lf 188423) (lf 188423)) (lf 16040452263) (lf 136903762026649) (lf 8389615675)) (node (node (lf 3556941843) (lf 139650057355316) (lf 3556941843) (lf 3556941843)) (lf 16711606441) (lf 1843297) (lf 3424537)) (node (node (lf 778271) (lf 1867983) (lf 778271) (lf 778271)) (lf 1613893) (lf 132506789404873) (lf 3424585)) (node (lf 100617059377319) (lf 13758931085) (lf 110620845065368920025317422) (lf 3539315))) (node (node (node (lf 79791760605864921497911300) (lf 94569274638376) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 62126769446929) (lf 104576584825608357357961242) (lf 139104060407996)) (node (node (lf 14228324501) (lf 105565599039546) (lf 14228324501) (lf 14228324501)) (lf 1531963) (lf 123709890896033) (lf 3326245)) (node (node (lf 6509830161) (lf 138552693194836) (lf 6509830161) (lf 6509830161)) (lf 1035941177416278150) (lf 9150666052578913616040) (lf 3424597)) (node (lf 10920940892388331913224) (lf 62128917192777) (lf 62129856946225) (lf 3506557))) (node (node (node (lf 1187975) (lf 138549740404776) (lf 1187975) (lf 1187975)) (lf 8855301943827497320616) (lf 8389402717) (lf 3227907)) (node (node (lf 10330320810210796666888) (lf 123158187999296) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 106115557138605) (lf 15638241477) (lf 3375413)) (node (node (lf 10699336765825203077155) (lf 16107995248) (lf 10699336765825203077155) (lf 10699336765825203077155)) (lf 8560262142083443769540) (lf 68727060930605) (lf 3375457)) (node (lf 129205167022243) (lf 5839167571) (lf 8892402629997261095088) (lf 12214255623))) (node (node (node (lf 5436219409) (lf 139649520484396) (lf 5436219409) (lf 5436219409)) (lf 12685058197) (lf 1826911) (lf 3178765)) (node (node (lf 12483543195) (lf 17046683715) (lf 12483543195) (lf 12483543195)) (lf 3959873567) (lf 1071984270166769830) (lf 3326271)) (node (lf 99517145063587) (lf 1679437) (lf 139104127590573) (lf 3539307)) (node (lf 103915728511141) (lf 120960776315028) (lf 8523800663) (lf 15033171975))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2956255874b94aa1d2a5aec96d0c0a22f252ec94f0c0e22f23dbca5d0f6d2d6e4dd86c496b309dc5abc9df07e12d5630787a50f721cf405a8a6313592d4e30f8b5188be18ca398c73106e92d3e0578b42969b15242f14b4b85b20a0a5a4c5330842185a5a3c18f05192d160738aef061d2d0e59e80e89683098c1454b3f8a162cfa351c6a30ed21eb43074b3f92ca133c4b64b37966e029c59ec6a30ed21b9c13b4b3b903226dc4b24b3987820d5a536ca6d0f6d2aee5988abb0c652cde05380e8966b0efc3098a5794ae1e9a599c0af01d12cc622b83f0965f17b41f84b2d818e030c4d84b2b877e0d62594c27914c717c41f846cb94c61b2a593c63513172aec1f84251866e13d2123c251048e01a2120c24113160172592c13b09611a9653286a28d3f1ea434f46758cea1a92343c68700b92c8e4f180e896432b8c3084b1f8a46185a53fca7f0d9519c633886ca963b0f2458dc05d0e661ec43424b19828229f653e8612962f17e41ef8611146a0fc24d9c9b3037d1b263d486c8962b062c14149b393661b22589c9b30e3d2c461df84b08e571cac1ba4b0f8d961e5435049e193c21cf2251c4a301c52c360a380e2961708ec1874b0982762c12583c52f0c2d2c1601d80e89323184c4c889aa960717dc4b64b01815e0fca57fc5f715fb142430849ad935a183a57dc5370bc92be64d686128e5b05d40df466586ea19943964af78076184c57980e495eb184c0718af38f5a2bc63b486a295df26cc34f4aed84ca274a575c5fb0c212ba600f802105152b9e0cb850d03752b960a38a070c612b8e4c8827495c311b42014adf815e09f23a3c7c50e8d2b76221810095b701741848ad98d161e1c37e4ad7865a0fea56ac5a715a715a42ed4ad18bea183a125c24b00d12b3e26b8006959b096c1268068959715a4564c57706f91c9e2fa860c8cb7196c3938374958f1ecc32e4ac58c3218c2561c7a90f752b0630085930a0e261a55fc3df081d2af628a861295771eec39fc7a90e7d2ae60ec82c8956f16643264ab58bde18ca559c44908052ac61f0845107e92abe2aa8640955b1ca41ba46b385b20b2a339c6730d652aae2f4860e95530c0447546e187fe223a336c66d0dc12a96552810693af275c1644aa7954a09f20ebc1d705912a964cc86b0954714cc30b440586561012337c66f0f4e2a82336c66d0f4a2a862fd860e953f1eec31b420383b2080a524c57914912a762818a9b90ae133c42c4a9987360cca54bc2e5152b060414146af8f721aba321c5790c852a4e383866f0f4e1834548c503151f27344194a8d849e15e42f24a8b8e7a19b43d28a898bf2183a4d0c63909a22682543c39d073618e2542c5710c712a0e2d48650950309f453dca7b0dc129fe33887aa94fb1e9c3378707061d29ee33689fe94f317ec52dca5b061d29de386830e94eb1194539c61f0c6529c62f6863294df1b84536c66d0f4a183a535c7e9136e2382534c5fb04c6273c13c4a678052001a532c7690f7d298e33886e48d6b19d435a46d38f2a1b4a530c7d9136e21d252fc8950fba26da52ec66d0ec212c252dc7070cde1e9c3074a5986ce0d941ca833294af12c452ac66f0ec5294e2bf8a4894a305440784a4f87be0fca526c5790c75273626788348e1b27343864a4b899e225a524c2e30c751a9e3d986a6948f20340034a459022001a521c7dd000d290642b87d5136d28fe2bf863a947b263c3824a3b8fb2001a51cc45907ed1b3e3d986ce946f20cc3e889b6946b268c3d249c393861aba519c57f0c8128c615a82a9113528be213841d127928b6281860c94571fe448b806894531fa40034a278fca001a512c8e102a22542511c2e10c79288615282a9108d287e15682a910b92876213894a9437095c2f149eb8ada27aa50cc5190c2d285e0938100942b0e6c19846eb8dd61f1434d4a1380ba0dd43438a118f661ca2507c9a5061d28362948616941715c431d4a0988fe194a503c9c1061d281638587678ed21d9a501c4ab14031edc3dc876093ff1c1418749fd937e1e3a3b8c7a90ee11bd620c83fe841319d437a4049809208224fdc459028212aa3e1c7c50f8527e6065890493ef1ea43d349f58eda13ca4f9c485095527c609c830e93df11fc32646ef8f521bba4f6c7c90f521d2a4f5c57d06f927a62ba82550412020c2f249e78cea1ba24f2c0e513c71b844f0c7b90d39277e4e386e693bb1194319479b8f3617ca4edc05d007e1a143d8867693b3181427949d783b2001a347c4490c6d19ae02e866b0d1d275622f84aa93a705cc13a49d184a60c5a4e7c6e9139b184433a87ae93970ac442549c993321eea4e3c6730e852716132827693871ee438249c18e0a26fe3dc87b6937b26e43d149bb8f8a1db24dcc7c50dd526de2698006936b1e9c4d9c7a90e0d26c6001805d0cba1ecc34346618006197e330865e935f18444d6c7a50cda1b8413b49ab84ca09d24d4c26304e9269e1318276934b19d438649a38f721cf24d0c46b08e60df24cfc00306ea197c3d0872a933b11c431c499b85c218ea4ccc66f0dc519a6001866b0cd1265e31889958c1a264e3db87b90f4926463d2898f8f721b824c6c05d0486262e34287b10dad26262d68650930f065c27949858c0e032c2084983877611742584981889e1204255497f916a140c45b497d86560fea4bdc50312bd) (q (ReplayFast.packedGroup 6 0xf2432d8732989b2a1444a4c4b8c061ddc2784c49847627c2446c88d06f922ae455837c988f1d1c34d4c458ece1e5a621c0a908b20fc21f6c70b0ece1c1c38f869f07d927b632689ed0819137641984dd0c7131062c78754987f06043ca4c3d899e25aa61dc6670e360cea251c0cb07be1b7c373874715e2271c2514c398e3e1e42251c7a109460fc2595c03b0a262caa61bc98f15d930d61718642986725a4618c4cf12c11f163e28278985f28cc4b04c2d806a05140744c2b8076144c0df4c29899e25a2613c0e901c600d44ed4c25839a057a04ac3e301860252611c3e307e13086329847f0f42232260fc0a704ed30760578276983725ac60cc4cf12c5305e5898358982b14a44b14c138afe2592608c3bb14250fb60a3803b0a260efc582835907da12c2605c1931815303e3a38c0d94121e82605c19113b530261708894980f276c0c982250379300e0c8816d03752e7657780e896db147430b4b3588be05040844b2d909a21244d84af7845a155c5094aad87b21792400c66b0eb90ec61d8875b13611fe624984468f8b263c37647b984ce09a433047b38c6e18c422a84670c361caa3d8c1d90f0d1ea628a8af68f43181c601479f9002001a3cec815000d1e563e880068f271f8400347878ff2001a3bfc7fd000d1df640280068ef7206400347798faa001a3b9c7f1000d1da63fa837c8eb71fcc00347018036001a1d8c7ed000d0d061d88340867b0ec419e433f87620cfa19dc3a906750ce61d4833886770c6c19d433986360ce237fc7010dfd1b7638086dc8d7f1c0435f46838e021a0a33ec7010cf90dd63ad837480bb1d6c02e40038eb6000a331c7870cc51b063d086c08d2f1e8434b471b8f421c6a3aac7b3155919763d9865c8e271ecc38946938f661a4a340c7b30d011a163d886848e1f1ec43aa46cd8e1e1b3236ac70f0da91c7e3d4871e8d731ee435c468d8f721a323a7c7690e9d1c8e3b487228d131e5434447538f2a1e4a397c7950ee51c863ca87208d6f1f1435b415f8f8a057a04ac7c5012917ce3cf85f28d731e742f945478efa151a35bc7790a8d1a463bf85468d1b1dec2a3443f8ea610fa1bac72f06e9057e35b815e8d131ae40af40958d22025202ec68d00b91a16342805c8ccf1a2402e40038cce000a331c66300052b6611d8ad894cb29945ce49db803e2cb2394c3ad0e5116de2878b348b4700744ed419b8042066a068c01f01a10676010819c8b430eb42d043c9874e0f22191c3190645167e1d6859e89230eb42d1448f87561242246c3ab09190f6e1d5848e864b0c64192403f803a00fa01ec01d00790cee011833a8673008c19c43c7874e0f1a1e5c3a70795035600f80d481a7007c06943b5876a2db2023c025008d0ebe1d783da87bb0ebc1ee40d9804e03620d3c029034d16d61da85b4893b0ed42db43b38766127224dc3b3093516e61da85b896d708745b54c05965e18ca601c3df0196103a345c68b00b92b1e0018ac70d290b3623282cc8f4f183c3d387a90f76300622b863297ff09a413381770cc12ff605789c49423032c145475786ea28443ab4bfb8196232232ec65d00052fe60cb81ba97ef14444af465788fe195a5fac61f14da18c257cc26515f11bde3e286f697e718642fa8a6d0c5d2fc624986528cb3000c0bd86590f621aea5e1c46517852fbe28a86108cdb098c336827697db115c5d78b3084ab0954124806897d727145f4c6df0f371f143cd4be78aea177232fc0030cbe1aa2394c3750b3e1ca43d9878297cb1ba4308473d8882194a374c7af0f4a1c3c3dc86e90e7a298e531827697c718cc4e4827c918b262c319476d8f8a1db427847e5918a1f925f0c5a70ca12f4e30c8bd30e4d2f7e014802705192f761cb83a10bc128b62fb8a2c97b715d42724bd98a9219425ebc10105952f563088bd3932618d2245c48b0912284a5e8c47f179f162c32b4bcd894e0d142064bcb8aea2de60c384e48b5f16bc32842cd816a2de20edc1db05992f2630c8632978f00b40784ad9845608f41838ad900b91a2e3c3868a978b17e42fd88ae978702d45614bc1816a11245614bbf85aa0c5a5dec51f0b52178a4fac7c513e92eee05a8b5896bf0f7c5af860e9773110c1654bb784f21b2c0dc4bb58d9609e25d9c5fb0c1a1ebc38786e9134d2ec60ed82c8975f17b43174bad88922a7e30687a70f522a7a5d5c31f012e0fd25d4c4cf10ad2e9e1ef83f0974b11245bb4ba391662e8626788b4973f202400346e38c321b8a5cec5e30bca0e842a4837c9737259c5ccc4cf12bd2e5e2678964972b133c4194b038bea2c0a590c5fb04c62c825c9c17310ad2e46014802b09fd2e3e13189d2971b2e3428a850910b12e36425850b12152e2e05a8b1696df2dbc4704b898e8e1e8a5c3ca6d0c6d29961da83af0bc51d0e3a18a650c6d2e163d387a50f521ee43dd873d170718cc2f683ee97030f7c2084b7f8abe257a5bec4cf116511f6288860c88f311f41bb847896f7254c267895096f31b8c13b4b778c3217d45baca6d0c652dce2f885e913592dc626789468fcb1f940344b6f899e238a561cb6f135a09dc2f386e38dc62b0c3194b6f8bd629b455a4b6d899e13442dc4b6b8aa207825b4c3e5090210325b3c7b10cb2000a38ac7a10e292d9606580e496c71e9c3d4879096c3030c072467b8f4219ea5afca3507dd) (ReplayFast.packedGroup 6 0xa2a6e5c5ef0c61340e31b831f1a0536e630e8b691b7218ca6e4c44d1b8f18743194dc588b6370e2ae86369b8318cc318838f1b7f11343954dbd861e0bd417981491425360e11c8d829b771cbc27a4db9937e1d223a5c74b094d36de243848114251d0627a872f0e8136d6053813916472c8c13e4db384fa09d405587b89b63106c5514daf8d0e199c32e87b9013609da6d6c55f0c6d36ae22b8b57815e2d5c3e087bb13ce1cfc5314b57815e2ad43198c1d0bda2d5a4f6c68702ee05bc134865c89130f9424485ff0b260cdc4f645958a0e16542e64da78aae369a6d4c22d15ee284c6d3c61b0c61165e2cb858f1425369613e8bff04ed2aee1ef84571575368e1ef80af1661280e50186329b43279c13a4a01940218ca6cfc13b13a936763e1864c9acf359c3b04c3980720f0c6cc8c390b99366e04680d09b33141419b83568e971d2c2064d978d2e0342585c147161536562f7862e9b2712142438ada8347068c1464d919a8e104a6c7c3bf095d36362c186409b17164c2784d8988fe12ba6c3c23f061d36063108d809b0b0f7c2064a0f941e1daa6c1c149061d36063118a129aff11b41ff4c11878a30426bec5791af70b9431d42198bca176c10c85b89613029c5844d798bca176c10c83b49aef0cd42094d75814e35ce59e80e28947098c2514d71877e144c2e64d6f828202d41878a3d947a09da6b6c46d0c7935ae20d8b1e9ad30e8431e4d6793460fc26b2c4490c79358e13e89e3161135864f3827c9abf13c43ba87710e9e1f242068d5d8bda3442251c0af0945356e20d86169ab30a2c37580e49aaf0f7c1f88d570819128e2518c1c9aaf268c3a44bb7832e2eda6aac74f0dcd28460cb8a109aa7105c30b4d51931e30726a7c6cb1855278609c83f113c2038a622c459077e05046224d4d828e08ec01d83bf0a2603a4350869f0ea61d8c2e6864b095d352e2078c4701c5352609d80e287370e6c2724d478e9e1dd2622c4b1188a173a6a2c54f0ca11d9639087649a8708ec6154d359a6a0c3a50aca1507fd350654383309a7f26ec27a49b393660c3a69ec8a10c3e22ea69dc10105a1277e4ef82769a73051c5a74d378b9e34d63a98708931702a4232898b14e934ce10f8650874b0f3c1d24b9d81562a04187800d173934c610d816503c1092e12c824a867f185c28e8533067d34be38187070e1226ec34f875309e203a41a485cc9a5b0c7c1b04d2b9a161a7c3838c488f0305dc3c0412982520362694c0cb01c5349e084810f0232014c34086869a4b1cbc3784d23805e02940744d2187ca0f9c4cf4d1f819203144d8426d84da09bc32e4d1d8656100268dca550f41346650386369a2f16c432849fd958a27f42e44d158a1a0cdc3018357076e176c2c584f09a27274c0b986e50ce22b9a688c5ff090a1932687c631139209d2686c3d308421332685c0a902722c12684c3a70752326461c835681eb03d409681089a0f11945bb4d058a16340267cccf90c1d340e3dd873f07dd34062678cff89a62e7a08ec3e307e5044e089811d095533f64df8b528eb722cc2698792842b1d6c48e420f842a083c0dc4cfb878e173267cc7a519ef26fc53a46bb96ce1aea3adc4d30eb533d61178cbe99e70be417d8a1299e3085c5094cef80760c8a676c8cd09a6289a3c0c6870acb05bc32e43758aca0dd43c04ce199c22542675c3e107dd33a640b88ff1425339e11c8ce582860c3a671c4d3148d3386269879e99bf11842ae862e99bb062c0c18a3a99b70c7418c83ee95d32ba43ef4cd998b632345094cd7923a23d44018a1299ab15fc41f4cd38286315a668c237107d333e11f8a5a999b332c330872d805e1cb2665c16d032206e235dc6bb02f933260a18666998f31840734cc58e360ce427a4cc38bda189c3148c890e6133060df8159037932fe0a3830e98c331840de4b1b96360f1a496c92d06f932f61328c1e9977133c49c4917922e0df265cca4b11292b264928ac8996f08c40df4cb5806a04dc07449258ae215f4492837c9593257c48f8ac8992b15e464a4cb38bf22afa658c8990ae22252657c8790ae221d2656c30506061a1a655c7b90e5532a660e8adf04ce09a40bb8ca78cc23142652c13f09610eee2e783bb078a1a1a651c1b9001a06f2650c1570f29164632e86610d0e16443954c9f807606ea64ecc4104d6229264dc01f003a039a64cc3a7075a173264bc38307020fda64ac57f12bd324e08d80e299230e9c1d584ae991f00bc00c81be99130fc41c483f288131024278448d99121232646c31d06320fca53ec511047629f2645c133023a038a644c3e108660fc2643c48501a92b1e1ef83e3158e0352642c6850d0e1c4432e83e307e20fcc1c4832299070eb41d5864c98830c743cd43bb8b9e17241dd8c40909f213c1be408986ca0d7c04480469903185c63fc52910ad10ae24f842a87db08ec0a383ed061d31f64b184d30f3931ee2108b0698f3164c2fe864c88970f8422583f098eb31d431c4c778076243a63ac57112c131ce4b08c7189a62912637ca3d04e931b62aa8c6b8b9231a62c58650986f30dc3634c59814e3162633c939099e24da632c529126d318e14d88b298c3063c060828c91b323641be4c5f82722d0a62ec17310e9316e00f801d01c9316609c8c5794f6271262ac72f0dc9314e0b98a8098a30be417d8666989f))) (q (q (ReplayFast.packedGroup 6 0x2f450a4ee585ba21ea771c46d08ea24a26a0cd4107f53b8667682f111c13b7e11b8a7b18392e8e30085fd17451b8e37182749dbb14744af4c2f889230ba76dc139166d30a62fe8c28947b17ac0538a3d18913b665e484491cf93b5e64a887d0aea25c276ac5ff0bfa2dc65b889448c9319245014ed38bd631bc187440588361012768c4ab070612ba321c97510f6190c4b74ecf85ba1902766c505066e1db2024c0490215394618f83371ca13b2e0a48d86994b0f146524ec9866e1032763c61f1d813b162ae84670c6d3b0e4d8828a9d83157c3184e7f9cfe09f275fc5ed18f13af62248bc883fb07f41414a0f877e283c258491f85ba28fa3fac7f5136e247a5ffcbff15bd3aee0b9827c9d7301fc5094eb783162d2a75ac45f16ed3ace20384f49d630b5c31d4d619ac21842757c167034d3ab611a8a129d5704e452d4ea98eaa089c11a868684df09bc061828a9327264c306433d88420cf25b1c86110b2216c42e85930e4e2d8c2e44ea7926e02bc4194ea59b762432365c19704c61b2c72b40dd81ba06f2751c6cd03793a8607581a293c7278c0714e9f8bfe224274eccdb0146197274dc2f7116d3a661b483610a460d0274bc8990476210274ac85504762552743c8551096214c74388589d2722cc748c2f711c13a3e42b895d0a0e257a746c95f0a2624226e5cdcb04ed3a2e0538139150135a66b4863a9d1300e459c4e8790b639044304e85931e26fc55a82769d0711b423a88aa9d030c3c13e82750472314473fc0b10f71358e0538d629cfb106c4be4e7b815e0fc2611c09d184539e62f183990bb939de0bc87b89ceb060c1414e73842e1932738c1451cdf00d40734e6d80ba1e22735c03b114d39a629488b28c5f268c4df862e9653268c594418d89ca058c0c6416182c21e4a733c54d05913996345869901a9398e4b28e6185ee22ca3d8c7b10591397e0bb816f0cc139762b985671259396e17588ba9beb36ec60d4c15982a185a6dbc5ad0bb9315662a84f49873116405a83df16b12f36236863893c302a44f04b5f847a30e2563c31d158d1c6e2fc8b5e812b027404a426188ae186431987b50f8634443a383df0bfe121420687bb0e7e0fbc3df8767179a085c55f811b075a007c25584a700fa199c38d833b07021a1439985930791097e12f806304c136a611f8da89a5f14146974c85991a32122e0c3a70b8116461d685909a4b181c6924d93992237d261cc5131871344e1318d129a1b00746864d218756364a2cbc3ad0b2d30461d38c109a3f0eac6db49b1804226c2674c605130d1c0600f8d1e89170eac24543b18e020ec23b6c6030ed912263118488995f0c746904ac7803e2b1a612c92f19d12cb63e98b2c8b2b08ac2ca40858a66021219fc02b067d09c61388c24812b09bc04a47f988d21fe2492c56d1249325664a8cae925324a41be434180560d0272cc2e11415395e283823b03712c3e58781b69a1b00d40178d0c8f8b098c05787c50515278623289e0876711041d946cb8d9609d272ac7770d9a06e2729c56f0c7535260658d489ca30efc28283508acb09dc13a80b10ac9393e16d863c9b77065c6dd4e4d939218da71fc55f1c7d36ee2868dba926324c41be4e4b9112390444845c18b8a1702724c3370ed9391e16481d91489391626f83fa9c87157c4b1433d80560cf2720c5050b26357a71fc9bf0c6d38f61e08149096138ee1e084ae9c7318643264e1b8bca386c2f14b2787be11940548b269c6f1d1c4dd84f117a2104a6c8c605066e032c6c884f09c6b0efc71a47b788be05043db4b83934626fc5c1468f937e1a3a50aca15080138d609d845f0f6d38ce0b886609c63157c5624e2f805a0d8a716c333073a17926b3c14108b2359a3a1c0a908ca1d0c1f84e2b815238a623288c49c4f0b6c712c2f119d9388e16d82ca9c432dac1684e1f91ba08dc4384e1d91b608dc43746dd8dba1cc26b3cd670955386e2a485b89c33164c49c45c19822170435b4e17828e2c12092c12501b100c6055803101d138563738999138e1eec6024e1388ca2e9a708c0b5014e20b2707c45f1405383630c8b509b2b263c4df8d9504e9357e19b85ff090a357a4f5c92913d52b2e4948aca9c172194704c1731085381e3b480069bab3754145462f965e18ba702cae30c25120e22784830955380e1df84a69c03117c0538ac29b8f11546e34d619ac21eba6ffc44f0906129a53fc1b914fe18426fec7271327264c5624dfb956a09d25aac45916a937e60c781c69bef01dc56d4df5841a12c4255807f023e199a21bc10f086e03ea6f9c7b91bdd37c610b84909bdf027c13b439f873e0cba6f6c5690c7537ae03b80790b9d37a600783249bcf01e403a84ae9bcb17dc285860c9bc702a458b4baf937e268c5d783ee8f6f1edc31b4af785e60bd433586850dae2bdc226845b1b521cc41218de18c36156c3184af78d0a1b5c31986370c36187457b8a130ac6090a538c9bf1346115c5388b3093cb032c13180af13ca30726efc5991425377611f8af78aba2bda6edc33708253766226845b0ea926c60c981911361375e3a384129bab06ac0724dbb8c0a032c19b8dbb082217c4692c28b1a4a13d26ddc6051b761d326e9c14708ae12aa686c26d0d0d021621083d306ce011c04280871a1a132c2208a649ba30274056865c9b9f11445094dcd84da) (ReplayFast.packedGroup 6 0x186422b86330f82279c13a808f84fa023c13380b7194d06960d2828c82ff05fc5224649828e179c22b8648968f058c74f889e82c7058c3048b47128d3c6e05a8d669e3311d426a837c9e2f0ffc22484aa968f133c5a381629e2b256c2ff89429e2725e42ff894c881715cc2b3892882c7058c2054f1185ba18ea787c4cf09ad3c36421860710a52c0e26c892882c7058c5814f07979e172a0b1cf0702c60a84417860310693c2e4a28c39126d010602080689e1308ec6b84f0782c62e525aecb5d0bfa180445a4a5d97462972614c961185225da5cac2a117293c162a08a12928f3c142fb85f9128d3c164a5860312d133fe67f895c9e0713441964eff88ea0df277bc95f1ddb143c4844eeb864e0df2773c54f12513b7623a8edb88da24c2636c47318d93b5628a890889af135c3be432d865a0df2677c157000d32662d3837c991f11d4636c57d0c711606196858109c9307e31e8d6908da24a25cfc5a90a3e176a5cbc571134127ae4ce8bf113d52d1e2fc894495c72b8c55e4b2b8a2a1444486416382c617dc2fc8b7082c7058c581c94b0c0630ca51ecb971605259e2d680688feb1d9c77b47178236039a2f4c09701c5148e1068dae895b133c731416382c60a7c205cefb1dce133c78441638816036c1398163095a0ada205c0db04e6058c15b830b1db9058e20581631e05102e0b1885702c60a6c47085eb0bd230744cc87070816058c3fa8a8312bd102e0b18523081608ec65f895108421c5a2f4cedb02c7133c0b18f0689df08dc65f4163899e148c51e8c1f0c2a17a42f58c8f015e30745ac86e70dca2bc44e3867116020c7c64c845718da2cac4b3803b01ca33bc5a38223045e3bb42ba8bdb0bca058c1db84ef173d33be0b5817317b63bb25a3c0c100762d1c0db4c998bd6323c2f480af16b211244b38a851da9323e2058eea89df14342f582750dce1b94391867106ae13bc0dd4a3d899e28f460f4c6d88423c12291c52301b609cc15b8f09061631b2291c29b0a462384636ca19183d148e291885714323c1a291c6170816148c6368f030a0214a44b385e70bd608ec7758c1d0dce1b944cc8af1138e19c43a987070f763264673830f0c66369c66f811508a202bc2f48b01191a3364647865b04261c4467781bc9dd724e430189329db7102c49b4c6d8c2e148c78186170a52259c636803b0bd63b6a636cb070c2e140448885eb0816240c60e86e50ea61fd4057823b0bd22d642248c6d0c71148e20585190a461c5e484803b01b617ac7538c5e8817102c38b8edd899e307e60f829b1da73bec7734c1f91ba180c4714b378c0a229a38bc8e1095b0a6c784440b8fea102c77f87f5081612b420b841b0e2e3c140a385eb1e0e2cac01d8b368e2f2a0c5cc44ad8e2e12b47814b2b9216180c4824717895a185c2058edc895b185c20585291432259a205c40b053e3c24205829f1df6133c773440b895a16ec2f385eb0e2e185420b841b08163c0c7838f050476051c65f8ae51da61c14383855502d6263c38f84e504ee0c7c04d8b2b1dd5102e38b841b082e12b41f584cf10ae16ec746840b028e254238bcf0b147a215a205c5e70476200c47a8909128a0c3c769803b0e0a1c1c0bb816f183e2d144df871f0136102c318866906aa157438b83249e17286451e8f069e1322cc30389449c0f0fe4272816309a2381a6a0c46d1a81259e4b3860312913c1e42c860310a53c164a9860312853c0e4a2860312b93c062388d40983f17ac484803b168512b63fa84ad183e3bfe14f8cd599aa3bec5418ee69df7181477f4ee7916a181c4a34cd5916e181c4a44c1f895a1fd47738c1f19aa105c4aa89430c062a0c4a94cd584e6185c77d80db19a93bee294895508e22674271c4e307f53b9e4b8894d0c062a0c4b54ed59daa253260fc147095a1fd42f58ee7183e1b9c4cc87670e0e0c3c329847f0956112431c895f150615e4776822f10ad3bb6438860310ed3b9e0a387f50bd6307c37389990ece1c1c187865308fe12ac2248a850c72216c1178c9499ab257c6d88ee6895b12b466a829f1dda185c2928f010c0a181c77d4f01916a3bfe30188ae9ddb105c4a18607116133562f58cd5183d3b56301896a99ab12b43fa89990e0e33544b181390b760c3c74a823b046e267441f8bf10ade160c4274cd5895a335451e885e99ab266438389f10b763a5411d823719aa2672256c30b1daa036c13985eb028e12b414286050c0e0adc77d841b0ff624644828eed183d3bf61758cec9df7185c2928946895b17ac2568c1e9df32e4c62e883e895b12b40a387f50dce26643b38707061e08ec77c861710ae0a7c29c8efa9df3106c77c829f1df73bdc4534ef990963bde5048d8e895b1fd42f58c1f028e1b9c4cc86730ece1c1c187823b046e08b4256829f0a6222ec43286170afe061c31c83f909c912b60a3885f10921f4c41f857f147e194c31c8bcd05ba11fc224847519da12b442782ef014e042407c854118213bd63838ef38f763bc67658af7197d3bbe4c2848e9ddb0efc37389990ece1c1c17a8ecb061e08b4335875d1b1e12c4219848e9dd7179c48087ef11da243472f823b15ca32fc2ab8705137e37025a8c5e716a11fd676a8b3a84971fd412542478fea091a1bec7f506f909563fa8254959b1fd456649a18fea2682034c7f500d13ba60578b0c9dcf)) (q (ReplayFast.packedGroup 6 0x2f1c0608de50f5a1d9c3d789e70f461f0c3a3850b1eda16742428f6b0826103c1d485ed07ca0f9c68885991e920504768872a978f37943d289bf0f5e279c4d28bc71b17050418782391c1a24ac47e88131d0231440bb8df31e912f1e06b850b1bca1ebc4d286cd178e0a1406d8d8b09ce3d826c5cf5f0fae21b443484851ec92f1e11781731eaa06fc0958bc68907120c473829316aa2212659c2390ccd120e653848505260fac78f84850906183a653c94509a61dfa600c4d106f92e2646c8704966326543194abb8f06168255bc5051b15298e725889891970bc446548d78f46183a34cc7670f59120e3d6876713f501362428337009a1f2c3a7876705f6104c2068e3b11ad01360a08485066e120c2098b69081a17b41f382fb05f2344406885990d2a1a6435387550d1603ec22e804d1da2042c35a876a8907050424287470ebe0bec2418e3b1da20be45098d810b323442517c2f900fe360455b8a1292db32cc46acb890c1d035e14e829301ad10a630c8c0081af035c21482a111cd10a606b842911a923fe2328f1c91ab0a844ab442981ae10a4150889a8853035c21488d512ee25e420f894f1282238e05a8c390bde2aea46ac8e311fe107c46a8f33127d04d630c84851792280c6dc87bf026a05243b38a13125f0ee425348ff92ea3ccc4a548e387d63ca447f842711c60fac1308f3091c71fec48c88f1120a253422b88e3179123fe49388fb101e21744ba826108ae28745e4890f11c71eec3df873f0ece0be417d8e3d194e1a1c333816f02ee397c74e83e3166110a606b8429054225da321c265187110a606b842905422172214c0d71e1e10a45178643083e235449c89150fee23bc4818e4112763cbc43785791e223892321c141145e249c47d880f127a243c4a584851e5e3894315887b05ba190a214c2a10282116405a88d90ec212ac2148485143910a61f5842891b3263c4d18a6291ab252c20f893281af035c46a88eb11be3ad447448d59bb6035c78782851e82183c3d787ad13ce1d9c46a881711fe21844bc896d0a16050422f8b191e8e3d246c948d59e7e2d5446c841d171a183c3d187470b3a036c7b688e3075a235449048e38c1e1e8c3a384851ed60bec3d687671d6a12147b3891091b33ad449f48d787ce365c62848d59abe24023f3cde7037d167618d831d11e2121420640d79e1e0a1406d80d7110a235c3f388eb108e237c471850b0c1e1e8c3d687470ece237424288d911b6107446a83371abe38ec209840d0b3a0f9c08d868b0d32034246cc4591715189631282650f35086e26888d881af376c10d80c11e1e035c44f881711fe24bc430896d129e142c5aa8f470c1e2c644a087a30f5e08e4114841d0e8e279c4898f49066e199c243841281af086c0608f0f01ae216442088531e5a121420e8ad110961e8c19b8dd681af086c0608f0f1e9e0a14787821b1e7a035c01380c101b62b443d187471eba3d6c7ac848505ba075c7b5806900d639ca7aec41d171a3dbc7b64e7395a21e8c3a38f5b090a104c18d83a905f639ca79ec0db1eba10745c68f3c9e9f225c448850b090a184c3d18747082632cc19b888f083a222210dc21b1bb7224c4ad891b11e61ffc42a8cf195a21ebc4f38f471e920be47a7421b9e1e33c444f881711fe24bc430896d0c1e1e8c3d7874713ce05045aa8f471e92296c4a0823904521074333894f1226121c08d8dda82cb059410d4cf19e1e3d8c42c8841109a21243e988531e5a05042428ad1083a1eb45c6884b0ece38ec6af82fb13023b442cc8cf09ec73c3c1428f63083a2e3430987a30f5a1d1c3b38f6d090a3dac17d82f91ede221c44588971112357c19b8e3b028216645b4866b1da21cc27b7cb8d0c261e8c3a384851ed60bec3d6876701b605047a38b19192208e46288e730d2e0c6c06884129edb184c3d789e711221fec48c88f11e8e2c647b4cf491e993cf630987af134a1e8c3a382fb1ebe12147b58f691e7a218a7b5c01f0046104a7b4c6130f5a1d9c79e848510d221ac4368f679c7639ca7afcf5f10e13d960a0830f05f608e47394f639eba3d647b0c2dd1572086a7aec60f0f5e26947ae886f1ebf05047aa4f5d96aa225c431850b1e793d6e4488b5512650106012804082cb0a340b282c89eb30bc44418b55118d086e14682c90436069a7abcdc71bc23d54398812f027a19aa707c1411c1d3d56117830e9e533ca442f4f5388b202d45d34f518c3e1e6a739c60f0f5e279c7a38f490f461f0c7a88e730ccd38ee09f8e3a9ea33d1c30787af13ce1e8c3a385ef0bda26b42b2840f0d2a366a7a7cf4b14b63d3611c8c509e9704bc09e86669e93397c73f4f4784d2027c4d64f4585ba28ca61dc3a918753d0e00f802317021fea7a0c89f1d6a227279fceb510bd39fe73f82749e7b08bc58c4f1988da3c6279dc2f111a13ce62b889649e6f16ec64a4f3585e223323d3c6190f4d3cce24281411e413cc64a68f2b127d3cbe2428f229e5b214c4288f2b890a3c6a794c85304c22142793c06b00d13c9673987290c99190e771870b0ece12ac6c784490c853b8e43d8975061e08ec5d88ee30c853c8e0a0822f02e60c3c54087050e1602c44c7876713a612bc3dc83c118a13c8630c8e0e9e3f226c49e8f1b87be3c6a047c1730dbe023c4e94c53845e314a78ec0b50c320b342f888c4994f) (ReplayFast.packedGroup 6 0x6fa61fcc3f1039321e178882311bf0b6c711863b0c7a35a42218e6706f91ec63d88a6a8cfb0fdc25880e900f2325c1a683c9007e19f439c47b1990e1ec46de893505ee22b446f8e949d5b37847564f8b9bce039a7c4c2690f3536f63d88c871b7a256417b88b11f120a7c42a4f898ffe23cc48d8ea09f0f11945e44f85990a000406a8485149e3b441914f81831e00b40e34f2b805e03a26e7ccdf02de05dc6e78ac50f8226944f38ce71b5d373e057855d0aae32ac3828ce71b5e284c4cc84510f762f22655c98f1d0a09dc2288caa99bf18640578adf150226640a187bb1792337c6d38dce91970a7c42f47b1990e035c465882d0f6224ec7128935028e029c79582dd10de314c4288f4f853e2f1a795ca0b126d1ec646580d7105a321c3d88e2505ba21bc70e82f71d1622b40b98e948f63232c06b8c871c4a24d441682f7115a1ec4053814710de314c74ac29f10a1232e64380d71b7a3a544658f2b1061232e16e88ca9e5702bc439813918a60bdc42a829f11613a566de8e951e9e254274ac0d71b7a20c464382f705e222c467682cb059203cc0e481390b761ffc479891b0d1a1c14187829f1d291a3605786af131e23640838c1d15be11242298463002617bc13382690c8219842aa868c9cef307473b8ade9b7b035c7c280af028e0bdc17d8f810e0a1a743b0830f1b7a2c340748c9100ee314434b8f2a9f0302bc22c88d89e573cac22c8f808d1b1cac2c7868c9f0b035c795882e9f07360450985970d192ca64c78b288f4f20e43d3883a990f321c4ab893d08b23e0a33cc65d0cf200fa7c1c0d7190e20e44ab893d015e051c40788d90e0a1a743b082fb061e2c3425582f71b26121434b8f8181aa080e1348202990f035c6438831123623cc3ff8935015e183c3d787a513ce19d44d189ad04fa17c458080190f7204e452d80e900ee3142643c0d70c1e1ebc3d287ad13ce19d44d187671b7a3aa417d8b55105a24540a38a5b05f2321c05389ad01d2099c7bfc077001a36ba643c2f7028e09d413e8db304ce09a40558c510cba01dc03d8695190e039a754c31d063223bc58088269b7b007c3fb8ee90f9d277e17a8ea91b790246048879a81af035c59d411d8146277c08e4f7d807226c20a4c1710cba1a1c0a48f7b846a29e2659c9a513ce0c3c6cb8cb29ecb15dc7b24f79916a22dc4578e41114d3dde2588d9300fe39fc34586850d5619fc07d8109021602c41c381ed00a53dd60b8865c9ee70bdc45d42cd84c60b327b8c89d0f4e226a7b7c1590339080e05182029edb13444464f69940a27ea08ec0a302393d9e3dc817104e93d962b4837c84a314341284f63890a380a06bc0d714d53d8617b888081af035c17b875a8e5330442cf87290f160ef43354f5f89a23a0a4fac59313e93d761ef83e301a5080e1f18b58830306041014f5b837a328c01e4f3f9e7e21727acc4d1109d1e4e55c87929dff11b477f421b88da11d410d4f4f941625527a6c0b5134d03be0778eb689af135c4ae4f49971a25a4286890e9e830bdc4584bc785ee22b203dc07b178d3cfe3d3885e9e7b1ae432384f29e630bdc4214f2f85ee22d2796c2f7115d3ca617b88a69e3f22e445687a711753c7617b88b89e2f0bdc17888a08307060c3bc4dd99bc218cc6ec86869e1f08dc52d478185da1e0206bcb3b053a035a772cf111dc70b742c1856f0c7a11b41be4ebf9d7e103a34cc6990c15298e53188969d4311946ed87c117912d6e5ad84f69d3b11b423a8c009c73258c48e880311ea38e2740c2dd10c5035e15080d681d7025c13e40d781ae03ac5bd4e738236103a725cde70379035e06b80eb16dd38e67068b719bb61f0206bc0d701d630ca06bc0d701d62a6a06bc29301d62dc406b80eb0f461ebc3d68747134a279c3b38e391c963a845214e4b934a279c6f784851ed616740a08c911bad38e640388f71242375c44b46e18f5e183206bc2930dc2214c54487ad0ece121406b8e3902823c5a71cc6e11e5a21025b8ca8916e137ce11c814914b51b8614986e115a1237e49f88df0f823832370c14101ae1e8c3d787ad0e8e26944f387671be612142558f6b13f6167464884491bae1b826f9c7af112237be4f389a512321fec4788dd691bf279c4d289150fee23bc6eb40eb81d6237c4ab88551bde0a4c4494def8ffe23cc48d8de50f5e376e4d289e71baf362c6cbcf4904d237ba6c5c2f91e963d341874be788be3a12517c9811425219e117886693db0cac295835e81d703ac53548c98596120e56e83fe81d7389407582931136217440788fb124e120c04b8a45028223244ba8e0d0f8226944f382f905f60c3c13e8277047227b2464c89b012e314c43d82dd1571120e15f80eb10ba203c47d8927050a036c4a58485090625d430c81411c1a01343da87c1121e1f0c4d28e3918f23d54187858b12de21ec11189610a562f9a241c0eb057e120c49e885d01ae036c0a088c90e161d9c4a5893d050a0504242880f11f6249c02684ab121e11241fe832b12c123263158f551dca3b8a075c0eb05e2230c3f188c1145e2322075c29314be03ac5204a2f828212145448a5b0f461eb43e1876705f612bc7688981145d2f1e03f84ae81d737943d787a5134a279c4df8bc701d6362c2738de50f5e279c4d2809704fa05cc0a08f6104ee21b418788690fae09a47b44bc78526)))) (q (q (q (ReplayFast.packedGroup 6 0x36ec4b5408f9222258c267896b129a258c49588fd102614a401d85bb011e30ac76b87250eee345264bc0d50d6e2ea44a68c151076217c44e8f7112220a546fa88ba982b035435b8ba9084a30525d4c8ff17513066185883305423a4a047c50d045e05cc60c87510e8e1b3464b808e98330cdc28683df1a8e104432580c1051a063c72a84f697532ea472b88409753306406d80d50d6e2ea47b8c421067e02125d4cc1917523cb4715c6191b9f0f7c7154ba9852a222414a888b0fb62ea266fc7250eee1f0468a8555158933264848945195336ec45946a5827202a435289dc98330bdc5f1cbe310422e661568880972b04cc66446b7972a306435b4b958d6e2e545cc4c2b934a32a25d4c13908ca3e3c6854b958d6e2e545d4415d82ba06725cac6b7172a133c48e4b95972a1adc61584cf11ea200c6e74c2b8d6e30ac630c2f716f930ae2678bff852a22525f4c2f711512e5617b86b716fa2e5435b4be3852a0a8440f46b78d6e217c40988fd125625c44b582f711760a54150889d07c620ea558c03b03790f8e05785930a0e08ec17c82fb0e72314455886e50ea617242e683851b020f8a558cbff18391ce60a18ce7006a1c1c34f86c918c2037a1f1c0d5093e08ec2838593015e0be417d873902de05dc1f18c508e7309f44c78c2a8d6f035424f8be90fa62124426885b10b2395c4208f1f039f164c30c82f105f20bec39c823f18a22ac466f8ddd047e1a1c36782371b521d543da87c10d6e279c0e7826718392ac6057845115622f8a39cc73919bf11845ab4739815e1ce40a187bd861e1c145ce8f708e730bec17c8cdf0b261864628866b0e722ac467985571b4e27f43de85050ea60f1c2e54ab1815e114431987c10f76279c39f8c1d15623cae00c87b89e3f206c756c2a11e61395e14a8f3097d3395c405892311f23ab478f43e39cbe1ee46d783e317d132a64f38ce719513ab614a8e9a9b9f08ec17c82fb1b9d395e7958f8505423ab258dc5070476395c0df8195006a00ec58d4c2b8d8e1e3c61581bf0b9a00d458d4ead9e7e3ab25adc023003a00845ad81bc9e570ab414a861905ee3cac4104f8585ee220417b88a90fbe229475046a58d4a038a7b8c9bf1b4e32aa79fc6191e5731244e089dc9e3f3a8444c4ead8f9e209c4158ea1103d399623986389c8f0c6c2784d4787be3b22611c4510c652ade19b8ab697af0dec5eb4b0d866e2e046a384f6830706240c146a3887a0f8c07d467d90460b6440e45b7844e3ab2214c1430d0d035606a8ce084c311247c840d581aa191418583eb1f1903561788ced0616191406b80d504c210a417b816b1846051c3518b0d1ba60b6c14180970cfa0a4445488b90c1e1ebc3d287ad0cea268c3b380e9001a11642db467d828e1a8c06a885d109a183c3d787a50f5a19d44d1876701d200346b285b7828e16dc33e4dd3917636f6148885e961b191406a82610616035c2148c2302d636f416d8283012e2c346b2816b05b60a0c04b8e2301e6051c6e9887b045e270a6e9c2db1c8d37463b38c909b7b25d40548b0d828e183c3d78675161a03a2611c30b01ae36f441d4b0d835e296a214c2f705e205ac676829511760b6c14183eb017d0986185864507d61ec42148457161a10a4322830b07d61ec417b888105f60be444580d7103e035414f826110812c365bb889a885310a406a82fb05f20bdc58684570c560fac5bb8f1f124e0a44130885c961b0aac14a82f705f20bec454884304c3051c22b826117921f043dd89a50cea1cfc6738cbf184606bc0e980e68853115c322830b01ae10a418586451ba1280617b882088532ddc41c40d58c8a0c2c1f580d51401074e00f8e6481ab191418583eb03a6115c30c8147085212c406a807f1e5503566e9848508ae051c64882fb05ee186431987c10f7619d439f8c9b1846314434b80d501522c32214c761137e10a2795c633138232fa500cf9518f902b60568f2a83a7074c3d88f951402374606b8cef85ee281e14a882094030bdc44080d7103e0a7c44e84570c322804420889d08ae2f243e087bb0cea1cfc6118a07134a339a503cdd3090a0be417d82f71116221c3ed87dd18a21a1c34b80d5161a33bc6e841d38f623e547b881d305ee0a4478f47a78d5e1a720e9c0d71f2a1e9c0e98f3f028e08bc7c28457140e2f227c2c22f028e296c4ba41d383a6217c538cd0710b9074e0a386a305f20bec17b80a908b2074c7068d0714e21eec49387050d3a1d8439f8d8b1b06348c6858b0d0e2a1a5c7c241d3828e1a8c0e989749f2b3e347138f9482c305841414f978632003c11d8597064200fa4e1c30f138604227cac2f11f1a33b4711863d088635a423b41d3828e183c3d687670962074c03f8a5a83a7051c30787ad0ece12ac24284b119221e944d18c2319b61ebc33a87ab05f20bec17882f718a2017434386970da2035458680e714b637447cb898d1f2a06b41b7838103a60fbc2f886889f2f051c53e85b69f2b19ac39c898d00760f220bfc17f05053e4e26889608d47203c3518c9a9f2328cc44a45b785f60bdc0a38ad10f5e0be43d687670f4a268c33a84ab0962308c2db8485078a314434b80d501ce038c00585a29f1f02a434e869f0d5e268c383810f07ee0c3c17c8ce7002a0e341178d269f1b1ec452f4c87990e207a6dec2db059205a43ca4c978072) (ReplayFast.packedGroup 6 0xc3a548c7cf104e20ac13082f905ee314454886c1016a18343d187af13ce09dc133819b13ea2a3a130c5111bb61b82059c0b3053a098234bc6850e66164c55b843f8b9217341c283c6802b0f7c5278c89020e005402942618522207a059c2f10166208c149888281431a5c33d860d0f5e1b343d18747014102ce06881cf190e0a4c4208e970a2218343d789a51bae321c149888b0fb60bec17c82f718a21a5c33d82931082144430687af0d9a26943d187470fb6221c18780b310c60b7444880a104c22c5a059c6970cf6144430687ab0ea61e944d187af0d9a1e8c3a3888b0fb6221c448843f014302cc05081031b36198438d8b8119820d1c01e443f87be2c5c64484530b2e284c2ac85c887c3112422986410b2e395a1a2c68b0eb22684246864d07c2165c231834507ed0f861f08453087d03460e7808f107203440478ea110b93ca611f8dd7827a0c3a67dc4491e8932ae73f8f2b04ed29c64f386b51cfe09dc08380130f710d161c6810c81a3023c41c82f119da0bdc45c8293113602d40688705131e236413e844902e625847a2887a81a3023c407892710720bdc45c8293113623ec6ed8745016a08ec17d82f91bae362c18786df0d2e04f44d0834501a23d747c449a18bda32aa1a2c2f9011e203c49382fb04760bdc45c829311360c3c09e868b0eb223ec6ed87cd0e8a02d406a849f068a123463c8c32868b023c493880f05f60be434287330f321d443a2823b07be2e042078c8907e6192c4d08c3b0a260d142e649a18f321ddc11d80d5093e141c55b8cfa839f073c4b88a711342023c4ba892b11fa204c17c82fb1831395e2aa85c8983302bc30787af0cea279c4d28139166626b456f800d03f926860e789a118322272655cc891b01306e09c80a901c530660d482f71ba5102630787a3137604e4054840915e929c64d081cf10760bdc256c29d1175073e0478e5714e218641f581cf095a036c05789ad16ae183c2f884610f461ebc3d287c313ce19d44d189bf19062b7c62d8ea907e6369c00c8caa895b073c17b89a10c8a306c60c84ad116925fe4bf860c9837306460d41cf94e2268404780d5093e23ec40789271e5220e40e78c3283fb099c0fe4f29811e3a8617b829d117125fe5be897e9b0f050c52d467d8cfa207a538c9a11a0e29c260dc29d151d29c617b808f11360a4445c49a1934229c44b8885f011e25d4288860d0f5e204c49588fd1bb529c64d08a71124623e442d880b1d4129c6538808f10ba2a6c60cc6190a06361a538c61914e2306423e4a71811e23ec40789271d4126864d08c1b13422e6c0478a711e7e268454d8f2908fa3e1e3d289bf1f0d3ca6047889b1cab20e417b82931171268604789a11caa217c4ba8f2912e13e16214830e9e53379478fc7af1d2726946244e55811e395472bcd0712dd39560478f3f14e126864d0883b113a38ae17b82931175268604786191342216c4b78c191bc926864d08f310c32023c17b85071b0e22e24d0c9a110820a4c40d49a18c32023c28389a11b0f183460cc7a5137e27724d0c89b052620e2047c9a1011e306414f8a0185ee2e824d0cc1901aa26845cb82f7011e0ad414f8a011176023c14f8e2b115d268617b80d5011e306472a89a1053e21946c38c7b1e5126862bf89a09b0f361c047829f056a280445b8593015e08dc09c8d2f9a5e0c3a72ac08f1caa0a7c74d8d8701aa127c17b88bb11521f7c45281ce9cab023c15a8df5853e28026c3c08f1a570a7c685c2ab1ec1317e322829f1cc530663228e63053e023a5d4c5791e2127be2a584da92bb0ad4155881e885304cc214456184c630720fec7b91b5e2e546c3408f81aa023c2b08b971c4a07f406a808f0ac225744208f1f015e216c48f883f027208dc1878c7b1096133c42c85931a5d257671282db0c7a18ec6b4846b0ada213a35bc2e5147d15860fe885687c70f8c41f8ef9046e3a2a1f1c2dd1e22325c2b7863d08d6213a0fec0d50ac231ec06a81fd183215842108b1f01b63dc4747895f12ba08ec2c982f716b623d448e83e3116507f604780d50ac2306406d8f7107d6389435b863b1ad2317c5d489ef059202fc0fe4c1981aa158463d8c1898bf07944f7ce670b0d1ade16d88948ac30354047856113de1adc48088ed0fde317c5cb84cf121a242c17b83e3114d317e48486b78ac2035404789ef015e00ec6858b970d6e33b41328c5e8d6f1adc16e8ef91b69342e6fa8e25123e00ec6858db50d3e05cc3838c4910f127be2b080d5011e27bc72a8889172e34ac44c4e559caa0bdc14a88a69cab389c31d863d08d634ac49249ef9caa0354047889513de389272ac9090ac237d6695895e992f11cc6c6454d9e2e388c164863d0c7635a4221854d1155158606a808f0ac22e5c60a856101aa023c5cb883293df0b6c35bc63b0c7a35a42b4846b06f9158606a808f0d6e30642678c97084a0a8474d8f290a260bdc45487df114a22d42c982f119da247c432817305f60be411d80d51bb602d43cc87cd150217242e6812b027a15841db8d8113de132a64bc0d5099e20dc41488350a2608ec41588270f9e164c4d085550b92376c3cc4c158542398235bc6b714022e6617b8b989753218c78885830ade18f4235888c8d6f023c1508c86811f035435b8c151ee2325c35b8ba9129a305441d885f1222258c04788bb099e)) (q (ReplayFast.packedGroup 6 0x123402681a1105626840b186450616035c26e8135054228347988e9b0b2608ec17b850705e233b448f8e0b133a15542be856d0b9222ac3cc8d7f13ce03aa09ac04d026a0a847b949fd89a224b209ac04d1d5a123402681a110562684322830b09ba0a8409a89cd941a3a6a09ac16317d2164c11d82f70a0e2d6c45281351cfa25a445349a185422e62418c0331ef920ae60a804c826b1f7c4528be90c3204d20d0c04d0342058c04782a1178d20760478936834312340d0888e89bb10945a380d6809b12340268df51035013640f804d103a20ec0b1808f105a20cc74e8833141a20dc26e8831139a058c047882d0476164c4158799134a20d60a0830e905735c441a44dd82c6023c416847109ba185a40ec04d103e20cc2678163011e20b44198a0d106e207441588359cfa20a2415c8350a1a20ac41387cf0b2625a611d89fd0aae15746ed87990f8217346e383c319e5207630c882b104e1f3c09ac44916e218ca026c81f0352058c047882d0616105c20d8831105e20a415b813510760bc4142848502c620ac41387cf1046013441a8f190c7a0b74791881c826b058c047882d082e20bc20d8829106620c43e788271056273417c850d066e357c4b4859908b604d24b4c3371abe2d542cc8cf31d122c4c6c1448d9caa0ab46774409869a173a1a2c78709a624da0e7c5091211008e6838f3a8043008c01084f4834319140d08601039e32ac44d41cf834218045f141a1811e31ca00ac0151c4904760d0828c8143045c04981d2802b0284054811d0bea183c3d289a3191a04e43d7867519360be43d187c305f6005460c89ad01fb17bc641401581fa222c17d80a1023a04e42fa860f0f5e19d464d82f90f4a268c35a80a9039e296c11f82370d0e058434082cb01e600541a2411d81fa102424680a101520474382898f0d5e058c047892711f6203c09c81cf057e1a3443d82dd059603cc61781088d1b0bec06880a9027239dc3548c510096041c087867b88a603ea246c89b011e1804246411d881203f417b811d02c6226c246c29f11010476050813905f20c3c047880f124e028407e889b11f604e40e7823710f60b7416580f305920724346869d047e314405080a9027229c43e6874505f619ac3ae86870d0219ec11b80d5093e0bdc4d080e901c625a424681d30c9a080c08e84531f2d25a605483df149e322418c800f00a62a92204c0fd0c8a069405080fd01b60c2c15e41a5968e023a0d1c1391892334418740fd81fa25a4178884505223c5a07ec2f701fa0a445be840881fb073c71182db05920bec17b80a1186217d430787af0cea306c060813919360be420487a512d2210c0d281a30faa21340e489a30152323416d885307be2e9c26a8c890892114c0f086410b0615544278f8301fa3c9a2a9c55302d2136a204c2f708110d1617d85f50142183c3d289a3015232343d786750272326c17c86b50f461f0c06a849f13ee08fc1a24409814230c42fa860f0f5e19d409c80a901d2326c17c81cf0d6a0bec71180f308122d8c11f8237020e0424004846300a619fc14888a90d092d8e0508c310bea3aaa204cc310bea028430787a5134602a464687af0cea04e464d82f9039e0b6c3d187c30c1225a42dd8645109a214c42c8ba70b26140c22486410812155463c8b63047e2682618cc311e3a191452e808e98630a544b48c29852221724b4c0a101b60c2c0d489691852182415d4c2992d2191452e8969011e3c724b4cc2912d20a5461880a11e3e183a533c1250346299c146496985e233b414a80a10352073c16d8e2301e6059406089690c1e2e8e3d789c38cea306a4b4c1cf014208ec4b485930a0e04e45d180a90c8211244e14ba3847615542e48e930f31073e2dd81cf02c63a7c67d85bb1746073a67dc5bb1852073a050c64501422d1c050864514ba0284614c5f50c8a30a2655cc291171321e020836098530a5461440a18b7602820a4c17902912c6e1d38b1a987708347bb41358bfe04d218cc31919551ca61d6872896ab11346dc42518c060942596c5f91d552c363018b0c93eb17f44fa4a9d82c63d1a4d6c16313590476134811c8f8b058c3e24a918c06351a4bfc0231875060616c818087eb058c5aa43e182c611f21b8c1a91e910cfe2b88e5c867b0cf419f42618a222a720b0c2db1d01034605180b384d209da050c0d105ee073c059882101420aa4440897f0f5e1e944d289e713463ca405a82770be20bdc17888a10fbe2294454864518a232ac73f8e630f720fd40bc84491e8a2192050c2f70fbe229445482f11142210c28882610c1a22043d789a502c221947aa813d0141058616d879281430bdc45487df18a20bc445088a51086098444082db0592388c07985110c1a1e944d187af0d6a26943d187c313ee08ec17d82f901aa127c18780a1068a025c0b040a18a2218343d587530f4a268c1ef80a119120f841f840b381a20bc40598a9106e2230c46087e304c20a74422437181a202cc548829d016a073c64387a30f5e1e943e189a513ce1b344d182770bde320c1b88f2906d50dc600e80210fa608ec28881bc86d702d44f3827704d2099c2f8827d05f60be4628836b10922cb4655817910ae0fd467d883e86d702d46ed817306320dac1b8837310d2335c67d83f4990f1834544851110a52a4e07982ca95232a4411f813d1526) (ReplayFast.packedGroup 6 0x84210818701d6008402680db1ee2257a075c02118f6008421080eb030f14e430b40eb830e01340758e2505ba0f8c77c81fd84763a2a0c3c0eb00420f2c21b81fd053e14e417b879304d2061c2c084d11cfa11a4455443798be07f2134c2f710c907f61e5804d01d6008406d8f710f2207f44b888f91016248c42d8ed916fa1f020fec0210f2214bc1e580eb03fa217c11d8021065601342678c491d1625ac384816b0b26141c3a98e5709c907f6178802101d60f2c02687911db21f040b186190f6a1f0c64187c710921f4c35a89e7134a0bec17c8139014e0c3c13e8277047e09a40fe8c510d0e004c53886a7086d1f1e4d28c4900991e4e139830b05d3079417447918042013406d8f7112be03ac19ec963009a215c47a8803123a2df43e08ac50aba0cf21e5c0eb02c6023c0108c7b126d0cf66d38c491b8e1c141e5872a81d700840758c7b112903ae71380eb004210843c888950f2622641e9833d13d91e4e07587910f2600840758791112a14bc24f85bb1d2e2104010832b113a1f6c0268c49099e225c17d87090ea61c1c36485930a0e17242e685550aba13940b58b1a8f2300843c8842104fe34723c8ce2505b2013409c8875009a036c010876512be08dc1878705137e38c44b141a58c8a06923b2c2ab1ee103ae0108c7b00422d2407540218eca008463847658042258239cc5250c2d1b060538b228a9b11b4446418d8c7a15a477f40218042013417882f719da1d940c682ab0c8a2d1c0478b99053e229c2a688b10d823d7c54246c1899e3de22a6c471133a133c48f8a850aaa22d443288b7027214142c982371a6a17220c6c04d00420bc467680db0616153415b87650a9a19145a387910f961f1c3608529141a15c4542891f07f20632360c645099e3a1c47b86451d0e04e417c823b0d82201c48088ed120a029c7458c49173a1ce40b787070e021a7c0714807847600ec6848807014e3532403c23b0272250c3ff88f312a6029c745859316be2e740b78aa48f971f1c44987cb150a11d42368f6c8f97133c53147c7882e11c472286168f23023c428888f123e21bc09c878d814e314a3b2c2f70eca0a7c45947658a9a242444a89a110ad153617b829505b6153234bc1710cd216662b1855b0e611226267837080430084638802112c10f2e4c78b7086a70b644eb41358d0a1ccc1e5402180420684010885f009a008409a8a5512b230f44a684850c8a3c4c488803b028e204c47e892b066e14347208dbb09ba357c4b888bb076e0ee41e0858b0b3214a40a38cf308622da419f87510bbe19d43668223198d04d6010813503430a7c7b941358042217c7b9802114aa013448886451e26253409a893f082e283424f8295113a25c4289823b0076204c47e892b05f60be4267896b0b262d7c62881a11a8633040bb8e5f0e02026c766869b01c9068636286c913761e4434b41358c8a00c6789808e8043295402681350042068414f864514ba2c4c7a08d0b03520fac17b82fb05f2229c45287df115e2e8430c8147090a280c226845b066e3904018859906a634420d0c02114aa01340d0864514ba2c4c17b82fb05f2210c45388a50fbe22bc458803b028e2e8424283370a1a1d9426e8d5f07720f046ef41a1834212221a9c7cd0f8e1f2c4d289bf0ece32fc6f08b5a80631cac5098715006e0f04257876b0ec619d438f8031064a0d4a0d0c163162606843c68f331c1a214c6f787c08f1b1ffc483880710a912262448f33052a2242244c2951125008652a84cf14aa04d4010829f0f1a122420b829f1399122602682f7114e22a445287df116a22bc05381390b26058c69782fb091100863c68273026a295402680db06160adc2678417141a0134010885b11ef243449188f91016201e01d8a0080431b04010804c8d83066c42c85131215066e282850710950086142802110b2248447b88070476029c62487390e0a31444c78d9680430be40b186190b2625a4381870513761f0c4c789bf1c8e320c63c8ac51792369c2ae84330e561b04053827704ce13cc0108d97033525a617d8c49109a1f4c424884b02720c3c42984898b2612246ee8ac51d9a1ed23c6cd2b0f191e4e14f8f608f1b389409a8a5512d23d8420b8a0d099e3cc474d878d05ee219416c87928f1b3cbc2af823b0c8a2d7417b85070b26229c2e4878d13762adc7964969826a29540268417141a0a5442088991d2e2224289803b02723124383869f0d92331a09aca55009a04d44b48163011e3d3a5ccc29f115925a60b1808f1206214401d88ef122a1fdc4b4852912662df466f8cba96fb26944f38ce718a22dc66d98e5f01363692500c139014e36d45a180e902ee28024b4c163011e214449d851302c6023c47789150fee133c70c8968826b191417b8b71115a220409a808e96e3191414a81a5834a223a5b1ce3912a129563228a551cc60a7c42b4b5b80f62632589c6191906246c3e581471ba12a9617c870118a21ee46b94a558f32242402689a18076247447a8803134205dc09c80a701d22d0c500c69f0f721c1c6c549a1807636d2415c5010c2d207664d8c471ed51e6644a8645052a398a3b2cb69089a295226ec4af0eca0d5a246c5350c2d06864788f3311e504d614a8a5c81d720742fe8b9b002a24da026c0eb009a31c2075c961009b013415a882b009a03ac1508a0081d7))) (q (q (ReplayFast.packedGroup 6 0x183c3d1874703da308445046a3942636a4672439387260a3233fc1ed19da31cc175867e8d1b2824501467f852a22bc1ef898a8cf71d1c54841ed83da0eac1d4891907be02a42328e290bce355a332c5f911aa36122c0c2cb095b194c231c445142d102634586870eb209b41ed861d0d7107b609c81ec878f0dfc1be439385223aba0f8c1e503e10db651e860e86d7183c2fb8b7a869f23c43fd8a12869711841fb433d81c219420f8c651059205a45b540e18aa234c202cc3f300b60c2402c811b01c2003c01f834f0811016e02d82170b9617241a583c683db0dac054846503da0f7c5d38743118a090c3a2873f1346158c2f3861d003e046c06589a50f761e9430784630b6e0c3a0f6c46501520cf41b582bf002a08340f8836d0486046c0f641f186d608d423282bf0ff607c41c9811b048507c6106846501521f0435a8109021e04640f886870d4e1a8c3a1446391f60a544524393815a0e4c1fbc5630c6d0e4e11783930b6e203c15587d2872723ec1558848871b17e44b6436d8bf60bd430787a30f5e1e943a38675134626fc64d80ad06da2e1466d8637071616da1b6c2350cd61d7400a845708c20f6c2db87a111e10dae1b5870506320834187436b88ca02a44d18ba708ca1abc08480f30d6621c218cc46501520c6419ec30f0e0a268c4df8c048633090c00f846501520c643e087bb0cea1ad439f80e9021e0fdc03b8009071a349a18cc243003e119405489dd0c6e2cbc3a286750d6a03a4087807700120e4c69342438d4a17b44f041ed88ca02a418486fd03da1a7464d80e900ee1a2a0fec48f06da0f220f6c9bf015a268c31986371706336c30d838b0cc903f62308dc2815b18746114093910e284a011c98d04861fac36e40158126008400a80228127008417d82f90126341c01085f50c1e1e8c3e18015015a1e944d187af0cea279c4d28813113a23f40578adf183a0cf4133801901aa36bc5ca830f00ee2cca06acf2b15bd02b664186191255024e15f80150042341c17b88bb1b7a00842fa860f0f5e1ad43d289a3027202a44d282fb0cea326c00a8d0712560be418780e900ee1a2c35580d518363d54056809281ab118c64486a30211024e342867f0d161aac693805308a6041c04980fa802b00842fa80d5002a03f417888cf172e233207ec4ad057e07f40d480210bea183c3d289a30f5e1ad433a89e7134a04e40548c1b06320c3c64d80e905ee0bec17c807706d607b404980fd11161a1c05086a70cf62e9a07ec0210bea183c3d289a3015232343d786750272326c35a89e70f461f0c60e80fd0d1907b60548107021207b42248adf18990dae01085f50c1e1e944d180a9191a1ebc33a813919361ad44f3801512461a3444c4319804217d430787a513461ebc33a89e7134a005409c80a9061e326c07482fb05f201dc121898d0db60c6444541fd804217d430787af134a00541b5858103fa00842fa860f0f4a268c3d78675027202a41788c9b191a220c4618c2b1089160609c82f1061e219c42241fd85ca0bc40fe436b8b0212b401085f50c1e1e944d187af0cea269409c80a9061e326c07480770f262104426836a8f2700842fa860f0f5e19d4054813901d2269418789e7045e06bc56f88628b030b7425680210bea183c3d289a30f5e19d44d2813901520c3c64d80e900ee293400a892306d62262256c2db004217d430787af0d6a04e40548e2301e6359408441fd949a233a0c2c3e3002a338c0fe818507c507f62c080210bea12b40fe892b11fa204c42f8e2b19e222723c8c26517d50c6605a831906791e3626c837c895b00842c082f71a0e12b22c0c58107c6005441b8185972e061205bc649016e05e413e46499ece19822c0c1fd107511462288cea87c719147318833052600842fa880311ea247444a829d19e2215a1e5c29d10ad0cf65b983f284d311245bb896283fb341c0104185804217d4322830b01ae03544164165817a35fa092c23b185103ae2bc82dd1762325c31f8bb91251023e0548d66809b061415d403196062912010c031004231c2018c96100430084026818700610136322808f053e00c602680db061603ac15b804d024a036c1788ced0062299c16541258062013406d82f119da0b2c09281648343106c0d041a581b602f2075c29518c20084075841b052a013406d83411cc20686297808986560222075c645052a023e52e808f178d00c60758021006206840d281878836061a018c02104d2106c583803103fa0cf47b083cb1e620134712814705ba0bdc3c68864867b00c416d8f1683fb0084134841b0c2e2ffc01083cb006214cc42b804d028e389416e8ef903fa1e3443c426981d606840d2c64506162d1c3d881a48343389c018c03103420084018833d053e1864026826901d60d0c3228a5d07c63b647a087b50f821efc0a387c3134a1d9c641830f05f60bdc17c87df115e12142578ed100f62c721f1cc5f00610f2e0758950806309a41e5858112e200c4010841b0a5e013406d83e28b030cf41e58021086f106c58343e387c6133c1a043e3865627b41b283d7008d0cf6075804d067a24cc7998934879703ac3cc8b6310ad00c63228031127d0cf6322808f0c923c52134c02104d214bc32280eb06160cf40b18d5b0f610cf601082690a5e356c00a888f052a2f1a134cc5f067a1e62075c02118f6) (ReplayFast.packedGroup 6 0x153c54185ad072603041c6454f87be023c4aa421f8ca218f439e854e83db2f7c329847f071a2fc4328854f05ca194c0f684970bf2007c060811b018a0a34148821f00d201ac0b381a7150621e442d8139045e063c47c8923119e21e442d82ed0d0e196c32e8d23005e05d4587465b8ca2087c0c78bf102ae05b40d38a7f0b5e2fdc636837c8a9f35a431d854906f908762a8821d0b69049633f804b052a049432d8957052a153a32dccbf140a1e4a2a7c65117e23b9c636896080a3051c0548c1b0f4e196a025c05107be194c32881ed19da0bb417782eb114a1f7c09c8c1b0d3a268c62188b117e2012a0f6ce2305b60b242228d6903d901461ef80cb0ca611fc028808f11610146065865117e2153a025c79105ca219405488a90d5e1d942248473021e0424455804b00a203e478247658c72152439f454f8a9e1cfe4558c6d116519fe33f876501821cfc14a896e8e7f0f7c54182950ca6251c39f4765852a0a344b7829115061d366998eae8cff19fc66a83df0ca61cfe23f81390152352a33fc01f0236032c45488b906da22dc3288a830ca6169c45a8ed308fe19fc45884590152051c1ef8c431aae1d1439f83370cea1ad43b18c2d0cb6043c25480f3070e0f24711873319da0bb4342467f81b61d945f888a7115600ec33f8a9081bb0dac02d889d0e9a1ec43e38a890f5e19d436680dd183523160a18cce81bb0a14060828d1ba6063c11d8a7d0a2203723f5c33f12c51f1e02d89710f6217e440a83df027202a43e389590f972a2451a8c428f8f1b7403186530ca211fc2d48d4b01820e4a3d8c05b1176032c5d18a888e9b016c44e836b0e9a016c14a89748e9b016c45d87438196194c23f87a113861d421b5c74305d61d3444888af06d6252414a894b02721ec21b5c6530ca211fc2d3829512961e644a1836b13f51e665f8837d0cf715dc732436b8ec21d8c4d189f70cf60daa3c9c65308fe27ea3c8cd690c761524455474d80b631f23a1c89119da016c4a6868d85b60b243288d690c7a15445dc837c8cf72aac621465b88b204220f6c55106f9016e00a805b03da021444f462d815e26b202dc08500b5118630f868c80b707b402d889308c20f7c329847f011d118602d84611b563382230c1ed11210f1e30f879086330a1456d828d00d62f7c6998068861b3d0c6238c5a823b047415e42438b6a194207ec11f0f79024e08a8c9280b7016c042c46516ad016e0f680931132016c04281ed01fa1ebc4d289f0810b07b444c888b061a021207eca2d1971024e02d81ed0fba1b745f886530ca2224423f85a90b4e17e4332838d112e2234307811b066e0dfc3d28889137e2cb405688870fb6222c11185b7112a218c2ba852b1559016e09c805a810b083411b831880b707b4042889b00b6194c23f889101260c3c3818747112a31ec4448a911495024e14f8e96810b04e40f6889b1122016c32885a9112e0d043ee86dd00d6194c23f87db11160a1400a80db0126187c121811b15b60a7c1068085061e222433d87028127373c448405b80b607b40498881015e1194561409380b607b42fd860f0f5e279c2b08891019628241c6405b83da016c17682ef05d622045fe89990f76099405780fd0fbe22944548a73015a11840498da71b52334c5094093916e22bc1ef874c80b707b402d80fd0ca6024c23f8893028e115c68d889081fb22046d588b0812736ac2b086df0e8e30344a1405b81260f1c30e861b0bda179c2f7849f03da1d0c44088a9114a1f7c0578c1d0ca61b7c37386e5133222bc23f874715e2271c3a987bb149e2e9c07e87bd0c5a1e4c32d8da90e66016a3a1c61d0c36179c2f781ed05e60bd43a185610dbe1b9c4cc89b90e8e2bc44e387bb15d203f43c946a38c3a186c35147938bce1e641d587928f33036c1f58ea9015e187430d879919b11d0e44587db110e224432980cb08fe2afc3a1875101fa36a44d287551f090f1e04983c70fd51ef608a811b1a951e665ab8461015e050c11f87bc878f07b417982f50ca611fc3a18da701fa02b431883c70f421d444d289e70ac2222c3ed88870eaa37747c243c78ff623c44488919069e37742b0814314f5024e3cc85ef0bce17b430d861d0f9607b43288bf10b4e1d341e380928e9b19442d483410b4e194c23f8bf1110222e445788ab116a30741e886df0dce1d1c4e38a911602229c18f84210a660d7a049c65308fe07b417982f50f8e1d341a787a10ea2279c104856115d2222c049434f92320d3a461c0af0ac2219e06589e2900f092c29a85e48f331e6417987eb9b9e22ba3ccc1ed0f96194c328847f0b523b4c3cc82f5022a046c44088af015e0f7c6a547998f321f2e0f68899116e02bc3298949134e11fc36f87470f411e660f680150f3227723e3c0050fba1dfc05787a11aaa269a3ccc6510b523b4c329847f0f6a1d1c7a187930e861f8456d874d80d61b723a1c7c113ce1ed43a387a10ac22242352c7c10f76269433a89f7061e039c0da86128cff1d34390872f116615cc2948d1486db0aac42141ed83da005433f86a506da00543d289bf14ea234a352c67f0d4a1d0c09c879919f217e44a487b1852229f442947998c1219442d4894719f11e4e1d48d8512311d0e0f68cec8dbb194c328849712cd1a9633f8bc50c1e1e944df8a750d491b6e6f085b719ca284a352c67f178a)) (q (ReplayFast.packedGroup 6 0x18c40b8817901361874330899f12861e141c180cb0b9e172c179828b09d212421c9c30b01b6354c00a85010a4a14c41c9886b10ee21c41d3c6530ca211fc2c58d90872708dc18787090ea631a41c6c2371c8617221b5c64500060c2c48a87f711de21bc49f8935111e38742af830f1a321c14384898f137e1d4c4d389a91b4e18c404d80ab02e224dc30e864918f6267c3c289030706173c2e585051be1074e45688b103a622da1a3c5350a62257a19ec573126d0c6649982c590ce269a160c88f112622640e9c4170919044e08981d2850736ec444421f998206f40ca87008423262403441ed938218da0e1c69d134603ce0548e1281ab18443d189bb19d101ae13182651141016e63485ca80b32494564856912bd01462a5837c8097126432940158842185c29c82b68007005402d800312f20c2c0f6804b00a2016415f8c1305cd016602880150006016409c804b113e230c45e80a901aa016c4bc88d305ba21fc09c8c53053e2182028c003002a012c44f80a900b20f7c02d89790c7a112473d8b590e8a099435a88d3152601aa025c0d5002a016c001897900a2256c02581c280a3035400180150386035402c801500b6000c4bc8e23052a03cc45e80cb00a107b60548139002a035402c83df00b6000c4bc863b0c7211240f6889f118639ec5ac88bd0e8a09944f388d315be3c4443f829f02e621820f6c01501aa000c02d897905b6070e46982eb052a22f208ec26516b1035602c8015000625dc08e889f0272035208ec059000600544bb85f900b625e409c811d05b60b94469887f1e1e25cc0e18449150a25920e1c05907be17e40548ba70e761d1435a806b058a0b043cd411d8152000c00a8977002a016c001897900b218f42248a8b174d01ae09c80a90211016600a8003129d012e16d863d1ad218ec2358e671261000e035804b0006194c23f8f1a8007016406d800301d7194c094811c8007012c02c800300d60e4c057865302c603aa0bdc077045e168a08ec651051a0a7c0bd40eb84e60c2c06d88b117e21cfc23f86510b5e152445a8639089212cc6ab8617066e0adc29c88a680d704e402581c319da2ff4373876715e2099417782ed01d60a14001865308fe01ac69c8ee908b2080c25483a700f2074a035cced17fa1b9c57882850ca2194c185894317e2125c3fe8919015e038c035837d023a21c423985830c71047613981e5023a0df42a482e70c7501ae2a485b10c7201a4224806b0406074a0e1c0eb0006016402580af0272087c16e8871053e314c42941c18ec212aa075c0eb19da067e17588ae81d704e407588ae823b31b44a240fd97b20df2075c04b0ac21b9c3b3865308fe27ec4a1804b0ac22664383830f0006194418582111292387c16e8ab90efd016609c82830096035402c40e18aee0df206ac8c302c602bc18681ed07520eac332408f88c60b4202cc8fb00960a0c46180af02c60f7c07e830d002a016434e869f131e268c3838c1d17fa293c18780d5041a1bec184405991f6249c02580af0506058c1ef80fd061a03a402c8ced05da2ff41328c570dbe1b9c03b89c70cd6330c3cd40598506012c05780e3018a030446188b911f6249c0b1830d07be000c13980150616036c15f828d057a070c0e081a901d60b7443d808f12de3b7c11b8267173a0c3c3318b670e0a1c2437e86770e66268c46c87531912310c22980590ab2267a047c8110ca6194423f80e1011e0b444ab84450dba2b2c55640eb8616036c15e828d033e047416480eb067a2ec412140eb85960b243298651088a049c07080eb09350a0e09c894b12321fec025828303d908462d3879883db02bc0b180150a9d03766c7803701b905ee27e81ec800704e402580af06d6016c1a3816307be03f431688bb11fa24ac409838d12e2196c18c867b042e08341088a81173a0c3c38289a5131e268c0688c1d0896293c64485ef04ce267c0018b670d221af4388855906460fb40bd467b80b623f44958813002a2b6c1848ecb047e1bec3828b9d0f72354218cc04b068e016c31688bb015e00541b583df071a25c432d816301fa24ac40989590ca611fc24b8d4b01820c6414f820d10be0c3c38389630d3e31ec5828910871b058c329865108fe16a41c68d4a8cb702bc02d8c570476232a316c04b06d60e4e2b08c0f0dbd0d1e02d897500960d1c142836b015e058c1ef80fd0272016c4958813002a183c4d68b2d0f5e099410686750725153e30789ad14b61ebc132820d0cea024c1c9cdf716650dae02d894c868f016c45d804b0507098c31641258b9a2f44257404d809a0a0a06ec801091d012e1b583df01ba012c092889b068e1f2c449434786d6037402581251136222c5f886530ca211fc1a3839311310d1e2fc83df01521ef409c8a89118a1ebc3d28665165a19d44d1820d01d2293c1a3800f14fa168a1c9c5a70cf62232092c36b01ba012c092888107be194c23f83931126051c14f80a90cb62a0c2a788970182180c6a5465b9d2e3da465f454f86d60374025812511020a7c54181ec87270dac06e804b0ca611fc1ef8bf1027202a41c98d4b0c06153c44b439386d603740258bf10726153e2d7888d18da22521c9c36b01ba012c0928881071b030414f81ed8e9a0a32092c74306d5012e092804b03da2a243d789a5043e0b9414881a283db07b4329865108fe) (ReplayFast.packedGroup 6 0x18dc187898100e20bcc6ee898c864b220406d8d53082e005439c850106d90c66001831910a231cc06d8e1106490c6618c8c7300063a5218ccc730006214419288ad0272000c18c432580060aac44742e793c6269a0e0c0a708be3a140e041ed85d60d4c67641d3814e269a06ec7150649016e639836b01ba0e9c0e9885f10ae20fc14a830b00b6323c238846d109e15b431d82e70ca2194c2a8849b024e0b420e9c3a7107e04e463980dd03da216c11b855f061e1c144c789bf052a074c42041ed8c8a0374639836b074e20fc4298c7f0fa621244268285052a354c42081ed10a90e9e639829f01b90dae0018c731d2a03720f6c0a70272117c2828e8509fa27fa0e9c0a71b95068e53989c91389037606e88430272068c42f88531dfa1a3427188408347037441f885d000621440e982370abe068c3828709137e1d4c31b845f10aa354c2808c6a83a72174421800310a2216c6d8884b10a63c345418859066e05fc3af81d3082e21545048d9e83a7320442d417f81961d1c504841281bb074c0bf81ed06d60aac06e886511661344741854e81bb04e406e887109c6218a06ec1390c8a03741d3841b094213bc1f6870b0fea22221d3c6170a720e9a250c139082e138c44943a78272185c39c850109c60db644483a7112d037644887fb1232029c1b680dd120a10dc4a2436d928625142988d5286d704e400188ad12660aac271888e83db074c0bf82ab000607b445688b70a6a12341c188b283db07b41b5836d128a0fb444a44538a6a22641f6894886db14c430b836d070622641f6c0a704c62cf46a44383991e15c45428bcd1c0d0db664789490ae22f34600436b8272000c16085af0b6107b609c8003111e138c499417f83a621ec45c81ed06d6255c27787070d3e05fc44d80a71a92252a06ec4ef0e0e1a7c6a4870b0ece04e4588844f01b905fe1b5895709de1c1c34f88b912963524175809719da0b6c0bf40dd9b1e03a464582f301b90dae001893d13d625820f6c139117207b444d8263014e252c1a3c0cb1ae507b6001893d12de07b445c82db1df907b66f68c1e83a731cc0e9834703da21f445d84ef0e0e1a7c155889d014e35244a641ed88be07b4432845f03da21b443487d70556218c13180a704ee3a144cc87051de507b62af81ed09dd0d1e001838302720aac1b541d398e6000c0e98347127e22ec4b882ab113a058c053894d0196352462384a0868f31cc0e98147068e219443c82ab10c6114c438434798e6074c22f8645068e0fb445287df11520db444080a71d0a22bc38284e98a0a13f465f43ed85560fb427441d3800604e40e985af05560b042d8c0a7134e1b9c5788139000634a44a18d53126516be0e985350556252416084e38196098c6ba405b8c7215540018851150a216c11b8e7d1096138c42a805b09dd138e20b84e31aa513f60a385b109f914162d785048b63158c2ad861f046a089c68f8a03089a0bbc50945258e5618746e044a98f7212a227ec5630ab613f40a38163046a089c0f78d1f0a4a1b7c373874715e21d9c25784ab089a2b6c3aa811b0e6a104c0738349079114960a382751b6617bc395844d140514160a385250a0a32fa292c14702c608d411385b10a4a1b7c4cc87470f7618c46908adb0bda39ca2d8c1630bde17c431887b50e8e34847398ada8a4b058c13b82750156026c0b887011b5e2d9c24386770b62149431845b18f6a1f043df87470cea1d9c20980e7095e0d2401f45af8c3e18c457287c1046a089c4f382ef138a26ac34380ab01363dd227ec55f046e13bc57287050bde18744c789bf04ee02ac27e454f8c72155400188ad150a14c445b86171aa608dc20d88b1197e229c02dc709077e1d4c02d45258c3a13f66f086310c6e17bc22d84fc8a0b1c1468c8ae5173a263c22d844d0bde186c27ec72b095309dc04d864888a7032c0b1800310de14d425484530ea112a66d886530ca221ac23f85a908260cdc43b44a19b62194c328891108fe16a4209833712d5114e1318163134a279c33a8209061e26a4073828b044605ac7c043ed8952032c30383ed08a613f428287030e0a1c242af82370e8e26fc3a986310bda103c23f84a11e0d0fb6065860705ea0bcc0a38db10ca6194423f85a9103a153c6f085af0a4a32fc5a287030e0a1c2c3a3898f0ece104c6488de706360fb2292c26305e60bd430380cb0a9e051c11182350a4a263c4d4816b03de18c42f6840f0ea219d410480e71f020a2a292c7490d3a1d8420980e301ce324425780ab0a4916be303888b110e222444b833716aa104c3a88747134a1d7c76889de8a9f051c3da87c10f7e1d1c4d286750ece104c65f80e301ce32442578235001614961a485a28953246447888910ff612a2282c45309fa38fc38244fd913223e4491880b0951114e2778cbf113223e4491880b08a513a600189150fee23bc44784a988a6051c65f8705131e26fc4d489a71bc205c40bc809b0cc219a46e0861d0b32267c22d8d1888a70bd4179823515ee27241f641f99bc2157c31b86310d460e440fa81f902b607521f6c9a902e20fb212cc5ad0b4e28ac48b82590ae62ab21f6c9a902f236ba1c9c2eb11650e0e45688b11aa614c4459436b8c8a0dac1c98959112623cc48d87ff10e6157c0b18263046e346418787030e0a1c244dc898f137e1d4c4d489a71b4e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ed43e083ab023e1bdc33a86b519361a2c56d8759091e10ec16381e7021506d60fc8cbf022608d40a38f55041a117c5bb862b0f5e1e943d68675137e1d9c64d8b531b8e18dc6f08d9f1922158c08f8adb0db63094142801f1091044e0fc8cbf041a117c0a387d710d221b408987a50f5a26fc3b38dc70c6e18cc6cf84b1070a186c08f8eb882273804431886d03f232fc22f81470c1e184c54485fb16a221943e087bf0cea1d9c14884b1107e01fc0da86a50226026407441f98e0a1c1c4df89f716a2183a0f6c2eb144d07a645981c185d623320c4cde110e9060e285818282f7045438b4133875a39b42d0405b812e347200fc01500b6007c43e88bb12b2051c0bd401f802a016c00f886511622f1430787af134a32fc1138235028e22a43ef88a50f4a1eb44df87670312228469e8132831322a43ef8645057e2b6c08f89d4803f005402d86450bf6183c3d289bf0f5e269400f81890fae21a44368ef110e506262fd860f0f5e19d400f87d710da21c443980cb028e062200fc5fb0c1e0bd43d289bf0f461d1c1798143038217ec30787ad0ece1ebc33a87a30e8e051c6488c9b003e0c6c18e898511e1070647987ff1286032c0cf414382863dea047c169011d016e02d88bb10fa005409c817b929a17ec30787af0cea26943d187471372032c40988fd12563c3c18780e701c625c411a822700160bd4333868702f609b41458a8312d60cdc0cc841107ce198202dc01500b6182418580db057105e625481791b65067e0e083a90756104a0bfc31b063a104202dc01500b62f1424f864502fe07a4432887910e2032c46281390c1e0bcc3d289bf0f461d1c43688690fae29e417a868b0eb2067c3188dc71bb907a624f864502722f140f48f0f116d07a630787a30f5e1e943a389a5137e0bcc1878237046a0bd440588f9124607a44a4417f8b7600545e2817f0fae21b443288710196183c3d78675027206260738a7900ee0bcc17a898c82ff00540bf81390c3e2f1417588a50fbe22a43078a5b0f4a08d411389bf05de18c433585550b3222cc21881890a5a134419684e482ff04e40bf41e981960706345866b0eb2067c31986310b320f94219840e833f17b430e83db081d05fe00a8bc514da3784322817f0fbe22a4457860f14b61e8c3d787ab044608d411387470cea2b6c08d811f0126039c207800b005a17c42f686330c62119c0f781e9195e22cc34481890a5a37e20bfc015178a29b47bd82f305ea378424f864502fe15542b18dc719ae062429684d109ca2fc4196417f978a18c431b85ef0bda187430787a30f4a1d1c3d78bc50cea08245748467069e032c20880e301ce103c18d83a90016102202dc015000624fc43788ef0fee2454322805b050a24cc2fc860f0f5e26940bf888f033e13a449a419f800624dc185819f12763874596419f8a5a194c3288bf1092e09620bfc29100b504ce1778dd880b70054001893f10de23bc3fb8915061622b42fd805b1c3a0bac0bf81330c1e0bcc3d787a50852269436a89bf0d9e07e20bfc003115a17ec787405b800622b42fd893f10de183c3d289bf1bc204e42fd80031266183c3d786750f46032c49d87f7122a191453c80e301ce08d411382f5001619ac0bd878b0b422a0c49c83370a121db200fc5fb028e29e430782350f4a26fc57b4015802a215c00a805b003e000c428857f191e2f347ac407188da213a00acc73053e016c639801f02fe070403882ab0616036c7728ced00d6005409c82e703da18e45e6844908ea0df42a0819f014e0fb445287df115209dc62b86e7045a08fc339876701ea260c51741ed82fe31cc00f805b00e2070406d830b1dca0aac00a82e7027201ac67685550b0615bc1be8431033e029c1f688a50fbe22a413b8c5716861b9c4cc822d047e19cc3b3898305de284c32886530c4e162c23f85471b1e0b0c2d18009020d005620b899d002a15fc78041c180e20704676829f06a5070616e82ab1e2235a431e856f0a9905fe00f805b18e605fc14f8071038222dc4a4813909c507062bc8535049e18e45e685dd08ea32620bfcc73053e016c639801f00e2000c1558881058222642298579049e2a3431c8bcd0bba0e5c2d3888c80e3000c0388003111e036c708813912660b145cc407185ca35a431d863d0ade1cf448b401f948231cc14f831918e6007c20b8139083601c40bf88bb116228240e0417f80e2029c09c8263134e0b145a18999129a1fec48c88f11286241401b87070f762bdc187401f80e231cc18c848d03da0d1c09c817f05ce029c00f42e7814e0b9a1a3c30b04e6036c00a86170a62285200fc01f11650c96065894c85cf04e445882c51285007e131801f068e25320f6c071034b09cc0d2417f8a62185a00fc14705ce269c00f80cb1332252448c88f11de901c6639829f00e2025c639831905562274448888118e60c2c192889308be224409c860718e60bcc1b6841b111207b444c8653150611fc44b84ab066e05fc3af436d85e631cc246889903da222468e889483db117c09c88870fb638d4588855d0aae1dac44a89a5099e0c3c76588970b7e170c68f8d9080e3016c0388815117607b444e435385560d4a1b5c45f16210d4e175888080e331cc18c805b03ca0c2c15588810fb6222c443889102720c944498d4908be1a7434f86af137e1c1c3b182f5021e) (ReplayFast.packedGroup 6 0x1a1433b813b01c6039c00589b1007d055634885fb0c1e1e8c4dc85f101960a2c10983e7000a1e7c3a387af0cea0d0c3d6876708261b04275819703321f5408981550762120407280e701560b02240c6910bf6183c3d78675001600340718a690583051c3ee82a30fd105563f6801b012605ec0058678822705147c5410186861a4406584850612103c18183050be217b41458d1109da162c404897f172239c429387d48093040434885fb000a01243ca860f0f5e19d43cf87fd012e0552080c7fd05821a442fd800500921e5430787ad0ece1ebc33a879f00ce019402f80cb0d5228ac357814713e6038c07384ab0962120403c869100ce019402f82eb05e61f9408988151afe0402357c0050f3e01243ca82c10fd21abc3ee86fb0ef61a442fd860f0f46032c3a3870f0bda2824207470f800a1e7c024879505821abc3ee86fb0ef6017c03380650d5228ac387849b8936194a387c6910bf6183c3d289bf1afe18cc40a46fb8d2217ec30787a31372032c131828b04261eb43b387c30e8e1fb400d848506120c14253840f0bda0f94688858b09da20243948b910b1e203428b88048d5f001434885fb0c1e1e944df879f0d5e001416982e1144e2d4c40a46af80be019c03286a91456001434885fb0c1e1e944df879f0d5e1bec40a46fd866e33fa37dc06700ca017c5a988c90fc91abe35788048d53001402487950d521e7a36ec7690ada2012354c0050d2217ec30787a30e8e1e842428c0d0ef50b06002879f00921e5434885fb0c1e1ff4354809708921ebc33a83ff05821e1a080c0650202029c71187dc8d531ebc33a81559a921a42024c691000a01243c381550fba2a8436e80b50d511b7600280490f0e11643cf46db901a3c3c3ec4155854a0552354c7a513461aa20aac00500921e1c3cf86910bf60094013860f0f4a268c0aa80f1012e1164354cba70ff90556032805f02a90126032805f004a009c02480bb01e20a940aa40498d221f74131804913590c4e23686690ed101260128027012e03c409586910bf61f7430787ad0ece1e944df87af0d6a279c13187fd000a1e7c032805f0fda1fcc00d827502d6055454e8981055e0c4c18a87d513a6365c4028a3b0d52294c40a89d516a6117c3d9848701f6155402446c190121af62678804830714042b884cf09ca060c67f46af85c218ec31e8d690ada11b43b446a5814e26b2351c4750ed11a465ef87e08d1f20dc42d89491d4a22da346c2491b6d19fe23288d88cf73a143d2466985c6394a332c98f135506d622b8a7282630efc6ff8f63090a11742578e3b0262165c0da85cc8cc70cac201436b82820daa32dc2e3146518b611d88348c4b05cc59045eb847632fc5778e168bcf0b5c31e45cb85ba18f22e3c265058d170e6c187808b6326345b886668a4709dc133827d02c6051c07180e914b6046c03b800d0a4516be1798f568a5b1e944df87af134a14b22ccc4450ca503de307868f0f49025617e86670cc203dc04a444b87a610544f644118f5e19d40494381826e39ba191c0cb0bf632d419187a901ca00bc1c084110be20f9c7614381867625fc38c81931b990c8e063812d01c5003e22c85fb0152183c3d787a50f5a19d44d1876701d2038c51c844b095616641a68079018e003c1c083230e221c3c3428303091d16862fd89968b331164592457988e2288a0c2c003030915766018c0685f7109c55142f98272029c0b18ad1135a296c3d782fb05f2099c4f3867504fa3dfc074455782761b02059c19704a1026e04d80b2869737841a580ad0e5509e60b68175133d06ae06580af04c6058c39d874513721d1c4f3867505162e0413c80e501c6024c1098dd5001a01d42d1805d066e1b0c0d5454f82c6189211ec22b047a1a2a2a6c45f1b5914e652384d312bd14c6378872f04a1034e145811b01a514b617982f50a0b369c6e38ec5142636a46eb435d86ba0fea172c2e514c10c9e1fd83270f1906ae0d58f6e89fb005c6d744ef8bfe1d1c3e18ebe89d3065c2838163066e033c06684f71cbe1ddc33386cd0951138e6d08776895300e4250c23d0379114e0b981b888670cdc6924429832e141c27b877704121b3414581b9019e2b62204c0a71a910e0e294838314190eb613582ff1d850eae1e782188753143455842d1866e14340cb826302c6315413a41fb859607ec16841278422194c09382ca874f021c03183d71c350db62948bda8387070c160435382763c821a7c23d0456284a10ec2c9043a19421a3c44106f90c666dd89328613121420942e780c60ed2161c53116f10b060548d4883bf077c16442b980422504001883c84b30ddc1bd858683fb0ddc1bd858883f3103c20680cf12fd079e4dd8ac0836b19341068d8082ff117c59841138f5a1d9c0a384ab023e32443d7867519361a2c3ac84b10f4a26fc3d18747091e17e434586fd0c6e18cc1c2861b0c3e284c18480cb02fd042e0a3845f03f22ddc65f820d02161e8c3d787a50f5a1d1c33a89bf0ece326c5a98dc70c6e18cc6cf84b119220e142f6861b023e01fc509868b15b60c6c3ac8eee8217042c0f281f9197e083422f8b77028e183c3098a890bce2d4470787c10f7e0eac08f86750ece326c258807f0b8e26343458685157a1d6439981fc821707e465f820d08be2ddc0a38113046a06d43078a890bd6179c2fd8b511c1e)) (q (ReplayFast.packedGroup 6 0x1943d789e71e9a28ac05387d1083202b43fc876908de0ffa03cc3c30b9901363f48691003e1f74131800b135a025c033806500be009401380b5014e28ac3e8841914a1007e3488005003e07b402f806700ca01e4515800b009a1f4420c80bb004a009c07880ad000a0aa43ea86910bf6007c30787af134a04ac7aa8a3b028a076c059846908de1da2059c05f00ce019403c8a2b009a1f4405d86f5001502b60328482809b1a442fd801f0c1e1e944df87af0cea1e8c3a387fd00be019c032800b093e18243f6801b01960bac3f280ad102a013416c82f50fb20bcc0a182f7033d0136304800b00be019c032801f0d2217ec30787af0cea1ff406587a305d61f94056881501b61e944df87470616127c14287ed003604e453c80e301ce0bd4106809700ee0bdc026819f0fb102b606d830b0d220a140338065000a0b6c5eb82c903c204e42f4804c803f017c033806500f228ac00587e9003e15e440a401f8fd2007c3fe8691000a002c1528795019602cc3d189b9093e17ec05680ef0bde186421c828b023e084c1ed83070dfe1d72077c06500be019c05687e5000a02cc3d289bf0c6618c40778a3b100a0a8c3ea87fd0d2200141528795019602cc3d786750f4626ec3a389b90bf61fb43f9801b1d6e025c19180e5082205540cb850b1a1a085c27940ef8ffa1a44002800b00be019c032807914560a943ca80cb01661ebc33a802b0abe2034402844b05461fc43ea87a90076040c07340ad8d22002c24f80b30f4a26fc002801f015a09ac18080ef0ef502b634887ed0fe6001416982df144e1f64180861f05fe37846e3863307b6119c3ab401f8ffa1a44002800b054a1e5406580b30f4a26fc3d786750f461d1c4dc849f0bf61fb400d801f0c8a103c2f8828b042602b416982df144e1f6417f819f07020a8c3ea40ad8d22007c056826b01df060c4048a83101a187c05987a5137e1ebc33a87a30e8e26e43fe805f00ce019403c8a2b0d221fb43f9801b000a3b0451d880505462c543ea8097017603ba0c1c0b30f4626e43fe86910bf605563488005054a0a8c3ca8a110fa902b6033806500be16043f2401f81661e8c3e187fd00be019c03280791456002c34885fb0c12001440c83010c321f94326830505a60b2c1648bd708c62b740f082a30faa007c05640ef86461e5200fc69101661ebc33a87a30e8e26e400585fb000a04ac0a887950196103c209838101ce17c401d801e815b162c4e8880d0b2620245c884cf0a7e10541ae84c480f31ff40028079015a1fa405982d305c21e945138cf7102902b600586910bf6183c03c80030fa2060c40a80ef0fe21e944df80ad0f5e26943f687f3003614b44ee84650c361c6c0aa863683071a4400282db03d901e603c8815001618ec31e8d6908d61b7203cc00500f228a400586910bf6183c07787f10f4a26fc3d789a500061f443f687f3003614b44ee8465170a02b431b861b02ab0c841ba82a90b5e1f52077c0030fa21a4401580250fda1fcc00d84230a5a11944068b8507a634b2059caa10d2101e603c82a50fa101e61ef86910bf6183c05487a5134603cc1f88d651029002e002800b0f0e1a442fd860f0f5e279c03c8f4d0fb9012653f80770375002e34880790fba098c2fd860f0f5e279c024881501de002c05987d913a60552059c2e30c7a35a418940498d2201e43ee82630bf6183c3d789e704ea03bc024800b0ffa10743f880050f3e02cc0b78155855e1f52059c6910bf6183c3d789e704c609d44d680170f4a26fc6e38a9d08be18dc0aa87a313761fb400d80b30cb105563f687f300361a5a077c69100f21f743fe80050f3e28a417a81550306205400d87ed0fe61a442fd860f0f5e279c17582f5134a1eb43b386b5028220d44c0845f01dd060e032805f00ce006c3f687f30d22098c2fd860f0f5e279c13a82eb0fca0bcc16e87d9153a05220aac00b0d2217ec30787a3137601243fe841d0fe205543ea80b381661b020aac0050f3e1a4403c87dd0bf6183c024800b0ffa28a43d687230f4a26fc3d789e7134a098c20e87f102aa205413a816b106a06a43488029004a1fb43f9801b04462bdc0e3823f078201dc280880d06ae148437e4155800a28a403c87dd0ffa1e7c31e86910bf6183c17a87ad0ece1ebc35a89e7134a1fb43f9801b0892050441a898105d603be54e8c3a80f3002c15486910bf601e4002879f1452183c3d789a500160124033806500be1f540aa87e502823d5451d80ef10090556348800505d628a20a2c69100ce019402f80051eaa0bac51d82d90fc901e6152800b80161ff201fc03b17f1002e34885fb000a1e5430787af0cea1e7c00580971a91002e00286910bf61e7c3ca860f0f5e19d4065800b0276039a00fc0cb0bf60a2c109819712fd002e3608805000a1e5434885fb0c1e1e8c4dc80cb0c120124217842d0f3e1d1c3e187af0cea04043bd800b130a007c207848708fe0d0c3d6876713761fcc195803f0426065c3ea84810b46051403c8ab3096100fe002877b0d222f3c4ec401f8d2217ec14280050a02142c281877d09d61f54406832b05162f2c13187dd0546060c00f8a2880171a442fd80050f3e183c3d189b90f5e19d41a180cb0f5a1d9c2f883e705160554243800b028a039c03c84b10892198c3be400b84261a442fd860f0f5e19d43f687f30036) (ReplayFast.packedGroup 6 0x1422540d7800a092a059c005048d01a6002825480cf00145664065800a26da02fc00500d100ae23286368053117c5c340278d9a19d465a803b0aba039200dc163003608d46c3402582e62b8a00dc26502c6183c3d789e704ea05c44d682ef05da13f2005c2330b91001e003800581de001424e802500161dcc20d84da80170014012849d0036291c005879d07061df2005c0050efe02cc3cf8027090a002c1a98794801700140058021030628a2013c0050036291c012877f0ef21a4424e877b082236ec3ca841f099d006e002877f093a009c3ce801b14520acc3ca81db0ef9009e002802b14520d0c012877f0ef21274014869105661e540ed8dbb066206643b4802715c2288c05e402b800a02cc3cf877900160084015877b0ca2162c78487f50f2d006e00280b30f3e0efc3bc819f0d2208ec015830f0e0e1c2436487531e12173c2a186c1032e1654254802b061e1c2c3b3800501661e7c3f6801b141e116c6c78d1f0efd00ae00280b302821e7a012c0b3093a00a402f802b004a0014032879501ae1dcc2138b070666019a06bc00500ca1e5424e82ad14861a4413182b302c602cc06b8a290ef200a41a1832f0efe050c5238411066e1df40e3898f13a628ec1b6816b05a1071e3488197033e058c3b784f482871a44131819f0d82065c21484328203098c61c4065800a01943bf406782022962032c00500be019c0328a2b000628a4059879f0d22127415384a3148504061b0853307b902ce24e8005016610943ca841708421dcc0a1877e816712740028101035202cc51481c7056a1e52059c0b30203001424e84d505661e543bc83650ee6139c0808d0089cf00143be4365800a1df43488005093a009426a82b30f2a019c032805f00561fcc00d81a10a5e1dfc5158365054e0f7c18f8a4303562c0226ac005093a1de426a877309b72c1c3be44d58d220014514877f093a135452386c11b761e541568a430d22098c0cb80050efe0cdc0cf8d2508531a4413183370c0e002c01080050ef61fb43f9801b05d60bcc328858b09d210a226ac005093a133e506877c893b002c408449b89ce154a1d3c4e7074d0876273821c89072c7c67f448189ce27ba1b8c4e706e1112e5678cfe88732e7c67f442f89ce3a3a10cc4e7043110b66b58cfe88232a0c67f43f196da33fa1edc4e717190f365de8cfe8763286467f43ab8b5633fa1bcc5b319fd0dde2d28cfe86bb139c29d43418a4233fa191c51b19fd0c4e273853c8583147c67f41a789ce069a121c4ff19fd08262d48cfe83db13ec67f41e189ce136a0ccc4d519fd05562738340828b139c2dc40ad8a2e33fa02bc51d19fd00a605687f100ae002c40880050052109420b87950ffa050e0028787000607843f44029800a050c5148029028a1e1a014c029073a0e841fd414580161ff401488110d22000c1ef87d1055a1f740268465102a15f4402414382aa002c408800505661e5405681430fe102b602b802907320e74005881100560094210836080af00a41cc839d00162044015802500ae1fc40a2836280af015c002879f0ffa02b440681ed000a28a40e3823b0076067c0cc41ed80ae1ff40f0c80503b71a442678cff1b76055605987d4815b1a4402f806700ca00a402b80db000a0de41bb80ef0af61f540aa81e110122a0c40c83011a761f9202bc0050f3e1f440ed87d500ae1e1c0f687f1030602b20f6c02907320e740058811005600942138360815b00140058a2900421dec0148555033e02b4406823b1889015e0ed87d5000a1e7c0148399073a155400588110d22009420f8e990ffa1fc4303819f030628a406b80ad101a0efc11d8d370c5900a600280290faa015c51481c70fa2076e00582b51021071e002800b004200543bd405780162044014805683331a44065800b004200143bd83bf028e039c350869f0ea61d8c09240298d7a066400280291452019c1bc85b500160084328877a80532014014819906f2019c26782428287002c40886910ffa36ec4048a19100900a600588110052050c40485191009050e0a181830fa1051629788048287002c4088691100a14bc0a187f08203050c34840298332019c1bc849d0d2200ac014800509fe33fc08087f1028a060e005818282032014348806703320de424e802b005213fc67f8197103220342c981c70c02002c4088025000a0ca41b18365079a109c279879f0ffa1e543bb87750ee219d4104874f0f9204020e3c02b0052140428384ff101103be0058005016603bc51480211031067e28686c08333002c40880ad0d7a06643f8800b103200843f488110566002c40c80210fd202cc3ea815519fd06661bc85330755060e1598810815b02b41bb8065093505563488005028b1e540a1cdbb0ff903be0058811000a06a40598a29002a0ad43e840b380160ac440840ad801620440568a0d100902b63fe800b10221a440028417084a10843c387950fe2000c3f48a8319fe36ec02bc2b10fa901361318bba804f11b4351401f82e6142c590400b809a1a4400282f70ef6194402f80ad06f2015c348804d003e1f740028263135a029c3e88025004e025c005806700ca17ec30787af13ce3d34515841901e204ac53c822305ee1dec13a816b0aa215242d382050db502b60058691003e1f74131804d000a26b404b85fb0c1e0bdc3bd805f00ce))) (q (q (ReplayFast.packedGroup 6 0x86e10d88570682257a10dc323015a216a038c4850bf601c4065860f0f4626e43a387c3050e103c209828b0bda13b46884071890a17ec03881970a16184c3d187a513721d1c4dd821b050f17c4143840e84370a2c7598f3c80e301c410d82f70bf6183c3d289a31ea61b6c35e82a90546209210dc485145a140c3d1821b09dd01c618082f7090a17ec30787a300e213bc281821b851227d2038c071108a208c15788be80e3086c428884710b60b5c758863d1ad215a4038421b8dba086c157818c8437236c472821b15091b7636e88e0831b0b5c4168837031a3ac236ec2d7048d1b6e40f8841055e2212360c2db05c222fa35ec84710b6396442b46998a1e1a647b143898ece1c8c1df8e030b2e0e241ac46b3890a392c03dc48500f5084606580c7198a146a096c1910422147c04c80e7025a168a1a9c3530c751abe0b18b40894300d425046a9882e0ae2351c0a702c611945f2469784c61a9232dcedd0cb51a462a183308d0f0f4c532400f8152259400188eb102e0b8431d8a231ad215b42248931174e003c23546858a6e0f4c1b440d18aa22aea05bc0d1016d19ae22586388663142419841158c1a1ebc4d281148b3327dc393424b88e6092a2c9c70d1ea90e9e238863882cf059c0d343678b26103a1adca2d01dd0cf61278afa82a714a44f4414d829a054c02f43198b321aca13ac5ab0dc107f61e98366828b0cf40b182b305360ac441688ad10a2098c6338197028a1b7c4dc828b019624ca0a2c2b110a20a6c4568c67067a098c0fe866b0c2a051413a816b02e621bc49b84d117b615d41ad8218828b19ac30a831918ce0ac4428833d03fa0e9c0b5817310de24dc12984d117b615d46bc85dd072a051403183ae874f0cf414d89a911590c6663382b110a20a6c45682b3105a0c64335404787a60d9c1d380468633108418c466b941a24da0fec1fd067b0a9c44741fd856619ac4c4833d0ca611cc342886f18ca07f219ec653092a019c02f893307b20a6c2f085e5028622b4104853310a2240c1598dbb105907f64c481e503fa194c24a806700be0f642f185a7067a245a0fec68703fa11cc14d82b1141a092c45682b310a2108441683198632240a343c6870aee15a448b868b88e6194a343c63908e211ac5f089168d0b15ec2b589168cf326545a944cf8a6e133a335c29b115a24cc416813b1c220b12048c0910b99177e1c7854306e90eae1d585de898f054c0a684c68ccf11a44be4327864e001a331c973000623ac3318a4910fd198e00188eb0cc6227c1708f390c75198e59f80af02e6058c6b042c9814e0b22300c0bb1529045618781150abe1e943d589bf0ea6172410b85048bff00241c380528bdf17e453789aa8a4b105c30b4215842a1492197c215065d084610a82108b6308542d842f9842a0be2098c215026114b610a852c804f0854013400f842a003a04ac2150129006e10a801a8b8708542e14523842a148a0d5c215035508f610a823c869708541a5434f842a0d3a1d6c215075917a610a8c4e8a0b08542824279842a09e210fc215043d173610a899e804708540114135842a04d2050c215014116e610a8830829308540a445b7842a16da2dac215131916ce10a8cb28b5f08546c045ab842a376a2d4c2151e95090610a82408b4b08546d445a3842a26c22cac2151b5d164e10a8cae8afb085438043bb842a0eea2bcc2151909157610a8cac8aa708545094375842a0dd22a8c2150ea914fe10a87308a7b0854335453b842a1a2a293c2150d0d017610a805c8a430854342451f842a302a28ec2150e55146e10a86668a3308546134517842a1eca27fc21513b513f610a8ada89f708542d144f387a212e2274c151097909ee0578d4f04f5136e180828b17f6208a164c23302e6353c75d41dd88de12e2090c469097a001c1ff84db088e09fc09080ff00be077416444e788d20df226dc4bd011612ea26cc47109991356238863e899f0f4c2f244cd88d60df2265c44b0c79132625d84b90246054c263c05f00ce0eac2f144c58846054425c437788d60ddc1be400f8276003a0fcc60703f101562958054807f143401f43c782c60f1a24fc6031d910c262ff830888ef127c23b43af893e0eba23cc49f08f1130e2658ce08983131467044bf8992338225ec4c719c112ee2618ce089731334670414f829e33820a9c15319c1052e0a58ce0829b0534670446b88d63382234c46919c105460a88ce08847108c67044b78972338225ac4bf19c112ce25e8ce08953130467043d987b2338224ec4bb19c10f561ea8ce087a70f4c670449b896e338224bc4b519c1125624b8ce0892712546704473892633821e8c3d119c111be2378ce088e311cc67044538966338220cc41919c1112e2388ce0884b10946704417882e338220ac41519c10e6e1d0839a86ef0ddc569442188423382214c10304ed0fde6488d9308b636fa1eeca6b074b008459d43658772116c25843539ad218f42b78eda86671364003433195fa39243d1432f999a06f401a8666810309ac7a840558ae60ca41e783a50bca020402a42c788ce0fda0f5c1eb058d0b460d4801484ab1c1c4fb8de501dd092e104864e848f126c164404b8096017a108c0e901ca04dc4ed41db8466114a0e3c0371671067e2428352824f2ae40034005800a049a0c1c0050421050e002880681df) (ReplayFast.packedGroup 6 0x1044440845707be14343028197066e04c418f8895029e1b1410f834d14121d2a10fc1970a1a2b9c0de816b045e0db453041c78386221444886150c12000c00a888f06ea105c20d8411028e222428683370076071c10f858b05060d54073876d0d350a0e01d814705050d5644281470c120054208850d066e00ec0e3821f0b16221c3ed80dd141200ec19b850d028e312c26e86750d9a0edc70b85e5002e088c0df421f8bb60edc32b84dc81bb00ec30183370a1a051c00184f10eee1dd436687230ece087c1aa836501b9071e44381c70aea22521c8c60301ce38dc34d4389818a198410f42838782282426e421f8192146c114821e838f00ec19b850d028e298467a822f0e0e2d144d986c90e3e05d40e3821e83870a6c44082b3103e0ac442088910386106c141841083870acc40f829b11022244158884107120dd40e1888e8717094c530437586ea22721c4c421111222446dd841086eb16ec44a8cb10a5228341c18a0b150a223c00188850622194c39e85e508a60e5c23b436f8c120dbc518884086df227444a8a0d0706104432884270542223c2c588891122220477d850d066e065c27b87750e9e282454842d585aa29821acc6830a7d0d2e7888a6086931824168895c86830b8c530433b997a23320f3c5fb03ce235a191cd230a3101be0a684bd0972125403743098c3a11345ba4305882a199a143c3d30bc104b600183e2814b1ebc33a80e50f4626e413582fd05160294096407b80f60dd211ec0cb0d5d01f611e853b0b9e37ac03e80e881ab17ec28580d484870f4c21184c28483145464f421b816a2be20fecec503f3371c6cb8da70a3907de23a863883eb339c2ca41d58356368a0cec1970d5d05864d28b0a82bb397c4d4414f8c0e34fa098c50d066e065c30383df0e820fba089c4210905043629b8045084607f2083c54f19d9041650e89048173024c27e40b782ae001a03dc38b070a0d42039c14f0296017a038c60f0f5e1e944f389bf016e0d2a037c3d500bd014e11a82270a35013e2d485b2807b19842d44033882a00661e984b880230f4c2ed40099d6a31f417b8071002200245478a9b055e2dba009c4070f3500260388303060a0c0417b84850bf6183c3d187af0f5a1d1c3e189e70daa1d9c7b582870012144428a80130a4201740fc87330f1217b4688859f00320dbc2a283c9094e12bc2248105085200cc0fb8c950c821b040b08882806706c401e4013801214542fd860f0f461d1c2ce87ad0ece1ebc36686d50f8601c4181830105ee121403d8de7002634442f686230c42103c2068289067606dc38c86cf0aa23b441de806f094e11241c78032802717ec30787ad0ece121400487a30e8e0a1c3d786cd0daa1f0c323879b07ca12146f3807b0bf601c4280858b009e06dc288830306020bdc009836f1da20ef42cf806f094e1e0c224838f0d9e00ce019803d02da0752009c48500f617ec03886470a22167417b8f250a8a150c009807d00e612ac224803c809f063c1448d77048500f60fa80339a022fdc4708c3510e9004e2428032801317ec30787ad0ece01c41818305090a002400983c50065004e24287a30e8e3dac2ce87ad0ece1f0c009897f03f22da46ae858f0b2e304422e84a6802712143d187471ed616743d587530f5a1d9c3e18130801312142fd860f0f461d1c7b5859d0f5a1d9c3d786cd0f8601c418183050026044c004805d0f12006468885ed0b5e07e41c7892e8033150c2cf4013890a17ec30787a30e8e3dac2ce87ad0ece1c8c3d786cd0d6a1f0c4dc87a5002201c4182830100321acc1448191081e104c1f383e500261c6471d833a80271a9c32e80fb002e004c019807d020d00ce09f84ae803312141438f6b0b3a0c0c182830105ee157429086d7007a0064207840d019a0a2401981bd0692129c35c845d0b5d006602e87890a421b5c353851b0bda0f9c1f28d11006603ec2cf836f00a606f42d18019002e004c027835880a70f9c35383e501f6397c1ef86930e261a042dc800d0516197405c8407199637a40298351009f04342528106807b0c1418185210dae19dc2ae82f7090a25fc0fc830907ce0a247ad8033835e09140ba8c030cb900262fd84850c1e1e8c3a382871ed61eb43b387af0d9a1b543e189b90f5600440388303060a0bdc089855d0a42017433b86d70f12013c14581bb03720334122803303f200f42f680091a22167c2a281f6806712143a38f6b00ba1e242ce87c3006619740ae840d0bda344434485450b3d057624287471ed616742038349094e11742d7879a809f0c0c18284850bf6183c3d187471ed61ebc36687ad0ece044c02e87890b3a1b543e180710512103c20985ed07ce34444bf859f0a8a013a089c48500f61f9a027c303060a0bdc2dc81bf00f614842d186d7048a013c0fb401180e20c0c18282f7090a17ec0658ad10f461ebc3d689b90e8e1f0c33a86d50d9a1d9c2ce8f6b050e103c2098113051617b41f383e5066a25fc290805d031e344436b87890b16090c280815d0076168c3d48389002e00442cf81bf0a8a150c0fb824482bb121406585fb15a21e8c3a38413066a26e4143828b031e01c43e1840f0bda34442c582430a020c0c1828f6b0f5a1d9c3d7867502260174361897f07ca16743d587530daa0bdc0ce815d02b2086c34c8597071e0e441dd81f70481)) (q (ReplayFast.packedGroup 6 0x54c53044299dc629820fdc1fb14c1103e3348a60880f172c53043f98d1a29820c4c1e503110fbe54a8a60870f2924530436b949a29821accecf14c10d4e55c8a6084bf079412f434983ca3172059c0b314c10ce661a8a60864b2efc530406980d22982183cbb114c10b8e5a58a6083af075c53042df952e2982124c24914c10b762b78a6085b307942c4428583ca161a0ecc1d914c109760f2825c840f081c5304205840a2982136c58314c1093e2b58a60848315ec53042258afe298210dc2dd14c1085e16c8a6083ff07fc5304201849e29820fcc2df14c1047e01a8cb6818f17ec0cb850b0c161e8c4dc826f0f5e1b3433a89bb0e8e03540bd80c703760124107802f04220a2c136811e818f05b40cb826f02ea197410b811f0516031c27f8231065d047e10b86f90e32000c13584f506721e84325811f060d05ee0cb803b007e0ea4601817504620894330817b0a3507be01d8241037a07bc318409d813a2d820c0c6df13721aba0bec18114c1034e5bf8ac481a318641664013947e2982007c20114c1000628585fb0c1a004c00783010f5e279c1ac800112f2034c4a080d1135605cc530896509a2196a068c30101a1034e1808359001e142c10d834880fb0c6c27a400f81aa162c0be80130bf6142c007867904d61e8c4dc82ff050a2ba40cb828b06020bf43d587530f5a1d9c3d7867513ce20f44bc80cb197a227c170813b0c7a18ec22485550956034c218846d091e0d143ac80a900fa198a069c2e11ad218ec498856d12c9003e13587a313720bfc2fd819705160c0417587a513461ebc36689e701aa162c285800101a60b8c0fc883d12f232f444f82e10996003c1a241f98bf609ac145865503f211cc13585fb050a2ba414582fd146e09bc0658cbd11e22244170899b144635a424d837d062e15bc111832f14c10b8e41280cb11b907e6192883a82fb19441ac40d380020c0417587af13ce03542c580d314d63d345768a6104d605440be8655092a02cc18b82e318f905f64bc894105c60d4a069c301002603461a48358802731a406a400184d617ec14287a313722ba40cb828b06020bf43d289bf0f5e1b344f389bb01aa142c30f8c9d06d6036c6e380d10c62369c7638ec50b7e07e42a8853f0372328c34a86bf02fa0004069801309e90dae2fd80d50a160a1430f87a3193a065c13589b905160bfc574830105fa1e944df87af0d9a0dac068c61f1b8e18c4319854308ce03421b5c1970b1a0dac6e38ec5069e20bc65180cd194217321b5c4a11b8e3b142a9435985d62aa21a6c3d30a5617921a4c2a5113d0cce180888285c70b8c4e98a608317062c54241fd937e07f2093c12714c10cb66be8a608633076c363898f171d0b0e1e982c1098d087e268883283a3136431c418b88d611c460040898dd22bfa02ac3331dfd0136412804d0112015441b4125844608bc2f2805b8aea298202ac609004220f46d88d01105e20a422f81410ca611fc70784ab0bda1d7c3a3849e809b20b402a804d1035015641680551052209422f81410f9e209c02d8837024a38447428e151b4a1c143b08d93061d04962948609004220f452f829510420bac676812514c219f40c589e90009049622f8141045e20d438287070e162e0c364876708220c7c258834d043d0156416862b08f220943048021107a049440d805b106e20bc1ef88e314be0a54410865305d611fc6768d67012e194475b810f0b4e01541be4125905a013622f882f07be013207cc7bb0a09022602d881b104a022411b8a6108be1824010883d01f220a420d832b053e0d2468e82c31042025c2aa82631c9a09da07cc82500b6206c044823714c2117c0a083bf09621edc41787630aaa1c7c1618e511a01022622f8141061e0224382870b105a26fc3b386370a9a155453082c306560dac414405b88be20940a0823b011220b402d841b01f102260a0830f0e0a26fc2a68a6108be18dc2aa8ab50e161d9c4d18d6f14ea27745888a5f19da17b4414818b1d6e14bc5d584e480b7016c0e8883680b720940a08609004220f404487c10f7e26944f3876706d620a4187823b10360a7c1a48821134e016c4194089904a117c31b88330a9a29842aa8ec516a205043e788270112206c161829f09a20cac1968821105210c417a85a5141d02263048021107a06a411d8a0f061e20a438187090e163404297808913761d4c3b38507066a04942de84f083a32834419404d853e0aac410804d14bd043e175865319da111426983191c4103e6507882880bb01742a986d1089e03e431481090d5a1ac437b89990b8e09f40ad81d080db04ec57886730ece03a40878109095612c403685ff070e10ec1ac436587a60d920e5c59b0396151a1abc3571bd20d421bbc47106ed094e1298bbe87cf051449d43e592ca008447043e387a613121eac55f1a1d0f260cb80ee878b000c419410586861824082841b105e000c49943c180060d121b6c36d161633f4382436d99c628341fc836c8713051c1c443bd802a206a1ddc2d9024d0e2611d8a0e86eb39ac421436f890e39ca1b2c07309850d565ed8a60838f181469f41619a020efc01d8d9902c21c920e1c3370076144c1c889b3061e1c1c34f86c90e3e03a46608d99002e0f0c1c4414f828e1182098c1c3110a22440e3881f12ba0dbc213841f054210944208889111e) (ReplayFast.packedGroup 6 0x14a429a8856807301bc04182ad000a0aac0098a6b0c120a541de822f02420d1412c8003026218542088efb105e14340cb833700ae00e40dc81c70d8900e61ef8337032e143400187cf104e08bc0b584d1038e1a2c362873b06fa06f41bf83d10ae600e42ed84e5019e162c18f855b161a11441f9808d04f1033e0b584d102ea05b41ef8337032e143400187cf104e16ec0e3871d0e761a2c1be837f07a215cc2ed84e50b160c7c4c38b0d08a20fcc1a88771011a033c2e681350c36072a098c013055a283410e4121802629ac30483bd0822105c50680568107020c15682ab10be104414a815281070ab40098a6b146e000c1a284170cd604847b2406f855a004c535882900060d1420b804b941a242201fc4211545004e01f82a714be36c40a282b30ca2004c2eb825b00ce194c24a89890096176412b838b044608242d383110b020d540458ced02aa05cc5768197040a1b94338837d036e0ca4717403f8ca2004c14d82570716082401f884b120a229c0cb82a70622020c52f85810dda05cc3328cec802700fc00989cb1b6205141538a5f131201bc159801305360ac4421808b9036128c429401380260d52037c533084201bc34586868027022c6d881450a660acc32885a713120a9c52f8263002628342108131015e098c2518c1d0dce26644e387bb02d217942aa857117da25320b4c3d7079e012c1be4131987220ba045c651041200fc14d88a7032e0a9c52f82b31052022c48280830de62bc4204408b807e1944104858b0536229c59b81970026283415382b30262105c482882904c6051404180cb015e1bc43e28d590e5e06cc4c3408385660a9c414823d14bd015e4a28ca9106500fe02b834302c60acc01f8013141a14a40ea8d010a1a020c2b98e790bca162c1ca83d109ca05ac215816904c6138c4c340838ca2169c1be85ad0b4e00fc0098d0103aa14a4159830b00960e742f2808b07b2020c19a839f064a065c6768251135605ac26981e284a31b7c37389bb15e20944584882e873b075401f80131a020acc185805b066b05cc1cf89a91a26065c36f803b1376094441741d58822194c158829b10860acc40d816308fe214c19b80cb08261d444f381d50ac205120eac2b10566206c14d8843007e004c506841707da214a01fc2b105660a6c1c5841100ca215c5c9803e8027004c02bc2a714bd004e1588857056620cc009896308220e1c5c9829b1166065c01f89091b620f140a2403f91660ec41318833176a00fa009cc6305660ac442b83a507de0514419816317c207541be8057032e004c29983cf14ca39e42f2858b0b5a1554120839d00de2e4c1af84571b2a0cd43b784f880270ac442b8be1056620cc1d283ef028a07541be8057002624221f7c8331b620a6c66483f0874b0ac442b82b310660c2c1d28db1082224244a28dbb073d0e965f082b3106605141aa81d506fa015c1598145056220cc1f78615048217941d283d080af082402b8e7883ab194c401847303aa25121f7c857032e2e4c1e2c7c50787032c4a243b19d4e20cc4a284111b7636c448443a5856625141f68832840b2514251883283c7078c102439f94d60d5614d875a82d30a6c6d888a7115e0cdc15888430a1a0acc41081630ca2162c27887770cea2c22026c301115d004e6dd8944800b0a9c53582ad000a05a41a2800310760b940098832800b18ac0028169068a000c1aa82ad00990d5600182ad106509fe026883284b3228c4568003104108761e28936809b013441d4169891e05a41d241e985be001a0d0c2dd06f905a60778169034211e422782df0901068614a80ef000a18240b4821d02aa085c67682ad061607a466e82ab03420ef40a9845f05d6013445788a706ea143419b827f04b20e24381870707fe100c45b89bb0e3e18542708d1484ff0504187865308fe09fc62488b684ff14a409283b709b908760b481c387de001a0b4c00704fe070c14a8169000a194c23f8463059e087467641c388f2070c31e421d9cb6187c70741539176054c41d41c385ba3bfa002c005043a105c13f81c3085a0ec450a41c38936087415582ad054e001410b8ced14d60a541c98609077a105c5068b070d1e08ec17588210fbe22bc45288a70272070a10ec2a714d60ab4002821719da0d1400182eb140d081e175882082a725346dd8910800b00140938cec824311cc0904005891e00141a28417052a054c1d8839282a7123c653860909360aac15683bd000a0d1420b86170a020a541758821114a04e40a9823b18921c1c34f86c90e3e22cc58388a706ea0bb46cc8b451982348c1e1857c82a7123c14a8005068a105c17586171cd222da002c2a7000a000c535400587d60ab4153849f0942108430a83c5055a0a5441082a7104a126c68084d1043a14e402d835509a6054c1fc839f000a081a10ec5bb04391286156829510420a9c412849b106628341d8821d85d60874676449f855a30fa103c1e3040d0f161e288e08937182414a82ab055a0a9c24782b9082e126c24f83b107c9127e3048021107a218448988bd1b76253a24dc609091e0ab415c8417054e2c1c1f2448f854e29aa241ca6b074b18241d243bb94a629821b6c3bb14c1094e1298a6084b30db453041e583ca096223ccd7b14c111866c68a60889f1adc530433d867a2982222c60114c110ee5d48a6082a7)))) (q (q (q (ReplayFast.packedGroup 6 0x2bc02583df174e11244b185e7020d012e02580eb14be028c06780c90b760404009808d0c120ae453583e70536044c48488571166251401d89e48203105c1f840eb811a004c30482a707e21aa4535404b8192033c00986090096297c15383e4819f023400986090a6a0ac453585250571012e06480130c12012c14d83e4809703245c980a3011a004c07585330096212c4308853108621243e98337019e26a2075c08d01920554023804b10ad03260468529015629ac14d82b11a02055402380dd054e03640648a5e81bb14a40558a6b141615c454283110bca12cc50640d982a6217a064c0ab14d60ac414d85290146004c0aa80c9108621243e9804710962184429833703a6033e06581630dbe26643a387bb08260c0c6f08bc908ce029c1628137091502ae04680130c1202ac15c40c98a5205540d4804701460a6c0648905114e032c5c781970301011e0468013008d032614d8173014616ec01d8d13115e02ac1f38adf0dce271c07940ab8a521492051c08d146d011e2108046813705cc6b1408d802601be15984828087182400983dc80730a6445940138086004c1568a5e80270194021801304c60a8445940138072004c61c8944805b190c4a24013868a010c20f83f10c2e01bc50682a11166065c1568a5f04c623d4401802d1212140401c801314d60bcc17a86510b16251419b84331896071c06689e70e3a3a240ae851a8087010c046408f849e0df2021c08f19da026c009804314d6033c103409b808618240478ced005a00e40098a6b0556001420883bd045e0bac4538821114a22bc1ba850d028e33d41768337168a26cc383816d02ea1c7c744857c80870a5451b829f002629ac3048a5f077a023c67682650072010c0b98c6f19e9010e14f801314d6182452f83bd0822023c6768043005a00e4051852900b6026c488894d0076029c70b869b0d4226ec3908d14813709940b183eb0c3e026c62080ab0e0a263c65e40ab828e16ec1778ce7197e0bb409280ab076e1d8c50484ae8137051c34d86df0e061c743da8c9b1356026c1778ce7197e0bb453985270b8604940d8845b0e260c6c47683b706ad028e50480a281571a7c4cc8c9b0b61028e0218039002629ac14f8609077a023c208802d18d233b44b18909028e297c132803b05da053c5a1845b089a02ac4a2850d0076051c0b18337103a0a0c1c880c901ba0dcc66b408f88222f84329808f01460a7c20886530ca216b426981a702520a32067c01314d6182416882b68147010c0168039002629ac30480a3028e0b4420883bd02a6033c0028a5f014e018434e8b0901c627e445340cf88be3bec67a87030e0a26e44df8ab5019e229c5088904819f117c67a8705137e18dc2b1855b1df61c0c4dc8ab515d21c2c3b387070d9208bc0a383a91c7a27540cb8195114a347c45740a38072004c13f8043808633b4046838301460dec208808f0ca5028e0468be101c2028a046c013043a00b401c842b1419010e0098a6b146e0f04021829500860a7c0098a6b0c1228dc1de8a5f17c2028c0098a6b08220e0c016808c81472f340fb837c811b3cdc484850d00760232021c02d002629ac30480430706104402580151065012e02b89088087004c53582eb04b100b601683cf07ae2f84328865306fa16b424c805e805b00b42998db10026060c5f086530932028c1be804300961792021c02d0822060c32981550146004c5f0849906fa36c429989890086097406781c506c5033e194821c814700b420881550a6626240218db100260ad4213825d141a38b41af404385f6004c021805b1b620872021c5330bca01a419e8db1008600e400982fb0222088c0028a5f14d6182402083bd019e1f3c413882d014633b425681fa8147115c0da81a30f82028c4d289e70b8626aa067ccbf00c71c14030c0a717cd010e2998db100262b5430b842700863cdc1b585e50c7207fc39e837d07360872021c02d0a66262430b8427002629ac0828db10072182402185e504ba0aac14f82d114be0964080882c8087004c2b8821c805b36c40098aa3084e00b410e40419076000c49f402d805a2a8c5f0842700c214cc6d8801314d6010421c81430bb605541b1832906fa010c14a80d88087004c07582b6808315c42aa802d1546004c5358105084e14cc6d88039068a340400183df02aa20ec1b184571a0500b6551801314d6041401c8be1084e14cc6d88609005a010c04383cd0bc617942aa80630ae6016c2b8837d0082049406782b701b3043c12c40cf8c060a5452f8173019e33b457686df0dca1d1c33881b7037e13ac504840d1b0a17b44168ae5127d033e17481f080c7109c6d880130439010603080630082010c1de4039807e00e4208408d82e608bc61b81be809715cc10e40398026012c01c808d0ca619442d6849503520adc06c81670519023e04781e080972f84046842507e2012c2868a0d054200e452f81631166065c3288653128a162c2d6847f08e60cdc27b807306fa1dd41e8874f09722a44237893680971094025408d802629ac3048015011a033c15a842510a2185c5f086510ca604842d6847300e6077442741218baa0f443278473109d033e416881b082e1232046c3eb002629ac3048015011a087440d84d10ca6283423984b7092a0df42b98142811b0ad42128c808107185c2128a3680df) (ReplayFast.packedGroup 6 0x179c46640ed87be02d413282770a9e1b7a05ec087006211ac54280bd07c610646a040bd806211ac0098a8512c200c42358a85010e288c02f8b3b0bea28dc26582d7021e183a043c03108d62a1402f8b3b00d600c42358a8511c2017c59d8087083228dc018801308d62a1407a811102722b443d786751936225447a82f8810f00c42358111010e036c08480bd07fd03462358638810f00c408c8493146e017c2358a85022e0f4c068808701da0ffa08bcb3b150a045a08cc05f167600c42358a8509760f4c08bcd4100d50446018846b1c9e017c5428ee11675042602f8b3b006211ac542806a820f16ac3d78de48063062c018408780d62cea018c031010e0df42bb81d0810f017c59d85690cd601ae470812d126d00c6009806b0a02021c565810704ae17941e88030820f004c0438acb00d62174619850100be004c1b8896107a635e2043c06b0a02017c2dd8087020e0f6c070805907a6134410c41079a02021c03581070a020ddc42b83d31da9041e043806b0a0216ec02c88570c7e3b541e983110bc903862858856810f03bc12b806b0a0216ec28480590212179448483d1180101ae02f8b3b01c215a408385f51bda0b5c0358a3709a2021c4cd8894821f1ebc4f3833b112901ae07081070532036c02f8b3b0ad219ac4cd8ded05ae0d0408785f50616044436d80b500d626ba088c5690cd6134449b410f821e044418088c682230ccc05a817314d1043e0d4888100d63824702410984ae133a083c0e100263e4a070c01301c224a42388c74820b13cc1be40e1820a038402f8b3b0bea0df423884d5150a0b5c1708107146e021c5428c08820f11c45428339053222541a4806b1c090416070899b06fa11c4542889506fa11c454280e109aa0b5c19c8105108a2e4c4c84105950a017c59d82af0bea28dc043c9cf0675017e04383a700bd021e2bb805f80be1a2c1be405f8b4e193c2b4866b0b4e004c24a810515aa178468b80d700be021c083845303320554268831315320d82083c5690c7104162b484970c710406111828681f308dc4b0897b14ed03d601088e681d71ebc3d289a5137e0bd41878dc7058e16da072c5631325037e1258b3a81bb0d042078095099a18f206cc1970631034625c83b30985033e0098538819316a418740c583a62664055c2f505e61c1c07c40a3847632fc382898f137e2dc46d38dc5042902864c781fc813b05046294019882a0b0c00c409588e21182046c17d000d022e4d5817702de0bb417781f480fb17dc28182370229015e0bc851a80970804267404982de099c702402f807602740bd401d8a16065c2fd807d041e06ec0248a7f003a00bc12282111b9a1b62023c0c500870264071403f9bc219241fb4037841a2c140748093006e16d201ac11b0232037c59a81af154d004e02180350096023421b8047054e297c14d803f0026015c41088bd115e229c0cf809b077622ea02bc0350096023421b8047054e297c14d803f0026022c04a8057120a253c584809b0d3a0eec4df8e0d02a50256680804a811700d4046843707d6011c1538a5f053600fc00985bb107a34044178829090a209c3e7826302c614340cb843304a214c406684db031a054c7908565027e1572025c0351b62012a02bc0cb08121bac0ce404b806a023414d8047054e297c01f80130096208445e88af114e067c04d88bb0672103c741404b811a011c1538a5f007e004c4198965128a24240cf809b0602012c4b14035802600fc14d82a714be16ec1f38035011a015c0458dab1175022e01f8013011a0a6c1538a5f0b760f9c01a80571b5616ec1f3803f0026023414d82a714be00d402b8813129a06ac7a94057907a2084068883a806b023414d8013006a20f441088330ae20c047588cec806b0a9c52f808d1c2216ec1f3803f00ae022c67686430069022e02b803f027616ec1f3808d054e297c7088459008e0ac415f843b05ae18f47588b931d760e84594855704061b9c23b869d003a00bc33989c70862038c0848ea9000e045c07d81570cbd00d601f813b08b2011c1538a5f05620a6c676806b17fa04745a788d90dbe1b9c00e802f006a1a7433980e3021203d40458387172607340af819104260282045c31d012a2b1a02bc03f027616ec1f382a714be02347088459008e004c29483bb0ae2282c04d81731d763ac41888b290aae1b7c3738ced0bba1a7400e802f006a0ed433989c70c86038c105810901ea3aa42bc80a10a3e09c2023c2b1007e004c023804d0a52015c42f8571141618e418885e50bba0e5c17383ae80af0ac4046881b0026218401f819f10a501361588856809710ec67640479b620ac41538a5f0536210c046803f0b76022c1f3403f807e015c2948525008e001452f808d00960a6c06780570a52340406e80d90716016c2f280a3002616ec1f380af141a12a41298ced078e0f7c026894e80af033c42b80130146011c0028a5f00960a6c2dd805707ce058c0578945061a25941ef88b31212098c06581ab00762e9c07284490cea0ce44b186190be5015e067885712120234025829b00ae0402025c0130c1229ac01080ab12c9011e009860901920f94067804b01d614cc0aa804681d7033c064885700960324484829b011a015a025c0c90026259406489450b7604041f382a714be028c06780c917262b7c37389c70dbe)) (q (ReplayFast.packedGroup 6 0x4c2dd8108800f0e8416982a500620df42218469000e0b3a05fcbf312c5001e00380bf03b239d416c410992ea252c09f8619164d041e4dc826f193a0bf419740fd94ae183a008c2c1002103ee3e089e703a5035e2c580e880670f4c01985370976048c00d80d7169a3baa048cc41012103e63298b3a81d3194459d40db8caa2cea062c495167502e61bc8b3a814716b459d409d8b4e2cea049c2091675022e2dd80f8810f001415d4077820e0082005c511001501b62fc869080c7180c198406188460d9202ec46b1445015e009840a806f001463940359daa048200ac18506890036032800d12c2015c1858035006e021c00680211676000c1a2866b00ba079400a844b02e6105c03086e50ce2350c193890880c30c2c00680211676005401b803500060d1420b80870cd601740f2844b1d76025c1fe8a8701f9015e01a80370616021c4af4037801a008459d8015006a0174053809c806b019401b8035001a008459d801512c2200c47a80130146257a01ac003068a00340108b3b006e024c20b8617002a06a402b8061006a1a2c0318eeb06ba07b43284063801a00846a28b3a80c300340108b3b006e000c1a2868b1e0600d202bc00d00422cec00a81a901b609cc1858013057900d602b803504ca06940068021167600540018345014e04e40d1844907fa105c20a8c771685015e01a8b53001a008459d80150f6a1f0408489a513ce2c2c045880f0026202a01ac0a7001a06940108b3b002a000c1a2830b006a01dc0d480db04e60af201ac00d00ae01840098c33001a004c407803480c3015c40580351735015e0068021167600540318b0a806b051c006806d00422cec00a816300c21c143768cbf19ce08a401a85b300ae13f429d87c10dce065c3558dc90ce609bc07d8b34806b01843828cbf0d3a051c0068021167600d400a4093801a31ca01bc963001a25d400989710042000c1a28b3b002a00dc18f832b1222024c01d851316160efc60b4093882e137c30b4077882e100201bc037001a25d4001834500ee10dc488407780060d14224800d12ea004c4b88021167600541c4846f08d227f201bc00d12ea004c4b88003068a008459d8015006e025c1fd8e7d082e17ac488403780060d144a6801312e210141fe891102c2105a006c0650019006e2398b3a801b006c47a88030272029c0b1805d12c6296c30780c50f5e08344f3867504fa03a401b8093035e003403b84fa803723d440181330272029c0b18a5b135a183c00d8235044e098c05c87ae826723d440182f880bb000c1a280db00b903160628139014e058c52d88c50c1e0be44d6822d0f5e099405cc67501710176099805d08da28dc09a822502c6183c3d789e708520cea09ac359026a19aa099c05d179a089451b80211676005402e8273192a258462487070d3e1a2c58489090836059202ec05d06fa09b40fb405d826604dc02e8cec827f20e4009883680bb28dc16e866b00422cec00a80a70282150462c89c5047608e411486e705de0174036c8fb002623e202ecaf11936029c036845d00b904de16e81330cd6087c09ac163014e183c4d687af04ca279c33a88c10fc6148a099c21b02620df416e834a826311d4230412f8162027c2e6412d868a0fd452f41298bee142c2c940539c66014a01ec01702e20bcc04f803c822b08bc2888114820308ec287816302e6183453b87af134a279c36681b91e5204bc6cb8100823718b40508704816f02dc330405780ae16c202fc305082a134402f837c8213058c30f826518810406109851a801300244a240e5814e3aea067c06f11c20b84072407583ce03ba037c07500de142c2088bf680eb01d417588cd0c4a237c44a407592c6033c117880311ea19bc38387bb1eaa0bcc6f082f5015619140d4880312be104406a819701c2379409987af00ea3a8a076c30111990396265893700622fdc31e8449128a378c5c58833054a2252067cb3b0bea01bc067855f1325033e07680e500de2cec39387a5137e062406740ed80de2cec39387a5137e371a072c06f167617d407240cf92be01bc59d88f510061c9c17b88e10f4a26fc3d187c30c3218ac2fa80cf0a3a15444c98bc91c1a155422480ed1e4a02bc23f81011066106427441018f5e1b3433a8b3b00de333404c8cb50ab903b60378b3b11ea200c39382f711c21ebc4f38b8f112a1e944df86cd0f4626e430c85f501aa065c2c582a5106607bc137890902023332057c551015d033e4b1893700de2cec7c38726815f08c42ae406f8212033c4b080cf128a033c08d893700de20cc0948a5f02c603b40578c6282530a9c076c0cf01da2382067c0cf1a0102be13183c9015e032c3e281b31ab1033e28380cf021231c208dc11b021231ca08dc11b083620aa092c61902e60f5208dc10902360486746811d8026258208dc11b1a0206a4286819b1219046e00984888233016419f8970822f02d433f410f806214442248bc1021e02d44a68ba70e8a279c75d838b1dae0d32088c1a91726186401085f50b561f043e68ebd031218c45e48dc7071e14747928e7f08fe2664260870702563d52087c515165600c448841098a1603ba076cb3b0042142c26b8b3b1a0a008205ec0a70cf61c9a02fc46f15ad010602088e8806300c4235808714462a1444a803108d6021c02f80bd150a2cec49b894501da) (ReplayFast.packedGroup 6 0x70c140877d01da05f40ec81df001e0e8c2c240bb8c320014470805512c20a3c4598b7f0b4102de5fb8856811f233402a89610bf6023a054c5fb019618444de828a811f01545fa89608033142c00c8ed480cf2fdc28580ad0126019a046c05500df3ad44b04055800a0a9c470401581e62512002c015004200144b0806f1066015445982eb19da0c2c10e88df0272004c4af8237061e1c243a98705137e258c2a684170c2e140406b838c80df0054156896080ab005414a8960802b0c2c00a821d000a0aa40464015928a17e402a88330272005400288f5100601bc45982eb119a393c4b180eb0c1d01be1488055106604e4002885704aa3d5202ac015000a02ec1548857045e0ffc20e8419006a2c6200ac0050616015400a806f011b215c149805a80df0a74730401580aa00542258963000a23d440189450bf2023408a806e811b00542378469011a0df202ac01508d211bc1be8005106604e402a89450bf23c3c046c95f010f02740744055802a112c1344015802a20cc085805512c5005600a806f8552215a00ac141000a3d540548706800b0db4466800505220e4a002c08d061600141c988cd042e021c222877c800b01bc4668217052620cc0028961011e04e442b80b70f5e1e944d289bf18920c3c4af8223060e005430c835303c2015a00ac0150c6101be149883300de251205bcde509ad01be047800512c2042c09c885711ea200c2fc8b2d14fa183c111822904720bc4177895f0f5e02b428d867500de011c05b40ad8352140476a80e107a6024c2f1408d811a23341a2800512c2023c2328a730f7602a64fb8a891289023610b808c811f0c2c4b182e5011e08743be829311660bac1a988cc811f023c4b1832d12be001405d80a910ae0a4445981c112c60b9409340a9906604e453e8960811f07a44b1408d86a61df2028c05111660bdc0744051801a20cc47a88030f5e014407440898f7614042cc4071818a03e2037cd2315e6184a02bc09301d100be017889511ea200c01085f500ae183a02fc29d1165010610d804080af0bdc3d788b300ae16ac42b4057801a0a7451b40518b560f2a020c131069635b40d0402f92c600bc07782f1048e233201bc0e101dd00be16d8f34802b155404640078bba000e0288037011215542248bf3000600dc2348015088200c449f88e9000e05441214007806e02242aa844917e6000c23480370062005447480890062244401b85f5089200bc44e80b50dd22fbc157885e800711a404480370aaa112401885bb000e01040018bf3005e258c02f8d00800f11a401b80890aaa1124018800700832fcc49f4007806e02242aa84490062000c037883b1782207c00380410246015c0708bd280df0f4c1bd803701120e842aa8449006202a45f9806f0246217c03885e307160b644a68b170a16043c020889c80e32fcc018852b12c501be04480370aaa11245f98031000e227440980a9129a2e9c58b81ab11760a5c05f810f10bd00de01b844101f100de03785d30ba21a1c01b406f82660142033c0db018a019a02dc8b300de238201bc3a1006e159c1be8133006e022401885bb000e024c02f805b0ace0e841be84690689017e488811900be227202dc089012617dc003803700b6023c47687ef00e1023e04485550a1217dc5d64037811200c401b8963121224dc07480070126225457f81170f4901c603888888113004c639405f889211a449f80b50111015e2b383a1000e015c017834701b5015e020800707421554224803107a6048c02b852b068a178c126847b0882018406d8109174a290441d894d0a16378a02bc05f08d20e84066808e805f0a942aa8449002600bc1a28469015a2fcc02b8960815b00c4017834508d21faa017c0410aaa112401880130b7602b402d80df054603d44ba88fb101e04fc487885d015218bc34e86c7005e0a3c45c40f58bfa1554224861102421ebc41d881311fa244433a86cd10be00bc14788ba81bf01042aa84490062004c1b880df17e6142448840df80260a8c42e40ad8082004c05681cf12c102b602085fd0aaa1124018811d0242258a020c0f5015a00c406f85550892004c02040df8742066406f837c81eb340400380f50bc612d407b81f9062d03de1d080cd8062033207ac03107160e84066c54b05b101064b18bf312c100de2a58146800f0e842a484e7008200dc151828f0a92162c1d08013000e24a4455884f01aa03da003c0370882001c07c4041806e0a8c14785490b160e84018801312ea24b409b8469000e024a01bc5490b160e84018801300820a4c15484e7006e23a44ba8137002a024a01bc041052615242c583a10aaa11240098345026a23ec4078a1f125200dc07a88e7117208bc21884410146024c3028061032e243c1b8894b161a0cdc06684f70eee1dbc36689bf175e06e431a83210c3609e209ac04101ee17dc15483a10aaa1124018847b088204d4051806107b62a7a09acdfd002a142c51040f78aaa11240a240418a920e842aa844900620df423483450286000c02080930bee155407b4003946e000c09a41478742139a0a2cbf30125050e00985bb027e000c473413790be035445d413597e623a2099c44101b5048e29b83d31435048630c8bd480a30e840284007868a04841698e67000d0486152828f089200c42aa810917e622ec18088d08213))) (q (q (ReplayFast.packedGroup 6 0x2e4c018825f10ae10944af823713a61b2c37286710da6076c0c7819909b218e42aa828503e60e640e484b900e602e4110400b8c560014470802f0082257c000800b006e04b464a8bcd0c7211d4021c08706f90106000889500822334132800511c200dc0a0800b0c5600bc0b188f51006010c6538a890bde1e8c3d68a9d135a296c3b380b1047e08b41778981130619642a9815b01f2189c2e08d888087058c31689b508f90106000800b006e010409640378c560014470802f000222540068833006e24dc2258419099619ac10d82dd04da0df400d8447097a052c07f4037806e215c00288e100022254006883300be000444a80b50cda002a01bc001112a02d4018895f0c560014470802f0016058c23e8bf704761eac57c8753119a03a410d83070b16136455785c8801700144708001112a00344198961054222cc0e08961001600dc0208936806f00144708001112a00344198037056a215a01bc4590002225405a801312be2e24316400b92c200144708001112a003441982a11166002c0e0402d80360df2005c21b0696101c6b482dd099900160028037001600b441980010d2e225201bc297116500b61578004803b02e40a6400b800a00261588960800b000444a816310ae00140048833001600dc007c6110f5e279c072400b92c2318c007800512c20024005801310ae000444a842f006a10b410289368017215c419801d126e004c4af8001112a039404d86e5121219c4005842c801f25846318857000a2584009895f046600244198001112a2e4c01682c9001d00b6000889504c6004c4af8857106624dc753827b1212044c2178bb68013215c0048037000a00e40008625112900261598960800b0d0400282dd04da0df46b689370c7a037422182cb0012233200ec001040a2252005c19703b50016000889502c600140058eb1081e233400e885715da263c3d280370c19007600088951d622334132800b055e1a94419400b92c20acc4b086390892002c49b8001112a20cc053829b11663d3437389c70039002e4198961000a103c005800f9212106c14d88b3085a004c4af8001112a185c0c3850101b2215a005c001112a004c4af840f05920132002c00506fa002c0fb8936801700141be8eb1119a18e42388009800200b444a40058c760344000889505ae2334132863908da3c2a000c0010016011c42b40018012258c00288e100020174170840f012a0df2005c081116600244b1800100aa033c4b040018012258c000832d00aa2584000800912c6257c023826110ae003c419813b000a238447a8803051e22cc00587af0cea1b343be8d2304e6055c16f809706462bd4115819301861aec0dc400b80aa010c4b040018012258c00288e1001603bc2dd805512c223d4401804710ae02044598001119a393c1528eb110660164063846d126d0206002828f11c1011e00282a311c1010e5fb8aea8017002c02a8961000a238415180b70c25002e02387ab0ea61eb43b387af0d9a19d44af805512c2001447082a5051e0a8c41988b310ae04ec5fb82331a46332c00580c30085002e09d84ab1306329400589811289002e47a88030b9a15640058591090e2512023c449000a23840048a2312c5009e1ad895e803b2e9c4a2400f800a0a944704009800a238400482a51065002602a8961000a23841518037011a00144708009001e0e2c0fc85bb00aa258414788b30bf60a8c42b88f5062e04ac30887a30f5e26e44dd86750d9a348c4a280cb008e0e0407380e3075a00ec04b88cd12120b8c161816b003a0352007c0810ab6158c00288e100aa258414788b3001e2334013809881030014470828f1166003c047402780aa258400288e1051e22cc2fd86110f5e1b3433a87a30546215c30f88f51006009c04082310121026613580a9128902460d682890149020602a8961000a238414788b30bf61e8c17f87a5137e1ebc36686f70546215c135861f11ea200c39681070102168c08f879b086a10f40f5863481030014470828f116601544b085fb07d20202013c9b905fa0bfc13585530a3a047c1188ccd02da05d406180911ba9003e02a8961000a238414788b30546215c00480bb0e4e1e944df800f0ab6158c3d782d311ea200c013820b049a0c5c0958dc70a3a02bc36686751996333404c8322804f023405f805512c20014470828f11660a8c42b800901761c9c3d289bf0f5e1b34007855b0ac60b4c47a8803029a0c5c111872d19962ddc6e384490b9a12fc04c83d3004e242205fc05512c20014470828f11660a8c42b800901761c9c3d786cd0f461f0c3a3800f0ab6158c2aa861905a602fc046c00511c20a3c45982a310ae002404680ba817f01544b0800511c20a3c45985fb08fe19342c582a310ae200c05f82230e5a332c4a280cb06cd02fe18b849d0bc102ee02a896100eb03a4038c58b01aa024a007c0551bfa2582004c0bb000a2384151885700aa258414788b30bf6257c23e87ad0ece003c6cf847f001203e2007c00511c201c418a814d000a23840fc805512c20a8c42b828f1166003c0eb88cd000202fa007c00511c207e414788b30c56003a038c00511c207e4151885700aa258414788b312be0c5c059807500e102fe05c80e88177257c00288e10546215c119805512c20a3c45985fb08fa1eac3a98b7f0b92162c05d80e8801f) (ReplayFast.packedGroup 6 0xf4c2aa81110bbe193423f84c1029601cc03483aa8023001c008801f0022005c00340118006000444a88f51006215c01a801511c20044012883301ca263c01387a50e4e2582008c80311ea000444a800310ae00d400a88e1004a20cc013801112c1009e14d8006804b200c47a8001112a000c42b8035002a238400ec299000d00560b182750041001e4598001112a001c4b080251166000c74882af0029001e00a8007000622cc000889500260ad402080fb1065005600380310005001e00388b30002225400a801d004b1a5c419401d9166001c00182af1d21005600180091d21001e00188b31d2200144b18001112a23d44018857000e00544b08bc3008624dc4af838b07a6006c00c84c51766029c419401b87a611242348bc90112299200ac0031d2200144b186190002225447a88030026257c16680a1056624dc376801d1065001e0008857000622cc748830b000a258c44a88f5100624240038961008600544af8833144a0c0412988cc800f215c4848001000622cc748800512c6225447a88030026257c05082b30d3a20cc053803b16ca2512001c003000e006c00fc29711c1006e0018007002f000444a800b801a0a7441940039166000444a800b12c2000c33688e1000e000444a80a7001f0abc4194003800222540068833001625840038003001e005c086815500ad005e47a8001112a200c00589610006005c0e784d6802f014c01e400f804e257a001c001112a0034419800f126e106400380170036012c022800300661a1200dc0171212002c4b080e90b16024c0318944802f000444a800d1066003c49b841900162584002896304c6001c0d4816311ea200c4af80ab0a5a28b44cc86ef0c1a269c4d48ef7012e027c05880450cb2056414580c101e203a405c8072801f000444a800b12c200145e189628017001c00582b111c1002e0008895001a0ad44194007800222540b18857002e001c005896100ce006c14c800f1065006e47a8001112a00144b1885700162584401804312be005c0038067053220cc3518937002210541e980f9004a006c051809d029a0df423781048023000444a80a711ea00144b188030086257c0b1890917de1ebc4f3867506762c1409582528017001c14d8016800f005c42b800512c6000444a88f5100622cc0058961178624dc00384150086257c03883d3004a007c1e982c10022000c264402587161784001824f048200b425d40079166215c0008895001625841318909002a20cc0128006802b058c0e9898f0f4a2fba003c8b310ae00144b18001112a002c4b08bc3126e106400b830b144a23d4401804312be01c41c5802f08d22f74003837d06260662005c01312be000444a88b310ae00144b188f5100602843c7800b171e2dfc11989990f7603a4015858b126e172428085248017215c00088950026257c40188f5000a258c05086ed1166005c15988330016005449b801d885a0f0c0ce401580022254002896303a61b9c4e38014801700144b1801312be000444a88b3002e0acc41981d313321eec6d38dc711ea3b142a887830a7e215c40180a10f1e242401a8085126e14941ae800b119a0bf417f8491069e01e429e400b85aa03a400e800a802f215c0008895000a258c47a880311c2005c01b89610086257c0268b93008e08bc0b1860d14ee1ebc3d289e7137e3aec0818dfa809b200c47a8001112a00144b1803712c2010c4af800d1066058c027804d0c1a02b41248069018a0182026c03712c2013c40188f50002225400289630086257c00688330f4a013408b893702aa0f4c21180e901f2028c04e80c500363bac643404f900623d40008895000a258c021895f02c6242476a860d0f5e1e943d689e7137e1c8c6cb85171b8e01344a2806d066e01ea026c001112a024c028404387c202843d2401791c2215c0008895000a258c47a88031166010c4af801312c2005c023c0e100ad005e0b1860d16422ecc3d7801702de027c17a82f30cc2013a021c23b015602844cc87051b2e0bcc0644041800a034c4b14031800222544598263000a258c42b8b93171e04944c7895f0f4a004c4b0805b0dc62f0c3938449003224da017c4bd09e6006c0214027800a258c47a880300fa03ba005c0f9062e03140594005800a238400080270062002c315802f112a0034419804112be011c459814101d2024c09483ca808f00c4005800511c20004013889511ea200c02382270099014e5d98b2105ea027c0588052809b058c3078a9d0f5e279c17a81491351011e013800511c200040188141112a058c52d40418062002c00288e100022254013860902c6050404580ee806300c44598961000a238401bc001112a0034150883280632584000889504c6001447080270026257c0058237000222540068833106a1c144c782b513a6215a013c00511c2000444a800d1066010442b805f0082215c00288e1000200dc005803112be08dc44a800d106623d4401803d0a023bb42818423008a066401389370cd607941428eeb07320da2013c001112a3d344c787a5004d00f60b18a77176600f45904041800a23840008037001600c44af82370c5600bc44a816311ea200c23e8bf7020203a43d787ab14ee162c4f38753027a10fc6cb8736806f000444a862b000a2384017800d1066258415088b304c6020c280800b056a)) (q (ReplayFast.packedGroup 4 0x444a816311ea200c470814100162584653802915121e8c3d787a50f5a0c2454e8b75158603f452d874713ce26fc3b385ed0c3602c41c2807f0b8a00fc106836f0045002e000889511c2003441982b5000f00144b18003000e002c0374007800e00144b180030002225400589611c0220cc01c88f500022254002896310ae002c4b08803008601d44af400b800e0a6c009895f000e215c00289630006000444a88f5100622cc050869d056620cc0538d491289001e47a8001112a058c00289630006215c47088030236257c0098961000e0d0c0a0845f005237cc1848b7501fa186c1c285e8800f200c47a8001112a00144b180030236257c00989610282117c0b18909006a05fc1848049158603f430d83b9025d000e0038003052e000c0038001112a002c4704003800600144b18001112a23d44018857002a005c4b0804312be007441988ff126e00440728999131e1eec3d28bc90e4e112400c40118022000444a800512c6000c42b801712c2007441988ff126e105447a88030086257c1e980150c32058c1c5801b0976006423f87271bfa02f43d184550bbe367200ec857003a005200bc027002b0044002896300061864000889502c623d440188e100d6003401080770b56005420a883300861f043e6850117ee2b145e48ebd1b8e) (ReplayFast.packedGroup 1 0x19400580070012002c000800512c6225400380031c02003a005c007035200144b1800308be))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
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
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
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
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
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
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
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
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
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
  intro h14 h28 h30 h31 h44 h50 h58 h64 h66 h73 h92 h107 h113 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u95 := (R u31 Z1553 31)
  have u37 := Z1871
  have u101 := Z1872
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
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3926,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1123,(R (R Z2167 u105 105) u122 122),(R u57 Z3012 57)⟩,⟨⟨(R u71 Z363 71),Z4017,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u92 Z1328 92),Z2383,Z3373⟩,⟨⟨(R (R (R Z647 u69 69) u73 73) u78 78),Z4103,(R (R (R Z647 u69 69) u73 73) u78 78),(R (R (R Z647 u69 69) u73 73) u78 78)⟩,(R u31 Z1566 31),Z2647,Z3613⟩,⟨Z895,(R u37 Z1906 37),Z2798,Z3816⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3943,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1177 u95 95),Z2266,(R u57 Z3116 57)⟩,⟨⟨(R u14 Z447 14),Z4034,(R u14 Z447 14),(R u14 Z447 14)⟩,(R u92 Z1430 92),Z2437,Z3436⟩,⟨⟨(R u71 Z733 71),Z4122,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1723,Z2680,Z3656⟩,⟨Z952,(R u101 Z1939 101),Z2830,Z3854⟩⟩,⟨⟨⟨Z185,Z3981,Z185,Z185⟩,Z1203,(R u101 Z2304 101),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z493,Z4051,Z493,Z493⟩,(R u31 Z1459 31),Z2479,Z3501⟩,⟨⟨(R u14 Z774 14),Z4139,(R u14 Z774 14),(R u14 Z774 14)⟩,(R (R Z1817 u97 97) u107 107),Z2700,Z3712⟩,⟨(R u92 Z1001 92),Z2029,Z2869,Z3879⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3998,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1234,Z2346,Z3322⟩,⟨⟨(R Z568 u44 44),(R Z4073 u50 50),(R Z568 u44 44),(R Z568 u44 44)⟩,Z1539,(R u113 Z2573 113),Z3564⟩,⟨⟨(R u65 Z843 65),(R Z4155 u50 50),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1866,Z2769,Z3759⟩,⟨(R Z1072 u69 69),(R u57 Z2070 57),(R Z2909 u128 128),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3930,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1128,Z2188,Z3052⟩,⟨⟨(R u71 Z367 71),Z4022,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u31 Z1358 31),Z2394,Z3385⟩,⟨⟨(R (R u14 Z675 14) u30 30),(R Z4108 u50 50),(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,(R u31 Z1579 31),Z2655,Z3617⟩,⟨Z905,(R u37 Z1910 37),Z2804,Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3948,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1187,(R Z2270 u107 107),(R u57 Z3124 57)⟩,⟨⟨(R u14 Z453 14),Z4039,(R u14 Z453 14),(R u14 Z453 14)⟩,(R u92 Z1434 92),(R Z2457 u44 44),Z3445⟩,⟨⟨(R u71 Z749 71),Z4127,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1750,Z2684,Z3663⟩,⟨Z970,(R u37 (R u7 Z1971 7) 37),Z2837,Z3861⟩⟩,⟨⟨⟨Z247,Z3985,Z247,Z247⟩,Z1212,Z2329,(R u31 Z3230 31)⟩,⟨⟨Z500,(R Z4057 u107 107),Z500,Z500⟩,(R (R (R Z1495 u89 89) u95 95) u125 125),(R Z2485 u128 128),Z3510⟩,⟨⟨Z778,(R Z4143 u107 107),Z778,Z778⟩,Z1825,(R u101 Z2729 101),Z3718⟩,⟨Z1023,Z2034,(R Z2881 u64 64),Z3883⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4003,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u57 Z1245 57),Z2356,Z3327⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4077,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R Z1552 u78 78),Z2601,Z3570⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4159,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,Z1870,Z2781,Z3763⟩,⟨Z1080,(R u57 Z2083 57),(R u57 Z2921 57),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3934,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u31 (R u7 Z1143 7) 31),(R Z2194 u44 44),(R (R (R Z3076 u28 28) u44 44) u58 58)⟩,⟨⟨(R u1 Z396 1),(R Z4026 u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,(R u92 Z1422 92),Z2408,Z3401⟩,⟨⟨Z705,Z4112,Z705,Z705⟩,(R u92 Z1643 92),Z2665,Z3632⟩,⟨Z919,(R u37 Z1914 37),Z2810,Z3828⟩⟩,⟨⟨⟨Z156,Z3953,Z156,Z156⟩,Z1194,Z2276,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R u14 Z457 14),Z4043,(R u14 Z457 14),(R u14 Z457 14)⟩,(R u92 Z1438 92),(R (R Z2461 u44 44) u64 64),Z3454⟩,⟨⟨(R u14 Z762 14),Z4131,(R u14 Z762 14),(R u14 Z762 14)⟩,(R (R Z1761 u66 66) u97 97),Z2688,Z3670⟩,⟨Z983,(R u101 (R u71 Z1997 71) 101),Z2847,Z3866⟩⟩,⟨⟨⟨(R u14 Z267 14),Z3990,(R u14 Z267 14),(R u14 Z267 14)⟩,Z1222,Z2335,(R (R (R (R Z3259 u95 95) u123 123) u125 125) u128 128)⟩,⟨⟨Z514,Z4063,Z514,Z514⟩,(R (R (R Z1499 u89 89) u95 95) u125 125),(R u121 (R u113 Z2519 113) 121),Z3524⟩,⟨⟨Z803,(R Z4147 u50 50),Z803,Z803⟩,(R Z1839 u44 44),(R u101 Z2742 101),Z3724⟩,⟨(R Z1046 u5 5),Z2051,Z2886,Z3896⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z4009 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u57 Z1253 57),Z2367,Z3335⟩,⟨⟨Z594,(R Z4087 u107 107),Z594,Z594⟩,(R u31 Z1557 31),(R Z2615 u49 49),Z3577⟩,⟨⟨Z869,Z4163,Z869,Z869⟩,(R u37 Z1882 37),Z2790,Z3787⟩,⟨Z1092,(R (R Z2140 u44 44) u58 58),(R u57 Z2928 57),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3938,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u71 Z1165 71),Z2262,(R u57 Z3106 57)⟩,⟨⟨(R u14 Z441 14),Z4030,(R u14 Z441 14),(R u14 Z441 14)⟩,(R u92 Z1426 92),Z2424,Z3427⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R Z4116 u107 107),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,(R u37 (R u1 Z1666 1) 37),Z2675,Z3644⟩,⟨Z932,(R u101 Z1934 101),Z2817,Z3832⟩⟩,⟨⟨⟨Z160,Z3957,Z160,Z160⟩,Z1199,(R u37 Z2290 37),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z464,Z4047,Z464,Z464⟩,(R u92 Z1443 92),Z2466,Z3483⟩,⟨⟨(R u14 Z770 14),Z4135,(R u14 Z770 14),(R u14 Z770 14)⟩,Z1787,Z2693,Z3696⟩,⟨(R Z992 u28 28),Z2022,Z2858,Z3875⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3994,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1227,(R u14 Z2342 14),Z3317⟩,⟨⟨(R (R Z541 u73 73) u107 107),Z4069,(R (R Z541 u73 73) u107 107),(R (R Z541 u73 73) u107 107)⟩,Z1531,(R u121 (R u113 Z2532 113) 121),Z3546⟩,⟨⟨(R u1 Z814 1),Z4151,(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z1844 u44 44),Z2757,Z3754⟩,⟨Z1054,Z2057,Z2895,Z3902⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4013,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1312 u28 28) u58 58),(R Z2378 u78 78),Z3352⟩,⟨⟨(R u14 Z609 14),Z4095,(R u14 Z609 14),(R u14 Z609 14)⟩,(R u31 Z1562 31),(R Z2620 u49 49),Z3608⟩,⟨⟨Z881,Z4167,Z881,Z881⟩,(R u101 Z1892 101),Z2794,Z3801⟩,⟨(R Z1102 u30 30),Z2154,(R u57 Z3002 57),Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3927 u50 50),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1124,(R (R Z2168 u105 105) u122 122),(R u57 Z3013 57)⟩,⟨⟨(R u71 Z364 71),Z4018,(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R Z1339 u89 89) u122 122),Z2385,Z3380⟩,⟨⟨(R u14 Z665 14),Z4105,(R u14 Z665 14),(R u14 Z665 14)⟩,(R u31 Z1571 31),Z2652,Z3614⟩,⟨Z899,(R u37 Z1907 37),Z2799,Z3820⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3944,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1182,Z2267,(R u57 Z3117 57)⟩,⟨⟨Z450,Z4035,Z450,Z450⟩,(R u92 Z1431 92),Z2439,Z3437⟩,⟨⟨(R u71 Z740 71),Z4124,(R u71 Z740 71),(R u71 Z740 71)⟩,(R Z1735 u50 50),Z2681,Z3658⟩,⟨Z958,(R u101 Z1941 101),Z2832,Z3858⟩⟩,⟨⟨⟨Z186,Z3982,Z186,Z186⟩,Z1205,(R u101 Z2311 101),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z496,Z4054,Z496,Z496⟩,(R u31 Z1461 31),(R Z2482 u128 128),Z3505⟩,⟨⟨Z775,(R Z4140 u107 107),Z775,Z775⟩,Z1818,(R u37 Z2703 37),Z3713⟩,⟨(R u92 Z1005 92),Z2030,Z2872,Z3880⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3999,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u57 Z1239 57),(R u14 Z2347 14),Z3323⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4074,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,Z1541,Z2579,Z3566⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4156 u50 50),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,Z1867,Z2773,Z3760⟩,⟨(R Z1075 u69 69),(R u57 Z2074 57),(R Z2910 u128 128),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3931,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1129,Z2190,(R (R (R Z3073 u44 44) u58 58) u64 64)⟩,⟨⟨(R u71 Z369 71),Z4023,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1365 u28 28),Z2401,Z3386⟩,⟨⟨(R (R u14 Z676 14) u30 30),Z4109,(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,Z1606,Z2656,Z3618⟩,⟨Z908,(R u37 Z1911 37),Z2806,Z3825⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3949,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1189,(R Z2271 u107 107),Z3158⟩,⟨⟨Z454,Z4040,Z454,Z454⟩,(R u92 Z1435 92),(R (R Z2458 u44 44) u64 64),Z3446⟩,⟨⟨Z758,Z4128,Z758,Z758⟩,Z1752,Z2685,Z3665⟩,⟨Z973,(R u37 (R u7 Z1973 7) 37),Z2839,Z3862⟩⟩,⟨⟨⟨(R u14 Z261 14),Z3987,(R u14 Z261 14),(R u14 Z261 14)⟩,Z1215,Z2330,(R u31 Z3231 31)⟩,⟨⟨Z503,Z4058,Z503,Z503⟩,(R (R (R Z1496 u89 89) u95 95) u125 125),(R Z2486 u128 128),Z3512⟩,⟨⟨Z791,(R Z4144 u107 107),Z791,Z791⟩,Z1830,(R u113 (R u101 Z2732 101) 113),Z3719⟩,⟨Z1027,Z2035,(R Z2883 u64 64),Z3885⟩⟩,⟨⟨⟨Z334,Z4005,Z334,Z334⟩,(R u57 Z1248 57),Z2358,Z3328⟩,⟨⟨(R u92 Z575 92),Z4078,(R u92 Z575 92),(R u92 Z575 92)⟩,(R u31 Z1554 31),Z2604,Z3572⟩,⟨⟨Z864,Z4160,Z864,Z864⟩,(R u37 Z1874 37),Z2783,Z3764⟩,⟨Z1083,Z2117,(R u57 Z2922 57),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3935,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u31 (R u7 Z1146 7) 31),(R Z2195 u44 44),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u1 Z398 1),Z4027,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u92 Z1423 92),Z2411,Z3413⟩,⟨⟨(R u7 Z710 7),Z4113,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u92 Z1644 92),Z2666,Z3633⟩,⟨Z922,(R u37 Z1915 37),Z2811,Z3829⟩⟩,⟨⟨⟨Z157,(R Z3954 u50 50),Z157,Z157⟩,Z1195,(R u37 Z2278 37),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R u14 Z458 14),(R Z4044 u50 50),(R u14 Z458 14),(R u14 Z458 14)⟩,(R u92 Z1439 92),Z2462,Z3456⟩,⟨⟨Z764,(R Z4132 u107 107),Z764,Z764⟩,(R (R Z1763 u66 66) u97 97),Z2690,Z3689⟩,⟨Z986,(R u101 (R u71 Z1999 71) 101),Z2850,Z3868⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z3991 u107 107),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1223,(R u14 Z2336 14),(R (R (R (R Z3260 u95 95) u123 123) u125 125) u128 128)⟩,⟨⟨Z515,Z4064,Z515,Z515⟩,Z1527,(R u121 (R u113 Z2523 113) 121),Z3531⟩,⟨⟨Z804,Z4148,Z804,Z804⟩,(R Z1840 u44 44),(R u113 (R u101 Z2745 101) 113),Z3737⟩,⟨(R Z1047 u5 5),Z2054,Z2889,Z3899⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4010,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1288,Z2369,Z3337⟩,⟨⟨Z599,Z4089,Z599,Z599⟩,(R u31 Z1558 31),(R Z2616 u49 49),Z3578⟩,⟨⟨Z875,Z4164,Z875,Z875⟩,(R u37 Z1883 37),Z2791,Z3789⟩,⟨(R Z1098 u30 30),(R (R Z2141 u44 44) u58 58),(R (R u57 (R Z2929 u49 49) 57) u58 58),Z3919⟩⟩⟩,⟨⟨⟨⟨Z88,Z3940,Z88,Z88⟩,(R u71 Z1167 71),Z2263,(R u57 Z3110 57)⟩,⟨⟨Z443,Z4031,Z443,Z443⟩,(R u92 Z1427 92),(R Z2430 u107 107),Z3432⟩,⟨⟨(R u31 (R u7 Z722 7) 31),Z4118,(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,(R u37 (R u1 Z1672 1) 37),Z2677,Z3645⟩,⟨Z938,(R u101 Z1936 101),Z2819,Z3833⟩⟩,⟨⟨⟨Z161,Z3958,Z161,Z161⟩,Z1200,(R u37 Z2291 37),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z482,Z4048,Z482,Z482⟩,(R u92 Z1445 92),Z2470,Z3488⟩,⟨⟨(R u14 Z771 14),Z4136,(R u14 Z771 14),(R u14 Z771 14)⟩,Z1788,Z2696,Z3707⟩,⟨(R Z994 u28 28),Z2025,Z2859,Z3876⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3995,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1228,Z2343,Z3318⟩,⟨⟨Z546,Z4070,Z546,Z546⟩,Z1533,(R u113 (R Z2537 u97 97) 113),Z3547⟩,⟨⟨(R u1 Z817 1),Z4152,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1855,Z2762,Z3756⟩,⟨Z1058,Z2059,(R Z2906 u128 128),Z3903⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4014,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z1313 u30 30) u58 58),(R Z2380 u78 78),Z3353⟩,⟨⟨(R Z625 u5 5),Z4097,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u31 Z1563 31),(R u113 Z2621 113),Z3609⟩,⟨(R Z887 u50 50),(R u101 Z1901 101),Z2795,Z3803⟩,⟨Z1104,(R (R Z2164 u105 105) u122 122),(R u57 Z3003 57),(R Z3923 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z3928 u50 50),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1125,(R Z2169 u122 122),(R u57 Z3014 57)⟩,⟨⟨(R u71 Z365 71),Z4019,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1341,Z2388,Z3382⟩,⟨⟨(R u14 Z667 14),(R Z4106 u107 107),(R u14 Z667 14),(R u14 Z667 14)⟩,(R u31 Z1572 31),Z2653,Z3615⟩,⟨Z901,(R u37 Z1908 37),Z2800,Z3821⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3945,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1183,Z2268,(R u57 Z3118 57)⟩,⟨⟨(R u14 Z451 14),Z4036,(R u14 Z451 14),(R u14 Z451 14)⟩,(R u92 Z1432 92),Z2450,Z3439⟩,⟨⟨(R u71 Z742 71),Z4125,(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z1737 u50 50),Z2682,Z3660⟩,⟨Z961,Z1957,Z2833,Z3859⟩⟩,⟨⟨⟨Z187,Z3983,Z187,Z187⟩,Z1206,(R u101 Z2317 101),Z3211⟩,⟨⟨Z497,Z4055,Z497,Z497⟩,(R u31 Z1463 31),Z2483,Z3508⟩,⟨⟨Z776,(R (R Z4141 u50 50) u107 107),Z776,Z776⟩,Z1819,(R u37 Z2716 37),Z3715⟩,⟨(R u92 Z1013 92),Z2031,Z2875,Z3881⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4000,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u57 Z1242 57),(R u14 Z2348 14),Z3324⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4075,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,Z1544,(R Z2593 u122 122),Z3568⟩,⟨⟨(R u65 Z849 65),(R Z4157 u50 50),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1868,(R Z2776 u50 50),Z3761⟩,⟨Z1076,(R u57 Z2076 57),(R Z2911 u128 128),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3932,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u31 (R u7 Z1137 7) 31),(R Z2191 u44 44),(R (R (R Z3074 u28 28) u58 58) u64 64)⟩,⟨⟨(R u1 Z389 1),Z4024,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R (R Z1393 u89 89) u95 95) u123 123),Z2404,Z3388⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z4110,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,(R u31 Z1614 31),Z2657,Z3619⟩,⟨(R Z911 u66 66),(R u37 Z1912 37),Z2807,Z3826⟩⟩,⟨⟨⟨Z141,Z3951,Z141,Z141⟩,Z1191,(R Z2272 u107 107),Z3166⟩,⟨⟨Z455,Z4041,Z455,Z455⟩,(R u92 Z1436 92),(R Z2459 u64 64),Z3451⟩,⟨⟨(R u14 Z759 14),Z4129,(R u14 Z759 14),(R u14 Z759 14)⟩,Z1755,Z2686,Z3666⟩,⟨Z976,(R u37 (R u7 Z1974 7) 37),Z2841,Z3863⟩⟩,⟨⟨⟨(R u14 Z262 14),Z3988,(R u14 Z262 14),(R u14 Z262 14)⟩,Z1217,Z2332,(R Z3232 u64 64)⟩,⟨⟨Z509,(R Z4059 u50 50),Z509,Z509⟩,(R (R Z1497 u95 95) u125 125),(R Z2487 u128 128),Z3515⟩,⟨⟨Z794,(R Z4145 u107 107),Z794,Z794⟩,Z1831,(R u101 Z2736 101),Z3721⟩,⟨Z1028,Z2048,(R Z2884 u64 64),Z3886⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4006,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u57 Z1250 57),Z2361,Z3331⟩,⟨⟨(R u92 Z584 92),Z4079,(R u92 Z584 92),(R u92 Z584 92)⟩,(R u31 Z1555 31),Z2613,Z3574⟩,⟨⟨Z865,Z4161,Z865,Z865⟩,(R u37 Z1875 37),Z2784,Z3784⟩,⟨Z1088,Z2135,(R u57 Z2924 57),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3936,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u7 Z1148 7),Z2260,(R u92 Z3098 92)⟩,⟨⟨Z410,(R Z4028 u50 50),Z410,Z410⟩,(R u92 Z1424 92),Z2412,Z3424⟩,⟨⟨(R u31 (R u7 Z713 7) 31),Z4114,(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,(R u92 Z1649 92),Z2667,Z3635⟩,⟨Z924,(R u101 Z1932 101),Z2813,Z3830⟩⟩,⟨⟨⟨Z158,Z3955,Z158,Z158⟩,Z1196,(R u37 Z2281 37),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R u14 Z459 14),Z4045,(R u14 Z459 14),(R u14 Z459 14)⟩,(R u92 Z1440 92),Z2463,Z3458⟩,⟨⟨Z768,Z4133,Z768,Z768⟩,Z1765,Z2691,Z3690⟩,⟨Z989,(R u101 (R u71 Z2000 71) 101),Z2855,Z3873⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u78 78),Z3992,(R (R (R Z294 u66 66) u69 69) u78 78),(R (R (R Z294 u66 66) u69 69) u78 78)⟩,Z1224,(R u14 Z2339 14),(R (R (R Z3262 u95 95) u123 123) u128 128)⟩,⟨⟨Z519,Z4067,Z519,Z519⟩,Z1528,(R u121 (R u113 Z2525 113) 121),Z3534⟩,⟨⟨(R Z808 u78 78),Z4149,(R Z808 u78 78),(R Z808 u78 78)⟩,(R Z1842 u44 44),Z2753,Z3750⟩,⟨(R Z1049 u5 5),Z2055,Z2891,Z3900⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z4011 u50 50),(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2372,Z3339⟩,⟨⟨(R u14 Z602 14),(R Z4091 u50 50),(R u14 Z602 14),(R u14 Z602 14)⟩,(R u31 Z1559 31),(R Z2618 u49 49),Z3579⟩,⟨⟨Z876,Z4165,Z876,Z876⟩,(R u37 (R Z1888 u5 5) 37),Z2792,Z3791⟩,⟨(R Z1100 u30 30),(R Z2142 u58 58),(R u57 Z3000 57),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3941,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1171 71),Z2264,(R u57 Z3111 57)⟩,⟨⟨Z444,Z4032,Z444,Z444⟩,(R u92 Z1428 92),(R Z2434 u107 107),Z3433⟩,⟨⟨(R u7 Z723 7),(R Z4120 u50 50),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u37 (R u1 Z1677 1) 37),Z2678,Z3652⟩,⟨Z940,(R u101 Z1937 101),Z2824,Z3835⟩⟩,⟨⟨⟨Z163,Z3959,Z163,Z163⟩,Z1201,(R u37 Z2294 37),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨(R (R (R Z487 u66 66) u73 73) u78 78),Z4049,(R (R (R Z487 u66 66) u73 73) u78 78),(R (R (R Z487 u66 66) u73 73) u78 78)⟩,(R u92 Z1446 92),Z2472,Z3495⟩,⟨⟨(R u14 Z772 14),Z4137,(R u14 Z772 14),(R u14 Z772 14)⟩,(R (R Z1813 u97 97) u107 107),Z2697,Z3708⟩,⟨(R Z995 u28 28),Z2026,Z2862,Z3877⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3996,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1229,(R u14 Z2344 14),Z3319⟩,⟨⟨Z551,(R Z4071 u107 107),Z551,Z551⟩,Z1535,(R u113 Z2568 113),Z3551⟩,⟨⟨(R u1 Z823 1),(R Z4153 u50 50),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1856,Z2767,Z3757⟩,⟨Z1060,Z2061,(R Z2907 u128 128),Z3904⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4015,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2381 u78 78),Z3359⟩,⟨⟨Z641,Z4099,Z641,Z641⟩,(R u31 Z1564 31),(R u113 Z2633 113),Z3610⟩,⟨(R Z889 u50 50),(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2796,Z3805⟩,⟨Z1109,(R Z2165 u105 105),(R u57 Z3010 57),(R Z3924 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z3929,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,Z1127,Z2185,(R u57 Z3015 57)⟩,⟨⟨(R u71 Z366 71),Z4020,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u31 Z1353 31),Z2389,Z3384⟩,⟨⟨(R (R u14 Z673 14) u30 30),Z4107,(R (R u14 Z673 14) u30 30),(R (R u14 Z673 14) u30 30)⟩,(R u31 Z1577 31),Z2654,Z3616⟩,⟨Z903,(R u37 Z1909 37),Z2802,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3946,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1184,Z2269,(R u57 Z3123 57)⟩,⟨⟨(R u14 Z452 14),Z4038,(R u14 Z452 14),(R u14 Z452 14)⟩,(R u92 Z1433 92),(R (R Z2456 u44 44) u64 64),Z3443⟩,⟨⟨(R u71 Z746 71),Z4126,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1749,Z2683,Z3661⟩,⟨Z966,(R u37 (R u7 Z1962 7) 37),Z2834,Z3860⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3984,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1210,(R (R Z2325 u105 105) u125 125),(R u31 Z3226 31)⟩,⟨⟨Z499,Z4056,Z499,Z499⟩,(R Z1472 u30 30),(R Z2484 u128 128),Z3509⟩,⟨⟨Z777,(R Z4142 u107 107),Z777,Z777⟩,Z1822,(R Z2722 u49 49),Z3716⟩,⟨Z1019,Z2033,Z2878,Z3882⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4001,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u57 Z1244 57),(R u14 Z2349 14),Z3325⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4076,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R Z1547 u78 78),Z2594,Z3569⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4158,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,Z1869,Z2780,Z3762⟩,⟨Z1079,(R u57 Z2080 57),(R u57 Z2919 57),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3933,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u7 Z1139 7),(R Z2193 u44 44),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u1 Z395 1),Z4025,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u92 Z1421 92),Z2406,Z3390⟩,⟨⟨(R (R u14 Z678 14) u30 30),Z4111,(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2664,Z3620⟩,⟨Z917,(R u37 Z1913 37),Z2808,Z3827⟩⟩,⟨⟨⟨Z155,(R Z3952 u107 107),Z155,Z155⟩,Z1193,(R Z2274 u107 107),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z456,(R Z4042 u107 107),Z456,Z456⟩,(R u92 Z1437 92),(R (R Z2460 u44 44) u64 64),Z3452⟩,⟨⟨(R u14 Z761 14),Z4130,(R u14 Z761 14),(R u14 Z761 14)⟩,(R (R Z1760 u66 66) u97 97),Z2687,Z3668⟩,⟨Z982,(R u101 (R u71 Z1988 71) 101),Z2843,Z3864⟩⟩,⟨⟨⟨(R u14 Z264 14),Z3989,(R u14 Z264 14),(R u14 Z264 14)⟩,Z1221,(R u14 Z2333 14),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z512,Z4061,Z512,Z512⟩,(R (R Z1498 u89 89) u125 125),(R u121 (R u113 Z2516 113) 121),Z3519⟩,⟨⟨Z802,(R Z4146 u107 107),Z802,Z802⟩,Z1834,(R u113 (R u101 Z2738 101) 113),Z3722⟩,⟨(R Z1044 u5 5),Z2049,(R Z2885 u64 64),Z3895⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4008,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u57 Z1251 57),Z2366,Z3333⟩,⟨⟨(R u92 Z588 92),Z4085,(R u92 Z588 92),(R u92 Z588 92)⟩,(R u31 Z1556 31),Z2614,Z3575⟩,⟨⟨Z866,Z4162,Z866,Z866⟩,(R u37 Z1876 37),Z2788,Z3786⟩,⟨Z1089,(R (R Z2138 u44 44) u58 58),(R u57 Z2925 57),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3937,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u31 (R u7 Z1149 7) 31),Z2261,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z440,Z4029,Z440,Z440⟩,(R u92 Z1425 92),Z2418,Z3425⟩,⟨⟨(R u7 Z716 7),Z4115,(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R Z1656 u95 95) u128 128),Z2674,Z3641⟩,⟨Z926,(R u101 Z1933 101),Z2815,Z3831⟩⟩,⟨⟨⟨Z159,Z3956,Z159,Z159⟩,Z1197,(R u37 Z2285 37),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z460,Z4046,Z460,Z460⟩,(R u92 Z1441 92),Z2465,Z3477⟩,⟨⟨(R u14 Z769 14),(R Z4134 u50 50),(R u14 Z769 14),(R u14 Z769 14)⟩,Z1773,Z2692,Z3691⟩,⟨(R Z991 u28 28),Z2011,Z2856,Z3874⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u78 78),(R Z3993 u50 50),(R (R (R Z295 u66 66) u69 69) u78 78),(R (R (R Z295 u66 66) u69 69) u78 78)⟩,Z1226,Z2341,(R (R (R Z3263 u95 95) u123 123) u125 125)⟩,⟨⟨Z525,Z4068,Z525,Z525⟩,Z1530,(R u121 (R u113 Z2529 113) 121),Z3545⟩,⟨⟨Z811,Z4150,Z811,Z811⟩,(R Z1843 u44 44),Z2755,Z3752⟩,⟨Z1051,Z2056,Z2892,Z3901⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4012,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z2377 u78 78),Z3351⟩,⟨⟨(R u14 Z605 14),Z4093,(R u14 Z605 14),(R u14 Z605 14)⟩,(R u31 Z1560 31),Z2619,Z3589⟩,⟨⟨Z878,Z4166,Z878,Z878⟩,(R u101 Z1891 101),Z2793,Z3792⟩,⟨(R Z1101 u30 30),(R (R Z2143 u44 44) u58 58),(R u57 Z3001 57),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3942,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1174 71),Z2265,(R u57 Z3112 57)⟩,⟨⟨(R u14 Z446 14),Z4033,(R u14 Z446 14),(R u14 Z446 14)⟩,(R u92 Z1429 92),Z2435,Z3434⟩,⟨⟨(R u31 (R u7 Z725 7) 31),(R Z4121 u50 50),(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,Z1712,Z2679,Z3654⟩,⟨Z948,(R u101 Z1938 101),Z2829,Z3841⟩⟩,⟨⟨⟨Z164,Z3980,Z164,Z164⟩,Z1202,Z2299,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R (R (R Z488 u66 66) u73 73) u78 78),Z4050,(R (R (R Z488 u66 66) u73 73) u78 78),(R (R (R Z488 u66 66) u73 73) u78 78)⟩,Z1447,Z2476,Z3496⟩,⟨⟨(R u14 Z773 14),Z4138,(R u14 Z773 14),(R u14 Z773 14)⟩,(R Z1814 u97 97),Z2699,Z3710⟩,⟨(R Z996 u28 28),Z2028,Z2863,Z3878⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3997,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1230,(R u14 Z2345 14),Z3321⟩,⟨⟨(R Z567 u28 28),Z4072,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1537,(R u113 Z2570 113),Z3563⟩,⟨⟨(R Z833 u49 49),(R Z4154 u50 50),(R Z833 u49 49),(R Z833 u49 49)⟩,Z1865,Z2768,Z3758⟩,⟨Z1067,(R u57 Z2067 57),Z2908,Z3905⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4016,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u92 Z1326 92),Z2382,Z3372⟩,⟨⟨(R (R (R Z646 u69 69) u73 73) u78 78),Z4101,(R (R (R Z646 u69 69) u73 73) u78 78),(R (R (R Z646 u69 69) u73 73) u78 78)⟩,(R u31 Z1565 31),(R Z2645 u123 123),Z3612⟩,⟨Z892,Z1905,Z2797,Z3809⟩,⟨Z1113,(R (R Z2166 u105 105) u122 122),(R u57 Z3011 57),Z3925⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
