import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s2376024 : Store4 := (node (node (node (node (node (lf 286739) (lf 483379) (lf 128108474179749) (lf 3539301)) (node (lf 1812127763) (lf 532543) (lf 1657385142991847472) (lf 125354795368476)) (node (lf 14966595743) (lf 5167947789) (lf 3195139) (lf 123158187999296)) (node (lf 2751782947) (lf 6376087635) (lf 3506485) (lf 2751782947))) (node (node (lf 78582687194285503361908741) (lf 1482917) (lf 136904835916005) (lf 3441021)) (node (lf 5704425477) (lf 2105537) (lf 1728691) (lf 15436415016)) (node (lf 87046201075363972919820304) (lf 5436448841) (lf 3178765) (lf 647240)) (node (lf 8560081976655523119240) (lf 68725987057693) (lf 3473729) (lf 8560081976655523119240))) (node (node (lf 4899020805) (lf 11584834533905444192282) (lf 59930565189677) (lf 11543830572)) (node (lf 2214780949) (lf 55531042086981) (lf 1007723) (lf 138550008840236)) (node (lf 1351717) (lf 1744981) (lf 3490073) (lf 2031695)) (node (lf 15906218149) (lf 53332689952801) (lf 3260747) (lf 15906218149))) (node (node (lf 1433745) (lf 16980123829) (lf 139104127393965) (lf 2031623)) (node (lf 10404369013426366930962) (lf 99135754491495030974873608) (lf 16980599021) (lf 13087752250)) (node (lf 88255274378863047984037892) (lf 1108007568621060246) (lf 3408169) (lf 16913318012)) (node (lf 26941055115281) (lf 15772459235) (lf 3293535) (lf 26941055115281)))) (node (node (node (lf 1335429) (lf 12550840499) (lf 1044961022799544484) (lf 3441009)) (node (lf 14161191059) (lf 516155) (lf 1007667) (lf 94569274638376)) (node (lf 2214846493) (lf 15906513101) (lf 3293443) (lf 138551351017536)) (node (lf 783718705347707014) (lf 1126021967331868826) (lf 3424567) (lf 783718705347707014))) (node (node (lf 13221798021) (lf 4228177943) (lf 1925227) (lf 3359103)) (node (lf 46732801122309) (lf 680003) (lf 2023655) (lf 102266124582956)) (node (lf 864779649745649808) (lf 5436416017) (lf 3260687) (lf 15301640264)) (node (lf 58827831877675) (lf 68725718491165) (lf 3211591) (lf 58827831877675))) (node (node (lf 4899282953) (lf 12953542837) (lf 8389501005) (lf 12483354682)) (node (lf 1261025489326342152) (lf 125908377247941) (lf 8255135803) (lf 13087703092)) (node (lf 29140078338083) (lf 12544182333624451366932) (lf 3277083) (lf 125358553464916)) (node (lf 7449485359) (lf 12986944728738332016672) (lf 3277139) (lf 7449485359))) (node (node (lf 927837191354318982) (lf 12148121757) (lf 909419) (lf 92369446043676)) (node (lf 10478164982626875818004) (lf 12175328519692063703106) (lf 210014909087806) (lf 116560715481146)) (node (lf 125906229436579) (lf 1777753) (lf 3522857) (lf 125906229436579)) (node (lf 35737416572945) (lf 15772442787) (lf 3408225) (lf 35737416572945)))) (node (node (node (lf 1335443) (lf 1482805) (lf 9076870068535266394278) (lf 3359091)) (node (lf 3556941843) (lf 516127) (lf 1666398938913718322) (lf 11274838056)) (node (lf 2214830097) (lf 647239) (lf 3449251) (lf 14228676692)) (node (lf 57727112241161) (lf 68725718605909) (lf 3359035) (lf 57727112241161))) (node (node (lf 581639) (lf 170428463366166) (lf 16040960235) (lf 3473791)) (node (lf 117110136348821) (lf 1728707) (lf 17249018073) (lf 11543314476)) (node (lf 2617548835) (lf 6107603027) (lf 3457297) (lf 14227767375)) (node (lf 102815948431523) (lf 6510338079) (lf 3408201) (lf 102815948431523))) (node (node (lf 24740957888517) (lf 12550840493) (lf 68726792429613) (lf 589831)) (node (lf 1261056276323008520) (lf 1026932878448541828) (lf 16846250171) (lf 116560312827956)) (node (lf 24741763391493) (lf 118761551708308) (lf 3178785) (lf 125359358771296)) (node (lf 16040452263) (lf 1153045214564909216) (lf 3424597) (lf 16040452263))) (node (node (lf 5435957257) (lf 864793395117523100) (lf 7449976913) (lf 105563585773596)) (node (lf 4228128799) (lf 1794243) (lf 141304224751841) (lf 16644522042)) (node (lf 125906229502117) (lf 6510288969) (lf 3391789) (lf 125906229502117)) (node (lf 91880723694654925561987088) (lf 57731139018789) (lf 3514795) (lf 91880723694654925561987088)))) (node (node (node (lf 1089541) (lf 1387137825643986964) (lf 7047258185) (lf 3219847)) (node (lf 1946329093) (lf 175926223028256) (lf 2023603) (lf 13892911144)) (node (lf 53330676293661) (lf 1695943) (lf 3522821) (lf 1884227)) (node (lf 10920940892388331929608) (lf 68725987057749) (lf 3350935) (lf 10920940892388331929608))) (node (node (lf 1630343) (lf 16711688361) (lf 1941613) (lf 10470088732)) (node (lf 188435) (lf 55530505183301) (lf 1024123) (lf 123156845821996)) (node (lf 11208532131) (lf 14698586323) (lf 3375385) (lf 15301640271)) (node (lf 1417261) (lf 15101321375) (lf 3539273) (lf 1417261))) (node (node (lf 253969) (lf 16980074669) (lf 139104127639725) (lf 14228185172)) (node (lf 50029725442067) (lf 57729796874309) (lf 208915598884972) (lf 16644472884)) (node (lf 55528088969221) (lf 14564352199) (lf 3227943) (lf 15436906596)) (node (lf 35737416622121) (lf 7181475939) (lf 3359067) (lf 35737416622121))) (node (node (lf 14026940553) (lf 35738356244511) (lf 7315529777) (lf 10469629980)) (node (lf 4228112407) (lf 5436448837) (lf 141304157438144) (lf 12885491776)) (node (lf 8412526037914533249156) (lf 136904298930389) (lf 3375413) (lf 8412526037914533249156)) (node (lf 434227) (lf 13134550210374361710628) (lf 3391845) (lf 434227))))) (node (node (node (node (lf 9518817198302440767492) (lf 417827) (lf 130307497435301) (lf 3285391)) (node (lf 82814444134824463330082835) (lf 4362592303) (lf 1657384043480219696) (lf 15436316700)) (node (lf 10671579287) (lf 7315628109) (lf 3227907) (lf 125357211287616)) (node (lf 3154452519) (lf 6376087579) (lf 3522869) (lf 3154452519))) (node (node (lf 13221601413) (lf 1482901) (lf 128108608659625) (lf 3473789)) (node (lf 5704687637) (lf 17248559265) (lf 1126035161941164210) (lf 16644374568)) (node (lf 123708011454623) (lf 6510223437) (lf 3162383) (lf 1695816)) (node (lf 1400875) (lf 68725718556749) (lf 3506497) (lf 1400875))) (node (node (lf 40134925950981) (lf 11585104751532957909034) (lf 8389501029) (lf 12080021511)) (node (lf 1543675913) (lf 46734412128261) (lf 1007707) (lf 102266661453876)) (node (lf 24741763391523) (lf 51132995510293) (lf 3522841) (lf 2031823)) (node (lf 8707655931444491223180) (lf 53332555735073) (lf 3293515) (lf 8707655931444491223180))) (node (node (lf 1302663) (lf 12953428125) (lf 1067481769849749676) (lf 2031751)) (node (lf 120407060603027) (lf 99135754527523827993837576) (lf 140754468946156) (lf 12482838586)) (node (lf 95119098552483) (lf 1108004269683425430) (lf 3424553) (lf 16913465468)) (node (lf 3288703017) (lf 15369789603) (lf 3318163) (lf 3288703017)))) (node (node (node (lf 1597573) (lf 12550824099) (lf 1062975421309026468) (lf 3457393)) (node (lf 10403111059) (lf 4228341807) (lf 811091) (lf 98967321215016)) (node (lf 4362346527) (lf 15906480325) (lf 3326211) (lf 589891)) (node (lf 1384489) (lf 53332555817045) (lf 3473719) (lf 1384489))) (node (node (lf 73735) (lf 170428463464486) (lf 7449976939) (lf 3383707)) (node (lf 117108525670547) (lf 811075) (lf 17249018103) (lf 105564659515436)) (node (lf 1008911880453079196) (lf 6510223377) (lf 3293455) (lf 1884232)) (node (lf 10994736874783114616866) (lf 105181121531399715726917660) (lf 3227975) (lf 10994736874783114616866))) (node (node (lf 79791760605864921497911300) (lf 12953542829) (lf 8389500973) (lf 12885426183)) (node (lf 1261056276323024916) (lf 117111747289221) (lf 16980599019) (lf 12080185396)) (node (lf 55528357404707) (lf 12544200348022960848916) (lf 3326235) (lf 15436775508)) (node (lf 3154468903) (lf 12986944727638820388896) (lf 3342675) (lf 3154468903))) (node (node (lf 5435957261) (lf 16980025517) (lf 909359) (lf 94568469331996)) (node (lf 10478164982626875768844) (lf 1679555) (lf 210014908956734) (lf 123157785346106)) (node (lf 125905692598437) (lf 53332287332425) (lf 3195179) (lf 125905692598437)) (node (lf 4362477609) (lf 1876069) (lf 3440993) (lf 4362477609)))) (node (node (node (lf 1597587) (lf 1387137825643986964) (lf 9076843046387410583718) (lf 3252619)) (node (lf 5704425491) (lf 1581121) (lf 2056439) (lf 13087604776)) (node (lf 4362346525) (lf 778319) (lf 3457285) (lf 15033172035)) (node (lf 10920688686960707141640) (lf 51133398294557) (lf 3391803) (lf 10920688686960707141640))) (node (node (lf 1122439) (lf 12953493673) (lf 15906726115) (lf 3506559)) (node (lf 117110136283269) (lf 1859779) (lf 16712016089) (lf 11543371820)) (node (lf 2885984291) (lf 5704933395) (lf 3490065) (lf 14228774996)) (node (lf 102816082649251) (lf 6376087583) (lf 3424585) (lf 102816082649251))) (node (node (lf 42333143932933) (lf 12550840477) (lf 59930162339885) (lf 1105992)) (node (lf 1269787) (lf 1630279) (lf 16846119099) (lf 123157382692916)) (node (lf 55528357437477) (lf 972894631594852500) (lf 3359011) (lf 15436873824)) (node (lf 8781505959783715651750) (lf 9445746397715736690848) (lf 3473749) (lf 8781505959783715651750))) (node (node (lf 5436088337) (lf 1135012671294636188) (lf 7449976881) (lf 10469531676)) (node (lf 6375612447) (lf 1925339) (lf 141304224751809) (lf 138550948364346)) (node (lf 125906229436549) (lf 15101272277) (lf 3440941) (lf 125906229436549)) (node (lf 106114751783085) (lf 59930162274341) (lf 3539297) (lf 106114751783085)))) (node (node (node (lf 2483101701) (lf 1387137825643986964) (lf 7047258153) (lf 3375485)) (node (lf 3557007381) (lf 1441187619047604256) (lf 2056419) (lf 116559507521576)) (node (lf 4362346513) (lf 1827023) (lf 3547567) (lf 2031683)) (node (lf 10920940892388331913224) (lf 53332555767837) (lf 3375425) (lf 10920940892388331913224))) (node (node (lf 22541129293829) (lf 12886376616) (lf 7315742821) (lf 11274616839)) (node (lf 253975) (lf 55531042054213) (lf 8389615723) (lf 125355869110316)) (node (lf 12013838499) (lf 14295916691) (lf 3408153) (lf 15302516836)) (node (lf 59926403915789) (lf 1843297) (lf 3162443) (lf 59926403915789))) (node (node (lf 9961593105864873607174) (lf 16980074653) (lf 139104127590605) (lf 15301640199)) (node (lf 50031738724379) (lf 44535120437257) (lf 208915598884956) (lf 138550545711156)) (node (lf 29140078338053) (lf 14967054535) (lf 3260711) (lf 16644866148)) (node (lf 3288719401) (lf 6778806307) (lf 3277149) (lf 3288719401))) (node (node (lf 11879587985) (lf 4362592315) (lf 1657385143260479568) (lf 13892812828)) (node (lf 6375596055) (lf 6241787981) (lf 141303889002688) (lf 12885549120)) (node (lf 8412526040113556504708) (lf 1794139) (lf 3391797) (lf 8412526040113556504708)) (node (lf 3959857203) (lf 13134568226422339960868) (lf 3424613) (lf 3959857203))))) (node (node (node (node (lf 1106053) (lf 417811) (lf 1062977070778040516) (lf 3375473)) (node (lf 10134659219) (lf 4228341807) (lf 1007715) (lf 16644276252)) (node (lf 14966579351) (lf 100344827939109294114897932) (lf 3252619) (lf 15436611648)) (node (lf 10846892702916925472774) (lf 8255135771) (lf 3359031) (lf 10846892702916925472774))) (node (node (lf 11074183301) (lf 12148056213) (lf 136904835915945) (lf 3506557)) (node (lf 29139004465157) (lf 565315) (lf 16712130791) (lf 138549740404776)) (node (lf 123708011454621) (lf 6510223433) (lf 3211535) (lf 14227767368)) (node (lf 32438747504683) (lf 51132995575837) (lf 3522881) (lf 32438747504683))) (node (node (lf 2751602697) (lf 11585104751532957909018) (lf 7315693645) (lf 12080701492)) (node (lf 2214780937) (lf 55530505150469) (lf 1007675) (lf 105565196386356)) (node (lf 29139809902627) (lf 12544200349672429731908) (lf 3195163) (lf 16912449615)) (node (lf 3288719399) (lf 12986944728738600517712) (lf 3342667) (lf 3288719399))) (node (node (lf 1433735) (lf 16980123821) (lf 1135037413930401964) (lf 16912449543)) (node (lf 120409073885339) (lf 99135754527527676485877768) (lf 7449862207) (lf 12482895930)) (node (lf 125905424130211) (lf 1108007568620961942) (lf 3457321) (lf 125905424130211)) (node (lf 4362477613) (lf 15772475619) (lf 3342687) (lf 4362477613)))) (node (node (node (lf 1204359) (lf 12550824083) (lf 1062977070777794724) (lf 3482023)) (node (lf 1220629) (lf 4228341791) (lf 811059) (lf 102265856147496)) (node (lf 6509830175) (lf 13758931085) (lf 3350935) (lf 1597512)) (node (lf 26940786663461) (lf 68725987057755) (lf 3506487) (lf 26940786663461))) (node (node (lf 188423) (lf 170428463464470) (lf 7315742763) (lf 3408255)) (node (lf 117110136283283) (lf 1614019) (lf 16712130793) (lf 11543273516)) (node (lf 1008911880453062800) (lf 114912791199888) (lf 3326223) (lf 2031688)) (node (lf 10994736881380318601250) (lf 1826911) (lf 3342663) (lf 10994736881380318601250))) (node (node (lf 79174032212100) (lf 12953542813) (lf 7315497005) (lf 12886007872)) (node (lf 1261056275651919880) (lf 125908377182341) (lf 16980599003) (lf 12080242740)) (node (lf 55528894275619) (lf 12544200349672429617172) (lf 3391773) (lf 16644735060)) (node (lf 7449468971) (lf 1153045214564909264) (lf 3375445) (lf 7449468971))) (node (node (lf 2214731785) (lf 16980025501) (lf 131407344681134) (lf 98966515908636)) (node (lf 10805813397) (lf 1794253) (lf 210014103650366) (lf 125356808634426)) (node (lf 125906229469349) (lf 6510288981) (lf 3244331) (lf 125906229469349)) (node (lf 3288670225) (lf 59930430971973) (lf 3473761) (lf 3288670225)))) (node (node (node (lf 1597603) (lf 169328347856932) (lf 9076870068535266164902) (lf 3449251)) (node (lf 29139004465171) (lf 1441187619047604256) (lf 2023651) (lf 11274879016)) (node (lf 6509830173) (lf 909391) (lf 3482023) (lf 15301640259)) (node (lf 10920940892388331929636) (lf 68725718605853) (lf 3440955) (lf 10920940892388331929636))) (node (node (lf 1237127) (lf 16711688373) (lf 16846266603) (lf 3539327)) (node (lf 810733704834072708) (lf 1613893) (lf 1153058410315186392) (lf 13892943916)) (node (lf 2886000675) (lf 12470404363979179180050) (lf 3358995) (lf 15033172047)) (node (lf 129205167022243) (lf 12913153249393756454942) (lf 3457353) (lf 129205167022243))) (node (node (lf 42334217805837) (lf 16980074677) (lf 139104127639781) (lf 1695879)) (node (lf 32437673631771) (lf 1468216364241534982) (lf 2072701) (lf 125356405981236)) (node (lf 29139809902597) (lf 117112082825364) (lf 3178789) (lf 16644833376)) (node (lf 1450033) (lf 1153045214162190496) (lf 3490133) (lf 1450033))) (node (node (lf 5436219409) (lf 1564735) (lf 7449944113) (lf 13087506460)) (node (lf 2080595991) (lf 1053962173398220994) (lf 141304224555201) (lf 12885450816)) (node (lf 6641602578041397330052) (lf 16711885013) (lf 3457325) (lf 6641602578041397330052)) (node (lf 106114751766673) (lf 13134568226422340206660) (lf 3342691) (lf 106114751766673)))) (node (node (node (lf 4630618117) (lf 169328347742228) (lf 57731139051561) (lf 3391869)) (node (lf 5704491029) (lf 175926222913568) (lf 2056403) (lf 123156577386536)) (node (lf 6509830161) (lf 1958095) (lf 3383707) (lf 2031811)) (node (lf 11342766245) (lf 68725987057741) (lf 3408193) (lf 11342766245))) (node (node (lf 40133315338245) (lf 16644473000) (lf 8389501035) (lf 11275395112)) (node (lf 2080563219) (lf 46734143692805) (lf 8389615707) (lf 15436447788)) (node (lf 12013854883) (lf 1794259) (lf 3424537) (lf 1884239)) (node (lf 11068532859376786292772) (lf 53332690051153) (lf 3195211) (lf 11068532859376786292772))) (node (node (lf 1187975) (lf 12953493677) (lf 139104127590573) (lf 15301927012)) (node (lf 50029859659795) (lf 99135754527527676485877828) (lf 1711436586065690716) (lf 105565599039546)) (node (lf 55528894341157) (lf 1108007568621060294) (lf 3309863) (lf 138553766936676)) (node (lf 4362477615) (lf 13060772240729089523746) (lf 3211615) (lf 4362477615))) (node (node (lf 1204243) (lf 4362592303) (lf 1657385143260479536) (lf 116558702215196)) (node (lf 6375858207) (lf 7315529805) (lf 3162371) (lf 13893107776)) (node (lf 8412526040113757855876) (lf 6376104027) (lf 3424565) (lf 8412526040113757855876)) (node (lf 3557187619) (lf 130307766132963) (lf 3457381) (lf 3557187619))))) (node (node (node (node (lf 1204357) (lf 3959840803) (lf 1062977070778040484) (lf 3408241)) (node (lf 12013707411) (lf 4228341791) (lf 1007699) (lf 138548935098396)) (node (lf 1318945) (lf 14027432133) (lf 3285391) (lf 16644571200)) (node (lf 127004935774371) (lf 104576584825608357357961242) (lf 3408183) (lf 127004935774371))) (node (node (lf 13221666949) (lf 12148056213) (lf 136904835899561) (lf 3539325)) (node (lf 46732801187861) (lf 581699) (lf 2040055) (lf 98967589650476)) (node (lf 123708011454609) (lf 53331750363153) (lf 3244303) (lf 15033172040)) (node (lf 32438613270563) (lf 68725718556701) (lf 3547567) (lf 32438613270563))) (node (node (lf 4899086345) (lf 94905178124557991190806554) (lf 7315693613) (lf 12482723847)) (node (lf 2214764553) (lf 55531042021381) (lf 8255266875) (lf 12080144436)) (node (lf 55528088969251) (lf 12544200349672429731860) (lf 3244315) (lf 123159530176596)) (node (lf 4228259887) (lf 12986944728738600517664) (lf 3539277) (lf 4228259887))) (node (node (lf 1695903) (lf 16980123805) (lf 1957999) (lf 16912539772)) (node (lf 1286173) (lf 99135754527527676485861384) (lf 210014909087838) (lf 13893058618)) (node (lf 125905692565667) (lf 1108007568218308758) (lf 3506473) (lf 125905692565667)) (node (lf 3288702993) (lf 15504007331) (lf 3375457) (lf 3288702993)))) (node (node (node (lf 1335431) (lf 837768498751226002) (lf 9076870068535266394310) (lf 3539313)) (node (lf 1946329107) (lf 516143) (lf 679987) (lf 105564391079976)) (node (lf 53330676293663) (lf 663631) (lf 3416479) (lf 14227767363)) (node (lf 57727112241189) (lf 53332555816989) (lf 3522871) (lf 57727112241189))) (node (node (lf 319495) (lf 170427658059798) (lf 7449960491) (lf 3441023)) (node (lf 117108525670533) (lf 1630403) (lf 17249018089) (lf 13087637548)) (node (lf 1335331) (lf 1728595) (lf 3440913) (lf 16912449608)) (node (lf 102816082665643) (lf 6510338139) (lf 3375433) (lf 102816082665643))) (node (node (lf 24740957921293) (lf 16980123835) (lf 68726792429645) (lf 1597575)) (node (lf 1261056276323024904) (lf 954875284410613892) (lf 16980598971) (lf 13893009460)) (node (lf 29140078370853) (lf 118761551708356) (lf 3440927) (lf 138552693194836)) (node (lf 7449468967) (lf 1013431976446263456) (lf 3391829) (lf 7449468967))) (node (node (lf 3288473609) (lf 16979959965) (lf 7449976937) (lf 102265050841116)) (node (lf 2214846487) (lf 1925325) (lf 1720442135247568958) (lf 15436562490)) (node (lf 125905424130181) (lf 5973385289) (lf 3309867) (lf 125905424130181)) (node (lf 4362477585) (lf 59930430971941) (lf 3490145) (lf 4362477585)))) (node (node (node (lf 873787397950718084) (lf 169328347856916) (lf 1908841) (lf 3187075)) (node (lf 46732801122323) (lf 175926223028272) (lf 2023635) (lf 11274936360)) (node (lf 53328528777233) (lf 1712335) (lf 3514795) (lf 15302418532)) (node (lf 10920940888539839889416) (lf 53332555767885) (lf 3522875) (lf 10920940888539839889416))) (node (node (lf 1368199) (lf 16711590057) (lf 15906726059) (lf 10469212167)) (node (lf 1237015) (lf 46734412161093) (lf 2056315) (lf 116559775957036)) (node (lf 87650737709102135901454371) (lf 1745107) (lf 3522835) (lf 15034081376)) (node (lf 1053944579064422562) (lf 15101321435) (lf 3490121) (lf 1053944579064422562))) (node (node (lf 9887797121271134789636) (lf 12550774941) (lf 130307900350637) (lf 14227767303)) (node (lf 32437539397651) (lf 1035941177349128326) (lf 1711436586065690716) (lf 15436513332)) (node (lf 55528894308389) (lf 118761551593620) (lf 3211559) (lf 138553498501216)) (node (lf 26941189365801) (lf 1859683) (lf 3539285) (lf 26941189365801))) (node (node (lf 82209907429036952849055752) (lf 4362592315) (lf 7449747505) (lf 10469572636)) (node (lf 6375596059) (lf 1679437) (lf 141303956119745) (lf 13087801408)) (node (lf 8412526040113757855906) (lf 16711950553) (lf 3178801) (lf 8412526040113757855906)) (node (lf 1466419) (lf 13134568226422340206628) (lf 3375461) (lf 1466419)))) (node (node (node (lf 2483200005) (lf 12148170901) (lf 7047028777) (lf 3416479)) (node (lf 3556941829) (lf 1581217) (lf 1859795) (lf 125355600674856)) (node (lf 6510092321) (lf 1712209) (lf 3178761) (lf 16912449603)) (node (lf 15637749925) (lf 53332555702301) (lf 3440961) (lf 15637749925))) (node (node (lf 2751537157) (lf 16644571304) (lf 68726792478821) (lf 11543085063)) (node (lf 86871553228934) (lf 55530236715013) (lf 8389615675) (lf 16644407340)) (node (lf 8338730055520019054755) (lf 1728659) (lf 3473689) (lf 1884367)) (node (lf 11068532859376786243596) (lf 53332690051105) (lf 3244363) (lf 11068532859376786243596))) (node (node (lf 1302673) (lf 12953493661) (lf 130307497500845) (lf 1884167)) (node (lf 10404368998033204142098) (lf 99135164195684672269221896) (lf 208915598770268) (lf 12482797626)) (node (lf 55528894275589) (lf 999917878626533526) (lf 3375401) (lf 2031846)) (node (lf 35737416605737) (lf 15504023779) (lf 3277151) (lf 35737416605737))) (node (node (lf 1543675923) (lf 4362592287) (lf 1657385143260282928) (lf 123155772080156)) (node (lf 86441664369572614550798358) (lf 6241755205) (lf 3187075) (lf 116561118134336)) (node (lf 1368103) (lf 6241869907) (lf 3473717) (lf 1368103)) (node (lf 3557187603) (lf 130307766132933) (lf 3506533) (lf 3557187603))))))
set_option maxRecDepth 524288 in
private def p2376024 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xba62f182e880b7178c02d40038bc6000a2d3c5e30bc1156630985588b27184c2d545698c3216f2280c6190a01020e2d380828043169c01045538b4e15a22a7c6150b6514de30f85928a3317c428c45358be216da293c60d0a4d142630685088a67183430545318c1a16d21c3c62b070d04de31581368a5718ac29543878bb20e1a18bc5cb062d14be2e48316860b171c18242e98b860ba209bc553026d03fe2a780fe810714dc041452b8a6a020a03bc52f00ed149e29880768a3314cc03b405b8a56016a289c52700b5008628c80208a13144c01040038a12000a285c50b000520de01688508fdb107c41b43b586d62102025c02b00950cd62538868865b08043f64185805e061218bc2a906690b5618983b4859f00c416a404d855a0b3a019c0330099062618b832c817f00d405f4037806e0622168c2ad05a111b618e846c85af0abc16b408b806a022a438c85309b514a6294805a86cb0e9c1b245018a02000a3e6c2bb05c5185e23d848308d207b43dc45f58eee0fea2cbc5a70b2d164631585908ad712341fb44918c5612421eec00307ba142c2cc85f48a07037c00185030a8d15161b0849f0821000630c85450ad6037c00081aa8aa31f3410b45238baa087224bc05b0a46185c2a841038952040a1b2c0a710e10d7e1af849706c9180e25c84da8a53180c294487d82ae1aea2c1c5a703f2160c10b487b843215940ca412b897204aa43cc15d029e1a7a43bc1f90f2921d6192848290e70f7c20748718256085a2bec0b706c104ae2be812b09b521be05b83ad06c106c60d8813e90db12e427544fd8c2e13f4001486b838a11f2434c37706c1219e30883468b8b17141744865842e1e64064486386da028c42e486182ae106c0cd485f90320a7242ec0d10f32085a42dc1f9045d216619382e490af17ac1e544dd8912123426e85fd8bfa0fda42ac399068d214e243834690a302ec05c877c909f055c3ef484d84321f3624783468aef05f42b2c7cd0ac907d626c87af090507ce0fa81f300d107c60f8857700b5212e2fe83f48f9f04541e545fd8f9e17f2424c371107120961b888248a87110c26c453d8c2a14f228dc51b0a851496292805a908f1dac2d848458f320342421c49d07aa0c1c1a745158a2a15923bfc77f0335158e30a856290830274412483f83360a6c3bfc77f0ac520f6192811f05ce0a6c41dc77f0b6520e619283ca8b7f16fc174482982260a622e7c5cf105120de0f58049033620d606885650c1a14fa419c5f90ac120c615d841907f520be0bf8194905b029c1cd882890570fe4245834890530dac15d834c904b0454412482786de209602480d09047108c203482181460d2240fc45b080d2076164840a8b8305440cd450785d2141c2e045418be2150240dc49b09c520663bf853c8a2315f42bf85110a2a18842fe84dd090a0fda40bc1fb0f29205620f832505c920460f2844b10211f9625f82890fca1362409c41707f605740ab86bd084a1a22408c4bf04ee1364407c787052d2036016802f045d202e1fb848509b11f0624487c090130de41ab417d814608720bbc177001205f2403c16f059a1022402c3b7067a0d72401c281052d1e5e3cb859090031754096462986720d3a2ddc6290c5615e227fc4ff0b760ba23ffc1fb04291ff60f787fb8656120a096c4b909b104ae30a862080bf04ac02f812c8ff30b8c03882dc8fef028c1b78217091e0d223fac4c504851fce24484ea8fe31de410a47ef8c42174630a85d08fdb0a2411647eb8912136a3f4c3e3080d16f62de82e88fcf0cdc1a847e589d61eac30d47e387320f2a3f0c61106911f7e0fc82188fbb1f2414e47db87be10123ecc1710a9b117420341298c3e1532080c3cd07aa040409447d78616138a3eac29d0a1f16740fc850e8fa712e422884d88fa312fc26d47cf8c1a188a3e6c5150afd15d630685748bf3187c2fc47cb86720d423dac6190a8915c630f85708b9f0f2c3da85ce8f931dac2ce47c78c3215aa388c711002d1f1632c873300d117ee30a85fa8dc31b8432480168f871b1436d84f30db1156e301855a8f831e8414b47bf894a108425a47bd8f56179a3ddc28909d516162c2862b0a711ee602d82e90a4a18642de451d8b0a14742cd82988f6f168c2f7c5f10bdd187630e87b58c3e17a23d9c33706c51ec614082988f5f1e1430346058f5618123d0c4e90f4218a22c7c51b0b1d1eb621384068f5718ac31447a9899e128a081c3df08461042045c103011602fa2bdc1130539143e287857b04251e9e31785898c2a16223d2c33909451e8e08f829a8f4318ac2cd479f8a36160a3cec33706b91e6e06687998af6187c29d47978c56186a308c5170b01147e1d384da89231844248404b80b6012c29186170a3d14b62d6850d80b614342964795829e08523c9c15d04291e460ab82148f1f07ec26e82170bab1dbc31045178a2e17523c6c1fb042d1e2608f87888f171e1c14c47898532136c3c3c59d0f0b187c30e47838b361e0631585848eff18542cf40e981d603a402880d701aa1df6001805b0a02186429245058006140e28285028ef70fdc3bcc57f0eef18342fe477583f2085a2d2c51b0b491dce30f85ce8ee3000c17485030c2616fa3b7c5110af91db625f84d88ed7187c2bd45778a46185c2bb4769891a08aa3b3c323073e0f2a3b2c1e5052d) (ReplayFast.packedGroup 6 0x18aa30fc3d10c33044c13b88a30b361e0430f859f0a7a168c32c861906da1a4a329c673112518660ef867d0e4a194c30c46598e8e196433f4021914a0082456c26d0d8522ae08f83428b57004c00a85aa86870db4024841f064a209c1738343079522a645186b9023e07ac14d48a783be0a5c12285370b392296149826d0475228e0ef8296913b227432cc6590d250c9e08a839b06da0c9c1da488785120804443832c9143167c29e88270e5d220e13b8201022620a42cd859d0b3e168c3c087730a7a17bc44546398c72220c379826b0d85227e00a80130dc1220e441866d04d61a1a2dbc015002616da441c277013a044c414859f0a7a209c441488b813a0344065803f008a222c1cd83cb069a0c3c152888691171c4c39a888785b208aa441c293047609ac39746398da209ac3a744fd80920dc440a40e9802a13f2010c639004203a4345868d0cd21a8c4288869846a1a3a428c09d06d209dc08988290b3a167c2d187730a7a17bc06883770d2a1a741cd83cb05b60d32074c0210c7203a435f86a71122210633583690d2503a60108639113a03a444342d98306222a074c88111060da41bb884105b221a408a839b013a034429c853b0a7e14f43c081290ee614542f580eb069a0f1c1e5804f054a0c4c11a86cb0c8603a216cc1150736027432586f50df61be402488250a7214ec29f853d0f0204a43b985150bd603ac1a683cb009e03a616c885101d20a16142861e913b0da40ef88970e361d04378868504ee027408982970b36167c29e80d1111a032a44bc1df06d21a4c33786370ce619dc13b8049052e166c2cf85910f5614f41bb867f023e19d40678093014202ec449c201098a1fd412284eb034e0e0c28143a58a8e037a010c639074a224c44b802106de1c44396489b802a004c00b489989e613c438048978d161a3c44ac2350d45224e35f86a7112308d4355488f834a1df2446c045007e08043c0822b0c3e222e0c088369113111c38182610da9008601088878e0e1d8c13086d8910b0af41a6402191020084441c66d046a19c2440c6dd10ff08d436140218042215e38482350db5008642b802090d301243884857813a13cc27886f90e020e6c08a8825064f0c9429e88568043027425384b50e22012419381150212044442083d500421c5e066853904831e0419641d783c6120a010c31f082e075c144802083af01242af85af10a20b9417382a706220af441b818303ae0662010c02d009202743c085910c3e14b417285b90b62154c3b988510482014415e8151004109060168717046a1b1c36682408e2f00b437a86fb04810c9e2538711009212d420b809d01a214e429d853f0a7a1e042c887730a2a17ac38b884107360f2c1a68327057a2144196809d07360d3415283cb061e00b43648285048121460c08143032d1c5e04e804901a214fc29885390f02105c1ea831f05ce0af4196853100920b9418882a70a2a00b405d8717050a08a40cc819703c2050c41b47178c3e1c5a420c6d30e3b08d438047178a620b9429681e1009e149a388c6f9046a1b2a296c3110a5a0b3a1d2c639074a1c441b786768e231bdc1b786948e1b079424146f78cb20dbc358465983be044c14e85a10a660db41b7872d0e5e1c9c39584a709e20f5425a87bf063e105c32c87288d9302741cd83cb069a0c3c1528836874b0e94335866f0d0a19a433b81df04ee012414b859f0ac61a0c20f819b0282054c34086af88420f7c263c409080e0c2c02643a58d261a2434686970c761a4434a820104ee20a404e81130b3616742cf85910ee614f406580d10082011c1208385834e1fd2120c0b9013a08042858837034a09041218385090e131c1a383a50b891a4e04e81130ceb19d413b86a90dc6077c024829d1032034233ac2990b36167c3c0853d0196034401f8049008a1c2c39086e30c3e080441b81810455196622384828c731ba4368869b0e9e1d3433e86b70c721904315c3690e621c3c13b88290226077c2cd859f0b461e0429e85630c3e0ddc39287470092209406780990caa18ac41b4655809e0c9c28c46398d6e19f434d86390c82194e13b882903be167c2b1874b0e4a129402483710e8e13c425a87bf082e1d24327c153033518e635b867d0d3618e4320c2350dfd18e613b88290226077c2cd859f0b461e0429e85630c3e1c9402486190c5706040a181928c331cc4387804901a2033c30c8099106d187e10081830455186602783290a31185634b86910ef9184e24e83508c1b077421e87b88c1707e42e382170be31dac2c345e389a60e222f0c35f06c212a416b45d987c2128a178c20d04160bc20fec1fd03fe1412297c3af0b8a141c297850b07b612422e5c4430d3d172633481570d01171e0fc822c8aab07e411544fd8026171a0b0c4fd0a0a15542df844f02c1005e33180168b8719342e145bd8c8a16f22e3c6590e2116de31c85b68b6b19742da45b38c7a16ca2d5c6410b551666329859885eb195417a42af80720aba16bc31905ad0b3e18882a7059d0bd632782f4802b005417a400b80160bd2009c01305e9005e38e80168b871bdc00b45bd8d92005a2dbc675002d16d638b80168b671a4c00b45ab8d5e005a2ccc70d002d0bc61788016855f0abc00b42b18562005a175c2eb002d0ab6156801685670acc00b450b8b32142a2a5c5990a95)) (q (ReplayFast.packedGroup 6 0x231e05188b4918b10e4271484783d6047c423829c9187107c43a48c188760f641fb48bf86620e2c1a348bd88d210ec23e48bb851a13aa069c0d3075a0e22074c00b01d122e613d8828916f0fe430085ff0f3e145c10c848f1041229e37e88a6916b1e343b5859d116709ec14c45b7801616da43ec14f10f922c6016802b019922be2b2819a90c31f2414c4835906a2182456c5f90b6122ae22d84550e231b3c38848a982a60fda44fc11f022619fa44ec1eb023e211c14d489b86da02741cd834690af0f7c2108406908f168c2f7859f0a9e14f44554213881e104c0e8846c83270e2c1cb85c482a30f7c29885330906120421c8467080a103c15a82d305b9006600c81510e9e1bcc3b181930426215a40bc54f0c1115d605182190b0215fc2a085350a2a0db44318049083e209c0cb8815021a060c2964213814615d410987568aeb0a24262820106ee0f441d684eb0c6a1e7c10c876102ae1efc3ae41938ec61c2427b87570326084e3a2871f0cca15d42c382130ca71dac40b457581460db414484c5040208ac3b084a702fe1cbc024841f064a211c3ae83df08421044209846705a613a440a854f0c5d084e051820105121314449836d0b0e16343c085890ed614dc3b985410ca618bc10c886309d613a40a2815507620ebc2348213048e0efc2dd41938ec61c2411a87c282a300640a886dd0de21ba413288810d5207e4051814f043216042bf85410a2a15d413281930d51225e005889e8327078c0c98897111b0dbc3714193845222340c94897819a223602486e28aeb0994354814f03f2028c10c857f0b0215042bc878104ca1aa437286df045a08ac0c181810dc6012441382670cde044441b80510ae9054600c815105121c1c3a0874d0e36099435f81e304c21b64051814f102e182c2bc857f111a14543da819a9117002c44d424780b614a42b785490356037c1234889875e0ec43dc4863808a0474068480d8092107c0cd47b5883e1cb2329c39b022a224c1b685390b9a179c4448767078e0f2c2c483af0c5e13a423483b106561ee2109c0d10196011441b41518032054414482128bbf00fc0cb43c1866602e429542138782084c32c41e183c2013c0df4575857a1422109c201098a15d413286b7029e084c29d862d09d60eb439282670cfa026c412874706ee0f42109c76b0426099c04d867c8aeb1314100826500b215e43d584eb06261e042aa8181065a02ec05c84e9101a15fc2ba85150b0217bc28b85410b22224c23482670fea09141c1865305aa17742ef87b50f8e14a406f81ab03c20114027814f033611bc0df4653898a13ac100824507060c4c19680bb01722034444866b01be194c2a4803f0a520474431488986da0eec08a888a8b57002c2d543c189e6226444b86ff07821be22ddc333068d0f0610084c51126028c1b68049083e0c9438b80bb094e0f042aa870502fe211c381845d08420f7c20384110282119c10c85bb09d1211e0ab82bb0432211c17343c180920db4325858b078214c445641bb8a5a20520a8c289113a054411a8897098a22a436982350d4e078c25386d706ee1efc1ea83d1096a222418f83ad082e06ea454c2350da21b2c19388a8915b205408e852c9153099c3364711802a004c00585bc82a322740a88701112e131435581e30e221c141bb841f0f7e0f541e88889063e0eb40ddc4830c0a13aa0a8c6ab0dfe0db40a884c50df61bd4325820103c6224c0dd48a7802a004c00585c2912f080427988990dfe192c37a86fb0d560db40f184c5112605440ddc3c1065a08ac05c81810df2012420f8325112e229c28a85330a4e066c0dd8482914f0c941b685ed0a7e18c41e5882709d20e2c1cb80a108d21dc21e0c58b0b1a14c42a085ef06861be20a8c201098a224c0f186fb0dea192c086811d0a1a0f0419688870a5a03140a886f9083e20540cd88a58aa616e21e0c1e30df61bd42c585890a6618bc27584e9075e0f0423485c5089a120c450c41f0df1227613582650d89225e024832d01760db4443852d0142034401088149127060c235822b11071e9c2744019803208fe149823e80331bdc00c484186ee12d241ec76b0b3a200a3e6c59d0f611bde1498659842208ea02cc0a3042d006600c874f0de61b6c32c86c100b22274343405984ee228c2cd87810b22167c29e87ab0e8a1c7c332874f01ce1bdc1b483770e5e1d5c024811f019e034405c80588def039c13b88a30ec216742fc874f0dee1efc3ae81530e5e111c41846f784ee0804451859b0f021eac31c84c5065a229c27580b901760e0c06f82d50a96179202cc0a111260164443465984ee1d3c13486588d2701240f5841f107919d61bb87568cb31a1c089809d114220a231cc293077613e2010c5310a7d006600c826f004118ae19187b88c3f10743e64619885e000e001856f0355008631c801980421864456801904da1a9a00cc01904ee228c2cd87ab0b221e0410080e7065a203413680b901761b1c44946198c3219bc354889d0dd1186601080190c3e13c430c866b0d6e220c42086f68c3318ac13b820109e222a42cd87810f5616443fa832d101a069c05c80bb0c32194a30fc0210032187c33586b70226210404e86f70ce918ae44b862b0cf9187e13b88a30b361eac2c88781040213143fa832d101a13ac0d380b901760eb4329861f112e) (ReplayFast.packedGroup 6 0x126c26684cb112e0b2448c8404902710cc36e81eb06121bac21c811f053a168429988c30dc5202635481eb0836054c37183250906183c2a989308fdb0dac1e545cf86e20c9404e81150736173a3bcc3750fcd1b861178585019917d611c868c8acb108442044ad83c62032184c309086709943548293110208e4346814f03f21e542bf851503c610ca184c4f106122102230c41d0576250222cc0a30c1510062b2880c8613100432484b3095a0c24497842105ae2012184c40108721bb418486e908b209ac13786c30cde029c21b868d02ae08743bc88310dc5116618486e90dda100421c86dd0d521164300879f08c21b0c11b826d0fda1a32230c15d1035116622c82bb0dc51166354841707f6204c0a989350d850c261848437884a1bba184c68d08021bb420b84390dba0c2413582230d5220240a981df129110ce40686e286131a3437686c302ae12cc20b840108721b9c446830908c2116413788970cde0ce404d834f043a0ad42fa857e86131bb436181570966105c20084390dba1aa413881df0612118c21b8433129620241a7808d015602bc250821d0dc215fc09f8515105d252e20b8949856a0fec37189478c0225162a9880c861313c41858309101203b41ea488d838205da200c4f10dce100444686e906f2138c24e8493099a132c309834f096a225c11182cb061a0c1c42180ed020202d4138806100f600440db81c3033e05e2446c4010dda1b7449d89450d8608dc135826d0d1a1aa43f6c66f02a60274089888d0fda1b8a4a2c6ef084a1a340ab81eb128707e441e82149283223445bc0a3116d207627484871041206e0fc8214880313c420086e912821a342138840880313c440d837909c61274249881d069e100425a49418dba1b8c1a0818b09aa0dbc42f866f04da09bc36186a90146053c3f6893f820e006242fc1eb0226217a49ec37109cb047c0f58049064a107c068853f0a7a14cc2cf85eb09020a6c27283c8927713c4420481d8dce1334265892f103a225a49cc2370d8524de08a80ca90bf217c4864935846e1a32349c3710d2524ce29885ec926307ac406492f8dce115422d8896925b0f7c209492b816e0eb42f0477f8efe0a72087c27f021e0a62494c5330b41249e25383750f3924960af82189247129c1ba879d075a032c48b83c8924307e4140822c8fef1dac3b987f6916f055c45b848d09161f8410c48b782ae22da48fc34f06a2247601382d0813300fc04c80d0915312242744441888222a20dac1b5027d242e10182050a0122b6192836f0092110c48582bb090a0fd445682e69237139c302847a8f5f04b43d7847c9233108437749178a7a17aa48ac44302ae244e26c85d504290ade1b5834d117e0adc3dc4911917617543e841d1894a104c207803783a200da420c4a71081243e1228081085b090c122842d01be152c2e2490d813a044c41341f58896078c0fa4073883e215c21c807292130db41cc890909ad205e18783110bb6205c17247e38a62174a2bdc1eb0af50d0e1b6832b023a1f8a039c36f00920e6419284d70c4e188431186250a36153c29985ef068620542418073021a076c296490b86da110c20d804905760e6419284d705ce153c310485586da21523c4c3990f11242631085d10699241e199834891530f644544905875a21b2481c0ef01990a1e10080bb050d24062df83db0a0901ae2b488d900d61ee2415c5f90ee60b1c0ac882a91ff0a2427448fd86620d1247dc10d0176033a47cc46909d123de07a824491eb0e8c22484d680e707b4039848291af0c3c18a847a8b830f6c46b4195916223343dc41438286141401f85c08287050c0c0819491e708ac16c822c91e3046c28948ef807e05640cd48ed833604c40cc48d591aa1042143c287045923ae222843b07e61714285833311d3024c1a448e7875a13aa472c11f0531238e13d88e183d60a5a074c73301d1237e022811101a123760f181eb0d55236e46c88370a4a0ec408680fe91b30a44147852491af051c1fb48d582fe05040ca48d382320a62468c2010d91233e1c583c6805700b401580ce9193098413686708bb70c3c18a848085f70bec17c834c8a0f09ac136866a8757141c2ed83aa872714042ab43878662036c1c988c9070d233615482a5069109e608582790531232e28085dd05a92326198837d068d22ee051878c892f0e0c45d40f381e203cc2754121892e048245dc0810a05214618a831309cd1b2615482ab092109de26283b1117504a6262828b00d711ac274401980321a3434d86a50d4604a413b806b098a1b2446588511052166c2ce87810f561dcc19684eb016e0eb425388c8919709b433446c9852608ea094c68d0d1e08d426282890d3601ac100868b0146099c33482170c1615e42c080b70f0216443d5851704561fd427584e9094e073c09a83ad02521b24464c36107a20cbc44d869c8d93028c10b85810bde145c1b4837710ba1a7434a8041008e1b22094c11502520f4434e4129822a0ddc34e406b8d2218ec34b84f309e21a3c34e811f00d6156a075c467082101ae262811f06da09dc100809d073620a42cd859d0b461e042c887ab025217bc11587f509d613a407587670796073c217806b1111156e262827704020a642cd87810b221eac196822b0fea091427584e9017202ec0e781350706037c0c2855b0a91))) (q (q (ReplayFast.packedGroup 6 0x3aa072c0e50bc514be364852e8f9b129444b43c181260f021f4c3370f9906d61f481b48a5f0c4c297406b90a201aa30bc8d70c2d0ade3f182b68aeb07e42ba46f3854a24ba337c315129518ae187862a88c300bc23044c9855219ba1c3c4c9070d1ad618988888567127c159404d8012013232ac18b0031045e08b86548c2b18ec30a452d88461bca1e0c205078110562528414836b082c0da4031806214b22d5c6b50b55222e3a1888a85af00e416b49538042033a28ec51d0aa91fae1cc87ea92830cdc3a640af815e005a496c42312591b9e20c832506e212e422184d71282188431186250762153c29985ef08f60f2c234846b023a1b9a4a6c4b908860e741c6894b1235191e13286b68387053432341b7836e070a44bc3df081e084c1778431112d0ace1a78351004e0214159493987ce061c2084935856a1022497c2b9057e1dc2480c4b909cd21fe129887e8c3b0dc4192861c90ff21fc26c461d822a0e841e5861d09bd23ae0b586aa916f112c096487f897e0162432c351069e02b415648618c421f4a420c8d90a4a20f61d884ea8fc70aa4152834a8de3095413086f104f61c1a020c09f008203423e6c37306a11e6e1b7841d116d05e6003801102f11bce1ef816f02ca0abc209467b8136085a2dbc67b0b6d1bb619b8373123d1ba63a1845508b6222a372c04906e20342371c013001602d2346c15703fe024410c43498692122c1fa464787e623ac1988348871f0e3c1d783c68c1b0c941e245f587b2240219ac39512b50c261c783af0789025604a8216853b053428240c382ae0fea039c0590de101be037807109050166039868d00b208e411b86dd0d860a040fc80c308b2171c37687810b362392061c0c3018a218410b410f8f3e253a02cc10f0bea1b7414e86e90dc61b0c0fc883d00b10a7619a83090de6043c2fa86dd00e61a34375860d0dd20dd419b811f053a16743b582370d8607e43f1460d823e0a742ce87850732180a087c60d021e01cc34683090de6191c36f86e50dc61b0c0fc80590af21dbc3d5862104721b743cd84b9050211cc274479b83de137c1d1839112991e0e221812c8efb0e641b687ea8beb01cc2fa460d8dd21834376c6e90dd60cd61bc80730d1a0c243798239046e1b74361828103f20cdc4a9860b042e02dc2bc83350f562412019c46d00c200ca306c375066e01cc34682390dba08dc361811f0f9a07e43b587e284ff07bc224860c821f01cc34680bb0dda1bac11c82370dba1b0c13f8783021d1bb6039868d0dda042c11c86dc8ddb02ec1bb80730d1a08dc36181f9125e2192371c073126912ce3cd884e88c3060c0c0877c80e71b8c49c86dd046a1b0c3778073082e12cc21086ed08c21ba419b81570f2215fc3bb896b12ad01ce49c86dd00e61bac27b884080e7012449c86dd046a1b0c43f837100e60cdc1ba896905a620544b6c5b9115b1e7c3f1c953042d01ce3748371009224e436e82350d8621fc37783090de6191c20f8325115a15d4376814107be102403982b5090e1f8c410487f927221fc36e496b856a0d3a43fc1f910fd24e637181eb12711ef627587bd078d25a619b8375094e259e082835092cb10fc0a387708f4f13a43d3823092730a0449c829692c702c41a849398b3e158c49881411271258604980a10a01257e1c887b892bb242c117495983f216943cf858f12b20a5a441c413081e05fc23388830aa9256e25e84da92b308ac0c6821492af0c24379895588860fea422c8450439254e046835092a3087410a809f03f9253e29285130a0207f404882168ad715ac10a47eb81461fac31386210f3e17442a847eb81461fac26d805910cf121c43348b7857622da277c46709dd12ee21e84ba929b077430687b9097712ec26c494b88d611a43dc49498f5621b220ac42508291f8e3f182e68aef15dc498494189ae18741e2493983d60c2437988030b3a1e1409686ef0872110c42b86ec89cb0e843014437825a0a043c5404d87c61024203845b009910ce19283c886130c2437584330dba10dc25886e3050224e436182370d1a227434983710dd20ad42728337011a0d4a49cc1f908661b7414083090dd624e43f6410586c60d740828085017d1fb63f688e4927310dc258892f811a028c3f386e892471edc1e4491987be0bbc22a889790ae1926324840491031174440488d853624a423f480989822022440c16b10ad0a0e14181dd0535204e19b834e9013130c3dc46e7911214b415c82dc8c570cac31546a981362092337c48f11e51926014804c886f0c2437586e3064a10cc36e843703ca1aa4373868d046e1b0c08f837103f2192437480590b0217bc1e5839b04de19ba324c4330dba10dc0f286a90dce1a3411b86c306121bac3718371023e0c94253864906ea12d413784250cde0b5c04d87b3016e248a21bc6e70d1a24e4373868d086e129c21986dd06121bac08f84b506ea1ba405181f910111e0e3c185c68fbb1edc14d46e786121bac21986dd03d61b9c37487dd0d8607e4409866f04de1aa441e8794905f0c9420f8480902704640538809853a1fb63e482168fbb1b9c37484330dba07ac18486eb04da19bc1cd8119053a168c2f786e3064a1fb2373c4330dba07ac18486eb0dce1bb4404826b04de1b0c337879102321f72404c6a9088e20223c8c1f90f211b9e40986e709c6) (ReplayFast.packedGroup 6 0xade1b680a30aa217a431682b70b06175a163c427058d268e338811507960c9437c499b90ae1c12315c25b0db90d1e32586f5098a13ac4a883bf01a2011c37c42b786da22fc32586f50df60d1c24384eb09d20ec423584690c561be41e5811d056d254627489a309d5233e0c5865888db266c467846d0e8e1d3c14084b90e621c3c32b88e5112e166c2ce83af0f561dac3c284e9025a180c21583030b7e25440a0843908861d2c42b8748931b19fc44f81d1874e074201fc03f01a111b614088cf08da028c3ab84b90eea15e43b787ab0b3e1884274829708e604b24c1c89d0e5d233e4678747133626b402c898d130619f24c6c747023e22cc2cf856301ce09bc4c686b6935b096c140867d11a616743b589ab81361dd24c6c98d0316156a4c6c69b029e24c439248cf9336263446749a986620ccc06f48cf9352096413786eb04f6233a4d4c6b9134e016412d8281119d269e45d827b0ede167c3b248cf8cfe227c46749a581461dd24c6c28108db028c236488d85820d32191c39706460f2a1dec66f101226340ee83bd1119268e1d8866e934315442f449838136260a4cfc59d0ed6206a46bc76b11ad266e3a6899b0eaa1df43b1499b8e9a1d5408f88c700e6266c1cd899d84b61a124cdc7550e9a0db405185510b3a0a044724999826220da154c2a9054a208438742ff85fe0c0c1fd4861885613a20d0c451086d061e0b1818703411f8643087928e1b108c20443178a160c5a1f0c419088e0c9438642c787c2115420340a981520b1c3f08906924b0cbc243896e920f02a449247dd83ca1f7441c4097812e241a4cbc315062613b21aec1eb06b9265610684a292df1e043d5896f0b8d24ae49584ea932713e43df49918e3e12e43644971850225c21f3c3e704161ea24c7c7810f5608b4495886c823304641d081d08a8b161c31685c70aaa13a405b817f08ce1512404c66f101213a24c6c4ed09d6130c337490f8102000a47bc26d04de1a9a454c8a90455233e053857d92f60a62250c49903ee12842be822c80e301c41e5478b83d61f74219473f82721c0a168c0a70ee907463c586028047008c1684139894a10840e840378826103c09c80368d5f08243d445c58ba612142e241d187be0744209800902721aba39bc6bb05761ac20b9c17302d2005a0d1c6130e7d04fe24484850e6d02960d1813e812b02940ff809491130ebc46747c98f9222ca2a8c76b0ee61542052c889014a08523e4c7c90ffd1f3621087cc889b23dc48740b181621f9a02ac44d00aa06fa4c5c16f02ca005a2a6c16b0a99262622f8457111509f613e81dd052d261e21282d6930b09ec0394983823222d24bbc097111102be05580ae86a704141a9492986e60bd44094923801605d217ac2cd05920bd4009801505591036164845f081924764bb821491d7021405a487d80620b8a05fc399017d21e601a803906c521ce3ae879b0e9d1cce046873290df0f7c0b584088aef053c2bb431986de0c6242ac08d0ef11dee08f892305311d0e43c887d0d111cfe1ab873b87fe138a371c439089623ac42b406780ce1b8a005c0670015004e033801283e7019c0f9401580ce0052034c06700d11cde3bd82148e670ad41ab472387be0b2425184d109a6222a37ec0cb10de10ca34cc34f004e0d4233ac34f06a21f5c48e45c58eee0fd205fc0bf10a904ae09582148b0b132c266888a81cb0edc19e80e4882b184410c436788360fda18dc08d01460c6a19fc6750ec50c763bc874a86371de43a7431985762082033c743094e0cfc391837700ce1cda141c8730535019e19283190636249c399836d0d321bf408f84a700ce0c7439f85c5082a109439d817f081e0aec20c8281093e0d9c05b82310b0a162c2c68781008e14c42f7859b05ba10cc14183b100611a6611c80678d32019c3a143a988920ea426f484788c208ba367c44b09b10296052821c86bb110c4a1406780ce1cdc36786fd06320c6c4938733108e1c8a033c3190636129c1bb806706b91b3e49486ce8fdf0aec2218345017f1fbc26b40678632019c18d80be92530c6418d89270e661c8c3cd873b0b8a1cfa439c92909011716210887286bf142c22285c4867f0c64033831b06ba02fe1af833f017d26060a7821c83fb08040fe497f9112066a439c319063a1294439494390061e1c09646cf846a1b3a3d6c205017208ba1f1c2390e0906ce12d81b2836b0f8c0da446382ca058c231446d83f21fb20d9c1b30ec106d60b287ac83670f9c0d884a5030e10942088239046e096c36087090db607941058943028204fc0da81b308d91f4e14b87870fa525f607c80ca92f71f243ba49798ee617e41a449778afe1dbc3bb862110151e8625c87a111c12136051839906da135c31386210f3e174442647998f32032a4bac621091a17ec1fb49738f361cba4b8c7810f5624844b7c86f09d506c60c381b092d707ac345496783d61a724adc95708321a7a4abc41b083e1ca23eac09b02261f520fec2890455029605281fc8387028c49281c3043120ae050882a8b77024c2dd494b83da076c35a494988e211ac1e583c5023a1ad2430c76f10c124be1cc834c91af1dcc426489791ca25242cd488982aa0514282483382a6193c2238833106106c610583e702c606c2327c41d0c9d1616067858504611f8e19b89668bc7129c25a40eb82fe)) (q (ReplayFast.packedGroup 6 0x73c153868b09aa0d0428f849700b1147e12d82590cd21a243a181e50fa90a9e01581cf02fa095402c827b098a0eec1a08201054e0bee414859b0f0216443d5828703fa1fd4122812909d604d417d42a789aa24fc2ad417d8056073c278851f02fa1594395417d8a3e073c153872902ae05f43b7859f03d6238c3ea805904b619da28fc1cf054e01241b780a309aa0d0428f805903f624fc42e451f84b6096442f85770cd5125e00c8107118d0a9e01581cf09e20a9c1d285650dad0e9627885650e5613c42b2826d04aa01641d28682854f0a9c36581eb0e52194438589570056073c1dd82811006166c2cf87810b221eac2b188ef04aa01642628201050e07f419684eb048a060405c838311950a9e4ab81cf054e125c36a42a7839e0a9c42f826d0d01136e26584cd0b6d0e96486881911710a9e15d828100920dbc0f58297102e16742cf882b0a9e0b9c17182a709b60e9224bc96b009213541a0885f0cda096c00c81070efe054c47b425392de15e20e7c2930cb2073a0f4c10b11e1073e0e7851f0d4a1b6c14081eb06820a5c2cf85630a9e07a43ae842107be1cbc3e6836f083e012449882d3028224d417141e983d60a5c2cf85630b361eac2c887810e3e199420d88ef03d2094c02c84c504020a1c0fe832d048a13ac0c0849684a707a4129868689b707ac14b859f0ac6106c477854f0b361e041b7804905760b9c23883290f8223ca1d2c41b0b3a17e42cd878105760ca41fa848d11e507a62cf853d121a1cba0e7c51f0526073c11d828109b607a421c844b10ae05c434441e987be108425c84a509b2250c30d81e50f021eac2748467074a10440f4805889b71a5c31d84b90b96136430d86270f0216443d585a509d20a5c14c846b03ca07bc085805b0aba0e9402c81fd0402090c23fc13503090e961288688839f12e428f81eb039e0c3c18a88510a5218d43168631082e106c3cf87850a661ce445b847f07be1acc21c8407028205c40be86cc839f1bdc28f828109720e940f582970b3616742cf87810b221eac3c2856309d222dc47a812d09b6119c237843908860e4429287150daa073c35d4525894a10841ef88d510ad147e3b0851f0d4109f625c88f50502200c13e829909b612ec0f7810b12bd147e292851e8a53214430285da8a4b12e41d282810e321cf40f584b91006250c2cd859d0892112c3c085910f0a1af426d8391039f09440e780588a3f12e40f5865f0e7a1c6436b828103f2256447087a11286189c2ce84690892136c3b583911036085c4bb85be8a0f112c4a141d1822607421d2c57b0f0e147a14ac4430576136431085d10bf60d22110c39109b507a60bf81fc805700ac3aa82930682012c01586d303d208dc34e41e980561d5401582930682012c3698281074a1ae40ef81e90eae09b433f889f052907a61498341009600ac3698281074a1ae40ef898d052e1f4c2ce87510f0a21fc21c822103d111b608d8524874b09ac134898d0ead0e2e451827f8b3603ae3c087ab03fa03ac27441e990ae1d4a0e7c201039d07662cd87810b22073e226832c828702042178383048d01c60b487e880570a4c1a0804b00561b641498341009600ac1c586db050218ac01582930682012c236402b87160a0401580710ec5037e26088f880e309b43db868480570a041c5823700561a940a1826d00b2037c334402b86da047c140838b039e23942cf85a30a7a17bc015803f1112050c02c80df00e1050e12a82530f6e1a1a038c07111ca166c3d582770b3e158c2c88781098a1c7c34381d904d2080419681fd0d82091405c818f02860e920e7c2930682012c0e7850704fe0e2c11b828103d10e2e140838a838b07140e487a683d3073c4c186a483b307a40ec8550807f028401f427f85021b6c1cc84b9023e0db43de83af076214a436d84b90d9a1b1c32185f30bd216943c287a304fe135a294c6db0732160a283c1cf05021d8c1c5c4b90f110bee06d818505aa169c2ae4295852a044c04e859f0a7a209c39341cf85f60e2c1408237039e1a744b382970b3e158c406872685f71d540e7c38b04aa1fac02c807101bf0e6c04e827b05f501c613686370ce619e4283825500b209ec262811f06da0a642cd85a30f0216443d585ef04ee13a44448201065a07f405c87f5048a073c09a81a901be151c2a4854b0a0a14a40c980a100e11fae1c5826d0d0a1bc43dbc39b013a0bee08f836d11a601c42d185ef023e0bea2a8c99711e61544244884080e3167c2d1853d0bde01c406842fb86da0f2c444859b0b3a167c3d587730a7a0bea371c99710110bee1b6802b069a214c17d82a512a1154648588f28717012c369855107160a04315c11f0dc619b431587b705311b8e08f80e704b6156c02c462b8736160e08f836d10721b2a2a8c04b0da611b6140889d0d950e2e36c804b88da1c0437f804b06da1fac384432b8872266a15bc6e30e0903e6224866e8097160c15b846d07161c0437f825b0ce218ac1cd811506da028c2a886fb0a7617a406580d1079603e400d832b064a0a3c025462b829e09643554583856e11b438086ff0c560e6c2c186708c5711b438082b70dfe0db405188d70bd2268c2c1c2890c550e2e14486dc868f062c11d42b788da1c0437f836d01460adc1cb838b0b061b7445d85790b021eac2a083468b070adc1cd825b0ce1) (ReplayFast.packedGroup 6 0x109c140852909721b5c25283df100e0c6c2cd87ab09d2119c49c85bd0676265218dc28110060a640f281130d4e095c33641cf81ca07a414981cf00e608ec13d84b906361a84252842107be03ac2cd88031172079433482690d1114962cd882886370c6c1bc82d703d6200c2cd8781065a02dc286c4a70f65073e0f482930476073c128831b052a1a2218dc1eb0a19094e29484a2839f1a840e782510d79073e0f5844b039d039614980e50096154418d81e881cb07a4072807304f615740fd80a90e4a149434d842706ee204435b874b02d60f7c3e6885704a600e421c833d131e186c096452584f61492072c55d01520c6c21382810afa19f40f786b702d61d2c1ef80e504a5149605481eb0f42238420f84670b3a167c3a587850ac604b421c85248abb154418dc31b0ab702a434d431b815207ac286874a83d307a42d385b70d4a0c6c1498375094e15721aec281133e239218dc5a70b6e1a941ae875d03d2172c0af814d0bb601cc13d871f0e8a15f42ad811b063615e43c087ab0b8e04a441b431b86361e322edc5a706ba1d740f485b70d4a172c0ae86c1050215f412b86868afb044c04d857c8b970de42e5807304f613143ff8579066e129c4b745cb86f2199c2e58687066e06cc15645cb8502143a2dbc35d03161bda2d3c35d03d20dd426145a5856a204a2c1c443083215de09689751239143e089809b0a1e0a621aec35d0db615dc0f4835d0db61d74397841d05020dd419b866712c61a1c0f581130536166c21686c10b0615ee3d58781098a24ac1964577846e1a921aec35d0daa15dc0f48281066e0dd432e89630d0215ec2cd898f03de080435d858384a201ca2bbc2370d3d15762ae89688a9b1a6443243c983d613f441d87a285cb0f2449982e4855b0d441a7869901560ab21aec1e906ba15322aec9870aaf13e425a454d86ea129c19b88790a9a08dc22186430d8e1b34365812d128610dc20c82810c3618840ee898f0bf60a9c246890b057e0fd22a6c68b0b96258c21b81130cd1123e25387e283d30a4c2a6804b0152195c398870f0e9e1d242ab869b0e9610941408377091e1dd440d8091013e05342828443128610dc0ee81e8891f12e42bc876b0f5624142474557815213043a4454d8a9a154605482370da11536054874f0e920d7434d45498e460b5a014c02905591516000874c8a53127426884d30a3f0bd41a7450d89720a04401859b0b3e1eac2b184e908ce250c21c846f0a49141e19b86748983055c26044c7866e0fa4253893b130e0412261c4a709720cdc3bc81c3811a070a260c4b908362454221848d0bfa04b2216c44702a616742cf85a10bf2158c29983fb03360b6c24141d1860610b20bec44f07e900060be80a90986074403986610e8222ec46384c5134e07ec2bc8113021616443d587f5048a04a427484eb07060a9c234800082fb05f426044c3930a074626181d101522672261c09d02fa13044bd81130f61130605486d885f71b7c26288d082fb0744054817d04da1a120bec02b07760a040be84c100e6080426282fa898309540e8449784a21afa0bec18b02f903be07780f3091208b2236c7ab0f0211ac0c188a881eb1eac3c080f701ea1fcc11643b3932e0ecc07d822d0462122410184e908d211b20ffc42303fd123e2548544890b11a44a44475851e224a22fc2ab0be90cfe2108918861b0f7c38642b3884621ba13ec0350565008e186802283ff0f7c2a641d383fe085a0e8c0a9018f031c3b14143921608b2063c14301521c6c3308741018d050e14081d103de05f40c580a90e3619843a081d300e608042ad810b023609f43c08591028607f409a87f484fb166c30d827c8287080425c87810b221eac19682450fea21b427481290285074e14081ef01521afc12886d8835f06bc0e941ef83ca203c45b417d847e02a60be80a9084e00ac49d845f005605f40548761050212940f780a3084e0eec3ba872f0af216043b7833f06de249428b859f10421d9415a886f0d81117e0f780a309720a040fc87750c1615e43b7802d0f5626442cf862110a209f20f7c17d005602a411b86db0dae109c1dd81ef02d61a9c14ac1e50a0d07be1ef86cd0c860a0442b840908720c2c0968943086e186c0f281ef03ba042c3d586a70a1a21b422b85e50e220dec16a4253880e131c22f8457001502a614a8759005602a4129817c86bf15e43ba4295852a02a40be802b06be24ec212872a86bf00ac0be84a706ee24ec4c382bb0fee161c05187751242160405b851706c60cbc18c4295815200ac0be82950dae094e212893a83870a04129877481530a54054875d0cb61c5439c86d5018f028c3ba876f0b3e188413e40a9818e199438f87450db60a043b081c3090a121c26084c30e5e07e4051836f0576106418c80a90b9a175c2e987810f3e1ddc116821907ea02e40a6835e838705f4212802b0e5e07e425280a30e8a1c7c332836f0576106423a84eb075a123c24b85450ed61dcc0e1449787760cfa247c4a506ee25e42a2447585760dbc05186350c5a1e7c3b985f906320d2424781c288db15a42ab8184854f042c23640c7888612e4096861b0c4e18843d585a50f3e153c14084e9052e0a6423a8477018e26943654295846e05f2063c36f05760a5406382e6839f250c3b0417d82fa00ac0e782a709e2159435042a782fa)))) (q (q (q (ReplayFast.packedGroup 6 0x8c04c86d90056096c34282590d7e00cc3ad409980461cb4054875500561d0438d82550de209ac13680730d7e1a1426280b111a6166c3c087ab01321a8c0fe84e902fe119c081875e8133234c2cd859f0a7a1e042d18371023e01240ef8099022e221a058c023005609b4342826b0d7e1bc439680a90eaa1d6c46985a10a660f82054c023005609b4342825500e61bc433188290b3600043a6894106e615ea03dc755064a1dea030c545004700ac1408023015201842538375066e21e4076896905ae261c03d83df03fe201c03c8073098a03e408c84a70d7225bc05840f98da60404472407987ce01e203dc02b004602a4076837512d20b5c1698061094e0cdc43c828101f201cc262810f00f5046647289710b35043e19b81c30fcd01ee19b86d50d96094c3698419064a15ec2d7807a81f3096c44f810f023203e41b8857d0ced03e619b83e704b6133c2be80f90ced04662be867e821f096c44f833707ce133c36582530da603e6192833710f20a643bd859b075a1e042f084a104fa128a076c375098d02ce2528425096902a6011802b0526018405480f9127610943a540b18b361d92030c23700470a4c11d802300560184054869b06ea0cdc31e8281016202cc33481cf00e501861498061047503963d588e70bc1031e1ba84f11276204c085873a80c3129c011802b00c20a040c480b300e613144b482d708420f7c3ec827f071502ce19b84a70d5e25a41ef82d680c30a4c11d802b00460184140810f01521d1c1e482d30f9a1d2a030c4f10aca0e943a54023852608ec030802b0502008c054869b06ea02c433486950d3a0dc4253895b064a20a43bd859f075a153c3ce82d300f7169416e4023852613c41bb807b0152008c34d407b8312156a011c0b300450186140802b00c2046403980ed00f6039436587290e4e055c06340e586ea07ac02487e7011a24f436980e50ea103b64ab84a700f60dd419b80b110f203b4393867711a604062bd859a81db0dd4058818703d6012444f829b0b3e158c0cc802f0ea21c4c08d407b92ae043c024800103d61d2432b870f0e8e1e8c08f8371064a1a4c2d0883f0f160a0c15c83f30a660ec41d787fd0cdd0186140802b0526046403981610475008e19b83e90dda19d434c834f05de210c1858023060e03b405a810104e200440bc806100f606da0b0c1610313088c1f441618152255c08787490cae1c3c08dc201098a11d40f580491006166c2cf85a1085a1e042c885630a660cb43fa824511de23b445e890e82330a4c12a823a821f0004392410b893a132c266851e81f3012c36840e582ae107445780c982ae1ffa063c11f0f9102ce2788379099e141a03cc7a9041a0aba038c4f106f2138c25a845b08aa0ff40d187a500cd015e20c83710136211410e80470b0215fc2f7877708661d9c46086b4806707940ae87d4805700cc38d86610e82198c3b184b9050201e40c580b300561b640fc80010e9a250402b8755023e239444b83af0fda0d7421b851d0b36024404f81310f5621840b0405783f20dcc1a8898f011a0d7a015c03305021d8c25c80790166031c3a6894100e2166c3d584e910da167c2a7853d0b3a1e143c085a303161cb43a086610e3604b4301842b06060df427f85bf0ad211ac1d9847301f211bc23885210b260a9c3af80470a320b3c254802b05c2007402b40b380660a040f7876280e3239414c875502261a141b98962802f02cc05680168057044c19b802b00661d8c3968663023204b43aa843906e6204c2a68351056a01c40468417019202dc3d985e105a60eb4170847109d903061b9833710261524072402b80661d8c3a086610e361d6c0608755023e0a040d081190056042c36c849700e606241d7889682170a0408f84b903f20a641ae8437112e1fb42cd815f089e10fc048852e818300cc3ad87630e5a198c3a086610e360304039827b00021d3408786d912820dcc2bd810a821f09ec0e888b304f20a5c08d84430b060774096815f029a043c3134189840209ec25c84370532113c0ec410b92c6166c45c8684818300cc3b1875b0972198c3a086610e360a040c486d903f200043a6894106e6263c2bc859b10361dd414c829702be0534060810b023607144a741898ec60a5424b4079847e00ce0f48079006606242138293094e02a43a783750aad062603c80330d4a1d5c39780a905021d3c0c3c96905a60f22019c0790cce07a4054874f06f206242138281066e129c15982d707be201c10580730af6166c45c876510061a1c36081d5055a06d449c818708ae00ca0c4c07901521d3c1bc866703d20a4c1408337094e1d841ef823b0312258c0398687039f15ec29241898412073a072c529031101e603c80e503d20a4c18d896913260b5a13fc27f11c90e2e13d869d07161ae2129c6cb06e21b4a0e8c25303f612e42cd86c903a10c6e1ba80e480f303941bc84c300f1082e0e7820d04160aba159c379091d094e089809b116907460fd827b0972166c2ce85910f561dac3c2824510da1e3409687d101ee0e0c04881d0839f0cdc1294189866e20142ec8928820f1a8420f872a80f303941bc84b903d2073c213831b00e60a0411b86450dae12941ef80eb0b36200c45c829903aa079433681070d4e05ac20682b310ae115c17a8339076e0ab41e7818700f2062218dc23706f2) (ReplayFast.packedGroup 6 0x1d7c0f4876103ca1b5c3be831c83ff0474086866e83d7008c1f141e98ebe07ac0f286d703fe1d2c01180a30e0a093c37781e9117507fe3af81c306820c72081c5130f72040c46041ef897204ca0e1c1c303d70dc439541c38ebe079436b81c30dde07ec04680230e0a085c0f4c5790b0216443d585410a6a07a2082c2d7020907a60f286d703f613140da827703d208e435041e990c600c427e872a8387079436b81e90d7a07ac3b0844b011a070a0f5c24f028d07a6125814683cb051c11a875e83bf12f41c684d683af112c0eb41dd851e11b20ecc4c50f75069e06b83c0807b00f4284413787b606040d3813683a70e6c3e741d18bf604c20d9c2450f2e13620cec4430aed051e0118704823f1e142fc8153023d04c6221841907e9042e04881d2818f0f7c411407f898a09143fa80d501ae223a00fc1b5003e0a2419681fd0fea13a403f81310c31031622981bf06020fea03cc1ed033100fe03c803f09e2042c271845b08aa0ffc31488a6807f01e4213803e80f301e4063803e80f307643df889909e2051c03c403f807e1a3a03cc3df094a1be41b883250c9a201c11b86c5033a0b4c19b81b3094601e436e828903aa14e42d781d10b12171c25083ad0866031440982b505bd06761ef84a5125a084c0ce82c683b30b5c4b441b3894e0eec4b482d7007e1a3c11b86c506ea02cc27c89870df20dc419b86fb0dea179c2f987ab0f3e146c0d98671022a026c065804101a2011c0ec828f106e1f7c0a681490e06220435541d9816e0d841d687ab0f0207e4276822b08d6266410c41d5851215ea0e8c375066e129c2f5862f036619c408a809b021d06ce26a864d055a06cc49c86dd08ce131447f403f8e0200fc37c4147821613e2038c3a709ae189404e8517069900fe0c5823b064a107c0c581d10282051c27e854f0c1200fc46e811b0656120a01fc3710092051c27e85b90a3623ec2a785eb0b5e1eac2c887810c9a192c37d86f50372094436e820105121314038832d050a07f427484eb0dfe02e40c08469075e0c9c123811d007e0c8c3b8414783a20dc4024818b0c961bd416989690dfe1c1416781390b521c0c08d8159028e094428089610dba02e438b41d1864a107c0c581d10d56237440685670ac614d430484fd09060b4c22389690e7e1c120e8c371064a012420f818b0c9a192c37d81b904a21b7438280710dfe0c9c0e884fd05ce0b4c15d873e83a313141008475051216bc2dc87810b221eac2a9832d050e07f427484eb101a02e40c08469075e07b41234071851225a41ba833705a601c20e7c1f90fc1033e023811d019d07361008287108d07160508884838720043ba417b8eea1dbc0bd41c182f219c20dbc84b09ad06260f681db0f7105e60bc85d102f718842724179813a0db41d3834d02f204542f483a70a7602741b683cb0df20b6c06841798ee61e14438417789ee1592052c2010b2e163c115824302fe029207bc28d048a03dc275416783f61e4a0b1c4f1009501c62bd85af09f9015e38380710e1212e411286c502c61c0c02b868f011a050432586fb0dea087437c85790afe1dbc3d585150c4220340b3812d0c0612ec0f681db0ce2112423983950f7213a407e84e680e3058c38180570d1e08943628025011a050410e86f90b0215fc25385410a2a059c33880b5104a021c380807106f2042a0b1c057044a00940a083eb02ee05e4362808d016a0874137876f0e120216310878280af1c1c02b8011044a009436280b5011a050410e857f0eee059438186f90832058a02bc0250b8602ac11286c5011a050410e876f0c42015c384827302d61e0c38140578e0e00942e1808502d6070412c86dd0e0608943628141033e015c271849301130dd425a4057811a08742bc87ab015619c432586f5113204a408a80570df102163838225004a170c055817b04e2133c04682250d8a050410e85810bde02ac3388089010a1be40db84e3031222620dbc40306ea0d3a0dac28b048607342744167804a050405585c3101a059c46e4163804a050405585c302c61aac22381a387f6068615a81608313193408a837108660eb41ba85e0830f086c2fd848d06cd05861ba8812826707e41b2411f88a2202a08dc7030d56054c34740fb81f6171a08cc1570335045e3cc877482271f442ea878c821f0dc437e410382be0a72080c15d106103e61cb888c81db254c17140e58fae116c3ed40c181e225f2058c71b0cc21d0444582f70f7102a64c486be813312f41104081840e0e12030c06108be0fe44b283f480f719242034061872223f2019c08d0fcd00ae272809b0a45008e01180990db21cb4330871b00560a4c019807304f613140fd80610eaa047c1b888e50b36167c2c887ab0a7a09143fa827709d213ac020842f039a0ebc03d80810d7e000c13781330a1e1a12040c1b9034e09c4073850280f7024404080ca80c300cc03984c504f6018419b802b00460264331837307d21a6403d86bf04de1a1405a88b9010a03942cd407b804601841b9803300e609ec19b866302021d92019c0230e5a00ac12d86850226026436c809b00661d541b8828111ca167c29e80d1008e168c2f7838f0b361eac12c86bf099e1d04330871b052601ec3ee876709f60ec446283bc806700cc011802b04b6018419b809906e60fa434c80b5041a0304254875e8067)) (q (ReplayFast.packedGroup 6 0x126c26686e908161cb415a82f7004a002405686a30e9a133c03984b70066008c38386610e3607ec13382650d0a1afc053814f043615e42bf8591048a090c04080db01ae06a43b8805100861422056c4cd015a08e437480c6816b0dbc0538325073626840e940ad80461334265849b0e0e229c213881e80cf1b1411c86d8804b133401288ab04f61b62012c261004613342658707114e116c13d4009899a132c24d82f500ce0094205845b0046229c00488ab046a1ba2012c4cb099a0bd424e8025016a0d540cf830b02d202b4032430b80ce1b6401180090e0d067e26584cd05ea058205ac4cb099a0bd401280670026005401185c3001209843884025893a00941aa40af8046229a033c4cb099a0bd424e849b015e1014204880708b605b400983551156008c0338056815f132c26682f5093a126c0cf840b08b6004c00a800b06aa008c2e182331156019e05a80e700cd0026004806784ce132c26682f50422019c057830a80cf132c26682f50936019c26d845b080a02be13b868480cf132c26682f5093612741aa8067080a102422d8463047202ba033c4cb099a0bd424e8355093609dc03386e90815019e0b280ae8013039c10884cb099a0bd424e849b06aa019c004845b081600941328174861b078c0a7840113010c2e26684cb09361014204845b08ba0c0e00a892283ef09a40dac0230d5506ce19b891e806707dc01986cd046a1d020a5c4bf036503c626281b481df03c40774137829604da0dbc371036d033e1b880ce8203111c080405f8776017a07bc3d301ed0c061e780f685e30f4407b42eb879a03da16ec3d501ed049e09380f68247048c07b42db876e03da16bc37301ed0b561dc80f6855b13dc07b429786ee03da13fc37901ed049609280f6840f13c407b41e589ea03da019c0330e81012e0b580c6806707dc0198731009616e404cc79f1349012e0f286970e4200cc398879b0e72026407b831109f900ce0f286970e42012402584a706220c3c1ba84b5082e00cc0d082e08067079434b804b06ea09e439c85b90f3e00cc427404b83ca1a5c18983150622081c07b804b0e8a2404319853509fa1c82103c74109ee07de01186fa83cb008c11c86fa809713cc025410f83ee07ec25184d300e5012e01188cf021e1c1c27c804b0d1e0dd4059410f8e0e012c087807303f60dd43f3808d042e15e425384c505120cdc4b7410f83ca012c38382590d56096c338837501ee045404d8707009600fc381815d043a160425385410bde043c37c41e5866e012a060c0c11079029614480a481d70a2407540098022002405a40f781ee0ab2089c1f902ae1a34406850103da081a07bc0f70dd6008c380824b03c903de14b81130d3a12fc0fd89150ea203dc2c0857f0ede14d428a862109b21d5439381130d3a107c21c81eb04f6129c13b814104fe0ad4024880d032e11e40bf82e105a6089207bc75501ee21543c640f781ee1bac0f287470002092c38040f7855a1d1c14b84bf0e6a1c4c0fd891111760e8c1c885790ede16443d5862101ee12ec2b485dd05aa0762163c5790f0207f2158c4dd056104ae15d834b091604c2089c023058e1c0200fc1fb097e1f44089812b0c361e042c887ab003d07960f282ad8da60ab43aa41e58d7207e40f2876f0c4222dc14b41e58eaa1e540f2869c858f08e43aa42b383d6128a158c51104350ab6011871c852f0a5c0118700852f1d5414b82350da50a9e4a38830852f0a5c3aa429d851e11ac4358554853707f4196818501720e4a14cc32900610a5e3ab80230e02099435c82390d3a1c9c024814f04ce19fc04d81e3083e22bc4c041f382ce15fc28a81e30c9d079601182390e010756424893309f906de023885882f7026c0bd4177866e09cc2514005800a0752014c0050051051e00282f081e700140f94069800a0ac2032c00505d5018e00285e080bb0014034403983d609dc2044035876203cc1e3400f813624da006c39908320aec22181e5090e122c0db4005828e00143318039006a0dd42864005801e0034002805d00ca018c3e280230b8616cc33182350b7a05dc2da879b0b3105de3318039027102660bb8098818f031c04c40e581ca0262059c0b3013103ae0758098852b24e404c428d861a026201bc03701310a2e3e68098836306c404c42838a5a0262140c8830131084e109809884ff1f6c04c427d867e026213dc857013105460a8809884f31efc04c427788420262139c4a90131094e2118098848f109404c423f88220262112c41301310886207809884170f9404c41eb87be026209cc1390131079615d836b07321fbc2e28344828f003c002800d028e08e433141c387ae0d9a0a3c0230b85026604c875e820f12fc36741058e660b9a04cc09903d61a8204cc1c30ea60b5c04c82b30e9502663958049028e062c0f286d7020a1d8439e87190cbe0dbc08381f90eea21742bc85810afe1dbc25c87ab0a82145431088f5013203cc06684bb017206244bf85be828f079436b80a3011a0c72082c147094e082c0e187530e960de418e83370209082e0e187530e56079436b82390d4201241b782d7014607e425383770eea21742bc85810f02150406680b706c60cbc28b81e50dae0dbc39e871910420af412782670dde1a0c08888868413131400f420791b223ca0f4c443109e219c42641c38386) (ReplayFast.packedGroup 6 0x18203ac47d00ea11ea058c001056501d603a81f0812b0ea419a8095097602c208cc2d71025024635f8119036a1a9c0fc809102de1b040b686bf0d5a18fc25c84af095608e43448475034e1adc1b683990146049c35d803705a61ac4192857503aa05140aa819b023a01920d3c6bf04721a2404884ab09621a9c3f1833703f205b416986b112da13f201bc1eb0442084c01b843104f5066e024841f03f20334370853f031a09dc0a840918d62008c35586bf0122069a08cc0231121024601186ab0d7e08d40b786c102da1a9c08c81ed0122066c3be86b681231a9c20f8049031605b4192837102de1b04356863f0d761d0c0ce853b0ac216c40cb82e7057e23ec16c809101d212ca0cec443083e1dac2fc87850d1a170406188c103be0c420cdc6bf06ea09e208cc41f02da05bc36086bf023221d421c84430d76066c35b819d0b72154c406814104f5067635f841f009205b41928371102a0b9c16982b5094e0dd419b83528337107c0b6832502de1b0408c848110ea11241b886ad0c7e0e640cd85f30909066e0b680a3083e01241b886ad0a36154c43180cd101a06640aa80e88233107c024816d064a0dc435f860f0c12154c2a78119101a0b9c35d8141056a00e20b7c1b50d7e066c0b782670cd505be0b786bb02da026c0ce8689109e16042a086a90d61067611c86be82df1afc11c86bf0336099c335868902de1afc0b686b100920dc4354853f0a62129c0f5841f064a205417382d3056a00dc204416f84ee1afa0b6c6bf052e067435f81b5055a05bc3448279046a05b4353419d8d7e06d4156819d0d821ac40b7868903d2127400084cb099a1aec2d582610d4e1e6c35b827f069e0c1c02141e98d7e067436081b5055a138a0cec6bf052e1afc0f48417036a08d411c82770d4e1d0c35d819d0d4d08ae092821b902606cc18382dc83d31afc0da82ad0bc5069e11c8688833708d4353419384fe12d20b7c6bf047206d20b6c6bb0d7e10e40b6816f056a1cdc0b086b682df15fc3bb80c3083a1ac20b6c7910d75013e028804f00ff080403f416b84661a8a0b1c69911d60d42065c5810afe145c3bb83488103036c06a817280ff020403f4069867601a203cc17f082e119c13980788023032c00880cc82431144090409f82aa027c3ef41439216050c11580b903021402097c36d0732028c4268489082a214a093c36d0732028c0ab81e8824705642ef412182ba15da07bc27700f307ac11f4045808a01e2071c0b9062500ee0f6803b0335035e09182d501ed02d606b80db06290176091812700b902be01186fe80db0a5c25a40678ca6161a026c4bf0f1d00a60a781e3005100fe04d830c8053203445284fc804b008c347401984fe081c25a400980121bfc1ba803e80131b1400c8341015a1be4253800908ba1aac051830d0d1e109c25a80b5052d006636280a3068202b4004845b08aa229c000867104b601640fd82170af21e041a3868f084e129c19e84b5051215540bf80190712038c0f5828309460134107401986b60a2a008c06d024100260008009007e12c42714009800202b4271400189aa126c24984b7099e132c2668009004a050400080110046016400c816b02da08e42138067015e1bfc37a86ab080a07ec05682f7056a12d410a836904e215e42c0828908b2028c07385910a2e02ec121824510420d340d4833113520c6c2a5819280330044011801910d2009400c81710022008c00081410012126c014831d0df2237420f804906de09dc145840505a60ad417189450b7100a600c801100460024320401980120064368869b0012008c37f82670cfa1c94132809b061a1ada00cc23b04ca133c011800909aa00a400c86c4805300940038001093604bc014840504ee0042097c0110046133c02c81fb09961334012830305ee050425b812f02c61a3c344863b0d221a541338669014e086c2bc85810f0216442a0851706de0a2414381a7070e090c0d281a9062a05bc088804086470a5c13c416382c60c7600484cf09aa00620b1c0110046133c02c81fb004a050446e81630df10046008811380461c1a019c0330225040e0198102831300cc0c441cd8066073203fc03300fd0c6e01983aa80c300cc030431580661dc2189c03308bd07c601981f0862300cc37941938066064a187c0330dcd0c2e019894c85d300cc42042d98066118214fc0330991074e019844c824300cc090419f8066236a0cac03311e505d601988d882e700cc3dc416f806606520b4c03305d10596019856880b700cc02d40e980660b62058c0330b7d01f6019851280cb00cc41b403d81461d32008c0110316002413080250282133426584cf096e099c132830305ee01cc3a686bf0db21a140fd80a7043615e42bf85910512091439680d70079006614f8018802301943514007800e00440ba406584c21614132826705ee00240128141099a132c26784b702de0594032807d00e61d3435f86d90d0a1cb40fd80a7043615e42bf8591051200f601986610e360914121808101aa036c0d281a901621dc402782bd0079000626584cd004a116c009800b002a002407480010b8605a4455823502e505a601284cd0996116c009800b002a002407480010b861174108817504721ba20b1c0a30802086a056c4f302c5009601284e104f5010e14f82dc804b133c03982890b0a))) (q (q (ReplayFast.packedGroup 6 0x5da03cc483039211ea00fc7b500fa007c018c2350039007e00f807d0f6a06440c78183005e00c415680930fbe15e42c087ab0a82145c00a836d119a033447d8863045202e416c895700f2020a049c01f012500c600f80310127028c00a40318f6a00c413c836902fe129c07b84670126007c0c8818f030600bc3ef85790b021eac2a08517019a23ec43182a9045202e416c8015010722fc40e82c30dc500c6049801f0322063c0c187df0b02150429a851708361c543a4836d01a2033447d8863017200c416c80830e51024e3da82970f6a129c20b84b48107071415e83c305bd007e03e87b5094e105c11a801d003e00ae1568192803f007c20f870a803f01f43da8417094e0dd425a84f303f2063c017841f0e5e12e401580630026024400f825700e501f620f80230df101b60118702803f1ffc00f838d0ede18842bc85910f0207e425c82890fa21db4196839d03a5018e2258912802b107c3924013883e19da005c0150016004c1574061803a1b62022c20105121fd201dc4a700d9007601186c5008a0ab419186cb008a1b5400e82970075011601186c5020a011426280610da21b2c363864300c6003436a807105a60a2a038c39906e213f40ea85b10a9e04343c285eb0c1223d426b860d087a12141d78189105d018e031866d00461b1413386da808b008c36280730106018436884a70d9607fc345841f06e20c9436386430732003436a807d00e209dc0a8858b0bda174c0228343038a03a203ec0610da20e6436581ff0d160dc4363864303da076c0498045017601f42c986030c42153c16784fc81270e6425c85870b1a1e142f788f509ae183421e86b480e30e6425c841f00920dc40cc85610ace158c3c285ef0c1223d426b8485105d018e03086d10d96008c362832702090186030833706ea129c3658371064a008c36286c70c8602dc1b087b3075a0b4c03184b5047209e420b868b0daa02ec02484fd05ca16bc2a78115023a00142f5866d00e6183412d830b0db5018e01182a10d890186365837100461b1411c868b0092018442a80cc80c30dd4253853f0a6213f416987e2806f129c13b8036808b008c3628105008a1b2c1b786c70c860124030853f0a62018c15d841d064a0b9a031c6430d8e1b2c02280610a7e14c41a086d500c6107c038408f8732135a038c18b036e0b4c09c40638daa190c36386cb008a018429d87730a721eac03984a706de008c362806300e20af44978083849e1b6a038c6430d8e129c02286cb00c214e43d586d500c614fc298853b0ee614f4024836f00e20a3c14881ba80e308b4118829f028608141018183033e226c45f85050a8e0382031c0a10126018c1168231091205fc16c80f7076213ba031c29102ea0b644ae406180920dbc06780cd11f6028404982d9046209b4117404580e61b2c01186c504721a2c14b82ad094e093c36d80630daa0114030406384ee12d2030c6cb00bb0dbc15d84b908861fbc26b848b03a21882022c049083a0dbc15d86c70c860e8c1d3866d024a0b7418f82e70b621dcc2fc882b024e23a4030401d84e20a5c14986db008a093c3618265003a07fc345401d809208041a084190d8e190c04881f1088e078c0a9866d0c9e157c2b08781026e15c42fc8285018a07840de81bf07f606a400e82b5016a01941a78357039a0cbc046852a808b1b6c3688265012207fc345804903c620ca01dc6cb03fe1a2c07686d50d8e110c253803b008a018c43683ad00b9018e22184190c6a18b4318858f0bf214cc09883fb091a1da40ac8195031a069a02ec4b900461b1402e86d106de01c4336812505e1017601186c5066e05540b18062808b017436a403b849611ac36a802305120a440398045009210640ac82bf12aa18042ff85530a6a23bc01d847700620b82022c6d5008a017615a82bb02321b42022c6c504ea11ac23386d50886106436380830b5e16e42d8854f0f02154c2fc86090b8204c41fd8045091a054c117809102fe0634241831f01ae0b7407981af00b9020e148846908d61b5422184b900921064363864305061b443f1815505a619b41708329064211dc0ba817312160e5426b86270c42154c2fd8199026203a416c848b011e03640414283809210641b7861f05320b9a125c6d500461b14141828900e61b5420c844304950ace15a817506520b82125c7af03c6048e1258090808b08a4022812300c90a0e25c84e90c5a1e143c141ff804608e436240ed85661b543658283088610643638643001a1b4416a86c509720c3c1ce838d01da041611c868a81db1b2c19286c70c860124076810503fe246a082c04906e20c9421985f30bd6146c2a781050dc903b63658371075a0efc19b892700c6204c16980b7056a03b216ac28309aa18e2159c2ad04e10a0e01187c284e3008c362425984b20242136c90b02e908ae132809084270cdc109422187020dfc1e2421385ae0012052c4c5014908260f387fa83e3068c13386f88347068c13386fe83d3093c02c41df8832111c0ef41a38122099c136825b0dba1c1c36281a300121c0a0d1c41902ba111c0b3857f0eee068a0efc15d07f506d626280ea834f0ca424140d384020a24262824501a607620cdc33704e625ba0bec33705ae0d420b7c04700c905b62ac807c82ab0b5c115408b8116018a0a2c2090ffd049e245833302fa) (ReplayFast.packedGroup 6 0x8d4381407f852601b203ac75b08321cb2032c28900fe0b14040405f8ede17ec2b5402782d60182004c24f0011003e1278112801b009c007800d102602ba02bc76f0109009e043800f001a02bc02b80270596025a02bc057056a1be4381841900ca1b14004870900ea1b74059868f024203b402f80ad0f0501d603286c503f61be4381841900121c2422184a70c9601a4347824702421db430d8623015a1e04299805f050e0a7414a846700e901a60ab87f10185015e04384a700121c2403286c5001e003405781eb05ea0ce408787cb00ae023421c8068810f003405780ab016e0b3413b820b094e00340578057086208fc0bb8779010e04f42e14057801a02bc13d80570ef102de177800f001a06cc05740b380ca1b1400484c10e1102b603286c50c4e1e7c4d540ab80121c2403286c5001e0034057849d096e134421a86dd03f602ac3818543115a189a055c00f001a02bc13d80570c25025e3e588a680d3200410b405f801e003405785c300d202ac1a840198c9e047c2b0400f801a0dd40574009801a02bc25380970032019436281f900121c0c02f8579015a1b7400786f8815b0194362800d015e0dd4064400f86e20c9420c81f900be15fc3bb85810bde1504325825902c6057422381df0612003c1fb82b9057e038a04fc3710092055c20d809b022a1aa441a80b70a7614f41cf85f90bd623044a58432812f0194123823a80130024032c00d015e088c3bc405f8cf6004c0b181670db900461b780491206209a006c05f0476017c362809f0e061be415d841901460dbc0748341001a0a5c00884430e1202b405940118df2017c362864b013e1c0c15d841901460dbc074800d094e07e437a80cb0fbe241c0a680110bee17fc29a85170632025c19784870a1614042d6829712de05d416787f88023017c362809f0e06028c37c841905760dbc06587df029a07e4483864b01d2003414b84a70dea0d242e685d70ba602cc3c0851b0a6214cc06b80eb053a1fe403285c705220042006c05f0d8a1be404f8703001a039c38440eb85a60aec1fa8247059e0f5c2d482250a0205fc3d640e9888e057406587de81cf004c4d286111059038614e810281af017c3628341015a07bc38440998132189a04fc05f0d8a046c38482b70e12035c02fc2370d1e0384002805f11921c2422580eb0c4614cc04f405f80be038607080050646081c384844b01ce04b2070c0050e06111c11b868f01d2038407b405f8682050c02f870904aa195407d40f7854e1be2073c0050896189c2a980fb01c21be402488a1033205fc07b84670f5d035e36288011349017e073805e8027035c009416384b6004a0acc24d00250556133801282a3097c00940ab8156004a008c8b10021051615583dc8287008c0bc40f5852203d209bc647015d03ee11b80fa81ef129c07b4127839611fa021c27f0085045e08b816f10b900b6016802f10b504960b6818481230be417e83fa811312fc0fd86c880cf026c0518091002500ee108823c802b008c20b87b51142007c00a8030803f0ab401d4015811200543be87b5083e1cbc00f822b00ce07a208ec1fd0be20b42033c06703f9046e108800882330b1c3c840898f6a129c0118417083e1be41508088821b129c04440db83f205143c6408b85b6022c1c440d1848609140d580db01a102061218245034a020205dc26701761dd2082c14f01fb12e4031409f8df2027c38440fb846a0092077c895004903ae1cc84de81a305a42b740cd814203bc21940c9851213140cd40c5818a004a037c11d00de034205dc09b0025027e0f1844b118502561d380a7056101c63b5809480ab078c0a7805480b304940094037819201ca009c0130d0900ce0f284e280571ddc0804013804619c411a801d002619f433b80230ce202ec33486730c6e1e6c340803705a600ac34384b900e20ab4191402b89e60c8c014822a8027008c3388235003a02ec33486770026012401586810b9200cc34386810cee02ec334824f00b207cc1154033817619a402481f90ce618dc22180cd04fe03ac2c38561032e060407980c30c021e7c04f803281e70ad408c40eb8ed617e410c8733018503360fc84b908ea110c024832506e20674187853b0c0e0e341ce88fb0c2d00ae33b84a703f2008c33880bb0cd209dc01b802b05a613f41ba833712d902ee11c80230ce1024e20c869480bb0074002c2350046001402e86ff012602ec0e08708816f212448b86e4800b024c06682350046017407581150e120e84039833706ea1be400285e7109101760118297016e08d4049870901e6017437f8235074e03aa02ec2350dfe08d402e827900d9017602e86f881e708d407980930e1103ce11a827f016e09e403687830c3603341098072816f02dc066807281d707dc33840b7846e0ab401182070e1212e434784a7016e0504041806d088612bc2a1861b0c4203ac2fd81c2816f12c425784a7040e0ab40118709097203ec03684430a861f9430d80f3075a03ac05b849f06c103ee25384b903d609ec07584390c361362079c2410c3502460dc81a2800f06e4003404b80960242076c1b1012103a60dc811a81c306e446e40d98372119206bc26f012103361288090818b098c04840bb84d2024205ac25d0121028607e80fa812b1e1404a409384d60242041c171012101f62498499092a)) (q (ReplayFast.packedGroup 6 0x1ec00140258dd2000a00cc27d0005005e4038002802b102400140138592000a007c40b000500263b18081004e01840018151002a07ac05a824900e6002416b817d002e089c10f80a50c1e18d40eb81d9063e0eb417582a306010026396844b0c3900161f5800380320204115800300761c6a001c00f000600b400c874d000a0074012801300da195c04f8724800700f4030802d00da07e401f8031006a01044ab8009006e01cc2bc857f0f3e04643c085910eee00bc001400980460022020c02d004a026c0554035807a01843308031005a0094036809f0e5900c601e8061006a01cc0188289005a13140fc809b042e15e41ba819a80630094040803d00c2003c016803500e60a2426281f9022a026c3ba894100fa15e42c0896f0f0216443d5854100620da40fe80f1008a010409a8116806b00d4040403f80ae00b201ec019016a020201dc019000a00740fc806d05560a9438f89910bee04c438540318d2a08e4396402d804601fc00c80c4804b0064012800f005a04dc3a7402d801e00943a6802300fe02dc012800f0e9a0064002801d098201b2007c019004601fc062800f003201b40168031000a021400e4031801e00fc04e83a7097201b426b86210ba217ec095872c805b003c25c8019005a0014099801c805b008c03f86a300ae00c2007c019004601fc016803d001e062c01d800912e601b201dc03b0059003e011807f001e08e400486a4801f003c3b1403f888601b201ec073007e1314036802300fe00640168157006e07ec2bc857f0b221b243bb804d002a01a41fb82c107b200f2026c019004601fc01681fb098a1b242c88019004601fc029802c807f01b401f83a700a20184053878d009a15e421f844f0b22022401e4051804602b403f403f804601fc028803e80a701b4222843b007b07ec26280190512047402281cb0079014600c8023045601fa01fc0510d4900960128080807b04d4068402580320094016c0b500c1009603680250982006401f805d003200fc13f82ad00b2026c012895700da213c0fc85790afe1e7c3c085910eee00b401a807305f6000e03681571182131400c8289065a07f402282850172060400180d1088a0b1417f809100a60c1201ac0190245009601a8025006a006411586a50d4600f4156827f003a015c02cc0590435015e0368057135500d60118019006a01fc115805184721d8a01ac01900fe00d401ec00502d500d600c806d0f06186c313879f024601843c0802d0f56164400c807305f6036a009c06d002612e401a80ef0d2218ec34d844300c2023c1b680a30c36189c311812f121202fc3d5851b0a66057c0a683f105820cc419980c100de0c5430a80df038e22f201ac02300fe08e4011807f002612e4036874d07320db4221808f0c3618943d585ef006a00c43a68443011e18942f7834306da0e6431085d10b76188c29985fb0c361e04330871b007a07e407c88bf01c20db40288909125e0fbc20a405187e20fb40974013803201b402886a50d36004c2e7869480a3008c03f8239004601fc00c803f84561d8a018c23300c100ae0fe81290249006601f806d0056106c00c802300fe0484018403f804601fc00c8235007e0182021c15900e500fe021802b00a221cc015803f01190146015872f0ca21c2c39280510119010e0fc802b00da106c00c8447034201a2015c02b004601fc11a8018805702bc0308019004601fc02d802b00ca01e40fc802300fe0064156806d02ba111c046824f0176017c09f8073047215e42ca86c90512010c34a863b012e013c18f811103ce011c03b40658032008c03f806100b601d411c86910c760192015c06100da008c03f801902ba01c40fc8215047215fc015869a811b008c0aa807e80f3008c03f801904721a9203ac019004601fc038c2390d29016e11c8070803301b403a807900b6078c3968049003101e6011807f0ec60984011807f0ec60554046805b80b601d4011807f00da111c0b5806100f205740fc82150afe1ddc07983fa80f31cb403a86610e360184032c06d064a07e40ae844706e2085402f813f0af216042bf85eb0c1218bc3c085410eee082403c80cd07f60fdc17482bf07b602cc280405b8e9a016c0f1806d0e5a054c22382a680b7008c03f80ad0e9a1cb4036806102ba0404300879f01290156011803100fd0146053806d088e054c0f180c30ae606fc02881bd03c201542ca841b10ee07e443d813f00d215e42bf818303021e043bb844100ca06b42b6856f0f8e141402d816902ea02f406e8109014203fa061c76f030d02de11c869a80cb019403640b38f5a02e40c280cf02d902be03681cf00c102b611980ee81571cbc036884f0b0214d427e82d312d1025e0fd815d042a04fc02f85790b2a1e040438554812b018401e87de81271a8c046c061007e1cb2043c243048a069409380d502d902160ab841b08860252040c02300ff0034383407180da255c049406d80da02043ae807f0daa05ec042875b0d3e255c394807f01021d7425c86d500da1c5432d813300e21d242d8827f135601242bc876f0c420ea425d8335094e0cdc4b4816512de0b4c159816080db01b4043808580460214381408780fe1b540fc80810eba041434f406d818a01b2040c08100d9021611c875a810301fc36a815504561d6c394803f04721a7a03fc75b00fe) (q (ReplayFast.packedGroup 5 0xc0048001094e00c401b823909e608d425a804d045600d400e8369003200f416983590016003c01f810f0022026c1cd82170b02145c1a682b5005a001c09d824f041d00460aa8009800600340018235000a000c0048031047200f4169801f0022004c39786a509fa00841da4013800600c4009801e80230024002874f0e4a1a6c1d0811503a900260048081046a000a004c003001a0024156804c801f001439280290d3500260028003003a004400480150e5e003c01e86a505a600a200ac00300271df400e401180060314006400f8026000a004c003001a0074002874f03f2041405b40038226000c13080030226055411580050e9a1c6c330806103f226942bc857f0b2214543968009049e01cc14484c5023a013c0438111008e0ca40f385268007005c3518015000a1d343b1803700361cb4013802300060144012800f074e0ad400840238ec601cc14482010896008c3f283830295009e396801b002e1a8c00a811306f6008c05a4025802a05440894023883e1d8c0398289040212e438d86610896078c08381f502961ebc30d8321065203d423487ab00d5004620f809d06de01241a685cd0bae174c0ee851b0a62004446f887c8037044c1248014802f00541198112802b08f400a876309721d8c03080050e9a005c225809909b1005e028804a802b00ec089801700e60184002874d006e269400a8578802f0bcc176803b000a00dc09180d9004d005613981b4800b0014018810d05420032009c2390019001638d80050002044c0098033002a0092009c005002609840894013800a044c0118013000200dc030872d00ce006c01d80170282010410e857900fa05dc0da820d00e5006e0498154802f008c0338371064a19840008037031600ec0178039002e0ad40128339006e09cc0bb814700e60a2426281b5050215e42d782d3043a0b7c00d8149008e00ac02280d3034a18d42c7829a8057165429b85890c5a0a1c015401586720b5c04540138456044a006c0230019001604080050ec500260a784ac800b014c0048005028207e407e400580a6002400289ab0ede188445b40058012014c0fc872d0cc212e401b834108960414031812d0d4605240ad861b0c4e189401d80390f3e17bc00a810b00260364214800509220154109804280ab0dc41928221062d014e3b18009018a26ac2bc876f0c421394109812300e5002602a8008800b00140a240038106000a028c0a90005012e0258002809b0c8c00140419316000a01fc0b1000500060008002807b04e4001403b84a6000a01cc0c7000500de0f58002806b0394001403184ee000a017c28d000500b601c8002804f) (ReplayFast.packedGroup 0 0x1800d000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2376024 : (runProg 6 (evenMask 217) (s2376024,get4 s2376024 0) p2376024).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h27 h43 h51 h56 h58 h60 h63 h64 h92 h94 h100 h107 h110 h122
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u27 Z3012 27) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2376024 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u57 (R u27 Z1248 27) 57),Z2583,Z3783⟩,⟨(R u1 Z398 1),(R u63 (R u27 Z1560 27) 63),(R (R u56 Z2884 56) u64 64),Z3974⟩,⟨(R u71 Z740 71),(R u37 Z1912 37),Z3319,Z4072⟩,⟨(R u27 Z919 27),(R u37 Z2287 37),Z3569,(R u27 Z919 27)⟩⟩,⟨⟨Z61,(R u94 (R u92 Z1325 92) 94),Z2675,Z3876⟩,⟨(R u12 Z455 12),(R u94 (R u92 Z1645 92) 94),(R u121 Z2944 121),(R Z3994 u51 51)⟩,⟨Z782,(R u56 Z2023 56),Z3372,(R Z4103 u100 100)⟩,⟨Z1019,Z2345,Z3617,Z1019⟩⟩,⟨⟨(R u12 Z156 12),(R Z1468 u30 30),Z2760,Z3902⟩,⟨(R u12 Z547 12),Z1729,(R u63 (R u57 Z3116 57) 63),Z4015⟩,⟨Z864,Z2117,Z3437,(R Z4126 u60 60)⟩,⟨(R u94 Z1120 94),Z2444,Z3666,(R u94 Z1120 94)⟩⟩,⟨⟨(R u71 Z321 71),(R u94 Z1539 94),Z2799,(R Z3933 u60 60)⟩,⟨(R Z624 u5 5),Z1841,(R u94 Z3193 94),Z4052⟩,⟨Z887,(R u107 Z2219 107),Z3509,(R Z4160 u51 51)⟩,⟨Z1194,(R u121 Z2519 121),Z3755,Z1194⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u121 Z1268 121),(R Z2591 u122 122),Z3828⟩,⟨(R u65 Z422 65),(R u63 (R u27 Z1566 27) 63),(R u57 Z2925 57),Z3980⟩,⟨(R u12 Z759 12),(R u101 Z1934 101),Z3325,Z4077⟩,⟨(R Z964 u91 91),(R Z2325 u110 110),Z3575,(R Z964 u91 91)⟩⟩,⟨⟨(R u65 Z71 65),(R u27 Z1358 27),Z2700,Z3880⟩,⟨Z460,(R u37 (R u1 Z1677 1) 37),(R u121 (R u107 Z3039 107) 121),Z4001⟩,⟨(R Z805 u76 76),(R u56 Z2030 56),Z3386,(R Z4108 u100 100)⟩,⟨Z1032,Z2349,Z3644,Z1032⟩⟩,⟨⟨(R u12 Z161 12),(R u94 Z1527 94),(R u56 Z2767 56),Z3908⟩,⟨(R (R u12 Z567 12) u28 28),Z1755,(R u57 Z3124 57),Z4021⟩,⟨Z869,(R Z2141 u58 58),Z3446,Z4134⟩,⟨(R u7 Z1139 7),(R Z2460 u64 64),Z3703,(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u94 Z1543 94),(R u63 (R u56 Z2808 56) 63),Z3960⟩,⟨(R Z675 u30 30),(R u37 (R Z1888 u5 5) 37),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4056⟩,⟨Z899,Z2223,Z3515,Z899⟩,⟨Z1199,(R u121 Z2532 121),Z3759,Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1288,Z2642,Z3833⟩,⟨(R u12 Z443 12),(R u63 (R u27 Z1572 27) 63),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3985⟩,⟨(R u12 Z769 12),(R u37 (R u7 Z1971 7) 37),Z3333,Z4086⟩,⟨Z980,Z2335,Z3589,Z980⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R u27 Z1366 27) u28 28) u59 59),(R u101 Z2729 101),Z3884⟩,⟨Z485,(R u101 (R u65 Z1703 65) 101),(R u92 Z3097 92),(R Z4005 u100 100)⟩,⟨(R u1 Z814 1),(R u57 Z2070 57),Z3395,Z4114⟩,⟨Z1054,(R u63 Z2392 63),Z3653,Z1054⟩⟩,⟨⟨Z264,(R u94 Z1531 94),Z2771,(R Z3915 u100 100)⟩,⟨(R (R u12 Z572 12) u28 28),(R Z1761 u100 100),(R u121 Z3149 121),Z4025⟩,⟨Z876,(R (R Z2166 u110 110) u122 122),Z3469,Z4147⟩,⟨(R u71 Z1174 71),(R Z2484 u110 110),Z3710,(R u71 Z1174 71)⟩⟩,⟨⟨(R u7 Z341 7),(R u94 Z1547 94),(R u56 Z2862 56),Z3965⟩,⟨(R u7 Z713 7),(R u101 Z1898 101),Z3302,(R Z4062 u60 60)⟩,⟨Z908,(R u12 Z2241 12),Z3528,Z908⟩,⟨Z1203,Z2557,Z3763,Z1203⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1312 u28 28) u58 58),(R u56 Z2659 56),Z3868⟩,⟨(R u12 Z451 12),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u121 Z2938 121),Z3989⟩,⟨Z774,(R u101 (R u71 Z1997 71) 101),Z3338,(R Z4093 u51 51)⟩,⟨(R Z995 u28 28),Z2341,Z3613,(R Z995 u28 28)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u92 Z1438 92),Z2753,Z3898⟩,⟨(R u27 (R u12 Z496 12) 27),Z1724,(R u63 (R u57 Z3106 57) 63),Z4010⟩,⟨(R u65 Z840 65),(R u121 Z2096 121),Z3432,Z4120⟩,⟨Z1076,(R u107 Z2415 107),Z3660,Z1076⟩⟩,⟨⟨(R u7 Z304 7),(R u94 Z1535 94),Z2788,Z3922⟩,⟨Z606,Z1830,(R (R (R Z3180 u30 30) u58 58) u64 64),(R Z4031 u60 60)⟩,⟨Z880,(R u107 Z2198 107),Z3501,(R Z4153 u51 51)⟩,⟨Z1187,(R u57 Z2493 57),Z3733,Z1187⟩⟩,⟨⟨(R u71 Z367 71),Z1556,(R u56 Z2875 56),Z3969⟩,⟨(R u7 Z722 7),(R u37 Z1906 37),(R (R Z3314 u120 120) u127 127),(R Z4067 u100 100)⟩,⟨Z914,Z2261,Z3563,Z914⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z2565 u58 58),Z3776,(R u57 (R u27 Z1239 27) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 (R u27 Z1250 27) 57),Z2586,Z3823⟩,⟨Z410,(R u63 Z1562 63),(R (R u56 Z2885 56) u64 64),(R Z3975 u51 51)⟩,⟨(R u71 Z742 71),(R u37 Z1913 37),Z3321,Z4073⟩,⟨(R u27 Z922 27),(R u37 Z2291 37),Z3570,(R u27 Z922 27)⟩⟩,⟨⟨(R u65 Z68 65),(R u94 (R u92 Z1326 92) 94),Z2677,Z3877⟩,⟨(R u12 Z456 12),(R u94 Z1648 94),(R (R u121 Z2945 121) u122 122),(R Z3996 u60 60)⟩,⟨Z794,(R u56 Z2025 56),Z3382,(R Z4104 u100 100)⟩,⟨Z1023,Z2346,Z3618,Z1023⟩⟩,⟨⟨Z157,(R Z1469 u30 30),(R u56 Z2764 56),Z3903⟩,⟨(R u12 Z548 12),Z1730,(R u63 (R u57 Z3117 57) 63),Z4018⟩,⟨Z865,Z2135,Z3439,(R Z4127 u60 60)⟩,⟨Z1125,Z2450,Z3668,Z1125⟩⟩,⟨⟨(R u71 Z327 71),(R u94 Z1540 94),(R Z2802 u120 120),(R Z3934 u60 60)⟩,⟨Z632,Z1842,(R (R Z3205 u110 110) u122 122),(R Z4053 u100 100)⟩,⟨Z891,(R u107 Z2220 107),Z3510,(R Z4165 u60 60)⟩,⟨(R u56 Z1195 56),(R u121 Z2523 121),Z3756,(R u56 Z1195 56)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u121 Z1279 121),(R Z2592 u122 122),Z3829⟩,⟨(R u65 Z424 65),(R u63 Z1568 63),(R u57 Z2926 57),Z3981⟩,⟨(R u12 Z764 12),(R u101 Z1937 101),Z3327,(R Z4079 u100 100)⟩,⟨Z970,Z2330,Z3577,Z970⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R u27 Z1363 27) u28 28) u59 59),(R u37 Z2703 37),Z3881⟩,⟨Z473,(R u37 (R u1 Z1678 1) 37),(R u92 Z3085 92),Z4002⟩,⟨(R Z807 u76 76),(R u56 Z2031 56),Z3388,(R (R Z4109 u51 51) u100 100)⟩,⟨(R Z1046 u5 5),Z2353,Z3645,(R Z1046 u5 5)⟩⟩,⟨⟨Z164,(R u94 Z1528 94),(R u56 Z2768 56),Z3909⟩,⟨(R (R u12 Z569 12) u28 28),Z1756,(R u121 Z3136 121),(R Z4022 u100 100)⟩,⟨Z871,(R Z2142 u58 58),Z3449,(R Z4135 u51 51)⟩,⟨(R u7 Z1141 7),(R Z2461 u64 64),Z3706,(R u7 Z1141 7)⟩⟩,⟨⟨(R u7 Z338 7),(R u94 Z1544 94),(R u63 (R u56 Z2815 56) 63),Z3961⟩,⟨(R Z678 u30 30),(R u101 Z1890 101),(R (R u63 (R Z3234 u59 59) 63) u64 64),Z4058⟩,⟨Z903,Z2234,Z3519,Z903⟩,⟨(R u56 Z1200 56),Z2541,Z3760,(R u56 Z1200 56)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1309 u28 28) u30 30),Z2644,Z3854⟩,⟨(R u12 Z444 12),Z1606,(R u121 Z2935 121),Z3986⟩,⟨(R u12 Z770 12),(R u37 (R u7 Z1973 7) 37),Z3334,Z4089⟩,⟨(R Z991 u28 28),Z2336,Z3591,(R Z991 u28 28)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u92 Z1431 92),(R u101 Z2732 101),Z3885⟩,⟨Z486,(R u101 (R u65 Z1704 65) 101),(R u92 Z3098 92),Z4006⟩,⟨(R u1 Z817 1),(R u57 Z2074 57),Z3397,Z4115⟩,⟨Z1060,(R u63 Z2398 63),Z3654,Z1060⟩⟩,⟨⟨Z265,(R u94 Z1532 94),Z2772,(R Z3916 u100 100)⟩,⟨Z599,Z1765,(R u121 Z3150 121),Z4027⟩,⟨Z877,(R Z2167 u122 122),Z3477,(R Z4148 u51 51)⟩,⟨Z1177,Z2486,Z3712,Z1177⟩⟩,⟨⟨(R u7 Z343 7),(R u94 Z1552 94),(R u56 Z2863 56),Z3966⟩,⟨(R u7 Z714 7),(R u101 Z1901 101),Z3303,Z4063⟩,⟨Z910,(R u107 Z2250 107),Z3530,Z910⟩,⟨Z1210,Z2560,Z3764,Z1210⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1313 u30 30) u58 58),(R u56 Z2660 56),Z3873⟩,⟨(R u12 Z452 12),(R (R Z1631 u28 28) u64 64),(R u121 Z2939 121),Z3990⟩,⟨(R u12 Z775 12),(R u101 (R u71 Z1999 71) 101),Z3339,(R Z4097 u60 60)⟩,⟨(R Z996 u28 28),Z2342,Z3614,(R Z996 u28 28)⟩⟩,⟨⟨Z153,(R u92 (R (R Z1441 u76 76) u91 91) 92),(R u56 Z2754 56),Z3899⟩,⟨(R u27 (R u12 Z499 12) 27),Z1726,(R u57 Z3110 57),Z4011⟩,⟨(R u65 Z845 65),(R u121 Z2100 121),Z3433,Z4121⟩,⟨Z1095,Z2435,Z3661,Z1095⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u94 Z1536 94),Z2796,Z3927⟩,⟨Z609,Z1831,(R (R (R Z3181 u30 30) u58 58) u64 64),Z4032⟩,⟨Z881,(R u107 Z2201 107),Z3503,(R Z4155 u60 60)⟩,⟨(R u56 Z1189 56),(R u57 Z2497 57),Z3746,(R u56 Z1189 56)⟩⟩,⟨⟨(R u71 Z368 71),(R u63 Z1557 63),(R (R u56 Z2880 56) u64 64),Z3970⟩,⟨(R u7 Z723 7),(R u37 Z1907 37),(R (R Z3315 u120 120) u127 127),Z4068⟩,⟨Z915,Z2276,Z3564,Z915⟩,⟨(R u57 Z1242 57),(R Z2567 u58 58),Z3778,(R u57 Z1242 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u57 (R u27 Z1251 27) 57),(R Z2588 u122 122),Z3826⟩,⟨(R u65 Z415 65),(R u27 Z1564 27),(R u57 Z2923 57),(R Z3977 u60 60)⟩,⟨(R u71 Z749 71),Z1931,Z3322,(R Z4074 u51 51)⟩,⟨(R Z940 u51 51),(R u37 Z2296 37),Z3572,(R Z940 u51 51)⟩⟩,⟨⟨(R u65 Z69 65),(R u92 Z1328 92),Z2682,Z3878⟩,⟨Z457,(R u37 (R u1 Z1666 1) 37),(R u121 Z3027 121),Z3997⟩,⟨Z800,(R u56 Z2028 56),Z3384,(R Z4105 u100 100)⟩,⟨Z1025,Z2347,Z3619,Z1025⟩⟩,⟨⟨(R u12 Z158 12),(R Z1470 u30 30),(R u56 Z2765 56),Z3904⟩,⟨(R u12 Z551 12),Z1731,(R u63 (R u57 Z3118 57) 63),Z4019⟩,⟨Z866,(R Z2138 u58 58),Z3443,Z4128⟩,⟨(R u7 Z1135 7),(R Z2456 u64 64),Z3670,(R u7 Z1135 7)⟩⟩,⟨⟨(R u71 Z328 71),(R u94 Z1541 94),(R Z2803 u120 120),Z3935⟩,⟨Z635,Z1843,(R u63 Z3231 63),Z4054⟩,⟨Z894,(R u107 Z2221 107),Z3512,Z894⟩,⟨(R u56 Z1197 56),(R u121 Z2525 121),Z3757,(R u56 Z1197 56)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 Z1280 121),(R Z2593 u122 122),Z3830⟩,⟨Z440,(R u63 Z1569 63),(R u57 Z2927 57),Z3983⟩,⟨(R u12 Z765 12),(R u101 Z1938 101),Z3328,(R Z4080 u100 100)⟩,⟨Z971,Z2332,Z3578,Z971⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R u27 Z1364 27) u28 28) u59 59),(R u37 Z2710 37),Z3882⟩,⟨Z476,(R u101 (R u65 Z1692 65) 101),(R u92 Z3087 92),Z4003⟩,⟨(R Z810 u76 76),(R (R Z2060 u100 100) u120 120),Z3390,(R (R Z4111 u60 60) u100 100)⟩,⟨(R Z1049 u5 5),Z2382,Z3651,(R Z1049 u5 5)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R u94 Z1529 94),(R u56 Z2769 56),Z3910⟩,⟨(R (R u12 Z570 12) u28 28),Z1758,(R u121 Z3137 121),Z4023⟩,⟨Z873,(R Z2143 u58 58),Z3452,(R Z4137 u60 60)⟩,⟨(R u7 Z1145 7),(R Z2482 u110 110),Z3707,(R u7 Z1145 7)⟩⟩,⟨⟨(R u7 Z339 7),(R u94 Z1545 94),(R (R Z2856 u120 120) u127 127),Z3962⟩,⟨(R u94 Z690 94),(R u101 Z1891 101),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4059⟩,⟨Z905,(R u12 Z2236 12),Z3521,Z905⟩,⟨(R u56 Z1201 56),Z2553,Z3761,(R u56 Z1201 56)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z1310 u28 28) u30 30) u58 58),Z2645,Z3861⟩,⟨Z446,(R (R Z1627 u28 28) u30 30),(R u121 Z2936 121),(R Z3987 u100 100)⟩,⟨(R u12 Z771 12),(R u37 (R u7 Z1974 7) 37),Z3335,Z4091⟩,⟨(R Z992 u28 28),Z2339,Z3593,(R Z992 u28 28)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u92 Z1433 92),(R u101 Z2734 101),Z3886⟩,⟨(R Z487 u76 76),Z1712,(R Z3099 u122 122),Z4007⟩,⟨(R u1 Z823 1),(R Z2086 u43 43),Z3401,Z4118⟩,⟨Z1067,(R Z2404 u43 43),Z3656,Z1067⟩⟩,⟨⟨Z267,(R u94 Z1533 94),Z2784,Z3920⟩,⟨Z602,(R (R Z1791 u43 43) u51 51),Z3158,Z4028⟩,⟨Z878,(R (R Z2168 u110 110) u122 122),Z3488,(R Z4150 u60 60)⟩,⟨Z1182,(R Z2487 u110 110),Z3713,Z1182⟩⟩,⟨⟨(R u7 Z344 7),Z1553,(R u56 Z2866 56),Z3967⟩,⟨(R u7 Z716 7),(R u101 (R Z1904 u69 69) 101),Z3306,Z4065⟩,⟨Z911,(R u107 Z2252 107),Z3531,Z911⟩,⟨Z1222,(R Z2562 u58 58),Z3774,Z1222⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z1314 u28 28) u30 30) u58 58),Z2663,Z3874⟩,⟨(R u12 Z453 12),(R (R (R Z1632 u28 28) u30 30) u64 64),(R u121 Z2940 121),Z3992⟩,⟨(R u12 Z776 12),(R u101 (R u71 Z2000 71) 101),Z3341,(R Z4098 u60 60)⟩,⟨(R u92 Z998 92),Z2343,Z3615,(R u92 Z998 92)⟩⟩,⟨⟨Z154,(R u92 (R (R Z1444 u76 76) u91 91) 92),(R u56 Z2755 56),Z3900⟩,⟨(R u27 Z505 27),Z1727,(R u57 Z3111 57),(R Z4012 u51 51)⟩,⟨(R u65 Z851 65),(R u121 (R u107 Z2102 107) 121),Z3434,(R Z4122 u51 51)⟩,⟨(R Z1098 u30 30),Z2437,Z3663,(R Z1098 u30 30)⟩⟩,⟨⟨(R u71 Z319 71),(R u94 Z1537 94),Z2797,Z3928⟩,⟨Z612,Z1839,(R (R Z3183 u30 30) u58 58),Z4050⟩,⟨Z882,(R u107 Z2217 107),Z3505,Z4156⟩,⟨(R u56 Z1191 56),(R Z2511 u51 51),Z3752,(R u56 Z1191 56)⟩⟩,⟨⟨Z387,(R u27 Z1558 27),(R (R u56 Z2881 56) u64 64),Z3971⟩,⟨(R u7 Z725 7),(R u37 Z1908 37),Z3317,Z4069⟩,⟨Z916,(R u37 Z2278 37),Z3566,Z916⟩,⟨(R u57 Z1244 57),Z2568,Z3780,(R u57 Z1244 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z1253 57),(R Z2589 u122 122),Z3827⟩,⟨(R u65 Z421 65),(R u27 Z1565 27),(R u57 Z2924 57),Z3978⟩,⟨Z758,(R u101 Z1932 101),Z3324,(R Z4076 u60 60)⟩,⟨Z947,Z2299,Z3574,Z947⟩⟩,⟨⟨(R u65 Z70 65),(R u94 Z1331 94),Z2688,Z3879⟩,⟨Z459,(R u37 (R u1 Z1672 1) 37),(R u121 (R u107 Z3028 107) 121),Z3999⟩,⟨Z804,Z2029,Z3385,(R Z4107 u100 100)⟩,⟨Z1028,Z2348,Z3620,Z1028⟩⟩,⟨⟨(R u12 Z159 12),Z1473,(R u56 Z2766 56),Z3907⟩,⟨(R u12 Z557 12),Z1732,(R u57 Z3123 57),Z4020⟩,⟨Z868,(R Z2140 u58 58),Z3445,Z4133⟩,⟨(R u7 Z1137 7),(R Z2458 u64 64),Z3679,(R u7 Z1137 7)⟩⟩,⟨⟨(R u71 Z331 71),(R u94 Z1542 94),Z2806,Z3936⟩,⟨Z652,Z1844,(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4055⟩,⟨Z897,(R u107 Z2222 107),Z3514,Z897⟩,⟨(R u56 Z1198 56),(R u121 Z2529 121),Z3758,(R u56 Z1198 56)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1282 u91 91),Z2641,Z3832⟩,⟨(R u12 Z441 12),(R u63 (R u27 Z1571 27) 63),(R u57 Z2928 57),Z3984⟩,⟨Z768,(R u37 (R u7 Z1962 7) 37),Z3331,Z4085⟩,⟨Z974,Z2333,Z3579,Z974⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R u27 Z1365 27) u28 28) u59 59),(R u37 Z2716 37),Z3883⟩,⟨Z484,(R u101 (R u65 Z1698 65) 101),(R u92 Z3096 92),Z4004⟩,⟨Z811,Z2064,Z3394,(R Z4112 u100 100)⟩,⟨Z1051,(R u63 Z2385 63),Z3652,Z1051⟩⟩,⟨⟨Z261,(R u94 Z1530 94),Z2770,Z3914⟩,⟨(R (R u12 Z571 12) u28 28),(R Z1760 u100 100),(R u121 Z3138 121),Z4024⟩,⟨Z875,(R (R Z2164 u110 110) u122 122),Z3463,Z4138⟩,⟨(R u7 Z1148 7),(R Z2483 u110 110),Z3708,(R u7 Z1148 7)⟩⟩,⟨⟨(R u7 Z340 7),(R u94 Z1546 94),(R u56 Z2860 56),Z3964⟩,⟨(R u7 Z710 7),(R u101 Z1892 101),(R u63 (R Z3237 u59 59) 63),(R Z4060 u51 51)⟩,⟨Z906,(R u12 Z2238 12),Z3524,Z906⟩,⟨(R u56 Z1202 56),Z2554,Z3762,(R u56 Z1202 56)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z1311 u28 28) u30 30) u58 58),Z2647,Z3866⟩,⟨Z450,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u121 Z2937 121),Z3988⟩,⟨Z773,(R u101 (R u71 Z1988 71) 101),Z3337,Z4092⟩,⟨(R Z994 u28 28),Z2340,Z3596,(R Z994 u28 28)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u92 Z1435 92),(R u101 Z2736 101),Z3897⟩,⟨Z493,Z1723,Z3105,Z4008⟩,⟨Z833,(R u121 (R u107 Z2093 107) 121),Z3410,Z4119⟩,⟨(R Z1075 u69 69),(R u107 Z2409 107),Z3658,(R Z1075 u69 69)⟩⟩,⟨⟨(R Z272 u5 5),(R u94 Z1534 94),Z2786,Z3921⟩,⟨Z605,(R Z1814 u100 100),(R (R Z3179 u58 58) u64 64),(R Z4029 u51 51)⟩,⟨Z879,(R (R Z2169 u110 110) u122 122),Z3500,Z4151⟩,⟨Z1183,Z2488,Z3715,Z1183⟩⟩,⟨⟨Z360,(R u27 Z1554 27),(R u56 Z2869 56),(R Z3968 u100 100)⟩,⟨(R u7 Z720 7),Z1905,Z3309,Z4066⟩,⟨Z912,(R u107 Z2255 107),Z3545,Z912⟩,⟨Z1235,(R Z2563 u58 58),Z3775,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u94 Z1320 94),(R u56 Z2666 56),Z3875⟩,⟨(R u12 Z454 12),(R u94 (R u92 Z1644 92) 94),(R u121 Z2942 121),Z3993⟩,⟨(R u12 Z777 12),Z2011,Z3351,Z4099⟩,⟨(R u92 Z1011 92),Z2344,Z3616,(R u92 Z1011 92)⟩⟩,⟨⟨(R u12 Z155 12),(R u92 (R (R Z1445 u76 76) u91 91) 92),Z2758,Z3901⟩,⟨(R (R Z540 u76 76) u91 91),Z1728,(R u57 Z3112 57),(R Z4014 u60 60)⟩,⟨Z859,(R u121 (R u107 Z2106 107) 121),Z3436,(R Z4123 u51 51)⟩,⟨(R Z1102 u30 30),Z2439,Z3665,(R Z1102 u30 30)⟩⟩,⟨⟨(R u71 Z320 71),(R u94 Z1538 94),Z2798,(R Z3929 u51 51)⟩,⟨(R Z621 u5 5),Z1840,(R (R (R Z3184 u30 30) u58 58) u64 64),Z4051⟩,⟨Z884,(R u107 Z2218 107),Z3508,(R (R Z4159 u51 51) u60 60)⟩,⟨Z1193,(R u121 Z2516 121),Z3754,Z1193⟩⟩,⟨⟨(R u1 Z389 1),(R u27 Z1559 27),(R (R u56 Z2883 56) u64 64),Z3973⟩,⟨Z728,(R u37 Z1910 37),Z3318,Z4070⟩,⟨Z917,(R u37 Z2281 37),Z3568,Z917⟩,⟨(R u57 Z1245 57),Z2579,Z3782,(R u57 Z1245 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2376024 ok2376024)
