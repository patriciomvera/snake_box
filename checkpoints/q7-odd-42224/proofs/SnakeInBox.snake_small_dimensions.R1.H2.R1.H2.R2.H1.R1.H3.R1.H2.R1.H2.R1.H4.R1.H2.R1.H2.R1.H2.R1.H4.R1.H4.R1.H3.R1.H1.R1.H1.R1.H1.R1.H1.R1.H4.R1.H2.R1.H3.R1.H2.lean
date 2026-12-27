import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3441009) (lf 286725) (lf 286725)) (lf 35736342749213) (lf 138001260044443) (lf 1843297)) (node (node (lf 24740957888517) (lf 105563317338136) (lf 24740957888517) (lf 24740957888517)) (lf 99517145063557) (lf 46734143692805) (lf 7315497005)) (node (node (lf 46730922074117) (lf 12214460470) (lf 46730922074117) (lf 46730922074117)) (lf 1053944578930204834) (lf 663631) (lf 3326211)) (node (lf 119307280490633) (lf 3557187603) (lf 53332287332377) (lf 3277113))) (node (node (node (lf 4630585349) (lf 3416479) (lf 4630585349) (lf 4630585349)) (lf 87046201075363972919820304) (lf 4362592287) (lf 8302034753247350751392)) (node (node (lf 1433735) (lf 13087506460) (lf 1433735) (lf 1433735)) (lf 100616656707747) (lf 44535120453701) (lf 679987)) (node (node (lf 117108257235077) (lf 109964048269376) (lf 117108257235077) (lf 117108257235077)) (lf 1062946280693907596) (lf 123709085556937) (lf 3178773)) (node (lf 120407194837147) (lf 1387139475112869924) (lf 1117015867454455960) (lf 3227973))) (node (node (node (lf 1105927) (lf 11274616839) (lf 1105927) (lf 1105927)) (lf 123708011454617) (lf 864796144299262110) (lf 129757540286628)) (node (node (lf 14026940557) (lf 13892911144) (lf 14026940557) (lf 14026940557)) (lf 89464347826477860678582280) (lf 745549) (lf 141303956299993)) (node (node (lf 3691175955) (lf 13422420040) (lf 3691175955) (lf 3691175955)) (lf 8781505959783715651750) (lf 51133264076821) (lf 3178789)) (node (lf 10478164982626875768844) (lf 11437260579666835947558) (lf 6510321755) (lf 3391829))) (node (node (node (lf 79791760605864921497911300) (lf 13422878792) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 29139809902627) (lf 140750441922736) (lf 136355079848104)) (node (node (lf 12013707411) (lf 100067638165556) (lf 12013707411) (lf 12013707411)) (lf 32438747504683) (lf 7315497029) (lf 25502253148)) (node (lf 31338296188949) (lf 3288670225) (lf 6376071239) (lf 3457325)) (node (lf 6375612447) (lf 31339772813353) (lf 123709890863261) (lf 3440993)))) (node (node (node (node (lf 1204357) (lf 3539313) (lf 1204357) (lf 1204357)) (lf 18143888220177) (lf 1126004372998013082) (lf 12986944728738600517712)) (node (node (lf 95118293082253) (lf 10201194520) (lf 95118293082253) (lf 95118293082253)) (lf 12148121765) (lf 14295834821) (lf 16040935630)) (node (node (lf 46732801122309) (lf 16644489270) (lf 46732801122309) (lf 46732801122309)) (lf 11068262641749675245580) (lf 1695943) (lf 3514795)) (node (lf 972861642219094152) (lf 3959840803) (lf 136904298930389) (lf 3440955))) (node (node (node (lf 4630683653) (lf 3539325) (lf 4630683653) (lf 4630683653)) (lf 123705863954589) (lf 4228341807) (lf 9445746396616225063072)) (node (node (lf 927837191354318982) (lf 116558702215196) (lf 927837191354318982) (lf 927837191354318982)) (lf 819747502366670982) (lf 99135754527527676485877768) (lf 2023635)) (node (node (lf 117110136348821) (lf 123158187999296) (lf 117110136348821) (lf 117110136348821)) (lf 3288719399) (lf 1008921229322190992) (lf 3424537)) (node (lf 102815008776339) (lf 1387139475112755220) (lf 6376087635) (lf 3490121))) (node (node (node (lf 581639) (lf 12080021511) (lf 581639) (lf 581639)) (lf 2617548835) (lf 35738356228145) (lf 1612345847780524070)) (node (node (lf 11879587985) (lf 98967589650476) (lf 11879587985) (lf 11879587985)) (lf 128104447402149) (lf 1679555) (lf 140754200477928)) (node (node (lf 100615582834835) (lf 16644636744) (lf 100615582834835) (lf 100615582834835)) (lf 3288719405) (lf 12544182333624451366932) (lf 3227943)) (node (lf 88521223348365) (lf 11437260579116744491030) (lf 53332555767837) (lf 3539285))) (node (node (node (lf 110511187370117) (lf 14227767303) (lf 110511187370117) (lf 110511187370117)) (lf 29139809902597) (lf 140750441808032) (lf 1630362445917470762)) (node (node (lf 12013756563) (lf 13087703092) (lf 12013756563) (lf 12013756563)) (lf 10994520702001000833058) (lf 14027432133) (lf 25636356158)) (node (lf 84628054252200188107210772) (lf 106114751783081) (lf 1540282755513466902) (lf 3391797)) (node (lf 4228112407) (lf 31339772715033) (lf 1008927827197264028) (lf 3359079)))) (node (node (node (node (lf 1335431) (lf 3506547) (lf 1335431) (lf 1335431)) (lf 53328528777233) (lf 35738356244535) (lf 141302345490641)) (node (node (lf 918828891648401540) (lf 16644243480) (lf 918828891648401540) (lf 918828891648401540)) (lf 30239321546787) (lf 117111747289221) (lf 202317388120144)) (node (node (lf 117108257235091) (lf 109963645616186) (lf 117108257235091) (lf 117108257235091)) (lf 130304007577771) (lf 5436448841) (lf 3178765)) (node (lf 32437673631771) (lf 12148170899) (lf 136903762026649) (lf 3375425))) (node (node (node (lf 11074084997) (lf 3441023) (lf 11074084997) (lf 11074084997)) (lf 88521223381137) (lf 96111964126363120197550110) (lf 1925347)) (node (node (lf 2214731785) (lf 98967321215016) (lf 2214731785) (lf 2214731785)) (lf 26940786663461) (lf 128106595131529) (lf 2056371)) (node (node (lf 7822230218758660702340) (lf 1695811) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 11879702699) (lf 5704933395) (lf 3195163)) (node (lf 51129505521691) (lf 99517749035156) (lf 14832853203) (lf 3244363))) (node (node (node (lf 1630343) (lf 12482723847) (lf 1630343) (lf 1630343)) (lf 11476967587) (lf 1441187619047669792) (lf 860233)) (node (node (lf 1204243) (lf 11543273516) (lf 1204243) (lf 1204243)) (lf 128104447385737) (lf 1794243) (lf 16846250171)) (node (node (lf 819738705199775878) (lf 15034081376) (lf 819738705199775878) (lf 819738705199775878)) (lf 35737416605737) (lf 117112149942421) (lf 3457321)) (node (lf 990879889489084564) (lf 135801968320663) (lf 6241820701) (lf 3473751))) (node (node (node (lf 110512261177481) (lf 2031623) (lf 110512261177481) (lf 110512261177481)) (lf 99517145063587) (lf 680003) (lf 9224444023324234498218)) (node (node (lf 29138736029715) (lf 116560312827956) (lf 29138736029715) (lf 29138736029715)) (lf 102816082665643) (lf 14832738501) (lf 17248813248)) (node (lf 88520954929301) (lf 106114751733905) (lf 1777753) (lf 3522869)) (node (lf 12819112095) (lf 35737953443865) (lf 6510338139) (lf 3506535)))) (node (node (node (node (lf 873787397950718084) (lf 3187075) (lf 873787397950718084) (lf 873787397950718084)) (lf 53330676293657) (lf 35738356211759) (lf 141302345474209)) (node (node (lf 1302673) (lf 100066027552796) (lf 1302673) (lf 1302673)) (lf 3691323431) (lf 1630279) (lf 202317119488048)) (node (node (lf 86321931657349) (lf 123157785346106) (lf 86321931657349) (lf 86321931657349)) (lf 130303739076749) (lf 53331750363153) (lf 3244303)) (node (lf 10404368998033204142098) (lf 12550824099) (lf 136903761928345) (lf 3506497))) (node (node (node (lf 11074183301) (lf 10200743943) (lf 11074183301) (lf 11074183301)) (lf 123705863938193) (lf 106115691372719) (lf 15637979301)) (node (node (lf 5436088337) (lf 11274838056) (lf 5436088337) (lf 5436088337)) (lf 31339370061861) (lf 8560226109437932765320) (lf 1126035161941164210)) (node (node (lf 1677910035) (lf 15033172035) (lf 1677910035) (lf 1677910035)) (lf 12819226795) (lf 14295916691) (lf 3522845)) (node (lf 10477894764999764770828) (lf 34638441930791) (lf 14698569883) (lf 3490125))) (node (node (node (lf 22541666230281) (lf 1597447) (lf 22541666230281) (lf 22541666230281)) (lf 15235080355) (lf 141300197744817) (lf 16712016073)) (node (node (lf 1812127763) (lf 13892943916) (lf 1812127763) (lf 1812127763)) (lf 1044928033423917192) (lf 1679437) (lf 3113068)) (node (node (lf 13745439023113) (lf 16644735060) (lf 13745439023113) (lf 13745439023113)) (lf 4362477613) (lf 990910679573217428) (lf 3244331)) (node (lf 1302559) (lf 1107986125593821334) (lf 123709890977949) (lf 3277149))) (node (node (node (lf 7379454313395251101828) (lf 94568200896536) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12148056227) (lf 1728707) (lf 7315742765)) (node (node (lf 15944596496389) (lf 105565330604086) (lf 15944596496389) (lf 15944596496389)) (lf 102816082649251) (lf 14832738445) (lf 3227907)) (node (lf 119307817394327) (lf 1466419) (lf 6510288969) (lf 3473719)) (node (lf 12819095703) (lf 1414164371814629402) (lf 778331) (lf 3441003))))) (node (node (node (node (node (lf 286739) (lf 3457393) (lf 286739) (lf 286739)) (lf 35736342749209) (lf 855786745484361882) (lf 53332690051153)) (node (node (lf 42334217805837) (lf 10201096216) (lf 42334217805837) (lf 42334217805837)) (lf 12148088997) (lf 11953832472922519257092) (lf 15906726061)) (node (node (lf 46732801155093) (lf 13893025846) (lf 46732801155093) (lf 46732801155093)) (lf 1053944579064422562) (lf 647239) (lf 3350935)) (node (lf 720660063086346376) (lf 3959873587) (lf 48933972287513) (lf 3326265))) (node (node (node (lf 1409392645) (lf 3441021) (lf 1409392645) (lf 1409392645)) (lf 87046201075363972919787536) (lf 34638576148527) (lf 9445746397716005191840)) (node (node (lf 1433759) (lf 109961632350236) (lf 1433759) (lf 1433759)) (lf 100617059377319) (lf 44535120453641) (lf 203416228479026)) (node (node (lf 117110136316053) (lf 12885549120) (lf 117110136316053) (lf 117110136316053)) (lf 1062944631225090188) (lf 123709085556881) (lf 3211543)) (node (lf 102814874558611) (lf 1387139475112869908) (lf 1794139) (lf 3375433))) (node (node (node (lf 73735) (lf 11275395112) (lf 73735) (lf 73735)) (lf 123708011454609) (lf 864796144030826654) (lf 129757942939812)) (node (node (lf 10805715081) (lf 116559507521576) (lf 10805715081) (lf 10805715081)) (lf 89464347826477860678565896) (lf 876635) (lf 136905775456473)) (node (node (lf 3691241495) (lf 13893173320) (lf 3691241495) (lf 3691241495)) (lf 1450033) (lf 51132995510293) (lf 3309861)) (node (lf 88521223397517) (lf 11437260579666835947542) (lf 6241869909) (lf 3424597))) (node (node (node (lf 84122371432581) (lf 1695751) (lf 84122371432581) (lf 84122371432581)) (lf 29140078338083) (lf 140750441922720) (lf 1925227)) (node (node (lf 14161191059) (lf 102266661453876) (lf 14161191059) (lf 14161191059)) (lf 32438613270563) (lf 5167947789) (lf 3129438)) (node (lf 48930482233365) (lf 4362477585) (lf 5973270551) (lf 3522861)) (node (lf 2080595991) (lf 31339772813337) (lf 121510330736797) (lf 3490145)))) (node (node (node (node (lf 1335429) (lf 3359091) (lf 1335429) (lf 1335429)) (lf 35736342732825) (lf 1126002723126591642) (lf 12986944728738600517664)) (node (node (lf 95118293049477) (lf 13892780056) (lf 95118293049477) (lf 95118293049477)) (lf 11611185285) (lf 117111478853765) (lf 16040706222)) (node (node (lf 83418980732527781374738436) (lf 105565599039546) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11068532859376786243596) (lf 1827023) (lf 3547567)) (node (lf 972865490711134344) (lf 12282405043) (lf 123709622493337) (lf 3522875))) (node (node (node (lf 4630814725) (lf 3359103) (lf 4630814725) (lf 4630814725)) (lf 106113677910169) (lf 4228341791) (lf 1859683)) (node (node (lf 1187857) (lf 123155772080156) (lf 1187857) (lf 1187857)) (lf 819750800968704134) (lf 99135754527527676485861384) (lf 2023603)) (node (node (lf 117110136283269) (lf 16644571200) (lf 117110136283269) (lf 117110136283269)) (lf 3154468903) (lf 1728595) (lf 3473689)) (node (lf 981871590655615122) (lf 99517816152213) (lf 6376087579) (lf 3539273))) (node (node (node (lf 1122439) (lf 12080701492) (lf 1122439) (lf 1122439)) (lf 2886000675) (lf 35738356228129) (lf 196819561267238)) (node (node (lf 14027071633) (lf 100067101294636) (lf 14027071633) (lf 14027071633)) (lf 97318121824393) (lf 1794253) (lf 140754200477912)) (node (node (lf 100615985504407) (lf 14227767375) (lf 100615985504407) (lf 100615985504407)) (lf 35737416622121) (lf 12544200348022960848916) (lf 3375401)) (node (lf 121506840682645) (lf 105015642841255) (lf 6510321741) (lf 3359063))) (node (node (node (lf 110512261111941) (lf 14228185172) (lf 110512261111941) (lf 110512261111941)) (lf 29140078338053) (lf 1597507) (lf 15906726059)) (node (node (lf 14161240211) (lf 109963242962996) (lf 14161240211) (lf 14161240211)) (lf 10994736874783114616866) (lf 14832771277) (lf 141303956119745)) (node (lf 84628054252196339615170568) (lf 106114751766697) (lf 1540279456575832086) (lf 3424565)) (node (lf 6375858207) (lf 35737953542185) (lf 1008927826794610844) (lf 3408231)))) (node (node (node (node (lf 1335443) (lf 3539315) (lf 1335443) (lf 1335443)) (lf 53330676293661) (lf 35738356244527) (lf 141302345474265)) (node (node (lf 385041) (lf 92369446043676) (lf 385041) (lf 385041)) (lf 2751782947) (lf 13758931077) (lf 202317388120112)) (node (node (lf 99516339626131) (lf 12482895930) (lf 99516339626131) (lf 99516339626131)) (lf 130303739125901) (lf 6510223437) (lf 3244301)) (node (lf 32437539397651) (lf 12550856883) (lf 136904298930377) (lf 3408193))) (node (node (node (lf 13221568645) (lf 3473791) (lf 13221568645) (lf 13221568645)) (lf 106113677893785) (lf 106115691405495) (lf 1859747)) (node (node (lf 3288473609) (lf 100066832859176) (lf 3288473609) (lf 3288473609)) (lf 31338833174565) (lf 128107132035209) (lf 1859795)) (node (node (lf 7822230220957683957892) (lf 1695939) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11879702695) (lf 745555) (lf 3244315)) (node (lf 51129237069845) (lf 99517749035156) (lf 16846135515) (lf 3260747))) (node (node (node (lf 1122313) (lf 12483354682) (lf 1122313) (lf 1122313)) (lf 12013838499) (lf 1441187619047604256) (lf 860201)) (node (node (lf 1543675923) (lf 13087637548) (lf 1543675923) (lf 1543675923)) (lf 792726454291169416) (lf 1925315) (lf 16846119099)) (node (node (lf 819742003734659206) (lf 2031695) (lf 819742003734659206) (lf 819742003734659206)) (lf 26941055115281) (lf 121510599237781) (lf 3506473)) (node (lf 990879889489084556) (lf 855784546461073558) (lf 6241755165) (lf 3490135))) (node (node (node (lf 110512261243017) (lf 2031751) (lf 110512261243017) (lf 110512261243017)) (lf 11342749859) (lf 811075) (lf 1941613)) (node (node (lf 46730922074131) (lf 123157382692916) (lf 46730922074131) (lf 46730922074131)) (lf 102815948431523) (lf 15906480325) (lf 3162371)) (node (lf 84122774184073) (lf 797232803100295312) (lf 6510288981) (lf 3359031)) (node (lf 10671579287) (lf 11511025036863824265240) (lf 794719) (lf 3539303)))) (node (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (lf 53330676293649) (lf 35738356211743) (lf 141302345441441)) (node (node (lf 1433745) (lf 102265050841116) (lf 1433745) (lf 1433745)) (lf 3691307043) (lf 598087) (lf 1657384043480219696)) (node (node (lf 99516339658901) (lf 16644522042) (lf 99516339658901) (lf 99516339658901)) (lf 792728653582860428) (lf 5436416017) (lf 3260687)) (node (lf 10404369013426501148690) (lf 12550824083) (lf 1117015867454554312) (lf 3522881))) (node (node (node (lf 13221666949) (lf 10201653272) (lf 13221666949) (lf 13221666949)) (lf 123708011454621) (lf 106115691372703) (lf 129757943185604)) (node (node (lf 82209907429036952849055752) (lf 13087604776) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 89462576903014139050622984) (lf 8560262138234951729288) (lf 16712130743)) (node (node (lf 30238650343447) (lf 15033983072) (lf 30238650343447) (lf 30238650343447)) (lf 12819226791) (lf 14698569875) (lf 3178785)) (node (lf 10478164982626875818004) (lf 34638441930775) (lf 16846119067) (lf 3178833))) (node (node (node (lf 40133852274697) (lf 1105987) (lf 40133852274697) (lf 40133852274697)) (lf 8338730055520019054755) (lf 141300197744801) (lf 16712016041)) (node (node (lf 3422773267) (lf 116559775957036) (lf 3422773267) (lf 3422773267)) (lf 1044931881915957384) (lf 5436448837) (lf 3113052)) (node (node (lf 31337759301653) (lf 16644833376) (lf 31337759301653) (lf 31337759301653)) (lf 3288702993) (lf 972894631594852500) (lf 3309867)) (node (lf 2214846491) (lf 1107989974220062870) (lf 121510733455517) (lf 3318163))) (node (node (node (lf 1155085) (lf 98966247473176) (lf 1155085) (lf 1155085)) (lf 99517413531813) (lf 1859779) (lf 893005)) (node (node (lf 29139004497941) (lf 12214362166) (lf 29139004497941) (lf 29139004497941)) (lf 129205167055019) (lf 15906480269) (lf 3252619)) (node (lf 119307280507017) (lf 3691421747) (lf 6510288921) (lf 3506487)) (node (lf 14966579351) (lf 1414162721943142426) (lf 778271) (lf 3285391))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3482023) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 53328528793625) (lf 1126004372998078634) (lf 53332690051105)) (node (node (lf 9887797112474236461060) (lf 13087473688) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 11342749829) (lf 117111747322053) (lf 15906480301)) (node (node (lf 29139004465157) (lf 116560447045686) (lf 29139004465157) (lf 29139004465157)) (lf 1417261) (lf 778319) (lf 3449251)) (node (lf 7969714099905612644488) (lf 3691405347) (lf 53332287234073) (lf 3359035))) (node (node (node (lf 2483134469) (lf 3473789) (lf 2483134469) (lf 2483134469)) (lf 88521357631641) (lf 34638576148511) (lf 9445746397716005126304)) (node (node (lf 1695903) (lf 10469629980) (lf 1695903) (lf 1695903)) (lf 100617059360931) (lf 99135754527527676485877828) (lf 2056439)) (node (node (lf 99516339626117) (lf 13893107776) (lf 99516339626117) (lf 99516339626117)) (lf 1062946280693858444) (lf 123709085524113) (lf 3375385)) (node (lf 120407060603027) (lf 11363446580124630417428) (lf 6376104027) (lf 3408201))) (node (node (node (lf 188423) (lf 11543085063) (lf 188423) (lf 188423)) (lf 8264866511433774596240) (lf 860289795624386718) (lf 196819561496646)) (node (node (lf 11879456905) (lf 123156577386536) (lf 11879456905) (lf 11879456905)) (lf 97318121824421) (lf 12175328519692063703106) (lf 141303956185305)) (node (node (lf 84022336846697872777953286) (lf 116561655005256) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 26941189365801) (lf 12544200349672429731908) (lf 3326245)) (node (lf 121506840682651) (lf 11437233557518980268054) (lf 6241869853) (lf 3473749))) (node (node (node (lf 92918464454789) (lf 1105999) (lf 92918464454789) (lf 92918464454789)) (lf 29140078370853) (lf 1153027620231053472) (lf 7315742763)) (node (node (lf 10403111059) (lf 105565196386356) (lf 10403111059) (lf 10403111059)) (lf 58827831877675) (lf 7315628109) (lf 3129406)) (node (lf 84626873552489231146975240) (lf 97318524526761) (lf 6375923735) (lf 3522863)) (node (lf 4228112411) (lf 35737953558569) (lf 1008927827197329612) (lf 3514795)))) (node (node (node (node (lf 1597573) (lf 3391859) (lf 1597573) (lf 1597573)) (lf 53328528777241) (lf 9224227823600260169882) (lf 12986944728738332016672)) (node (node (lf 112711552966797) (lf 116558433779736) (lf 112711552966797) (lf 112711552966797)) (lf 12148056197) (lf 13490495621) (lf 7315726385)) (node (node (lf 86321931657363) (lf 12482797626) (lf 86321931657363) (lf 86321931657363)) (lf 97318390292645) (lf 1958095) (lf 3383707)) (node (lf 972865490711117960) (lf 12550840499) (lf 136903762026697) (lf 3244351))) (node (node (node (lf 9463472261) (lf 3383707) (lf 9463472261) (lf 9463472261)) (lf 123705863954585) (lf 4228309039) (lf 876643)) (node (node (lf 1140957193) (lf 16644276252) (lf 1140957193) (lf 1140957193)) (lf 819750800901554310) (lf 128107668906181) (lf 2056419)) (node (node (lf 6641530511650192507012) (lf 13422362691) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4228243495) (lf 696403) (lf 3490073)) (node (lf 981886983952621714) (lf 12148162724) (lf 12765570287955625000986) (lf 3162443))) (node (node (node (lf 1237127) (lf 12214255623) (lf 1237127) (lf 1237127)) (lf 6644097059) (lf 35738356162593) (lf 196819158614054)) (node (node (lf 14027202705) (lf 102266124582956) (lf 14027202705) (lf 14027202705)) (lf 128104984289447) (lf 1794255) (lf 136905708339416)) (node (node (lf 100615985488019) (lf 14228774996) (lf 100615985488019) (lf 100615985488019)) (lf 3288719401) (lf 119311307530437) (lf 3408169)) (node (lf 720662262378037388) (lf 105015642742935) (lf 6510321693) (lf 3408215))) (node (node (node (lf 92919001391241) (lf 15033171975) (lf 92919001391241) (lf 92919001391241)) (lf 10773096719422698307588) (lf 565315) (lf 16040943787)) (node (node (lf 7748434236364146507923) (lf 12080242740) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 10994736881380318601250) (lf 15906513101) (lf 17249009888)) (node (lf 84628054252200188107210760) (lf 97318390276241) (lf 1540282755513368598) (lf 3473717)) (node (lf 10805829787) (lf 35737953542169) (lf 1826911) (lf 3424615)))) (node (node (node (node (lf 1597587) (lf 3252619) (lf 1597587) (lf 1597587)) (lf 35736342700049) (lf 35738356244511) (lf 123709890961569)) (node (node (lf 9961593105864873607174) (lf 94568469331996) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 30239724216359) (lf 14295801989) (lf 1657384043480219696)) (node (node (lf 117108525670547) (lf 13893058618) (lf 117108525670547) (lf 117108525670547)) (lf 97318390243469) (lf 5436448785) (lf 3162383)) (node (lf 50029725442067) (lf 12282388643) (lf 123709622395033) (lf 3440961))) (node (node (node (lf 10000375941) (lf 3506559) (lf 10000375941) (lf 10000375941)) (lf 123705863938201) (lf 106115691405487) (lf 15772442787)) (node (node (lf 5435957257) (lf 102265856147496) (lf 5435957257) (lf 5435957257)) (lf 22542605918217) (lf 8560262142083443769540) (lf 1859763)) (node (node (lf 1237015) (lf 14227767363) (lf 1237015) (lf 1237015)) (lf 12819243183) (lf 679955) (lf 3277083)) (node (lf 51129505521685) (lf 12148048020) (lf 14832853147) (lf 3293515))) (node (node (node (lf 22541666164741) (lf 12885426183) (lf 22541666164741) (lf 22541666164741)) (lf 11476983971) (lf 11806208975238511067168) (lf 7047028777)) (node (node (lf 3422724115) (lf 109962706092076) (lf 3422724115) (lf 3422724115)) (lf 1044931881915957412) (lf 1925339) (lf 138004414546106)) (node (node (lf 1253401) (lf 2031823) (lf 1253401) (lf 1253401)) (lf 3288703017) (lf 119311307415701) (lf 3522857)) (node (lf 990878240020267148) (lf 1107989974220161190) (lf 105180088500219139439820828) (lf 3539287))) (node (node (node (lf 6198790635083801870468) (lf 85772107743256) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 99517413499043) (lf 1614019) (lf 893035)) (node (node (lf 29139004465171) (lf 16644472884) (lf 29139004465171) (lf 29139004465171)) (lf 129204227498147) (lf 13758931085) (lf 3187075)) (node (lf 119307280507029) (lf 864788446912544912) (lf 5973385289) (lf 3408183)) (node (lf 12819095707) (lf 1531963) (lf 6510338079) (lf 3359083)))) (node (node (node (node (lf 872488965) (lf 3375485) (lf 872488965) (lf 872488965)) (lf 87045020344130017658339344) (lf 4362592311) (lf 141302345375905)) (node (node (lf 1695889) (lf 105563585773596) (lf 1695889) (lf 1695889)) (lf 3691372583) (lf 113263053914246) (lf 811091)) (node (node (lf 117108525703317) (lf 12885450816) (lf 117108525703317) (lf 117108525703317)) (lf 1062946280693907620) (lf 6510223377) (lf 3326223)) (node (lf 87421711769747) (lf 1482805) (lf 1008925627771322520) (lf 3547567))) (node (node (node (lf 13221798021) (lf 10469212167) (lf 13221798021) (lf 13221798021)) (lf 106113677861009) (lf 105015911309487) (lf 129757943185572)) (node (node (lf 9731940489) (lf 109962437656616) (lf 9731940489) (lf 9731940489)) (lf 89464347826477860678582308) (lf 8560262142083443769480) (lf 16645021878)) (node (node (lf 2080579607) (lf 2031683) (lf 2080579607) (lf 2080579607)) (lf 16040452263) (lf 1744981) (lf 3211553)) (node (lf 10478164982626875817996) (lf 31339772698647) (lf 9224371956933029675162) (lf 3342673))) (node (node (node (lf 40134926016521) (lf 1597575) (lf 40134926016521) (lf 40134926016521)) (lf 1351717) (lf 141300197630113) (lf 15638012073)) (node (node (lf 10134659219) (lf 123156845821996) (lf 10134659219) (lf 10134659219)) (lf 1044931881915941000) (lf 7315529805) (lf 25502253148)) (node (lf 18143619768329) (lf 35737416572945) (lf 990909030104334484) (lf 3326251)) (node (lf 2214846487) (lf 9076653868811560468630) (lf 123709890928845) (lf 3375457))) (node (node (node (lf 24740957921293) (lf 100065759117336) (lf 24740957921293) (lf 24740957921293)) (lf 95119098552453) (lf 1613893) (lf 892973)) (node (node (lf 46731190542357) (lf 13087719478) (lf 46731190542357) (lf 46731190542357)) (lf 129205167022243) (lf 8707854109071898083468) (lf 3285391)) (node (lf 88520954912905) (lf 3959857203) (lf 5973286937) (lf 3522871)) (node (lf 8191210140627843104918) (lf 105015911211163) (lf 123710025195679) (lf 3375473))))) (node (node (node (node (node (lf 1106053) (lf 3506545) (lf 1106053) (lf 1106053)) (lf 53330676293663) (lf 1126004372998078618) (lf 53332555735073)) (node (node (lf 9887797121271134789636) (lf 109961363914776) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 99517413499013) (lf 13758963909) (lf 130307833036972)) (node (node (lf 46732801187861) (lf 123157516910646) (lf 46732801187861) (lf 46732801187861)) (lf 59926672416805) (lf 1712335) (lf 3482023)) (node (lf 972865490711134356) (lf 3691405331) (lf 123709622493385) (lf 3391803))) (node (node (node (lf 2483200005) (lf 3506557) (lf 2483200005) (lf 2483200005)) (lf 106113677910173) (lf 4228341815) (lf 9445746397715736690848)) (node (node (lf 1695919) (lf 13892812828) (lf 1695919) (lf 1695919)) (lf 783718705347707014) (lf 99135754527523827993837576) (lf 2023651)) (node (node (lf 117108525670533) (lf 116561118134336) (lf 117108525670533) (lf 117108525670533)) (lf 1433647) (lf 941365585509941392) (lf 3408153)) (node (lf 120409073885339) (lf 1387137825643986964) (lf 6241869851) (lf 3424585))) (node (node (node (lf 319495) (lf 11543830572) (lf 319495) (lf 319495)) (lf 1335331) (lf 1581121) (lf 196819561496614)) (node (node (lf 14026940553) (lf 16644374568) (lf 14026940553) (lf 14026940553)) (lf 92919941079177) (lf 1695949) (lf 1153058410315186392)) (node (node (lf 87421443301523) (lf 123158724870216) (lf 87421443301523) (lf 87421443301523)) (lf 35737416622125) (lf 12544200349672429731860) (lf 3211559)) (node (lf 121506572230805) (lf 11437260579666835849238) (lf 6510321749) (lf 3490133))) (node (node (node (lf 92919001325701) (lf 1695879) (lf 92919001325701) (lf 92919001325701)) (lf 24741763391493) (lf 1153027620231053472) (lf 7181459499)) (node (node (lf 14161207443) (lf 12080144436) (lf 14161207443) (lf 14161207443)) (lf 58827831861283) (lf 100344827939109294114897932) (lf 25636356158)) (node (lf 84628054144109948558278664) (lf 106114751783085) (lf 1540282755513466950) (lf 3375413)) (node (lf 6375596059) (lf 35737953558553) (lf 1008927827197329564) (lf 3539297)))) (node (node (node (node (lf 1204359) (lf 3424627) (lf 1204359) (lf 1204359)) (lf 35736342732817) (lf 1564735) (lf 12986944727638820388896)) (node (node (lf 918820095555379332) (lf 123155503644696) (lf 918820095555379332) (lf 918820095555379332)) (lf 1368103) (lf 14295867589) (lf 7315529777)) (node (node (lf 99516071190675) (lf 13087752250) (lf 99516071190675) (lf 99516071190675)) (lf 97318390292621) (lf 1712209) (lf 3178761)) (node (lf 1269787) (lf 12148170915) (lf 119311307448473) (lf 3350935))) (node (node (node (lf 10000343173) (lf 3408255) (lf 10000343173) (lf 10000343173)) (lf 123708011454623) (lf 4228309023) (lf 811043)) (node (node (lf 3288473613) (lf 94569274638376) (lf 3288473613) (lf 3288473613)) (lf 1384489) (lf 119310502109321) (lf 2056403)) (node (node (lf 7822122132367603810436) (lf 13423370312) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11142112670088899674150) (lf 6107603027) (lf 3522841)) (node (lf 1286173) (lf 12148162708) (lf 14967087323) (lf 3195211))) (node (node (node (lf 1368199) (lf 12214919222) (lf 1368199) (lf 1368199)) (lf 11208532131) (lf 1441187619047669808) (lf 1908841)) (node (node (lf 7674638256168252833928) (lf 105564659515436) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 128104447402121) (lf 1925327) (lf 140754200363224)) (node (node (lf 711652314142883974) (lf 15033172047) (lf 711652314142883974) (lf 711652314142883974)) (lf 4362477615) (lf 121510330785989) (lf 3424553)) (node (lf 8117288054694580748428) (lf 135802505322647) (lf 6241820749) (lf 3424599))) (node (node (node (lf 110511187435657) (lf 15033491552) (lf 110511187435657) (lf 110511187435657)) (lf 95119098552483) (lf 581699) (lf 16846250155)) (node (node (lf 1220629) (lf 13893009460) (lf 1220629) (lf 1220629)) (lf 96218878664867) (lf 14027432077) (lf 17249009856)) (node (lf 84628054252200188107194376) (lf 106114751766673) (lf 1540282755110715414) (lf 3506485)) (node (lf 10805829783) (lf 31339638497305) (lf 6510338139) (lf 3457383)))) (node (node (node (node (lf 1597603) (lf 3449251) (lf 1597603) (lf 1597603)) (lf 53328528744465) (lf 4362592315) (lf 141302345474257)) (node (node (lf 1187975) (lf 98966515908636) (lf 1187975) (lf 1187975)) (lf 3154452519) (lf 7822338331541218279556) (lf 202317387923504)) (node (node (lf 117110136283283) (lf 116560715481146) (lf 117110136283283) (lf 117110136283283)) (lf 130304007577741) (lf 6510223433) (lf 3211535)) (node (lf 50031738724379) (lf 12282388627) (lf 136904298930329) (lf 3473729))) (node (node (node (lf 13221601413) (lf 3539327) (lf 13221601413) (lf 13221601413)) (lf 106113677893777) (lf 106115691405471) (lf 15638225093)) (node (node (lf 3288604689) (lf 105564391079976) (lf 3288604689) (lf 3288604689)) (lf 31339370061863) (lf 7969930299079227113608) (lf 1728691)) (node (node (lf 30238247673875) (lf 14228676692) (lf 30238247673875) (lf 30238247673875)) (lf 11745452199) (lf 14698586323) (lf 3326235)) (node (lf 51129237020685) (lf 1499191) (lf 14967070875) (lf 3342667))) (node (node (node (lf 40133852209157) (lf 12886007872) (lf 40133852209157) (lf 40133852209157)) (lf 12013854883) (lf 1441187618644951072) (lf 7047028777)) (node (node (lf 5570207763) (lf 11543371820) (lf 5570207763) (lf 5570207763)) (lf 8560081976655523119240) (lf 1053962173398220994) (lf 25502253148)) (node (node (lf 18143619768341) (lf 123159530176596) (lf 18143619768341) (lf 18143619768341)) (lf 35737416605713) (lf 990910679573217476) (lf 3195179)) (node (lf 990879889489035404) (lf 1107989974220161174) (lf 123709890978005) (lf 3359067))) (node (node (node (lf 7379382255801213173892) (lf 92369177608216) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11611185315) (lf 1630403) (lf 7315742765)) (node (node (lf 46732801122323) (lf 102266795671606) (lf 46732801122323) (lf 46732801122323)) (lf 129205167038635) (lf 15906611405) (lf 3195139)) (node (lf 88520954929289) (lf 864788446912512144) (lf 5973385241) (lf 3424567)) (node (lf 14966579355) (lf 1414164371814629418) (lf 6510338079) (lf 3391851)))) (node (node (node (node (lf 2483101701) (lf 3391869) (lf 2483101701) (lf 2483101701)) (lf 87046200935750735069642768) (lf 4362592303) (lf 9445746397716005191888)) (node (node (lf 1302663) (lf 10469531676) (lf 1302663) (lf 1302663)) (lf 88858040197222780681601030) (lf 1646665) (lf 811059)) (node (node (lf 99516071190661) (lf 13087801408) (lf 99516071190661) (lf 99516071190661)) (lf 8707655931444491223180) (lf 101553310987325458780586000) (lf 3457297)) (node (lf 102815008792731) (lf 31339638464533) (lf 1117015867454554264) (lf 3178821))) (node (node (node (lf 7231862348606289805445) (lf 10470088732) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 123705863905425) (lf 105015911309471) (lf 127558517031076)) (node (node (lf 10805715085) (lf 11274936360) (lf 10805715085) (lf 10805715085)) (lf 89464347826474012186542088) (lf 8560262142083443753096) (lf 141303956300009)) (node (node (lf 3691192343) (lf 2031811) (lf 3691192343) (lf 3691192343)) (lf 16040583343) (lf 51132995624981) (lf 3277089)) (node (lf 10478164980977407000588) (lf 34638307581975) (lf 1810525) (lf 3375445))) (node (node (node (lf 40134926082057) (lf 13422362631) (lf 40134926082057) (lf 40134926082057)) (lf 24741763391523) (lf 106115624206496) (lf 136904835670185)) (node (node (lf 10403094675) (lf 16644407340) (lf 10403094675) (lf 10403094675)) (lf 1400875) (lf 6241755205) (lf 25502253148)) (node (lf 31338296188951) (lf 4362477609) (lf 990910679573102740) (lf 3391789)) (node (lf 4228128799) (lf 35737953558581) (lf 123709890928797) (lf 3408225))) (node (node (node (lf 42334217707533) (lf 102264782405656) (lf 42334217707533) (lf 42334217707533)) (lf 11611218085) (lf 46734412161093) (lf 7315497005)) (node (node (lf 29138736029701) (lf 109963377180726) (lf 29138736029701) (lf 29138736029701)) (lf 1053937981860438178) (lf 1695823) (lf 3293443)) (node (lf 119307817394325) (lf 3557187619) (lf 53332287332425) (lf 3211577)) (node (lf 1318945) (lf 138001528610971) (lf 122610177917086) (lf 3408241))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a842a34b218f961d2a51acacb0ea328d43a84b1f8dbe2c76550854696370a3c1604b198db22c5e4ee869a962b0a844f84b13827e0f0a57fc65b0c7d29061b7836701511cbe2c28afe8e5b29043964729902e1ca2385c70b0e5d1c5e38b809496231da40b74b0f82460eba4b5c129075d1c36386813f12d52c363ca877715b12c2e04683228e0f1c1c3a84b09812a1eec40c8714960f25cc2294b0581ba0eba581c97905851d3e40b874e960304d420783d692f325e43a74aff8a2e183a3d8c7b109892bf6105845093570d7c1f8805f058605bc395c751100a1caa3e0c9ab0f812bee32f8af98b321b32573c0e515cd2bde13f863c95eb164c363c6590d8d2bce2c1805f02dd2bc62cb86ca95df040c2a44aed890e18ea3ecc34308bd05de0bb82d28f67123c320426784ce0b0a37ec7d9098a1bf43d94aeb811a0c92574c33704aa0c0a573c1f303592b963f2872c95c7123431f4ae192f21ca2382c76b0e0a208c36f4add957e0a1456e4adf87160f6256ec2d90c7a18fc2798033092d268611689a095b7195c28b84a895b30a641e0444581360dbc222846695af26142274ad58b8e1b9c569ca750db52b3e35c840d0a6e2b3a568c40508061b4c567c1f303552b3610c89eb0db11eb6289851d098a02143d688190e212b2e08183a88f9720b43e54ac9872610cc2034ac781be2b162da81aa9587196c390c28505b1042e002810b0de620643904ac1891e155a55fc285092a18fa55ec41d089d26a64d48784957714dc2ab482b905620b43b34ab992f6207255bc1210ab51bd637a87ad09892ad61be83a095670df41d38ab18f8e1b62557c8171045258e20e865312c52ab605980b108a92aae29685689553129c05a84a4954f040c2c183a30d421522552c233046a24a2551c6a50d992a8641187c3902e1f0a54fc36b15152a7621383c295372a54054819f087e101a54ac2f115292a66244863a952f14bc2e1854a8f5f1ebc2624a95887a1012549c95d14d221f2548c58d0d992a3e14183b0951b0e2c1d74a8b84de0b4a544c2f308152a1e1c9819f087e2942381c7030f6d291e21a8a46950b17cc37349c590e624fc4e283ae950717cc540c70d10561b9a53fc2a3087a0f4a53ec65f142d0bb6184830b0cca0bb253dc4890abd29e6359855894ef10ec22f4a7593a620724fac2db049e0b723f4c9f50fd129ce21983d694e3197c5344a6f854602a2535c59114d529b64d3854894d704740c44a698d761b32533c27f05b929962ca82350315298e13982d894c3014424e49c78e1a271a52fc45714bb28741d44a5b85060eb252cca33097612f4243852894af1b3452ac6ab0759294e353863c94a30f5c527c6a5080d28c61858a310db12936244863e949709042cb818a9493006423a8477097513ee18d831d09f6023a523c437015128ee1518a3b0872291635583da94870a841ca83d294831f944134a3f866a28f60f880a8947710e41e94a3986d20a8c16d4a3784e618fa51ac7070ed928ce283850909791ce63858738946320943b0c8050ec128be1b480a8945b09c41d64a2b871e0eb2514c38f04ea0eb2513c5370ab1289638287e094171acc3198a0b0ab5288e29685488e63206c398475f90421d7a4f1c9e30f8128861c8810f075d287e32c86cc943b25a43c94a1b8b1e04440c4475790361d5a50cc38d0759285e2cc86ce926f24dc00c4a158b3216544ad4a13850623aa508c4890c761acc2ab4a0f90d625340544a0d8b32163c4ac4a0b82220062504c53901d9243e48788530031281e14183b4940b26c42274a038d761b2a500c65b0d9d27fe37189fd93a61f724fdc391075d27e635a863e93ef1aac1d749f5905a1ff23b9c773105a1c924f9c095098a1c5c40d87ae93e30f541ec81f9029d27be35583b08a9b1acc2a6863e93db177c2ac49eb930a115a3f1c7e50fc527a636286390ab5279e2c886cc93cb182c40fc81f13c720843ef49e1883a11424efc64f0d2527764c187fe93b71a4c37189d993a61ff24ebc391022e0eba4d8c6e5136220aa3f6c8170fd91df6385877c93ab196c31e49d3905a20aa4e8c3f108a9273e09583b4939b1fb44e5c817106127261c583d6938f1fa432349c587220e3c00c49c38be6182a4e0c20b08ad26fe2f686e28f371e6c371870b106d26f64188777902e1dda4ddc8311373205c3e749b78a6e1ae24dac1f50b7926ce14c8646936320b43c849af8bc2176426b47718e161dc24d6c16b0ed31da44d5c8210e4d202e35186db101626a6416881c934f1c243b749a5822214e42ac49a38ba21b6a4d0c23f01511c3e40586a280c30254030871510321c3a4cfc12907652676323869f0789266e04483248e3b0254381871c93331734305499784ca0e824cac2550559264e23e8548932303bc1d7498f86fa1b7c1d187c792da208a384c7090f8d26361be83a2931714b42a34989930a11424c3c4510db626163c989839042207a4c0c5910d9525fe29d86b892fb20b43f4497b905a1dca4bcc8170f2925de00280950dee206c38b46fb800a1be637d86f892eb0dec1d149738e161e6a4b8c8210f8125be00284c50df220543d8496d8e0a1daa4b5c773078525a6410876892cf0ff41904229847208a4054496584a20bfc269c4d30031258e14c83e50c8e1a7c1e049618912155a4afc3df11e925761ef83e710f5) (ReplayFast.packedGroup 6 0x145c57984ab0a86183a22ac35f08a92f6e1c18b1297b30d442274bd793a61b925eaca830f212f4e5bc860a97a3005c00a890e979f005c00a87f4902f005c40b4bcd8b92084c4e14bb788462eda5e5c017002a20125e4c2e112ed2f1609f8bc4978f1dec3e9856a978b05ac392897b13912f0e1aa869a978315cc4474bbf87ca0f9c43b4bbd8c7e18f45ddc4f3092d0b8e17183f697732b840b74b0d961a113a5dbc383052a0f025dac1f301ca054a5d8c08906352e3e357855896f724e44a7886d12ed2cc61a7867513e51c6e147871b0789293e1b68365171d28261c982f304de0a8412d86a707b20f540a5843d015201b41b682d2828f04440a48147030629fc03680a8927710cc49f845f06ce29040a5893a927f0dac22f493b87260f4c1eb86a5080a0bcc153493785e62e6c00b493387362e2c00a492f87362dec2f181a3002a1b44203491f86f6206c1d188fd92d21dd2474c6310d71234e1cd839909a122ee1bf83810df5228627b84f30ab922161b3836f108d21763558a4e90b30e6c5044147873614e40a381a901d9211e52380a9033e100a41fc399081520b6357855a90431adc2ae481b86f60f0a40cc37b0781205e00a880e902b11d42ae481385e20bcc3d780a8806f00dc04747418de61d041364811924a0bdc006892505e60bdc00a87f888ef142423b401990de0062406c83b1019201643988049007213c40147f990ae1fe23fbc84b0fed203e43589368feb20fc3fa47ef90861fba3f2c8470fc91f6e43087da89af219c26b478f80821e3a235c85b08d51a260278688893b142424e47af90ce1eba26bc85d09ad005e00b84d6801b003426b4015802a135a00cc93b003120364428018900b24fc00c480391fa00623fcc91f00311fde47480188feb228400c47ef917600623f2c8d300311f6e49780188f5f24cc00c478f90b20062268c4d1003111ae235801888f311e400c44c98992006223ac475003111ee23d80188e031e3c38047838f1e1e0a3a2c78f0e891cde3c78736898b1f6c26240058fb600123a4c8150e911e7640d87ae8def206c37b409590320252197c79d065d1d563ce87548ec71e743b14765902e1d923d3c8170f4d1c7e410871e8e2b208438a478790421e1a273c7e509cd1f4e3f287d28f531f943d440bb900a02ea3ebc80510051ee640287ee8e3320b438c45ad905a16b2351c8110d451ed640986a28ecb203c351471f901a1a8a334c7f90cd11c663fa86688e2b1fdc33445ad8fae16b2273c7b909cd13163da84c4865f1d9419740bb8e3e02ea04ac71501291bfe38c8094800b1bfc00247018e020012250c57909412ca60228b289357195c4d547ad8a021eb256ec00d15b9111604c844495370e4c54d4a9d88e62cc2505c47b14150186021806094c315dc5d8447788ee2982528c39314a126be46089ae952b0e4c54a4a7f872629fa4e4c38315390a7e023829e828b01140a2448388da120a28fc5010a3d265635d89c8892f11d424b4079809601e203ac04b00e901de02580768a4f141c29345298a0e14a20a7c04d029d054e02681528d130cdc4ca42ab809e0aaa153c04f054d0ab602782ac8a1b1434344468b8a1a1a2a2ffc50b0bfd127623b849c8553013c1544151809a05420bec04b02f92b1e0e38ac69747142c2838ba29767143c34c4bb18a5a04fc2b44409881202525b3c5d116cd2ebe1c0837f04d21bea5d6c28f175704fc1e24ba98d4e190237bc6f70009019603282d2974f1e1c410882e974b0b7c339831c974718844a84a9f80da2a7a5d0c82907f21e2e3ce878a8f0b20b43c24a3f819228fa5cfc63304b51c3e416870e973b0bcc2024b9b8da210125ccc2f504b52e5e08486f98332001437c87328ebb0ff418d470385d61314381875c96472c8c1d14b9589ee13e41904b938db61f1c1d44b91963a1b6a5c7caaf01520e4c026804f07a52abe48a8aae971b0e4c5c5c6d105ee10125c4c1ab080d2e1e13f8324970b17ec2fc89f28e771cec04a44a18c1212842b3421d812a087439dc71510321cea5c1c27f0c852d9e0838b669703142c28386268ff70a64325471b826a061a204c7fb0e35100e20486b108052dfe33986d696fb0dec56c4b7b8b6616d42034b798be624625bbc37b16cd2dd61d28b738ea20af2537c3d707aa052c5374b7189e213ac25a4b6f887610e4054499786f6265a4d7c8bb135e224a5b6c371145d2dae03680ce96d314b42b545eb8a2e1a6a2f3c5eb0996179a390c06b0e412d9e3b583a2955f214c054476b8ed62abc36d49cb8bda1dac4e586e296cb09bc179831a96c70df41d34b618a6617bc2b34b5f811208c40eb46f390321bcc00247a1902a1e825aec3290d2512fe2cc865f00e612fa5adc7cb0f45289630587cf944a1f3a0bec0c3005e05f403b4b5992fa1d2a4d3c3a3134e151a5abca530d992d562d0855e96a7173436d47b78f6e13125a8c38d07652d3e37886ca969b0a3c1ee4b4b82da2b8422b4b4982de2d1e3b483a2968b0dec1e24b438d52155a5a0c5df0b0e157a28cc519095128f61ec83d7067628f259fc3d3058e0ec259ecb2f15421b6a59dc6d115912ce635b83b2966f0ec435b855a966b166432f8b3380e612ea598c62d0c5e25ba597c5c70a8d2cb62c986ce9637014c58d4b2b86f60e82594c13b026e25da593c37b07492c961f683a89647)) (q (ReplayFast.packedGroup 6 0x19243f987f10efa1f4c56c86a10acd344e244863f185f1acc2ad4c258b02289453049eb93d61b8220dc87f122e244c48688510c9e106c48586591222017c2c18c2f0ce619f433d8675119a32f447183ef020614b4616849b181617ec2fc879d0f6e30941a683610e2d32f66068289076a1ad41c8838f0c8200ec4874c2f8cb224442c1805f197a193c68889190a5a126c6178c0b18061a42688c5c70a2e17cc6784cf98dc627643484cbd8dd624642c085c70cb22444643c51709572de4678441b8c9e245c25589190836238c32c891100be0d7c1f88913121a214465e89730eaa1dc437e844f17f2321c5f24cbd8b06244c4288c2c984b017c3aa870b17f232740b5826902721c025adc6230c5217b4287856716b612a220dcc250c9e1964488805f06be0fc4489890d10a232f447b829905821d3438389830f2e1b6c36c8cb30dfa113c2e186750f3a106c20c8716997b33e467e88cc984b0d7c1f8864f0d7e1b1432c891100be160c65e89730eaa1c2c3b88abd089e0b0447b8c25081e0a3c47183d506f22f9265ec809106e1a64371850f1979343e36c88250fae1a4a686c7290fc112ae48b84ab1a1719644884d098716303c1d782751915341e36c89dd0d21341636c87c7074133e624d857d0cfa1b6467c881d0d3a340e4be86449a030fa45fa4cff871605b40b7813501de0f64670828f04ba0aea67ec289181d335e3b58cd699f716040ab47c18f8205aa06cc3f901b21cde1fb83f90cca066439b87b699f319f458c86d90a1e207431287cb0bda159a596c65916592c6633e8355163133de32c8cf58b2629a2679c7d30ef533c64ff860899df0a244fc8c0c99db0ebc1da8391071e0a2414687e499d722545f087e499d32264092880299cf228c672c1250fb5288e2bb8a2299c7044c1d94ce187160ec24e0c35f1381337e1f483f111f133761c8838f1009336e2bb898a82af171c29685f3165e15a40ab860a97eb109c5fa4c138716303c1d7803904ea304a66ccb6f08c5335e1f78c6e99ab16045974cd38706109c5f48ad88847109421186fe99a31f0c2a24cb7929e32da4cdc36f133533361af869299871bf46614415882a33342284ccf824a044c4074ccd83b60fe264dc1dd02d504ee1c1813b1935332e34e864899930d343494cc7851e0f52662c79d191e1b92661c34b13e6080c210845086970d2c20f844e998317ec4f94cbf8116075a644c3ad076a0e441c78c88997b17b43104ca7994e117a65dc391101932e621386e4996f21b449c89f28dfb0d7410a84568bab1bf42ea43bf877e0fe20f1c1e307f132d64558113024a0062659c5cf0cf61b5a658c38b151a0eb4146828904f21f940898894995f0e444014cad88e211b42a24c7198e2120a655c7bb0a3d32a63e5856a994f266c5b74ca5994a1bec133c05504cd329612f82910579328e10a86fe994318cc23d4c9f8c66190201fc08b007d327616182490581326e21283c296132c2428f4c998432114264bc41706be113a64ac50f0c41205e4a6881699270164104816e99230d541af88ce991f10bc2168716991b22ec3d84c8b82263226092890e990f0dfc1c082690df630c2642c059042a05ba108c2110c1d320e109845099030af400f82c098ff044c092880c98fb0a2446e4c7b808a010c0b64c798a021a6263bc7e30c1931d623c847b0d7131ce28085050c1931c602a802b05851d1e01586f70e8d104e1a58413089d31be081898c98db077c0f086e684431cec1104c6b8a0a1b8a634c47108e61c3a633c4290dc907de0fb85fe98b3230462c4c6590661ee43224c638eca20c262dc8af1452316c1c887ef18c3049462fc2870769316e1d683af050e316a62ecc0d115d316e08987ee98b3003400b80150fdd315e20b86e489570d7c1f882190956115a582c38b07b22c144f84c558dca103c22f4c53801604c2628c9d3189d17ae32b85ea989f17cc3714c4d8be6276e32989da989727643494c4987e2301a623c41717b1205e006881695fb105c57e4c4588d2118c21d8a409887103c3724c41919630fe35d86c897e724945f94c3d943a113a61dc98d12d21e4c61cc41708a12f3e0068bce986f0114021816a986b04e437d4c3384ca2fe256dcadb0dc52a0654087909863107c21086fe985f126c3fe88010f961e9c2b38c03095130b624d852d0f561f543f984a9094e159c2b586450a2212042fc8139153930ae3aa870b184930a63c889d3184f105c5424bf791de2fda612c38b05860b0412e828f07620f64077813502d5308e1478c2187aa0f640fc8c1f81ba053a60ec219041622aa60dc903002e003400a880298331f2c3924c178676305612782a6900f1f8c4034c1382261fe2608c33b054d12ae3cc87e30f2a1e9c39483f10955303e1c583ac981b0a241d64c0b8dc626ec2b34c09882e2812603c417180b0d7c5024c038bda143c3124c018f4e20025ffc8370efa2b6256dcadb17fb1e9c4184bd1801a2f425e5c00d179523f647e83a497f717c42fb89f297f3017c32b82c297ef005c00a800d0fed2fd61c18bf097e7005c00a800d0ff12fc65898bef8eee20c45424bed884e0e0c1f48beb97d22c4a14ac29507822fa64de86e497cf0494089880497cb040c1d14be38bda188a5f0c39102260eba5efc51313e52f764d88afc8a8700143ad82ea895708642c0805f0cae) (ReplayFast.packedGroup 6 0x7fc2df8df50d6a0e5c1ca8add121d37d64f883d9022a03940e84df38d6a0f526f3c6bb0716379c1ec4d878a2e36cc6c387dd0fc21f2c3d3856d02b212a26f7c65b04fe0b526f5cdeb12161bac48c8c6510fe1fa435d8def11c60fbc45a8c4f105e20d44b889830f521f4c3f18157122e1b6433e88cd06d6196c13f86cd05ba163402989110a2e37126f8c115024e243a6f7cdeb12161bac48c838b197a37b436b85cd0b8e226c4b589169bdb314440e4999841a266265ec6730cfa32f44664deb98ca21fc1f688e3181e319443f83f1116a0fb46f4c28311c5379e632838b0d76214c4f880dd050633826f2c6d91bc72f5c40e4d819b021f7a6f0c65b06d609fc16e899b0c8600cc03b4ddf8db21b6c65986750b86330a51aca351a99207e40f86e09bbb260c36c4d99888e319443f83f106be37042274a7594ea1b62632cd990dd6242c35d85970d9a1964488864f0fd2214448689130936196c45a835f1a1e19d46ed867b18022e1460586e30d3a3192600c05d0a36371460086989bb7107c6ebc297139b1b944e6864a9b331fa448c8d990b32164448889170b8e321a6e7c51719e13716328849b095136de29689190b8e2de436d881d1046209c3e587c30fc6128625085449b471b5c40f86088f9f1f3c2b34d998d761b3432c89111232371437849e98b7e17342ac811d11351fa62b886bb0d9a196448887e90aea245a3f4cda30d7615c436686591222193c2238dcf10fe214c428890d1226375c33d86750cfa233432d88b506be126c6ec88e307d627a46e08ddb06961fa4322851b0fda2e146cc49e99b6e14e408889e89bb71a743158da30d7615c436686591222214c6eb865b116a373c43f867d119a376447183eb09360d7c33a867b0ce6193c223891510a2243448986411b821254227834b1a32103c1eb83d5026a05240a5828f121e192c15287f101521f4c0558b850add376609182891a81375e327865b116a0d7c6874dd58c021bc26d1c90b1baa1bac6d189189bab15c46e9c6bb143d373e35d85710d9a19646e74cc78eaa331c1604dd18cbe373e2be891082c7207441489d312e61dc437e834b1ba209a41308163074622ec37f8c3118da11420b1c0f102c61bec6e74dd187520e8407f81631176373e61884509b9b16fc36d4dcb989e24626e4c1290ab1371e62184609b87370c3734dc58c022ff409a8b79093615e46278dc3937615b26afcd5f19c137063cb87d70f26260c3c889d312160d7c35d8851121a244c36c86f10db6139433a86530dca1a64371841f084216944f9851b122236fe32c8dbd8b261b326ddc74f0f2a1d344c18dbb16a624626ddc5890d961bac4e0890a8d371aec34d49898db210744c44bfd8cb224445fe81ff048208cc48c889b0af2145c2e6860f1b731f7c696c9830db52ff6488849b0c9e2ff42b885970b22246448b85170b8e2d842548053030603bc5bc8d6c96c3245c2e3852d1222126c327885112261e8c3d287cb12fa25c45b48b61165e1514069847f005234b25fec49b1406062c3758053123215e428b84a917fa313a6dbc2770516243a6daca4108c136ce28b860c9b631f9c4b984569b5f20c43744dad92fa36ae24d864a9b53322c1d7471182462a32042c0950e2202126d3c18b1b4b063406e81529b4715e44884da198a21ff24f1c9e30a89367e29685669b3b046c1d74d9b8d3a19126ccc8310dc5365e2458ab697bf14745ef4d95827e364e2bd8b130d4215a26c8c9190d7623dc6c7c41d1b1b2f5464c4d8b883a242a6c4cb790acd361e30687dd0fce1f2c3b885670d420e8a6c2c49b0c891fa63f486989b07145c32b86989b0325c42a34d7f981e238a4e8c21913a11fa63f486449afb0d546264d7b96f218226bcc6451aef1fb466cc831189d28be6ba8cd916de089c51784609aeb08dc1b884689ae703bc6b8c1031adf2a344714773878a1dcc0b54d6d8a5a151c2b38d6b92e21f326b4c76d0e0e0d541614d678e121dea48fc103123d35963aa8bf89ac71c3c3b34d6186be2af2586c35f083a2c326afc11f021e243a34dc5890d9515fe2e485170afe084c34d4d5d8936302a6adc65305320f1469086469ab30e3c58a4d57841a05a26aac63d0c861a9c2aa86cc99e7126c6794d53883a23da6a8c4f10c85353e141865b07621aac3644807850209c4487469b8c1e201c34d4d4d87e20d7c5fc4d4b84ee0a2c2694d4992f20b026a0c3b1166e0e441c78d409a8f25f43244b039606115a5e9c9190ae22f4a6a2c6b70ab1350e2c7855a9a83125423a46dd8dba277434b4d3f840e1142583c1ff160d34f632f86cc9a771f5c3cb4b1d81fa174458e89a29a730d6433e8453130a1b62609cc13119d34de5fb83eb18b134ce07f8a5f08ae007c5dc4a6d866e34ca010c01f004229b25cec399173934d61cd81a3080d34ce12a82fe9a630dec20e83c29a5f09ec50c44a38f221e543cb897d0e521f5c322816f09461a62553c96912e22a9a539c39314e534b654e86449a570a3c3254a6d94da0e92694c38b19c226541ec824f08720a9a693c97119b534962c586b71a47177c08e855895b30a6456c864b1a431ee43bc4d1f905a13c45c740f980aa03e40b74d1d8a6614d44b74d1b85fa096a68cc395072e11d268bc13d027225da68ac385070e1bda679c6551a2a1a7c34e8ad919e6159a68ac29907ca))) (q (q (ReplayFast.packedGroup 6 0xa643e7c7b90c951f164c187cc8aff1f3c304441b8f721f12002c005187e342c64088b50afe21fc02f8bfd0d76106c47180050d9615c461f864f1a1209e4144828d0c72243c4668355162e242c1f88c2b1012333258bc41b11c60e2c58b8da911352c5e64088b506aa2ff42bf887f000a106c4718c3f0c9e1aec3658cf501de35cc694891701ce16242ae89190b7e145c58b4d09883635fa67acbfd000a30fc32786bb0d9633d448b85891232145c2e68b1699eb2ff42bf887f0ba233263708cc390461f0c66d4bfd88362d8665e88e28aff1aec20d88e3000a1b2c2b88c3f0c9e26042cc85971222246428b849b16c2129423e857f0ce619f44668289193e357a2bfc0050836238c35d86cb0b2e24642cc89111302245c64088b5187e193c661817502362ff444d890b06be15fa661c41b1add32161aa8b16990300146494c658cae0d7c2be849b0bde30046ed8cc3170a1e6a588c3ed01f6082c5888b24986b1aec4c04bd381de16fc2ac4bd1964a0e8407f88ba95b71c5c37f86f7146b22ec07883a2883728d4485841b122e001435d86cb0d9226042b8858d0b12193c43f891112320fb410c849b0be6361a51ac005122a214c51a8adb18c928d651a88cd15b7106c48b80051406162448c858d122230fc32785170cb62c6445a4a3583fe106c48b80051406162448c891510a61fa444d85cd0b122f4a3f4c237044e2dbc6da441b800a1fa42b88c93116a32042cb887f07de2c8c00287e90ae22f444888c93116a32042cb887f122624344288a35121630fc29e85bf0ba2226c11d841a946b017c081865707da2c8c2e185cf146a30d456d816b04c209a43d88c851a2e19d470689dd1991324e35d8c8b8cb61b2261ac3ed0206017c51a8adb02d609841348c3499032f4448887e90ae236da58bcb170dc1319662288cc97a3001435d86590d912c8e08186db1052208c3b887c316452b6e393872913061e546ef47e9800a280a0abc8230db1001600289110cb2055c48c800519ea24423a1c71704d209841c086f6800b19440ab89190dd6242c5e888b50cb62b6c48b852d1bd6319443f87e910a2243464088e319161b6441488230ee21f0c5658be515de0dfc1c08481000a1d0c13683591a1d322e339867d119a09fc321863d08fa18ac24d8aa70fd61912640cbd1116a2b6c48b8de7051e0a8424d864b0fd60a0c4c18ce10db6322c2e8889a97a32b6c48b815712321bac4858deb18ca21fc3f486bb10a22434489835f0cae017c6cc840f17a2238c1c58c2b07aa20a41478d491bbd2f460ab89190cae2b6c48b86eb121637ac632887f10a224344898c81105237046ef4adb97a2244456d81571232162429e86eb121637ac632887f0fd21aec48689130d9a193c32d88b506be017c6cc840f1926238c1c58c2b07aa20a41478e0d0db61b64160867b1b761752649c15712321bac4858bd11222196c45a8d990842107c3278adb0a7a37ac632887f0fd221444868913190220a470686db0db219ec66189f30baa1e5407d8729192532063aa870b12e6055c48c86eb121637ac632887f0fd22144486891306be017c6cc86fd0696353464e84210e2e09a468b86f701e205aa5e8c157123216246e94adb82ae24642c48ada94231b6c36c85bf0ce6284256dc7e90d761b3432c89110bdf14cc2fc8d5c82af319443f87e90c022de40ab85c10bde35cc48b8e011b9e24420abcd7b18ca21fc6fe80ef02ae35c448b415782ae242c632887f0fd2378445a8e0115b517d620f842113e5055e7018d090f2e1f5c2fa81570c06171c48b86bb17a222d454889110ca21a625e8c6530d31055e2fa8d090f321f8c3ca874f1af6380c2e08dfd01de171c48b85bf18ca21fc10c8157051e37ac3f48df11b66004c150824f122222d4670858d0ca6238c2af8559190203c429b8bd08beb34243cc87e30f26260c70185c7122e1704632887f043235ec0ab87e910a22434489835f06c622d470582a10bea37c2684ce030b8e245c2e6889b18ca21fc10c8deb0fd21aec22b835f06b222d446685f31a122a4447189110ca2126c6c34e038db6209c3f18e029af718043f485cb0cf6144c36b88270fc635ea2f7c5ef122214cc3f48c4f105e25c45978e01122d17be2e085ef0fd2373a6fecdfd116a381c48b86011bc21bc2548c65f1521383633a86d89c172cc436c4df18c1636cc488858d1be137863008c6510fe1fa45bc86e3105e20d44c187e30db22664339867d1136233432d827f1bc2382624486429c0f18043f4852d165e1efc702c9d31b95380e632887f0fd208644e14df18b7e173444d8df10abe15642458539121d380635d8dff8cb22a426fec5f31bd637f46fc86d89bfb214448689130cea32f43d888e30dc620dc3b88baf87522ebc1d14df99bf6207259ec52d0b8e2cf25e8c91510a22434489848b090a243c5e882470cc625ba582c52d02062cba4f2c9e50db5055e0ab8df9122e14b463286bb0c0221fc3f48853160a2de44718103165e1efc6fdc9d30dc5055e0ab88b518ca21fc3f4865915b537e60ab88b518ca21fc3f486bb0d9a163456dc91100be126c3008b7915b536e62288ae102d92f4e6dc8bd29bef00bc01c82d89beb00cc01e82d882af1aec32d86cd0c02319443f87e910a62de4627882f106a25c43e987e302ae266448b889b0b1a244428b8db30c12) (ReplayFast.packedGroup 6 0x1b64136800511ee2074414897b0e16206c0b5880711c5214e25588b51912214c48a837106d202a40ff822f044e246444d89e10b9a2de44f24c89800a09b469388f7027e24646448d5c9a4f322413686eb1aa611a444d81ff1b32245c07e85d102de349c3934d99895622d46c8c5891ae1322625588b504da15c44f089191ba22f4a4f0c57b04d926b62e3858116451f064f0834304da001447b813f0aee322448589ad11c6201c3e088070a5a09b466d8cd50ba2246444d8d538dd608ec2344807895622d407783b5075e0e4440349ad8aee04fc1bd8103135a2f92644c9e104da15dc00288f7027e12ac45a8359119a354c48f88e304f6322444d820b1b71278648b89e11acf245c48c85891b122f4c366890b0d52359a6c4c4ab0cb622d26b3c00511ee09b448b89190b1210745f588e317ae09b43c8881d08a21b6c10585bf1b92226a5f5c37b17d527864f0890b04da15ec00288f7027e18041a18d5d9aba103c22f81ff02da31443924bfd8e1605b24f0c601095622d41368d911522244413685850432001447b813f02da1ca43ca89e096630d8c33d8b3097a71bac36742b5856a05aa508c3a317a61b6a255c26d000a23dc1f482991b1212ac2b885930b1a246448b852d0b8e04fc50888e31ace0f141bc8d990f7e1f2c5fe4d999322151a6b3c00511ee09b425585711b12164c2c68917027e14b43bd87d317fb2de42b44a11827e0dec5828d67078912ae50888e3095619646c444ab97fa242c36684ab0d9d284600288f706f6362414c826d07d2214c24e813f078a1dd44b886591422245c29681030aee15243b98d9388fa014c25d4d8b8dd6372a508c00511ee0dec14c826d07d20f143ba89831422362600288f7053209b41f489111b0f19546904d7f89021522690c13f0afa126c6bd856b0d421a741e28d210c9135ee3ea87d10efa1ee41e2869f0c91357600288f704da04fc48c8b79150a20dc41a877d0fa6364a685c219150a05b43858836999b1a842b54c818dce27f43054c4b827e126c5b440f381e6040437b4b398b8627ca586c129167227b2250cc4b0dc909b6136890b000a23dc2508b17116927a61f2837b16191c6e1bd83e512e61dc43be8d0b089d09b613689110cb221fc13689110b321b3443f826d1222285c3758919000a23dc25088b510a2243448986a716f20a643298c4f106e20bc41987710efa260c3dc86470d3e18b425588e307c22064216842f0e3619cc31e825d07411c6e36b8cf90b822f7a255c6eb16f21aac65e8c0d13b60d5446644a189422464255871b197a243e6f686d68e3712ac36d887f04da24442cc88e3000a23dc40e882913a625cc640890b07be1c6a255c4a1123209b4488865f10fe16642e3891713d21aa436644a184da244443f8a7d0cbe166400288f7199a1bac485841d094226c438d44a184da244443f8a7d000a23dc375890b083a197c2558af884db21fc48788b504da128448c85970cb6333600288f70d9e1bac48583df083a238c36684ab8d4e35fc6f244a18c0215e425089170b223524354851713d212aa250c49b0af218042968b79181509b643f890f116a09b425047c58f8a1b6a250c00511ee33342508d870db220746bd89d31aba242a6c3cccd0942196c36686a71aff19cc33e88cd04f618f26bdc8250fae35fa250cccd0e3612844854c818dc635ec500471b91c6001447b841d089e114432d81ff06860dec5eb876707420e8c12e80ef05aa2fa438d44a1999a128448b865b0d9e1b3437586a9123227a46404d718dd62802250c575199a12826a4c65b0d99128632d86cf0dd636da136c87f121e22d43c887930f2e1e643e589d312e21f5c3f1826d11c635c44858d7f0ae2165c2c88d491232245c2e3852d094135fe50086eb1232145c3288cbd0d2135ee3758b789ae3001447b8d5d883a1b926a4c59716f109b600288f706f61e444bd890f116a21fc1368819078a04d46a48d8b0f321f8c3c989830dd6246428b8d5d1ae2245c6b98b53113535ce119811d030d35c63c98d6f9306357e2e386da9abb24642b8859116f2245c2e386089aa700146a9426d916a09b46a4c65b0d9e33362b88ccc9a8f1aa42ad426d800a23dc1bd8793121a244c6a3890b0dd624644c1896907420e8c36c8e0d0db6009c12485c104d9351e00288f7083a26c23a2c5c10db509b633e867b04da1d143db4d298db61b6427285c10f61342e1e08d0985620e8267ac37b1a120f0415883a10ece25b44e9882319e934263ba8777130620c467ac6db0c0a1b9a666c5970b2236dc48b490f921e21fa643c81d0d3a351a487c90f12162ff600288f7162f10741f28c04921f126c32a849f162e243c48b8bfd123215e45bc8c8713d214ac6054c87893e195424d8b17121e245c5fe8919190315e46434bfd855e1bac12089810d522ff42df85d7190206342ad803300f2026406385ff0c4d320600288f701de048c47183e116ed2ff600288f705321564077812311c60f841bd83a30ece2d6e4be864a921f2c5c24d8655000a23dc14c852d0aea243c48c86eb04822ff42df85d116b6188c44d8053031a292c08681fb02a52ff62ba852d0936302c32585ed0fd61fc431389710f52143c2a38dc501de014c0c6490f8aea14b424d8601121d2c5e2b885970b22245c296849b121f243c3e88d88921f126c32a800511ee)) (q (ReplayFast.packedGroup 6 0xbfa5e9c65f1b792a4e0ad865f1abe223c2c98bd31526220271fc69313ba1b5a708c41f0dc9357e6af887d0d762a444468d6f989e35bc4174d5f9abe056c4ae8dcf06d638ac43c4d5f82b620ec71f86a70d521aec24e887d12ba373c6af888d0b1a372a6afc5731c22357a71fca91111a38fc6afc81d1abd3906241879f0dea18b43b2838106fe1bca71fc60115222f04446865f1c7617cc3e589d31c7e2aac43e81350dce103c1eb8a43072e203271fc601152222345e08e109c7701ac14282dc9c0b13b42944d81842617246c0415b82b638144478e398b2638de3ef8d3c9c0b056c41d865f0c023814446858d15221b3c24e86a70d52372c3784e058a5a15cc66c87c3165e03bc65dc3b5075e09c41408cba9ba3255c4558dc18a5a2c720adce2302b6197c6e888f91c7a37044838161120a2a443558e369ba3056c32f8e391c760a0c50c8005084e38f46e88a55152137466e88e05076a0eb41c78cce9c7b197c7194e059152255c1068e049c77197c4938df10d560eb4138828113ae1fe271cc65f1c721f7c6f84e398cbe056c29e8dd11c6605842968b1d115638c65f08e31003228b61c78a2c9c6304947184e338b262f4a0adc3e702b638cc35586bb120a38de1d682710502275c4014e339522388c4824e1f81fa387a0adc3e702b638ca71ac9b108a538ce3ef8d3d0b26388c483415b82b6388e1418c0e82b717cc10c857707ce056c44c8be11c460e3c4018ce91c630a041da4e2391322f841d683af04e233a23efc6ab14b505862f9815f8a5a1f7c0b0815f1c462cba0adc5c902b51f7e2bd85c702b7182c3ee87df0f9625c4555815b19b538be0778a8c9c5b236c715cc4f0cfa29d2661ccc30db538a60ae845e9c4f0e541cb87f89c4b16042f98b051c4735ac5554dcb8cbe122454c8961097612d427b80711b9538862ac8557022e11d270fc5d1163d387648283e311e1386e47983e3120d386632f8c3e9c2f0fb44934e15915237862f98de08bef17dc3734d819b02182a709c9f5055938462f987cb13a62aac1dd8a849c1f257443e4e078be6313c417883513061f8c36b868f0c1138164ab88a90be617346404e038b9232026f8c6cd1be21b22631cc630dc9380633e88ca9b930e5c6e44dfd98a21efa6e4cb6f1b9137c62c986f09bd723bc1f689249b7736ec6e788f89b770fb46dd4de98fee0fb43fc4dc99b9202a26f3c72d02cd37862e6820d13c9377e1c18427079137462b88bc117a6249c2bb888097832f042bb857b12ad2f065e0888c9b9f23941f188809b972f4c2944dc9829a0f5a6e0c57110fa23e45e9857b120d36ee4ae88e09b73197c6dbc07305b936d632f8da980e20b726d0c1f3029d366607f805702dd2ae655c86da9b1701e40c54d8985f2096a2d6c187005e062a0f2c6d91a1e20742248bd6828b274c3e585f90b5a15bc37381e5028935e66bc88b707da21da6bcc3eb07de22026b3cd5d116e0f7c4594d5d87d60f8447c4d53917a0fac4904d2790461b6a665c5d119b532f616a80c505b1322633e8ab297fb041c07d888c979f084c2f98bab8b9a27925bcc3ed08a1229e4538bce93c7278c3044a4586be0fac22743d3948a0f4a5b0c49b0af217cc6bc869d1815299e02f858502dd286e19c833b04b5278613c8a2a856b0ad41e24989851e0b4a1edc37106d22dbc054814b07b5246e0a48a1a92271ec42e2c5c50db524360a5818a90a306340f781888f8303d41d144ab81ea1bda0aec23702b909b6002891a82bb089c05441599996159a002c00511ee09b40ac83e311c60f9c48584ab116a05741b589e1119a19f45fe415d8f82103c0ae8851105e001447b826d02b20f9c5bc4851800a23dc136815907ce118448547c1800a23dc136815907c6238c6f18cbd0db105764c186d9000a23dc136815907c62d820acc4ab116a196c3e08053095622d40ac815d121619f4466836b14cd05760ac87c104da001447b8851121a244c20e815d0f22207455e8c99155a114436d8d67040613942e18e0a82bb001447b841d0f82014c25588b512f605741a18abd0f2625a44c4828f05b209745d58b2b11c52eae25582831169262600288f704da04fc1e3415d800a23dc3e08053095622d416e82db051e20646f44159800a23dc3e08053095622d413686d9103a25ec5d5834305b60a3c0ac890b083a26240ae83c682b305645fec6d9103a1bac7024bab82b21b644148973103a274c00288f7157a2de66c5890a82b3001447b8159121610745eb800511ee0564485841d0f82014c25588b504da1e4455e8c9908a236241a18d6702ba0b7448f8de882b312ac45a865b02b2238c4f084ab116a00143e0805305b627d4156833b08c127861a18cbd0db2343c40e864f0ca2274c36789110dc6164c5bc4159800a23dc3e08053095622d4136837b13c20dac466867d1b121b6440e882912f61dc41d183a102b209741e2828f05b127863e08053095622d46c482db051e001447b837b0f82014c25588b504da0b7412e8b2b0ece25ec5d546798cf21b62403c21908ad1f0600288f7100e242c3e0841d1409201e40386eb1232368400288f704da12ac45a88070dd604fc48c89e119120dac466867d0f82362c41b882f13061b5c5fe86070d2d214e6f186d6900f214c25588b51912001447b836b119a19f41368463081e36243678571027e) (ReplayFast.packedGroup 6 0x3a541d789e119d13a560d78be11d2a0a346574e95876a0eb41c78ce89d2717cc6404e91811a0c82747c5c719ad3a36144899e9d172ac41d44e8981160c92657c38f195d0bee21a82fb08093a1e2cb86ce9d0b1d54161483f8da220fa741c5e30bb6306a740c2f1063539fe36981a7080d2e6e3358b9a99332a0464c4e7d81120c8273dc5cd042617cc2bc8c809cf317442968575172139de70783d504b60ce422046d598ea134c26886d48d371bac34d4e7584d2098437d473b8e76087a739c6b30c7538ee0368182985b19446164cc188de3302600c361180133ce1f28cf2923f0f8c48f4147801e051a68ec0111a39325e1f58c96941300445044d1b8c6a346a705cded0db531961f88c649ab30d8c70544a38ca2128a662cc6b19890516299814499eb0f8467a4cff8d7633fa616c57518590ad61f482b4998314146604ca587d23292600c65718012f7e2808bde9a2f011468b402182120082699c3ed1a652e162828b8497f714145fd48fd87c623f259ec573167934760098d5895bb11c468e4937873224da51ece1514791c863908adc962b004458a4abf99262afa625c57518952c162c08b048dfb0fc437e4d8787d2361a032c36d00c9368632e8da09b9f197471d4a5782aa295a68dc3991a35348e2c58d2292bb25746e74e4f9c9e231a667c129199d31fe08d8c7e979725545e5403789ea00da738c255054d39be329835f057923f61bd810311fa0f12736c13501de399a735c0dd031539a609a8e6783fe061a732c6a717792b0e0338dcb1585030e0c380c300f1398e35386591499394617b840a9c3b12242ad4d57827e15ec6ab44a58a2e19442524d878532361a702c09900da054c0c54dc98bae177400b4b478afa2d1c0b44d238d52348a6cdcbbb11d527061f889c08c1b194424d859f8f9625f46cd856a893b0f4c59d885c82bf057c7298e1d1c9e231c43983ed125618040aa85f30af6396432e849d0dc620bc41a897113061f8c7028273050a20147318dc900e212ec25c859f0a1e14e4678860d0b7e08342ae8115115937261428273100a0fb44958dc90d4e397c7284e6388fa122472e89589c0b197443981551b5238147318b151b922012731c6a7149a18fc4ac8e6188fa39760818a229b9321cc4aa8b6f1cba0a8c6e44e5f8ce61b62702c65d091a368470286429cbb1c841ea8e5b872e201272ccbbb129136a61b88da89caf049c4024e5588660e4c1ea406584fa0192729c15f11e91c8632e87209ca3197431d4e4f87de23d24c9c62b0d3a264c31f4205840a36ca51cc0a3147628e4004814e93e338544f84a39813601dc51c4e4d997a01dc16c4e4b87260a8c21e83d49b4717cc6d14dbd8be636ca0afcbbb02bd058659d83d682bf38746de8e4302be392c2b8858d02c223c215cc2b90d25392e6de8e430cb229a470e415f87de1aec32c86cd0ae216342f9815f1185390e45e83ef11d536f60aa815b1b7a05540ad81551c8629d653a8c4e9c8719cc33e88d50cb60dac13f82dd0c8600cc03b80bd064938760aa8e431c92056c5dd8e1c9c9323d41f189089c8f1184231836902b9390e71988e107d222c2719c3e307de22ca52bc15b1b76295c55f4bbb8ca22d8255fc65b1402322c1418d4f0d4e374431f863d0aaa2eea52bcdbb157e295a6e8c00b005e37dc6e5c2dd06660ab255fc65b05020ed41d6803b13f1295e6dd8dd10de236ec0ad8dcb0cb60a0c7218e3314ae0e3469783b11c8e045c55f85831b81391e467867d1b760e341d88e3311f2248c42a891d0ff204bc3198d550c7e13cc23e857d0d0e19442f7849b0cc6346c147864b0fd61fc43f689830f5220c43708aa90ba6331252bcdbb1c8638cc47c8005084e391c2c48a569c8f2afc722cde31345390e67187f9071e18cc1d8863f0c7a04a45dd4e41822e16726e8c2830cb60f9c6e84e3391320f9c44e4b1580262c52716c5390ab9387e0d181d49c1f0f640fc83d49bd737ac4454dbb9b76383c4404e1d91fe0f8c47546a38ad61f4c351466985ca19a270cc52d1c3d385e48383e712512afe48283e7124d207e2c28517103d2a4e55f8495152618c42f185db00193856026804f07b137461da8a2d075a1ad41c8863f0076200a671c39119c5207e10685cd103e183a6e5c92107ce23fa6dec92107da23aa58ac39516292a4e55f81270d661572435c53901ba15720f9c8f307da24a20adca9302b607cc4358dbb1b7a0f8c6e58bd31c39372e4278dca9b7b2a4c0ad886b1b7607cc4258dbd11e2372e2c68a91093a1a9c3548dca9b7b23846dac5f314c226e466c4da180d6123425c486b82b62a4c0f9886b0d762a445e9884690d738640f98a9310d62f4e2c0816090d71aec548886b072a0e5c4078bd306d638b25e9c65f1c7521ae35d8a91129a21ac5e9840f08b22dbc6da86e5105e09fc4c188db1abf19f436c4bd38d762a444a6886b0c020f541518bc11c2a313c0ae882f13061b6433e893f11b52cee0728da0908f385c47841f3908e1aec54881f2908f2a4c0ad865f1c3638cc6dd41f39526056c32f849f17a623cc4ab886f127225444a7886d07da24a45e0852d1ba207cc002884711ba0dac6f7827f1c760a8c1508db51b920062423c1031722170c2e7867d0db22acc411826b0f86390457741f3872610cc1eb83d505460a84714836b06e202a442381f31676)))) (q (q (q (ReplayFast.packedGroup 6 0xebc1d6885d080a00e406f881312c902d60b28925016a2c5c48140b582ca24941b980b511de30b41af860f0d760e2c15780a7014a303c1d78c1f0c4b30541ec460f8d761b2c2b884c7099a133c4538af1186a16644a8894d1286084c2e485171b62183a1b9c625140618941b9895102ca24941af8c2d016a23bc48185f3083a27c4445811b13ee1b2a312c37312a20594492835f185a189448185f3083a26ac44589f193a21e444bd87cb1b2926ae2cc8af48c4b02d447786250ea7046c5464625987e19641b9895102ca24944458219016a23bc1c585710ea6250a1b9c165124a02d447785070a16189411a888b06e6250c2c986cb0c3e1aac0e583ae86e715f41b981ff0ea70eb41d7825d01de26aa312c0b511de059449285070a162e0431285930b12165c4a1894d11160dcc2df83ad075e09740778d4d0ea6336a1b9c38b1b0e240a0b2c37317e2222c0b289031b0e2cb44a1437397e2222c0b28903016a23bc15780a7014a02744a88db51a0225341368a19071a275c4b58ee1048a0dcc2344165940605944458edf0b32059e57a895082cb02d44778c3f099a133c263815502ce25444f888a70cb2083405a88ef187e280c0b389510ae2193c35d8c2d1286017c0b285f311b236cc1aa8c2b0fcd27c61c586bb17c22a3460781250f5e093c4f84167816a23bc50182af0b26250c02f8166985b02d44778e4112a23b7444583f1124a0fa44818edb1286017c15781678d3625341c589430afa218c27f80a7013a30b4606870b06e611a40ff869b129a0e2c35d84cd014e133c263823b114e03f40b3813507b227841534edd9c82254476f8af1124a1aec1f289029db7390459689509c83390448183e91466222a767c11b0769390661f8cc7977619644a14165981e2a347708a211c8102d605a892502ca0fbc1f0888b12063b7c663895082cb02d4492816511162fc676f895114672eec4a186078cb2285a0b2ca3302ca240c30389510b263b6a303c9030c0e017c4a1858d129a1dce09f8e248c0f240c09f837b0ae23b7414c894d02061dca0b2c15502ca103c15780a7014a181c1ca8397029e0a9c1e94607855e055435d80a7014a0f5c30383d49467280c0aa82af0a12027428389031b0e250c32c877b896a28cc246807482cb05944a8877b11162fc44818cc795ea16645014bf197de3b5a57acbbb12851dee0b2895102aa02d449282af1262218c27f877b12062a1441b882f0ee2260c57a891506fa26341d08e0d1a5203c473a4af58d76029c0528cad0c0e29ca3bdc37b17e1059605a8925099a133c283850b098e3b7c4458af5198e240c589813f0ef62b9476789430b26189c0ff823b114e03ec0b280530cb228ca767c0b5124a3b7c445857d00be05b40b581ff02062e042c4894c998f02d44928edf15ea222c34d894d0aee14b46638915099a133c283850b098e2c747678cd6998f133426784c708662d9c453823b08c52bd615780a7014a0de41be837b04da240c65684330d760f5c303c14f00260a9a05aceb713d2240c20b826d0726103c32986bb07d60d7c05a86070d32331c404460793d2240c35d86070a3a146c4a88af51285181e1af83eb0ca602d468786750cf6108420f893110c613fc4f986071def2e14371460790c613fc204873f07d60d7c4988837105e25cc3b887551306115c1618c9d0db61714303826915b6087a05acd0f0cea19ec210841f1262218c27f85070a1602d44f98ef50d323bdc3718837105e25cc4c184570db607fc30385bf0c4a254277bc93110c62e1277ac7fd0ffe274c4c18d3b8dc6169436d40b5816202d422b8d3b0d313b7e2cb8ede9de704d42b64ef1883a3262777c4b5006601d2776c14907b13bae13283a89dd30e346ce4ee785122d42744c27d1d113a861c18ea09dcb39d41614ee382522a32770c275050e1eba76fc24117013b762c8858d11163b6e6c389429db3142404e85070b1a12d4519848b00e93b5e1f08b7c9dab029c1c5838f05593b4e1ef837b083a0f02768c3d901ba1eba4cbc3e1132d3b3e2df88a7047618921c3c387026e0f12764c6331d910cfe19f868a9d9b2eec46a4ecb97361a1a6bacd75148e391a764c27313a93b1e1bd83df07413b167078e4b015107a60f481689d872f5c3b34ec192f62df2570cae102c920fe41f8ec08ea71c243a9472b80be160c160872b02d530f661e83a89cab0f8448447698ed205a26aecd5d11ca0f944704cad8d763952655c5970c412a2665680f70ded24de08188908deb1bd4655483f8022002c544808d107e24da75dcebb173a1ab4008800b15121ecc49b4ec18022002c54482f31d713aee008800b15120bcc75d4ebf8bbe188275ec477096d3aee41f8eb984ee3ab41914eb79362291275ac35f11610cd60fa8a3f066a02a4062818c8f6709dc34287b29d670d7c4624e539ca621ea756c6831d59286e1bd8b12907f0bcc008800b15120e640468089002e291c31a883f0da207d454d844314360cfc18c86709d6324a4757cbbb1241370e46288bd116621dc2f9849b027e370a756c685002d3aae4628ea9977622f2753ca85120d3a9624581270ab5055e3e181569d4703ec1058a5e8a33017428c4ea1884e0f0274fc38d075d3a7608288ba9513069c36988d315113a6e2c689609d33040c2a34e9786c20d345fd4e95886a100a674c1af17c2) (ReplayFast.packedGroup 6 0x24ba499c09d1265051e04e8146948302745204a3f813a293a504c09d1411221604e8884802f027400b493b813a24ea51ec09d16dd28ce04e8a3e93d7027453749a1813a28f24aac09d1341254604e8a9a929b027452340a9813a02a2114c09d0451250e0e681d70b6a06b2498c08d06362e5401c81d6924b1a144924491824e12442af49258516124c3214903805e157a477c5570076156246cc5810b06251a460c0c7019a0b6a445c76b0741218e22d83d68f5f123423a451d87260f62284c651093615f409f859e894b126c252450784360d8c22b42118a3a084225fc233127d02d61408866814b03c407f8700813b255404e8925016a02944a884bf1b22253225fc09d124a02d405289511c7a250c3758edf111615f425f86bb120604fc306881d0e4a126c328893110c614b46258cb318161f444dc87b91062191432586e50c5a0a741dc8abf170a23bc02d810302d512fe05a809d124a02944a886eb1915029605a85090a0e2eec4a1865f014a25342c684890969029662788350fc61f4c41789711776250c05a85070a5a15cc2e38cfb0a8a222c23e84be813b02d4052828314aa111c05a809d12aa196c46c80a50f5e0a0c6e886cd11820b640c08df100ed230605a82831daa0eb205ac0b511811ebe0528955016a2304141865b07621ad41c783911daa1c843d7491586b20dca46cc0a5071602d452d88c08a1705cc16942078b1a344a053c49b0acd0296052891511de111c05a88c10a0e142c20b8c57105e28cc4c181ff014e081c36d89031bd616fc4aa8cab098f1aec24bc6f1191502964f5840f083a240c1c98447016a230405286d9103a255435d865b1a920f5c6f88571026a18344a140a5888e02d446086730cfa236413f8af114a6190c0528447016a23043788c9312a9029605a88c1014a131c4aa8d4907ae37c42cb8589029e002424b4af1816a230432d895493d727ac3728a3391de111c05a88c1106e25cc22883df1bd625544bb890293d723bc22380b51182029c48182071bd625544bbc6bb192635242cb86f0840f379410384ff9bc61b6a103c5bf03fe24c443184ff12ee081c30285c11662276e540844e92ef19f446c80b5118209fc33985070a1625445d189551956196c2c985891116190c4a1894d08fa1b94553882e814f07fc05a88c1014e131c1db897712a225546f186d90db619cc33e85bf11b22e8c13f865b1d92164c2c48643055a37d424b4977888e180410c86f1111628cc4aa48a7849225da05ac0b512a91a4633d85d30dc117c61888404899f08cc22f44cd9d3a0ea20b2ce75117603dc1d14163811604640eb40b582c6240c0b288ef016a059e5f48ed6816b133c3fe874b02ce0594477816312060f8414c8653016a25441bd893110c610b421784cd078a356c3bb862d10621b8c2f88bdf0d221a6433d8e96899b103c4928163120604d4266813f1115133605a895102ca23bc0b1890307c21334119845f06860b046c18053128616640c544cf816a31444a8416782c6240c0b289e911dd02d60b288ef02c6240c05a86eb13d224920b1c167099e0abc0b188a712861804284809d0a0e331c7778a58914f2eec2674163899e059c05a82af0d8a229c26781630b8e2532489c21906be0fbc6d88db2914f3b6457a44cf82c6059c44580b51262218c27f89510dd624941af84cf0b2616244a1894d0cae173c632877b8cea343a267c16511de02d44a886eb124a0d7c2df83ef099a06bc49888630a1213fc283850b0c4207fc22b87910f26274c4b889831c1a1b6427286e318ca17e44a185d50cb2398425a416382ca23bc0b3888b07de133405a893110c613fc283850b099e1dec4a886eb124a1b5c1af89eb02c62c8c0ff894d0b123afa3bdc167111617cc2bd84cf1c0e276a267c167055e142404e8507099e229c4a88bbb198e1dec4a148a782ca23bc0b3888b07de02d4157893110c613fc37589250cea19ec36d8c6502c6250c59186591db22532267c16511de059c44583ef0ae2133c4a8858916462532267c57102ce222c0b288ef1776250c2c6894d0a5a37f474c4167899e16642cb8166899f059447786bb099a02d4283850b099e24943788235195616fc36d881d105225f44b98a45192e103c13683930d9a193c5c044cf816a1bac4a88cc70d99133605a8913124a131c26684cf114e1bac4a889f18b9a382a489caf10fda25b40b288ef13e209a41f5865306be111c26384cd099e229c05a893110c613fc4f48c090de2240c75b8d0f04da0e4c20786750cf62e0444589c101f61e4c1d189831176244a5c0c6bb0b2e0f54366828f0cb2192c24d894295e3059447783eb06be131c26684cf114e141c28587951046270422b8af1111527c60b288ef07d60d7c26384cd099e229c283850b1d46222c4f887951046115c578c1ff042625446e68caa93e3059447783eb0e9e25b47378ec707420a3c48183790d760f542078eb6935709e4146853908f1204e2bb8dc082cb204c4818165055e0e2c0538c0f151a00e44f082a71da125961c6896a9027204c1c6838f072224543d786bf19a623641f48ee11116219e08f83b490271afc60688d88d7f194c307c35506e719f46874165816a142428386c10d7e059449286eb12a22eec4a184b5091235bc4a641658d76240c35286ab10ce029c052809d088e0f942218cd304da)) (q (ReplayFast.packedGroup 6 0x131e0878149031108c6263874304620bb635d8d488463256c4958743098e11dc2f98d1f1ade256411885791e522522118ca87026a35bc4ac811d0be608c43548db10db6279440e81ff0f9606342b6807309362522118ca87026a35bc4ac811d0be621cc118818d00ce01b40398ca7129227ac24d840f0ada26ec5424231950e052c09a8d6f12b204742f9887303fe08c44f280a90b7e392c2af826d184e20d43e982ec950f35bc4ac88731e562a1c354882f1b6234b2795c11d0312061c60b806713421adc68c855a9e5301cc793c4890cba12ea531c27305a51ebe439865d0976298c3d74f2582422012065c0730cba298c25e84bb091a292468c81490316032c4d0451d809a013c04f80a118ca14742204eff956a1d9c4b687850f2a3bfa3a1c7430d76131c5a7402387d6008a779c6450c5a2e125accb590c9530ae3e58ef3185525461c9895100c631d277ecbbb11453b8616f825a9da30fac5a98829004725cc3b88ed0800309941a883eb1dde086c38b8757000220a46af400180021dc43b1802307513b7661388e28e871d0c4ad4ed198521f0676e83810f8130a61a58edf08a23b8422b474392563c643a188c704da105c7688123023a23d445683eb18513b465468ed08f37052440247439e321e6c0778123023a254c49e8871118e23d445683eb042617345a98d2d10521e4c3b88457069634fc3a1479b87263c6426383af0f3537e633e86e08f3717cc3cd8d1f915a37e45a9479b91ea231c1f585f310e63bf40ff8225046202a421e8d1f11be1e6c7774d1f90e625445c686d31a3e2f2a77ec187026a3bf46274ed184da3b4447a474387520e8c1ae87429dfb17cc417883513061f4c36d85bf0abe0bb62448db1129214ac24d856e8047008c1764d7587263bf2512c7650f111c462f98a24898f1c442638d74932317cc4c84f2397761f6a6bacd7512b53c86138828100310d1e228844f016e0d1c39d4f1d82323c72615c9d31855042e013810a9e3b043400c4f1b84e20a043fc4f199ade256275cc2710502203a615c7cb12fa159c34e86e718561922701c0670232305c0c18225015135d66b78f18950f04742f98c270dce09b42078c17150e2c8240ac4791029305e036823103052c866328d7507a51c4675c8b210e223c6c7014adf932a305c56f4f1b8d76303c546810f023e05d478d80189c07256c388cb210e221aec6b78f1c944b126c10985c9144a367a4c8c2131c051c4659089910e213c7e2e586da8e231c444ac4f1d87160ebc1d6810f023e048c0ba880f1e37093c56f499196420e2c2b88753132222b2590cb211d7324ac2cc8eb096433c6c479895b118a1aec2cc859107d6251c4ab849b0caa2c8478b826c98c718b46314b218ae223141f585f711562c8475c88dc8bef17442fb4eb9872615c441f8eb9182204d40a4817516d200643e6808b130637340eb4f179d663022608c3930a3a30441eb457f8a2e15fa590c39307d60d441328f1717b2103c1eb83d5026a0a3c5908b689e3735bc5068f190b22230c78789449e33283472c4b2196420af278bc7910f2a1f2c3a78b69057a04d4147851c93b70d444ed4f15872610141ea8f13866e39c2788cbbb12893c3e32a8b609e1b0bdc3384f0b96be02a2784c44f08a20d7439d4f0781621cea77fc37d1872104c20a873b082e02dc2274efd9dfe3bf2782c49b11453c0e02280490ad93c061ab84569b83012c6e04eff87ba09542024943928607d40e64efd87ba101419b82a69df70a1c00c4ef986a223725d5c21317553bbe1a8845693171724083898a9dc30d746184edf8402083c37f4edd9cea133269fc4211a7d367e2f98d9e9db701140248b68899b13341d04ec5823a3b1276cc3af1b03043c08f8804932317cc29689911b013b566b788c29da3309c41b8973192d3ae60bc8eb89d8b043408c880e9d7f09941a883eb0696113c22b842104361bfc45d8ebb874225b44118d5e985330a46414d919b2220da2fbc10716ce1a845c840d58b8e1b6c4148771103a274c1d083a901aa0dfc08486f70df61c5c61885f69d7308c44d041e384e20a0440240d983c60362756c5db0bc62fda751c117025631d274ec50f1a0d3a6603382d29d2f00ec31f4e3d801a005c71e4e738d06190255bc495156d39be24a8e618516190272dc23d045602a201fc119007d395e1428e4784e62012720c6850d062f2a71ec0151019106620c834f089d38a611881831c0f0464545c10d10090196032836d151620126f8c5dd179537ae05882c09577190434286831796175c55d4a638542298a6e4c5730af225126e0c06f015106c60d883f89b6316fc2e68559023a22b26c8c9731489360e08a8e569aeb0a8c0544d5b802a003400b80189a9b125424784d7002a005c23a4cdb891e1a143214cc78bb6178c5e544918bc61242653c3951cb53196026804f07a531163f48a46985b04d4615c28f081e0f4a5f8c5bf0abd153e359854f0c812f7e1cd801897471acc339863c972b12247398e9a8cdf19bc12d409d813a35d25c0c09d1d8920fe04e883e96db02745b64b6f813a3ab219ac09d06692bd604e8dc895e3027475c4a9b813a329a549c09d1d7529be04e8e2887b702741ed4a55813a391a527c09d152528be04e8a2e8fd302743f4415d813a0572523c09d1889003604e800c802b027400a492f813a) (ReplayFast.packedGroup 6 0x8c44fb847715263ac24fbc92b0217039c000810b024617244fb8b4f8de2260222ac2831a81042e073810b000216443788a008217039c11888f50a7a0554484841d07be24f44388455150a20dc3b8877d02152a4e2c887c580e6197c59a84bd090a1f12073cd6f0002039c37488f093231bc455f40e79ade249c1188905083a24d4434815506f60f7c22a8a85106e1dc43be897507420f040738d30918304d46ef485991ea09ec1da811b11591f16294809b019a384c46046e9945a28844078eb910cd17265168d81076a0ebc1c881e28aff04643ed421b850a086a278c85102a606221b2c3651d01130e13882811005086e1398802830b20dc3724001800224a44628231162e241a0a0c8ab196a2f8477d83b48003000410d84c3116e17242bf88e5024606142ad855909e216fc11888f90532215c55b84891a8209e449087f90be615e432a849b0282056454283bb0f8a15b20acc83510661f4c3dc8158828317cc2df812305320504213890b1dd217a42da8859026a35ec2b6457f800222dc11888f90532086c26185c91ace1ba42bf811d1322173444e457f8be615642ad85bf091224842bc865509361b6c643857e932303bc5bb47778f8e25d2374c6a90de21b1c75841598af2195424d81588987000449542918b9a05065698a848003086c00082310282359c4588123116626442e4829088271adc29c8f2d07610a4620e8a85105e260c36d85bf0ab206163548b4e828308c400088b3083a050422a8892828308c400088b3083a264410d853d0b9205540d78a85106e25cc3b8877d02823ba400289c908a204d40ff86e88283210445c88b102170dec1d08d311da625d4073c2490282042a000c21b0b9208c400083e51aba048c0738899030a06646ae41858b9a2b4c75340e78462048c7748db11d4e20dc41789731306039c46583b51b3a0a1c65740e79dd236c4091884f06a2114c0ff8d410dd234440738dcd0ab100064c8821b0b9208c40008185052210745ea841d1906225c0918a851d3e20dc002877d139239a4228429191c22264091845503333a7c6d841858002086c2e48231030a10745ea85c913220004118821b030a10740d78bd909860014209844f1a7e0d740cc896b0d562d3a0ccc383083a21244768edd0be61c5c41b87770e621d5c3be878b052227241fb83f902820662261cee911922a1441789831526212c08e83350ab2156c2df85e30bb63ab436b86d105ee19cc5448475011600f419143359526047435b86af0a6e14e467a84790922022c00682f708160cd44b3831b0ce600f45f886d6830b213c4708ee91b623a9c41b897317b237644654001846200040c2841d046200042618185909a23ec4808ed11131000610d85c90462317c207841d082e108420f8db1030a232c0008d618f2607164c18d5e830b213c08e8a9319ea15642ad8e83125e0bdc23a840300662ed40e2818499eb2a4c35b86af0a6e14e423c840509220bdc0064001920223ec42688cb00023afa261ccf51d821e420ccc19909860baa67ac44f19ea114262fcd9115092b562028ad508152c1e32c8a98932308c44638f391ac2242222ac21318bd086e4c88ed5043611545834c5f88a21e4c540c98316a511562f983e5083a2a0422a4b07846235bc4824ad583ea06aa4bfc11f18bd1dde3bb8ea092c70e6c4bf471b883a1c6c41b86e6843717cc10d46e98236061a10dc21b083a1ba441b88330efa1ee44b14a898736068c72880148eef1ddc6d7421b8462241444c85f3043505962e386db105225cc1a587710dfe059406a421b8b9208c410d8d5d02360ed41d7838d195e36c401886e7031a0d7c5838836843715cc1188ad51b623d042e3841f0842240447d884d0db62794411821b0f8630c438b80d504c209a473a88bb151214c44d34cf385323a8256cce9f04d900fe034803e8b9317242c8895b0b9216444958e710b9308c42e48929120e2c5c46245c98b9226466b789268e2311f4315863a8b932b642b882310b9222cc4618893083a26422e4cad904623c642cc85710b920f9448288990e2223fa2e4c5990ae23cfc2e48bcd883a3cf22e4c5c9179a33ca22ac21308a92f3664187990fc62f323f3c10712e9172610989050b9217cc30587e712e6115279fc5990ae222647a288a29e332b642b88f19083a25644c888ac9e670e346064045808a011c1e34f198462242256ccad90b22256c56c859112562b64738c5910462231c79c8e711ac31074542883712e63582738c5911211344613c8e7096fb35342ae4ad984622df44948d110b322b64479811b076a0ebc5f0838f1e692b664a38907118a0f9456c4d1192b62df62b88f190b322df44938d1112412df61188b7d1e32166475583e51e792df678c859916fa3aaa5ffc28f106e1df440c4b7d9e3216641188b7d11f2248449385711e652df679f841d0b322df408d83af06f20e340028bff184d33ce7a1894496fb10742f98b7d0ae233cc4754b7d883a2fbc5be4f45883a3d0e2f98cf29e833ba44704f3f8b323cf65dd88fe9e77231c79cc92b07ca242279bc65512912b661bd841d0936195456c4f35851a0062799c299093619546cf8f318f9e1f42797c1a31a6a1abc0764f2d851a09e43f74e71851a200a6d8c41d082e23da68fc28d04f22012543c2f11ce100fe246828b007d1d0e1c58123151d))) (q (q (ReplayFast.packedGroup 6 0x103c2238ad111260cdc0838e791b82354a099c955046a0cdc5684035882e00141c9840f0d760f5c0a483d50b2e112429e80351a7204cc6a4839307ae05c40a5814907aa31943f78255054a3c5420180a90da21b4c0e385229a73165c08c8ad11a923c4a01ac3930d760f5c0b8814b02920f542cb8c650a7a0abc1f580350fee04cc12a82a51e2a100c05486d10da6071c69c403587261aec1eb817301de052c0a483d50b2e319408c803500762b446c88a6d171313543688b889b5f0a044754d9187d6225c73c88eb1d7a1494054833305e20c7c33986531a1d35ee2cb86bb0d9a193c1b94d61851e0fac6bd87f7054a37046b04d7b851e01a46b0c8eb0caa0a02291c5231a6d34e65fb85238bfe148c3104d3181b6105c207844710f621fc6bc839311221aec0ad83d707aa221c693c135051e323632882808593094420242818aea126c7988b6881b70a0420e8c8d0592349c4598283089636c41c680db0761349e33e865303c9036e20e8db11dd222642e886db10521ce447d8901109a108420f80ef023e043c0dd81c101b6200a164cc8d05920502405c1e3118d0b262078a21082e09b46078d1f0b2e0b223c0c2831e5906564a981948a6331944f5806d047e06320cacc6510e2231c1f989eb0f0202ac20440db848e0204041807d18621c7437d8531032a036c3db862d1015323629e8c8c998719f40f24c8d882e21fc20e887d081e2864448838d0d76265454683d501ba00e4646812e959b14b40a581490b2e174436d88230f8603bc08f81731cf2152c3f288d508fa0a9475e852501510a0620e8417081e05042238acd19860a0479c8db1119634bc45942819a4e303a138cd3104f609c414087e49a6322bc14382750fdd349e46f82751b022a32661c141081e105c20e8891159b00141c683af075a00e45668a210b2e0b24401827511950b26510838d075e046c1d686bb132a29a41ea8ad105923c4a566c03910fa21e44ca827501ba20320b2c0fd1985050669381411ade34c446284470a7a03544798001111e2b347188164959b223c2238e17159a082c69c41419ade256c223853d01aa35bc4798d31118a237413d8001111e28b46978c0f0282295c6d88bdc9a83085438b4d319ade256c2238d6f1a4e000444783f11a7e35bc223853d1a620014000888f07e2349c0b281af01aa23cc49c894f1ac232d45468d409ac335bc46e84470a7a34c40028001111e0fc46938165035e03544798939129e09d46078d41920e0e0c6f186db0db2173c2e18d410f2225ec3c280d9139135061f882af1d66113a698c447000235bc44783f11a4e34c469fcd6117b134c622380011ade223c1f88d270a7a059446e883f01aa23cc0d78cb51dcd349e223853d01aa35bc479841712320e3420e8907081e256c60786bb132a2a341ea803901ba093c00c49fd93fa36ca688c3e7181e1c52639c7e318e5332650c826c892f1aec223849699771ab478a4be797ce22b2641c8df190622b2646ca8d181e093c63f4c83907e2f9a4e8c35f136227425a7cb69183205aa566c38b145a32d41d7471594ae22ca173c893115e20fc08981250fdd02161738714803b00740424aad955a05b251ac271050220324c3ccbb145a31fa1aecb1710f9035606a8001110224a4493835d1359211e2e38cc88e270cb432346f197f22482301c339080d0d76440839d02bd02ee0268d74810f08645e883a90e2630c407f86fd06ba01643c887930f2e274c4c186db1a52172c33c80870dc6180c05d40d581aa2d3c000888d12ae0e744238d8d083a24144a5893510d21bc44c38c8306be09a44038acd0f2619d44b489831a5228d473a4987883a24144a5893510d2261c1af8c839926230a4c3c807159a1e4c33a896913062f446944165915630742e8898681ab2d3c641841d0842107c0b280d50de2241c649886d1272253c1f688c51d66321e283826104d22b0c36c882912e61dc437e8ada9587040c1f6867b0cea297c3c986fd15b627cc4b685c31a4d297e4b48d2d0746170c646450782060fb45658a5f12da085441186db1966383459c4165969e320c20e8421083e2b0c06ac6f1000222244418839111e21f42e386db105225cc64988771af2141c06a826902c9320e5a78c870002320c08183ed0de23adc4628c93120e32867618974990f00045618c839ade223a62fc97b14352fc63b88b2697ab08645ea8b7896fb2eec4434b778c6218f25a7c9590002256c4488ac387da26b2238c8bb074111b6238846d126a2bbc44149ab8e66066a453c6590c8618f42468ca081a71abc36986d116f902d6013881b01a602d21a3c11f051a0ed2118c489166e26ac2ad40e78242282a05ac3df089e114440c80b70652229a000c00101ce02d41a380e7125208c4483837b07be256c2c889bd0ece207450886a9169d0d1e0738001068e02d2549c6b5076127de00589f68f6b2e9c1fb43478002039c118890712520d1c4ab4741868636e21a3c86d1272253c15781550a5a09261ef837b16ce26f43b38791103a3b1c4ba83470db6009c07b85c30b9e1d0454e82490f6a1df476945418ece20744ba85410db526f620e8bd6868f1074228834703ba31b44de8d308217315c604883706c60d3c4b987710f1611441d18415021502d64798a2d016a288400c49f78cb62b0a085c1070e75039e08580e70002) (ReplayFast.packedGroup 6 0x194c0998d0e805b1dfc01683f1118e0fb447a83e71c462422486c4171c69067601782d281db05340ce80ec8eff1dfc01683ed02aa0fc4458815b11d6111c1f387150ca2243435a8395072e37a40f2836d0ce609f44ea490d888e00b43bf83ed02aa0fc4458815b11d6160c1f387150d76126c3ef828f07aa0f6420781350dca26ec5b447df91d6126c3288daf160227323d7c49b13991dfe0168141043e0a0c22383f11a2117266fb8e4c877b349c1ea421f888e0fc41f38715012607943288cf71179024e1c5867d18b900b6049821f077a00b42e4895f121108066e58df4805b024c10f83bd0efe05042cb84470cb635243678aa30d5211dc016878300e62cd425e848d0a4a187430b8611031606340268bb501ba054c52485bd01463b244fa8b6f06e900b601686e510661ee441a87d30ca215d4053846f1db61414100478391fe0f7c475477f82821d4e2cb873d8fbe35221f2c511170901ee141865b1a9201ec6e889ee80f70a0c32d807a877b087c049802d10fa22440ad88870ca215d424d86e5139a20d41de87d316d1087e049802d088e087c23983e51e7511ce6b38d5d11610f960a0859708e60f9450f86ab0dca20bc4c189a31b3a1cf21f2c8ff07ca22f239ec89907ca224a239c6510aea14b424d86e517ae273441a883318161ff402387d30f7214145b4846f077a11cc459421f977e21f20b9c06d0319024e0498173005a050410f832f129201cc39e8a651c8a22b239ec0730b2a052423b87ae843f087c4a98871127a15d41004331951622b2100c49b0a5a00b40a086010401087e0a08173065e024a100c65103ca17bc1988bd7181619ec39e87910ffa20742fd89a31ab2114c34c80b9043d024e10081c70d7605040b98597088e024c36686591aa623aa049c201038e05040b985970d761b34327802d028218043a98841117222fc198852d0aea126c0f286e50bde1cf45eb8c0b0cf620cc3c887fd103a17ec3dc89a31ab2036c2298093043d1d4e1f5884911ce14b42ba849b03ca30046ed8c0b0cf619d45c2467f850e09d440243f381de046c73c8892865f1aec2cb8d48840305cc016814107e608042e4832f118d112e50c8a211a3d0cbe1c5878311be0d443a988ad12921654300832f0762347c0a4818703fe38d2197c35112a621c40878d1f143209b43728653106e128433f844b052e0b84197420184020fcc2e4817284030fcc0b9802d07161e0c46f8753115a231c3bf835112a621c449e8575093630042f78bd70f221ff42298693040219fc33b8ddb13e51e0e5148ed88eff195446346f584f63b3a1f9c17302821aec2cb8d4907e51a8e41a87d3014d11ce1af85750936029c2fd8ddb01b50fce01681730282165c534864f073a0edc30086e5106e20bc419897313061ee43eb8cb307e6128463c86990cea148c23786db08a6170c05c86f488df11bc239864487e732cc1af86db1c1a22e445f83f30b861e0c3db45238dca20cc3eb81410b2e29a432786990a1e20d43e9882f130620dc4b981410db6114c2df81ff195617b4053c52d0aea029a225c837106625cc3eb84530d3208041078b0882e72244016817310f6111c6bc815b110e194437281e5106619cc33e87b910f209fc32d863d0c5636120b9c3b7005a0e740b982af02b60fcc443877f1112220c198c6510dca0794417867b0cea260c3ce82c98b861b6a0b9c8770716194c0f28133981a19f443c40db893619442f786990d26191426e851b0c5a27ca01ac6990bda16fc64a402d882e036c136841d081e050429e8447005a36ec470884f1ace24242cb8173006a196c551813305920cc403988ff083a19440f2827f1c010cc616d818d12aa0cc420242c98a7a04cc32d8aa302e605d610d80df080d04ce32d82d900ce04ca01ac597006a05ce3558d48826701cc03dce651a9100d62cb840f0d12196c5518404805b105c06d826d081e34c41c9802d006a01ec1ea83d30d4a052409982c9100904ce14281c680f700d406d8d31005a105c136840f038e31942258141049e0a8c4aa807b02e60a14402403581b634c4016841704da103c0e3852d006a0e4c632844b0842107c20e81410266065415082a312aa05cc402801b00ce060c0c6813507a215c42ca89eb02ea02ac49e887112a62524618849b11762da435187cd0c5a260c36c86db09ca2ce20cac1c704da0e4c63283d507a61a9c0a4814b032a1124033806d100a36240544449838e0b643278cc311bd0db666188c8832b0f4c0a58149038e09b45048a3f1d3220120bac40f032905ce1c98c6502920f5c0c186a900da03b40d480a88267071c1368393088e01ec1ea83d30d4a21740a5817502e205cc2028ac705a60cc451f83750dde0334314407b81de071c1508e0718ca071c15189550a5a0e4c45685d11cf21b6c5c88949105215c40398739031624340e0814915a202a45c4807b14da0db42928b6a805b105c1368393081e31940a086bb0b2e00b41eb83d50292093c2248039006204cc0c644498b2e1aec26984c909a2352469b41c7918e00d61f588f4805b103c6328449082e050400286bb0b2e0e4c1eb83d5026a05240a580350a6204cc0c68d611162071c0d7802d0fde0a9478a80a90da21b4c06389af0bfe32aa016c1af07261aec1eb85970a6231941ea8149026606340168d7b03ae22bc5c689ae838f)) (q (ReplayFast.packedGroup 6 0x50401a865b005a29a419785711072220c444852d093617bc6f18c0b17ae1b642fd87911662113a20cc41d093e00d432d81410a7a19441de83c790fa24542cb88cb1a9209fc4fb8e64870b050401a8a3f1426196c01684770ea615dc524841911ce212447688e111d604fc2c986e5106e20d44b9870b0efa1f4c58983c714c20e1414e85fb13b220dc385813f0aee2a246c9816a883300d4141865b028210645364a89905e25c45114419827e15dc296802d0dca20dc417883512e61df44c187d308a210640228cb30db63834530856b042a170c6604a6d94da23fa524ca13083a238471c88fe8ea711dc509865b149210743a9887b11d6165c53e8dbf00e62cd43728aa30d5212f4243848d106e20bc30886170c3a1df44c1818b031a357c09a8bb501ba23244e483c70b7a1fdc13f8005051e346c5fb47538cb60a0c3a9888714db36fc3728a53105e19cc6ee4a4990fa1d4c4704a138cb61aec5028a69065e23ac4438a130ae23474670852d163a228c6718ce4947f28fc0aa849f006a29245368a890e431c84543c28f150d2a264708c4b13761b92390c65b050639342e48a930e412a1e32887ae94db10746d888e11a5e299632889151195292651f83bd0936160c32885ef17ae20743c88035005a1144227820306862924473884911da297e59886d89493196c14182d5051e273251fc035093e196c01681410a7a28fc24d8a490b2e1d4c6a488e10d4e194420e89cd122a0a3c464872104fe2ef2524c87b10fa0a0c328841d139a2f5c147879105aa0d0c55e4a3f806a050435d832f10f60a0c1c58651077a126c4e68c2319c10ef635d840f082e00141c983bd07ad276607989d9155a1c5a50fc50705d30ba47618c6e85d31b9441b882f12e6260c696844f05d21142502c59314e127661018d4093ab0dec5f249af969a19324c2c52d13091c6e282871a930b140c2828c0a8127387c046809292a30e4c1ea8f1508061b445438a6c83c3078439d479d8406328a226c81d1052274c4b9844d0dcd0b9e1738b508e371c6c4804757907e075c0e8808b03461fda395c7930e9a37ac22b471980be0b02174ccb30b860d3c10182e88a0f105c20f84210a0e0d8c61889510e560ba659883630e2e1d5c1ac8d590f3a2074414862d0e321dc4174837f17c9254608185c312a22e4a283c5070e57173c2bb8b228a0f040c283821508ae1e4c39585771a65141e210841f0a0e30c438e87bd12a217d433a8e0d1a1e209432887d70a3e1a5a4a8c1030b861b6c41488230ee21f0c5f28a97005622ea3efccb3083a2af420c84510db638341b1820316710ffe1af841f0842321a0eecc6b13b231e205ac0490086011c5ac82c081272a243688014806b024c01680351166210445c88bf083a1b9441b882f12e61dc43be89831abe268c4498c5b11623b1c40d845112ea026e0ee80b4806b024c04d835f162e194c426890111f6238475b8d0f083e10841ff8b171202213447d81331132194c1af814110fa165c11a857f0f221e4c3cb89d313061f5c37180350db515fe1af8d0f0cf619d4099802d0282180422b857f017202c434c88090ffe3bd43aa87b1058609a473a80f70e5511361a5845103c23c2204dc02d162e194c48a88cb180e3ccc0024093805a050435d80930136210445c88bf0fbe22c40818dbf117a160c59185cf0b861cb44178c570dca0014207839307ae04d422689508e5b160c59185cf02062a9c240872a889b10842268d590e5a05a24a8c6511a1e19d44a885f51409254610a805b16951f7e0a0838b19ee303445e88af0ca22452395c9831c1a297a04dc093005a0d7c60480050726194c1af86bb005a050404d891519621f7c6df895102063adc687840f083e10841eb83d5026a0a3c3958941125a217c1ff49518ca62454464883f07260d7c6878c050ce6103c1ea8b8d1e2a0a9c36982f106663a445fb47df81360d7c44b883d114a227c75b8d0f083e10841ffc50704d20984561409b938226144d14093888e1aec28e802d02821804049809b10ee22c442088bf0b2e1b343278659117a2454457810b000a0e4c3bf8893046a20fc608813502921fbc646811901160a3c0c681cd07aa0ffc4a8477f820e39e2085c37d082e042a2bfc35f0696291422b84210e75148e2f081d687e70d7c6af82651d0a20a204dc0930d7600b40a0835f0ca6302400283f30afe165c36686590726194c1af802d02823014687840f0cfa0f5c1ea8135051e148c3bf8235107e2e340c682a71e2a026c17883330da601e4498800c8eff0f5414783d7026a1f7c6468941125a217c09988a28aff0e4c1af88391106222443d81331d6e21d4687840f0ce619f41ea8879107e2e341538f1505e20ccc3698321011a38f21f9c02d06be302400280930726194c1af86bb005a050429e8c051a1e103c339867d07ae0f5409a80dd051e0fcc2cb86cd0cb2148c3ef8c8d128224b442f8133114620fc2bf4523850223521f9c39307ae0374098803b007232ec3204133804620a44d14093951a0e2c0a0809319ee22f41af86531a1e303433e88d48127024c09983f310ed04ce35d838b07aa103c099835f0a45024e4d788770236024c32888931a1e0d643bf49af81de0e2c099811b023e043c4f08e790fe91dfe0a089a3103a274c372838b088e1aec28e840f132a3034566413386be) (ReplayFast.packedGroup 6 0x193c4a283eb180e301448b89150826103c1c988db11520f5c1ea8b8d046a20fc0a48f13054e39fc40783331262205a3efc0c30f77042c47842138b2e00020ccc0c30332084c43b887b006a2234223865b14d236ec43e87af937a11561bd8767103a3b1c50886d904ba2e8a00ec65706be0fac33e826516320fcc51885110039104e1af8d0f0cea19ec011880910521a642e2851b0be90d760118828842721ec10989e910f9084e43d83eb180a1aec157840f082e21fc0d8c39307ae2cec4a84199806a22342c487af111d030e0d8810b0332256422380010b16048c43980c308aa231a061c1b1021606644ac844701862424000858b083a21cc79c8dd91a7e237a0ccc1b10186084c0cc81230b220d742e48de3082517266a4828313dd104e0918843082637642ac88af0b7e37e21aecdb1083a0e3454788b2833306c410985910186066458b835f0ca6213c2508dd91c01066609181988427042c0d880c304261ba44614213962e24120d8c0c30216223444881b106ba21f420e88771a920a0c32d86ab0762398c2e48a87110d06c61ae88770ae216242c6888f110e17cc4c38875042606c443f874393fa309a0d8ca191d3e045c51a40c38216030c0d887bb12b21d0c46347bb8716042c0d880c3161e111c4bb88c28363030c085888d11221aec43b8d49071615c42c481b1111d1ece095811710191ebe2c68b7c898f139439b41b18be62eac3d940c3888e06c400082af0716042c3d786a90d762564091858b0762156c1468d1f0912052406184c68f5f042c0d88a8d088e0004091811f021e203c4ac85970ca61afc53488db0cb209e43198f33128a165448b828f082e1eba0d8c38b0216223444881b10f6725ac43a41b18d76111c329835f122a21e41448f3319c221fc0958117082e1b94486880d106e20bc41986330b2a1e2c4c187b9051e191c34f81b10db50e1665e854880930e1416140478092011c32443fd83460ff4098803917611d4e1f883ed11611d1e40583b48e77003400b8c748cff3a5c5de44158cfe2d421a7cc6d0e7507862278451148a0d8c1a788bf108222d439d81e106fa1b9c5d3841483c3114422780b703c11d061f18bea80871614489401d8086007233bc28513ed15261c985488cd319dc33447158ae6262a346c5731b3d17c62bd8d0a8b2b0e5473b457f87d6276a14ac3ed17a102b62168294803b02b400e45499c2a2e022a0c2851ba114fe3298dda8a47001c701451f87d63bba283c39b1e5d03b61cb80ec89bb337c38a43c78b1e365a1dec65917290ba611e8e3a849318cc3d941b98dd63a1a0bac38b195d058e69a8b9d02c6200a0a0c0f701b70e041d14095812a1eec06d81338d261a6426e851e804b1dc439c84cd074606e401288ba821700d4016887112a6141c0ba893d05d2141c01a817502660abc08589091bc61b6c01a895310e224f401681410c02092429f83bc821700d4448802d0a0e106446f895310e205d409981410c02378c1e3810b04d90f1e36d85bf134622b44398a09078e381c21e843f1e15141e0ba8133006a111c377802d0282180449e887112a6148c28388908a47105c1368035083a24241c98871127a21cc20f840f055e00b40a0847708da237c504827f0a820f1c291864f0ca225242ca807301960b7435285f114a50f1e1c989a30db622b42df8235171a39fc1e38bca8a472074414882312fa274c3b887c30a461b8a2a0c39310e603bc08388ad171a39fc1148bcb0d4a17845af89ea8a4714b41d183a90d3e0dfc1c086450c8e158414f87470a9111b61ac8d5f0cfa245440e8829104a19444e989730fae252437184570d2e16542f681ff0a1e189a0bac02d02ea11b420c8133006a24f4438895311ea237c13d8c0f12122f5c3c8881d0fbd08a641f88731cfe101469a82f105ee20141148523179511b623681328a47022c291446d882e00d447a826d07ff0e3452d4175826600d40ba8e4507fd10661ac8ad71abd0ffe4488de310b2078e6af88de82eb04cc20e803511ea22444848c0f1442078a099c175006a111c377803502663adc4634133806a231c01a802d026624f4438895307fd04ce20e8417081e00d4136813312110f1e0468e0703ad04ce01a8891028224f44a98871026622b411a839306be194c48a857f11be1e443cb8b8d13a61f5c73f8bcb0dc61a642f08c02870b010c78342e785120b9a10dc8f511be09b46418ee682eb00d40ba88c7006a2c5c4844175806a231c01a8653122a23d467e88de813719cc57b404595422bba01ac04501360e1401a802d0282040c30081750b2629c41de83c682eb250442f892d143d011604d8141006a0e1423b8175005a086c0168045137a1e4440e844f0d1a1b6210dc65b08ee05d420c887d11fe165c53e8073097a1b9430e8837031606344b980dd089e086c3a041758832196c207841d1b6221f447f859714fa01cc59a8dbf154612f424686ab0c3a062c0c68bb502ea037420682d904aa200a20cca05065e221a1dec41d1941026e04d83bd0b060e140818155005a0504300853d17ae1c943df8c3708da261450f43bd813610741c2802d028218041de83c79202213447d8a1e813710641e383850ca2011601686e5106e20cc4e989730ee21df43dc854108a225d4763881b008a11bc4c2809a878f106424f80350cb6050429e8651078e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29fa0a2c049134a2012057c44701361bbc06188f5112200040da858b12a621c449e88c7016e02bc1368417192e07843c888ad13a608d45f186e6815f026c44881b5018623d422380010b16231c05b89a500922014011826511be254c438893d107e22b405781e0816f030c04d88f5036a111c448800112a621c449e85bf0bbe1b6c1ae88ac815f026c06188f50046099446f89490cae06d444884470002162c4a98871127a01244d28805107e104c4564049892a06f2011c0c3013623d40118909083a078a011c0490046026c4488447000206d42c584771e51008e024809b036a111c4488001004622b408e84891681008e061809b118e012447a8891088e00040da858b12a621c449e81af004620a436c86db0ce616fc0f0848912c2103c20b89a50abe1acc35b86a90d5e09b40908641100a093c1288acf07b90126061809b11ea06d42238891000218044a98871009202bc0a288ad03ca24244af8ec712d202da0f2c0010bbe162c08e8a791a4a08d469188731e5614c40c68149079a019c03688050a9209cc2ca4145815e026c06188f503ca06d405780490136030c47a8891088e00042c5895310e224f410782130db616fc4d28145060e09b47618ab4860f111c000858b10e610fc21e8955015201b40c5818d079a03bc0908c3d100a0d0c5314145888e00042c589a5028a03bc0908c3d100a0d0c15082730a16290a109c81d1052274c4b987711c2211442668ede841f026c0248891036a030c47a84470002162c057895310e2083c6f186d90db6171427285bf134a0194136837d17ae1d9c1d380ef01ea04140d98559153a0fe42958a2480cb026c44880c3088e00040da858b10e610fc21e8955015201b40c5818d079a0484032880504e61122107c09b009222440da80c311ea111c000858b015e21cc0a3826d1bc61b6c2df8bd70ece2d8c07781459a8a05120a3c58b07ea051a0f2c90903c73b0c76341bd8242157a057c049013622442238001036a162c2078417083a09b44848393015e22b4691811d0a6102be04d8949081e012420b826d1122107448483930936030c47a8447000206d42c5895310e224f40ca80af0b7e26940a280ef02420ea4402896d1412208c0f141458b1614c43548558815f107c210841d082e1b6c445881d10520dfc1c089730ee21ce41d484cd020a1ccc6188edf0dee115c39180af028a066c0de41958136224420e8909082e09b420780c3088e00040da858b10e6051e0f2814703ca06541e982850f35079615082730329071e3288644828f0a8c4aa814710b22012024c09b018623d44488447000206d42c5853d0c0221cc4a98871127a231c0e3804903c222b477f844d023a177c13686d90db6157c4f684e5091e14dc5e583350cc6237c2ea85f90afd078601181848093026c0248948807b00f423a4049882e09b404d841d12120e4c20f8421081e030c0e388c711ea22442238001036a162c300895310e224f41af8657009220a436c8e0d1abe1b6c33d88df0b7e1cac0f088ad023a08a20f0c5c513e601741078b028093107c21089730eaa008c0248456836b026c0ccc10b12b102de3c98775105e2af42288819016e0ca41a741638926132204dc0c3088e0664109832f02c611dc794865b1a921a9c53481b50136196c6a486a714d21ebc32d88ff0ca2126c48a88cb04fe18f433986d91a1e20741a1897d1a5637ba04dc3df0f06194448a81e50136232a0dac65b11c223ac20e865109362f5c4e68791103a0a3c0da8abd06860d646f788c8836b194436c809b06d9058e0618199065e14fc22380010c02084c0b18843066622cc239841d06f626f43b38791103a3b1c4ba8abd08a21b6436d8a1104ba0c1c0da86730d6614e432088af1126078424a883f08e90cce45c88bf1086111c00086bb1b7e279c45e864f122a126c457832b116a0e4c19985d70bba316436888e90d0614e46a5854e8657245420b837d18ae2f5c4e68837103a1e2c36c8e0d0db60fe41fb867b0b4e092c195870282c7030c0cc832f0a7e111c109851d0e360fac223800106be2c5c3298c05016a245468788fb0fbe103c6d888cb0ce61cac1de88ff0826226411a81628a3b14fc223800104261aec6df851d13cd0cce4d283930e56254431b850d067e19b419983d692a326941c9872b0c6e1acc48986831e19244e29b8d4d0abe048423c8249002d18de2ab86370d711cae35786d10da635342ab451d8c9e111c28e83eb06be301460380b5122a343c207841f04da19d433d839307ae0f540a4828f1e26244c19989510b7e1b6c40e898312fa37ec395846f1709254655b85590aae0474247863708ea2b3c36889318da6005a489c8d111aa21fc6d5453f9162111c00088e71092084c1af8b170ca6238435d8dbf11d6126c29f887f0c961914147869d0c5a343c33d890d0dca2f5c41a87910ffa20743e984530d321b6c0ff851b0b7e2e144d2856f026a0f642d683950fed2436207841707aa0e4c471487f92fa1fb43fe88310d261a6437186750cf6146c5c2485980ce04840c647df909a23ec38d85bf0bbe1b6c1ae889886671acc3578cf5159d0cbe223819904261f7c01a832f0666241240dcb1711850cce1ef841d006a27a4461865b1a92106437288db105e09fc4c18e5f14a50cbe01a8935129621a422380010d760cbc3668dbf1186) (ReplayFast.packedGroup 6 0x113c36c88ff120223ec4268203166215f42f740958046107447f890111f621344278651122a232c13f8333113203ec105865107da15f404a8d0f08ae19cc251862b0c79025620f842105cd011e0648023008e025413640bb87da082c07d8c3a816b0df420b83ed0f221e4c3c289d312d2260c1fc86e7131a1b6436d81e70b5603c42634095882e02d2023c023019202d405785890046032404a829f07ea180420e88b3109e1afc0238333119502560118095016b0fb460286e5117e210445c88bd106e20bc2be8973130617bc5bc844f0db2080c5984095853e1aec1fa85890c02008c05a85df0e56025420780bb06650a7e32886531179025620f8421122a22bc46a88d1108a235c1af837710fe15f44048c01012902d61db8047883e0fb429e80b50f221e4c4be89d312d2260c2378c6b0dc61b6436d8e0d0cf616943d885d50e9203ec1d1869f06fe191c02387c1053d02d620f842107da02d445f8841117222f4449820b08ae0b9e1b18c310e2e1cc407d820b07da15f42f78b310db22074414860d004a04e40cd40b587da0d7c4e086fd016a0774687889f0cf619d41bb85f5105220dc69d41958b4a1b8a064c0af0b12008c22380c90cb629a452b819504da36c417388e117d22f6a173c5890e7906560ca85890cb629a4470844714ae0b9a19ac13f06b90b9e20e86e5106e25cc55e845106b2082c4648335112d06562c4865b14d20a0c1c68d2f076235543398195083a37920caca6511fd03260578023032a09b4064841305ce22c2209c3f30b120b9c20b86e5181220dc1ac8973115e2bf41448b0d11250b9e1f98c068193065413680af0b12008c0648753180e22c2064ca690c9e0b9c67e80c885cf09b46248022832b02bc011819505ce22c458b88e086bb25ec3e5835c85cf0fcc20988b3083a1b9441b8973157a11441ac820b05ce22ba209c3f30d7e2c5c60288cb081e3b9c095811710062e7412486d10da6306a1f9c44707ce13720cac0af004616240ca83f311623ad447586bb0cae017c1c98c05081e24341eb828f026a0b043a5857d0c190fce01185890d7606541c98a691e66193c06483f3051e0f542078c0487e73ccc01183f300be1afc46a43f386be0b043a78795138214fa0cac6bb07e21d4c3668f330c9e032648a88ae815f111c05780d5015e008c064803511e2055432d81950b3a01ea0cac1550b3a29a2064c0af004603241368417006a255c4e888c28193032401a894511e2255c461805f043216141f9819512090fce1f88f3311b60d445ec87950e521d3c67f438591e622ac5f08c0f043f278479a40c9881e107401a894511e2255c461890500be265410c858507e23ccc09a88db06a22d2a057c023019209b420b821f006a251401a8935129602ba10fc1550afe087a064c53107da00d44a280c907e60e143a08904870b196c01a86bb0ca2126c20c89cd11b60a3c13f838487e7196c01a8935129621a4207841d0842107c48286bb072629a41ea83d70ae20a3c09a8651093617bc2cf864b103a297c43f40c9806a230c75b841d120a00d4064894486ef0fb44b987710dfa30c4161c2951cea03c45d7416387da082c07d8b11169205bc13484488193107c20783930d7600d4461805f126a252c43483ed088e0d7c32b82c307e6097446d841311522e3441f8e7f102e1a142f0808d16162bac1788f1306ee033406483dd012e13f40eb80dd02c5104e32b8035126a252c43484128a63055429885490aff00d44a2872111e11526298821f843e042c60288c28a63103c20e8531006a2412298c531006a25144788d2f0ca2245446d4531843e14c408588c28a631524105853104ba042c4a288f100be265467089c1026a03bc5704549821623c429fc6bf196114c6085835f138225144bc8bf8843f087c3a94307860e156228ec12703ad0cce2078417066609b2285c3ed0842107c56d44ff8c1a1c940b444cd98d6253c41a821918e5124e0b78d030e4911b620f83ed1a2e30c445d8b46808717cc021444d87da3012224c72911761e5461442c387da2c0c161879d0e9a25a414a433399ea0cca21fc115024e006221ecc7b18323c0a1b6c3ed041603ec52e845086bb3334589434f97de26ec6ca4335907e212c2c485df065614e467a87f7024e09f4045875703aa28cc3ae4333907e0caa197c8ef1c410cae2ef89ed060f155c477811508e9084e2f983e71de1083e5e7893883cb1694299856683c710743a041e1852a22ec6b141bd806a23c20cac05f07e206520dac3b5075a0e3c6674195883a04fc2f840e79b0e2512072cbcf115102de6ee874c8137175c6f8406582223c92011c0650046097404d8891088e00040da858b10e602dc46380c38912197452680e71a2502de032802304ba026c44880c311ea111c00081b50b1621cc13280b70912237c0248a0b1575019604d80c311ea0194136894912a624f4057c65109360caa032c0af01ca01940a3c5bf09fd019605780e50136030c47a802304ba22442238001036a162c0a2863307320194484895f0832237c179825b17fe1b92032c09b112206d406184470002162c0a289a5015e03944398a0911be1064032814681cb026c22386ef004609744488001036a162c207841d032a24241c9846d11be28240a285d70bba39045e5854f0c621b4417b8ab70ce21034402868b01ca)) (q (ReplayFast.packedGroup 6 0x196403a415980460554001821502b2066c0cac58d0cb211dc03ac489097612d40638075006200bc68941598046000c0aa815908ee164c32c8489165a12ec25a80c700ea185c4814159842a1eec01a8023129624d430088691186056441488370db2383436d867b008e06542ea42158046055400182150b1a11dc32c8489097612d402580c7046204ac03a4215842a00d440d8904842b008c0aa820f8d76303c1c58a8d0407308412781e183c20a9a072cccf01c9078635d838b1842028c19d8c1f1329066e22380d5037905be0f1890682c71b6436d86730b7e0ef2023ce0d138217143c980470f6105664b98377148903e669e82831cc502d60aa844707da394c0f940af8cd6102a021cd87113100b601a8956804b1a9c31d40038086000c484841d00460f9c4a48d8d12b6078c47a80250506042c4ac80af11be00b43c8845103fe082c45685df0252267c65f8cdc815f008c20e83e70831015e1c6899e805b15f424d8334804b008c4848d87118d007609581171009000e02189490936008c2be800312a621c449e801d11ea0fb44d88b79089e080c372882f106a260c3e986d90db613940f28d58803b010c00e8003021625640118155088e0a0c1c583b1025222b41058bd70f22114c1a1835911be3ccc0ac4003805a010c00e89490046105c1368393081e254c438893d0216256405a88f51776256c00188df04fe009445685df107e02bc6c18685011a2c2c114840103a9009624d857d081e082c07d802502de2d2439287270d3e1a843e5897d1306124c2b586d90c9e04d43398a53135d009607d820b0936015c02d846d06fe18bc1d1876712fa071a001c49b0afa107c001816301f21dc401282150f3a0a540b6c26b04c6142a012c70b000615f46cc802481f31f5441486db03ca03e2012c41f12e61c2c22b816d06ae30c40128d1682c7000c24d857d083e015c02d8c31004a345c28586fb0ece14d465440259176098c31783a103c225b4299882301f1000e2be820b01f6000c0b78b4916221ca41bf826b0f2a3c04236400381f6082c20f8421082e015c02d8c31081211b401287350006098c317819b0a66078205ac02d008600744a480230afa105c1368393081e0a0c06483b1115a03bc095811704162014521813509fd00b620b826d0726103c00e80430046055422383ed005a23d44ac82831e660ec40958117100a0a843198a4304b6053c17c809900ee0dd4169401d85ce010c00e826d082e008c46383f112a621c449e816311be08e4456824b11ea02d461c834b0f3a3b0c107424b87163a3211cc023082e0fc45ee421b8eb20baa0b1c41707e226c462340f98db21b6c33c84e50ba9007602188c7003a03e475b88f481f3010c4a480230afa0e741fa805f07e203e446f821b1dce082c0778bb908a103e601183f11a7d007602188c705ce03e447a802310e2254c49e837710521b6c2df8155083e108420783931292017c2be8163115a007446f883f015e360c247808d0aba07540eb8b550d522cec11c89a0803b008c02188f51292231c02f887112a624f42be8163003903e620780431292008c1f8824b11be0d4407c895b0432161440387990fc636f44a440f98086103c12588df072606dc07c88ac84bf1b44474424b9dce04ac08b8b8d100a09244988b9c836f177c094899f1cfe347c283886b1a6a1b446a640f986a2010c4a480230afa017c1f8895310e224f41058b4b08ae04e43c987950ebe260c394874f02de03e436c86db0cf2171434081b70f6e1c0412f82bb04960c22173c04303310b0e2e1852f17210256057883f0bc60234248809482b30e2c13d83b10256045c4028b1505421a9c169825b00ee0bbc04c8441183e290a057c393171a39fc5e54095900a045470f404792d2083a021c023015e011c021809504da125c2238a57082e36342238a57082e196c483838303c62c4c479897b05061e4457e88ab149e04a467183b1071e006204ac447092e295c04a82c313220562161cbcd17a905666c788e0817717cc1a78a84812b241c0f183ff11e5010e02380af0046010c04a826c816b02ec1be879118d202d204ac15906c5010e021815902aa0b0c6e1835f07e617cc5428837106a1df43e98d951e79010e75581590a7a0254021844c82b315f42bd8946812b0fc41c282190af6133404a82e7082617cc54288e711d620dc41a805f093619540ac870b0f5217c42538519052e0a4c53380291a2d02561c2809508263c3c475441381923bf204ac1af01290e164a388f3070a15f4064820b012a0b9a1b1c363117a231410c85f30e850d8e1f884171b1a0fc478b435f928e361c48342c3883a22cc47f8f0f120d083e1f682c280873aac1f6820f099a0d7c10c85f3087a010c4968377106e1b8a043ca1d010d0d7e266886d1272251c1bb805f0caa126c3d587d50fe620a425386d90db613840f285d506bb18b4322420f899a083c5e7886d128e231402f816285cf0b9c22887910f2a1ca43a78a83118a251c479805f1e663be467f42e787e222f473d88c481930e4c4b54095881e2f3c47988c5132a3ccc09a88dd06a20fc460e845716961e4c02f8983128e2d4c4514047815e1624023865b14d202540644025883e1084618802510521b6433c85c50d0227ca04ac02305ce105c04a42e787da1b9441b882f13a625cc4c1845516f2) (ReplayFast.packedGroup 6 0x215c6ec85c906ed01ee0c4859700f61b346a4864f116e0c042e8889d06fe09e4467437f85123b3a180c18900f636fc49085971a9222dc366864f0db620744be857509360c0432541899ade24a2043c361069a27ca03dc53d0d7623e43558597010e248403d829f116e0a6414081350312043c08f89e10ff106261d8818703120a3411f8078810f14b435586a70b2e196404383b10b920a241bbc8b7119e194c13ccc9106e5021e077811b021e047c44e87f90ba209e436d863f104611f4043436d90462d4a1b1c5f30ad90d7e132837b07c20a645b983a086b30e0c3c5877d07820fdc1478ee086af39fc49941e788560fe40f386e686a30cec169434f82ba0bc474a434b8cb62e0a199c8cf192230ca184c65915f107861c586bb03c23082180c49b053223e435d828f07160f6409a8b690f9a25c42968e2f0a8d0bf617e840485ff1b940f586e285372fd447c42518d76279a071c25104fe094414a88e50072097414d889d04e61fe407180df02220384440892b0cb611dc18482ff060224842c68a991d362dc4195c66b0d0d0c06077857d06021aec47c8a57027e0ea430687668603196c6a485550b120cac49442ff8d5a18c4180860305fd0c2612e80ef052a239401c825104e61fe408888811256196c07080df119e0a6c44e83091522352449085550b1224a419586ad08163224485432b8c7619cc40f43098d4a1aec20588f914ae242c1d484271d850aee2c685891d610a6e1288039022a09cc3fc425185760a54472803904ba0a6c3fc863304ee094412988cf0cfa24ac07783090d761b6447c8d670eed0c2607789b70db22acc414890b0ee22b541d4811d1af10a6e45b829511ca03bc12e80e3022222046bc83a90ece25b4411892b05360b9e35d88f905c704fc12d42bb92561a94357829511ca00e4077825d053620a43b883a916c635e448581110b221b443fc872b15ea000214dc0390db61b6415d867d113a0a6c46742bb8b7e173449485890d9a18e42ab429b822a09dc3fc42958072045c13c87f88047209c3f1802284b725f44bd865305322672127c37b16cd093633c8d28840300cc100424b851a09e423c414f83de053a11cc0dd0ab508c63418b7684331b6c3e3898c84271f543e8877d0f720f1434f864c8417178c2ed8d5a808f22ec1d180f1008d05b60b6897483d3049467541e396de19020efc7a3094d06f664e82c1052e345a0dbc0fd1995066e1bd837d11ed066648c8411120d05be26b80150e7503ce0ef81e8819303cc68a80c90e3d05b609f876882c7390446f415987ce0fcc48440c9849a0f1205ac38905c502be36880ae81371b44728409586fa358c4c640878f86152a02bc26b0751011e37d88bb04c60e8201ac00f000e2032016c3c107860a7414d8b28804715ec4e14003805a008c023895b013600b4011804712b6015c47a8bd500ae02d4016803500061224011804712b60864207841704da05b4456809511be021c463865d0af617cc4f285bf12c206642af40b5805a23d4011804712b6086401a895310e224f400185710be62f540ac89e5115a16fc05a88c706ee20dc62740b5891221cc32e8a4f016a09cc6c18e2d102902d6244854d149a15743198d82810f008c016804712b623d40ac8bd5016a08644a98871127a147c132808680af00d4001802d008e256c43980230716015c0b188c707e203246c64057871600d40168023008e256c10c85710be6015c64c8c8107e2173446388ad0506267a02bc03500061224016840f082e09b40b688ad0252015c68f8539125e15720b6c02d008e256c0ac8022819300b4011804712b600d420b826d019222b40acc57b179d026e1098908808f00d401680030b0e122404d804711ea056446f828915750566011802d008e23d40ac890907ce000c01a858706b205bc55e4047800600b401a809b0912161c4398023008e05b446f8abb051609dc12e880506da14e419588ac82db011c01183ed0831011e001802d006a026c244858702da011c46f88c704fe2aea0acc02d000600d42c3887300460e2c0b18159118e0fc4602409b8b0e1acc318809b12c1011e01680350006161c439816d11be0ccc456895310e224f4011837710521b6436d84e5008d05b60168035000612242c3895310e224f40118d5f105225cc3b88377118e19740b688ad0bbe2d044b081999b061acc51b416d80460fb4016895310e224f410580fb08ae2c941ab816c82b3105c1368393081e00b400180350b0e21cc0118159036e237c456820b02c6231c1f8835108ae05be3c9879713061f5c33e86e10b7e258435985391a3e277c526416389121974141863f1a261a9c356823082b30e2c0018587005a103c20b826d171a026c0ac8b9d0d5e1b4c2ab848517950566439832f0d521abc29c8ea3082903962bb8e18806b0664016c003005a163423b80e50046056432f8035033605bc10c857b0be612240b184b5104e143c63b416f82de23ca0cdc0030b1a0394011815502b2056c4eb8d3d0d560eb47908d8f098500d6001802d0b1a11dc0ac865f091212d454886a91d36185c367402d81ca00d44828003004605540ac815b0336363c016419b81ca00d448281590006008c2c981e31c6e06f2072c0350006056435d8a910046055458a8a05005a066c5e080e5151908c63198ea284532cec6ba42158b1a))) (q (q (ReplayFast.packedGroup 6 0x3112061c007018510f6003843c81b7001c06d4207800e081a125c00704950d3e003834e807b001c01e43f5800e0fd2183c007060d13b60038912865f001c19744e9800e229a065c007019513860038e5a89bb001c751409d800e027226bc00716d9134e00386d489a3001c54d44cf800e29ba1edc00707b513360038a548993001c71044c7800e28ba261c0070fd10576003815c8973001c68c44a3800e352a24bc00718e9124e0038a4688f7001c4694479800e290223ac00708e90a46003847a840b001c26840a9800e134a050c00708f1027e0038884812f001c2644051800e24ea027c0071479013600389ea8097001c4a64041800e282a012c0070151007e1f089748023052c2c88186801f03ec4ba40078022001c007804d10e6007c32f804e803f0044003800f004a00647918041003e009404b852910e601440258599097901060088007001e009400c804d009621cc00f80970a520814050809f00a2216c4328041101a2eec3ed815b097a16340648a0e809b00440078007004a124c439804d0fb6163404b82908927001c008800f0fde013c04b80a1013e283c0088007001e009400c8873040a216c43280410926166440683e90191124e012809710e60a46028804b0cb22962027c7db009b0044003800f098600964398011000e003c01285930b2e1f6c406804d09461fba026c8730022003c00380250b2e203404b80a1013e162450780030ff21bac2c987db040a13343fb83e30206322c32d8c4b1cca1f5412e8bf0804b0044003800f092600946b88872804b0044007800710e601340258291149620343f7802509461f6a01ac35506bd009643982910dd62cb200fc49710c2007c3398873009e012c25c80251086196c16d86510686343a012c011004a21cc2cb8035092e128c43044b98022001c0078493013e132c012801f09da13dc43986eb0bfe187a24bc025003e13b4279887300a2012c2c984b6804b007c27684f310e60144025802510c2196425c401f8022001c007801f0032125c4218873040a025c028804b10b6219402084c710c2197c52c858d0b32203c01a815b0191131e00f80258022001c00784c2803f125c4218011000e003c00f849310e616242ee84cb013e1bac36585ff168613a430f401f90e608144328011000e003c407852d098e15c42c98597006a000c42b86eb099a212c1f1801f15de11f4645865b0049133655f8872898f21cc0018d7110ad125e0088007001e124c24b8873099a20ec263865910c1133643982050cb2361c43044a39b0e081224bc2050022128c4308497098f21cc0258011000e01340078a4b09872eec00c44a3840a014414c865300960044003800f090e18ec25c862b0a42191c6bb8018892f361c01a44918a361a62247c4ef0a4d0f7614486311ce50816427848f04090a46008800f000e124a102c3dd0006215c248884b109e013c0258011000e013400784970d6e0f4c2078873094608144078d6f10de1bac52580350dca20dc3b88c6f07de322c421420590ae213c026804f07a6103c1ee837d0096216c4328011000e003c34d801905222a142f987f5106e20bc41a8a6b0f16260c3e987e3006a0fe436c86db0af6169c27280d90b7e15a42ac85350b1a1cdc10288608947215c427804d009e0f4c20783dd1096028404f80970022001c00780ef0986283c34d8019150a128c41b80350ee2057c4c644c381de012c003804d001e14f459e8131149621ba251c011000e003c6b782911d8a1fd224bce15109d1246427800702ea38521eec84f0142027c04b804f0022001c026800f155e0e4c24883dd0866124e00187f88923213c247c6bb10e512162e28e0d0d2225a43e087b088e7160c591446f88be0d0c520814b03062c6c1e9415188ee0542236c0b10951115e6568a7308660e4c49d8f13029208cc568445584fa0d920bcce5b02f228ea229c58f1e511146234846306de2532227c67d1909113666c87c31609030e2c780c2889310cc528410182020e821d2c3a518be1d9a220c433099d10f60ae834f05e2070c190424d84ba222a02bc37d07f5011e126804701fe015a210c5910d9d107e33e8bc284cf0d541334419876a0eb435a867e882f0fa405d42098412070220ac46908c610ec5b640db8a6e154406d432d87f226a436c42b581161472103c34f03a5078e32c820681e32dbc64f40db8d6614e40f1847881ab0abc1ce83550cfa035436c8d7908e6209400087d70d7636fc14f869281ab19f436c88290ee209941aa8b2b11f2035467b89210cae343a06ac2650cfa1b64414875506aa0abc00080d511020654378406181e2036a00fc13f02060dec3df87c912f61f2c3b8870b14360f145b483a502d605a4079832d056a007c058849b00c1104e1be870e88230a64329864887eb11a4230823d1299064e1fc83f70322064c5e443f38b5a362a1f8ca81105d05462c88a710f89005e06e8150802b1adc0b7400d89ae005c006801508ea11e42ab43e7804e2b6a1e1c2970c95017602e83c186c20b021c4c6850d062fca1c2c26505790dfe07d8d5686ef195438c436d931a242a10bc975020325b41b640c98b8e17cc29680bb027e3094530842f085a085c3ea87cd0e2e1df44b88cd502020322180ca5719be22da13cc3af01c60eb20c4c8f917ea340452b88b680f701ec49385910246) (ReplayFast.packedGroup 6 0xb4c32f80768417000c494807f03920dac19c815d08d10726241832d111e01fc001892906d60df40e4878912da2f944c68ab512ae03bc12e854d0415072603f800312520dac0e483370a9b116c0fa433786fa0cb444783370db220a43b88be5156a255c12e820b865a01fc001892906d6082c4ad865b08be293c16e823700ed0cde03f800312520dac22f807f000624a41b586731d120cb40ae823704fe0c7419b82d505a6197403b41c9865a223c03f800312520dac077898d043225b441186d90ce615342aa81c9170d155603f8003127e24a22a6c4e50ce60df403f81af129e24e420783f707f20b7c33285a70642175406c8089123e013c483432d80fe000c49481af06d62a9437a84bf11e6103c061891906fa07d40778f1d131a09bc3b3896d0f0a208c1fb8ba50db107d61be840f00fe1534044804f120e0ae42df81d1031e07d419683f9004a19cc3c4833912da0c7412e8ab48a9b0df40eb81cd0b7e063c5d086da8a2b002408c808b1285141e574831e887f0e5c776420b80fe09fc244865d0c7e08c43598633041610fc2ae44ff85ee1a0c191407f80fe120e479841d823e256a1fecca50582016437f43a5854e0f521c0c40f1bc909ae32e8ae282e708f40b940b7871628ec17484e1009e2cfc0c1407f92b602dc03f89070d76237449c886d0612251c1358571055509ae33e86cd1a92193c1c040b780fe2374135890712b61aec44780b707de155205bc3a5128e19f44ad888f07fa196c462826506aa02dc5fc43fd92b629a448343a5920e374c4ad439f89fe223a135c8dd12b609ac327867d0cb60e062b488c484d715c446e867d12b6223c49c886d073e127c2c68957020614b436c8b1f1052208c2e787710f86141c511825d04d6098c24189930f3e1d941c086f2873f251c46e807f120e15c449c886d0557126c328867d0db2343c40e8d0706920d6c4be8c2b0a223bca148c47708a5081e08385d1134d01fe46e807f12b6223c1f1867d06f6341444783e30cfa0dec12e8265118a196c36c881d105225ec3b883a317ca03bc07d895703c622ac5278bad1c9901fe4ad88dd0cfa01fc4628ab1132d01fe103841d00fd087e319829080ff237433e8207081e0dec1db894f10da196c21386d9085e10b448c881d1052208c4e987710cee1b8c28e85f900fe0e841d1825d04d6098c077821f12ae14b407b8765153a2dec2e7835b0a2a1b7210fc9e70d52294c4508eca80ff24a433e86d9103a274c37185f910521d8c3b8897d104610b4217837b0772087c1d382ab0cfa253c436852d021203dc3b28a9d0c5e2dec1ad807f0615087e12e839f0cb60dec1db867708ee087c155c95702a2251c3288daa843f1f0c29e852d0eca18ac4c98bbd0ae2087a103c8dd033319f46f241718912344c2a6855c818722ac0258237081e022406185bf02e207344b3867310a505c606185bf115620fc0258433120e103c65a8f1d11e6223c1bd83e302e2266c33986d702ff1c3440e417187c60dec077825d0749030e455804b011220fc11b81d7040e32d478e843f07f900d606188c502fe03bc08f88f310da24e4329803512ae048408880190332241c35d86bf0d9a237432c89470002115c002837d02e20a3c5cf83d505be103c3da86e482e3126c4e6864b081e10a41eb887f02e21f620ccc653023e23cc1f081990532007c13687670eda25b44bd870710463b5c1c2840f11ba2e746e6872a806b030c07782ab0cb2251c01a8e79115500d64a388c50ca603bc08f88f31e3a00d448386bf11ba20fc002800300022a9424d859d0b5b19cc55986d91a1e20741588b5a8b3b13444cd847909e7052c1f940358ca6047c479819904da20fc01a88dc8557030c462811f11e61b3455186a70d76294c31f8001120e13cc1bd83e103322d9c13688ab1e3a20fc15586868187030c6a4865b0d4e1aec23b80010cee087c5de456d88fa11dc59a421f80e636a452c40c38242044400c80c30cb63b244a386730db2126c3288d0f103a0d0c4be8d2b05a905fe35580e1043e006428e8395000a241c0bf89570b2215b20bfc21f0a3a00140708019072a241c355817f0adb06642aacd491189066608f88f303030f84669417f8a7a087c28e811f11e6038400c8395120e095c35a80ef0b3206040bf8555118a007c3b3897b177a3b5c0cc86c5081e118c49445558cb60b6215cc6db103a274c65c421f86f21ad4077811f11e6048408c803b12ae22ac2e8863f15fe190432788c50ce61b8441488250ee21f5c1d382b90745047e2b6888f043e0eb41da811f0aa9087e2b6888f1442087a01eca21024616441d783b50d6e0e3c01e855a8aff194c33e8355094115b62b686530afe241c1f48cd304da28643078c7c8aff27842b682af0d762a346078adf0072037400c456d918a196c52d8a071c4615042aa456986aa343a2aac38f072200622a4c121008114fe35b8395072e2adc00c4535816a064a299c42d16ba2062298c04b080d0e161aa83848a5f116426b851f82960f4a28ec39917bd14660a580248333241c0cc8ed68a170fbc1328eeb00be19546b44507911e2b2c27fc3ef02b6231227ec299027e23f217dc45107ea08ac23c42ab87320bec1558d1a882b004c179883f15a9085e07d8216800f001c20a446f800e11ba22bc00708ad05e6003817888a3001c22844ef800e)) (q (ReplayFast.packedGroup 6 0x21b43298f13195a241c1bd80ad05322dd41348261026504ee4ad811f11e6255c085892900ba246400480010276231209bc95b023e23cc4ab810b1252017448c80090002231409b88ab027717445b3824f0d3e34b448387eb195a0a3c3298646826f255c085892900ba246403f81370622027a09bc05d123204dc1c9890700fe14740458957021624a40d780770186256c08f88f30002231422f84cf154a0bc4447831b04ba13f209bc05d1232255c0858929035e01fc03b80c3171639fc3428d5a818701fc22c80c2806f01fc1928aeb0116147401b413382660164160874b04b637ec09a85ed03f904ce329810b0e3a088459487bd04b61c943fe8af3026501de228822702ba11e421a846080bb256c02e888f12ae042c49480090002231403f811f11e60df45b388ab046604dc4a380770cae334c4148de3120e1dc43aa840f131a03bc23741378002231400483090d7602fe669890680ef24e44a78957023e23cc1648001118a32cc706886d06fa00243d880770ece1e144e981e7010e319c65b876d0fae251c32b849080bb255c0858009000223144a7893910da04dc4a388d900be195c4ad811f11e60df45b38cd702061cb45a48c6f0b9e170c393874d105e31b43b3896d02d6319c3c28823026a088436c836100ba036405f828f081e0f4c48341378906255c0048c6f12b61d9c3b7896d0cb21c2441186d90ce6040c2968a230e22104a05fc65718de1d9c4bd813b0eda1c1c3b78ae50f0a040c1be8bf904d2017c2c1816b193a0b0409b86f9077d01de55a81411ce900de03f883f0116022400c804b06ad00264ad8001118a047c47983e1120e1aec1f5892907de223c03f8009154a08f4455804f006e255c03b8457123100de4ad8001118a047c47983e1120e1aec1f7888f0612251c1f58009154a1dfc45540098012256c00088c5023e23cc1f58929006e117a03bc95b023e23cc00088c507c2241c35d83ef111e24e443689e70c9e0c244a3849b00ee0f5414789cd0c9610a43f587ed10fe260c41883611c1a1a4477b4077800223144ad811f11e60fbc447859107c214fc483403792b60004462811f11e60f8448383eb12520fbc447807f00a2246401b8001118a256c08f88f307de223c1f089070d76279c327853d07d624a402780ab081e0df44a789390612251c1c086e50cf619d441b882f10661e2c4c187b909360fe436d83c30b4e32dc0c885d4806f0004462895b023e23cc1f5892907c2241c004804f081e0fbc447807f00a224641be895707021b943398837105e1e2c4c183f713460b7c73e88aa8013256c00088c5023e23cc1f089070d760fac49483ef111e01fc23c8367029610ec1e983d704ae0a9a000c95b006e0004447800900fe047c0f9836b1bdd00de000888f001201fc4ad811f006e0dac0f940378002223c01b88ab001201fc08f8e1b03e60a8c0ae845f081e013c3728089105e260c1054001806e22ac004807f0dea23cc03b8001120e0f7c4948aa508be02fc0e4833b0559072603f80771bde256a05fc07f00ee256c6f7807f04de00dc45586f511e601dc0048001120e0f7c552892908be103c12a831d0ce63792000c001006e22ac03f80bf039201dc119844108be1454027801905422a7a0e4c149021a305c0128b210872000205fc077006e22ac1128a77000101de03f836b000100de01b800100fe09fc03f836b12b600dc6dc894712b6047c47980bf006e013403b417789c20a8c0bb8a3a817f256c03f8009120e047c47983df12520dac01b81af04fe196c6f7867705ba1a2403684fa80ef1dfc4ab4037911e00dc004807f12b6047c0ad81f3128e0dac328807f04fe196c6f782dd051e014c24d864b0fd61fc44c187a90db2129c339847d069500de241895b006e255c03b8947017e15f444740bf8ae200dc4ab8077128e194424d80bf0012013448386d91bca20741dc8b5a817f01fc339827f0cb62d5a03bc00902a20e7a01bc53d0ba2041c4ad8bc10aea251c36d852d10461f0c2b6854a801301dc455800912321074479837d16ce255c01b88291bc61dc4213898d120e03ec447895b009b196c128403780ee22ac004891900fe000c494836b0db61b642e286911c1a19cc13f804d085610a465b80ab12b60d2c32d8def006e08c4283404d86fa1b9441b87710f1626340d983f88013120c001892900fe01dc0e4800908660e4c05f832d048a009402686a515290cb60f781ed14a102fe001892900ee22ac11e80bf111e03ec4ad8003125201fc1b5843308c20e4c0ff86bb10c604d410588290e1605a42b88d48841701fc36c8673170d00260e480771156241c4ad8009111e03ec10580ab12ea25b4411876713a624e443685c50d223834662420b800624a403f807706d6012c12281ed08061a246f74009800624a403f836b07ea08ac270823d08b60bc4201800912da208c36c81ab8ce609fc18e400980fe0bc4001892906f601dc455836b0fce25d41d0895701de09741b284fb006e00240d58ac50b7215720e4c95b000624a403f807711560dac22f840f0866012c483824f12ae328407780fb111e16440b9407780fe000c494836b035e01dc48c81c90186117a0e4c07f107e05741a781a30386115400c4077800624a40e484cd00fe09fc1058003125201fc0e4832d06d60c6c045808912b611a40ae833b05aa) (ReplayFast.packedGroup 6 0xbec4468003124e07b4207843708f2000c49381f1120a34bc461841708b907b6001892714321144230830d08f207b420141f18866114423081f108f1090e117824300491216001892681cf01fc073448387a60e54153447187de230a237c07105ad117622884610486012a22dc09909e5115e29b823b12c1115607d850a816302c411043fd800624aa020c04107f910f60208534808f010402340c980820322043c041010d064e0208192837b01040de4423808225ba016c04100590876020821c883b0104694441380822b6a06cc04101b110460208d16881301042114221808208821fac041191d0fb602089f287d701042ea43e7808213121efc0410f6d0f0e020871c877f010420443bd80821ec21dcc04115390e7e0208b28870324dc4ac437f8486013a096c1af02590d8e5dd811e81f3044c0928077000628a43fc40c399a623e204fc5b90b761ae203bc003119d01064a98077128201044a58575008226144a540778082252c282850100ee027c2e3857319e101de32c8041129614b4282850306c615c46054041818601dc4a9804111da03e401e888881f3254c02088ed02aa03e40ca40c38186027e4a9810b013d0d8e367895286b308940c340c392a60d64281810914062804061890086b3194c4a988bf02122802064cbd301910cce1f7833286af1944349416d87c605b21a7c3e306fd0cb632983c283e307c4196433b87c6275207cc58d01f10cde30086ec864f18042cd431b8c0217a2188c6010bc90b0630085a0856f1804294426f8c02179a000c6270001095e310800084ab188c00042518c52000211fc23f0001090e1218000845b08b4000422f845e0002122c5d90001090630c80008477175c00042358c2a0002112c2410001084e30d80008417185c00041f58c3a00020f9c52500010776308800083b317f400041c98bba00020dcc5e100010626290800082a3177c000413b846a000209bc613000104ce2c58000823f165c000410b8dd60002084c589000103d611d800081af161c00040bf89ee354203fc593000101060208953073a01fc44483ef07da0f8c45f89231202324c375815f000101fe04f80410a0601fc45f865318d6077441982b70f9d01fe4a9865b00fd01de5dd89408083254c0208077117e196c001892300ff141428181b900021b8c5dd883512821f4c0a8868d129501de03f89410caa31ac41b88330ee21ee403b81dc80ff01044a985050a061b8c41987b90ca6192c14c83090d762402020c0410002222428285030a0201fc45f80bf1282161432a805f095237ec3d140bf9112010403f800112a6065405f894a80ff00044a985050a0601fc4a080bf1296163453889010dc615ec09f88350fa60d8a05fc5050a0216042e38cf08083222406b80bf01ae254c28285030ae216242c9894b1282000c08180a70082248c6b687d5117e17443b888a5131a027413640d792a61bac04f40bf92a6027c501890106f602fa061c8bf0532192c3f6883118d502fe6b88889027e141428188bf0532084c1e2856f0ef21a743dc8410813f000c491407f97760002020c5050a06140402f865509521e8c3e5897d0ace1a7402040778a060104325869f1a1101062818644806f1aec0c440358dca1b8c2168b848033109c1ac40118912163c02040018002120a004c5bf16fd00064ad8009111e000c4948011123200d400088c50ca6006432587f30fd61fc43aa89830f521f4c70686db0db216fc03b4019806e000424c8215013d00260018929006e004448c8035000223143298009003216fc36d881d105225f43b886470c961a7c44583a304ba03bc0f1809e806b0004462828f053232b44834019806e164403f89a50e56012400c851d04ee105401a8a26802300dc00088c5129e24e4436837d00221d9c3b6896d0f0a274c3eb88231c1a1b6c36c85bf0ce619ec4ad83bd128e195c63386e303ce16940438491196d01de01b8673077a251c00088c50cae19ec004894f127221b402f807704d209842be849b15ba009c2b5868f0a3606f203bc001118a017c0048bf90d1e009e2be8dc4802300044628009156a098412e898d004e03bc01b894f127221b4329801100ee03d43ff882f12b6078c4a38c670dca10ac5bd8361092100464ad88ab000223143298009156a09744c680ef000624a401b807f03c6251c0088327069a0a5c0ae80c308f202fc3a583770582223c029859110a102fe4e98c66802300244c68001118a0df455a8261004e01fc182893910da02fc06b801108561b946f188371c1a1e2c2a183f6817f0424008c0090002231405f8009131a03bc01b8001118a2ad412e81e3128e22ac001892900fe253c49c886d0216223c119801108f2030a085c65304c2009c03083e706c2146c68786990cf619d477a896e821300244c680ef000223141be8ab5115609840138003125201fc182893910da076423c80c3154a223c030842b18c61b942a187b48187000c49488ab001207d422f409f8936251a03bc983090901765d78e75021211c201bc05d1232255c03f810b125204dc09d88ab00ee030c01b809f087a117a04fc30d013d00de02e891912ae042c494813b115604dc01b813b115601fc02e8919107e255c085892900ee117404f830f08f2067c0e68f1d111e03bc0ec83430186256c08f88f300120004462894f1272)))) (q (q (q (ReplayFast.packedGroup 6 0x16e099835880a7020403e83830879007646389d7145a202c00e83b4808b231c0228283181e01164638183008a0ff4029814d05420a8c147805b0866117c23083370485016e47a889104da0df407688ad01f6016c4148771131a057c09b405b92b21b646af8e0d0d22171433988df04fe016c4a4865d1c11016e49e88710ca2053c3d18dab0fe61fb43c5883118ce079c1f6851b00b6009a076c95902ba03b44a4814f103a1b646af867311be09fc268414f8ca236b2076cd8311ea0df432e8dcf0912201429c80ed0aba00942df81511b52057c126414d91ea0a8c448814d026f090c22f840f086609b41be8199026e237a0a6c8f50b020cdc0af85f7098e22b2029c8c7008a0ff40c1823f00a625640a6804f081e066437288df105e260c245827f0db222b4339899a829b23d444883d3026a15dc2968e2508be03d458e88ac80a708fc47a88c707fa01140c1818711be014c219826d06fa04de219826d081e310c41b882f0f16260c1fb86d905be06aa029c18711be23d444883d3026a053c1ea86b7194e09f41698053005e00cc0c8855b0ae204dc0a688ad066e13ba0a6c0fb0299053e1e9814f112104de09b823508cd07fe2be81df8ca2126c1a381de83df15ec6f0414f8d52118422f81ff03de053c60f82130af617cc4f285bf0ab221ac16084ad095e0b6a109c6a9042609042ac4187830e103c0cc418787a62244438893d1abe20744e981870d4e1aa462782c51292105c06b84890472395a0c3c89110e224f41ea818712920b162be82aa847f388c46341c58c6a19bc35c414d841a379c5a9404587fa08fc4a48183118e135c21d836b112205341e982c5059a10ec52188df0cfa061c1eb86a7082e09ac31f8959100a11f42bb852d01ca22b467188f5008a357a0a6c36b11be19f426b8343029a11dc16382a1100a36842878697038a1ffa163c14d1cae19740c382d91c1e01ac3538a53100a18fc5cf8487065508fe46383fd06d6237c1a1819d8ca20dca0c8cca7104200e40ce41878d6a09ac6534183918e001c1fe417b832e06441f6417780da08fc0c5410f8876147a018c22502660632003c031000e02dc087804d1289043e0038c931ade042a05bc6bb0611001e0038e5700622524039800704ba043c48d814911ea256451d84e10056060c077810d01be22b438a87c90ee22d8c224826c806300c400380b70292395a018c363006205dc5dd8224806302dc0a4800700620b445348e4682ef2eec0bb41798152081404b831b001905de0c680b702f60f3c0038039016e052472380cb82161b2a05bca3b09c202dc0c580071476138406583d3058a117a065c363177604cc4ac852d000e28ec27080b7030621c449e857101de0974207804f086602ac136828304fe09cc47a88df1c520df445683a70ece1dbc3c287091afe10f205bc007058e01b402783d2805701cc50a818a800f02dc0158006816f0da40bb402b805602dc15082a302f2138423b80ef030e042c2808e07115a39e44a4807301960f440c5418780560bb419b417989c205cc28c8186816f14bc169806d009e05dc22f402b805601cc05b852f05a502de0158a0d0b3228540398179054202dc0a4814b100a135c6e740b78542060c6c08e0711ea22b46fe8714805700ac05b804f08b201b416982dd05420f3436282e900ca0c9a05bc179016e05ee0a584d708bd02de165802b07ae1aec72c402b82f215c4165811f026625244ac849b0ca20d1c3df83cb02f60a3c15182a1050204d41eb86a9059e03bc05b818311ea019c0838805005622b2167c9590a5a151c2e888ad1c0e060c29182cf1cc905ee29783d302f60b4a1e5c40f009e11644e6806d13110b2e16583db05a605dc1e5845e8a0301944ac448b8ba234b21edc4d704560b2c0a581830d560f6c16686b51d2e1aac1ed82cd0d6a12e431f42cb8d56122c16583da891701b4027817708ce0e5c039839500ce1f6c3288b610216329a0b8c65d02e108b611f822d0049028629c80a0843b14e424580a082d705ac10e860a86d30da427044fd8b1e2582135c28504d505ae0b5860a89f7399c305445391e221ec458845311d513ce039858f031905ae05c860882d328a427940b182d202c40b544f393ae1fd414389ce899b2384262cce9113112a613480ff164d12661b5865b04fe0c7434482d483530e6c29881a900490f061f789ac80b301641e044178cba29321b8c4d706e2067c298410f821e052405b402b8292043460b80ed004900a6015802907510d1e4be859f17ae30b432542e393c20b8a073c9e101ce2234171ca21068e203a073c4171186194c24c89050532039c46d835507d212a448b8a1904ba0af4171874a89531264482841711860fa414c80e711b60d54254894506ee1d2c4bd8cf28953105c46189590932241432c86cf1a0201fa20bc95909322414141865b157e28642488a17082e245a24cc959187e280c32c894506c6324c10744918cbe117603f86ce886f146c34a422f88c2118c11784d681cf039c3398a29086e07c46678289181a1ad41c88641007604ba21bca29076a0ebc1438391101d07b62138e9281cf25640f6891719fa241407388c31402196c55f8a1700fe105e446815b17e9039e073888d13c207c2073c289075a06d435588a90d961b240738659103e25120f8c97f1442203a0f6c003124e) (ReplayFast.packedGroup 6 0xc7401142e3864a008a13ac27500450a1e143802285170a2c011427b84f6008a16ec36f00450b6e31a8b9885a3171c10c40f781ee2e5a167c11f000209542758526859b0bc4011412385c628844f08123092a11d206ec18b01ba0632125c079006630bc73740118d660f1c00840f181e2008a091c123166e092c2ad408193060202165c04f08c10b061ad843685130a2401142b981ae2582149ca2900450a061ee802284ff16941f542238cba09fc6db4101877e1cfc11140d98202036213bc52d027e2c4c2bb8bc681b32ad415c85c101b104061bd810081b325b441187670f0a25ec1bd84270db61b644e485cb01b109ce29b896084e309dc011426f9a3e0ed2120c67d0e0a2caa11ec76b156908e632f8599166a01cc24384bd056e08f47028e6b02e508d61aa867d1c7d077e13f8022839714dc1c4854e82f301ec44041479452051c08581cb0512275c29e83b5036a05e20e5ca2904de2f8463081de828f051c11c81cb04de08d412041cb945203d45f081cb076a0a1c0ef4239828e28a4182853d007a275c11c80f50986259467481b5000a09c41438d01101908e611c855304831b2c3558c0c8473275c51483b5075e0a1c3558097040a0c6c07641798256154c0bc41df812e0814188416582ca13320a3c463081e051a05cc0b908d9057604288f482730e0c21383f6813b18bc0ae4085858221ec11c800311ca0904085808511e2042450188e1140209ca042c2c110f608e400188e50482042c04288b11926238462589b9106232e404e4085827217ec11c82c110f6160c2f7849b0ca2000c47288e71092017c6c382811802238409a86bb03be29cc149847d08fe120447189cd0c961fac3f68084827308e435186e2810b0b0443d813910920ee409a86bb11ce103c21483d707da021435a8397072a19a433987f7058f398401142c58926008a042c3ed010a1042149c13511ce0a3c149829707b20f4c1cb8395009e1fdc055801b08210a0602f849b0b0619442cf8b6905021e8c3e88297004e129c3dc84db0a363bca160c2390ca2000c47282410216239c424811f044a1b3c501865b11c222c413ec299029d09061208238849b1264011409d84da08e4625800311ca093408582390f9a25c40db8897013a09ce6c388b0849b239c42480c8847323ac11c858d11e201fc2f9824d10f633643e189b913fe33ea126c8eb0b3208e2115c099045607ec1f94241893e366a11cc23900062392020c653053219f41aa857f0d2610b421787fd101225ec3aa8387008108e6120810b0472238447585f3189e09f423b8837105e20d4471877d12e21f4c21386590d9a1a9c354824d116209cc43d815b1b2909f6120810b047223844758c4f08ee20dc41788350efa25c43e987e30cb21b3435386ab0d520934458810b0be623ac139887b02b615ec6ca8a611332103c47888971d362a645cd8eac84e722c44758155166a114c23e852d0b8e15cc2a2424d989e20cc3dc8659106a1f8c3e9882f130625c423b85f3055e194c4d9869d049a002447885c70ae62cbc5558e6d0c15002627e80091531093643d821514c223c2120c8eb047f196436742399ba623aa10ec10b01d901de1398076842f22340ad847084270e747278890840f392444841e9808a24220d5c6d107320bf20c8c53902a5061e06b8456829b092c1d940818d2217143e08e0d077901f610e855e80ef18cc20b40238046225403b8ced13c207a2011c14d00fa020410685cd004505365a9808080ef061c465808100fa23241f18077029a085c44a41838ca61fea0a6c8c9010205344578ecd030e232c03e83e30102060c3b988da8307237c0c388cb010201f4548858d0d561aa43528ea501762fd4207826d1a6a10141b887e505f2133a0a6c8df00fa23240aa82af0306236c23b82150299060e0c388cb030601f20c3c8df030e236c35d814d1bfe237a0c3cd6f0101060e3b9808082bb0a4c323414d9d9a020209bc2991689016602c839e81db0424365408191be01dc08580810d9e057446f80770216020436780ed0cb622ba076c08111be01dc085807d1406361c465408191be01dc03e81550ae201fc08488d511b6126c32880ed115e017c0408d870d86232c09b820f119104de29688d1108a0fbc0818b4f026a04f409c8a73119a0df404a898d134e18b43b685cf0b86021c1de87071dc903b646f807f11aa01dc08586510936042446d852d0ae2111c03e88450cb62afc62088c9027e302c306828106f6040c1f185fb0e4a0a7410380b08103237c03b810b00fa31043678d8700fe235203ec8df010201f407688db10f2237c2e3890f0ce63b342e383090cb21a9c31d852d0ae6336423e8cd0810321e446f8137023e020445788d1108a194c00188cf1406089436788cb0cb20a640a788d4826f237c09b88df10f2285c76640ed90f203b40a688df186a232c04088af0006233c14c8137186a193c46588d1108a08940a7815d8cb223520a7c49b0c962734207842d08ce0d0c43f414d8842237a076c87901da237c00188cf021616440a689e71a8e1224766414d821604de32c8ecc81db047444a88df0006233c4f8810a8103237c32d88df010203b409b8a7d1d9904de2f984771d9a1b041488073166a236c25e847d0b8e14b42b9850f13c503b646f808106123b32040c8df023e1b3c03ec10b00ed)) (q (ReplayFast.packedGroup 6 0x37b45a980090466194c32c830915461aac35d8905189e059c1f08299106e103c3aa845f080e0e140cf8366818b048c04240bd80ce02f404280190cfa1ba46be88c2817b019c78880671baa02f40038905084e066405640bd80ce230c04883090d76060448240919e22019e6ea803380ce00cc048890e806716fc0db80330b9a0022019c11d046635cc0c68559144e00cc35489e7096201e404c80c5017a06440e7844115cd024633e8e0b0b7e1734004811d046635cc15a8d45144e2e3c0e8819507ba2b9a033ce0b000e16fc2e681b7134a002408e82331ae605cc2788153176a019c0fc81cf07b613d404841b78b7e17342af81b5823a00220cac0a1060d05d60a8800882d70df475d4169930601720b2c2a505de2e7a0a7c3550cfa17aa0a1c579094902064b4808081eb03d4004c009115904f60508d4281f319cc17840c3880a0282056c323044501760a082c91966383402e83bc80a30894028405985be0bc2004c0ad02ca224c3298009010a006433e8355113e20f4001889d0d261ff407c887502ea016432c84cd11463c142be8346815b002404280190cfa05946be889280871aec0be40098006010c0aa8165112620f406186a70d521aec44c83e106f602b407c8efd0be6313c6288659106e20cc3ee881d0efa1ee40048137030622a42b181430b8e05aa07cc1651126030c35d88990532000c44e8653113e20f408f810b044a1b3c0a786591145030e001889d06123bf408f80ca808705a4223887502ca224c07c810b02ea19640218a030185010e0b288931146017c1f78653113e20f42b881091152010c0818f0518020d1c5a781ff0e4a1d2c09e848115e606f40c2c34d044105d60858165112630fc367807f018503e60b280f91152065477e40f982ca224c43a8e8f113605d407c817d886606c20bac6bb01f303e444c416582ca05a40ba800b8cb6042c2488c8b187e2804353810915fe2ef4005820082eb05d46b788a882eb059477e8e63152105a6001889c82cb077c32d8003113a19f40b286d91132207461f89d3189e042a0b2c283010a0dec0ef825d0006227433e8ebb0db20f8c40e887513a61b8c2f9811f0216280202cc65305320fa434984a100821ff4404842d003225f412d87710eaa021404e84a900b103c613880f0828f109c13640f9907a03e2097c77310ed045e00983970749015e1be87850e1e199c02b40ed8c6a0bd4338403b8032201201bc34313a6371a00cc0370076006408b8904803303b401d8019073a045c2e38164822f0e2c1ba403b807603b667680ef006e006414980ed167a07c2076cced01de00dc00c8b3d111900ee08b80ed025e0a1c1d68ced00760a1c00c80ef0d6a19043398846825f00dc676811701da049445481ef0031045e1c8837481f3227c06440ed82aa33b401b8019025e0a4c667846b0f1e0322073c65915c500f63978d0d14cd00de1448a190a7a00641368a2b006e051c1d681b5007a0ed40b486b702561ecc106832f02ea15c42e681ec806f28ac001801902f209b401b838b08420a6a01bc17904da00dc1d8812b022e134a061c8a3008621d203ec07d0ab1006600c800301da0f4413680c3084223e466988b709222afa061c019000603b414483d104da030c03d8c3f1406196408480e71241030e6a78ce1116e108406140ed99da0064076807f047d03b600c817d05120dd41e88c0f0d5609b407686cb023e039c44388ff17da22f2073c5710032039c001852d030a05e407c8b1d1139061600c80e703c2092c0be818518b6224c4598c4b1ad606da0bec27b045e0c8c234824302fa0d42125c019157e21da0f0c2930032039c07781e118fe39e443a41e1855e06142b8801901ce03bc1ce805f06ea1ad41c683ab04da078426681750076190433980e483c30fa45e241858526078200cc01902ff0f441364019800609d4085807b02f2006447c8c13113a204c35d838b0216121420881170256092c24b86b904b2308200cc10b04ea0edc213842102fe10dc242811702560a543fc838f0c6600640c24437934603e444e417f82160edc2108427070605fc0bc427580060ed41438275021627ec3fc4421860205e2125c10b0d6e092a1dfc3bf0c7910460858003124e042c208441594d223e2208c6b10497000c13c40238496008a111c2230045072e0e58022828f051c011416982d2008a202ce6f004507c60f880228127024c01143fd89fe008a17dc2fb00450fce4bf802287bb105401140db81b6008a15ac2b500450e26228802286970d2c01143338712008a182c30506650f6e25f802285b70b6c011436586ca008a118c2310045026e04d802287a713b401143d19e66008a01fc03f00450f3e66d8022879b20fc01143cb9dce008a1e3c92500450efe5b780228493092401143b995e2008a1d9c4a300450e1e677802286eb30340114371860a32421b7c81100450dae499802286d324fc011436788f2008a028c05100450d8e5b2802286b32e34011432b888a008a044c08900450c4e189802285df0bbc0114317862e008a18ac31500450c361868022861f0c3c011432786ce008a17bc2f700450bd617a802286330c6401143258d06008a045c08b00450bce179802286470dac0114091860a0242190c30506e90c7e1918022863b0c7c01142fd8642008a046c08d00450be6342802285e3) (ReplayFast.packedGroup 6 0x444081030b06047c1558dba82f3077c03d88e504ba2bec440815b0206047a072c001110101ee03d80e5151a303c0bc838b0d76080a0bcce2301cb03940bc8db511f103960ce8179003201fc0f088b71a7a29c435588f90cfa039401f8ad902263c6c1d641e1833a01fc0bc8019123a21540208dd311f106760ce853d0cb60a0c20c419d916e00641b8819d1241073624d81c6835f06bc18d408f835e023a004c1cd0011074e0e9800883ab075400441b9837200220eec24500110766113800881130224004408b8116002208cc1190011049e093800883af08dc00441d18466002208ac1150011044e08980088237046c004408d811a00220e7c5e30011069e0d3800883430684004419f833e00220e1c1c3001106960d280088347068c004404187d20102058cc37016103de08380f6837b000c182400f87c6003a0dbc271077d053635b814c83331b4c4b1413787c204da0b2c27102c9065e1cc83dc832b00646414193814213220c8c0071471033631880cc82b305640c840c18182123a0c8c301125505a64b4816882f70bdc20141739c1a05460a886da81671acc2a8864080430a6455a87670eda25ec4be870710322d1415e82bf01661024323864b0d3a18bc2b180210df5054e302827e82a31b6427283ea829f05744848e4912e904ee29b813304761562094ce7f001104961498d8107e62712091c1d7001100ee1f98a21052600ea08fc67d1d150476558898c821b074400440fd998e0022076cee3001103563e38ab4819b0c9420240cb8bb60022063c1c91581031624682c680670fdc1fc82eb032e00ca05ac0fd01f623c2055c1d91369028e1fb83f905c205ea04cc2651d75024e0a7892080f304a40044053918e006e4f0809904da000443b80791186006442088b91abe207441487850e72024c1d68c0f076a0de41c888b301de1fbc213801b024a02d400485d10326014c1044093851a01e44618019000221dc33e80928133000443b80791186006433e8e9f143200e44f080938fde2f84072800880f3275c4f08781139e1fba01fc427033100d6244818701e100ce1f3875a800300040198d6f023d00060018001006a19643038dd506122a8c35486bb08ee00fc45b867700e612f410581f503ba07cc01580dd02a62ed43fc80a30b7a3b244fa8321066500fe00188f9006601ec47280d502ce3574213824f1216002401f83cd00f21fe436886d3021a2fcc0dc809280bb1d9c40e805c80f304ec1e687f9021a068c1cd81d10816091403c4035800200d408586068123183c00c406786aa19f462640359ade00ca000c067006600042ba80348003000c490810b00021b2a01ac0330ca202642df85d1001204ec01a810b1402280c12882550a1e17b411585ff19f2132c33e852705f60caa01ac03301321744004813b0b86173c2df86510006247442a807b11ca02446a488b7006a14b424d834718161ff440e85ed0bf6383412b8087176500d645b88e510aa247401a88f88123000c42a891d0ca21aec47c852d093600d460588b70bda196c0488e9d04ad026632880330a7a000c05586bb0002247442a807b11f2239424d837b006a22dc32d86770122399436b825d03be207475d859f07762f5a01ac49b180200d2000c22502162804000822b0bfe132c2d782510a4e033423440018216089435d82cf000202640638da68157032c6a48033000601ec47288b710aa2474328849b180200d447c8347103a1b6a01ac52d06f6060c3f587ed13061c7c4188cb30c5a00d203cc1b906dd019e019853d1b92171c66c852d0be6313c3e189b9165e20d455580ef0fc604d427d404d864611a2019c0330b321644788811e8067000c019806700f6249c472804d02a204744d285590abe289c6a28b8f0d5201246a68d49014222dc06a833307660b6c076833d0d1501360018855123a01e445b804d1a92196c14888f91242194424d80910db2341c40e851b0a2225f44e9835d00690246339867d03be294a03cc00300f2242c03d88e50122060447c40918ca6000c03c890b00f6239406a82af0012215448e86bb0612248424d8091134a01243fc863304e20e540b28595045a0a3c22d89cd0c960094214842b0fd602ac4c183c30d22171470683de812316fc0e4823b0db62fcc199881d0c6210144be8bd70c96103c14783d5087e0e543fc4079800601ec47280d500f2357435d839313ce02440e4823b17e60ccc318825f080a153c13880a081230e4c35d8003134a1cac02486370ff214dc1e9827102ca0ccc34580ec80f3000c03d88e50012215448e80810eea1fac417800300f6239432986e30dca103c03c88f90d760e4c1ea8309051e36ac4904079826e15940c140678066042c03c8a0100cd01e603c80330216280446140798066042c3678225055e019c32c8945126a21a4367864f140609f4482406782161b3c3278225186a019c03c84b304a200042df85ed15a61b8a03cc22501ba062c0a981fb03f2095400084670b7e143c1a186db13ba1a62033c10b13021aa461a8225156e019c08880790316054c04c822b059d01e603c8099018e0944000823b0bfd019e11280310ab201e411d8099018e17fc000403380ce02443678659006602f60018eae8123019c36786591e21019e6ea80670122001c23b82391e2102466ea8067017a09b44618091018a))) (q (q (ReplayFast.packedGroup 6 0x260c0408172812702dc4728083000202e432d8a691b7603bc47c89750ece220403d85091241020e01e8eaf01720084242807f019609ca01ec021090a038c01e8631015e06d408a81270ff2020c04984890179024e44080b711ca2bfc31f80f1116e35e432c809304ca0dc44908d651011020e0108485015e049c08a87f9007a18c407180b315fe020c07840b3804212140578127022a1fe40da803d0cc6038c0778029016e239448e847d0aa202cc47c86bb1c4e071412f82a1121635e44c687671bf609fc10c40b380f624843288881016e239442a837b12ba0e8c3b3876f093615f46908ae50f5205b419a8aa901e60a7411040af807a18c4010848501c602cc23e84950aa20004010848501c602bc118865b116e01fc490865101de02dc4728881025a35e402f80e10936361c2be88f9094e1aec3d5825f0ee20db2057c07f124218c4010848501c602dc47280b900022204096845501c2037c45b865b14d218f447c80af007e242a059c64115fe020c199403d8042121407180ef01722fcc6a680db00fe248408f8333016619041a580c70a92173445b80b711ca22046bc803c823f036c03f892100421214071811f0282048444041418cfa02dc47280b90042121422a881f116e031c3598afe823f19f406d80b90042121408f80a10ff2031c088888100fe207c490411f81b602dc00980010259036e010848501c602dc47281b5022a049c0e788810ff218cc124847715fe085445b8d791242036c3a881bc81ef032c513402981ee136405c8021090a00a408f865b03be078c1188bf3144e02f411d411f916e194c08f8156805300a4041c6bf116d00a60108485017203dc014811f010635243548e1d0ab202f40ba40838cf6174c04184e7104e050208fc5110a2601ec49040f781de03dc08f8659124222dc329851102af19ec683411f81de03dc45b80b711ca02e40a088290ee2007c20a40f7816e239405c865b14d223e41bd814110521dc41d1800112b9039629c811e8053039405b88e501720554014815905da35e2014c4e309be19ec26080b711ca247442a80f701f6263c0148829028100a607d87710e72018401483a3037e070445d81db1355050633d86d881ef137c33d870508fa03dc06dc0b711ca02e401084850abe155c07780e3024e1acc57f80db1dd622da07bc021090a05d42bd80f6823f0ecc0e540f78cf6136c26f8da280e312ec25a8071056d03ae1798197034e102a05bc0b901d622dc6a48021016e1212075c65300320dc41b940d18f461e9c4be88010c960ca434c40b980420aec242403d841a00f205bc6ab04f1026e6fd872480ff0084242858d0912196403d807f160e2934071855f0ab616c427b81ae80ff0084242858d00f61a9c6ea86c680f7196401084850912163403d8477096901ee0108485030e1964244858d03122fcc3188a4d01c6157c6a3820b0d8d008603d892102f20084353865900fe1b3203dc11f00f6239405b80e500f623944d6811f116e247442a809a816f00046bc40ab8fd6029e24d81828043000408f88b700f623946bc891d10aa05a40008881023e22dc010892100be160c03d88e5020635e43938af30f4a1f343f58653123a215424d8027014e0d7419680b907c9027e04f872513a60bfa04fc58300be326c579409b8b0617dc081805d02d20b0c59189d30e4e1d343ff85cf0dc61b9457981eb00ae0d840c240578ca60ddc3bd8699052e146c1f64021823e22dc35f809b1216039c32c811f116e01ec07585a3013e389c6ae8e2711f223941be8653123a215402e8b6712f61e1476b8bb7084a02ac3fc80d1004209a41308e750df2015a055c97b1dae10945db878506fa091c129863d0ce61b644148771156a007c0a080f71cea015e29683fb00ae086a04fc09b1216047c45b807b013e23e46ae8cd2813f026c485807b11ca0df432c811f013e097431e86730db220a43b880b7110235e45f2409f8d7603ac04f809b00f6239448580e70cb202ac23e863f0c7609c433983190ff22acc29d80ef020e1ae42d981d481d7026c03d890b0cb2047c45b86530666067431d863d01a211f412e802101571aec08f807b11ca02ac55a83091af102ae03d88e50ede1c240008e5d11010086472837d123a215447c8d5d0041026e32c809b02ae0e6c0558199066606dc36882f70d7219c4075833f0819055e03d88e50136041c0738659033a1fe4369847b04e218fc31e847d0ce6174405586b90a56055c2a540ab823e22dc03d88e50d7623e46ae824e8137039c32c809b033a1b4c0d3847b08160bcc3fc409b8cb2047c45b807b11ca0e6c0d1809b036e0664369853b0d76217420588f9081e0ce476b8bef015506de1998aed17e5039e14580e6833b0ccc0db80c50ff106360d1809a80d301a408c818c816310bc05840ab83ba02ac22140cf83e6033a08fc19d02f201ec47280011102040c08f865b0db61b642df85d10ce619f4321863d046218ac35686b3038e01fc0ad84e9090e29c45f988f9034a25d44e585bc838f11f403d88e50002220408189210936288c20d81c6833b05e403d88e500022204081811f0cb62074414882312fa1dc43e1833b11f229a42b8807f1326073449041798002220403d844d11c9047e07281790d76077c12e807b11ca040c0ac811e82f3077c12e807b11ca247442a81791242) (ReplayFast.packedGroup 6 0x32446389091caa0744669833702ce09b4207846506ce067c20182f3061a03cc07540c9866e02e200ac1d10912163c0da80111c3a20b46a380bd01ee1adc29c816f0766005202ac055019622440d984c5127a21c406440ed8cba0a0c0c989f914b5034e32e832303be0b546d482a3009e02dc1b440cb80aa22440ae80cb07820112065c15d1122081c4d640c38cba0c8c0ef8079018608c45e586d3034e032c21a814281971974156846f05ae06a403588048153075c0ec80b700960d9c0ab405580aa256203cc1df0cba0be40c74055891201540768079015215742df81cf01962f2c448814112120fa414c813f01a609b41c18ab90789034e03c80a901da0e3435e825e815314e40a6405581fa0154448815d008a393c05480f104ca05ac13684330252034c0d5811e81a7011405480f104ca194c448893d0912034c07783a90eda25b438387610fae208c33e8355083e099c70687450f5a0c2a054c0a90d7e0112054c121091206dc2df81cf0196058c5e58631019a02a432081a3031a097411e826c81a710cc2ae80d30d5208a456440d988660d6202ac0fd040e24f4448815d1212231c329829901b2091c078899704ca0d7c3b3876d068a0d4c4bd8707026e0afc02a839e81e318cc244827101e2190429b80cb0ce600f42ae826d01de047206cc93d0912048409f81370eea25a44cb81b7039e032c0b18bcb0c62190412e80d8836f1574354855d10421acc35785370142101406682f902dd03f61578045040e06dc07e815c82e301dc24481bc81fb01dc15781e9024203f40b886310b7e105c12e824081fb01dc09080fd02e312240b8855d0a72395a0dec1710aba0a1405041b780ee19740ef8a4d079e08c435386ad0d6a05bc065812102e1044e1c88113075d06ce6078a8d0226347a01ccbd700b900b607a812906b2058c5e581b9011a074c0168039022106be246828b0c7d068e1cb83b30c8100e61718039034604c2094c393086604a20bcc11b02f10676088819501e60bcc13882f083331dfc4ac41978f8e0cea0cac2dd009600b20b6c195079503ae08880d102c60c44046831f05c6002420082f301d5034636981a701a205b400440bf817e0c420c9ca5b140e27841c8854108e9063e2438642830b278451087ef0f02219a01ec1a7007a054e0eb81d90096054a00ac6410ab620b41928014830703ac17840ff8efa03fa06cc33701b209b409a838882f32884137409b8be6026c1a740938866024c1b4413583b2075c1b3804b004a0b3409a82fc82db022402541499212000443e40a3844a231c1b48323008a030c02580f30112028c174412b81ea038c016c02d06cd0446091810d011a022c0d181a71796044440240b3821602ca03ec193025601f2088c6d1032d016e088814900b503060ba80f504a2095406081d30b6e07da00ec0190039048608a81208187030c1b186d30da202345e541598d7608720abc2cd0681054e0128143859a100a08cc8c71122074408c414180a628b45f389fb0e8d024e04980b6826b070c2014121824e2012075c2dd06ce0c9c0cf81a901d6002208fc1cf179502de0ec80b68027004c62940ff826a03fa08cc1b509e503fe14783c881e7046419840eb81162012072c9690f0e260c4c683f90dbe03bc0c781b30b7e0432071c0f508c9038600c803b112100860398a151b4a00aa001c003004224aa06fc13f026d036e2e8847281a3002420384f9011611ec188402d833e00b2063c0f50711030e1cc80ea807b069c01e81d300960c4c20140b3858a0dfc05940bd839e023409140b9858a07640eb8367059502de0eb80248167118423183270485028e5da800881270a8c24e8e4a80ff109c051407b92ea3bac0f4403d8112074a016c1d3061e100a014c1270141008605c8021090a247442a8029007a01ec331802d0d5e1b445c7882d1c3a242c2df847d0db6248440e88230ca2274c3d38c670dc6126c5c28001155215f4440407b807a02e4010848500f6157c2ad8c2f0b7e14dc5f981c9039e13dc03f863b1242193c32d8517116e113c12480c280f700f401480b90042121448e885508fa12246a68921144e03dc03d86510b7e145c24d81430af21e8c3d380d112fa1f841ae821117f61822016c029016e23940108485123a21540008881005a22dc6bc8093017a12244908d8711f21aec05940bd807a02e401084850abe156c2df8df901c902ce2be849b00be194c331847d092a12e404188e90f461eac3d2852b01421f2c3b8870b0102159c1238d2d00c2054c0f28d990845024e04988290eaa1dc400080b711ca00b46bc8881116e20741738021090a09741d0837911d214e41d98477037a0854490409390461e9c4148755000202dc472802d110222dc329863109aa00f4010848503c6248402f81bd0666190423e8083893615f4253402d80022204318803d016e239405c8021090a247442a865b14d223e46dd837b0106024c40e8829104a25ec3b887d712ea0e8407f825d03c608c449082630ca20d5c299835b082610bc01640938c62196c36c80838ce619f40ef863c80f708ec513403d8002024c45b808300f62484328803d0b4603bc01480b711ca247442a88811af202cc3b3876d12da274c38387d700af208c70686e30dca07ac043805681670ea41d18baf0d3e0ef4706877b103a0ac44e340af8f4a)) (q (ReplayFast.packedGroup 6 0x302c60083470bde17ec40e8e0d19660fb42148dd6802300540108225001225240ae84471212006c013815d0ca205544388d5f0cfa004440e8d0f0a3614444e983490dca10bc080819910e2357c40e89d30dca0fd437188290e72208c1bd893d0266007c2df81c904762f2c3318cc50b5216ac3b281bb0c5e04142554027803624240048949127a21c40138e5500530204055402786f600244a48199118e077c191893d0266009c1368427197220dc417877d0f16260c09c8e0d0db2373434882df0ce601240a2831d048e0924019808f053a23040bb402783be0c8c1128369081e012c372806d02ee20dc07f82d28037089400489490ca2006c6af867d103a343c4e9834318a9006e4848225007a231c19181df06d2028c207826d0dca20dc417878b130604e400d86d880430574448802b008a0fbc0048949127a21c400a86bf004225641c080db0b0600b4136898d043205a4161896d0b9e1d343ff882f00ad008644880091292011402f83ef1e6e24f44388021004b02043f587a5105e1b8c24d857d0052009a010c0f50a7a002402282af0cc222444a4805f07de3cdc49e88710afa17bc01081150242049c10f82710c7e11f40578082804300840ba853d127a048c088810d0112022c1368ca7004a2f2c331823102a2097406a4025834a068410281650049003e00785090ecd00ae0048949002a19440ae890906f6081c44884470936348409f857d053a18342f787250ece2074007802b12b20e040588276805724f429e8172805330041ae832d07c900861e38249017a045404b401f8cfa004436c850f103a095c4e989be803719cc02c401580123962009c63304e218f2008c67d1a0d00360ef80b702a6070c1b240098036002432c80128013003400480210075002600d800d142a00240ae801112b2174408386db103a20a4411897d13a61dc43e186e3002a11dc296854b172211f42b0801f118e194c322864b0d3e0acc1d3401f8cba2cca00ac1070ba201ec10c824f04da0144484401189120a440c38011118e1afc01a816300ca031409e400d801a22440108289002a007c60788c707d22422010c6bf118e07a41ff803f04d9007e1448c0f121200544638cd302fd00561448c0f0cba064c1c3400d801a002424f8447002a21c449e889102ba256405a86db103a20a44be89d30ee21b943718021001e07ac32983ef00ba2d9c3e0869f0f1a1c4c2184015801a00242e88958801b007c23b801b01ae003400a80750c9e061c244802b0b7e072411a80288057006c00f80d7001a01f435f8034803f003400a88c6801b11dc00d802b055e061c004800d0b7e07240ae8213003e03ec448400d81ae061c24482b914f614e4096802f096e062400686bf019900ae00d8477001200ac2df86db118e20a43b880d700ee3c9c03580a11c3a03bc010402b81ae0ae453d86b30a7204b413588c680530a045e5401f8db608644148771003e3bac5e5826d01b22422010c891008a053a00dc9f1001100561418077002a1a9c35686b509ba0ec200ac283082d002600a8001002a1964004801382161172004c0150012004c00bce23041d004e00c80ed00ce006a004ce2b002a0084042800903ae004c069804f0d7606c4002837d1daa35bc4468217002e31443b38060802f21a449a821718a21d9c40e83a11c1a39d420e4013802a02dc010801300d200ac136813502a60b3419281a703860ee428682a90151004e126867314e9002600a80210cb200a415780170d76010c219804f087210ec04480090026307c15383d90d6a0e5c0d781308013002409185b5167606b40748625017d010e35d845f064e045c021806f0012004c09882a71be6039a037c45f064e058459d848280870c5418b84e8802f00a400a8021010a005c20781670dca21f4482882f12e22c1200bc015010a00a400a80210cb2117c00b80050057060443e8e8f1209005e1b38195033e00ac2018017061a07f42d780be805300540108085005221dc461815f02060b441368043002a0214010802900d3230c09788b280570024068808d062100a632c815b01a6077c12683691b5219cc207804b0dca00140cd80e5105d008632c84890b1a11dc10a807900e100560148179002a00a40ae80690d7e285407a88c703d2011432e8073005603745da80211cae00fc0fc82d904da1a242014069942a03d405688c70ca600f405c8069194e021c0278459011201bc0674087815a117c1a1832706ce343c087814b0ce630540c583d7175212c4529403d81ea242472a8cd302ce09b4207803d037207745e5816306d61b440d582f7076603cc0c1403d833a00f40b14029805221c449e81b3112205042628041028206cc26283e902da334c1364029802a224401486bf02ba231c0f4867d010e2564558833a810f05d40b88077024100a60ae8891127a21c424f802912b20e0406180c9005a09b402ec3ef131a25b4411876f0e120df43298cd700ba05a42e185cf0f0a274c3a681e71c1a021c1de87a118e2288a016c433005903260ae889112120a641bd865307de03d40b38bed081e09b422f834306ce06545ba819f0372077412e840317960c3c1fe40c3918e07a402283e3018609b402accb910562632014c48901ae05d401a855f0052155a00ac05502f2015400a8d6f02aa256435f8118802b057402a80ad002a) (q (ReplayFast.packedGroup 5 0x2c002800f01c22fb40bf400f800a15fc2138cc8801b0014004892d10be003a005c011001a0014004805305060ffc005826d12922424438893d070632e43288837105e20cc3c589830fae04e44d1869112b2007433e82e5058201fa008c00d000a00240a0805302162afa006cbbb000a002447f800d00221afc01d4011801223fc006885f125a0014007c00f110d00360068009000a22f41ff891107e232e2006c00500120034443811b144227841da828d0fb50036004800d117a217c4968005001f25240208018801b00140048a07145a044c6734005800a00040084005800a004c3288011001a042c33e8d5f1a1e00dc40e400580260044042801f000a2ff40078e791119003e008800d002a021400f800517fa004c00783ef1cf2230a00ac1df0015003e0088085003e0014006801301b6003c0598904800b0044006810b010a03d405c804d002a21f443b83e102ce334c207800501c604ac1b381b903ba067c0bd8e3c802b0044042800d021602e407a804d1c66007c00980150036213447d89050042160c081809f0a5a30042f78005012a00e466b862d0852173c1f6401b802a0044042800d021602e407a804d1c66006a010c0110216031a00ac011010a003408580b901ea0134719801f1166230c08180550029007e0098011001a042c04281590212280400f8021110620e40a4887707c200a2010c011001a042c084801f1402056400980851c661944010805f1b0e213447d80248043003c459401f80120302009c011001a042c0048013003e324c35f88bc803f00440428009001a221c009801f128a23fc0cb8d5e803f0044004810b010a056408488ff14020dec1f180991179004e0048887001a004c4a28813001200344438011021603d405c804d11fe390c45e801b99a60056063800480270044004808510be24b40858159021223fc50083e3117a334c0b38005081e004c040877501bd004e0ba812a801b38ac5dd8011010a002400686bb110e24b442f815f03de313c41b882f10661dc44c187b91e3e004c754829f013a00540be8004802b26343a28e0d014a0f7a009c0110d76002432d80930646077c58a819104620c0c07c86d8801b2eec006800900220214443892d10be057c2f98dfb0ece2074023400d8012004479e8085001a2eec04d8886801b002479e8bbb00220214004888702be02ec09f8bf5189e103c00288370efa04dc45e800d06d100460ae80150042004402286bf0012001c33080451e6e2524028826d0036016c24d801f01de01942d68012803f04cc004813b0062058c01180630026201200dc009008a3cdc4a4893d10e2256424d852d0aea) (ReplayFast.packedGroup 2 0xc000800500120e2c1ba80070d7e0612004c0050002005c0048001076e07a432a80050716183c1ba400980122522000c005001600340008125089624240a3857e801b002c3298005001a0244484400d8016194c002800d001e0a2433e83550d261ff44be80a6801f)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  intro h30 h43 h51 h56 h58 h60 h62 h63 h64 h92 h94 h114 h122
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u50 := (R u114 Z2541 114)
  have u115 := (R u51 Z2594 51)
  have u55 := (R u63 (R u56 (R u51 Z2811 51) 56) 63)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u51 Z3010 51) 57) 63)
  have u61 := (R u63 (R u62 (R u57 Z3106 57) 62) 63)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3828,(R u1 Z6 1),(R u1 Z6 1)⟩,Z761,Z1493,Z2435⟩,⟨⟨Z264,Z3945,Z264,Z264⟩,Z904,Z1727,(R u62 Z2773 62)⟩,⟨⟨Z455,Z4039,Z455,Z455⟩,(R Z1074 u69 69),(R u37 (R u7 Z1962 7) 37),Z3327⟩,⟨Z587,(R u57 Z1245 57),Z2236,Z3585⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,(R u1 Z39 1),(R u1 Z39 1)⟩,Z782,(R u63 Z1563 63),Z2483⟩,⟨⟨(R u71 Z328 71),Z3967,(R u71 Z328 71),(R u71 Z328 71)⟩,Z945,Z1819,(R u57 Z2928 57)⟩,⟨⟨Z481,Z4067,Z481,Z481⟩,(R Z1126 u94 94),Z2048,Z3412⟩,⟨Z629,(R (R Z1310 u30 30) u58 58),(R Z2274 u107 107),Z3635⟩⟩,⟨⟨⟨Z88,Z3899,Z88,Z88⟩,Z803,(R Z1603 u127 127),(R (R u114 Z2592 114) u122 122)⟩,⟨⟨(R u71 Z364 71),Z3989,(R u71 Z364 71),(R u71 Z364 71)⟩,Z995,(R u37 Z1875 37),Z3084⟩,⟨⟨(R u43 Z509 43),Z4103,(R u43 Z509 43),(R u43 Z509 43)⟩,Z1177,Z2130,Z3488⟩,⟨(R Z678 u30 30),(R Z1363 u59 59),(R u62 Z2332 62),Z3708⟩⟩,⟨⟨⟨Z164,Z3916,Z164,Z164⟩,Z866,(R (R Z1654 u92 92) u94 94),(R (R Z2698 u115 115) u120 120)⟩,⟨⟨(R u65 Z421 65),Z4017,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1025,(R u37 Z1911 37),(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64)⟩,⟨Z558,(R u56 Z1201 56),(R u43 Z2175 43),Z3531⟩,⟨(R u7 Z714 7),Z1396,Z2370,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3832,(R u65 Z21 65),(R u65 Z21 65)⟩,Z769,(R Z1497 u94 94),(R Z2456 u64 64)⟩,⟨⟨Z287,Z3949,Z287,Z287⟩,(R u114 Z908 114),(R u114 Z1752 114),(R (R (R Z2853 u115 115) u120 120) u127 127)⟩,⟨⟨Z460,(R Z4047 u60 60),Z460,Z460⟩,(R Z1097 u30 30),(R u101 (R u71 Z1997 71) 101),Z3337⟩,⟨(R Z596 u92 92),(R u57 Z1253 57),Z2261,Z3593⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,(R u1 Z44 1),(R u1 Z44 1)⟩,Z788,(R u63 Z1568 63),Z2487⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3971,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z967 u115 115),Z1843,(R u121 Z2937 121)⟩,⟨⟨Z485,Z4072,Z485,Z485⟩,(R u7 Z1135 7),(R Z2061 u120 120),Z3434⟩,⟨Z637,(R (R Z1314 u30 30) u58 58),(R u37 Z2287 37),Z3658⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3903,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u1 Z814 1),Z1611,(R (R u51 Z2618 51) u59 59)⟩,⟨⟨(R u71 Z368 71),Z3999,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1000,(R u101 Z1890 101),(R (R Z3100 u92 92) u122 122)⟩,⟨⟨Z522,(R Z4111 u60 60),Z522,Z522⟩,(R u56 Z1186 56),(R Z2141 u58 58),Z3501⟩,⟨Z689,(R Z1367 u59 59),Z2342,Z3715⟩⟩,⟨⟨⟨Z182,Z3921,Z182,Z182⟩,Z878,(R (R Z1658 u92 92) u94 94),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨(R u65 Z430 65),Z4021,(R u65 Z430 65),(R u65 Z430 65)⟩,(R Z1044 u5 5),(R u101 Z1932 101),(R (R u63 (R (R Z3236 u55 55) u59 59) 63) u64 64)⟩,⟨Z569,Z1213,(R (R u43 Z2193 43) u59 59),Z3564⟩,⟨(R u7 Z722 7),Z1402,(R Z2379 u126 126),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3840,(R u65 Z26 65),(R u65 Z26 65)⟩,Z773,Z1554,Z2469⟩,⟨⟨(R Z296 u69 69),(R Z3957 u60 60),(R Z296 u69 69),(R Z296 u69 69)⟩,Z919,Z1756,(R (R u56 (R Z2880 u55 55) 56) u64 64)⟩,⟨⟨Z470,Z4053,Z470,Z470⟩,Z1106,(R u56 Z2023 56),Z3372⟩,⟨Z602,(R u121 Z1271 121),Z2265,Z3614⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3883,(R u65 Z64 65),(R u65 Z64 65)⟩,Z795,Z1574,(R u121 (R u114 Z2519 114) 121)⟩,⟨⟨(R u7 Z339 7),Z3981,(R u7 Z339 7),(R u7 Z339 7)⟩,Z971,Z1860,(R u121 Z2941 121)⟩,⟨⟨Z490,Z4082,Z490,Z490⟩,(R u71 Z1158 71),(R u57 Z2074 57),Z3443⟩,⟨Z656,(R (R Z1338 u92 92) u122 122),(R u101 Z2307 101),Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3907,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u65 Z843 65),(R (R Z1629 u30 30) u64 64),(R u56 (R u51 Z2653 51) 56)⟩,⟨⟨Z387,Z4003,Z387,Z387⟩,Z1012,(R u101 Z1898 101),(R u121 Z3149 121)⟩,⟨⟨(R Z543 u107 107),Z4119,(R Z543 u107 107),(R Z543 u107 107)⟩,Z1193,Z2152,Z3512⟩,⟨(R Z701 u94 94),Z1387,(R u62 Z2348 62),Z3721⟩⟩,⟨⟨⟨Z186,(R Z3933 u60 60),Z186,Z186⟩,Z892,(R u37 (R u1 Z1677 1) 37),Z2748⟩,⟨⟨Z443,Z4025,Z443,Z443⟩,Z1051,(R u101 Z1936 101),(R (R (R Z3314 u120 120) u126 126) u127 127)⟩,⟨Z573,Z1225,Z2223,Z3570⟩,⟨(R u71 Z739 71),Z1411,(R u63 Z2385 63),Z3791⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3866,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z777,Z1558,Z2477⟩,⟨⟨(R u71 Z320 71),Z3963,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u51 Z926 51),Z1765,(R (R u56 (R Z2884 u55 55) 56) u64 64)⟩,⟨⟨Z477,Z4058,Z477,Z477⟩,Z1121,Z2029,Z3385⟩,⟨(R Z621 u5 5),(R u121 Z1279 121),Z2269,Z3618⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3895,(R u65 Z69 65),(R u65 Z69 65)⟩,Z799,Z1584,(R u114 Z2583 114)⟩,⟨⟨(R u7 Z343 7),Z3985,(R u7 Z343 7),(R u7 Z343 7)⟩,Z981,Z1867,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u43 Z497 43),Z4089,(R u43 Z497 43),(R u43 Z497 43)⟩,(R u71 Z1169 71),(R u121 Z2100 121),Z3458⟩,⟨(R Z673 u30 30),Z1346,(R u101 Z2320 101),Z3677⟩⟩,⟨⟨⟨Z158,Z3912,Z158,Z158⟩,(R u65 Z853 65),Z1641,(R u114 Z2687 114)⟩,⟨⟨(R u1 Z398 1),Z4007,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1020 u92 92),Z1905,(R (R u62 (R (R (R Z3180 u30 30) u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z548,(R Z4137 u60 60),Z548,Z548⟩,(R u56 Z1197 56),(R Z2166 u122 122),Z3521⟩,⟨Z705,(R Z1391 u92 92),Z2359,Z3746⟩⟩,⟨⟨⟨Z190,Z3941,Z190,Z190⟩,(R u114 Z899 114),(R u101 (R u65 Z1703 65) 101),(R u62 Z2762 62)⟩,⟨⟨Z451,Z4035,Z451,Z451⟩,Z1060,(R u101 Z1940 101),Z3321⟩,⟨Z579,Z1235,(R u43 Z2228 43),Z3577⟩,⟨(R u71 Z748 71),(R (R Z1470 u30 30) u61 61),(R u63 (R u43 Z2394 43) 63),Z3805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3829,(R u1 Z15 1),(R u1 Z15 1)⟩,Z764,(R Z1494 u94 94),Z2437⟩,⟨⟨Z267,Z3946,Z267,Z267⟩,(R u114 Z905 114),(R Z1735 u50 50),(R u114 Z2786 114)⟩,⟨⟨Z456,Z4040,Z456,Z456⟩,(R Z1075 u69 69),(R u37 (R u7 Z1971 7) 37),Z3328⟩,⟨(R Z593 u92 92),(R u57 Z1248 57),Z2238,Z3587⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3876,(R u1 Z40 1),(R u1 Z40 1)⟩,Z783,Z1564,Z2484⟩,⟨⟨(R u71 Z330 71),Z3968,(R u71 Z330 71),(R u71 Z330 71)⟩,Z948,Z1825,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z482,Z4068,Z482,Z482⟩,(R Z1127 u94 94),Z2052,Z3424⟩,⟨Z631,(R (R Z1311 u30 30) u58 58),Z2276,Z3652⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3900,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z804,(R Z1604 u127 127),(R (R u114 Z2593 114) u122 122)⟩,⟨⟨(R u71 Z365 71),Z3990,(R u71 Z365 71),(R u71 Z365 71)⟩,Z996,(R u37 Z1885 37),Z3086⟩,⟨⟨(R u43 Z512 43),Z4104,(R u43 Z512 43),(R u43 Z512 43)⟩,Z1182,Z2135,Z3495⟩,⟨Z680,(R Z1364 u59 59),(R u62 Z2335 62),Z3710⟩⟩,⟨⟨⟨Z178,Z3918,Z178,Z178⟩,Z869,(R (R Z1655 u92 92) u94 94),Z2700⟩,⟨⟨(R u65 Z422 65),Z4018,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1028,(R u37 Z1912 37),(R (R u63 (R (R (R Z3232 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z559,(R u56 Z1202 56),(R u43 Z2179 43),Z3534⟩,⟨(R u7 Z716 7),Z1397,Z2373,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3833,(R u65 Z22 65),(R u65 Z22 65)⟩,Z770,(R Z1498 u94 94),(R Z2458 u64 64)⟩,⟨⟨Z290,Z3950,Z290,Z290⟩,(R u114 Z909 114),Z1753,(R (R (R Z2857 u115 115) u120 120) u127 127)⟩,⟨⟨Z462,Z4050,Z462,Z462⟩,(R Z1102 u30 30),(R u101 (R u71 Z1999 71) 101),Z3339⟩,⟨(R Z597 u92 92),(R u121 Z1265 121),Z2262,Z3596⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3880,(R u1 Z45 1),(R u1 Z45 1)⟩,Z790,(R u63 Z1569 63),Z2488⟩,⟨⟨Z334,Z3973,Z334,Z334⟩,(R Z968 u115 115),Z1844,(R u121 Z2938 121)⟩,⟨⟨Z486,(R Z4076 u60 60),Z486,Z486⟩,(R u7 Z1141 7),Z2064,Z3436⟩,⟨(R Z647 u69 69),Z1322,(R u37 Z2291 37),Z3660⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3904,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u1 Z823 1),Z1612,(R (R (R u51 Z2619 51) u55 55) u59 59)⟩,⟨⟨(R u71 Z369 71),Z4000,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1002,(R u101 Z1891 101),(R (R Z3101 u92 92) u122 122)⟩,⟨⟨Z525,Z4114,Z525,Z525⟩,Z1187,(R Z2142 u58 58),Z3508⟩,⟨Z691,Z1378,(R u62 Z2343 62),Z3716⟩⟩,⟨⟨⟨Z183,Z3922,Z183,Z183⟩,Z881,Z1659,(R u101 Z2736 101)⟩,⟨⟨(R u65 Z431 65),Z4022,(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1046 u5 5),(R u101 Z1933 101),Z3309⟩,⟨Z570,Z1219,(R (R u43 Z2194 43) u59 59),Z3566⟩,⟨(R u7 Z725 7),Z1405,(R Z2381 u126 126),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3841,(R u65 Z31 65),(R u65 Z31 65)⟩,Z774,Z1555,Z2473⟩,⟨⟨(R u7 Z305 7),Z3960,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u51 Z921 51),(R u114 Z1757 114),(R (R u56 (R Z2881 u55 55) 56) u64 64)⟩,⟨⟨Z472,Z4054,Z472,Z472⟩,Z1112,(R u56 Z2025 56),Z3375⟩,⟨Z605,(R u121 Z1274 121),Z2266,Z3615⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3884,(R u65 Z65 65),(R u65 Z65 65)⟩,Z796,Z1580,(R u121 (R u114 Z2523 114) 121)⟩,⟨⟨(R u7 Z340 7),Z3982,(R u7 Z340 7),(R u7 Z340 7)⟩,Z972,Z1863,(R u121 Z2942 121)⟩,⟨⟨Z491,Z4084,Z491,Z491⟩,(R u71 Z1161 71),(R u57 (R u43 Z2076 43) 57),Z3445⟩,⟨Z659,(R (R Z1339 u94 94) u122 122),(R u101 Z2310 101),Z3666⟩⟩,⟨⟨⟨Z141,Z3908,Z141,Z141⟩,(R u65 Z845 65),(R (R Z1630 u30 30) u64 64),(R u56 (R u51 Z2654 51) 56)⟩,⟨⟨(R u1 Z389 1),Z4004,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1017 u92 92),(R u101 Z1899 101),(R u121 Z3150 121)⟩,⟨⟨(R Z545 u107 107),(R Z4126 u60 60),(R Z545 u107 107),(R Z545 u107 107)⟩,Z1194,Z2156,Z3514⟩,⟨(R Z702 u94 94),(R Z1388 u92 92),(R u62 Z2349 62),Z3722⟩⟩,⟨⟨⟨Z187,(R Z3934 u60 60),Z187,Z187⟩,(R u114 Z894 114),(R u37 (R u1 Z1678 1) 37),Z2753⟩,⟨⟨Z444,Z4027,Z444,Z444⟩,Z1054,(R u101 Z1937 101),Z3317⟩,⟨Z574,(R Z1231 u120 120),(R u43 Z2224 43),Z3572⟩,⟨(R u71 Z742 71),(R Z1418 u60 60),(R u63 (R u43 Z2388 43) 63),Z3792⟩⟩⟩,⟨⟨⟨⟨Z35,Z3868,Z35,Z35⟩,Z778,Z1559,Z2480⟩,⟨⟨(R u71 Z321 71),Z3964,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u51 Z932 51),(R u51 (R u43 Z1773 43) 51),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z478,(R Z4062 u60 60),Z478,Z478⟩,(R Z1123 u94 94),(R u56 Z2030 56),Z3386⟩,⟨(R Z625 u5 5),(R u121 Z1280 121),(R Z2270 u107 107),Z3619⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3896,(R u65 Z70 65),(R u65 Z70 65)⟩,Z800,Z1585,(R (R u114 Z2588 114) u122 122)⟩,⟨⟨Z360,Z3986,Z360,Z360⟩,Z991,Z1868,(R u121 Z3029 121)⟩,⟨⟨Z499,Z4090,Z499,Z499⟩,(R u71 Z1172 71),(R u121 Z2109 121),Z3469⟩,⟨(R Z675 u30 30),Z1347,(R u101 Z2322 101),Z3689⟩⟩,⟨⟨⟨Z159,Z3913,Z159,Z159⟩,Z859,Z1642,(R u114 Z2688 114)⟩,⟨⟨(R u1 Z404 1),Z4008,(R u1 Z404 1),(R u1 Z404 1)⟩,(R Z1021 u92 92),(R u37 Z1906 37),(R (R u62 (R (R (R Z3181 u30 30) u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z549,(R Z4150 u60 60),Z549,Z549⟩,(R u56 Z1198 56),(R Z2167 u122 122),Z3524⟩,⟨(R u7 Z707 7),(R Z1392 u92 92),Z2362,Z3756⟩⟩,⟨⟨⟨Z247,Z3942,Z247,Z247⟩,Z901,(R u101 (R u65 Z1704 65) 101),(R u62 (R u56 Z2767 56) 62)⟩,⟨⟨Z452,Z4036,Z452,Z452⟩,Z1064,(R u101 Z1941 101),Z3322⟩,⟨Z581,(R u57 Z1239 57),(R u43 Z2230 43),Z3578⟩,⟨(R u71 Z749 71),(R (R Z1472 u30 30) u61 61),(R u63 (R u43 Z2401 43) 63),Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3830,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z765,(R Z1495 u94 94),Z2439⟩,⟨⟨(R Z269 u5 5),Z3947,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u114 Z906 114),Z1749,(R u114 Z2798 114)⟩,⟨⟨Z457,Z4041,Z457,Z457⟩,Z1076,(R u37 (R u7 Z1973 7) 37),Z3333⟩,⟨Z594,(R u57 Z1250 57),Z2241,Z3589⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3877,(R u1 Z41 1),(R u1 Z41 1)⟩,Z785,Z1565,Z2485⟩,⟨⟨(R u71 Z331 71),Z3969,(R u71 Z331 71),(R u71 Z331 71)⟩,Z954,Z1839,(R u121 Z2935 121)⟩,⟨⟨Z483,Z4069,Z483,Z483⟩,(R Z1128 u94 94),Z2055,Z3432⟩,⟨Z632,(R Z1312 u58 58),(R u37 Z2278 37),Z3653⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3901,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z806,(R Z1605 u127 127),(R (R (R u51 Z2615 51) u55 55) u59 59)⟩,⟨⟨(R u71 Z366 71),Z3992,(R u71 Z366 71),(R u71 Z366 71)⟩,Z997,(R u37 (R Z1888 u5 5) 37),Z3095⟩,⟨⟨Z514,Z4105,Z514,Z514⟩,Z1183,(R Z2138 u58 58),Z3496⟩,⟨Z682,(R Z1365 u59 59),(R u62 Z2339 62),Z3712⟩⟩,⟨⟨⟨Z179,Z3919,Z179,Z179⟩,Z875,(R Z1656 u94 94),(R u37 Z2710 37)⟩,⟨⟨(R u65 Z424 65),Z4019,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1032,(R u37 Z1913 37),(R (R u63 (R (R (R Z3233 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z567,Z1209,(R u43 Z2188 43),Z3543⟩,⟨(R u7 Z719 7),Z1399,(R Z2376 u126 126),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3835,(R u65 Z23 65),(R u65 Z23 65)⟩,Z771,Z1499,(R Z2460 u64 64)⟩,⟨⟨Z293,Z3951,Z293,Z293⟩,(R u114 Z910 114),(R u114 Z1754 114),(R u56 Z2872 56)⟩,⟨⟨Z467,Z4051,Z467,Z467⟩,Z1103,(R u101 (R u71 Z2000 71) 101),Z3341⟩,⟨(R Z598 u92 92),(R u121 Z1268 121),Z2263,Z3609⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,(R u65 Z62 65),(R u65 Z62 65)⟩,Z791,(R u63 Z1571 63),(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R u7 Z335 7),(R Z3977 u60 60),(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z969 u115 115),Z1858,(R u121 Z2939 121)⟩,⟨⟨Z487,Z4079,Z487,Z487⟩,(R u7 Z1146 7),(R u57 (R u43 Z2067 43) 57),Z3437⟩,⟨(R Z651 u69 69),(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z2299 u61 61),Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3905,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u1 Z827 1),Z1614,(R (R (R u51 Z2620 51) u55 55) u59 59)⟩,⟨⟨(R u71 Z370 71),Z4001,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1003,(R u101 Z1895 101),(R (R Z3102 u92 92) u122 122)⟩,⟨⟨Z531,Z4115,Z531,Z531⟩,(R u56 Z1189 56),Z2145,Z3509⟩,⟨(R Z699 u94 94),Z1384,(R u62 Z2345 62),Z3718⟩⟩,⟨⟨⟨Z184,Z3925,Z184,Z184⟩,(R Z887 u50 50),(R u37 (R u1 Z1666 1) 37),(R u101 Z2742 101)⟩,⟨⟨Z436,Z4023,Z436,Z436⟩,(R Z1049 u5 5),(R u101 Z1934 101),(R (R (R Z3311 u120 120) u126 126) u127 127)⟩,⟨Z571,Z1220,(R (R u43 Z2195 43) u59 59),Z3568⟩,⟨(R u71 Z733 71),Z1406,Z2382,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3854,(R u65 Z32 65),(R u65 Z32 65)⟩,Z775,Z1556,Z2474⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3961,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z922,(R u114 Z1758 114),(R u56 (R Z2882 u55 55) 56)⟩,⟨⟨Z473,Z4055,Z473,Z473⟩,Z1114,(R u56 Z2027 56),Z3382⟩,⟨Z606,(R u121 Z1276 121),Z2267,Z3616⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3885,(R u65 Z66 65),(R u65 Z66 65)⟩,Z797,Z1581,(R u121 Z2532 121)⟩,⟨⟨(R u7 Z341 7),Z3983,(R u7 Z341 7),(R u7 Z341 7)⟩,Z973,Z1865,(R u121 Z2943 121)⟩,⟨⟨Z493,Z4085,Z493,Z493⟩,(R u71 Z1163 71),(R u57 (R u43 Z2080 43) 57),Z3446⟩,⟨Z665,(R (R (R Z1340 u92 92) u94 94) u122 122),(R u101 Z2311 101),Z3668⟩⟩,⟨⟨⟨Z155,Z3909,Z155,Z155⟩,(R u65 Z849 65),(R Z1631 u64 64),(R u51 Z2657 51)⟩,⟨⟨(R u1 Z395 1),Z4005,(R u1 Z395 1),(R u1 Z395 1)⟩,(R Z1018 u92 92),(R u101 Z1901 101),(R (R Z3155 u126 126) u127 127)⟩,⟨⟨Z546,(R Z4127 u60 60),Z546,Z546⟩,(R u56 Z1195 56),Z2158,Z3515⟩,⟨(R Z703 u94 94),(R Z1389 u92 92),Z2351,Z3724⟩⟩,⟨⟨⟨Z188,Z3939,Z188,Z188⟩,Z895,(R u101 (R u65 Z1692 65) 101),(R u62 (R u56 Z2755 56) 62)⟩,⟨⟨Z446,(R Z4031 u60 60),Z446,Z446⟩,Z1056,(R u101 Z1938 101),Z3318⟩,⟨Z576,(R Z1232 u120 120),(R u43 Z2225 43),Z3574⟩,⟨(R u71 Z745 71),Z1447,(R u43 Z2389 43),Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3873,(R u1 Z36 1),(R u1 Z36 1)⟩,Z779,(R u63 Z1560 63),Z2481⟩,⟨⟨(R u71 Z322 71),Z3965,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u51 Z935 51),(R (R Z1817 u107 107) u115 115),(R u57 Z2926 57)⟩,⟨⟨Z479,Z4065,Z479,Z479⟩,(R Z1124 u94 94),(R u56 Z2031 56),Z3390⟩,⟨Z626,Z1288,(R Z2271 u107 107),Z3620⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3897,(R u65 Z71 65),(R u65 Z71 65)⟩,Z801,Z1590,(R (R u114 Z2589 114) u122 122)⟩,⟨⟨(R u71 Z361 71),Z3987,(R u71 Z361 71),(R u71 Z361 71)⟩,Z992,Z1869,(R (R (R Z3050 u107 107) u115 115) u127 127)⟩,⟨⟨(R u43 Z500 43),(R Z4097 u60 60),(R u43 Z500 43),(R u43 Z500 43)⟩,(R u71 Z1174 71),Z2117,Z3470⟩,⟨(R Z676 u30 30),Z1349,Z2325,Z3696⟩⟩,⟨⟨⟨Z160,Z3914,Z160,Z160⟩,Z864,Z1652,(R u114 Z2689 114)⟩,⟨⟨(R u65 Z415 65),Z4010,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1022 u92 92),(R u37 Z1908 37),(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64)⟩,⟨Z551,Z1199,(R Z2168 u122 122),Z3525⟩,⟨(R u7 Z710 7),Z1393,Z2366,Z3758⟩⟩,⟨⟨⟨Z261,Z3943,Z261,Z261⟩,Z902,Z1712,(R u62 (R u56 Z2768 56) 62)⟩,⟨⟨Z453,Z4037,Z453,Z453⟩,Z1067,Z1957,Z3324⟩,⟨Z583,(R u57 Z1242 57),(R u43 Z2232 43),Z3579⟩,⟨Z754,Z1487,Z2412,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3831,(R u65 Z19 65),(R u65 Z19 65)⟩,Z768,(R Z1496 u94 94),Z2450⟩,⟨⟨(R Z272 u5 5),Z3948,(R Z272 u5 5),(R Z272 u5 5)⟩,Z907,(R u114 Z1750 114),(R (R Z2803 u120 120) u126 126)⟩,⟨⟨Z459,Z4043,Z459,Z459⟩,Z1089,(R u101 (R u71 Z1988 71) 101),Z3335⟩,⟨(R Z595 u92 92),(R u57 Z1251 57),Z2260,Z3591⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3878,(R u1 Z43 1),(R u1 Z43 1)⟩,Z787,(R u63 Z1566 63),Z2486⟩,⟨⟨(R u71 Z332 71),Z3970,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z966 u115 115),Z1842,(R u121 Z2936 121)⟩,⟨⟨Z484,Z4070,Z484,Z484⟩,Z1129,(R Z2060 u120 120),Z3433⟩,⟨Z635,(R (R Z1313 u30 30) u58 58),(R u37 Z2285 37),Z3654⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3902,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z811,Z1606,(R (R (R u51 Z2616 51) u55 55) u59 59)⟩,⟨⟨(R u71 Z367 71),(R Z3996 u60 60),(R u71 Z367 71),(R u71 Z367 71)⟩,Z999,(R u101 Z1889 101),(R Z3099 u122 122)⟩,⟨⟨Z520,Z4107,Z520,Z520⟩,Z1184,(R Z2140 u58 58),Z3500⟩,⟨Z685,(R Z1366 u59 59),(R u62 Z2341 62),Z3713⟩⟩,⟨⟨⟨Z181,Z3920,Z181,Z181⟩,Z876,(R Z1657 u92 92),(R u37 Z2719 37)⟩,⟨⟨(R u65 Z428 65),Z4020,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1041,Z1931,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨Z568,Z1210,(R (R u43 Z2191 43) u59 59),Z3563⟩,⟨(R u7 Z720 7),Z1400,(R Z2378 u126 126),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3837,(R u65 Z25 65),(R u65 Z25 65)⟩,Z772,Z1553,(R Z2461 u64 64)⟩,⟨⟨(R Z295 u69 69),Z3953,(R Z295 u69 69),(R Z295 u69 69)⟩,Z917,(R u114 Z1755 114),(R u56 Z2875 56)⟩,⟨⟨Z469,Z4052,Z469,Z469⟩,Z1105,Z2011,Z3351⟩,⟨Z599,(R u121 Z1270 121),Z2264,Z3613⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,(R u65 Z63 65),(R u65 Z63 65)⟩,Z794,(R u63 Z1572 63),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R u7 Z337 7),Z3980,(R u7 Z337 7),(R u7 Z337 7)⟩,Z970,Z1859,(R u121 Z2940 121)⟩,⟨⟨Z488,Z4080,Z488,Z488⟩,(R Z1151 u55 55),(R u57 Z2070 57),Z3439⟩,⟨Z652,(R (R (R Z1337 u92 92) u94 94) u122 122),(R u101 Z2304 101),Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3906,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u65 Z840 65),(R (R Z1628 u30 30) u64 64),Z2647⟩,⟨⟨Z386,Z4002,Z386,Z386⟩,Z1006,(R u101 Z1896 101),(R (R Z3104 u92 92) u122 122)⟩,⟨⟨(R Z541 u107 107),Z4118,(R Z541 u107 107),(R Z541 u107 107)⟩,(R u56 Z1191 56),Z2148,Z3510⟩,⟨Z700,Z1386,(R u62 Z2346 62),Z3719⟩⟩,⟨⟨⟨Z185,Z3926,Z185,Z185⟩,Z891,(R u37 (R u1 Z1672 1) 37),(R u101 Z2746 101)⟩,⟨⟨Z440,Z4024,Z440,Z440⟩,Z1050,(R u101 Z1935 101),(R (R (R Z3312 u120 120) u126 126) u127 127)⟩,⟨Z572,Z1222,(R (R u43 Z2196 43) u59 59),Z3569⟩,⟨(R u71 Z736 71),Z1408,(R u43 Z2383 43),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3861,(R u65 Z33 65),(R u65 Z33 65)⟩,Z776,(R u63 Z1557 63),Z2475⟩,⟨⟨(R u71 Z319 71),Z3962,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u51 Z924 51),Z1760,(R (R u56 (R Z2883 u55 55) 56) u64 64)⟩,⟨⟨Z476,Z4056,Z476,Z476⟩,Z1118,(R u56 Z2028 56),Z3384⟩,⟨Z609,(R u121 Z1277 121),Z2268,Z3617⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3886,(R u65 Z68 65),(R u65 Z68 65)⟩,Z798,Z1582,(R u114 Z2570 114)⟩,⟨⟨(R u7 Z342 7),Z3984,(R u7 Z342 7),(R u7 Z342 7)⟩,Z975,Z1866,(R u121 Z2944 121)⟩,⟨⟨Z496,Z4086,Z496,Z496⟩,(R u71 Z1167 71),(R u121 Z2096 121),Z3449⟩,⟨Z670,Z1341,(R u101 Z2317 101),Z3670⟩⟩,⟨⟨⟨Z156,Z3910,Z156,Z156⟩,(R u65 Z851 65),(R (R Z1632 u30 30) u64 64),(R u56 Z2666 56)⟩,⟨⟨(R u1 Z396 1),Z4006,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1019,(R u101 (R Z1904 u69 69) 101),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z547,Z4133,Z547,Z547⟩,Z1196,(R Z2164 u122 122),Z3519⟩,⟨(R Z704 u94 94),(R Z1390 u92 92),Z2356,Z3733⟩⟩,⟨⟨⟨Z189,Z3940,Z189,Z189⟩,(R u114 Z897 114),(R u101 (R u65 Z1698 65) 101),(R u56 Z2757 56)⟩,⟨⟨Z450,Z4034,Z450,Z450⟩,Z1058,(R u101 Z1939 101),Z3319⟩,⟨Z577,(R Z1233 u120 120),(R u43 Z2227 43),Z3575⟩,⟨(R u71 Z746 71),(R (R Z1469 u30 30) u61 61),(R u63 Z2392 63),Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3874,(R u1 Z38 1),(R u1 Z38 1)⟩,Z780,(R u63 Z1562 63),Z2482⟩,⟨⟨(R u71 Z327 71),Z3966,(R u71 Z327 71),(R u71 Z327 71)⟩,Z938,Z1818,(R u57 Z2927 57)⟩,⟨⟨Z480,Z4066,Z480,Z480⟩,Z1125,Z2033,Z3395⟩,⟨Z628,Z1302,(R Z2272 u107 107),Z3632⟩⟩,⟨⟨⟨Z87,Z3898,Z87,Z87⟩,Z802,Z1591,(R (R u114 Z2591 114) u122 122)⟩,⟨⟨(R u71 Z362 71),Z3988,(R u71 Z362 71),(R u71 Z362 71)⟩,Z994,Z1870,Z3083⟩,⟨⟨(R u43 Z503 43),(R Z4098 u60 60),(R u43 Z503 43),(R u43 Z503 43)⟩,(R u71 Z1175 71),Z2124,Z3472⟩,⟨(R Z677 u30 30),Z1358,Z2329,Z3707⟩⟩,⟨⟨⟨Z161,Z3915,Z161,Z161⟩,Z865,(R (R Z1653 u92 92) u94 94),Z2693⟩,⟨⟨(R u65 Z418 65),(R Z4014 u60 60),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1023,(R u37 Z1910 37),(R u62 (R (R (R Z3183 u30 30) u58 58) u61 61) 62)⟩,⟨Z552,(R u56 Z1200 56),(R Z2169 u122 122),Z3528⟩,⟨(R u7 Z713 7),Z1395,Z2368,Z3759⟩⟩,⟨⟨⟨Z263,Z3944,Z263,Z263⟩,(R u114 Z903 114),Z1723,(R u56 Z2769 56)⟩,⟨⟨Z454,Z4038,Z454,Z454⟩,(R Z1072 u69 69),Z1958,Z3325⟩,⟨Z585,(R u57 Z1244 57),Z2234,Z3582⟩,⟨Z758,Z1489,(R (R Z2434 u107 107) u127 127),Z3827⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
