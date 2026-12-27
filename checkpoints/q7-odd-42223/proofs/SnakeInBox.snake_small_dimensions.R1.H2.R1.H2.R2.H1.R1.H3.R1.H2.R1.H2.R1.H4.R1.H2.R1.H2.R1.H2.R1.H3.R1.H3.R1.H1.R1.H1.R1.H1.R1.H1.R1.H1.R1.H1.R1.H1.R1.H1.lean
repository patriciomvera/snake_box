import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2465584 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 56628540203047) (lf 1513254010118275088) (lf 3490077)) (node (lf 5436219409) (lf 12819243183) (lf 1585320401323032608) (lf 3408215)) (node (lf 32437673631771) (lf 103366643761306) (lf 68726792429645) (lf 94568469331996)) (node (lf 123705863954585) (lf 1441187619047604256) (lf 1720444884832075838) (lf 123705863954585))) (node (node (lf 13221601413) (lf 26940786647049) (lf 22951804950) (lf 3326251)) (node (lf 15944596496403) (lf 97318524526761) (lf 13134568224772871192612) (lf 3391845)) (node (lf 88521223397525) (lf 139101174472877) (lf 1957999) (lf 126455112319016)) (node (lf 2886000675) (lf 1459208065542299652) (lf 141304224555201) (lf 2886000675))) (node (node (lf 92919001391241) (lf 58827831877675) (lf 68725718605853) (lf 3506487)) (node (lf 12147990677) (lf 3959840787) (lf 130857454854342) (lf 3482023)) (node (lf 4228112407) (lf 69823350956063) (lf 17248887001) (lf 126455917625396)) (node (lf 29139809902597) (lf 12101424440460528091144) (lf 3514795) (lf 29139809902597))) (node (node (lf 112711552966797) (lf 130304007577771) (lf 69825498701915) (lf 3227973)) (node (lf 10330320810210796666888) (lf 1396149973036613654) (lf 15638012073) (lf 3359103)) (node (lf 53330676293663) (lf 140200686117047) (lf 2072701) (lf 123158724870216)) (node (lf 99517145063557) (lf 5436448781) (lf 3522835) (lf 99517145063557)))) (node (node (node (lf 872488965) (lf 100616656707747) (lf 114912656949392) (lf 3178785)) (node (lf 10805715081) (lf 12819226791) (lf 9445746397716005191840) (lf 3539287)) (node (lf 10404368998033204142098) (lf 106115557187741) (lf 13429720636300764741676) (lf 123155772080156)) (node (lf 106113677893777) (lf 141300197744829) (lf 141304358887615) (lf 106113677893777))) (node (node (lf 22541666164741) (lf 10920940892388331929608) (lf 14564270233) (lf 3178801)) (node (lf 29139004497941) (lf 97318390276241) (lf 129757943210180) (lf 3359079)) (node (lf 8117288054694580748428) (lf 139100905971869) (lf 1648378493627318318) (lf 98967589650476)) (node (lf 11476983971) (lf 15369609413) (lf 3187075) (lf 11476983971))) (node (node (lf 900803498022609028) (lf 96218878664867) (lf 68725718491165) (lf 3522875)) (node (lf 1677910035) (lf 1387137825643986964) (lf 1908841) (lf 3539315)) (node (lf 10805829783) (lf 69823216705583) (lf 1900760) (lf 102266795671606)) (node (lf 55528894341157) (lf 128106595131529) (lf 3178761) (lf 55528894341157))) (node (node (lf 1302673) (lf 6936768500368374268044) (lf 69825498701855) (lf 3490121)) (node (lf 1261025489527668744) (lf 12752183446) (lf 7315742819) (lf 3473791)) (node (lf 53328528777233) (lf 105015911309471) (lf 1711436586065690716) (lf 126458870415456)) (node (lf 125906229502117) (lf 14027432133) (lf 3375385) (lf 125906229502117)))) (node (node (node (lf 4630618117) (lf 127005875298467) (lf 1777813) (lf 3309863)) (node (lf 14027071633) (lf 26941189365801) (lf 6778806307) (lf 3375457)) (node (lf 12483543195) (lf 139100906021045) (lf 139104127590605) (lf 94569274638376)) (node (lf 123705863905425) (lf 869299194305052832) (lf 140203706269886) (lf 123705863905425))) (node (node (lf 40134926016521) (lf 128104447385737) (lf 14564270233) (lf 3424565)) (node (lf 10182836931262867980292) (lf 3691421747) (lf 1892455) (lf 3506535)) (node (lf 8117414157133615890572) (lf 35738356244535) (lf 139654017663206) (lf 125355869110316)) (node (lf 29139809902627) (lf 6912811079) (lf 3260675) (lf 29139809902627))) (node (node (lf 24740957921293) (lf 129205167038635) (lf 15101304989) (lf 3375425)) (node (lf 3691175955) (lf 12617949348) (lf 57731139051561) (lf 3219847)) (node (lf 14966579355) (lf 96111964126363120197550110) (lf 8389615723) (lf 126456051843126)) (node (lf 95119098552483) (lf 8560262142083443769480) (lf 3162383) (lf 95119098552483))) (node (node (lf 1187857) (lf 8707709976289488437388) (lf 17047478430) (lf 3244363)) (node (lf 720660063086346376) (lf 11585104751532957909034) (lf 16040960235) (lf 92369177608216)) (node (lf 53330676293657) (lf 140200551833775) (lf 140754468831452) (lf 138553766936676)) (node (lf 8412526037914533249156) (lf 15906611405) (lf 3490073) (lf 8412526037914533249156)))) (node (node (node (lf 78582687194285503361908741) (lf 1384489) (lf 14564237461) (lf 3457321)) (node (lf 1812111379) (lf 26941055115281) (lf 59930162274341) (lf 3490145)) (node (lf 51129505521685) (lf 106115557138605) (lf 1135037413930598604) (lf 105564391079976)) (node (lf 8265006124671490523280) (lf 1153027620096835744) (lf 17249067233) (lf 8265006124671490523280))) (node (node (lf 92918464454789) (lf 1400875) (lf 12765696389844770185242) (lf 3359031)) (node (lf 10268876933) (lf 3959873587) (lf 13208364209916567371814) (lf 3211631)) (node (lf 6375612447) (lf 35738356211759) (lf 1007715) (lf 102266661453876)) (node (lf 55528894275619) (lf 44535120453701) (lf 3350935) (lf 55528894275619))) (node (node (lf 9887797121271134789636) (lf 59926672416805) (lf 16980353181) (lf 3506497)) (node (lf 12215107735) (lf 1499191) (lf 15638257833) (lf 3441021)) (node (lf 35736342749213) (lf 106115691405471) (lf 8523833435) (lf 1523770)) (node (lf 125905692565667) (lf 1917132) (lf 3293455) (lf 125905692565667))) (node (node (lf 3288473609) (lf 7449468971) (lf 12986944728738600452128) (lf 3178833)) (node (lf 972865490711134344) (lf 105015911211163) (lf 1941613) (lf 1245208)) (node (lf 88521357631641) (lf 1581121) (lf 139104060407996) (lf 139653412798566)) (node (lf 30239724216359) (lf 1712209) (lf 3277083) (lf 30239724216359))))) (node (node (node (node (lf 1335429) (lf 10846928735012546469922) (lf 1513262256791060496) (lf 3522845)) (node (lf 82209907429036952849055752) (lf 11745452199) (lf 123710025179297) (lf 3424599)) (node (lf 32437539397651) (lf 104466155389082) (lf 68726792429613) (lf 98966515908636)) (node (lf 88521223381137) (lf 1441187619047604256) (lf 1720444884831944766) (lf 88521223381137))) (node (node (lf 11074183301) (lf 10920688686960707141640) (lf 188022797156374) (lf 3391789)) (node (lf 29138736029715) (lf 106114751783085) (lf 13134568226422339960868) (lf 3424613)) (node (lf 88521223397517) (lf 139101174472861) (lf 69826438324327) (lf 1376296)) (node (lf 87650737709102135901454371) (lf 1459221259950268420) (lf 17248821441) (lf 87650737709102135901454371))) (node (node (lf 110511187435657) (lf 58827831861283) (lf 68725987057741) (lf 3522871)) (node (lf 12147925125) (lf 1482805) (lf 130857454854310) (lf 3359091)) (node (lf 6375596055) (lf 34638576148527) (lf 17181769944) (lf 1474612)) (node (lf 55528894308389) (lf 12101532526851584983048) (lf 3522821) (lf 55528894308389))) (node (node (lf 918820095555379332) (lf 130303739125925) (lf 53332690034719) (lf 3375433)) (node (lf 1261025489527685140) (lf 105015642742935) (lf 1049465172316979368) (lf 3383707)) (node (lf 35736342732825) (lf 140200686117039) (lf 1711436586065690716) (lf 126457259802696)) (node (lf 125906229469349) (lf 7315497029) (lf 3178773) (lf 125906229469349)))) (node (node (node (lf 1409359877) (lf 100617059377319) (lf 123159329734800) (lf 3359011)) (node (lf 11879456905) (lf 16040452263) (lf 9445746396616225063072) (lf 3391835)) (node (lf 10404369013426501148690) (lf 139101174472891) (lf 139104127639781) (lf 125354795368476)) (node (lf 123705863938193) (lf 141300197744817) (lf 140754603065566) (lf 123705863938193))) (node (node (lf 40133852209157) (lf 10920940892388331913224) (lf 1777817) (lf 3309873)) (node (lf 29138736029701) (lf 106114751766673) (lf 129757943210148) (lf 3408231)) (node (lf 8117414157133615939732) (lf 139100905906333) (lf 1648386740300103726) (lf 100067101294636)) (node (lf 93469629776035) (lf 13758931077) (lf 3195139) (lf 93469629776035))) (node (node (lf 900812294115631236) (lf 102816082665643) (lf 12839366271999406604316) (lf 3211583)) (node (lf 30238650343447) (lf 1387137825643986964) (lf 57731273498697) (lf 3252619)) (node (lf 12819112095) (lf 69823216705567) (lf 17181769944) (lf 109963377180726)) (node (lf 55528357404677) (lf 8560262142083443769540) (lf 3178765) (lf 55528357404677))) (node (node (lf 1433745) (lf 8707655931444491223180) (lf 8523604059) (lf 3539273)) (node (lf 84122774184073) (lf 12282282134) (lf 7315742763) (lf 3506559)) (node (lf 53330676293661) (lf 140200551866551) (lf 208915598770268) (lf 1835104)) (node (lf 125905692565637) (lf 15906513101) (lf 3408153) (lf 125905692565637)))) (node (node (node (lf 2483200005) (lf 127005875364007) (lf 1810629) (lf 3375401)) (node (lf 14027202705) (lf 35737416622125) (lf 7181492323) (lf 3408225)) (node (lf 1286173) (lf 103916399599773) (lf 139104127590573) (lf 98967321215016)) (node (lf 8265006124671624773784) (lf 1153027620231151792) (lf 17249067261) (lf 8265006124671624773784))) (node (node (lf 40134926082057) (lf 792726454291169416) (lf 6376104027) (lf 3473717)) (node (lf 86321931657349) (lf 3959857203) (lf 61029942616103) (lf 3539303)) (node (lf 2214846491) (lf 35738356244527) (lf 131407344877742) (lf 126455380754476)) (node (lf 55528088969251) (lf 1638599) (lf 3285391) (lf 55528088969251))) (node (node (lf 24740957888517) (lf 102816082649251) (lf 139103322218653) (lf 3408193)) (node (lf 3691241495) (lf 12617949332) (lf 15638257893) (lf 3375485)) (node (lf 12819095703) (lf 96114251522628260181950494) (lf 8389615707) (lf 1490998)) (node (lf 99517145063587) (lf 8560262142083443753096) (lf 3211535) (lf 99517145063587))) (node (node (lf 1140957193) (lf 3288719399) (lf 1843297) (lf 3260747)) (node (lf 7969714099905612644488) (lf 11585104751532957909018) (lf 15906726059) (lf 98966247473176)) (node (lf 53330676293649) (lf 140200551833759) (lf 140754468831420) (lf 139653278580836)) (node (lf 1368103) (lf 14832738445) (lf 3522841) (lf 1368103)))) (node (node (node (lf 10000343173) (lf 26940786663461) (lf 120960776175764) (lf 3522857)) (node (lf 1812127763) (lf 35737416605713) (lf 13134568226422340206660) (lf 3514795)) (node (lf 10478164982626875818004) (lf 106115557138589) (lf 1135037413930598572) (lf 109962437656616)) (node (lf 1335331) (lf 1613893) (lf 17249067201) (lf 1335331))) (node (node (lf 92919001325701) (lf 32438747504683) (lf 1810525) (lf 3408183)) (node (lf 12147957909) (lf 3691405347) (lf 13208337187768711561254) (lf 3285391)) (node (lf 2080595991) (lf 35738356211743) (lf 1007667) (lf 109963242962996)) (node (lf 29140078370853) (lf 44535120453641) (lf 3416479) (lf 29140078370853))) (node (node (lf 86321394720901) (lf 11068532859376786292772) (lf 139103053652125) (lf 3522881)) (node (lf 1253401) (lf 1396149973036711974) (lf 15638241481) (lf 3473789)) (node (lf 53328528793629) (lf 140200686117051) (lf 8523833403) (lf 123158187999296)) (node (lf 125906229436579) (lf 5436448837) (lf 3326223) (lf 125906229436579))) (node (node (lf 5435957257) (lf 7449468967) (lf 1585320401457348640) (lf 3211601)) (node (lf 972865490711117960) (lf 104466222637226) (lf 68726792478821) (lf 138548666662936)) (node (lf 106113677910173) (lf 1441187619047604256) (lf 2089087) (lf 2064508)) (node (lf 56628003282983) (lf 53331750395977) (lf 3326235) (lf 56628003282983))))) (node (node (node (node (lf 1327236) (lf 10847144912193109418018) (lf 123709085524113) (lf 3440927)) (node (lf 9731940489) (lf 12819226795) (lf 141302345474257) (lf 3473751)) (node (lf 50031738724379) (lf 106115557187765) (lf 59930162339885) (lf 100066027552796)) (node (lf 106113677893785) (lf 175926222913568) (lf 1720444884026638398) (lf 106113677893785))) (node (node (lf 13221798021) (lf 10920940892388331929636) (lf 1843417) (lf 3457325)) (node (lf 29139004465171) (lf 106114751783081) (lf 130307766132933) (lf 3457381)) (node (lf 121506840682651) (lf 103915996946589) (lf 69826438324271) (lf 138549740404776)) (node (lf 11208532131) (lf 13758963909) (lf 1157564759124213952) (lf 11208532131))) (node (node (lf 110512261243017) (lf 10994736874783114616866) (lf 53332555702301) (lf 3359035)) (node (lf 1237015) (lf 169328347856932) (lf 127558852591782) (lf 3391859)) (node (lf 86441664369572614550798358) (lf 34638576148511) (lf 2097384) (lf 138550545711156)) (node (lf 55528088969221) (lf 12101532530700077023240) (lf 3547567) (lf 55528088969221))) (node (node (lf 918828891648401540) (lf 130303739125901) (lf 8523620447) (lf 3424585)) (node (lf 1261021641035644936) (lf 104465886920854) (lf 1925227) (lf 3408255)) (node (lf 53328528777241) (lf 140200686117023) (lf 208915598884972) (lf 1638472)) (node (lf 125905424130181) (lf 5167947789) (lf 3227925) (lf 125905424130181)))) (node (node (node (lf 2483101701) (lf 127005875314855) (lf 1810649) (lf 3178789)) (node (lf 14026940553) (lf 16040583343) (lf 6913040483) (lf 3277149)) (node (lf 102815008792731) (lf 103916399665325) (lf 130307900350637) (lf 126454307012636)) (node (lf 123708011454621) (lf 141300197744801) (lf 140754603065534) (lf 123708011454621))) (node (node (lf 22541666230281) (lf 128104447402149) (lf 15101272265) (lf 3375413)) (node (lf 29139004465157) (lf 106114751733905) (lf 127558718357668) (lf 3424615)) (node (lf 8117414157133615939724) (lf 9298023808194401632412) (lf 1648386740300070958) (lf 109962706092076)) (node (lf 1351717) (lf 15369543813) (lf 3227907) (lf 1351717))) (node (node (lf 900812294652502148) (lf 102815948431523) (lf 12839492372788972978204) (lf 3277119)) (node (lf 2080579607) (lf 169328347742228) (lf 57731273498665) (lf 3449251)) (node (lf 10671579287) (lf 69823216672815) (lf 17181769944) (lf 123157516910646)) (node (lf 55528894275589) (lf 7969930299079227113608) (lf 3244301) (lf 55528894275589))) (node (node (lf 1433759) (lf 8707709976289488486540) (lf 8523603999) (lf 3162443)) (node (lf 88520954929289) (lf 104465886920854) (lf 7449960491) (lf 3539327)) (node (lf 35736342700049) (lf 140200551866543) (lf 141304224653533) (lf 126459138850916)) (node (lf 125906229436549) (lf 15906480325) (lf 3424537) (lf 125906229436549)))) (node (node (node (lf 4630683653) (lf 819750800968704162) (lf 1810581) (lf 3408169)) (node (lf 7674638256168252833928) (lf 35737416622121) (lf 6913024035) (lf 3440993)) (node (lf 18143888236565) (lf 139100906021037) (lf 130307497500845) (lf 100066832859176)) (node (lf 8265006124671624773776) (lf 1153027620231151776) (lf 141304359002337) (lf 8265006124671624773776))) (node (node (lf 9740205152083120300036) (lf 8560081976655523119240) (lf 6241869851) (lf 3506485)) (node (lf 99516339658901) (lf 3557187619) (lf 61029808365607) (lf 3359083)) (node (lf 2214846487) (lf 35738356244511) (lf 139654017663150) (lf 1409068)) (node (lf 29140078338083) (lf 1884359) (lf 3293443) (lf 29140078338083))) (node (node (lf 9887797112474236461060) (lf 1053937981860438178) (lf 16980353229) (lf 3440961)) (node (lf 100615985504407) (lf 12148048020) (lf 128108608659657) (lf 3391869)) (node (lf 14966579351) (lf 106115691405495) (lf 8389615675) (lf 138550679928886)) (node (lf 125905424130211) (lf 181426532859980) (lf 3244303) (lf 125905424130211))) (node (node (lf 2214731789) (lf 4228259887) (lf 53332690051153) (lf 3293515)) (node (lf 972865490711134356) (lf 11585104749883086422042) (lf 16040943787) (lf 100065759117336)) (node (lf 87045020344130017658339344) (lf 9371810785588751483038) (lf 140754468700348) (lf 1884262)) (node (lf 30239321546787) (lf 15906480269) (lf 3195163) (lf 30239321546787)))) (node (node (node (lf 11074084997) (lf 22542605918217) (lf 22952001606) (lf 3195179)) (node (lf 10109040946669330530323) (lf 35737416572945) (lf 13134568226422340206628) (lf 3539297)) (node (lf 10478164982626875817996) (lf 139101174472885) (lf 1067481769849749676) (lf 123156577386536)) (node (lf 2617548835) (lf 55530505183301) (lf 17249050849) (lf 2617548835))) (node (node (lf 110511187370117) (lf 32438613270563) (lf 68725987057755) (lf 3424567)) (node (lf 99516339626117) (lf 3691405331) (lf 13208364209916567142438) (lf 3309935)) (node (lf 4228112411) (lf 69823350956087) (lf 811059) (lf 123157382692916)) (node (lf 24741763391493) (lf 44535120437257) (lf 3449251) (lf 24741763391493))) (node (node (lf 95118293082253) (lf 11068532859376786243596) (lf 1826911) (lf 3547567)) (node (lf 18143619768341) (lf 1396149973036711958) (lf 15638241449) (lf 3506557)) (node (lf 35736342749209) (lf 106115691372719) (lf 8255266875) (lf 125357211287616)) (node (lf 99517413531813) (lf 6241787981) (lf 3457297) (lf 99517413531813))) (node (node (lf 3288604689) (lf 7449600047) (lf 12986944728738600452128) (lf 3342673)) (node (lf 1269787) (lf 104466222637210) (lf 59930565189677) (lf 139648178307096)) (node (lf 123705863954589) (lf 175926223028272) (lf 69826438225983) (lf 2080894)) (node (lf 56628540153895) (lf 44535388905489) (lf 3375389) (lf 56628540153895))))) (node (node (node (node (lf 1089541) (lf 96218610196643) (lf 123159329734856) (lf 3522847)) (node (lf 10805715085) (lf 16040452267) (lf 8302034753247350751392) (lf 3490135)) (node (lf 50031738740763) (lf 106115557187757) (lf 68726792233005) (lf 109961632350236)) (node (lf 123705863938201) (lf 106115691421873) (lf 14093884496544365527102) (lf 123705863938201))) (node (node (lf 7231862348606289805445) (lf 10920940888539839889416) (lf 1777865) (lf 3522861)) (node (lf 15944596496389) (lf 106114751766697) (lf 130307766132901) (lf 3539301)) (node (lf 6936696433977169445004) (lf 139100905971885) (lf 69826438291503) (lf 139649252048936)) (node (lf 11476967587) (lf 15369576645) (lf 3162371) (lf 11476967587))) (node (node (lf 756688309946753156) (lf 10994736881380318609451) (lf 68725987057693) (lf 3391803)) (node (lf 30238247673875) (lf 169328347856916) (lf 130857387475110) (lf 3424627)) (node (lf 10805829787) (lf 69823216705591) (lf 2097368) (lf 139650057355316)) (node (lf 29140078338053) (lf 128107132035271) (lf 3383707) (lf 29140078338053))) (node (node (lf 148437157003280) (lf 130303739076749) (lf 6510338079) (lf 3457353)) (node (lf 1261025489527685128) (lf 12752183462) (lf 7449976939) (lf 3441023)) (node (lf 35736342732817) (lf 105015911309487) (lf 208915598884956) (lf 125359358771296)) (node (lf 99517413499013) (lf 7315628109) (lf 3277077) (lf 99517413499013)))) (node (node (node (lf 4630585349) (lf 100617059360931) (lf 1777861) (lf 3227943)) (node (lf 11879587985) (lf 1450033) (lf 7181475939) (lf 3318163)) (node (lf 10604478619) (lf 103916399665309) (lf 139104127639725) (lf 1277980)) (node (lf 106113677861009) (lf 141300197728417) (lf 140754602934462) (lf 106113677861009))) (node (node (lf 40133852274697) (lf 128104447402121) (lf 15101272217) (lf 3391797)) (node (lf 10182728842672787832836) (lf 864788446912512144) (lf 129757741613220) (lf 3457383)) (node (lf 8117414155484147122316) (lf 1564735) (lf 140203773485287) (lf 123156845821996)) (node (lf 24741763391523) (lf 1026932878649892996) (lf 3252619) (lf 24741763391523))) (node (node (lf 1155085) (lf 129204227498147) (lf 16980386013) (lf 3350935)) (node (lf 3691192343) (lf 103366241058964) (lf 57731273269289) (lf 3187075)) (node (lf 12819095707) (lf 69823216672799) (lf 8523849851) (lf 125356540198966)) (node (lf 88255274378863047984037892) (lf 8560262138234951729288) (lf 3326221) (lf 88255274378863047984037892))) (node (node (lf 11678236816) (lf 8707709974640019669132) (lf 15034212510) (lf 3195211)) (node (lf 119307280507017) (lf 104465886920854) (lf 109412288176133265261609002) (lf 85772107743256)) (node (lf 53328528744465) (lf 140200551866527) (lf 141304224522429) (lf 1867876)) (node (lf 8412490009117514285188) (lf 13758931085) (lf 3473689) (lf 8412490009117514285188)))) (node (node (node (lf 4630814725) (lf 1035923583082487970) (lf 1613973) (lf 3424553)) (node (lf 1543675923) (lf 35737416605737) (lf 1876069) (lf 3473761)) (node (lf 51129237069845) (lf 139100906021021) (lf 139104127393965) (lf 102265856147496)) (node (lf 8265006124671624741008) (lf 1153027620231053472) (lf 141304359002305) (lf 8265006124671624741008))) (node (node (lf 84122371432581) (lf 1044931881915941000) (lf 6376087579) (lf 3522869)) (node (lf 10537345173) (lf 3557187603) (lf 13208364209916567371846) (lf 3309933)) (node (lf 4228128799) (lf 69823350956091) (lf 139654017630382) (lf 100067638165556)) (node (lf 55528357404707) (lf 1646665) (lf 3326211) (lf 55528357404707))) (node (node (lf 9887797121270329483268) (lf 1417261) (lf 14832738461) (lf 3473729)) (node (lf 10604445847) (lf 103366241058964) (lf 15638257865) (lf 3416479)) (node (lf 1318945) (lf 106115691405487) (lf 8523833451) (lf 139650191573046)) (node (lf 99517413499043) (lf 1925325) (lf 3260687) (lf 99517413499043))) (node (node (lf 2214731785) (lf 7449485359) (lf 1585320401457348688) (lf 3342667)) (node (lf 972861642219094152) (lf 103916399583387) (lf 130857723322538) (lf 105563317338136)) (node (lf 87046200935750735069642768) (lf 9371810785588483047582) (lf 1153060608667254972) (lf 138553901154406)) (node (lf 56627600613411) (lf 8707854109071898083468) (lf 3244315) (lf 56627600613411)))) (node (node (node (lf 13221568645) (lf 57727649128487) (lf 22952001558) (lf 3309867)) (node (lf 1220629) (lf 11215841098488869093392) (lf 13134550210374361710628) (lf 3375461)) (node (lf 10478164982626875768844) (lf 106115557073053) (lf 1135037413527748780) (lf 125355600674856)) (node (lf 2885984291) (lf 55530236715013) (lf 17249050817) (lf 2885984291))) (node (node (lf 110512261111941) (lf 58826892337187) (lf 53332555816989) (lf 3473719)) (node (lf 10537312389) (lf 3959840803) (lf 13208364209366475784230) (lf 3342703)) (node (lf 6375596059) (lf 69823350956079) (lf 203417839222834) (lf 125356405981236)) (node (lf 55528357437477) (lf 57729796874249) (lf 3482023) (lf 55528357437477))) (node (node (lf 95118293049477) (lf 97318390292621) (lf 6510338139) (lf 3178821)) (node (lf 10330320810210796666888) (lf 1396146124410372118) (lf 128108474212521) (lf 3539325)) (node (lf 53328528793625) (lf 106115691372703) (lf 8255135803) (lf 1572928)) (node (lf 95119098552453) (lf 7315529805) (lf 3490065) (lf 95119098552453))) (node (node (lf 5436088337) (lf 11879702695) (lf 1585320401457250336) (lf 3359063)) (node (lf 17044376608787) (lf 855787295844155546) (lf 68726792478765) (lf 92369446043676)) (node (lf 106113677910169) (lf 175926223028256) (lf 1720444884832075870) (lf 106113677910169)) (node (lf 56628540137507) (lf 53331750363153) (lf 3440925) (lf 56628540137507))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dfe21f845f08f5 0x123c0c0cf0841 0x69c00241e183c2 0x74e0e981e08f07) (w 0x5f60c5817d00dd 0x62e18982f904d9 0xa7c2e886cf0c51 0x1b5c31741e180ce)) (q (w 0x42dc85b685f3 0x1e162aa85648b6f 0x15ca3c3c5bd0c61 0x113c2b84789863a) (w 0x16b436586708f17 0xf623c6c00107aa 0x171432d478f88aa 0x1e4615882c68cb7))) (q (q (w 0x1a923c9c2b30589 0x1e5e31987958d82 0x16bc2d64799893a 0x174a2d7c0010b5b) (w 0x403385ab0da2 0x14c08181010f37 0x19523cec11f0236 0x1b8c31c479f8d9a)) (q (w 0xb6c3d1c6510f43 0x1e9614b81fd06f6 0x1a7c354c6e30d51 0x79c0eb80048f4f) (w 0x1eae21585468f53 0x194c3d6c6d70da9 0xb1a3d8c37f0f5f 0x1e1c36c47b38566)))) (q (q (q (w 0x1ede0b8837e8f6b 0x14fa3dcc1c30589 0x1aac362c5bb0d8a 0x1eee0e482c48d57) (w 0x11ea3dec1bb0589 0x16e42ed47bf888e 0x30416b45b980ce 0x174436785c88bb7)) (q (w 0x14fa3e0c067006a 0x1ba361c5c70d86 0x2ec16a47c38322 0x18bc36b85ea8f8b) (w 0x18de2e286368f8f 0x76e0ed81ed0009 0x12e20f6c6e30ca1 0x14441ec44b983fa))) (q (q (w 0x1f2e36686828f93 0x1f3e20f87cd8dce 0x1f2231ec6cd0c79 0x119423d47d18a16) (w 0x171c33f841e8fa7 0x1b9a3eac4650b8f 0xb42356c6ad0d9a 0x1b8c37047d783a6)) (q (w 0x1f6e0ed82d48fb3 0x190a3eec4dd0955 0xc7416946438b8a 0x7b60f686e08fbf) (w 0x7a416847e18b02 0x1f9632983848fc7 0x1b5636a86d70d25 0x10ac2a447e788f6))))) (q (q (q (q (w 0x1a6634d86988fd3 0x1ebc1c247eb8cb2 0x1fbe26985448fdb 0x12b23f8c4590ae9) (w 0x54c06b47f3881e 0x19ba3fac2e705d6 0x19c1ea85d30da2 0x18e437185e88fef)) (q (w 0x43a3fcc0e30c73 0x76c16b47fb82a2 0x1ffe3ec86908ffb 0x15323d2c3310f49) (w 0x134c2a1454d89ba 0x200e3f0837c9003 0x1f5a25ac4b50b01 0x1b343514805863a))) (q (q (w 0x201e1d384a88d47 0x12b218cc31905a1 0x202e26f8809874e 0x194a30ec6d10c39) (w 0x136c2a4480d85f2 0x1cd4153875e901f 0x188e36b86229023 0x203a2fac6d10be9)) (q (w 0x16f434a48138862 0x205627085488b7b 0xd6c17e48178862 0x1a8636b86a09033) (w 0x189240dc2a500dd 0x207636d86258d82 0x18ca301c5c50c05 0xd74172481f8b7e)))) (q (q (q (w 0x208e10482ea9043 0xa04412c14b00dd 0x20a634d86dc904f 0x1ba410c20b1041) (w 0x5fc037435986b2 0x20ae0d4800482ff 0x10ac416c59f0a8d 0x20c615882c8905f)) (q (w 0x74415082070469 0x20ce2138548846b 0x159241ac6c10db5 0x11fa40ec25d103a) (w 0xd8417448378d26 0x20ee2aa85669073 0x20f62a785030ac9 0xb522ddc5bb0fc9))) (q (q (w 0x210605d883f83a6 0xb342ddc5bb0c5d 0x210e0eb82d68c5f 0xa140374845864e) (w 0x212618b82fc908f 0x150a425c0b701ed 0x10ac425484d8b26 0x213e105806e9097)) (q (w 0x20ca428c35505d1 0x1f64369485389c2 0x1164191857490ab 0x2166060883e90af) (w 0xbc40f982390355 0x114c2ba485b85b6 0x10a405b80f290bb 0x217e281856a81e7)))))) (q (q (q (q (q (w 0xb92430c7870bfd 0xdb417d486386ce 0x219e1b582e890cb 0x1164434c3170ae9) (w 0x218643082cc90d7 0xbf4180814b108d 0x11942c14847828e 0xd661ab835890db)) (q (w 0x21be1b6836f00dd 0x143c438c51707b1 0x116443ac57910e7 0x17062e0860090ef) (w 0xb5a300c36705f5 0xf5243cc0c103a6 0xcbc174487b8cde 0x1806125860090fb))) (q (q (w 0x21fe086836905f9 0x159a440c60100de 0xd1c16e48838a76 0x221e3cb82c4910b) (w 0x222629c853b093e 0xbc2445c53b0b05 0x1a40cc488d8ab6 0xa1c17d41938326)) (q (w 0x6662788535051a 0x1592447c6cd0db1 0x19b41ea48918a9e 0x1e8436945a98b52) (w 0x1b84371862c8cdb 0x224e3da88908dc3 0x12b244ac0d500dd 0x20220f2c1e5075a)))) (q (q (q (w 0x1b3c2f144d589aa 0x2be00080af0b4e 0x19322f1c08f00dd 0xd4c326c5d70d76) (w 0xc14168435380ce 0x63c1568396912f 0x226e1aa82fc9133 0x106a33fc6e30cfd)) (q (w 0x159244ec44f084a 0x89a44fc1710fda 0x43a450c1fd099e 0x200a451c303029a) (w 0x7f411248038a76 0x14e42b248a5899a 0xdf2454c49d114f 0x155419885650f5e))) (q (q (w 0x1ccc26c87109157 0x128c24681c90386 0xb6a456c4c90936 0x6043e148af83fa) (w 0x15a429c849c8303 0x22c63cf85ec8f87 0x442459c69b0be1 0x18413848b5829a)) (q (w 0xf542d98672916f 0x8aa339c68d0b67 0xea425748b9837a 0x22f610482e69177) (w 0x15da076c0ed0465 0x3a22bbc3210b3e 0x136c2a148bf8066 0x230e0b288be9183))))) (q (q (q (q (w 0x17ba462c32f05cd 0xdfa463c6190d82 0x19c41ea48c982c6 0x232e3cf86648ce3) (w 0xe0c3cfc79f0c2d 0x185a467c22b119b 0x1e7c11546178d9a 0x234e10682e691a3)) (q (w 0x18623d2c2b90f49 0x18413745bf8b7e 0x235e26b854291ab 0xb4a46cc1510221) (w 0xcbc1cb48db8182 0x237e05d82d291bb 0x19a470c7c701d1 0x17142f945d38ba6))) (q (q (w 0x17b636685ec8b8b 0x1a922f8c8290be1 0x1a962b185f3906a 0x20a615582a300dd) (w 0xb7241ac3b10975 0x8243fa48e3819e 0x186640f861891cb 0xbaa40fc32505a1)) (q (w 0x70c41848e783e6 0x32c063879a91d3 0x23b615882c491d7 0x10c42708045079d) (w 0x23c62f9849c91df 0x23ce29d853d0ad2 0xbac17482891049 0x23d61ff83c4904b)))) (q (q (q (w 0xb1a47bc2b105bd 0xe1247cc0e90f8e 0x151a47dc0e71162 0xc3416b48fd8b4a) (w 0x24063d1837e91ff 0x19dc1ea490391c6 0x241622385668cef 0x196c1bf49078aaa)) (q (w 0x16f62de86829213 0x314210468388f6 0x198636586609217 0x169e36785a70001) (w 0x243602e81830261 0x1072487c54f0b05 0xacc165491188be 0x245612681aa9227))) (q (q (w 0x245e0e8824d04d1 0x159a48cc4f504a9 0x1dba318c631111e 0xdcc037488f8a06) (w 0xab440d437386e2 0x247615887bc9237 0x247e0e481bb0e3d 0x24861af835d00dd)) (q (w 0x1b4a491c0c5083d 0x153c31847d58faa 0xb9c06a884e8c63 0x1864112484f85d2) (w 0x249615888ae8c33 0x175a493c1c30e61 0x193403345d78d76 0x24a62a785668c9b))))))) (q (q (q (q (q (q (w 0x1822495c3470ef9 0x5d4304c5d10d9e 0xee420e417580ce 0x1824033492d88ee) (w 0x11b423587f68c13 0x24c608782fc925f 0x1dba499c4f10b19 0x94417d49358386)) (q (w 0xb3249cc313126f 0x1b4435c493b8f6a 0x19be1ea85290cde 0x42400085ad0bed) (w 0x17de12781aa8b5b 0xbd249ec24d05f5 0x14f424e493f8212 0x209e04788269283))) (q (q (w 0x1922322c6e30c89 0x250e17986498cba 0xd422d5c5ab0001 0x7042d7464d8c9a) (w 0x19a4a2c2b7056a 0x33c20f45d78bae 0xa1e1438918928f 0x221248cc36b0b21)) (q (w 0x13c429a48858572 0x16c400049498b12 0x62da80008b63 0x19a00cc5c30031) (w 0x174403345b58baa 0x19e2ec80668b87 0x20a2e8c5df0105 0x178404e40838bba)))) (q (q (q (w 0x17563028144813b 0x68a0a2c6070289 0x19d41ea41a38c16 0x10e6345843887ab) (w 0x14fa277c6b509dd 0x1b2429f45d98d8e 0x68e37181a28a7f 0x199a277c6e309dd)) (q (w 0x1b0435745dd8d82 0x20e36080828bbf 0x1a1a2f0c69b0cd1 0x1a6c2e846058d36) (w 0x181e36b86468ba3 0x199221cc6d70871 0x1b342ec460b8d9a 0x189e32e86268bb3))) (q (q (w 0x6230dc65d0c35 0x197404e40198cba 0x51632e8144813b 0x16aa2e1c6cf0b85) (w 0x1b4443d45ab8da2 0x179636585e48c8f 0x16c2307c6cb0c1d 0x1a3c00045b18d76)) (q (w 0x19e34780668003 0x173a1eac68f07a9 0x193c2fd45cf8c9e 0x188632786208bf7) (w 0x2202327c28d1291 0x14040e7465d8626 0x169c2d7860d0ce2 0x183615882da839f))))) (q (q (q (q (w 0xbfa332c2b105b9 0xd64333c06f021a 0xa8e18382a30556 0xbfa334c36b05f5) (w 0x16ba1b4c10d06d2 0x9a33ac2b5056e 0xc0a343c26504c6 0xbe431d468b86d6)) (q (w 0xac433282c70d1f 0x101620280948d37 0xeb4012851904e1 0xa9e153839084e3) (w 0xe4441480d505d1 0x6aa357c355060e 0x1ad612681d10412 0x1aee15482a100dd))) (q (q (w 0x9a2360c52f09ed 0x362363c31300ba 0x5ac08d46c9829a 0x14bc26046cb888e) (w 0x1b3e0df822a8d9b 0x174602883ff0ba1 0x1e6a368c8b101d1 0xa5c1be46d78476)) (q (w 0x430f82448dc7 0x17742f744ed89da 0x19c35e852890f7 0x194c17c87bc9103) (w 0x2f605e80049293 0x14614c805104b9 0x252e11e84950345 0x253623084690fed)))) (q (q (q (w 0x15224a7c48d0975 0x1f3420e495189ae 0x14d24aac57f12a7 0x14d626084c50516) (w 0x21b24abc4d30955 0x69410b49598ab6 0x257633f85e892b7 0x1e7c112495f883e)) (q (w 0x5c40b1870892c3 0x2596278853292c7 0xbac04f80c501c9 0x8a40d681f305aa) (w 0x6fc24e40e58456 0x156c19b886c92cf 0x25ae28583d892d3 0x12724b6c6a7093d))) (q (q (w 0xe124b7c48d099a 0xd042da49718436 0x6ec3174973867e 0x25de406837e92eb) (w 0x16ba2ddc5bb0f65 0x6ec49349798192 0x1ecc19b8976924f 0xe541af882892ef)) (q (w 0x16a42e5497b8732 0x96c02a824112fb 0xcdc464424184ba 0x260640682c492ff) (w 0xaba4c1c50b0af1 0x23024c2c06d00d2 0x31443e48c1885a 0x26262168950930f)))))) (q (q (q (q (q (w 0x130a4c5c5130af1 0x165c3be498d8a42 0xa54199837c931f 0x57419a837e9323) (w 0x16862d0876a9327 0x1daa289c5130edd 0xcdc37145958b2a 0x265e0b5837e932b)) (q (w 0x174a4ccc1b30939 0xba24cdc34f069a 0x11742c1499d818a 0x16ba4cfc7d90912) (w 0xd8417342c18582 0x8ac0ce82289343 0x26960b685b49347 0x108245cc0291171))) (q (q (w 0x12444cc49a78cfe 0x4ee09d82f29333 0x1cba225c6730895 0x1cd2339c709064a) (w 0x26ae38789a9864a 0x26b614e816d0709 0x142628483d50d6d 0xbc235bc2b9115d)) (q (w 0x18742e942c18582 0xa5419f837c935f 0x19c424885ae9363 0x81610282269367) (w 0xbca4dac2770cdd 0x9dc11241338266 0x4cc1bf427784f6 0x123c4b34133866a)))) (q (q (q (w 0x26e614b889e936f 0xd0e1a283430b69 0x19da1a2c9210729 0xbcc27581090bf6) (w 0xbcc04d85fb85e2 0x85614582149377 0x20ea4dec50312cd 0x7a440f49bf8f6a)) (q (w 0x7cc0d682229383 0x31404f82eb05aa 0x15fa111c0e701d2 0x1b6c2b249c388ca) (w 0x26f428186db8f2a 0x18cc2df88a0938b 0x15aa450c7bd0376 0x181420e47ed8fda))) (q (q (w 0x181420f49c78d62 0xaf42d549c98c82 0x3243cd42bb8576 0x13f44db49cb819a) (w 0xba41098894936f 0x16024e6c92105ce 0x29c07449cf8a76 0xc3416840298052)) (q (w 0xcf416e49d183ba 0x6a412a42dd8562 0x3436849d38506 0x36055862f070a) (w 0xa2e144828b0b19 0xdfa368c7af0ac9 0x275e19d89d582c2 0x43a2ecc5d90db1))))) (q (q (q (q (w 0x276618182fb0612 0xe124edc44f0ae9 0x1e7c11448d191a2 0x7640f5800493bb) (w 0x1a5e2ee869693bf 0x151a4f0c5930a8d 0x39a2b7c2d30ade 0xcc463c22b118e)) (q (w 0x16742ba49e389a2 0x181435849e5889e 0x279e0b280e28d63 0x1e3a4aec95d0841) (w 0x27a62b985750a1e 0x124f5c4250a8d 0x1b0c31649ed8172 0x27c61d889a693df))) (q (q (w 0x150a4f9c59d13d5 0xab41cc49f5884a 0x206c1c949f78312 0x27dc1a2892102f6) (w 0x206e4e384b6868b 0x127c1e1821d0975 0x1a1435085dd0bbe 0x14f4471421d8d02)) (q (w 0x1e84350832f093a 0x55c3098615072a 0x177606788c70456 0x235a463c1710709) (w 0x6b416a49c7884e 0x27ee15887b893f3 0x19924fec45d0b15 0x27fe1c187a38f46)))) (q (q (q (w 0x11f2500c4d90a89 0x19fc20e447d82d6 0x132c246821c9407 0x1edc2e38650843b) (w 0x25be0e1896e940b 0x12a2461c0a91185 0x7c07b440f881e 0x282605a82d2940f)) (q (w 0xe12505c5590fed 0xcac2bc4a0d82e6 0x282e2ab8a0a941f 0x1562e185cb00a9) (w 0x19922e5c7eb08fd 0x20a41c947eb8ff2 0x1ac635884228ff3 0x1ec2508c59b0f55))) (q (q (w 0x108a509c891067a 0x119c1a94a158f9a 0x28544874a1788ca 0x12742f9856a942b) (w 0x11da50cc2d5035a 0x12f250dc5630daa 0xbe416244bd8d5a 0x1efa356c6530a76)) (q (w 0x22c407347bf82ca 0x1f644874a1d86fe 0x1f9e3f38566943f 0x25161668945058d) (w 0x288619f83410fed 0x1b6a511c1ad0599 0x28960e184a31112 0x19c2513c6750d85)))))))) (q (q (q (q (q (q (q (w 0x13742a24a2989f6 0x5ec49087f89457 0x12344e247f98312 0x25064a082c4945b) (w 0x16ac33a80a3058d 0x19d2517c5d30b6a 0xb341628a318156 0xb3251ac2f91467)) (q (w 0x2a40b188e191c2 0x119c22f87f6946f 0x28ee3d686809473 0x1522506c29d1419) (w 0x5cc3fb4a3d89a6 0xe144eb8339147f 0x86c1624a4186fa 0x10f4338421b85b6))) (q (q (w 0x290e2b3856507ce 0x10f4522c5530acd 0x292621d841a948f 0x614525c0b701e9) (w 0x293e26e8548949b 0x159a528c1dd103d 0x28ee2a989111476 0xdf2529c0b70835)) (q (w 0x196c31b86430436 0x10cc284421b8562 0x27ec3de83e70a46 0x15942b38581121e) (w 0x18ec36f86ed05f2 0x153c158860d0436 0x37a52ac1fd067a 0x14ec2b24a57813e)))) (q (q (q (w 0xaee15d82de94b3 0x1bb252dc5990a85 0x5c443680e70b8a 0xb7c29e84ba94bb) (w 0x1a2434286430bbe 0x297e06783b10842 0x7d60fc81f50f35 0x243a3cdc3b10845)) (q (w 0x257c0734a6188da 0x1fda4afc15f08ce 0x139c2254a638a46 0x243c2c0843307ce) (w 0x1eb437388910ace 0x1a6c31d863d0152 0xac42a780cf11c6 0x2ac17c8a2e94cb))) (q (q (w 0xac4471869b0c76 0x141c14f4a67819e 0x15ac2a885530fee 0x29a62e186290ace) (w 0x29ae2a884ff0ac9 0x10f42218677053e 0x16e42e1862914d2 0x28ba314c3390676)) (q (w 0x18a41bf4a69836a 0x18ec3d087ad0ca2 0x215642a858094db 0x1072537c53b11c5) (w 0x1dc23f4a718762 0xfcc032407780f6 0x1ba03dc12b024e 0x128a1f9c18902f6))))) (q (q (q (q (w 0x6e42d74a738386 0xb1429e849e94eb 0x29e605282c694ef 0x29ee07d814901ed) (w 0xe820aac15508dd 0x29f61f185a70cbe 0xb32496c45f1259 0xc844f44a7f8c6e)) (q (w 0x11042248a2893d3 0xad444185af0aca 0xb1405280ad0a76 0x11045224a29859a) (w 0x2a06478883c948b 0x26ca176c0d505d9 0x118423d49b3891e 0x13ec2b24a83887e))) (q (q (w 0x28c1644a858aa2 0x6aa164c1c3056e 0x178a543c2850512 0x14e44aa4a89828e) (w 0x206e1d884651036 0x124aac4d90a91 0x255c2548a8b804a 0x14d4260821109e2)) (q (w 0x2412546c4d3098a 0x111c3f349058a9e 0xecc21887f4951f 0x13642a4820d098a) (w 0x22bc33685668863 0xac0744a918572 0x10a420d4a938156 0x53406b4a95816e)))) (q (q (q (w 0x2a660b888be952f 0x38254dc7ad1079 0x166c3be45f18be2 0x2a7e2c98544953b) (w 0x13ba550c3550725 0x19da11fc5ab047e 0x168c3af44ef8a02 0x2a9654e875e9547)) (q (w 0x1d7c553c59f0ef5 0xc241f983909553 0x2ab618d82d29557 0x1dec557c5930ef9) (w 0x2ace18782d29563 0x160255ac3eb0815 0x80a55bc33f0a4e 0x53444d41a18342))) (q (q (w 0x82c55582ad00de 0xd5418482e905ce 0x82c1b882e68407 0x120436a856a855b) (w 0x2aae0b284470dab 0x1220cc4190959 0x5ac36a4ab98186 0x1ac425b46d5888e)) (q (w 0x27f255dc3b1019e 0x27f625b84230a42 0xe641c9836307e5 0x2afe05e870a957b) (w 0x2b06175815305cd 0x2b0e1ce839f0f19 0x290a562c32511b5 0x123441a4ac7950a)))))) (q (q (q (q (q (w 0xffc23f48358996 0xffc0b984809593 0x253e265894e9597 0xfca54dca9b0dc9) (w 0x2b361c98395054a 0x2b3e2cf83230689 0x2b46105836705cd 0x12569c35505cd)) (q (w 0x5344ec4ad5817e 0x132c24e414d8606 0x257407149d9891a 0x133c52f495d8762) (w 0xe7c0e6849e95af 0x10406c80f895b3 0x1ed42b540f980d2 0x2b5e0fe8ad695b7))) (q (q (w 0x2a462aa83311521 0x279a480c9010c19 0x143c2b94add819e 0x2b86198869a95bf) (w 0x127c24e80ab14f9 0xbe435088e90592 0xac40cd82df0c76 0x1dcc0d6874703e2)) (q (w 0x22402541f18e4e 0x2b8e53d80d88e8f 0xf1443dc87b01cd 0x85a572c3ff02de) (w 0x1742024ae78352 0x4c402f8004880b 0x144e289873495d3 0x211a575caa30ed5)))) (q (q (q (w 0x21cc39a484780d2 0x252e15f894a95db 0x1fe22e8c1690ba1 0x8413847f9863e) (w 0x228615888a084e3 0x147a502c4651409 0x2b9228dc51b07ae 0xeac138451f805e)) (q (w 0x2b9602080f084e3 0x2632577c4f30605 0x190c353498d83e6 0x39c31c82e095e3) (w 0x1b3e26886ce95e7 0x163a57ac88b115d 0x18240bb4af7865e 0x7040d885ae82ef))) (q (q (w 0x2ace05a8ab28c13 0xb9c0d5828506e9 0x1f841bf4af99582 0xb145188ac68fc3) (w 0x2bee17c87ad059a 0x159c280843d0fed 0x2bf62a78a851122 0x140457fc4430ad5)) (q (w 0x1edc50f86509603 0x1dcc19e874e943f 0x2c160f380049607 0x16e0c4805b0261) (w 0x9a2583c4f305f5 0x1ed42b44b098496 0x140c0e485551226 0x2c3603386bc9617))))) (q (q (q (q (w 0x2c3e0b7802d01cd 0x9f62c1827d0afd 0x2c4628181bf1039 0x2c4e3c386d91079) (w 0x112a58ac6751485 0x840324b17886a 0xd5e1ab82fe9633 0x1f264c187c90af1)) (q (w 0x19d24c1c7c70599 0x220c1634b1b815a 0xb6a58ec2f90f5a 0xc447a4b1f868e) (w 0x15cc1f885749643 0xdf440689fa9647 0x2a40b1862e964b 0x2ca64d88afc964f))) (q (q (w 0x2cae3b784d10ec9 0x22ba596c2a306ed 0x1ddc25182b115e2 0x1d163a287710eaa) (w 0x1c8c3b784cd0ee9 0x1dde1408b2c8ee3 0x1d3c3b68a550eb9 0x14541ec475d8e7e)) (q (w 0x207e0eb881e95e3 0x11941d880cf1429 0x1c9438a87210de2 0x101a50ac71d0e36) (w 0x17404a826d07d6 0x101e189838d06b2 0x7f437b89010de5 0x1dd43b2875315ae)))) (q (q (q (w 0x1bce02e813102ae 0x33c4718a6d13fd 0x1c5437887190562 0x1bcc38e87130e4a) (w 0x1034208813102ae 0x17436381a5098a 0x101c2d2886f00e2 0xcbc40f824d0626)) (q (w 0xecc2a48003009a 0x1b1c03744078a8a 0xda43fa8367034a 0x21da1b4c24d0626) (w 0x101e20386f38626 0x1be437bc465143d 0x1dec3af876b0efa 0x101c33483550e33))) (q (q (w 0xcbc379824d0626 0x21de0a7806e880f 0x1b1c02482350602 0xc189840703a2) (w 0x2a1c43b4049849a 0xc4c0e886c70602 0x99c27b4235849a 0x19741bb8a87051a)) (q (w 0xd644378301029e 0xc4c030805d07b2 0xecc2634267849a 0xdda203c4f106ef) (w 0xdde43781998332 0x2bcc4af81f914cd 0x1d943a980cf0066 0x1c8c3b586f90e86))))))) (q (q (q (q (q (q (w 0x6641b5815700e2 0xf641bb83eb012a 0x129c0d284e3080e 0x8d4026826d04d2) (w 0xc189819b0092 0x99c197881f049a 0x13615888e28093 0x1cf43a68b250eb5)) (q (w 0x2a9204ac7670e3a 0x1d0c3b78753164a 0xaa420685470e46 0x1ddc037850d0af6) (w 0x49c22b814f07b2 0xcbc40f83130262 0xa04413828f04ce 0x2bc2093c24d0092))) (q (q (w 0xc4c18042358a1a 0x5c43f54377849a 0x1d0c3a9875f019e 0x2a643b2440d8df2) (w 0x19542f687230df2 0x10343ad46c786fa 0x10343638094881b 0xcbc40f8127013e)) (q (w 0xaa412682a3051e 0xddc0a7828100de 0x21b204ac2350092 0x8440cc41278a9e) (w 0x10342718544881b 0x8d404a86690b4a 0x93415186f30626 0x53c140806f0552)))) (q (q (q (w 0x1dea04ac04906ee 0x19443ec877d024e 0xdde197876b06fa 0xbe416282b10ea5) (w 0xdac1be87430ca6 0xcbc379881f06ee 0x9bc0d68049051e 0xc4c133824d012a)) (q (w 0x93402482a30ebe 0x76428a88ba8093 0xc4c024893c812b 0xaa443787768093) (w 0x93418989170d6a 0x22c07d437784ce 0x53c413828100de 0x19a41aa85a4881b))) (q (q (w 0x138c2a446c78f56 0x1dde21581990eb7 0xb1415888f30e9d 0x1dec2b586df0c6e) (w 0xf6420387710e86 0x21bc486843b08ae 0x6b40d286c70eee 0x9b413484f9046a)) (q (w 0x99c0a78377081a 0x2dc21582fb0602 0x207c12683130092 0x10943ad40498de6) (w 0x9a40d2819886ef 0x1ba203c24d04da 0x209c14084870126 0xc040a78471080e))))) (q (q (q (q (w 0x151a203c24d05f6 0x9ba3bbc4250b32 0xdda0ecc1d9046a 0x7642288777080e) (w 0x12421282fb04ce 0x1ba024c313049a 0x74448b82a9150e 0xc04133814f0092)) (q (w 0x126126831305f6 0x101e20b84130261 0x20cc26b83b5079a 0x24e037808b0126) (w 0x53c1348a87104e 0x93417d82670602 0x104e1898049084e 0xf4c1e684d70769))) (q (q (w 0x209c1408092879b 0x130c1da4093884e 0x29543a94281878e 0x1dec1e9c775078f) (w 0x299437848278efa 0x209c39287270e2a 0x122454a8aa30e86 0x1974238847308a2)) (q (w 0xcbc213886f156a 0x1d0447487508de3 0x25bc3b747258eda 0x4c404f87250e86) (w 0x1a843d685630876 0x21b437686e50c6e 0x7c2392c76b0a9e 0x1de40fe848d019e)))) (q (q (q (w 0x7c63ab87730dfa 0x1c8c0f887250ef5 0x25bc10d86a68dfb 0x1d0c3af876f0ea6) (w 0xd6c392c7230eea 0xedc36480f30dfa 0x1b1c38c40f3865e 0x1014079866906aa)) (q (w 0xf3c26384c90de2 0xfac1ec84f10502 0xcbc40f86f3079a 0x694429800303b2) (w 0x24c13684f90826 0x99c2038301029e 0x124213824d05f6 0xf4c3af40f38626))) (q (q (w 0x1b1c3bd877d0e86 0x1bc2140c32f0e32 0x114424343cd811a 0xd6402186fc880b) (w 0xcbc1db828106aa 0x11c4202877109f2 0x9b420380f3079a 0x76442984130126)) (q (w 0xbec180814f04ce 0x207c379824d0626 0x1c8c02484270006 0x1c92079c04910a6) (w 0x207c079835b06d6 0x13e442981d9065e 0xc040a7809304da 0xc4c02482fb04ce)))))) (q (q (q (q (q (w 0x193c26140f3849a 0x1d0a140c4d7138e 0x1d140f8875d144a 0x16940c383690e46) (w 0x13e40d6832f076e 0xe6c00181d90ee2 0xe3409281210836 0x24c136828101e6)) (q (w 0x104c0d28301029e 0x109c17d826710a6 0x207c379824d0626 0x28943b741f18092) (w 0xdac39187450e86 0x6b419786f303e2 0x214c0ec877109f2 0x48420d839b103e))) (q (q (w 0x9b414080f3024a 0x694133814f0126 0x109c18082fb0826 0x151c189824d0092) (w 0xfda024c049084e 0x24d43a1409388ae 0x10bc24340f38e46 0x7663e380e2824b)) (q (w 0x1e1c3ca86d91151 0x1ebc41e41f18c66 0x2b44037426786fa 0x20cc1d942819582) (w 0xe360ea87dc86d3 0xc244fb83591599 0xa361468536879b 0x1e42203c59d10b9)))) (q (q (q (w 0x1e5c3c94413813e 0x130e36d896e890f 0x31e15e80c705bd 0xaf60b584470fd9) (w 0x174a327c8870939 0x1b1e32382930536 0xb6a36dc32f024d 0x130a16dc2b1067a)) (q (w 0xacc36144c38a9e 0x30455646f18ab6 0x1bf618585728de7 0x16e238cc2b9163d) (w 0xa5c463472582e6 0x1d160f488fe8e4f 0xb323abc31105a5 0xcf450f475d8376))) (q (q (w 0x1dce06284228edb 0x1de6401894906f9 0x28223cbc4910345 0x6943fa47c78652) (w 0x200e26b895a8fbb 0x1fc2413c0bb0fb5 0x2c6c166485d8652 0x221e089810e90ef)) (q (w 0x2c2454c1850721 0x1bb22d8c5b10bce 0x2ac2db45e79212 0x16742a348bb8146) (w 0x1bf2479c42f11d3 0x11944e446fd8b3e 0x243626c87e89213 0x11fa48bc33706fd))))) (q (q (q (q (w 0x1c3a1eec47b07ba 0x26041c2493588b2 0x144e289877a927b 0xb124afc4d70ec9) (w 0x6c20d46318c62 0x2606280844a8037 0x106a4e4c39b0835 0x29a24fbc0bf0756)) (q (w 0xea41ec49ff838e 0x24fe2fa893e8753 0x282648f89270e21 0xdfa3f8c32b0fe1) (w 0x1daa2e5c1710b96 0x5040734a678b32 0x29b64f5876a94d3 0x1fd23fcc7f912f5))) (q (q (w 0x7c41624a878422 0x27de22b89f6952b 0x12449c83d9000a 0x165e2cb88569547) (w 0x144622a85110ae1 0x2ab6288896b0f15 0x4bc0a48087032d 0xdac1774ab58256)) (q (w 0x14be29784c6959b 0xf6428b845b0af1 0x11bc2c8445b926e 0x2c6e0c180fa95e7) (w 0x2c6a58fc04300dd 0xdc07d40438086 0x6560358194806f 0x13121b9c373109d)))) (q (q (q (w 0x11645294b1b8422 0x2cb618a857294a7 0x5fa597c18300dd 0x23c42b2417f831e) (w 0x2cc605c80fa91e3 0x26ea507c459141d 0x84c431413b8276 0x1e4c406899490c7)) (q (w 0xa5c4ba49bb8376 0x140c29e8a9492eb 0x27160dd84d1138a 0x2a3a599c4430a11) (w 0xffc4b94b358a9e 0x1ef423f888b0cea 0x2b43ec82f90d32 0x18bc32886530cb2))) (q (q (w 0x5ac14b81bb070a 0x265c0f68968966f 0x1e4a59cc33703db 0x19bc2bf4b3b901a) (w 0x1e7c13b4b3d84fa 0x12a13bc66f1362 0xdd459fc01d00d2 0x2d605a8ab305aa)) (q (w 0x52c078801d0095 0x1f644b44ab380d2 0x2d0e2738b3c9683 0x2d1621e84430fed) (w 0x275243bc8770589 0x19f42004b478682 0x262e18a898a8cfb 0x16d243bc60910ed))))))))) (q (q (q (q (q (q (q (q (w 0x25ca5a4c15902ce 0x5a45644b4b853a 0x107e0a0841e9593 0x123c19989af0489) (w 0x191436182f305ea 0x2ace55982d4935f 0xdfc14b816b0e01 0xa5c1c24b4d86fa)) (q (w 0x11943e78968969f 0x2a3e0b58a8e8f9f 0x1cba5a8c54f08ca 0xa0c10b4b53852e) (w 0xbea5aac2ef05f6 0xbea5abc2ef0352 0x2d661b382e50506 0xdf25aacb5716a9))) (q (q (w 0x4cc0bb833700fa 0x156c15989171322 0x28fe51f8b4e96af 0xdf41bf829d02ed) (w 0x2d7612884f696b7 0xb9c573c28315cd 0x222c3de4b5f85f6 0x194432987d905f2)) (q (w 0x11da5b0c29706fa 0x2d8e34c87f707f6 0x28ec36e816102e6 0x153c23289290fce) (w 0x27be4f7879282e7 0x3c2597c179165d 0xf0a5b2c0410306 0x148c4e14b678762)))) (q (q (q (w 0x282e19f87f71416 0x2d1c5418ac907ba 0x19fc32d869106fe 0x10740b584650d12) (w 0xec44a984650762 0x71c2d74b6988ca 0xa7c08b82cb036a 0x19c4315814501fe)) (q (w 0x155c29383d50fee 0x160c44585850702 0x282a07fc6370cb6 0x11ec1ee80ff0682) (w 0x19fc3488a831592 0x11941d884230d12 0x108c3e586e702d6 0x1ba07fc3b108ca))) (q (q (w 0x7cc41a411782f2 0x45e5b28116828b 0x6560a5819506e9 0x7460e886bb0465) (w 0x245a14fc0970841 0xa742da42cb9676 0x206040847e8703 0x14221eac7ad1209)) (q (w 0x1594221843d147e 0x2d1c4d8854f1252 0x2d64044806e8b0b 0x26f2315c0f701ea) (w 0x1fda35dc48d099a 0x2c7248bc3dd0efe 0x2d2c1c24a0b888e 0x28fe4d88b4906fe))))) (q (q (q (q (w 0x21de43b82b714f1 0x29e631b865b147e 0x1ce2564c6df1209 0x21dc2da473992d2) (w 0x2d26482870e9677 0xb32564ca791591 0x29e436f4b4b901a 0x294c252857896b3)) (q (w 0x1c3a5b5c31708b2 0x2dac3b2877516d2 0x144c507870e96d3 0x196c4ca89970e6a) (w 0x1d6419b89590dda 0x1fa4271849716d2 0xd9c0374b698ac2 0xc5c43f804316be))) (q (q (w 0x222c1624043816e 0x194432987d905f2 0x25845a74b6b86fe 0x7cc18a8735052e) (w 0x2dac19782e716be 0x1194079870f02d6 0x2da426d84c90086 0x3cc3c940438fd2)) (q (w 0x2564376863712c3 0x10c4acc759066e 0x1d0c3f48b6909b6 0xb8c58383d88087) (w 0x15e431583ed0332 0x2dc22c8a5310fe 0x43a0ccc7e909ae 0x662315c2fd01aa)))) (q (q (q (w 0xc543154199862e 0x2cdc197873505d2 0x257c079816b16d6 0x28f423281990e1e) (w 0x6663f4842b0086 0x2562315c873141d 0x10ac0218a3d0332 0x1ac2021c7230e86)) (q (w 0x16920ccc8350762 0x151a021c7ab0086 0x10c21585611552 0x10c2d287aa8087) (w 0x1ac60ed82d08087 0x1ac07d83c90095 0x2b041738375032a 0x106c0128005034a))) (q (q (w 0x2ec2b7875705aa 0x10c0cac7c70a92 0x7cc0cc40438856 0x66617482e7018a) (w 0x10ac2a380430b49 0x14ec29c864e8087 0x10e021876a86eb 0x18b22b7c2b313dd)) (q (w 0x1d40bb464f944e 0xd0419f865b070a 0x140c40e82670dbe 0x1d62a78297107a) (w 0x1e1c322865516ad 0x3da0bbc7930c5a 0xf3a40ec82313da 0x209226fc3a709be)))))) (q (q (q (q (q (w 0x209605b80f516ca 0x1bc56887cf0eb1 0x29ec07d80c50306 0x10ac02180b7104a) (w 0x141408af88f9f 0xec3f4822f0462 0x10c3e7887f8082 0x1c3c07f87648f9f)) (q (w 0x207406287750432 0x1f3c021842b10a6 0x1dac3a1804310fe 0x1d7c215804312aa) (w 0x15ba021c0431082 0x10c3be40ff8aaa 0xcf419b87488087 0x1e843ec8af48e93))) (q (q (w 0x19be0fc866e8f9f 0x15ca040c07d0101 0x69410a44a7894e 0x1b8a10ac4c50982) (w 0x841d7481d9292 0xca619488da8043 0xe0a0b0c1610e49 0x43a1c1c29d02ce)) (q (w 0x2424332410f829e 0x14d42858956829f 0x201a1d7c4d3042a 0x10c3a9472589b6) (w 0x18ac40e8734900f 0xeba43fc2b1067a 0x6b450484d50766 0x11943e78b6b0e66)))) (q (q (q (w 0x1c045a6816b0ca2 0x1f3e158833d103a 0x43e17d810f0601 0x9443c788710af1) (w 0x21fc3e78315021e 0x86c37689688f9f 0x201c3e78759067a 0x2ec3ab47cf8086)) (q (w 0x18ac39447578e86 0x1ce4376865b132a 0x265239cc7590f8e 0x7b437687010cb6) (w 0x2c1416747c792d2 0x1c0c05d8327108a 0x1d2439c87c703da 0x10c3e787570eb2))) (q (q (w 0xcac1f7806483db 0x7b60f6872280cb 0x1d4a167c4e50751 0x1694400432b867a) (w 0x9452485628e73 0x10340c5826909f2 0x17c1ec82510602 0x2dc551800513ee)) (q (w 0x23f2012c0490626 0x49a0f6c42b03da 0x7b43af43018fb2 0x103644188ae83db) (w 0xb120f6c1ed0ed5 0x1f5a3abc675036a 0xa8458447c78622 0x12ae28584aa8543))))) (q (q (q (q (w 0x1d62285c1b50b55 0x8e41298645111a 0x81c11881ab0ca2 0x45c3f4800506fe) (w 0x212c07a803b02ae 0x19208bc42b016e 0x29ec09581290076 0x1b2406c806902f2)) (q (w 0x2dc5298459022e 0xf743c640658856 0x2dac3c8819d015a 0x21b406885570ab2) (w 0xbe434c82dd08ca 0x194c32c87a10fb2 0x5ac4cb89010ca2 0xcf415880650e1e))) (q (q (w 0x10e0f680430ea6 0x7b402188410e85 0x270c5a188908087 0x1eac02185a480cb) (w 0x2c4c3dd40438ebe 0x10e021876a81a3 0xb6a08bc4b10769 0x1e843ec86c3096a)) (q (w 0x81e2a782b1067a 0xe0216ec5031425 0x196c31b838510ee 0x10e021877c8703) (w 0x1fda25ac1db09a9 0x140c56d47cf852a 0x1b1c52047d78f76 0x11842c146c793ae)))) (q (q (q (w 0x14942eb45598ab2 0x155c2c1858108d2 0x1564226868d0b66 0x149628b8578889b) (w 0xdea2abc45b0e69 0x156614b81bb1696 0x1f641ee844d08f5 0x113632c86990ca2)) (q (w 0x17ba0a7c0cf029d 0x6ec28445b38bbe 0x11d404145ef8386 0x29ac27380590afe) (w 0x1eb44948a430886 0x194c32b889f0fb2 0x26b414e802d0ca2 0xb342e689730156))) (q (q (w 0x1662a781711466 0x12aa041c07701cd 0x2c3e0447589ba 0x15600480548017) (w 0x1e0a255c27303c1 0xbec16982d10046 0x222a2e6c7590622 0xc343f146578f9a)) (q (w 0x1e0e18788788d1b 0x1f6438c898d0b01 0x5b42e947c18f42 0x74c3d487108f9b) (w 0x1040c880fa8fc7 0x13344b34191909e 0xc3c37f4801891a 0x8343fa47178e2e))))))) (q (q (q (q (q (q (w 0x84405a82e6900f 0x74025800500d6 0x1f14217818701f6 0x21162178a3c816b) (w 0x212e35488e7129d 0x3ea438c04101f5 0x8440c081ef003a 0x644b6487f8426)) (q (w 0x6602981cb0056 0x1d62029c7a90e69 0x124322865516ae 0xb34002862d0f0e) (w 0x1c3c37c809f0166 0x12455f82d28397 0x22be3858731061e 0x1c04358c30f0d61))) (q (q (w 0x203a457c8af0d1a 0x28b43b7480f885a 0x4e45ad48e78ee2 0xb4209cc9b106fe) (w 0x1f8e38883250fc6 0x23fa157c24b055d 0x243a05ec0bd160a 0x1b7c3ec865b0272)) (q (w 0x12457441398da6 0x72c0bb87590626 0x1dbc07980750e6a 0x1d638787430e46) (w 0x269205ec0490179 0x79c47f417782ba 0x140427d89b48397 0x1b64351849e9293)))) (q (q (q (w 0x153c31885670a7a 0x26c423685b492b3 0x1f6432d890f135a 0x21a24afc6d30dbe) (w 0x50c440445388a6 0x2c942c18581053a 0x1e8416d81f9067a 0x25fa0a1c9fb0c5a)) (q (w 0x5743e641f99162 0x1f36216881485b7 0xec433f890b1095 0x19b633688849097) (w 0xb1a0b3c1670709 0xfbc0104881856e 0xfbe24b85128043 0x116a289c18f15c9))) (q (q (w 0xa5c3bc445b862e 0x15603980548ef3 0x28ea2abc3170aad 0x54c55948b1887a) (w 0x29c1cf801882a7 0x5f60be81308033 0x173619783370b99 0x1e843ec89cf11c5)) (q (w 0x259e280849a9217 0x12c42a7821911cd 0x1cd43d482d492db 0x1be405d896d131b) (w 0x25b637c80bb0fb6 0x159a4d2c4cd1459 0x1334246849f0be6 0x26d654d89688be7))))) (q (q (q (q (w 0x159a2fdc3e70bf5 0x234092843b10aa 0x11c4290818101f6 0x131c197836700de) (w 0x21fc19682e71582 0x262405a87a90766 0x8642bd83790eea 0xb54169854f0ac2)) (q (w 0x1be44b6842f0176 0xde40f686f9104e 0x2d637c82190af6 0x1dea092c8f30ef5) (w 0x10ac0ca40b5816a 0x15ec1bc80b511e6 0x1c8a05ac6f90432 0x1be405a81959082))) (q (q (w 0xd9e14b8266816b 0x2ec195876f131a 0x1be405d80b50fb6 0x2d409281ec816b) (w 0x1be42bd83790432 0x2ca205ac6f9032a 0x196c3d68a0d13ae 0x12b20cac6ed0dca)) (q (w 0x52406b41ed882e 0x2c844658a0c882f 0x206c45885231442 0x110c0b944c78762) (w 0xec440d84c70a46 0x1c920b9c33f099e 0xecc26044c789f2 0x1f463e885708fb7)))) (q (q (q (w 0x13740f2c1e50009 0x21fe217804290ab 0x1e8454281430cc9 0x86c31686df0dda) (w 0x50e2a7833d13f6 0x2b9c465caa31145 0xcdc3ac82e905ce 0xe0a4b6c4b1065e)) (q (w 0x14043c3892f0caa 0x2a14514890f156e 0x1a9c36f86ed12de 0x921c1c54f14f2) (w 0x1d641c1870f0272 0xde4021847301fe 0x269439a848d0af6 0x2d6438740258a9e))) (q (q (w 0x3fe21d84510ace 0x1d4c39a896d0049 0x1c8c0798a55134a 0x153c2bd837910fe) (w 0x9605a86f90e86 0x1bc09cc0b9006d 0x84410980050302 0xcbc17482e701aa)) (q (w 0x1c3c0c380748707 0x2a1413b407588e6 0x224452285810a02 0x153c53c86df0dda) (w 0x114403a42778386 0x2cac1c182770e1e 0x1dd40a187531312 0x15ec1bc804310fe)))))) (q (q (q (q (q (w 0x1be401287230e86 0x642012c76f016a 0x1d619788bd13da 0x1c43fb839d12cd) (w 0x148c236846b0502 0x12dc55b890f03e6 0x1aa43ec86a3106a 0x12342a786d30db2)) (q (w 0xec59841918762 0x20f439a86b5000a 0x1d456881810322 0x6062bd83790086) (w 0x646159848d0bb1 0xbc441a8ab70341 0x68632286a90fb2 0x244c24f809f1391))) (q (q (w 0x14fa13bc69f0c5a 0x6e40e781031286 0x68434f8ad904ee 0x123452286710c1e) (w 0x1404542883d0566 0x644494843b1122 0x8409441a18a9e 0x2dc412841b116a)) (q (w 0x10ec0d0870f030e 0x6043ac81911252 0x15243b284c900ea 0x8642a782d90f9a) (w 0x1d62bd83790086 0x1c3c01086c90251 0x10ec20d885301ea 0x24a404f81570232)))) (q (q (q (w 0x1944369879106fe 0x1d4c19e82070c5a 0x15ec1bc887f00ea 0x1d0c012890d0eea) (w 0x963b780b50df2 0x15ec1bc81250085 0x4662ad856e80eb 0x9601280750df1)) (q (w 0x1d63168157133d 0x1602092c7d904f9 0x14f41624181897a 0x185435482f90976) (w 0xa5c0dd82250c26 0x61c4658734830f 0xba417381f315ce 0x12c419783370eb2))) (q (q (w 0xc43fb41a18992 0x185c448822b0a0e 0x11b429185270f5a 0x1de4329865508d6) (w 0xa5c37181bb16c2 0x1404a83d8840f 0x2561d4841b0172 0x9de04a850d16b9)) (q (w 0xba207fc54f01fd 0x14c414684f51196 0x14dc27b427784ee 0x1457c820f049e) (w 0x277c28684af075a 0x1cd407f8277012a 0x1d941d881a1040e 0x21fc40787e90992))))) (q (q (q (q (w 0x12c42bd83790086 0x943a183c70e86 0x1dec39180b50df2 0x2d62ce88c0812b) (w 0xde402188f30129 0x1dd204ac6f90af6 0x15ec1bc8043108a 0x68626388908087)) (q (w 0x9437c80950085 0x1be443f8025149e 0x1422012c57b06f2 0x21dc3c386550dc6) (w 0x16041f384e70ce2 0x1bb44488567148a 0x10e2a78a790dbe 0x59a04ac0b90835))) (q (q (w 0xeb404a4167853a 0x1d640fc80e8812b 0xb4416a830d013e 0x2a020fcc02502c6) (w 0x140c4dc42078a06 0xcf40678a5c849f 0x1604230894884ef 0x65450f8a1311a2)) (q (w 0x65619e81710a9e 0x13441ce85011449 0x19fc235841c8503 0xad415b86d31586) (w 0x70c4ac86311252 0x25cc487428d89a2 0x18dc37389ad1466 0x107434487cb0cb6)))) (q (q (q (w 0xec4146844b0866 0xcc51b84c309f6 0x28ca146c1c30502 0x26c410243838c9e) (w 0x432d861b0c22 0xad415b839f0dbe 0x70c31889591252 0x29540a1400189a2)) (q (w 0x24a442586d28287 0x39c0fb8978840b 0x196c2e28835147e 0xe7c36986df0d52) (w 0xcc2a785f31252 0x2884487439d82c6 0x1f6425b8523125e 0x7dc4e543c78d52))) (q (q (w 0x184c01480e7044e 0x110422483c70bd2 0x234414a829d073a 0xcc266848d02c6) (w 0x10cc20e439d8762 0x29142808a20878f 0x8641bb441d950a 0x5cc37b43778962)) (q (w 0x1c2433988da82e7 0xa7451044338e7a 0x287c3f385230886 0x119440d88b111a2) (w 0xe741d8843302e2 0xcc2a789a5099a 0x2a3c5628706873b 0x1cec396876108ca)))))))) (q (q (q (q (q (q (q (w 0x153c4d28377073a 0x196c4b88834873b 0x110636986df0d52 0x16bc224c0c90841) (w 0x12642808671043a 0x11042b28a85148a 0xec40d981c502c6 0x10ca0e2c0250a9e)) (q (w 0x26941bb81c502e6 0x716012839d0a9e 0x17ac3d6841d0ac9 0x287447d80e7053a) (w 0x1d9210ec1630a9e 0x2c142ed41c5838a 0x1e7c1134377903e 0xbac19781f306fe))) (q (q (w 0x31410e439d85d2 0x58c2688033073a 0x30c5438004843b 0x6fc0fc82d50e66) (w 0x87401280db035a 0x87601280330e86 0x114416a8a8b0835 0x1d6c3878a870182)) (q (w 0x1eb457e441d884a 0x287c07383410bd6 0x119414a829d018a 0x258c38488d1073a) (w 0x19ca1cec4d10066 0x1d6419b83670dee 0xe7401288db061e 0x86401280db083a)))) (q (q (q (w 0x14108870c873b 0xb5406180c10fea 0x9406d839d035a 0x8760e2821d0e86) (w 0x1d4c19e80cf1439 0x10760198163073b 0x106c4d580210261 0x304228815706ce)) (q (w 0x1d0c387839d067a 0x107421280330ea6 0x1d4c0ca876a873b 0x287a0cac03309a2) (w 0x119406088ff0e92 0x1cdc3a687050e56 0x1c2433985da8883 0x6fc22082770e7a))) (q (q (w 0x10741ce8195035a 0x9410e80330a9e 0x20fa0cac765038a 0x1d6c47281c59572) (w 0xe763a1821d884a 0x27e220ecb510ed5 0x10cc38482070182 0x6641978a1e8867)) (q (w 0x132c246843308ca 0x288404088c68333 0x148c22186510d22 0x22c43f38a03143e) (w 0xec4232881b02e2 0xe7420e81990e7a 0x9406d84b10996 0x201c39141998a9e))))) (q (q (q (q (w 0x1da21cec0db073a 0x2d4438e443396a2 0x1cca219c4330862 0xc3c1928759136a) (w 0x1d04386876911b6 0x1c5c5a086d2864b 0x1bfc3f188db107a 0x287a220c4310e3a)) (q (w 0x1c4c232820d118a 0x10cc19284410e7a 0x6540128199073a 0x236c18787588333) (w 0x2a3c50f8707066e 0x12c410e876108ca 0x8762a7802501b6 0x1cec10e84310ec5))) (q (q (w 0x6660ca81990e36 0xcf41bf89a70ca1 0x8763a980cf0762 0x1d0c39188590e1d) (w 0x8763b2821d02c6 0x1c2416e867310f1 0xc3c46d42dd8e9a 0xcf43a48705064b)) (q (w 0xe7437b82dc873b 0x1d64336883c85bb 0x1d341878673019e 0xb744b1817110f2) (w 0x281216ec025083a 0x1cf41cec33d019e 0x874012441d8e6e 0x10ce4aa8774843b)))) (q (q (q (w 0x1db2220c723084a 0x1c7438a846188ca 0x126416e841c8933 0x654012821d0882) (w 0x1a5c1e241958332 0x10f4341419988fe 0x19fc538421d9222 0x1dec0ca876e85bb)) (q (w 0x107614b88d0832b 0x9de13b890914dd 0x1c3a24cc28d0ee9 0x1d6439a8a371546) (w 0x10940e1832f066e 0x94019854f138a 0x2a45a5837e895f 0x11cc24c44bd82c6))) (q (q (w 0x17c0be4499804a 0x1243008005017e 0x2c5c4d7417d8626 0x5b424784910c5a) (w 0xb2c2b7879302ba 0x40be87590566 0x12c407f87350e1e 0xcc25784bd0932)) (q (w 0x153c0128281138a 0x11cc0ca81c305b2 0x1b7c5228a2081ff 0x12665938a79053a) (w 0x1da207fc0ff0ec9 0x1ed457e428d851a 0x13ec0f844af80b2 0xa043fb81f180b2)))))) (q (q (q (q (q (w 0x234414e833f0682 0x13440e1803302e2 0x5c423287e7087a 0x70c51b854f051a) (w 0x7c4510428d8066 0x11943f3843d0386 0x1dac0b888d1053a 0x28dc26882810a9e)) (q (w 0x7c601280330386 0x1edc261cafb0ca5 0x153c01281f10ed6 0x2d1c25741f18386) (w 0x194c50f89ad1362 0x1d8457d84651592 0x940e180ff03e2 0x185207fc1950a9e))) (q (q (w 0x23441158177146a 0x19d432a8a3e83e3 0x28cc2da44af8bda 0x11b4293829d05f2) (w 0x2dac3f088d10ca6 0x17ba236c54f06fe 0xf14291846b07fa 0x160c55b8a2f1122)) (q (w 0xbe43d6860b0b02 0x194c32a80cd0fb2 0xcc1bf8a1d0ca2 0xec426781b10382) (w 0x1b6403243fd8a9e 0x153c31687870fb2 0x3fc3b744c788ca 0x11cc532875281ff)))) (q (q (q (w 0x50c3a544f58656 0x421e84c68a63 0xa343a684b100b2 0x70c51b8281067a) (w 0x29943a640018066 0x13d400082818dee 0x1bdc53240018a62 0x3fc000874f1606)) (q (w 0x60ca80250af6 0xac017838312e5 0x5f207fc48d0a9e 0x5f639a870f08a2) (w 0x132c10380ff146e 0x24bc2bf428d891a 0x224454285010a52 0x18b43c387d90db2))) (q (q (w 0x25cc0338a330d7a 0xe0e19f83410a9e 0x1102263c4330e45 0x9419b8759051a) (w 0x14c62b78758851b 0x81c14684bd02fa 0x94220848d0996 0x16cc071428d8a9e)) (q (w 0xba40f980c5106a 0x5f40b180a905ce 0xcbc19b87590882 0x73a29bc1c9004a) (w 0x22445428a45056e 0x194c17c87ad058e 0x7240b180a906fe 0xf1a2b7c1b9039a))))) (q (q (q (q (w 0x140422586c50d02 0x6444488567150a 0x15bc0be87590566 0x12340e484730a9e) (w 0x14dc01284410762 0x40ca8765051a 0xa361ff8a208323 0x1a4c1ee847f0a46)) (q (w 0x2bec232881b1162 0x132c1d8854f02e2 0xc4c56a8ab48a6f 0xba4384843b152e) (w 0x3fc45e8a37040a 0xde429b871d0e5e 0x1234103832f01b6 0xffc41b40ff8996))) (q (q (w 0x5b42a78afb08ca 0x1c744698768840b 0x15bc10283828adf 0xcdc3ac832f01fe) (w 0x1bdc3b540ff804a 0x3fe01280ff0b67 0x16bc01780a311f1 0x17663388a210cea)) (q (w 0x206c3f385230886 0x1dac0b884651162 0x17ce2a783b10996 0x18dc34c8081145d) (w 0x13ec36f86dd113e 0x10f42ecc5d9150a 0x5c423287e70886 0xcbc2a785f30ade)))) (q (q (q (w 0x16cc012833f0682 0x9407f81cd0372 0x38c040800a81ff 0x17ac34988c701ce) (w 0x1b12005c1710ca6 0x2bec56381cd0cea 0x314246800b0f5a 0xcfc46982e90ec6)) (q (w 0x119437b832f0682 0x64407f871b0ec2 0x40ca854f004a 0x81429b83828003) (w 0x7340dc85d88017 0x1f9c221843d0016 0xcfc3a6817108ca 0xa042a7833d0682))) (q (q (w 0x1d2c23087608017 0x9400084f50016 0x2040f04001832a 0x6000876e8017) (w 0x1b7c2da86371465 0x4c2040c83d0536 0x43bd40ff817e 0x646054869a8003)) (q (w 0x6563a186b10e1d 0x23e407481c1095d 0x8160b180a9146e 0x28cc30480a31289) (w 0x18dc4d689730503 0x1ac438443838cb6 0x27741c244618e7a 0x65439a8163052e))))))) (q (q (q (q (q (q (w 0xcc3b244af8d1a 0xb52257c025095e 0x19540d685ed14ae 0x58c3718297119e) (w 0x1d940ca87350066 0xbac17380c5065e 0x132439184af03e6 0x9421285490d1a)) (q (w 0x1d4a0cac0010e86 0x1d94257c77515ae 0x1d1229bc72309eb 0x1f6a0f6c1e903da) (w 0x19443ec85810a42 0x1cd419e829706fa 0x134c0f6854f0ea6 0x6543a185370e46))) (q (q (w 0x3920cac001004a 0x1d942f686170066 0x39614b89950caa 0x943b2803303f1) (w 0x1cd44e081e90e1e 0x13243ac802501ca 0x1d0c39180010a92 0x1d92072c195084a)) (q (w 0x1c3a0f4c75315ae 0x1b8c4bf87351382 0x134c3a987c10ca2 0x1c8c19b854f09ea) (w 0x28f40f4874083db 0x1d6407281ed0e26 0x10940008025032a 0x6562128a4e81cb)))) (q (q (q (w 0x7c2072c00101ca 0x6ec14b818703f6 0x133c1d8820502fa 0x1c8c3ba87650066) (w 0xecc54641ed804a 0x1c8a0f6c57b03da 0x40f68a3d07a6 0x4220f6c0e5084a)) (q (w 0x18dc17987b30146 0xf14331866b0c8a 0x1174235840507f2 0x108a084c2b30a9e) (w 0x18dc30287b301ba 0x42448786ed0dd6 0x264c0ab82db0bea 0xcc19b89b106fe))) (q (q (w 0x10dc05185fa81bb 0x1ecc448883b027e 0xbe43d682f3121e 0x194432986450fb2) (w 0x42615983370a9e 0x42426783b101b9 0x1dd43b280430e1e 0x109419b84970e46)) (q (w 0x58c05489768087 0x14344ef895681bb 0x1cd41d984d30a6a 0x15ec02187231376) (w 0x401281ed0eb2 0x10e000819501ca 0x1eb43b089050e0d 0xe1447d86530066))))) (q (q (q (q (w 0x65614b80e592c6 0xba434680c50e5e 0x3920f6c73d0e3a 0x280c2f440e5933a) (w 0xcbc5a881ec83e3 0x22bc14b80e483f3 0x125c0fc87030dfe 0xfec14640e5865e)) (q (w 0x206c10e81990a46 0xcc26784650762 0xc9439d87130e82 0x394089846102e2) (w 0x1a345a9822281cb 0x1c743b0873d0066 0x19542f686170602 0x1182111c37f0ca2))) (q (q (w 0x258c111428d8dee 0x44c14642db81ca 0x1efa072c0e505b6 0x153c23289c30ffe) (w 0x656062819485b7 0x7b608982db03d9 0x1a3417481950e01 0x120cac7030dfe)) (q (w 0x25cc2f280b1000e 0x39c23f809707fe 0x1bac2e286991532 0xcc23289c30dda) (w 0x654192873b0e26 0xcbc0f6846102e2 0x58c3f040b18a9e 0x1484058828d0a9e)))) (q (q (q (w 0x3942698b1b0982 0xcc10240b18766 0x2d443b0871d01cb 0x139c24984b6832b) (w 0x24a41f183c70896 0x1acc36f83c31122 0x133c1d8866b0d12 0x1d843b483830066)) (q (w 0x1b7c376806483db 0x11942a7838302e6 0x11943f3843d0886 0x162032c54f02e2) (w 0x148c2f78585101a 0x1b7c37688911386 0x10f403287630706 0x5c423287e70886))) (q (q (w 0x6542a7849703da 0x2a4c1d183c080b3 0x1a7434a85c50c16 0x198401783ff08fe) (w 0x2a032c6710fee 0x1eb434c88c714d6 0x1bb437286eb0cb6 0x110c03285230afe)) (q (w 0x11941d887e71162 0x1c6c38e872102e2 0xd042a7849700b2 0x15ec546400b867e) (w 0x11b202cc00b0766 0x196267803307fa 0xf1444883e30805 0x1e1c2f086d90786)))))) (q (q (q (q (q (w 0x170c33c82810c6a 0x5b40ae803302ee 0x149c0fd818082bb 0xec4267806502ba) (w 0x1bdc2a787610ed2 0x57637b871c80cb 0x26c41bf828102ed 0x1604376865b0c6e)) (q (w 0x19426984c10a42 0x153c058805902ba 0xffc53140598766 0x8740cc881b07f6) (w 0x2c623283b1099e 0x57626982150fe5 0xcc0b880b10ea2 0xcfc38a874b0e9a))) (q (q (w 0x5b61d9833d0682 0x1d843a68ad70ed1 0x1640b681738dee 0x57406d816d142a) (w 0x16ca02cc3b300b2 0x1640aec759066e 0x1660218001004a 0xc940b181f90445)) (q (w 0x7e20b6c73d08c2 0xc9438741818226 0x1d0401980b0832b 0x5c40c081950e76) (w 0x88c19f834102da 0x1920b6c16d02e2 0x1ce4391816d0016 0x2c2005c57b06f2)))) (q (q (q (w 0x1d343a8803302e2 0xd0419f87150e96 0x5cc50a4065867a 0xde439c80db00ca) (w 0x422005c00b0af6 0x2c0ae406581ba 0x10c000802500b2 0x78c20c82d48017)) (q (w 0x2c626e80598a92 0xde42bd85a51455 0x1dec00080430016 0x2e32887b68003) (w 0x25cc25d84950b5d 0x11fc01780a3077e 0x1a4407380e31526 0x1a1433f85c50bbe))) (q (q (w 0x7cc06284230d12 0x5c419782e705d2 0xbba021c3b108ca 0x12dc0f9857d0ee6) (w 0x123433f86a9106a 0x107206ec32f0762 0x28cc0bb4109837e 0x20432d8637070a)) (q (w 0xd0441e81c90dbe 0x724103415d867e 0x2043ec8a6082db 0x72413386d30526) (w 0x10dc4c04081907a 0x2244494897f121e 0x194437382f3150a 0x1e8431e86070f5a))))) (q (q (q (q (w 0x238c19b854f0c76 0x13fc33b41738572 0x60621e81778a0e 0x6562da89ff1465) (w 0x42422981630e05 0x1cf426880330b3a 0x11020ccc7130e7e 0xb3438f862d01ba)) (q (w 0x247c0b180a912ea 0xfac034840881bb 0x55c244848b08e2 0x1c2c37f80330212) (w 0x1e2c2a184c901ba 0x1674212844f08a6 0x274c17740dd8af6 0x15e417d8a97160e))) (q (q (w 0x78e22c83171092 0x134401989630211 0x66406e87670e3a 0xcbc12b85cd03c6) (w 0xcc08440dd81b6 0x666389873f09a2 0x28dc46884d10e15 0x12820f6c033052e)) (q (w 0x3244d983bd09fa 0xf7423f8a83122e 0x22cc34c879501c6 0xa6c01586350c66) (w 0x2a45938a37059a 0x247c0f6871f0dfe 0x3740b884650332 0x17340f1833f0682)))) (q (q (w 0x32606d832f04ae 0x249c0f18b270e0d 0x32438d873b052e 0x95c2e6832f01b6) (w 0x1d3418b84068193 0x42451b81710e0a 0x1cdc0e484d10066 0x3243a787150e96)) (w 0x64c5cd067a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,138551887913025),(5,1855536377153175577),(6,2398315446752919101445),(12,257522057164194992526507319301),(13,990910678431768709),(16,125357748953229),(18,8523358232),(20,10330361346456203501573),(27,7969714099905478402181),(33,3711995425371653026397683418832921),(36,102815948365981),(38,1396149973036736537),(40,90673421170501635002310673),(41,12148056108),(42,2804112281281264459785),(44,127558718234793),(45,66498041368780108037496965),(50,97020983060054405005352985),(51,222654191878160),(58,6267898460838675169263118967095329),(59,1585320401456734217),(61,465517444485211665817465389188),(64,314474552636884617939613229081),(65,871594416043372443829702672401),(73,8707800064226497896588),(74,1031445275443667077),(78,15975105562108967944211),(87,1254504710997364850692),(88,15369412777),(90,139103590686921),(94,102816485318813),(99,1396146123604959251),(100,42041460251320136256336653785667837977),(104,4686036000204541804589),(114,38386088290162353480376345),(118,53198971810228306418278551),(121,125356406538277),(124,7969813187894178947217),(127,8117414157133615825029),(135,103366643761308),(139,1630311),(140,572011032705671204),(146,1860056473280430127),(147,1720444885033295934),(153,96725650673923516201844767),(156,972865490711093381),(157,52174673558427725714604732584797896727),(161,38388006913682203868569641),(162,1612380482732597321),(166,869299194237894807),(167,4685909877974632931353),(169,60453338452211517986381972),(170,15034212503),(174,314474552636884618489369042969),(176,1842025578270933025),(179,1441187617638162449),(182,38388006927212796845662253),(185,2576175535202502501809629189038105),(186,19344510362924130330935312),(187,1837537374759501869),(190,1013412732776841244),(191,106114550341785),(192,15053106174030309466157),(195,257522660594051107315461201958),(197,584365431650461100515561529484),(200,2287643992258494275606),(201,1008911880453062808),(202,93089243672388583548985360),(208,1711493765972091005),(209,124825206662251983023669283),(226,12148088994),(229,842272647731642501),(231,20771398479256599329133785817098108932),(232,6383334649110935617672),(233,12148088997),(236,1391629878721429524),(237,15369412773),(240,1807988108998335512592),(241,76471568695647052106014872),(242,127558718136482),(244,900819987944775705),(248,18858360902),(250,16624242828372074685399044),(257,869297544702009501),(258,38385793088207380723998728),(269,15975173135896802664489),(282,15906676909),(287,68629366571461136075786499094900523012),(288,408356786708674301568382375699105685045252),(295,309521885785522502704942096409),(312,76170960599260626574221445),(315,314466088827968227579250524168),(318,1720444884831944751),(320,1788098380413870105),(323,131403183644834),(325,140754602549415),(335,188021186142227),(336,56826413392396192471875724),(337,7121285482900595490973),(339,7121298999746791547040),(342,140200014897321),(343,58035339221018021035573392),(349,14500536988059312504836),(350,4612172460517820334109),(352,983019296370716496260558503940),(356,11363649242107258019859),(357,4685765761137155276832),(359,15369543787),(366,227056064118857),(374,855784545655709849),(380,3416373),(396,106115020202148),(404,16980025501),(405,100064081485887),(417,1783460091014864912),(418,9445602263833748250781),(425,38083487868852574695440400),(427,7121289991997915218074),(428,106115691405456),(435,38388006913682204338266153),(436,1900743),(441,1148518521636069520),(442,4538385488073688784932),(443,103366241132701),(448,1072075721021270115724938166301),(449,130870905739046944340516889),(454,129757741392035),(462,572010483352526873),(468,15705350341),(471,76776124638487670919970984),(486,1153027620029669533),(490,1878070871991263261),(494,1585320401457225760),(503,130307496837164),(505,106114550341789),(518,940928126220059082455077281833),(519,129757943210201),(521,169334790348853),(523,10805772439),(527,188022797099039),(536,15503646889),(537,14496899174),(540,15385134048311526514714),(548,188021186174995),(550,6510967957022444192453148090269712),(553,1153060607928787101),(557,1139515171880149149),(570,1139539913710313636),(574,106389051217826614904102941),(579,196266785415204),(588,172884213733394483270325962505182582644761),(595,9445872504553489268901),(597,1807979099599990407184),(599,1035927974752624665),(602,127008962584757),(604,108202919607636519910039593),(606,2398355981898612973593),(609,794795288654537564524313346073),(611,14496350248),(618,127008962584740),(623,8449581673792694198408),(630,33549388792942766262992900),(631,15053106174030913511514),(644,4021867644610805334060),(645,14499379557457453006852),(648,140754468774093),(649,7121204404911619604625),(653,138554371768492),(655,31435650307131915578294289),(658,1139531665762648237),(663,1148547113099509926),(664,837736607477309476),(666,1144042963783704774),(671,237502699683890),(678,140752858054825),(683,1139515171880017964),(684,19647332203718386087362580),(699,1139540462862344365),(714,141304359002208),(715,140204712665245),(720,141304224292960),(723,213857293451268),(724,213862125879372),(725,216056316706820),(726,27202085455049552476389380),(727,218255339962372),(728,1918614521447696187396),(730,217706389553168),(731,224852409729028),(732,224853215133712),(733,2398342471100536193044),(734,2892119),(735,3481897),(736,3514653),(738,3547417),(739,27716730902),(741,3579091732649453535257),(742,1139510220050407487),(743,3350797),(744,1062181872851422762905601449992),(745,215507366297616),(746,126940679326662691903455254),(747,220455168622608),(749,103366241058973),(750,2854758114638231385315138635403589815799848968),(751,3481959),(753,97318457319582),(755,210560839303200),(758,3449113),(759,32947139699608022897991717),(760,14056563113100126093320),(763,1058441031329284259),(769,3547421),(770,3514711),(771,3416379),(774,1396149973036736550),(779,3449129),(780,11400556238304780271652),(782,3219755),(784,3350827),(785,3416365),(786,3481901),(787,3547437),(788,7707625163716305592310036380844048),(789,16979959965),(791,2398315446753187594260),(792,4686035995256739479588),(795,3547445),(796,2547993),(798,3449143),(801,3547447),(802,3383611),(803,216061149134924),(804,3547451),(806,19345137664825822487494672),(811,1544804497485185075),(813,3547457),(814,842273747243344016),(816,3252549),(818,1396149973036736534),(819,57430913249735399829643408),(820,1148521271623344298),(823,274854729019115365489080344615),(824,217710416576588),(826,218256615301124),(827,224307486343244),(830,1837513183288950800),(831,3383639),(835,71636086715060426458071173),(837,1148520721598988442),(839,2548021),(844,3514721),(845,279253417023684628),(848,3416421),(849,3449189),(850,1607853794636169308),(852,3383655),(853,197370525270066),(854,176479871082532),(855,7121285486199130292377),(856,125906632220829),(859,11437445230550361497641),(861,13134644787066249257001),(864,1148547663124029610),(865,227057339220018),(867,792313665255936879660489957421),(868,12215083159),(869,85838345315541998721253396),(870,1148547113166889158),(871,89464237222574612355031048),(872,176480005865580),(874,4612172460518827106333),(875,146090526637718666236546646020),(877,1720480069539831905),(880,3137845),(888,1860056471669530677),(889,12953493661),(894,139104060186811),(908,1396185707433091110),(914,15839568073),(915,11806353092075116109849),(931,900812295256481924),(932,837769594772398143),(939,14648101932350692417540),(942,1387137825308483604),(952,126459139391593),(955,2089185),(959,1585320401255530525),(960,188021186420761),(961,102816485286045),(962,208915598770235),(963,3449141),(964,1153060608667033781),(965,140754468831457),(966,3911115109376611991556),(967,16980459741),(968,169328482099220),(969,169328750534692),(970,3481957),(971,124825317342716425280978979),(972,11400574283493642354724),(973,1540287703718371350),(974,47189459978138878384724701075998933008),(976,3383607),(977,1445689568937811990),(978,31132238197548901095252000),(979,2941285),(980,12148121765),(981,2097305),(982,3416445),(983,3121473),(984,209461327675424),(985,169328750534676),(986,3121461),(987,1441205211435089945),(988,1387164214124494889),(989,1387164214124494893),(990,1387137825644060713),(991,12987070831177568067609),(993,940942028867007175288410570788),(994,12148048025),(995,139100771754153),(996,139103590645948),(997,3449175),(998,15101141161),(999,262470491963639807555462742032),(1000,140754468774108),(1001,1585336894333091872),(1002,209465488711702),(1003,4612140932570844381229),(1004,3383679),(1006,100616388239512),(1007,139101174407316),(1010,228702781046816),(1011,4612235510914550038560),(1012,1900697),(1013,18740379584583234373206036),(1014,4612172457769041264672),(1015,17181761765),(1016,140754468315293),(1017,127558718529700),(1018,12282282136),(1019,3911115109377417396240),(1020,9445602263833748283549),(1021,14966554779),(1022,125906699329684),(1024,13134568225872583958569),(1025,8597088057542539796645),(1026,139101174407337),(1028,127558718398628),(1029,125907571646628),(1030,2629941),(1031,15369773257),(1032,97318120980524),(1033,15369576601),(1034,14497161385),(1035,13490266265),(1036,1148524020469555354),(1037,4685968447862754517065),(1038,2398355981899552628777),(1039,99517413482653),(1040,869295345141883030),(1041,100616656674966),(1043,15369412761),(1044,106114751766686),(1045,11476983940),(1046,16980312257),(1047,16980123801),(1048,1387138925356941332),(1049,1900745),(1050,1612345298226061350),(1052,140200686051478),(1053,208915598639163),(1054,1711437685778587693),(1055,12148088980),(1056,12148088985),(1057,846776247359135892),(1059,103366643687583),(1062,140204712984792),(1063,855784545856987280),(1064,106115422937238),(1065,1646761),(1066,15369314466),(1067,140754468479133),(1068,12148088989),(1069,6369444187942954241130943197143090),(1070,140754468380829),(1071,1711436584656273453),(1072,156683964022804),(1073,1040434330542137494),(1074,1148521271623278762),(1075,140200283398294),(1076,1153060607593242781),(1077,140754468429981),(1078,1720444884831969342),(1079,140200551866512),(1080,7969754636150751002769),(1081,16980484269),(1082,139102986404013),(1084,103366241099933),(1085,1481701871268839432),(1086,12282150975),(1088,169328347611155),(1089,208915598639155),(1090,1396185707433091094),(1091,10604470301),(1092,4538367472023697268772),(1093,1720444882952634419),(1094,11585127269531094761514),(1095,125352715067437),(1096,208915733127276),(1097,169883070341228),(1098,824254399589310608),(1099,106115422920868),(1100,9445602264932320223377),(1101,869298094726373530),(1102,139103322013844),(1103,37783433354953237272592409),(1104,31132533327438582426968072),(1105,855786744947376279),(1106,89464311135655545251635236),(1107,208915598770275),(1108,7121298999746992775321),(1109,4612172442925231693872),(1110,107602994903118861514080309),(1112,68725987041350),(1113,3514649),(1114,12483518615),(1115,71334187369106840803901597),(1116,89464347790447414392070149),(1117,1842001386934575125),(1118,104465886945443),(1119,10330505466592283009044),(1120,140752858128585),(1121,84628386370166254490329113),(1123,1441205211434975257),(1124,1441187619047448601),(1126,1337604827618082848),(1128,31434469602905265302405128),(1129,127006345191593),(1130,71334187369105191335133341),(1131,140752992272585),(1132,14966800539),(1133,12617949341),(1134,1153027619291398207),(1135,12617949337),(1136,1955517018993661739016),(1137,1396149973036711961),(1138,100616656674968),(1139,569521333041661986113507926057),(1140,16980386008),(1141,16624427273292065200537604),(1142,169328482099236),(1143,905332389907341465),(1144,37783433354957087979618340),(1146,99135754568056224639754248),(1147,1396146124611698710),(1148,1955580069388444925960),(1149,2398292919958219440136),(1150,1144052858851360960),(1152,2398355982999265525792),(1153,2398355982999064150041),(1154,1711437685778554909),(1155,1711436584387567645),(1156,170982581739542),(1157,15237582622514066415641),(1158,15503532185),(1160,188022998655046),(1161,1387141124380196884),(1162,842268249215500451),(1164,1148548761762881719),(1165,106114751733918),(1166,1387138925357015081),(1168,106115691372688),(1169,22952468574),(1170,11437445230550093045801),(1172,208915733127260),(1173,139642205069367),(1174,106398090135933532204769349),(1176,855787295844057244),(1177,1153061708246114494),(1178,16980353052),(1179,1058450378654703789),(1180,1058450378587480221),(1181,209460522156052),(1182,2398315447853504561184),(1183,65304694271634111474427761275846230034),(1184,107605761626497342771732516),(1187,188022797033497),(1189,124825391170226766032961571),(1190,38387305919409498479771664),(1191,13208332683067894841382),(1192,15503917257),(1193,25703465030),(1197,1035923583082487973),(1198,3800358059550829625364),(1199,980563665984375451562933559321),(1200,11364221269087445540917),(1201,1008892082800304153),(1202,131407546204334),(1204,1720444883153985595),(1205,139104127590604),(1207,13134568225872584024105),(1210,2398315445104255696916),(1213,9445602263833748283552),(1214,147891428212812),(1215,11806488200064876650521),(1217,154484940767252),(1218,105564995911839),(1219,12281438231),(1220,15503990985),(1221,1139536614571597997),(1222,12147916844),(1223,141304224292990),(1224,1441187618846269481),(1225,1441187618846138393),(1227,1441205211435089949),(1228,13134568226422339739683),(1229,1765480877145907216),(1232,140200686051494),(1233,10920940892388331905032),(1234,4612235514213554298921),(1236,103915996815404),(1237,103915995889692),(1238,1441187617638129681),(1240,1441221704109383721),(1243,13134563722822712401961),(1246,107599010100150317097525289),(1247,169882935853115),(1249,1720444884832075873),(1251,17181761737),(1252,120960775782469),(1253,1697253590914048327684),(1254,1040437629076840592),(1256,102816485318825),(1257,128654404575399),(1258,1441205211435089951),(1259,1441205211435032607),(1260,13134568225872584187940),(1261,140754468741308),(1263,15369347237),(1264,17114833112),(1265,250085952602926880966257614870),(1266,16980385980),(1267,10330613546385800347668),(1268,140754468479149),(1269,2097377),(1270,10872889493),(1272,227056063946774),(1273,2072801),(1274,17181769953),(1277,1387164214258737193),(1278,7261949466474829975125998686486550),(1280,17181761705),(1281,27716730950),(1283,7969880733091825352837),(1285,15385147560757058314260),(1286,1441205211434917905),(1288,17114341529),(1289,4686036004053637849120),(1291,29319956290787428287234064),(1292,448179029088805865161474457692),(1293,37783433354953239219109968),(1297,169335864074260),(1300,114859316620744658996461597),(1301,17181745321),(1303,762587084164157736837386993668),(1304,1787958192546979861),(1305,1788098380413829145),(1307,2398315440155648008200),(1308,3911146645022182850576),(1310,15504023768),(1312,792313665255936879660489957424),(1313,14611532742964030554209),(1314,208915598630941),(1315,208915598680155),(1317,972865490979594390),(1318,972883632921452694),(1320,99517413531805),(1324,208915598770227),(1325,140203303641304),(1327,3837386678229071609881),(1331,17249067104),(1332,10330460425648139870216),(1333,208915598762029),(1334,2097248),(1336,188023401332809),(1337,107598382910851808959569961),(1338,14647169687227289714692),(1339,107605761608481292780216356),(1340,15975452360722832760861),(1342,4021714505177285935108),(1343,238047824478228),(1345,12987079838376621506589),(1346,208915598762085),(1347,127005875265688),(1348,97318457319579),(1349,13221798050),(1350,1144041314314666167),(1352,37782732306603249683062825),(1353,10330505473189352775685),(1354,37782916828106973113630756),(1355,10403119255),(1356,84628386370172851560062996),(1358,17248559230),(1359,17114833128),(1360,9445602263834016800944),(1361,972881985667440797),(1362,17248010304),(1363,17248559228),(1364,17247993920),(1365,4612172460518826811417),(1366,140754468774113),(1367,17249050750),(1368,17248010364),(1371,14093884496543895527471),(1372,12148031637),(1373,272378244514564324465945534489),(1374,9445881489759759892637),(1376,12282282143),(1377,32040260867454665727688722),(1379,14611532742964030513249),(1381,12986944727637813633041),(1382,1148520721598955670),(1383,1139516820879122589),(1384,102816619552937),(1385,106115422937254),(1386,10872922261),(1390,10330613560679719968788),(1391,1153060608599883949),(1392,2398342472200383283220),(1393,7969813179097481904264),(1395,126455314186407),(1397,17247764544),(1398,16980484140),(1399,1067482317055287450),(1400,130307833241773),(1401,1148548761897123998),(1403,140754602934335),(1407,1711436585126076493),(1408,1711436584656314445),(1411,1067482317055295675),(1413,37782658519623655907237908),(1414,201763470950416),(1415,10330613552982870114321),(1416,37783433323401100503883788),(1418,940872213290234954960546979844),(1420,918842637422821517),(1422,1878069770264682516),(1423,905319193217540233),(1424,99135754568056224639950865),(1425,140754468577468),(1427,2398315446753187569689),(1429,125357748199465),(1430,1153060608666984621),(1431,95668317429913),(1433,309517956961089724291509600300),(1434,4686035998008269864989),(1436,572010483352559645),(1437,93089243672386384525762576),(1438,945824577910286286126261682252),(1439,900812295525097609),(1442,37782843009601082367393808),(1444,1711453628831604833),(1447,1441187617906696224),(1450,69520245237368733740368022),(1455,8486358061202238005416),(1456,38386863053418397889306665),(1457,71282001449572881534262582796487999504),(1459,12101532543344460726280),(1461,38386863053418397889232928)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2465584,get4 s2465584 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2465584 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c3a06ec45b03c5 0x1d0c2ab872301ca 0xcbc2e680c90eca 0x3cc51b870e8193) (w 0x42618a873481cb 0x6661748a9705fa 0x1d4c21880430ee9 0x1d0c4f9833d0ed6)) (q (w 0x10e3b280c90b9a 0x2ab2064c0a912e9 0x7c407441e38b3a 0xcc23283b10152) (w 0x1d943ba870f0ed6 0xecc2bd8a8d0e46 0x36c06e81e312c6 0xcbc02185cd0e86))) (q (q (w 0xcdc3ac833d0ea6 0x11d20f6c0250002 0x17ac12a82f91446 0x95c05480e30606) (w 0x66438780c5152e 0x2b4417481e312c6 0x1d0c06d80dd117a 0x10c0f685cd0ea6)) (q (w 0xcbc19b833d0eb2 0x2ae2021c001004a 0xb4416987f5034a 0xcc06782768333) (w 0x6643a9876b0e46 0x1d9418889e501b6 0x58c054855883db 0x1d0c387873503e3)))) (q (q (q (w 0x279418a84530e46 0x21d439a41f98b3a 0x2d8422c8317040f 0x1dac019846501ca) (w 0x7e43b287230e86 0x2a447040e583da 0xa5c46686ce83db 0x1dac59c870e83f3)) (q (w 0x87615c88e2842b 0x27cc10ac3290429 0x5c42f389688447 0xb2c03a879284cf) (w 0x16742ad874301e6 0x1d6111844f084a 0x1dac07981710595 0x1d611180750e86))) (q (q (w 0x1d62111c1c30f25 0x401280e500ea 0xebc25740758086 0xecc06d857b0332) (w 0xfba072c3110eca 0x15843a1870f03e2 0x6662ce84530f16 0x172c25e83ff0899)) (q (w 0x24d20f8c171169e 0x7c439a898b097a 0x81449a41f18ac2 0x7c40dd87351316) (w 0x6643a1876b08ca 0x1c8c07287650066 0x78c133876a81cb 0x9403a80e50eb2))))) (q (q (q (q (w 0x1d6203ac0430002 0x27cc3e380e5842a 0x1c3a0ccc00100ea 0x78e3d086511192) (w 0x2a000c9f30001 0x1dd423283b11406 0x1d0a005c7650ed6 0x10c43a9876b029e)) (q (w 0x10c01280010016 0x251a000c19900ea 0x2e48488e30cae 0x7e2021c33704cd) (w 0x222c17940758066 0x53e2ad810108d2 0x262439188e70ee9 0x43bd854f0f9a))) (q (q (w 0x1c8a0ccc30d0e6a 0x20543bd876f06ce 0x1d6419b8001085a 0x91416041f18332) (w 0xa41d0849f0366 0x1dd43b88ab7091a 0x156c19b8001076e 0x1f6432281630ede)) (q (w 0x17b432986a10ca2 0x1c8c012897f0caa 0x188432f89890f9a 0x140433b85a90ce2) (w 0x1eb45428565148a 0x26ac3b7897f0ca6 0x1d642ad81f10ef6 0x66601280010332)))) (q (q (q (w 0x6620d9c4db1011 0x6663a18001101e 0x40cc842d11d1 0x2a1428084988333) (w 0x57436f817d1122 0x5760a187530706 0x57425e808102f9 0x13ba040c1430ea6)) (q (w 0xbcc4488a85086a 0x1e1c2dc86450db2 0x26b44d889930c5a 0xacc03282230c62) (w 0x153c0408759066e 0x1dec391876f01e6 0x19601281990586 0x18dc1c1828112bd))) (q (q (w 0x1dec39181a10dbe 0x940cc800100ca 0x150a032c0010f9a 0x2a453f414389c2) (w 0xc5c4b7870f0d4e 0x4643c5875909f2 0x1c8c3b78775091a 0x66401282c301e6)) (q (w 0x10b4032859d11ae 0x1942ce81430002 0x19405a8001085a 0x10c3ac40658002) (w 0x1941bc85a48087 0x109c2a340b58af6 0x2d3a05ac0b50002 0x2a449d4119901a)))))) (q (q (q (q (q (w 0xf7433e4143920a 0xb434e85b908fe 0x1943b5402d94f2 0x5f61ce875282bb) (w 0x2d4032831101c9 0x32438740658e86 0x10c18a83170e6a 0x2d4391802502e2)) (q (w 0x4429806502ba 0xa2406b82e88087 0x256c032c7f500da 0x2d616889890fea) (w 0x1cd417080bd03c5 0x26940fe833d019e 0x153c3ba87530ede 0x1d4c0b9876e817b))) (q (q (w 0x9405e87590e92 0x2f63bd872308e6 0x2343fe80c3008d 0x136c1d383cf0796) (w 0x2d421383b5017a 0x9406d80010086 0xb84522866e817b 0x13ec3d0890b0f5a)) (q (w 0x284c32886530a02 0xcf4067816306fe 0x3241bb870e8193 0x1dbc19e83670e6a) (w 0x12c401280430ea6 0x10c05a87230ef6 0x2f401280db0002 0x23f400080bd096a)))) (q (q (q (w 0xde42bd8001084e 0x12340408530816b 0x1c8c3ba876f01e6 0x153c01280b50e86) (w 0x11c242801a8103 0x23041e783cb011a 0x95200dc4db074e 0x2a5c0d3826310c6)) (q (w 0x2d658382fd05f6 0x6a05ec9df0e69 0xed43bd8081085a 0x9400080db1312) (w 0x15ec1bc88fc8037 0x6e000801b084e 0x234023801d1011 0x761d383cf0796))) (q (q (w 0x41db802d146d 0x1cd2016c02502e2 0x206002804783ae 0x32600d804313c9) (w 0x15243fa80651005 0x5f43b540e585a2 0x109c26d801c82bb 0x394064815c803b)) (q (w 0x36c0008043084e 0x2a5c5aa40e5804a 0xcbc19b875905fa 0x2daa0aec02501b6) (w 0x5c43a180f308ca 0x5f6012876b02e7 0x36c1da801d02ba 0x401280e50086))))) (q (q (q (q (w 0x1194016415d8192 0xd043a180f30e1e 0x1d6406e876b067e 0x6c06d832f066e) (w 0xb601280c901ca 0xe9c26a80b50951 0xcbc19b8759005a 0x135c021802501b6)) (q (w 0x1daa016c00102ba 0x9407281730192 0x15b43e4402d805a 0x10c01683a70952) (w 0x5744e384d70036 0x12c4263401b8002 0x6c000842702ba 0x74195817c8037))) (q (q (w 0x39400d80c9076a 0x2544000802501b6 0x200dc001084e 0x2a000c01b10a6) (w 0x1422005c0cf08ca 0x1d5c2d7401b89ce 0x10e03c81e0805b 0x1e615f823d1119)) (q (w 0x76205ac2470f2d 0x54423740c9819e 0x6bc0fb894a81bb 0x15cc27883d881cb) (w 0x15920aec58d1646 0x296447141738f62 0x6661b582e682fb 0x85a0d0c87b0785)))) (q (q (q (w 0x10b42a3406580ca 0xdac0ae41af8b32 0x7ec4e5415d862e 0x9a0ebc9a30452) (w 0x1faa01cc03903be 0x73453a41d9819e 0x3260648790839b 0x2aea0f1c7a306fd)) (q (w 0x16340f8c45d0a42 0x240a0fbc32f15ee 0x29b20fcc3310572 0x33c0f1420594ce) (w 0x23b40e38a2e83c7 0x276210ac8ed036a 0x240a114c5030392 0x91e19882b902e2))) (q (q (w 0xa6c31487b50429 0x1fb2133c33b0672 0x154c0bb878d0886 0x28c2d785b71486) (w 0x1e4453581b5038e 0x194c17c87ad11da 0x2bca13bc171118e 0x176c0d3810d050e)) (q (w 0x1d6418782fb05fa 0x5f20d3c32f0662 0x1e0c358871f0a06 0x5f410e875882fb) (w 0x194432987a10f5a 0x11cc0d3817106fe 0x9da0bec7350ef6 0x1d0a0d3c74304ce))))))) (q (q (q (q (q (q (w 0xdfc32887a1009a 0x78a0d3c1a702e2 0x69c3bd421d82e2 0x5f639a820502fa) (w 0xb616380a30059 0x14ec2a881a78ce2 0x3417c8443087a 0x3632987ed113e)) (q (w 0x15ac29d8443034d 0x69e2a98a6b0aca 0x23b20bec17d0ea5 0x164c3e842878392) (w 0x164c42e87428513 0xbe4143876e851b 0xa34198804d0c76 0x116443587590512))) (q (q (w 0xa1e3a9817d0b26 0x13744fa821d0e5d 0xe6c456421d8b26 0x1cba144c9f5113a) (w 0x1a8432882890f6e 0x2b8431d87a1013e 0x87439880cf009a 0x15c43ac84f90662)) (q (w 0x1c44394845910d6 0x164c42e82870e56 0x28c285417d82fa 0x1ecc3c985d30156) (w 0x191432d86370266 0x1b4c36f829b0526 0xacc2aa8565113e 0x11fc1dd8034843b)))) (q (q (q (w 0x171434c842301ce 0x1b4c36f86dd0cfe 0xd40d38564806b 0x28bc2d384670b92) (w 0x2ac05181b51396 0xd4a01ac2c7058a 0x69e1bf8a17083e 0x1b4c36f867f0cb6)) (q (w 0x6d60b8853b0aca 0x1e1c33f8655034d 0xa4c0da80350c5a 0x231a01ac1710536) (w 0x360b88035001a 0x14ec338843d0fcd 0xd60b882c51466 0x108c07383bb0801))) (q (q (w 0xd4c32381410cf6 0x11fc23d837f087a 0x19fc45986990caa 0xd431686350f0e) (w 0xa6c14982591472 0xd628384ff02e2 0x290a016c6750059 0x1fda0d3c6710aa6)) (q (w 0x10f432286550266 0x1e4c3f3862d0f0e 0xa6c14982591472 0x141c27f82b30aaa) (w 0x3610e800c836b 0x81442c87430ef6 0x8760be82d90af6 0x79626e838d03c9))))) (q (q (q (q (w 0x223c3bd425989f2 0xd210ec21d04b2 0x1c8a01ac171036a 0x27620dac735043a) (w 0x1d0c3ba81c9090e 0x15c427c876f0eca 0x13842c98a0108b2 0x1d645158735153e)) (q (w 0x2174391859302ba 0x5760be81b50b26 0x195413b8267132d 0x5f605487910f0e) (w 0x6d62c681f10b1d 0x6dc1de88eb01cd 0x276400c86d50936 0x1fb4149829b0996))) (q (q (w 0x1a8c36f85c502c6 0x140c223856b0db2 0x5743874019891a 0x1d9400c8774836f) (w 0x137426c87530ede 0x5f43a141f189c2 0x123c11f405980b2 0x29c050852d0aa2)) (q (w 0x117c56e80190d8e 0x2aac3df876507f6 0x16e42e984270d7e 0xa6c149854913ae) (w 0x1fb432d85c50d32 0x15ac36986df0dba 0x15ec02c888f0ede 0x7c43a9844702e2)))) (q (q (q (w 0x1dec39a8205036e 0x1660548adc8033 0x19042ef860513f9 0xec415c88e30c7e) (w 0x1d943ac81f7019e 0x13843b787c7091a 0x151451587750992 0x5f62c987531402)) (q (w 0x2bdc2f4845d0b8d 0x33c0b181d901c6 0x164c3a181b78152 0x574387817d0ea6) (w 0x1eca00cc7230032 0x1f920bec83b0f6a 0x111c0068b1d006a 0x1fda006c0a902c6))) (q (q (w 0x9ec06684fd0a0a 0x20d425b80e313b2 0x1aa445987951222 0x18d4319802f0cfe) (w 0x72416688e10c5a 0xec40e287430152 0x1cd43b78765091a 0x10c410287750e1e)) (q (w 0x258c06d88e51456 0x151426488530eee 0xd6391801902ba 0x111c24684cb1431) (w 0x1d943b78ab9111e 0x299c38787350eea 0x10c405885930ef6 0x57401a88e510a6)))))) (q (q (q (q (q (w 0x1d0a058c01901b6 0x299c3878735001a 0x2c42c9857b0ef6 0x57401a801905b2) (w 0x1ebc4cb400d8e46 0x68200cc331120e 0x6d2015c39f0056 0x33c34d4035891a)) (q (w 0x10c47c40b18662 0xcd419982b30b76 0x10d405581ce8087 0x15940cf84eb0132) (w 0xbcc3d987931076 0x191417c87ad05e2 0x15541bf86510ca6 0x77416a415d8566))) (q (q (w 0x1cdc123873c8343 0x258c0fc8752836b 0x1d643bb81b514a2 0x344e88742836b) (w 0x6820dac00d036a 0x6d447287431572 0x3220d0c00d01b6 0x211c03740c982e2)) (q (w 0xeac22b80390262 0xc4c0ef805f0542 0xaa44378666836b 0x6d41ec825104d2) (w 0x140ef805f0542 0x34024831315aa 0x3260648752836b 0x3240e2c0a90e1d)))) (q (q (q (w 0x6840da87770ed6 0x6d6212876a8193 0x12220e7c33103c5 0x73a0ecc12911b2) (w 0x106c01081d902ae 0x71422880b1013e 0x6bc26e87530162 0x1d642cc842514b6)) (q (w 0x1daa010c1a10192 0x843a981cf02e2 0x860d080c90eb2 0x94429981551231) (w 0x219c4698a970d16 0x3406d836b15a2 0xdfa058c0210eee 0x1ecc3c386550086))) (q (q (w 0x6e4261404382e2 0x16d40f085af070a 0x7cc355894e8193 0x12341d880c505ca) (w 0x3260b880c882ab 0xec426581550a3d 0xcd406488d30eea 0x1dbc0ae832f0666)) (q (w 0x5c42aa82b30eca 0x215402180a30156 0x214c06d88e5040a 0x10e00682570eb2) (w 0x314354814505c9 0x3263d9895d0c5a 0x8405880430ef5 0x2cb2010c7230342))))) (q (q (q (q (w 0x6dc387404390e6 0x2c62c987f10ea6 0x195441a84ab06f5 0xcbc01780cd0d52) (w 0x23e44ae862d0f0e 0x1d9405487b30192 0x1dbc387877512c6 0x28ac218877710a6)) (q (w 0x10c3ac80b10566 0x164c3f882570342 0x363918021001a 0x8601681c71465) (w 0x29a2016cb0d0a55 0x70c1154043826e 0x3260d282e68163 0x12820a2c2970e45))) (q (q (w 0x1c9c29c86530d42 0x5560df8503049e 0x3da0aec3310d6d 0x8240e841a195c6) (w 0x6de26889bc835f 0x96a0dcca6b1485 0x1e740e2c23b0522 0x1b7c301862700a2)) (q (w 0x111c28185550ad2 0x9e42c041c782ca 0x27820e7c34905e2 0x1943fa41d18856) (w 0xfcc125835680cb 0xd6458341d98626 0x77e15987ba83bb 0x160a0f1c63711d9)))) (q (q (q (w 0x4fe1a582f3027e 0xae4324864310b5 0x7f430c82c483e3 0x108a0fbc1bb0562) (w 0x13ec2b1421d88ca 0x59459a422b8aa2 0x270c259851e847f 0x190c373821505be)) (q (w 0x108c34487cb0c6e 0x1194158854f0762 0x2c1a6834f019e 0x108c3e585d4842b) (w 0x23c212cc4670202 0x99e54a83750a7a 0x128a134c013145d 0x9de282825d07ca))) (q (q (w 0x13b213cc0cf0321 0x22342c08097033a 0x4c1a388850e32 0x1e9c4ec419d839e) (w 0x29345a44287906a 0x1bac3d686051246 0x10ac23281270dca 0xde45758a110efa)) (q (w 0xa2641787ab0ef6 0xa363b58aeb13d5 0x2aa43d5429186f2 0x49c1ea86e48527) (w 0xa8628186a48537 0x223408081030dad 0x161a080c55b05e6 0xa8435d42a992a6)))))))) (q (q (q (q (q (q (q (w 0xb0605188808543 0xb2e35087ad0f85 0x47216dc1cd1465 0x6042b2411d827a) (w 0x49436941818ace 0x11da092c54f1252 0x76409642df87fe 0x166c2c741d98626)) (q (w 0x3fe02f80fe85c3 0x71a0a7c34b029d 0xd7c48d41c7837e 0x16d2177c399072a) (w 0x7b2180c1e10502 0x840dc41ed8066 0x6e615982f48043 0x22a217ac3230ae5))) (q (q (w 0xb3218ac30906aa 0xd5417d43179462 0xc2c2cf8574864b 0xccc5a2883a8653) (w 0x2b9c17d432b866a 0xcce5698355060e 0x1aba19bc32115bd 0x7a4391433d82fe)) (q (w 0xcbc46441e98df2 0x20e0b78082867f 0x1dd21a0c7ef0ee9 0x13143ba434d8982) (w 0xd7e258853286af 0x1dd210bc4b1042d 0x13643ba436789ae 0xe0e269877486ef)))) (q (q (q (w 0x1dd21c6c4b109c5 0x8443ba420d841a 0x84e10987748423 0x1dd21cec6cd0ee9) (w 0x27343ba439f8d82 0xed651e8774875f 0x1dd21dbca010ee9 0x14d43ba43bb938e)) (q (w 0xefe2188774877b 0x1dd21e1c4b115cd 0x14bc3ba43c5921a 0xf2e5438774878f) (w 0x2d7a1e7c4b116a9 0x12c44b243d38962 0x196258806487ab 0xd5a199c4b10665))) (q (q (w 0x2a44f34357841a 0xef62a083bc87bb 0x12b2049c3ab0125 0xa0c19e43e58706) (w 0x664583866913a6 0x274c54b8acc8507 0xa0c44d8669160e 0x9845528aa08507)) (q (w 0x1d7c2bd86690506 0xbdc0a688668507 0x1a2c4e98ad2829b 0x2bba17bc307029a) (w 0x1d7c14182f7029a 0x22cc02c8204829b 0x1be405487910c6a 0xd6c0a687531422))))) (q (q (q (q (w 0xc143a183090e1e 0xf620a6c75f0eb2 0x37440c428387e2 0x120c1ca40dd8ebe) (w 0x3763af835b01ba 0x106c3fd81210729 0xf641f883ed01ba 0x1d7c1ad88191266)) (q (w 0x3763af835b0b1e 0x372090c2610721 0x1d642bd814d154a 0x1bc423839081bb) (w 0x1c8c209803906b2 0xb443a1889313f6 0x98c130826504e2 0x13e43b7851b0496))) (q (q (w 0xe63bd84f30efa 0x24c20a6c4f315e1 0x53412a806d050a 0xc3af87530072) (w 0x105c090403989e6 0x13cc569885113a6 0x2e605c806d86aa 0x2e420d842b00d9)) (q (w 0xeb41f6851880db 0x2e4141806c8173 0x33c3ea406d89e6 0x63437c876b1122) (w 0xf641fa8131030a 0x1d4c279877b09f2 0xa0c05f877d00da 0x13cc3af806d0072)))) (q (q (q (w 0x1b63c783288073 0xe63af803909e6 0x9e405cc2890df1 0x79c28d41218ea6) (w 0xc55c82d703b6 0x2fc141805a8007 0xd641aa81210e1e 0xbec0018743065e)) (q (w 0xe01c875f00da 0x772090c0bf021d 0x1b6c583405b80b6 0x158c36987d90ef6) (w 0x16c21d84510ed6 0x4843be854f021e 0x16a090c4f90ef6 0x276a02dc459017e))) (q (q (w 0x43a0a6c76b0b42 0xe4001812100b6 0x236c08740038ebe 0x32c13d82688073) (w 0x18342c082c50f22 0x1e843ec86370cca 0x153c44886d30dbe 0x13e4002819b0562)) (q (w 0x77403887530efa 0x2e401c87430ef6 0x13cc1928b07065e 0xc9400587528073) (w 0xcbc01c80b9029a 0xe63be84f3160e 0x1d643af800300da 0x95c28d405b81ba)))))) (q (q (q (q (q (w 0x1b616881db0102 0x1d4a040c465047d 0x106c04f889b0f22 0x94c1f9812c8197) (w 0xcbc3df82ff0e1e 0x1be43b5812708ca 0x1a64065842b084a 0x1b7c36e87d90c6e)) (q (w 0x1df427c88910da6 0xfb41fa83f10ef6 0xbec0d48ad28197 0x49c3c8832f0ea6) (w 0x1b4c36f87d90c6e 0x1d7c2a38aeb1122 0x1df427c841b013e 0xc0368743000a))) (q (q (w 0x4861f683f10ef6 0x1d4c10a83bd0681 0x1cd428d877d10a2 0x119411f870f0092) (w 0xecc37c8a970ed6 0x109c21584250eca 0xe43be80cb0242 0x1b43a1875f000a)) (q (w 0xe41ec877b0006 0x43a001c75f0006 0xa01cc24d0092 0xe06e875900b6) (w 0xe5413f81490bc5 0x1b609c800480b7 0x4dc0b48b630db9 0x2cd414d89051162)))) (q (q (q (w 0x292a065c44708ca 0x174c0b786f90856 0x3760628157026a 0x1fdc06681410171) (w 0x191c06e847f07fe 0x80c18483d281bb 0xd3c1a587530eb2 0x33c041410f865e)) (q (w 0x744b0408386a2 0x18dc37988150e86 0x20c21380db0d12 0x5bc23f83ff0eca) (w 0x110c32387f70c96 0x1a242e2875f087a 0x1b9c2c1867f0d22 0x20e2a784650f96))) (q (q (w 0x2bac090c46505b9 0x148c06e412d954a 0x4d6232827d0afe 0x7cc29184e9097d) (w 0xcbc1a482e501ba 0x1ba432485df0276 0x33c3a981350dda 0x1c3c1d88465018a)) (q (w 0x15fc291808281bb 0x1924373813f039e 0x37410e86890f96 0x1b4c41d85650886) (w 0x1c3c458812d0d22 0x153c3af823f0566 0x45c55284651552 0xf0206ec3b115d6))))) (q (q (q (q (w 0xffc21580b71392 0x20c3fb86f900ee 0x198c21d843d0886 0x1f2c373827d0d22) (w 0x45c2b384650a9e 0x43c36987650762 0x15fc291875f0b06 0x2bac23287cb0dce)) (q (w 0x1de5528aa90a9e 0x29c2041c1d3112d 0x2a94575846500ee 0x1b4c48240778eca) (w 0x15fc29180ca821f 0xec408787d904fa 0x214c232854f0eca 0x1c3c50180768197))) (q (q (w 0x2bac1d884650196 0x151c3b28aa9154a 0x1de219837910a6 0x1dac38780cb077d) (w 0x37410682ea8197 0x2a9406586f30e86 0x1d641bc85451552 0x314067875310a2)) (q (w 0xd84093877c8197 0x1a7c17287d9065e 0x72414389d903e6 0xc7c3a18735111e) (w 0x2b3c1a286f30ef6 0xbc47a410f8ede 0x10fc22287f6805f 0x41421c8680825b)))) (q (q (q (w 0x11e41fd87f71222 0x149c154412d825a 0xaa209ac55b0692 0xbc096852310fa) (w 0x156c0b286630d22 0x119416e83b1026a 0x1df2017c8510eb2 0x43c387802f1072)) (q (w 0x13242a084dd06ee 0x33406780cb0ea6 0x109437c87650ed6 0x31403b842b084e) (w 0x204418f8abc805f 0x246a03bc3790e6a 0xe5a065c38b05da 0x5641bf40cd9242))) (q (q (w 0xd74427410f866a 0x213a096c17f031e 0x40209ac0411242 0x864006407980f2) (w 0x4e60ed87f28203 0x20a412f810d03b1 0xd9c2a4413f8546 0x5660c78870829b)) (q (w 0x5a6128850d04dd 0x6720cdc0a50399 0x1b4c3d086450fb2 0x155441d817d0c62) (w 0x3b4410419d8566 0x72a076c17f0416 0x43be41a98186 0x12020e7c75f0397))))))) (q (q (q (q (q (q (w 0x1daa0e9c3fb0886 0x6343b541d9885a 0x7762d1876a831b 0x1daa106c42f0ed5) (w 0x11443b54215889e 0x936245876a847f 0x11ba129c4890ed5 0x11cc0c9425588e6)) (q (w 0x97e239840a8327 0x16920cbc473032d 0x166c1de426188e6 0x56e0ad825884c7) (w 0xb42106c20d0a8d 0x69410b4259863a 0x241f08056834b 0x85e33086708013))) (q (q (w 0x99608180a10235 0x18c200dc3e70035 0x41c1794269888e 0x15403983350482) (w 0x29cc13b800f0476 0x1e54058825b04ba 0x18cc32285bf0c4a 0xdd411182b30c5a)) (q (w 0x229c25040558386 0x18cc3c387950db2 0x2642d640b191da 0x13ac0dc82f1027a) (w 0x4e00981b10bde 0x275204cc31f0ff1 0x7642a54107866a 0xd6417d41d989c2)))) (q (q (q (w 0x5de0bb8afe8477 0x5760ae868f0f25 0xb32138c2150ae1 0x99a00ac017002a) (w 0x2ac41840178392 0x140c00b42798382 0x11ec03f8476802f 0x9f62de87d280ff)) (q (w 0x237a13fc2a502fd 0x5d423d4283860a 0x4fc3ac407f80fe 0x78209fc70f0e6a) (w 0xdf41bf827300fa 0x1e84332860d01a6 0x1f63c386550c5a 0x235445b808d055d))) (q (q (w 0x5a41ec85150126 0xc4c1d6805f004e 0x24e0cc8758811b 0x16ea069c1d51015) (w 0x3320b1c1630152 0x33611980ed0082 0x3bc48d8541046d 0x144a077c2e901aa)) (q (w 0x8cc10482e313da 0x3bc490838b0082 0x32c09a823281df 0x56444a80f48197) (w 0x8244f6416982fe 0x32c10580ef02d2 0x3b613f80ec8197 0x354171889900dd))))) (q (q (q (q (w 0x27b4002803b01e2 0x32c076820b0412 0x246c1c382ec81df 0x32c07682ef019a) (w 0xcbc14440cb81de 0x32c0118005117a 0x10ac09a812d01f6 0x54c21480f48047)) (q (w 0x35405d82e90296 0x33605d898c8197 0x3b60b285f11209 0xb8203cc2b900f1) (w 0x129c12c40ef86c2 0x2bb42b940f1863a 0x4d6213814c825b 0xf3a0a6c4db1065))) (q (q (w 0x5453e415386d6 0x29dc4a082b5056e 0x26b45174015858a 0x26440b38b3a82d3) (w 0x191432d86370266 0x59e15986d30dbe 0xe4a0a4c14900dd 0x154c338405b80b6)) (q (w 0x165428841758aa2 0x16ac0e680b482ff 0x5042e985b50c3a 0x1e8415888f70c1a) (w 0x3d43a380f6816b 0x1ae42318646839b 0x9ec4a6852b005a 0xb6246894f096e)))) (q (q (q (w 0x1cd20eac2170745 0x2cb439a41e18642 0x1e843d6840c8417 0x85e4cb86510ca6) (w 0x1cd2119c44708f9 0x2a143fb4237860e 0x9ce1b58aa284b3 0xd3c4cd81f50575)) (q (w 0x1bec123875483eb 0x1ea420a82d484f7 0x97c0c780f884ff 0x23bc02283a507a2) (w 0x2c62022c42709c2 0x5440958129063e 0x106c1f4847100d2 0x63411f8253049a))) (q (q (w 0x260a07cc1dd036a 0x2902095c0590152 0x29ac0c0855302ee 0x5de1dd8b2a82a3) (w 0x1e4a0c6c27f0e69 0x110c09d418f937e 0xd1c41d8785110a 0x19143d082b10a9e)) (q (w 0x4ee3c386d90c5a 0x4ea126c2b104d1 0x9343c9819d087a 0xfcc125823a8277) (w 0x10dc4be419d8312 0x1204039800907c2 0x3a408f811b08f6 0x59445985c10d32)))))) (q (q (q (q (q (w 0xb340cf82448013 0x17fc32287870372 0x4142af811b0bfa 0x19c3fb861f087e) (w 0x1ce223821680cf 0x5ac23d82dd0d21 0x66c0d340e9888e 0x18dc3d68b1d1452)) (q (w 0x140427d869d0d26 0x111c0b586d50902 0x47e4908392820b 0x1cd20cdc62b0e69) (w 0x1f74032419f864e 0x69e213838c80cb 0x1cd20e6ca070399 0xbc3cd42178496))) (q (q (w 0x13843b281b508ca 0x1dec1db8545105a 0x5940f6423b8d12 0x10ac0da86f903db) (w 0x1c8c41684270eca 0x455481c90476 0x15ec0e785030ef6 0x9163d586f88477)) (q (w 0x8ec31b89130152 0x1bf43ac82f50e1e 0x13e4281877b1552 0x15ec0e780010392) (w 0x2aa44828a9c8477 0x3be077877c8497 0x1ea129c31b10f1 0x3ec15386c90076)))) (q (q (q (w 0x10ac197815901ea 0x8c0c280b9016e 0x2844495407b8df2 0x1ec18487590172) (w 0x1ee37c80230ea6 0x724281879903bd 0x1dbc264848d0ef6 0x15141db859700ee)) (q (w 0xde4552877d1456 0x3e203bc2530e86 0x1ecc04f857b024e 0x1dec554885681f3) (w 0x18f417c86e701f2 0x1dc1a388850c76 0xbc1bc82530e86 0x18e402c8a6c81f3))) (q (q (w 0x2aa44028743009a 0xa42026c3790ef6 0xd1c31e86e7024e 0xd1c05c804d11c6) (w 0x13607c870f0572 0x1661a1815b0b69 0x28404e86890f01 0xac02c85af0206)) (q (w 0x59428f820103fe 0x132437c83b114be 0x1eac1db876f0eca 0x28ac53688530a8a) (w 0x3e4387804d154a 0xae01783790572 0x108c10e845d01dd 0xb9c36d877c809b))))) (q (q (q (q (w 0xb543bd822d1342 0x38c3a1809f100a 0x1f2c2e286e707ba 0x29b40b2804d0d12) (w 0x8c37c802f0a8a 0x214c3b283bf0762 0x8740b2827c809b 0x2aa454e81dd088e)) (q (w 0xde41df83b1009a 0x1be44298765005e 0xddc1ab404d8046 0x214c1d9876501ba) (w 0x1cd4068876e80b3 0xacc02c80991456 0x2b3c03b87430ef6 0xde4026870f04a6))) (q (q (w 0xac3a980230df2 0x80c026870e8057 0x1dba026c02b0eb2 0x15343b287950452) (w 0x1e440da81d90c66 0xc1c3bd87350102 0x1341db87530616 0x1c3c04187430152)) (q (w 0x1660158759079a 0x1d941ca815712b9 0x2040c881d9065e 0x16400186fd0ef6) (w 0xedc3a9802f06f2 0x20c3a180a9009a 0xac3ac83cd0e1e 0x1d94264803480b3)))) (q (q (q (w 0x214c2a2835b0ede 0x1d6402c877d1456 0xedc02687530056 0x19fc3cd4035848a) (w 0x92c02286d30eca 0x1ec1e2870f022e 0xde4026802f0df2 0xd454e81dd08ca)) (q (w 0x20440ce8390805f 0x11618483790e6a 0x11406881e50edd 0xcbc38783090006) (w 0x774017800b0102 0xac401a8aa9153a 0x1343a980830e86 0xae1bc802b0eb2))) (q (q (w 0x40437c81d10ef5 0xbe015875f039e 0xcc42aa81f10a7d 0x1cd400289150eb2) (w 0x5c01d822f0462 0x132416c82b10342 0x8ac0e9802c8077 0x19fc3d685df0d22)) (q (w 0x111c07486810d0a 0x2cbc062870f0842 0x10407d80f702ae 0x1d4c156837300e2) (w 0xec4264842b0076 0xbc3b287ab14ce 0x1d0c1e2876f091a 0x205c3f484dd1082))))))))) (q (q (q (q (q (q (q (q (w 0x1d7c0e781010df2 0x2c2c39a402d8056 0x6640758759035e 0x27c10488231582) (w 0xe1436c86288077 0xffc329878700fa 0x5c0828b1d058e 0x111c01d87530562)) (q (w 0x27b405b870f02d6 0x21043a1802d013e 0x299c26484dd0ede 0x205c3b287ab0fd2) (w 0x73c08086f90432 0xae017802b0ebe 0x1cd2016c3130e69 0xaac39a402f863e))) (q (q (w 0x1060f587348077 0x1cd2022c1e70e69 0x95c196404d861a 0x1de0c5873480b3) (w 0x1cd203dc5170e69 0x9b439a406180c2 0x206135873480fb 0x7ba041c26f0e69)) (q (w 0x17c39a409984ae 0x27612b851c80bf 0x1cd2050c50f0e69 0x92439a40d184a2) (w 0x17602e873481bb 0x1cd2071c65d0e69 0x24e439a40e98aee 0x3be49b873481d7)))) (q (q (q (w 0x1cd207bc6af0e69 0x20a439a40f98546 0x41634387348207 0x1cd2093c97b0e69) (w 0x207c39a41578632 0x56e11a873482b3 0x1cd2024c0490e69 0x17dc39a418b9086)) (q (w 0x3fe07f87348323 0x1cd20cec3330e69 0xe439a41a1866e 0x6a60d487348073) (w 0x1cd2046c08d0e69 0x9cc39a41af8a4a 0x77e4f4873483b3 0x73a0f2c0471515))) (q (q (w 0xe400241cf83ba 0x29b20d4c1a903bb 0x120e7c205039e 0x62c16b81e7808a) (w 0x7ae2c9827a8317 0x9ec0cfc19f0259 0x33606681cf03d6 0x1d640d4c04d0351)) (q (w 0xb5a066c0cd03d7 0x1455c80451356 0xe60268038808b 0x5c401c81f90eb1) (w 0x56438287c50dde 0xe60e78045008e 0x1bd2026c2470ea5 0x1f1400cc04d0032))))) (q (q (q (q (w 0xe406681cf008e 0x73c00c8038808f 0x79c3e24019819a 0x660f580470032) (w 0xe638781590089 0x11606183cb0009 0x6402987c505aa 0x1d6402686f88033)) (q (w 0xa2c0d282d4808f 0x1eac2a387f50822 0x336060818a809b 0x13402341599352) (w 0x73c3d5802b0352 0x11c0e7404d8032 0x111c38740478352 0xcfa0f3c1cf0317))) (q (q (w 0x117436f85910cb6 0x5c438787e7120e 0x79e0f38555039e 0x2020f5c0011561) (w 0x35c034898500c6 0xd7c1ea82e907ae 0x18e3fa83c30b12 0x1d6437c81e703d5)) (q (w 0x2ae410780630352 0x14c16a80c30fea 0xde400c804d008e 0x6408086f88033) (w 0x79420d401982b2 0x6405d842b0f8a 0x1d7a00cc1cb031a 0x66029801902ae)))) (q (q (q (w 0x202023c02b0e45 0x54a026c3c3034a 0x282a031c2fd152e 0xb403140818152) (w 0x4c3c9406386d6 0x2a4159865305f2 0x19dc24986c28027 0x20ec2dc8443087a)) (q (w 0x1b640838991141a 0xacc31687870caa 0x35e3c980c38aaa 0x24fa080c16102a1) (w 0x174c1a982430aba 0x28c06789cb0fee 0x10c0e98a470cea 0x230c54988bf01ce))) (q (q (w 0x191445986990db2 0xa0431686350f0e 0x9d40b88033135a 0x5d2073c7b7118e) (w 0x7b2083cac71602 0xb6c08341518376 0x28c083c2f90f5a 0x5c4463862f0ca6)) (q (w 0x3ae07583d88147 0x41e17c82c1020d 0x37c365822110c1 0xb2a06fc141027a) (w 0x26209ec1bf0a06 0xe241c780c9006e 0x6416982d5075e 0x832011c5470046)))))) (q (q (q (q (q (w 0x1654138403794ce 0x26444c981688283 0x54e3c981c10362 0x1d620acc23705f9) (w 0x33438741618446 0x306060870e819b 0x6aa0b4c16b12e9 0x1206ec20f01ba)) (q (w 0x263c096418d8092 0x124387412d83c2 0xbe017870e834b 0x111c20d80b70e1d) (w 0xc5445a41a98876 0x22c04280d90252 0x1fa41e4804b00d2 0x61452680fb003e))) (q (q (w 0x6a40c5801f816e 0x7c20d404b8876 0xb74369401f816e 0x12c40989290eca) (w 0x1df43b783b508ca 0x2162b082610056 0x8c06c8b3f0f89 0x2ec1c780fb01ea)) (q (w 0x6e2011c13511be 0x45429485af0486 0x1afc4e180ad014a 0x19143ec86371226) (w 0x193403f85b90b6a 0x24a409286d30dbe 0x36c16f847b026e 0x1fe16c854f0002)))) (q (q (q (w 0x1c3c3ac818501ed 0x1eb409e89051076 0x3cc232807f0d26 0x1fa41c680230e86) (w 0x984015804b0efa 0x125c59587650ac2 0x34407c4023808e 0x7c22b839107b2)) (q (w 0x93411b870f030a 0x12c0e182b10fae 0xa0c3a1401f808e 0xd1c3ac801f803e) (w 0xac3be80230ea6 0x8e197856104c2 0x7e3be802b003d 0x5b400f819d0ea5))) (q (q (w 0xac3be82830e86 0x4d42468047099a 0x1b4c3788742803f 0x1d6415089290032) (w 0x8c09a848d003e 0x21402380b9065e 0x153c06d802b0096 0x1eac2b082610efa)) (q (w 0x457587aa803f 0x7e215877d003e 0x7c3be80010525 0x8e000875e803f) (w 0x1b42025c1190f79 0x1fe02583850a76 0x21624784fd0939 0xb9c17482130291))))) (q (q (q (q (w 0x29626787648117 0x286a056c6f30e1d 0x290205cc3e307b6 0x4c438740d98f9e) (w 0x68c10f825a81eb 0x124411e82bf1332 0xcac1bf40f7837e 0x1b6432a8a85141a)) (q (w 0x1d7207cc2230f0e 0x284400f41158152 0x4960ca83008233 0x3ba098c0d109ed) (w 0x85c432413786d6 0x85443487588293 0x1c3a02ac70f00aa 0xb4387416d861e))) (q (q (w 0xb9c02d82e88317 0x2c0452380d880b7 0x106020808c81b3 0x6ba046c0ff0009) (w 0x4557419588aa 0xf64050820b033b 0x19a084c109032a 0x43c0548009088a)) (q (w 0xa5431a87870caa 0x13940b187b3053a 0x1df400680a902d6 0x43be81410002) (w 0x1d6438786f90142 0x15c2004c1090336 0xf6403d8455033a 0x632004c0db0012)))) (q (q (q (w 0x1df2033c70f017e 0x42600080a1840a 0x43be80df0019 0x1edc46385eb02e2) (w 0x1b2a06fc0810ca6 0x291c2e080c70216 0x1b7c31a81fd0bf2 0xe0409283530bae)) (q (w 0x1edc4d6829501be 0x204329863b118e 0x5c4000877d001a 0x25d43ac80670217) (w 0x5c4000877d001a 0x30c3d94067813e 0x43be800d00ce 0x4d43b24067813e))) (q (q (w 0x3431a88b3117e 0x43e000877d02e2 0xb340d683e501e5 0x4240338163821e) (w 0x3410c82c3013e 0x58a033c0010efa 0x1df400682190586 0x26b405a41638002)) (q (w 0x1b6419c8a85018e 0x24043b787a10caa 0x1c020862d0f0e 0x1d4c002879103fa) (w 0x42c38780630092 0x86406d837902c6 0x1df4006897500ce 0x1e3ac81710002))))))) (q (q (q (q (q (q (w 0x2a14031c9d701b1 0x400380a0816b 0x31e3d68b14800f 0x1fc329853b09fe) (w 0x3414b87270096 0x1fe0b880010efa 0x1de03b83f701d5 0xcbc3db86ad02e5)) (q (w 0x1dc27c810505f6 0x2240488027035a 0x4bc5448847032e 0xde4002805f01fe) (w 0x524024817101b6 0x1d64054870f005a 0x19c03f80010efa 0x9e00380ab0212))) (q (q (w 0x1b7c3a980f303c5 0xb0c27c815b0ad6 0x43be800d0432 0x194c3d6888280ef) (w 0x6b4463893d00ff 0x1dc03e8083051e 0x34409b800500be 0x43be802d0092)) (q (w 0x115c1ec843b02e2 0x1c9c03f804a80bf 0x5c4013843b00be 0x1c054870f0212) (w 0x43be800d0eb2 0x196c31b8152800f 0x43be800d0dbe 0x1d9407385b4804f)))) (q (q (q (w 0x26b44c98991084e 0x106c000877d001a 0x1c013883b0876 0x4c3d9407780ce) (w 0x1944329864505f2 0x1554000877d001a 0x20ec2218785148e 0x1c03b8013804e)) (q (w 0x1fe0da841a80ef 0x1dc033870f047e 0x5f421d807e8107 0x1dc00380670152) (w 0x20ac1cf40078106 0xeb41e3839d094a 0x1edc009875880cf 0x43be832f06d6))) (q (q (w 0x12009c77b0212 0x1de02480eb0756 0x1df400681550edd 0x1dec003839b0002) (w 0x3e43b7407f8212 0x4c03f80770eb2 0x1c000877d001a 0x36c0c981710ef6)) (q (w 0x18a03fc10906f2 0x194c3c384fb0db2 0x1d4c08389fb0162 0x4240e180070736) (w 0x43be800d0ef6 0x1c403f876f00c7 0x4241bc80db032e 0x1fe3bd80070752))))) (q (q (q (q (w 0x56c02680bd0321 0xbe43d68020809b 0x1c9c02586530a76 0xecc033804d0043) (w 0x5c40068219000a 0xeb4000877d0212 0x1ac3bd8007074e 0x36c0cb8087011e)) (q (w 0x13603f810906f2 0x4c03b80f90eb1 0x1343b7815500c6 0x1df4006819700e2) (w 0x1dec003839b0002 0xde406d819302e2 0x38c03140138212 0x3e40518759053a))) (q (q (w 0x1df400681c302aa 0x1dec003839b0002 0xde406d819302e2 0x13600980690212) (w 0x18e01680d105fd 0x194c055853b018d 0x3439389750096 0x4241d484e502e2)) (q (w 0x1343b780010efa 0x1e12033c77b000e 0x9c523883b1666 0x139403380630eb2) (w 0x51c026876f0752 0xde40c980130296 0x1dec084800701b6 0x291c24b85088027)))) (q (q (q (w 0x9c41d84430f0a 0x32013c1090ef6 0x1dec000877d01f2 0x9a026c10902e2) (w 0x1c026876f059e 0x17c04640078ef6 0x1c3ac802d0092 0x1e00981090ef6)) (q (w 0x43be80210019 0x4e08481710ef6 0xa54092810b021d 0x194c0be88c7135a) (w 0x2a4040844701be 0x42400980070e1e 0x43be800d0ef6 0x1c3c0548168800f))) (q (q (w 0x1df400680070012 0x11643e840138002 0x1c2c980070026 0x1dba010c0010efa) (w 0x11642c9886902c2 0x2d3c32982f90026 0x1df40038009001a 0x4e01081710002)) (q (w 0x21342648b2700a9 0xa5c0dd876f036a 0x13e42ca800d0012 0x1df400380130282) (w 0x5fc4b540098002 0x1c00981410012 0x1be4003c0010efa 0x1df42c987ab0013)))))) (q (q (q (q (q (w 0x4a2006c007004a 0xdc3be401380ba 0x860048007004a 0x6c28484e90971) (w 0x6e2b385650886 0x9e1c187e90011 0xa7a016c1f30125 0x7040d880af0cfe)) (q (w 0x35c0be86d302ce 0xec400385551076 0x219c1e188a2806f 0x1260ec836b0332) (w 0x354597801300dd 0x140e688b501ba 0x6a404f80950e1e 0x6b43d9843b088e))) (q (q (w 0x1d6406b80c3006e 0x204c3b2842b0092 0xac023877b004e 0x943be8021001a) (w 0xb2009c009000e 0x4c0dd818701ae 0x204c3b280a50762 0x2400380250efa)) (q (w 0x11c006877b0042 0x1b640804013804e 0x12c3c383390caa 0xac40a2891d103a) (w 0x2dc020818c805b 0x1c9405240378056 0x11742c885210972 0x154428483df0466)))) (q (q (q (w 0x15ac2b384f90a72 0x1a7435986df148e 0xcbc19c833b0702 0x1c3c0b5844700e6) (w 0x1df424b8379006e 0x9c0048007004a 0x1dec0098753005a 0x84006802b008e)) (q (w 0x1b7c052801a804b 0x86c21e81b30d66 0x5741988a91035a 0xb401287590aaa) (w 0x1dec01380130ea6 0x8424b802b008e 0x74400f400d801a 0x6e01581e88027))) (q (q (w 0x1df200fc4430171 0xd843be402186d6 0x9e1ad877c804b 0x1df2016c3710ef9) (w 0xd943be403786c6 0x1261b7877c8083 0x1df2025c36d0ef9 0x162c3be404d8b1a)) (q (w 0x176091870e80ab 0x1c3a02fc10d0e1d 0x184387406388ae 0x19e18d870e80c3) (w 0x1c3a034c3230e1d 0x614387406b8612 0x1ce0c1870e80e3 0x1c3a03bc1890e1d))))) (q (q (q (q (w 0x2cc387407f817e 0x21e0bd870e8107 0x1c3a044c1790e1d 0x44c02c408d8252) (w 0x19603282d080b3 0xf601e808301f5 0xc0a041c9350ae9 0x1fc002408f910e)) (q (w 0x24e4968ac28123 0x174204ac0690105 0x1ba018c0310532 0xbea01bc041006e) (w 0xcbc02640a3842e 0x62c02f82fc8157 0x12e02580a280bf 0x322024c04900bd))) (q (q (w 0x3ec04c8b1f005a 0xb4045403d807a 0x23a016c07300de 0x1b7c313825b0472) (w 0x134020825480bf 0x167c3c4404d80aa 0x1dc081811e80ab 0x16a045c127010e)) (q (w 0x18407a405b804a 0x1fc0ee406180c6 0xe54020810280c7 0x2a7401780710732) (w 0x1fe025806e8083 0x12a045c02f0115 0x1cc044806f0316 0x1ce59580468097)))) (q (q (q (w 0x1d0a044c1110119 0xe43a140098012 0x62c024807e8073 0x1fe00c87428093) (w 0x1be2046c0ab06f5 0x238c3a9408f8232 0x2c8c278809c8133 0x283405a409d8ae6)) (q (w 0x27ec3c386550db2 0x122051c7430ea6 0x1260d2804b00da 0x3c02b811d0fed) (w 0x89c5068997052a 0x17042df8655044a 0x18cc3c388890b9e 0x28a42b386770c6a))) (q (q (w 0x140427d8017148e 0x5ac22381c304ce 0xad415b8092801f 0x1a643dc8a77002a) (w 0x1b7433f86370d46 0x3c36986df0db2 0x99c27d8049088e 0xb9c26481f3002e)) (q (w 0x840e1842b0a92 0x962007c76f0142 0x1b640998a0d1322 0x110c21e86450caa) (w 0x88c0c7862d0f0e 0x3c3ac82b30aaa 0x2843b787430386 0x5603083d8801f)))))))) (q (q (q (q (q (q (w 0x1dbc051800f0011 0x237a004c75f0142 0xa5c28182bd02da 0x1d644558752801f) (w 0x6414b8503001e 0x243af80a10ede 0x17c42f400f8df2 0xa5c010816d088e)) (q (w 0x2b2c12040218a06 0x10a401e4049925a 0x1d9421d8048807b 0x9dc25180110112) (w 0x1a8c34c803d1656 0xb4027867f0c4e 0x1b4c36f86d90dba 0x15543c289a51622))) (q (q (w 0x140c010875900b2 0x2843b78019052e 0x6b43af82d30196 0x2400780bb05aa) (w 0x26023877b0df2 0xe82007c0070071 0x9740db86610022 0x110c31186a102ea)) (q (w 0x55429c87ed0ca6 0xa5c0df85030e4e 0x5c43b7800f049e 0x3e004875f0142) (w 0xaf2008c00700fd 0x3c00882970a06 0x24050876f0ebe 0x1be2004c0470ef6)))) (q (q (q (w 0x278a007c0090026 0x1dbc1dd8765019e 0x195404e808c8023 0x22943ac86170622) (w 0x2840b880110f4a 0x2abc0cf81bf052e 0x463b780070e86 0x1d944f1898700e9)) (q (w 0x443a98547084e 0x6fc14b80a102e2 0x1c3a18aaf033e 0x3c004875f0ede) (w 0x252003c02b008e 0x5c3bd4009931e 0x4608c8006801f 0x4e013806b07a5))) (q (q (w 0x8642a281a70a8d 0x1dc01b4017808e 0x19c010c3930732 0xdc0438394804f) (w 0x1c54e8016805b 0x260048006802f 0x2a743b78177001d 0x5c3a180470012)) (q (w 0xeec3b24009800e 0x28401bc6f902a2 0x1d0c0048047002e 0x260088007153a) (w 0x263c18e809d0099 0x2400380a10ef6 0xa3c2ee87528073 0x9e033802700b6))))) (q (q (q (q (w 0x266456183b90891 0x1dfc35184a3136e 0x15ac34086930db2 0x111c0b2813d1556) (w 0x13243b28033004e 0x140c54e85450776 0x28400886f90072 0x6fc0048017000e)) (q (w 0x1a004c76f008e 0x5e3bd8009025a 0x40a008c0110df1 0xbc010803b005a) (w 0x860048007153a 0x1d62013c05d05fd 0x4ac3a9402d82b2 0x28401080470386))) (q (q (w 0x241a01cc0110ede 0x70c16687870db2 0xb405080170ede 0x46c07e8039004a) (w 0x70c16686350b82 0x1dbc0038009008e 0x5c050844702ca 0x1d0c00880210152)) (q (w 0x55a003c0090032 0x2aa4041400980a6 0x1d7c008c77b00d2 0x2caa00bc0070002) (w 0x3c010c4c91066 0x11c00b876f0ac2 0xdc536400f8e86 0x45431987951002)))) (q (q (q (w 0x2aa411d81190df2 0x1c000875f008e 0x5e007876f0e86 0xa42016c1190ebd) (w 0x5c01686f90286 0x1d7c3a181c9001e 0x3e003876f0002 0x5e00380010059)) (q (w 0x29c2d581c50ba5 0x3dc0a78265038e 0x1f64322844702ca 0x1b6435186030da6) (w 0x189c28181bf00a2 0x1dbc003883d0dbe 0x4056875e805b 0x1e201bc00f000e))) (q (q (w 0x181c45980510052 0x26431d86410c46 0x11c16c82b9068e 0x1f7c03280448053) (w 0x13e400180290ea6 0xac3bd831d00aa 0x1c000875f001e 0x5943b78047037e)) (q (w 0xa600b86f9006e 0x3b4541809b1585 0x2144cc84a30236 0x1d94039809f0066) (w 0xb4c30186a30d32 0x1b6436e8135060a 0x241415087590dbe 0x140c2a78447005a)))))) (q (q (q (q (q (w 0x6fc01b81650052 0x1d7c00b86f9008e 0x3c003876f0002 0x1c000828c801f) (w 0x81a007c00f0003 0x5e49a800f005e 0x9e41648b0f03e9 0x1bb431b85c50c86)) (q (w 0x1dbc00580cf1386 0x148400080070a9e 0x52005c00f0262 0x9c03e4015801e) (w 0x40c1ac806f042e 0x9e017808700ee 0x9c031800b0029 0x1d4c09d87590006))) (q (q (w 0xbc1bc876f0386 0x4003808f001e 0x2c06687428017 0x11c3bd800f005e) (w 0x423280068017 0x70c18b87b88053 0x19c459e86e10057 0x1c2a7876f09f6)) (q (w 0xb60008443087a 0xb2010c021008d 0x23c01082670052 0x3c00487430386) (w 0x242010c76f008e 0x9c56980150422 0x3c017835501de 0x3c01783790006)))) (q (q (q (w 0x1d0c0e1818f0eb2 0x1dbc005800f0012 0x1a001c021008e 0x19c4015862d0de2) (w 0x9c1c840158ede 0x543ac813f06aa 0x23c01784f909f6 0x1dbc0238003091a)) (q (w 0x4221843d0876 0x3c00580090e86 0x70c00184cd04ce 0x11c00780090e86) (w 0xbc1e940158ede 0x1d6410c800f06aa 0x543a181c3031e 0x1dbc02380030012))) (q (q (w 0x5c3bd800b001e 0x2e04b85b08007 0xe00380030045 0x3a200ac59f03bd) (w 0x8c007807b08aa 0x167c0d083d9000e 0x40a1877a802f 0x1d0c02381c30006)) (q (w 0x3c00380230012 0x8c08c86f90ede 0x1c0118017000e 0xe24b8001801e) (w 0x2003c8270001 0x137c000400f83b6 0x7600e8000802f 0x2010c40f0001))))) (q (q (w 0x4e400040238706 0xe00181d4804f 0x2014c14d0001 0x3c4000402b81a6) (w 0x60068000805b 0x3601180270a91 0x1d7c000c0010e85 0x11c0a88742804f)) (q (w 0x24743a9402f8eca 0x13c40104037808e 0xda42a4834d04c6 0x3401380230a8a) (w 0xac01f8004801b 0x45c213801d002e 0xb 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1474625),(1,477431043625361412),(2,13490126951),(3,1482905),(4,12953493548),(5,1918614521447830429700),(6,102),(7,1482917),(8,106111194103836),(9,58337570702940524293971996),(10,16980123692),(12,1482796),(13,109963377836135),(15,4612235510914549915717),(18,106115691372670),(19,1573044),(20,201),(22,1153060608465707189),(23,7379508330746081419289),(24,129660873150806793201623057),(26,17181450409),(27,169337004924973),(32,869278849178107932),(33,1261042532360593416),(35,40),(45,1153027620096893054),(51,106115557138460),(56,106113677860892),(64,15385147560757058314265),(69,1153027619760209948),(71,1581080),(74,140754468479004),(82,109958210052137),(86,12953493532),(96,12147925020),(114,15237474508084322050083),(140,1581209),(144,1860056472005386313),(150,139101173956652),(162,92363339210797),(168,29319144589005041095122969),(192,15054254600733059719213),(231,96),(233,12987070831176427577376),(235,49183545469670823786534280604147580932),(251,31435871586986662495100969),(328,1581152),(732,224853215133712),(735,3481897),(758,3449113),(779,3449129),(806,19345137664825822487494672),(915,11806353092075116109849),(959,1585320401255530525),(963,3449141),(969,169328750534692),(976,3383607),(994,12148048025),(997,3449175),(1001,1585336894333091872),(1019,3911115109377417396240),(1037,4685968447862754517065),(1053,208915598639163),(1055,12148088980),(1078,1720444884831969342),(1104,31132533327438582426968072),(1116,89464347790447414392070149),(1117,1842001386934575125),(1121,84628386370166254490329113),(1128,31434469602905265302405128),(1134,1153027619291398207),(1136,1955517018993661739016),(1149,2398292919958219440136),(1170,11437445230550093045801),(1233,10920940892388331905032),(1272,227056063946774),(1336,188023401332809),(1356,84628386370172851560062996),(1358,17248559230),(1363,17248559228),(1424,99135754568056224639950865),(1459,12101532543344460726280)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2465584 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x3200bca9d0a89 0x7608c8005800a 0x11c37c88c30ec9 0x6040fd85b88043) (w 0x57c2df86d9044e 0x2384319878702de 0x8e00681bb059a 0x602015c01d0ec9)) (q (w 0x32011c0231176 0x7400d40138026 0x4840064039801a 0x1fdc21e883a8077) (w 0x1b9c43680430c9a 0x2d9c00f8a710f96 0x17a433186d31642 0x153c29385230076))) (q (q (w 0xcc16c877b1036 0x341d88465008e 0x11c37c8765014a 0x3400e803906f2) (w 0x25200ac015003f 0x1be400f802f0b3e 0x561488015003a 0x52008c3790021)) (q (w 0x22c00d40158232 0x7400a8a9d0082 0x1c446e401b801a 0xcc3d086f9124a) (w 0x7dc450862d051e 0x2a743b28753006e 0x7402380a5002a 0x8a00fc00d0e86)))) (q (q (q (w 0x18b43c380e50db2 0x15540dd80330f26 0x4c3ac808f001a 0xd43a1801b003e) (w 0x443b28015153a 0x3400e8047014a 0x2042f540118522 0x4400e80210df2)) (q (w 0x1be2009c1190e86 0xac3bd812d02a2 0x5400980110e86 0x461488119008e) (w 0x4400780390f8a 0x1f4c01d8690801f 0x2b422386f902ca 0x2a9c009c0110056))) (q (q (w 0x1514016877a802b 0x1c0088013002a 0x13fc00140138022 0x74c3bf856b014e) (w 0x1a4436980e116ce 0xcc4f885e90cc6 0x31400486f902ca 0x5c264802505d2)) (q (w 0x16c0338447008e 0x440078013153a 0xb43bd800d0056 0x4c0088a9d002e) (w 0x1d7c001c2910232 0x64000c0010013 0x185c01881d6801f 0x234432a8659037a))))) (q (q (w 0xa5c0b8872711f6 0x340198009001e 0x23ec4d1800a8023 0xb0c3b280331532) (w 0x22e40b885ed0002 0x2439386550c2e 0x2940078145001e 0xa4004883f008e)) (q (w 0x600680010182 0x1405280110ec9 0x1be400680470002 0x1c0134001839e) (w 0x30002 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h28 h30 h44 h56 h58 h59 h64 h73 h92 h105 h107 h109 h120 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u43 := (R (R (R Z4143 u56 56) u107 107) u120 120)
  have u124 := (R (R (R Z4162 u56 56) u60 60) u120 120)
  have u106 := (R (R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107) u109 109)
  have u42 := (R u106 Z2117 106)
  have good : Claims4 f s2465584 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z935,(R (R Z2034 u39 39) u56 56),Z3456⟩,⟨(R u7 Z344 7),(R u71 Z1163 71),(R (R Z2461 u44 44) u64 64),Z3718⟩,⟨Z602,(R (R Z1498 u89 89) u125 125),Z2770,Z3961⟩,⟨Z791,(R (R Z1630 u30 30) u64 64),(R (R Z3233 u59 59) u64 64),Z791⟩⟩,⟨⟨(R u65 Z68 65),Z982,(R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59),Z3525⟩,⟨Z441,Z1209,(R Z2566 u58 58),Z3776⟩,⟨Z679,Z1541,Z2806,Z3994⟩,⟨(R u1 Z823 1),(R (R Z1734 u33 33) u42 42),Z3306,(R u1 Z823 1)⟩⟩,⟨⟨Z184,Z1032,Z2339,Z3578⟩,⟨(R u106 Z485 106),(R u57 Z1254 57),(R (R Z2641 u113 113) u123 123),Z3830⟩,⟨(R u7 Z722 7),Z1563,(R u124 Z3095 124),Z4029⟩,⟨Z878,(R Z1840 u44 44),Z3337,Z878⟩⟩,⟨⟨Z293,Z1106,Z2385,Z3635⟩,⟨(R Z568 u44 44),(R (R Z1366 u28 28) u59 59),(R u124 Z2693 124),Z3880⟩,⟨Z768,Z1586,Z3158,Z4107⟩,⟨Z904,(R u37 Z1909 37),Z3410,Z904⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z945,(R (R Z2060 u103 103) u120 120),Z3469⟩,⟨(R u71 Z365 71),(R u71 Z1172 71),Z2484,Z3724⟩,⟨(R Z621 u5 5),Z1529,(R Z2776 u56 56),Z3973⟩,⟨Z798,Z1636,Z3246,Z798⟩⟩,⟨⟨Z155,(R Z995 u28 28),(R u106 Z2264 106),Z3545⟩,⟨Z452,Z1220,(R (R Z2588 u113 113) u122 122),Z3784⟩,⟨Z700,Z1545,(R (R Z2829 u39 39) u56 56),Z3999⟩,⟨(R u65 Z849 65),(R u106 Z1755 106),Z3318,(R u65 Z849 65)⟩⟩,⟨⟨(R Z189 u67 67),Z1050,Z2349,Z3596⟩,⟨(R u43 Z497 43),(R (R Z1312 u28 28) u58 58),Z2647,Z3841⟩,⟨(R u71 Z736 71),Z1568,(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124),Z4034⟩,⟨Z882,Z1860,Z3351,Z882⟩⟩,⟨⟨(R u71 Z320 71),Z1123,Z2392,Z3658⟩,⟨(R (R Z572 u28 28) u44 44),(R (R (R Z1390 u89 89) u92 92) u123 123),(R u37 Z2706 37),Z3884⟩,⟨Z773,Z1591,(R (R Z3183 u30 30) u58 58),Z4148⟩,⟨Z908,(R u101 Z1932 101),Z3432,Z908⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z958,(R u106 (R u105 Z2147 105) 106),Z3505⟩,⟨(R u71 Z369 71),Z1183,(R u57 Z2497 57),Z3758⟩,⟨(R (R (R Z651 u69 69) u73 73) u109 109),Z1533,Z2796,Z3980⟩,⟨Z802,(R Z1653 u92 92),(R (R Z3263 u123 123) u125 125),Z802⟩⟩,⟨⟨Z160,Z1012,(R u124 Z2269 124),Z3566⟩,⟨(R Z465 u42 42),(R u57 Z1239 57),Z2594,Z3791⟩,⟨Z704,Z1554,(R (R Z2853 u103 103) u120 120),Z4011⟩,⟨Z866,(R u43 Z1773 43),Z3323,Z866⟩⟩,⟨⟨Z261,Z1058,(R u106 Z2368 106),Z3614⟩,⟨(R u43 Z509 43),(R (R (R Z1336 u89 89) u92 92) u122 122),Z2663,Z3868⟩,⟨(R u71 Z746 71),Z1574,(R u57 Z3110 57),Z4045⟩,⟨Z891,Z1869,Z3382,Z891⟩⟩,⟨⟨Z334,Z1128,(R (R (R Z2434 u103 103) u107 107) u109 109),Z3665⟩,⟨(R Z593 u92 92),(R Z1469 u30 30),(R u101 Z2729 101),Z3940⟩,⟨Z777,Z1597,(R (R Z3205 u122 122) u125 125),Z4156⟩,⟨Z914,(R u101 Z1939 101),Z3437,Z914⟩⟩⟩,⟨⟨⟨Z61,Z970,(R u106 Z2158 106),Z3512⟩,⟨(R u1 Z392 1),Z1194,Z2560,Z3762⟩,⟨Z665,Z1537,(R Z2800 u120 120),Z3984⟩,⟨Z810,(R Z1658 u92 92),(R u124 Z3296 124),Z810⟩⟩,⟨⟨Z179,Z1023,(R Z2299 u41 41),Z3572⟩,⟨(R u106 Z481 106),(R u57 Z1248 57),(R Z2616 u59 59),Z3820⟩,⟨(R u7 Z714 7),Z1558,(R u57 Z2923 57),Z4018⟩,⟨Z873,Z1819,Z3328,Z873⟩⟩,⟨⟨(R Z272 u5 5),Z1089,(R u106 Z2374 106),Z3618⟩,⟨(R (R (R Z545 u67 67) u73 73) u107 107),Z1341,(R u124 Z2682 124),Z3876⟩,⟨Z761,Z1582,(R u57 Z3117 57),(R (R Z4061 u56 56) u120 120)⟩,⟨Z897,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u109 109),Z3388,Z897⟩⟩,⟨⟨(R u7 Z340 7),(R u7 Z1145 7),(R Z2457 u44 44),Z3689⟩,⟨(R Z597 u92 92),Z1487,Z2753,(R (R Z3956 u56 56) u120 120)⟩,⟨Z785,Z1606,(R (R Z3209 u122 122) u125 125),Z4161⟩,⟨Z922,Z2011,Z3446,Z922⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z938 u3 3),(R (R Z2035 u39 39) u56 56),Z3458⟩,⟨Z360,(R u71 Z1167 71),Z2468,Z3719⟩,⟨Z605,(R (R Z1499 u89 89) u125 125),Z2771,Z3962⟩,⟨Z795,(R (R Z1631 u28 28) u64 64),(R (R Z3234 u59 59) u64 64),Z795⟩⟩,⟨⟨(R u65 Z69 65),(R Z991 u28 28),(R (R (R u43 Z2195 43) u44 44) u59 59),Z3528⟩,⟨Z443,Z1210,(R Z2567 u58 58),Z3778⟩,⟨Z680,Z1542,Z2817,(R (R Z3995 u56 56) u120 120)⟩,⟨Z833,(R (R Z1737 u33 33) u42 42),(R u124 Z3309 124),Z833⟩⟩,⟨⟨Z185,Z1041,Z2343,Z3579⟩,⟨(R u106 Z486 106),Z1288,(R (R Z2642 u113 113) u123 123),Z3833⟩,⟨(R u7 Z723 7),Z1564,(R u124 (R (R Z3099 u122 122) u123 123) 124),(R (R Z4030 u56 56) u120 120)⟩,⟨Z879,(R Z1842 u44 44),Z3338,Z879⟩⟩,⟨⟨(R Z295 u69 69),Z1109,Z2386,Z3652⟩,⟨(R (R Z569 u28 28) u44 44),Z1384,(R Z2696 u120 120),Z3881⟩,⟨Z770,Z1588,(R (R Z3179 u58 58) u64 64),Z4109⟩,⟨Z905,(R u37 Z1911 37),Z3412,Z905⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z948,(R (R Z2061 u103 103) u120 120),Z3477⟩,⟨(R u71 Z366 71),(R u71 Z1174 71),Z2487,Z3735⟩,⟨(R Z625 u5 5),Z1530,Z2784,Z3974⟩,⟨Z799,Z1641,(R (R Z3258 u123 123) u125 125),Z799⟩⟩,⟨⟨Z156,(R Z996 u28 28),(R u124 (R u106 Z2265 106) 124),Z3550⟩,⟨Z454,Z1222,(R (R Z2589 u113 113) u122 122),Z3786⟩,⟨Z701,Z1546,(R (R Z2830 u39 39) u56 56),Z4000⟩,⟨(R (R Z859 u89 89) u113 113),(R u106 Z1756 106),Z3319,(R (R Z859 u89 89) u113 113)⟩⟩,⟨⟨(R Z190 u67 67),Z1051,(R Z2351 u42 42),Z3608⟩,⟨Z499,(R (R Z1313 u30 30) u58 58),Z2650,Z3854⟩,⟨(R u71 Z739 71),Z1569,(R u124 (R (R Z3103 u92 92) u123 123) 124),Z4038⟩,⟨Z883,Z1865,Z3372,Z883⟩⟩,⟨⟨(R u71 Z321 71),Z1125,(R u43 Z2394 43),Z3660⟩,⟨Z574,(R (R (R Z1391 u89 89) u92 92) u123 123),(R u37 Z2710 37),Z3885⟩,⟨Z774,Z1592,(R (R (R Z3184 u30 30) u58 58) u64 64),(R (R Z4149 u56 56) u120 120)⟩,⟨Z909,(R u101 Z1934 101),Z3433,Z909⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z961,(R u106 (R u105 Z2148 105) 106),Z3508⟩,⟨(R u71 Z370 71),Z1184,(R u57 Z2499 57),Z3759⟩,⟨Z652,Z1534,Z2797,Z3981⟩,⟨Z807,(R Z1654 u92 92),(R u124 Z3291 124),Z807⟩⟩,⟨⟨Z161,(R Z1017 u92 92),(R u37 Z2278 37),Z3568⟩,⟨Z477,(R u57 Z1242 57),Z2601,Z3792⟩,⟨(R u7 Z707 7),Z1555,(R (R Z2855 u103 103) u120 120),Z4012⟩,⟨Z868,(R (R (R (R Z1813 u67 67) u97 97) u103 103) u107 107),Z3324,Z868⟩⟩,⟨⟨Z264,Z1060,Z2371,Z3615⟩,⟨(R u43 Z512 43),(R (R (R Z1337 u89 89) u92 92) u122 122),(R u124 Z2675 124),Z3873⟩,⟨(R u71 Z748 71),Z1579,(R u57 Z3111 57),(R (R Z4046 u56 56) u120 120)⟩,⟨Z892,Z1870,Z3384,Z892⟩⟩,⟨⟨(R u7 Z335 7),(R u7 Z1135 7),Z2435,Z3666⟩,⟨Z594,(R Z1470 u30 30),(R u101 Z2736 101),Z3942⟩,⟨Z778,Z1598,(R (R Z3206 u122 122) u125 125),Z4157⟩,⟨Z917,(R u101 Z1940 101),Z3439,Z917⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z971,(R (R u106 Z2169 106) u122 122),Z3515⟩,⟨(R u1 Z398 1),Z1196,(R Z2562 u58 58),Z3763⟩,⟨(R Z675 u30 30),Z1538,(R Z2801 u120 120),Z3987⟩,⟨Z811,Z1712,(R u124 Z3297 124),Z811⟩⟩,⟨⟨Z181,Z1025,Z2329,Z3574⟩,⟨(R u106 Z482 106),(R u57 Z1250 57),(R Z2618 u59 59),Z3823⟩,⟨(R u7 Z716 7),Z1559,(R u57 Z2925 57),Z4022⟩,⟨Z875,Z1825,Z3331,Z875⟩⟩,⟨⟨Z284,(R Z1098 u30 30),Z2375,Z3619⟩,⟨Z546,(R (R Z1363 u28 28) u59 59),(R u124 Z2687 124),Z3877⟩,⟨Z762,Z1583,(R u57 Z3118 57),Z4072⟩,⟨Z899,(R u37 Z1906 37),Z3390,Z899⟩⟩,⟨⟨(R u7 Z341 7),(R u7 Z1148 7),(R (R Z2458 u44 44) u64 64),Z3690⟩,⟨(R Z598 u92 92),(R (R Z1495 u89 89) u125 125),Z2758,Z3958⟩,⟨Z787,(R (R Z1627 u28 28) u30 30),Z3211,(R (R Z4163 u56 56) u120 120)⟩,⟨Z924,Z2022,Z3449,Z924⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),(R Z943 u3 3),Z2055,Z3463⟩,⟨(R u71 Z361 71),(R u71 Z1169 71),Z2475,Z3721⟩,⟨Z609,Z1527,Z2772,Z3963⟩,⟨Z796,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z3236 u59 59) u64 64),Z796⟩⟩,⟨⟨(R u65 Z71 65),(R Z992 u28 28),(R u124 (R u106 Z2261 106) 124),Z3531⟩,⟨Z446,Z1213,Z2579,Z3780⟩,⟨Z682,Z1543,Z2821,Z3997⟩,⟨(R u65 Z840 65),(R u106 Z1749 106),(R Z3314 u120 120),(R u65 Z840 65)⟩⟩,⟨⟨Z187,(R Z1046 u5 5),Z2344,Z3589⟩,⟨Z493,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z2644 u113 113) u123 123),Z3835⟩,⟨Z728,Z1565,(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124),Z4032⟩,⟨Z880,(R Z1843 u44 44),Z3339,Z880⟩⟩,⟨⟨(R Z296 u69 69),Z1112,(R u43 Z2388 43),Z3654⟩,⟨(R (R Z570 u28 28) u44 44),(R (R Z1388 u89 89) u92 92),Z2700,Z3882⟩,⟨Z771,Z1589,(R (R (R Z3180 u30 30) u58 58) u64 64),(R (R Z4110 u56 56) u120 120)⟩,⟨Z906,(R u37 Z1912 37),Z3415,Z906⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z952,(R u106 (R u105 Z2144 105) 106),Z3488⟩,⟨(R u71 Z367 71),(R u71 Z1175 71),(R u57 Z2490 57),Z3746⟩,⟨Z628,Z1531,Z2786,Z3975⟩,⟨Z800,Z1642,(R (R Z3259 u123 123) u125 125),Z800⟩⟩,⟨⟨Z158,Z1000,(R u124 Z2266 124),Z3563⟩,⟨Z457,Z1225,(R (R Z2591 u113 113) u122 122),Z3787⟩,⟨Z702,Z1550,(R (R Z2831 u39 39) u56 56),Z4005⟩,⟨Z864,(R u106 Z1758 106),Z3321,Z864⟩⟩,⟨⟨(R Z191 u67 67),Z1054,(R Z2354 u42 42),Z3610⟩,⟨(R u43 Z500 43),(R (R (R Z1314 u28 28) u30 30) u58 58),Z2651,Z3861⟩,⟨(R u71 Z742 71),Z1571,(R u124 (R (R Z3104 u92 92) u122 122) 124),Z4043⟩,⟨Z884,Z1866,Z3375,Z884⟩⟩,⟨⟨(R u71 Z330 71),Z1126,(R u43 Z2401 43),Z3661⟩,⟨Z577,(R (R Z1392 u92 92) u123 123),(R u37 Z2716 37),Z3886⟩,⟨Z775,Z1594,Z3198,Z4153⟩,⟨Z910,(R u101 Z1937 101),Z3434,Z910⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z964 u67 67),(R u106 (R u105 Z2150 105) 106),Z3509⟩,⟨Z386,Z1187,(R u57 Z2503 57),Z3760⟩,⟨Z653,Z1535,Z2798,Z3982⟩,⟨Z808,(R Z1655 u92 92),Z3293,Z808⟩⟩,⟨⟨(R Z164 u3 3),Z1019,(R u37 Z2285 37),Z3569⟩,⟨Z478,(R u57 Z1244 57),Z2607,Z3801⟩,⟨(R u7 Z710 7),Z1556,(R (R Z2856 u103 103) u120 120),(R (R Z4013 u56 56) u120 120)⟩,⟨Z869,(R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107),Z3325,Z869⟩⟩,⟨⟨(R Z269 u5 5),(R Z1072 u69 69),(R u106 Z2372 106),Z3616⟩,⟨Z525,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2676,Z3874⟩,⟨(R u71 Z749 71),Z1580,(R u57 Z3112 57),Z4048⟩,⟨Z894,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3385,Z894⟩⟩,⟨⟨(R u7 Z336 7),(R u7 Z1137 7),Z2437,Z3668⟩,⟨(R Z595 u92 92),(R Z1472 u30 30),(R u101 Z2742 101),Z3943⟩,⟨Z779,Z1603,(R (R Z3207 u122 122) u125 125),(R (R Z4158 u56 56) u120 120)⟩,⟨Z919,(R u101 Z1941 101),Z3443,Z919⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z973,(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),Z3519⟩,⟨(R Z410 u41 41),Z1199,(R Z2563 u58 58),Z3764⟩,⟨(R Z676 u30 30),Z1539,(R Z2802 u120 120),Z3992⟩,⟨(R u1 Z814 1),Z1724,(R u124 Z3302 124),(R u1 Z814 1)⟩⟩,⟨⟨Z182,Z1028,Z2332,Z3575⟩,⟨Z483,(R u57 Z1251 57),(R Z2619 u59 59),Z3824⟩,⟨(R u7 Z719 7),Z1560,(R u57 Z2927 57),Z4027⟩,⟨Z876,Z1831,Z3333,Z876⟩⟩,⟨⟨Z287,(R Z1102 u30 30),Z2382,Z3620⟩,⟨Z547,(R (R Z1364 u28 28) u59 59),(R u124 Z2688 124),Z3878⟩,⟨Z764,Z1584,(R u57 Z3123 57),Z4073⟩,⟨Z901,(R u37 Z1907 37),Z3395,Z901⟩⟩,⟨⟨(R u7 Z342 7),(R u7 Z1149 7),(R Z2459 u64 64),Z3696⟩,⟨Z599,(R (R Z1496 u89 89) u125 125),Z2760,Z3959⟩,⟨Z788,(R (R (R Z1628 u28 28) u30 30) u64 64),Z3231,(R (R Z4164 u56 56) u120 120)⟩,⟨Z926,Z2024,Z3451,Z926⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z944,(R (R Z2058 u103 103) u120 120),Z3467⟩,⟨(R u71 Z362 71),(R u71 Z1171 71),Z2483,Z3722⟩,⟨Z615,Z1528,Z2773,Z3968⟩,⟨Z797,Z1634,(R Z3237 u59 59),Z797⟩⟩,⟨⟨Z87,(R Z994 u28 28),(R u124 (R u106 Z2263 106) 124),Z3534⟩,⟨Z451,Z1219,Z2580,Z3783⟩,⟨Z699,Z1544,Z2824,Z3998⟩,⟨(R u65 Z843 65),(R u106 Z1752 106),Z3317,(R u65 Z843 65)⟩⟩,⟨⟨(R Z188 u67 67),(R Z1047 u5 5),Z2345,Z3591⟩,⟨Z496,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z2646 u113 113) u123 123),Z3837⟩,⟨(R u71 Z733 71),Z1566,(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124),Z4033⟩,⟨Z881,Z1850,Z3341,Z881⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1121,(R u43 Z2389 43),Z3656⟩,⟨(R (R Z571 u28 28) u44 44),(R (R (R Z1389 u89 89) u92 92) u123 123),(R u37 Z2703 37),Z3883⟩,⟨Z772,Z1590,(R (R (R Z3181 u30 30) u58 58) u64 64),Z4147⟩,⟨Z907,(R u37 Z1913 37),Z3417,Z907⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z954,(R u106 (R u105 Z2145 105) 106),Z3501⟩,⟨(R u71 Z368 71),Z1182,(R u57 Z2493 57),Z3756⟩,⟨(R (R (R Z647 u69 69) u73 73) u109 109),Z1532,Z2788,(R (R Z3976 u56 56) u120 120)⟩,⟨Z801,Z1648,(R (R Z3260 u123 123) u125 125),Z801⟩⟩,⟨⟨Z159,Z1006,(R u124 Z2268 124),Z3564⟩,⟨(R Z462 u42 42),(R Z1233 u120 120),(R (R Z2592 u113 113) u122 122),Z3789⟩,⟨Z703,Z1553,Z2843,Z4010⟩,⟨Z865,(R Z1761 u97 97),Z3322,Z865⟩⟩,⟨⟨Z247,Z1056,(R u106 Z2367 106),Z3613⟩,⟨(R u43 Z503 43),(R (R Z1335 u89 89) u92 92),Z2657,Z3866⟩,⟨(R u71 Z745 71),Z1572,(R u57 Z3106 57),Z4044⟩,⟨Z887,Z1868,Z3380,Z887⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1127,(R (R (R Z2430 u103 103) u107 107) u109 109),Z3663⟩,⟨Z581,(R (R Z1393 u89 89) u123 123),Z2722,Z3939⟩,⟨Z776,Z1595,Z3200,(R (R Z4154 u56 56) u120 120)⟩,⟨Z913,(R u101 Z1938 101),Z3436,Z913⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z966 u67 67),(R u106 (R u105 Z2152 105) 106),Z3510⟩,⟨(R u1 Z389 1),Z1193,Z2541,Z3761⟩,⟨Z659,Z1536,Z2799,Z3983⟩,⟨Z809,(R Z1657 u92 92),Z3294,Z809⟩⟩,⟨⟨Z178,(R Z1022 u92 92),(R u37 Z2291 37),Z3570⟩,⟨(R u106 Z479 106),(R u57 Z1245 57),(R Z2615 u59 59),Z3816⟩,⟨(R u7 Z713 7),Z1557,(R (R Z2857 u103 103) u120 120),Z4017⟩,⟨Z871,Z1818,Z3327,Z871⟩⟩,⟨⟨(R Z270 u5 5),Z1076,(R u106 Z2373 106),Z3617⟩,⟨(R (R (R Z541 u67 67) u73 73) u107 107),(R (R Z1339 u89 89) u122 122),(R u124 Z2681 124),Z3875⟩,⟨Z758,Z1581,(R u57 Z3116 57),Z4049⟩,⟨Z895,(R u101 Z1892 101),Z3386,Z895⟩⟩,⟨⟨(R u7 Z339 7),(R u7 Z1139 7),(R (R Z2456 u44 44) u64 64),Z3670⟩,⟨(R Z596 u92 92),Z1481,(R (R Z2748 u113 113) u125 125),Z3945⟩,⟨Z780,Z1604,(R Z3208 u125 125),Z4160⟩,⟨Z921,Z1957,Z3445,Z921⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z977,(R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59),Z3524⟩,⟨Z440,(R Z1205 u56 56),(R Z2565 u58 58),Z3775⟩,⟨(R Z678 u30 30),Z1540,(R Z2805 u120 120),Z3993⟩,⟨(R u1 Z817 1),Z1728,(R u124 Z3303 124),(R u1 Z817 1)⟩⟩,⟨⟨Z183,Z1030,Z2333,Z3577⟩,⟨(R u106 Z484 106),(R u57 Z1253 57),(R Z2620 u59 59),Z3825⟩,⟨(R u7 Z720 7),Z1562,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z4028⟩,⟨Z877,Z1837,Z3335,Z877⟩⟩,⟨⟨Z290,Z1105,(R u43 Z2383 43),Z3632⟩,⟨(R Z567 u28 28),(R (R Z1365 u28 28) u59 59),Z2689,Z3879⟩,⟨Z765,Z1585,(R u57 Z3124 57),(R (R Z4075 u56 56) u120 120)⟩,⟨Z902,(R u37 Z1908 37),Z3397,Z902⟩⟩,⟨⟨(R u7 Z343 7),(R u71 Z1161 71),(R (R Z2460 u44 44) u64 64),Z3716⟩,⟨Z600,(R Z1497 u125 125),Z2762,Z3960⟩,⟨Z790,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z3232 u59 59) u64 64),Z790⟩,⟨Z932,Z2029,Z3454,Z932⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
