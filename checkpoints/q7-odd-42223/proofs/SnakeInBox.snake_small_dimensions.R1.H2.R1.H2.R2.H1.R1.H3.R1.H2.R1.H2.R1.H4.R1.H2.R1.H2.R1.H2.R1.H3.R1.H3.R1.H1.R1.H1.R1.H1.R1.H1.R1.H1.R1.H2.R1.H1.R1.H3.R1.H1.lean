import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s1724140 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 12483354682) (lf 286725) (lf 286725)) (lf 55528894275589) (lf 15369576645) (lf 17114718383)) (node (node (lf 385041) (lf 17046683688) (lf 385041) (lf 385041)) (lf 103915460010125) (lf 778319) (lf 3219847)) (node (node (lf 100066162565254) (lf 13422420040) (lf 100066162565254) (lf 100066162565254)) (lf 101167217803412) (lf 123709890863261) (lf 3391789)) (node (lf 12819095703) (lf 69823350956091) (lf 130857454854310) (lf 3244383))) (node (node (node (lf 78582687194285503361908741) (lf 16912449543) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 30239724216359) (lf 44535120437257) (lf 1007715)) (node (node (lf 3288473609) (lf 105565196386356) (lf 3288473609) (lf 3288473609)) (lf 12819243183) (lf 15101206729) (lf 3211529)) (node (node (lf 7969822190145161560200) (lf 17047347326) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115288719541) (lf 105785658228184424664121374) (lf 3424567)) (node (lf 53330676293657) (lf 106115691405495) (lf 15638241481) (lf 3408231))) (node (node (node (lf 1122439) (lf 125354526933016) (lf 1122439) (lf 1122439)) (lf 10920688686960707141640) (lf 745551) (lf 8523833435)) (node (node (lf 1812111379) (lf 123157516910646) (lf 1812111379) (lf 1812111379)) (lf 11215841098488869093392) (lf 188022394503190) (lf 3227927)) (node (lf 10478164982626875768844) (lf 104466222637210) (lf 1013431976714764496) (lf 3547567)) (node (lf 123705863905425) (lf 9371810785588751483038) (lf 68726792478765) (lf 3506547))) (node (node (node (lf 684626317392527492) (lf 126454307012636) (lf 684626317392527492) (lf 684626317392527492)) (lf 129205167038635) (lf 7315628109) (lf 69827243663423)) (node (node (lf 10268876933) (lf 109964048269376) (lf 10268876933) (lf 10268876933)) (lf 3691405331) (lf 6241869851) (lf 3522847)) (node (lf 2214846491) (lf 139101174472885) (lf 13134568224772871192612) (lf 3260747)) (node (lf 93469629776035) (lf 7121298999747529801888) (lf 15906480301) (lf 3441023)))) (node (node (node (node (lf 1106053) (lf 13422362631) (lf 1106053) (lf 1106053)) (lf 125906229436579) (lf 125907840311429) (lf 16040927441)) (node (node (lf 1302673) (lf 105564659515436) (lf 1302673) (lf 1302673)) (lf 8707655931444491223180) (lf 1827023) (lf 3293443)) (node (node (lf 10330573011789929414664) (lf 126457259802696) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 34638307581975) (lf 16980353181) (lf 3359023)) (node (lf 35736342749213) (lf 69823350956079) (lf 130857387475110) (lf 3440993))) (node (node (node (lf 10000375941) (lf 85772107743256) (lf 10000375941) (lf 10000375941)) (lf 56628540203047) (lf 99135754527523827993837576) (lf 15638143161)) (node (node (lf 82209907429036952849055752) (lf 13893009460) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 16040452267) (lf 1810649) (lf 3244301)) (node (node (lf 50029725442067) (lf 139653010145376) (lf 50029725442067) (lf 50029725442067)) (lf 12953526453) (lf 1843297) (lf 3359035)) (node (lf 106113677910173) (lf 106115691372719) (lf 7449976939) (lf 3539303))) (node (node (node (lf 1122313) (lf 10469310492) (lf 1122313) (lf 1122313)) (lf 10920940892388331913224) (lf 12175328519692063703106) (lf 1711436586065690716)) (node (node (lf 29138736029715) (lf 139650191573046) (lf 29138736029715) (lf 29138736029715)) (lf 12953460911) (lf 6510288921) (lf 3473689)) (node (lf 86322065875085) (lf 106115557187765) (lf 1013430876934635680) (lf 3342661)) (node (lf 8264866511433774596240) (lf 35738356162593) (lf 68726792233005) (lf 3187075))) (node (node (node (lf 15944059559941) (lf 12080021544) (lf 15944059559941) (lf 15944059559941)) (lf 1053937981860438178) (lf 14832771277) (lf 1720444884831944766)) (node (node (lf 12147990677) (lf 125357211287616) (lf 12147990677) (lf 12147990677)) (lf 1387137825643986964) (lf 68725987057755) (lf 3178789)) (node (lf 6375596059) (lf 103915996946589) (lf 129757943210148) (lf 3211601)) (node (lf 55528088969251) (lf 869299194036617376) (lf 139104127393965) (lf 10201653272)))) (node (node (node (node (lf 1089541) (lf 1105999) (lf 1089541) (lf 1089541)) (lf 125906229436549) (lf 6912811079) (lf 15906709681)) (node (node (lf 1433735) (lf 13892943916) (lf 1433735) (lf 1433735)) (lf 4228259887) (lf 44535388905489) (lf 3449251)) (node (node (lf 101715631349909) (lf 15034081376) (lf 101715631349909) (lf 101715631349909)) (lf 1396149973036613654) (lf 69825498701915) (lf 3375413)) (node (lf 18143888220177) (lf 69823216705591) (lf 57731273269289) (lf 3539297))) (node (node (node (lf 13221666949) (lf 100065759117336) (lf 13221666949) (lf 13221666949)) (lf 1035923583015338118) (lf 128107132035269) (lf 15571026104)) (node (node (lf 10805715081) (lf 138550545711156) (lf 10805715081) (lf 10805715081)) (lf 1450033) (lf 14832836805) (lf 3244303)) (node (node (lf 102815008792731) (lf 138553901154406) (lf 102815008792731) (lf 102815008792731)) (lf 1531963) (lf 53332689952801) (lf 3277119)) (node (lf 123708011454623) (lf 140200686117023) (lf 7449960491) (lf 3244399))) (node (node (node (lf 22541666230281) (lf 102265050841116) (lf 22541666230281) (lf 22541666230281)) (lf 58827831877675) (lf 15705161932) (lf 208915598770268)) (node (node (lf 29138736029701) (lf 12482895930) (lf 29138736029701) (lf 29138736029701)) (lf 12953460881) (lf 15101272217) (lf 3244315)) (node (lf 121506572181645) (lf 103916399665325) (lf 7181492323) (lf 3408201)) (node (lf 1335331) (lf 1441187619047604256) (lf 15906726061) (lf 3416479))) (node (node (node (lf 9887797121271134789636) (lf 548904) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 59926672416805) (lf 13758931085) (lf 17114710238)) (node (node (lf 1677910035) (lf 13422362691) (lf 1677910035) (lf 1677910035)) (lf 1387137825643986964) (lf 53332555702301) (lf 3408169)) (node (lf 86441664369572614550798358) (lf 7084401006900703232156) (lf 1892455) (lf 3408215)) (node (lf 24741763391493) (lf 811075) (lf 69826438291503) (lf 1105960)))) (node (node (node (node (lf 1409392645) (lf 15301640199) (lf 1409392645) (lf 1409392645)) (lf 1026919682631049348) (lf 126457663250566) (lf 1071986469257216176)) (node (node (lf 927837191354318982) (lf 138550008840236) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228243495) (lf 12396644407632502292496) (lf 3522821)) (node (node (lf 7969714099905612644488) (lf 15436734566) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 104465954168998) (lf 69825498701855) (lf 3506485)) (node (lf 53328528777233) (lf 69823216672799) (lf 1908967) (lf 3457381))) (node (node (node (lf 73735) (lf 109961363914776) (lf 73735) (lf 73735)) (lf 57727649128487) (lf 8560262142083443769480) (lf 8389615723)) (node (node (lf 14027071633) (lf 12214362166) (lf 14027071633) (lf 14027071633)) (lf 35737416605737) (lf 120960776175764) (lf 3457297)) (node (lf 51129237069845) (lf 11585104749883086422042) (lf 12986944728738600452128) (lf 3440961)) (node (lf 106113677893777) (lf 140200551866543) (lf 130857723322538) (lf 3482023))) (node (node (node (lf 79791760533807327459983364) (lf 10469629980) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 102816082665643) (lf 7315529805) (lf 139104060407996)) (node (node (lf 86321931657349) (lf 126456320278586) (lf 86321931657349) (lf 86321931657349)) (lf 3557187619) (lf 123709622395033) (lf 3490077)) (node (lf 8117414157133615939724) (lf 139100906021037) (lf 59930162274341) (lf 3539273)) (node (lf 87650737709102135901454371) (lf 106115691421857) (lf 15906676941) (lf 3539325))) (node (node (node (lf 95118293049477) (lf 15033172008) (lf 95118293049477) (lf 95118293049477)) (lf 97318390292645) (lf 8707854109071898083468) (lf 140203706269886)) (node (node (lf 3691175955) (lf 15301640259) (lf 3691175955) (lf 3691175955)) (lf 101716973625493) (lf 15101305037) (lf 3522857)) (node (lf 14966595743) (lf 1564735) (lf 13208337187768711561254) (lf 3539287)) (node (lf 55528088969221) (lf 11953832472922519257092) (lf 17114718443) (lf 12080701492))))) (node (node (node (node (node (lf 548869) (lf 12885426183) (lf 548869) (lf 548869)) (lf 88255274378863047984037892) (lf 13490495621) (lf 9372022478413690945710)) (node (node (lf 647199) (lf 98967589650476) (lf 647199) (lf 647199)) (lf 130303739076749) (lf 909391) (lf 3227907)) (node (node (lf 1253401) (lf 13893173320) (lf 1253401) (lf 1253401)) (lf 103366241058964) (lf 139103322218653) (lf 3440941)) (node (lf 14966579351) (lf 35738356211759) (lf 1071984270166769830) (lf 3318163))) (node (node (node (lf 10000343173) (lf 16912539772) (lf 10000343173) (lf 10000343173)) (lf 56628003282983) (lf 48933166948361) (lf 1007667)) (node (node (lf 3288604689) (lf 12080144436) (lf 3288604689) (lf 3288604689)) (lf 16040468655) (lf 14027399313) (lf 3227913)) (node (node (lf 1269787) (lf 125359358771296) (lf 1269787) (lf 1269787)) (lf 12416639157) (lf 140202833862815) (lf 3473719)) (node (lf 53330676293649) (lf 106115691405487) (lf 15638241481) (lf 3424615))) (node (node (node (lf 1237127) (lf 126454038577176) (lf 1237127) (lf 1237127)) (lf 10920940892388331929636) (lf 876623) (lf 8523833403)) (node (node (lf 1812127763) (lf 125356540198966) (lf 1812127763) (lf 1812127763)) (lf 11215908654132681342992) (lf 1540282755513368598) (lf 3375385)) (node (lf 88521223397525) (lf 855787295844155546) (lf 1013431976714764448) (lf 3178821)) (node (lf 123708011454617) (lf 9371810785588483047582) (lf 68726792429645) (lf 3539315))) (node (node (node (lf 900803497552822404) (lf 138548935098396) (lf 900803497552822404) (lf 900803497552822404)) (lf 102816082649251) (lf 6241755149) (lf 69826438225983)) (node (node (lf 12147957909) (lf 12885549120) (lf 12147957909) (lf 12147957909)) (lf 3959840803) (lf 6376087579) (lf 3178785)) (node (lf 4228128799) (lf 106115557073053) (lf 13134568226422339960868) (lf 3293515)) (node (lf 1351717) (lf 869299194305118384) (lf 139104127590605) (lf 3506559)))) (node (node (node (node (lf 1335429) (lf 13422878792) (lf 1335429) (lf 1335429)) (lf 99517413499013) (lf 15369543813) (lf 16040927409)) (node (node (lf 1433745) (lf 11543273516) (lf 1433745) (lf 1433745)) (lf 8707709976289488486540) (lf 1958095) (lf 3326211)) (node (node (lf 10330573015638421454856) (lf 138551887888456) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 1396149973036711974) (lf 139103053652125) (lf 3178801)) (node (lf 35736342749209) (lf 69823350956063) (lf 1908841) (lf 3473761))) (node (node (node (lf 11074117765) (lf 10200875032) (lf 11074117765) (lf 11074117765)) (lf 88859811120685952352403462) (lf 99135754527527676485877768) (lf 1900760)) (node (node (lf 9731940489) (lf 123157382692916) (lf 9731940489) (lf 9731940489)) (lf 12819226791) (lf 1777861) (lf 3326221)) (node (node (lf 50031738724379) (lf 126459138850916) (lf 50031738724379) (lf 50031738724379)) (lf 12416622745) (lf 53332690051153) (lf 3391803)) (node (lf 123705863954589) (lf 106115691372703) (lf 7315742819) (lf 3309933))) (node (node (node (lf 22541666164741) (lf 94568469331996) (lf 22541666164741) (lf 22541666164741)) (lf 1400875) (lf 1695949) (lf 208915598884972)) (node (node (lf 29139004465171) (lf 105565599039546) (lf 29139004465171) (lf 29139004465171)) (lf 106114751766673) (lf 5973286937) (lf 3490073)) (node (lf 121506572230805) (lf 106115557187757) (lf 6913040483) (lf 3211591)) (node (lf 8265006124671624773784) (lf 1441187619047604256) (lf 13429720636300764741676) (lf 3219847))) (node (node (node (lf 24740957921293) (lf 12214255656) (lf 24740957921293) (lf 24740957921293)) (lf 1053944579064430763) (lf 15906513101) (lf 1720444884026638398)) (node (node (lf 12147925125) (lf 126456722931776) (lf 12147925125) (lf 12147925125)) (lf 169328347856932) (lf 53332555816989) (lf 3227943)) (node (lf 4228112407) (lf 139100905971885) (lf 127558718357668) (lf 3244369)) (node (lf 29140078338083) (lf 869298094524989600) (lf 9298226494919463764140) (lf 10469212167)))) (node (node (node (node (lf 872488965) (lf 1695879) (lf 872488965) (lf 872488965)) (lf 1026919682631049378) (lf 98531217785703672605851654) (lf 15638077617)) (node (node (lf 1433759) (lf 123156845821996) (lf 1433759) (lf 1433759)) (lf 7449485359) (lf 53331750395921) (lf 3457285)) (node (node (lf 101715094446217) (lf 15301640271) (lf 101715094446217) (lf 101715094446217)) (lf 105015777091751) (lf 53332690034719) (lf 3391797)) (node (lf 35736342732825) (lf 69823216705583) (lf 57731139051561) (lf 3375461))) (node (node (node (lf 13221798021) (lf 102264782405656) (lf 13221798021) (lf 13221798021)) (lf 26940786663461) (lf 8560262142083443769540) (lf 15571026104)) (node (node (lf 11879456905) (lf 139650057355316) (lf 11879456905) (lf 11879456905)) (lf 26941189365801) (lf 14832836757) (lf 3260687)) (node (node (lf 10604478619) (lf 139653412798566) (lf 10604478619) (lf 10604478619)) (lf 34638576115739) (lf 12986944728738600517712) (lf 3350935)) (node (lf 88521223381137) (lf 105015911309487) (lf 16040960235) (lf 3285391))) (node (node (node (lf 40133852274697) (lf 105563585773596) (lf 40133852274697) (lf 40133852274697)) (lf 58827831861283) (lf 1679437) (lf 16980476124)) (node (node (lf 29139004465157) (lf 13893058618) (lf 29139004465157) (lf 29139004465157)) (lf 864788446912544912) (lf 1777865) (lf 3277083)) (node (lf 6936696433977169445004) (lf 103916399665309) (lf 6913024035) (lf 3424585)) (node (lf 2617548835) (lf 1441187619047604256) (lf 139104127639781) (lf 3441021))) (node (node (node (lf 95118293082253) (lf 13422362664) (lf 95118293082253) (lf 95118293082253)) (lf 11068262641749675245580) (lf 15906611405) (lf 17114710206)) (node (node (lf 30238650343447) (lf 647235) (lf 30238650343447) (lf 30238650343447)) (lf 169328347742228) (lf 68725987057693) (lf 3424553)) (node (lf 10805829787) (lf 9298023808194401697948) (lf 61029808365607) (lf 3424599)) (node (lf 55528357437477) (lf 1613893) (lf 13503516619794991923246) (lf 11543085063)))) (node (node (node (node (lf 2483200005) (lf 15301927012) (lf 2483200005) (lf 2483200005)) (lf 1368103) (lf 1646665) (lf 130857723101360)) (node (node (lf 1187857) (lf 139649520484396) (lf 1187857) (lf 1187857)) (lf 7449468967) (lf 14027432137) (lf 3547567)) (node (node (lf 7969822190145161576596) (lf 16912449615) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 104465954168982) (lf 8523604059) (lf 3522869)) (node (lf 53330676293661) (lf 96111964126363120197550110) (lf 15638257865) (lf 3506533))) (node (node (node (lf 188423) (lf 10201194520) (lf 188423) (lf 188423)) (lf 26940786647049) (lf 8560262142083443753096) (lf 8389615707)) (node (node (lf 14027202705) (lf 109963377180726) (lf 14027202705) (lf 14027202705)) (lf 26941055115281) (lf 6375923735) (lf 3490065)) (node (lf 18143888187405) (lf 105016045559979) (lf 12986944728738332016672) (lf 3473729)) (node (lf 123705863938193) (lf 140200551866527) (lf 1941613) (lf 3359091))) (node (node (node (lf 79791760605864921497911300) (lf 13892812828) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 129204361732267) (lf 6241755205) (lf 139104060407996)) (node (node (lf 99516339658901) (lf 138550948364346) (lf 99516339658901) (lf 99516339658901)) (lf 3557187603) (lf 15101272217) (lf 3522845)) (node (lf 8117414155484147122316) (lf 139100906021021) (lf 13134568226422340206660) (lf 3162443)) (node (lf 11208532131) (lf 106115691389105) (lf 15906676909) (lf 3359103))) (node (node (node (lf 112710479093893) (lf 15301640232) (lf 112710479093893) (lf 112710479093893)) (lf 130303739125925) (lf 1695823) (lf 3162371)) (node (node (lf 3691241495) (lf 15435874371) (lf 3691241495) (lf 3691241495)) (lf 846777897163456660) (lf 16980386013) (lf 3195179)) (node (lf 10671579287) (lf 35738356244535) (lf 13208364209916567142438) (lf 3359067)) (node (lf 29140078338053) (lf 11953940561512599404548) (lf 16040943791) (lf 12214255623))))) (node (node (node (node (node (lf 548899) (lf 12886007872) (lf 548899) (lf 548899)) (lf 99517413499043) (lf 15369609413) (lf 16040960233)) (node (node (lf 9961593105864873607174) (lf 100067101294636) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 6936768500368374268044) (lf 1712335) (lf 3252619)) (node (node (lf 10330320810210796666888) (lf 123158724870216) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1499191) (lf 16980353229) (lf 3457325)) (node (lf 14966841503) (lf 35738356211743) (lf 127558852591782) (lf 3375457))) (node (node (node (lf 11074084997) (lf 17046683655) (lf 11074084997) (lf 11074084997)) (lf 56628540153895) (lf 99135754527527676485877828) (lf 811059)) (node (node (lf 5436088337) (lf 109963242962996) (lf 5436088337) (lf 5436088337)) (lf 11745452199) (lf 15101206673) (lf 3178765)) (node (node (lf 32437673631771) (lf 126458870415456) (lf 32437673631771) (lf 32437673631771)) (lf 12953526455) (lf 123160269275294) (lf 3506487)) (node (lf 87046200935750735069642768) (lf 106115691405471) (lf 1908937) (lf 3457383))) (node (node (node (lf 1368199) (lf 138548666662936) (lf 1368199) (lf 1368199)) (lf 10920940888539839889416) (lf 876611) (lf 2072701)) (node (node (lf 1220629) (lf 126456051843126) (lf 1220629) (lf 1220629)) (lf 106114751783085) (lf 1777753) (lf 3408153)) (node (lf 88521223397517) (lf 103366643761306) (lf 1013431976714698912) (lf 3195205)) (node (lf 123708011454609) (lf 9371806279240076607646) (lf 68726792429613) (lf 3252619))) (node (node (node (lf 900803498022609030) (lf 139648446742556) (lf 900803498022609030) (lf 900803498022609030)) (lf 129205167055019) (lf 7315496973) (lf 1720444884832075870)) (node (node (lf 99516339626117) (lf 13893107776) (lf 99516339626117) (lf 99516339626117)) (lf 3959840787) (lf 12765696389844770185242) (lf 3359011)) (node (lf 6375612447) (lf 139101174472877) (lf 130307766132933) (lf 3342667)) (node (lf 24741763391523) (lf 869299194305118368) (lf 139104127590573) (lf 3539327)))) (node (node (node (node (lf 1335431) (lf 647175) (lf 1335431) (lf 1335431)) (lf 125906229502117) (lf 1026932878649892996) (lf 16040730801)) (node (node (lf 1695889) (lf 109962706092076) (lf 1695889) (lf 1695889)) (lf 8707709976289488437388) (lf 1712209) (lf 3350935)) (node (node (lf 10330573015638421438472) (lf 139651399532616) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 1396149973036711958) (lf 1826911) (lf 3211569)) (node (lf 53328528793625) (lf 34638576148527) (lf 57731273498697) (lf 3490145))) (node (node (node (lf 13221601413) (lf 94568200896536) (lf 13221601413) (lf 13221601413)) (lf 127005875298467) (lf 99135754527527676485861384) (lf 1900728)) (node (node (lf 10805715085) (lf 125356405981236) (lf 10805715085) (lf 10805715085)) (lf 16040452263) (lf 1777813) (lf 3162383)) (node (node (lf 32437673615379) (lf 138553766936676) (lf 32437673615379) (lf 32437673615379)) (lf 12953526425) (lf 53332690051105) (lf 3440955)) (node (lf 106113677910169) (lf 140200686117047) (lf 7315742763) (lf 3162479))) (node (node (node (lf 40133852209157) (lf 98966515908636) (lf 40133852209157) (lf 40133852209157)) (lf 32438747504683) (lf 1925325) (lf 208915598884956)) (node (node (lf 15944596496389) (lf 12482797626) (lf 15944596496389) (lf 15944596496389)) (lf 12953460909) (lf 53332287234073) (lf 3522841)) (node (lf 103914654638229) (lf 106115557187741) (lf 7181475939) (lf 3227975)) (node (lf 8265006124671624741008) (lf 175926223028272) (lf 15906726117) (lf 3375485))) (node (node (node (lf 24740957888517) (lf 12482723880) (lf 24740957888517) (lf 24740957888517)) (lf 1053944579064422562) (lf 14027432077) (lf 14093884496544365527102)) (node (node (lf 1237015) (lf 138551351017536) (lf 1237015) (lf 1237015)) (lf 169328347856916) (lf 68725718605853) (lf 3309863)) (node (lf 6375596055) (lf 139100905971869) (lf 129757741613220) (lf 3342673)) (node (lf 55528894275619) (lf 565315) (lf 1957999) (lf 10470088732)))) (node (node (node (node (lf 1409359877) (lf 15033171975) (lf 1409359877) (lf 1409359877)) (lf 1026915284114751620) (lf 113263121064070) (lf 130857723298000)) (node (node (lf 1695903) (lf 125355869110316) (lf 1695903) (lf 1695903)) (lf 4228243499) (lf 53331750363153) (lf 3482023)) (node (node (lf 119309428007061) (lf 15302516836) (lf 119309428007061) (lf 119309428007061)) (lf 105015777091735) (lf 8523620447) (lf 3424565)) (node (lf 53328528777241) (lf 69823216705567) (lf 15638257893) (lf 3391845))) (node (node (node (lf 7231862348606289805445) (lf 105563317338136) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 22542605918217) (lf 7969930299079227113608) (lf 15571026104)) (node (node (lf 14026940553) (lf 102266795671606) (lf 14026940553) (lf 14026940553)) (lf 35737416622125) (lf 14564237461) (lf 3293455)) (node (node (lf 12483543195) (lf 139654889193596) (lf 12483543195) (lf 12483543195)) (lf 11585104751532957909034) (lf 106389051217826615441096736) (lf 3375425)) (node (lf 106113677893785) (lf 105015911309471) (lf 15906726059) (lf 3309935))) (node (node (node (lf 40134926016521) (lf 10469531676) (lf 40134926016521) (lf 40134926016521)) (lf 10994736874783114616866) (lf 5436448837) (lf 16980476092)) (node (node (lf 10182728842672787832836) (lf 123157785346106) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 3691421747) (lf 1777817) (lf 3326235)) (node (lf 8117288054694580748428) (lf 139100906021045) (lf 1876069) (lf 3457353)) (node (lf 2885984291) (lf 175926222913568) (lf 139104127639725) (lf 3473789))) (node (node (node (lf 112710479126669) (lf 647208) (lf 112710479126669) (lf 112710479126669)) (lf 11068532859376786292772) (lf 14832738445) (lf 17114579134)) (node (node (lf 2080579607) (lf 1695811) (lf 2080579607) (lf 2080579607)) (lf 103916265447589) (lf 68725718491165) (lf 3457321)) (node (lf 10805829783) (lf 9298023808194401632412) (lf 13208364209916567371846) (lf 3473751)) (node (lf 29139809902597) (lf 55530505183301) (lf 13503584176538449985582) (lf 11543830572)))) (node (node (node (node (lf 4630683653) (lf 15435874311) (lf 4630683653) (lf 4630683653)) (lf 30239321546787) (lf 40136939708425) (lf 130857454665904)) (node (node (lf 5435957261) (lf 100067638165556) (lf 5435957261) (lf 5435957261)) (lf 7449600047) (lf 15101206733) (lf 3383707)) (node (node (lf 7969822186296669536392) (lf 16913129596) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101167352037526) (lf 6376087583) (lf 3359031)) (node (lf 35736342700049) (lf 96114251527134608856825886) (lf 15638257865) (lf 3539301))) (node (node (node (lf 319495) (lf 13892780056) (lf 319495) (lf 319495)) (lf 57727649128485) (lf 647245) (lf 8389615675)) (node (node (lf 7674638256168252833928) (lf 12214460470) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416605713) (lf 188022797303878) (lf 3178773)) (node (lf 51129505521685) (lf 105015911211163) (lf 12986944727638820388896) (lf 3506497)) (node (lf 123708011454621) (lf 140200551833775) (lf 68726792478821) (lf 3391859))) (node (node (node (lf 84122371432581) (lf 123155772080156) (lf 84122371432581) (lf 84122371432581)) (lf 102815948431523) (lf 7315497029) (lf 139104060407996)) (node (node (lf 10537345173) (lf 139650460008506) (lf 10537345173) (lf 10537345173)) (lf 3959873587) (lf 14564270233) (lf 3440927)) (node (lf 8117414157133615890572) (lf 106115557138605) (lf 13134568226422340206628) (lf 3195211)) (node (lf 11476967587) (lf 106115557171377) (lf 16980484301) (lf 3383707))) (node (node (node (lf 112711552966797) (lf 15435874344) (lf 112711552966797) (lf 112711552966797)) (lf 130304812884139) (lf 663631) (lf 3187075)) (node (node (lf 84022336846697872777953286) (lf 16912449603) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 103366442524836) (lf 15101304989) (lf 3244331)) (node (lf 12819095707) (lf 35738356244527) (lf 13208364209366475784230) (lf 3244381)) (node (lf 55528894341157) (lf 13758963909) (lf 17114718439) (lf 12214919222))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1105987) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125905692565667) (lf 13758931077) (lf 16040960177)) (node (node (lf 1187975) (lf 102266124582956) (lf 1187975) (lf 1187975)) (lf 8707709976289488486564) (lf 1695943) (lf 3285391)) (node (node (lf 10330573015638421454868) (lf 125357748158536) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 34638307680279) (lf 14832738461) (lf 3522861)) (node (lf 1318945) (lf 69823350956087) (lf 1071984270166769830) (lf 3408225))) (node (node (node (lf 13221568645) (lf 17046757502) (lf 13221568645) (lf 13221568645)) (lf 56628540137507) (lf 99135164195684672269221896) (lf 203417839222834)) (node (node (lf 5436219409) (lf 12080242740) (lf 5436219409) (lf 5436219409)) (lf 12819226795) (lf 8265082710607389065360) (lf 3195149)) (node (node (lf 32437539397651) (lf 138553498501216) (lf 32437539397651) (lf 32437539397651)) (lf 12416639129) (lf 139652943691934) (lf 3522871)) (node (lf 88521357631641) (lf 140200686117051) (lf 1925227) (lf 3506535))) (node (node (node (lf 1630343) (lf 139648178307096) (lf 1630343) (lf 1630343)) (lf 10920940892388331929608) (lf 876635) (lf 68727732019293)) (node (node (lf 15944596496403) (lf 138550679928886) (lf 15944596496403) (lf 15944596496403)) (lf 11879702701) (lf 6510288969) (lf 3424537)) (node (lf 121506840682651) (lf 104466155389082) (lf 1013431976446263456) (lf 3227973)) (node (lf 7084274890716363292816) (lf 1581121) (lf 59930162339885) (lf 3449251))) (node (node (node (lf 1155085) (lf 11543085096) (lf 1155085) (lf 1155085)) (lf 129205167022243) (lf 14027432133) (lf 1720444884832075838)) (node (node (lf 10537312389) (lf 123158187999296) (lf 10537312389) (lf 10537312389)) (lf 1482805) (lf 1810525) (lf 3424547)) (node (lf 2080595991) (lf 139101174472861) (lf 129757943210180) (lf 3178833)) (node (lf 29139809902627) (lf 869299194305052832) (lf 130307497500845) (lf 10200743943)))) (node (node (node (node (lf 10872733828) (lf 1695751) (lf 10872733828) (lf 10872733828)) (lf 125905692565637) (lf 1630279) (lf 15906709713)) (node (node (lf 1302663) (lf 11543371820) (lf 1302663) (lf 1302663)) (lf 3288719399) (lf 53331750395977) (lf 3416479)) (node (node (lf 119307280507029) (lf 15033172047) (lf 119307280507029) (lf 119307280507029)) (lf 1396146124410372118) (lf 6510338139) (lf 3309873)) (node (lf 53330676293663) (lf 34638576148511) (lf 57731273498665) (lf 3514795))) (node (node (node (lf 11074183301) (lf 98966247473176) (lf 11074183301) (lf 11074183301)) (lf 819750800901554310) (lf 119311039013061) (lf 1769656)) (node (node (lf 14026940557) (lf 126455917625396) (lf 14026940557) (lf 14026940557)) (lf 16040583343) (lf 1613973) (lf 3211535)) (node (node (lf 10404368998033204142098) (lf 139653278580836) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 864792845495992472) (lf 53332690018337) (lf 3522875)) (node (lf 123705863954585) (lf 140200686117039) (lf 7449960547) (lf 3211631))) (node (node (node (lf 40134925950981) (lf 100066027552796) (lf 40134925950981) (lf 40134925950981)) (lf 32438613270563) (lf 1925327) (lf 1711436586065690716)) (node (node (lf 29139004497941) (lf 109963645616186) (lf 29139004497941) (lf 29139004497941)) (lf 11879686289) (lf 1843417) (lf 3195163)) (node (lf 121506840682637) (lf 139101174472891) (lf 6778806307) (lf 3375433)) (node (lf 8265006124671490523280) (lf 175926223028256) (lf 16980484331) (lf 3391869))) (node (node (node (lf 9887797112474236461060) (lf 12885426216) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1417261) (lf 15906480325) (lf 140203773386943)) (node (node (lf 30238247673875) (lf 139650862661696) (lf 30238247673875) (lf 30238247673875)) (lf 1387137825643986964) (lf 68725987057741) (lf 3375401)) (node (lf 6375858207) (lf 139100905906333) (lf 1062977070777794724) (lf 3359063)) (node (lf 29140078370853) (lf 581699) (lf 69826438324327) (lf 327687)))) (node (node (node (node (lf 2483101701) (lf 15033491552) (lf 2483101701) (lf 2483101701)) (lf 1026919682161262724) (lf 1035941177416278150) (lf 130857723297968)) (node (node (lf 1695919) (lf 126455380754476) (lf 1695919) (lf 1695919)) (lf 7449468971) (lf 12396576851988690042896) (lf 3514795)) (node (node (lf 101715631349897) (lf 15435874383) (lf 101715631349897) (lf 101715631349897)) (lf 855785096552431766) (lf 6510338079) (lf 3473717)) (node (lf 35736342732817) (lf 69823216672815) (lf 15638257893) (lf 3424613))) (node (node (node (lf 1105927) (lf 10201096216) (lf 1105927) (lf 1105927)) (lf 26940786663433) (lf 8560262138234951729288) (lf 8523849851)) (node (node (lf 11879587985) (lf 105565330604086) (lf 11879587985) (lf 11879587985)) (lf 35737416622121) (lf 14832672917) (lf 3326223)) (node (lf 1286173) (lf 11585104751532957909018) (lf 12986944728738600517664) (lf 3408193)) (node (lf 123705863938201) (lf 140200551866551) (lf 16040943787) (lf 3342703))) (node (node (node (lf 40134926082057) (lf 109961632350236) (lf 40134926082057) (lf 40134926082057)) (lf 10994736881380318601250) (lf 6241787981) (lf 16980345020)) (node (node (lf 10182836931262867980292) (lf 125356808634426) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 3959857203) (lf 15101272265) (lf 3391773)) (node (lf 8117414157133615939732) (lf 103916399599773) (lf 59930162520133) (lf 3490121)) (node (lf 3422871587) (lf 106115691421881) (lf 16980484325) (lf 3506557))) (node (node (node (lf 112711552868493) (lf 1695784) (lf 112711552868493) (lf 112711552868493)) (lf 11068532859376786243596) (lf 15906480269) (lf 140203706269886)) (node (node (lf 3691192343) (lf 15033172035) (lf 3691192343) (lf 3691192343)) (lf 103916265447573) (lf 12839366271999406604316) (lf 3506473)) (node (lf 12819112095) (lf 9298023808193998979228) (lf 13208364209916567371814) (lf 3490135)) (node (lf 55528894308389) (lf 55530236715013) (lf 16040943847) (lf 12080021511)))) (node (node (node (node (lf 4630814725) (lf 15436144742) (lf 4630814725) (lf 4630814725)) (lf 56627600613411) (lf 44535120453641) (lf 129757943038128)) (node (node (lf 2214731785) (lf 102266661453876) (lf 2214731785) (lf 2214731785)) (lf 91277957943850287122169894) (lf 14027432081) (lf 3178761)) (node (node (lf 7969822190145161576584) (lf 17046683727) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 104465886920854) (lf 8523603999) (lf 3408183)) (node (lf 53328528744465) (lf 96114251522628260181950494) (lf 1908965) (lf 3359079))) (node (node (node (lf 581639) (lf 123155503644696) (lf 581639) (lf 581639)) (lf 57727649128457) (lf 630851) (lf 8523833451)) (node (node (lf 1543675923) (lf 13893025846) (lf 1543675923) (lf 1543675923)) (lf 35737416572945) (lf 188022797303830) (lf 3227925)) (node (lf 10478164982626875818004) (lf 104466222637226) (lf 123710025212113) (lf 3522881)) (node (lf 106113677861009) (lf 140200551833759) (lf 59930565189677) (lf 3424627))) (node (node (node (lf 110511187435657) (lf 125354795368476) (lf 110511187435657) (lf 110511187435657)) (lf 129204227498147) (lf 5167947789) (lf 2089087)) (node (node (lf 99516071190661) (lf 12885450816) (lf 99516071190661) (lf 99516071190661)) (lf 3691405347) (lf 6376104027) (lf 3490079)) (node (lf 1302559) (lf 106115557138589) (lf 13134550210374361710628) (lf 3244363)) (node (lf 11476983971) (lf 106115557171361) (lf 16980484269) (lf 3408255))) (node (node (node (lf 918828891648401540) (lf 16912449576) (lf 918828891648401540) (lf 918828891648401540)) (lf 130304812916909) (lf 647239) (lf 3195139)) (node (node (lf 86871620378758) (lf 17046683715) (lf 86871620378758) (lf 86871620378758)) (lf 103366442524820) (lf 139103322218701) (lf 3309867)) (node (lf 14966579355) (lf 35738356244511) (lf 130857454854342) (lf 3277149)) (node (lf 55528357404677) (lf 125907840344261) (lf 16040911023) (lf 12482723847))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24de275850f0a6d 0x24e607d8517097d 0x15dc49dc6250615 0x774007493d844a) (w 0x6ec0d58098927f 0xd5c19e828a9283 0x1ab43e4870a867b 0x1c4a4a1c0850582)) (q (w 0x1a3434549458fa2 0x18f4325468b800e 0x25263488714928f 0x1d7a4a5c4fb0ca5) (w 0x1c22486830f8a 0xeb41db8370929b 0x19c42fc8450929f 0x254e282845092a3))) (q (q (w 0xbb239fc69b0e7d 0x254c329495585aa 0x177422849579206 0x240c2fc895712b3) (w 0xb5c17549578ce2 0x2576252854092b7 0x1c5c4afc7b90f31 0x1a0e342868292c3)) (q (w 0x1f2c3574685800e 0x258e00380850cfe 0x4fc0368127024a 0x1f1c39c41418282) (w 0x259e3ee871c92cb 0xf2c18589698e6a 0x1e7a4b5c2b9044a 0x25be3c9896d8fba)))) (q (q (q (w 0xa224b8c3230c59 0x814007497380e6 0x12942a249758416 0x25e626a862e92ef) (w 0x68441c897b864e 0x139c0c38977120a 0x21428b853a92fb 0x1a043b386af092e)) (q (w 0x11243ad875d0cfa 0x192c2bb85bd0446 0x24142a584e909de 0x21cc26284cf120e) (w 0x2024316862f0b3e 0x25ca340c90111e2 0x92c4468857059e 0x78c0f781390b76))) (q (q (w 0xbb43258337066a 0x229443982d705d6 0x1f3c3c686810646 0x1a5c394879f0e26) (w 0x1cdc39e869d0d1e 0x26c31e83cf0e6a 0x2576267895c8d03 0x1f3a340c97d0d01)) (q (w 0x25f639b89738fa2 0x20e40d083cf0c9a 0x1cda4c0c97912ff 0x25f41e749838fa2) (w 0x2604193897e930b 0x260627c845092ff 0x240c4bf890512ba 0x25fe16b82ec92bb))))) (q (q (q (q (w 0xf3a4c3c9490fa5 0x7dc17549898342 0x18f4340895c9317 0xefc47088cf0132) (w 0x19d41bc83ad076e 0x240c2fc86010bda 0x19c42fe89091016 0x25e2340c9571216)) (q (w 0xb54452895d8656 0x1e9434a87230616 0x21cc2a582250aee 0x26361bc859f120e) (w 0x22344c7c5db0ad1 0x78c0fb81ef120e 0x1c7434e871105d6 0x21cc16a82250616))) (q (q (w 0x26344bc832b114a 0x3dc186498d86f2 0x1c743cf893c9323 0x24f607b83108f3f) (w 0x18ac4c484cf1209 0x21cc3cf869d0e6a 0x1e7e1bc898d1072 0x1e9434a87231279)) (q (w 0x167c483854b0aee 0x20e443982250f3e 0x189a3cfc379131a 0x1e843dec68f0f7a) (w 0x241c2a58577127b 0x18b4439859f044a 0x167c4c7498d8652 0x7bc483888d131f)))) (q (q (q (w 0x1c4417581e303ee 0x894185871d0d3a 0xb744c688a510e6 0x23841d388cf0c7a) (w 0x17b433a83790f3e 0x242c33885fd1212 0x1a0634088bb12ae 0x1e7e0d881c50131)) (q (w 0xbaa4abc1fd05d5 0x13cc29b498d83de 0x21434686b69327 0x1ade039828c8d1b) (w 0xc0a4cac3530605 0x4c41a0499781d2 0x1a743dd86269333 0x266e196862c8f77))) (q (q (w 0x8f41e6499d8b16 0x1a74388873505d6 0xb54112830b0e3a 0xcac19388a51176) (w 0x242433a862d06f2 0x1a044ce88e10b16 0x8f643986710bfa 0x192a340c0e30601)) (q (w 0x1f44362499d8b76 0x2686084899f8e26 0x3a38dc69b0e35 0x187a4d1c2090422) (w 0x176c167828d015e 0x269e3ee8734934b 0x1dca4d4c5e308a1 0x26b63f089ab8f8e)))))) (q (q (q (q (q (w 0x1f84390c7c70e41 0x26a62e989a8935f 0x14da4d8c2f50ad1 0x1dbc25f49b38a2a) (w 0x1f1c3f0469d8d3a 0x1f743ed49b58f46 0x26e64d18300936f 0x1e8a393c69b0e4d)) (q (w 0x269c3ed47a38f8e 0xbf24ddc667134f 0x3dc18749bd841a 0xf524e0c225137f) (w 0x1f443c349c38e6e 0x271629b87cf8f9e 0x271e19584d50c61 0x1cf43c6c78f0f19))) (q (q (w 0xf524e5c5371393 0x165c31649cd92fa 0x27462848656939f 0x15aa4e9c59f0c55) (w 0x1f2c3ae49d58956 0x275e04284490d5e 0x1c7638e87dd0d85 0xae444649d9820e)) (q (w 0x2776259865693b7 0x1bba4efc17f0265 0x278e18789e192ce 0x1e124f2c9a30605) (w 0xdec4b549e7936e 0x27a64d383d092d7 0x18ba4f5c5970c55 0x15cc33349ed8646)))) (q (q (q (w 0x27be1b086568ae7 0x1e5a4f8c801001d 0x1c0e38187978f8e 0x159a4f9c805001d) (w 0x137431a49f58802 0x27de200856a8c6b 0x3a37dc7cb0df5 0x251439b47f58fea)) (q (w 0x27ee3fc800e93f3 0x1c024c1c9830f29 0x1f2c36747018fa2 0x27f62d984508d9f) (w 0x27fe2f283650ca9 0xd94500c5df0ca9 0x281634887889407 0x1e52503c5d108a1))) (q (q (w 0x1ee438247958fa2 0x1b6a504c7d50e0b 0x121c21c46db8d36 0x1a5438b4a0b890a) (w 0x283e0bb8098941b 0xe9404c4a118542 0x28564b0855e9427 0x47a50bc3ad0ce5)) (q (w 0xbba50cc1c309b6 0x134c3184a1b85aa 0x287e3dc87d4943b 0x282613b8a090c95) (w 0x3a510c7870a75 0xeb418d4a2383b6 0x289e31e864c944b 0x260e1ea89830ac5))))) (q (q (q (q (w 0x18dc514c5c50c95 0x1a3e34789c29457 0x1c4a516c37b0795 0x1c4e179868f8d1e) (w 0xc6a517c5fd0ce5 0x177c32e4a31877e 0x1b5a519c36b0cbb 0x81418146d78fa2)) (q (w 0x114251bc36b146b 0xd9432b4a398b9e 0x1a5438b82f29477 0xa9c04c4a3d8f32) (w 0x29061ad8340947f 0x47626a80dd0239 0x290e1d783b10131 0x28e2522c9b70f99))) (q (q (w 0x13642a44a478bba 0xd9c32b44d98942 0xf42525c5091493 0xdb432b4a4d86f2) (w 0x29462818656949f 0x95a529c5a50c55 0x95e13982770b5a 0x195a52ac3b70635)) (q (w 0x29662848a5786b6 0xd041a28177147d 0x296e28a8668947f 0xcfa509c3a31425) (w 0x9741a2426384c6 0x297e2eb88e894bb 0x29861dc83bb0131 0x298e2ea85e908a1)))) (q (q (q (w 0x194a34bc6970db1 0xecc19f46d98b76 0x299e3ae844894cb 0x18ba534c5bb0cb5) (w 0x9645324a6b865a 0x4c41da834094cb 0x29be532809914db 0xc32538c6230c99)) (q (w 0x25841754a738722 0x1884311855f14eb 0x29e6311866894ef 0x156a53dc6430669) (w 0x73a2d7c5a90b5e 0x1f4a0e5c1cb0112 0x261c32541cf8f8e 0x192a53ec2d705e2))) (q (q (w 0x152c2ae4a7f8c6e 0x19f43ad84489503 0x1d6e25285468cfb 0x2a0e16882c90131) (w 0x1c42542c9670f99 0x16023edc7db0fba 0x261c53f4a878bee 0x2a2e1c383cc9513)) (q (w 0x194a546c5f70afd 0xd8432a4a8f8bae 0x19ec3e486bc9523 0x26206ac00701aa) (w 0x1ecc39846bd816e 0x2141cf8a938d66 0x2a561a482fc873f 0x84e109800b0431))))))) (q (q (q (q (q (q (w 0x1dba10cc3a10681 0x133c25c476f8fba 0x27343254a9789f6 0x167c3164a998342) (w 0x8942c882449537 0x163c1128242953b 0x1574310864a953f 0xec01e830e9543)) (q (w 0x2a96112830a9547 0x1572553c2d71319 0x1e64554c64f0c42 0x1c5c34886950fa6) (w 0x259436346918e2a 0x1b2e3c786ca9557 0xa32556c17b0269 0x1a1c3b04aaf80fa))) (q (q (w 0x922343c77f0892 0x136c317476183e2 0x432558c3270eff 0x168c3154ab380ae) (w 0x2ace0ca8ab2956b 0x1b2255bc7950de1 0xf3a55cc6f50f72 0x1d7c2244abb8326)) (q (w 0x2af64b287528ebf 0xf4c4b2c9650de5 0x15a62ca8568957f 0x922379c7c70de5) (w 0xca43164ac192ca 0x25ae16e896a9587 0x18ba34ac6950de9 0x16743154ac589ba)))) (q (q (q (w 0x2b261f98428958f 0xbfa565c0e905fd 0xcb44bc4acd81c6 0x2b464cf810c959f) (w 0xba616b81f705d2 0x1b32357c6af0109 0x1f1c363469b8d36 0x1b362668ab28d8f)) (q (w 0x19243ccca1f0f31 0xb2c1628098943f 0x2b4e20885789567 0xc7237aca0d0de9) (w 0x7dc50d4a0d8436 0x3cc077896295ab 0x2b6616a82ea95af 0xb741e589691321))) (q (q (w 0x154c4a64adb86f6 0x1e642ae4add8aa2 0x188c312864f15bf 0xc6c1558a0e95c3) (w 0x12542154a0f863a 0x2b9616a830e95c7 0x2b9e086899f05d9 0x1572574c5a50c61)) (q (w 0x152c2c78a9f156e 0x42c55583d4956f 0x2bb6191831a95d7 0x18aa577c21b063d) (w 0x2ba2578c5a509ae 0x135c5744af389a6 0x2bde1a8830295eb 0x264457cc969079d))))) (q (q (q (q (w 0x2bf60678ae695f7 0x19323b2c7650891 0x2c0631e8aff89e6 0x1bba581c73f079d) (w 0x25b43e64b0592da 0x2c262ee8652960f 0x14dc3b9ca050ee5 0x2c2e3b7874e940b)) (q (w 0x15fa586c425097a 0x1f143514b0f8bfa 0x2c4607684c08d47 0x1d1a589c0f70211) (w 0x19ec00347478f8a 0x18dc334467b8f92 0x2c5e28784bc962b 0x9a258cc2d705e1))) (q (q (w 0x176c1464b1b8b6e 0x1c540e7864c963b 0x1c564008098839f 0x159a58fc1cf05d9) (w 0x121430e4b218b42 0xefc04c4b238916 0xb544c64b25877a 0x7f40f7887a964f)) (q (w 0x2cae1a6884e9653 0xea61d583a90131 0x2cb61bc85ed0ccd 0x187430f847313f9) (w 0x73e31b81ce93fb 0x161e24584870b0d 0x90a597c3f30add 0x174430d4b318dea)))) (q (q (q (w 0x187259ac5f91667 0xf9a2cdc59b0bfa 0x178430d4b37874e 0x18dc16a8b1e9673) (w 0x235428a88dc963f 0x2cf616a8aa49677 0x130259fc1f71129 0x1ecc35943098612)) (q (w 0xe7454980848d67 0x1ece31b864c873b 0x2a4e24484850a8d 0x2d0604580890789) (w 0x1b8a5a1c5ed0c2d 0x1b8e04286ad0f92 0xd344ccc9991505 0x146c4eb4b45874e))) (q (q (w 0xe9c33b4b478a3e 0xd345a28b369693 0x11a4239861a966f 0x20ac0fb884088d3) (w 0x2d2e2fc8672968b 0xd5c5a6c261067d 0x1c564698714969f 0x2d460218045063d)) (q (w 0x1eba5a9c98705e5 0x11242f9875d0f96 0x1c34186d08ebb 0x97419f4683825e) (w 0x2d5610d830e8da3 0x2625abc12f0671 0x2842163c2cf058e 0x1f7439440b7816e)))))) (q (q (q (q (q (w 0x1cbe3a0872e8e53 0xa1a508c5ed0aed 0x894122425f84be 0x2d6e2dd828696b3) (w 0x1a1233fc67f000d 0x2d7616d82d903ea 0x15da359c6b30109 0xeb41f44b5f8a96)) (q (w 0x2d8e0a5813296c3 0x18a58dc2a91635 0x122c30140638082 0x149624485248c07) (w 0x8ba293c4890a4d 0x114118422f808a 0x40602181008463 0x129a07fc04301fd))) (q (q (w 0x10403244a7890a 0x186020806080cb 0x12625b2c3b70cf1 0xfc209449988fa) (w 0x16601c80588827 0xfe202dc03900b5 0xfb41fd43f987da 0x1486240852087f7)) (q (w 0x125a2f9c4830be5 0x120c2fa449788fa 0x3f601d80fc8beb 0x2862115c03d0455) (w 0xb745394a19865a 0x2b761f88adc94e7 0x2b5a3aec4830eb9 0x2c8c4fe4ad78076)))) (q (q (q (w 0x1e344800693fb 0x82344c6930041 0x1ac404240218d32 0x1a6635680848d27) (w 0x2a2042c6b50109 0x1ae405446ad8d76 0x1ac636f81708153 0x5c235ac6dd02e1)) (q (w 0x1b9c0ec41718dc2 0x76637281d88d73 0x112214fc709053d 0x1dec27244498ec6) (w 0x1aee3df862689cb 0x189a36ec7c30c4d 0x1f740ec46278f82 0xa7e3ee829e83b3))) (q (q (w 0x1d52272c7dd09c9 0x1ee43d246df8f72 0x1a263dc86888dc3 0x1d5a054c7b90151) (w 0x1e3c3bb46e58f1e 0x1ab63c786ac8dcf 0x1caa358c78f0d61 0x1f1c3a947098fa2)) (q (w 0x1ae63e386b88e57 0x1c1a35dc7c70d75 0x1d0437c47078e82 0x863a080208df3) (w 0x1eb20b8c74102e1 0x1f2434c47418f92 0x1a9e3e586a68d33 0x19fa3a2c7cb0e89))))) (q (q (q (q (w 0x1f2c533467f8f96 0x1d363e2874c8ea7 0x1b0235fc7c50d7d 0x1f1437546c18f8a) (w 0x1e3c180068dd7 0x1122042c7830109 0x1ccc35544498f06 0x1b5639986d48d57)) (q (w 0x104e23f83ef0825 0x105a399c813001d 0x121c20a4417890e 0x10662438418882b) (w 0x3a3aac81308a1 0x1fc400747579016 0x1dde413800e8ec7 0x3a3bdc81b001d))) (q (q (w 0x207c00747838fda 0x1e963fe800e8f1f 0x3a3d6c7e9001d 0x205c00747b99046) (w 0x1f0631e8a7c8f7f 0x11423e1c35714dd 0xa2a3e2c8e504c2 0x170c10147c7940e)) (q (w 0x19ec34286e90ebe 0x1ba616a830a8407 0x217a3e4c2d50619 0x1d7a3e5c84903ee) (w 0x192c27684f50c72 0x4c41a147d18ca2 0xb141658a130132 0xb6c34242c58696)))) (q (q (q (w 0xedc1a347dd85b2 0x281e4a2871e8fdb 0x299e16a87c905da 0x1522537c3570d6d) (w 0x5ec0804a7d894a 0x21d4438896296cf 0x2dae19482fe96d3 0x8841854b6d86c2)) (q (w 0x7cc1244b6f85ba 0x1ac24a86ac96e3 0x2dd62cc862a96e7 0x29ca5bbcaab0219) (w 0x2b5a5bcc1090e3a 0x9344b14b7b843a 0x2dbe1c68b6e96fb 0xde45bfc50d0ce9))) (q (q (w 0x2dee1108b7a9703 0x2e0e55289e10485 0x18b25c2c2b90799 0x1bfc12a4b878b32) (w 0x10a25c4c5b1000e 0x1b7c3644b8b8dbe 0x2e3e10282fc971b 0x2e4604287b50be5)) (q (w 0x2e4e39b89451319 0x9da5cac89112b1 0x9125cbc2bb00d6 0x14456b4b998096) (w 0x4325cdc10d020e 0x275a5cec051033e 0x1f825cfc5110a32 0x167c30b4ba18e56)))))))) (q (q (q (q (q (q (q (w 0x152c2bc4ba38bb6 0x2e925d3c225174b 0x104a5d4c2250b1e 0x12f23a6c6930e9a) (w 0x2eb63328bab935a 0xbf25d7c3f30abd 0xc8c3184bb18646 0x2ed63218a5a9767)) (q (w 0x8c25dbc02f13e1 0x2ee618e82ab03b6 0x12fc5ddc76f0d85 0x2efe45f8450977b) (w 0x2f060d0819310b9 0xc745e1c18101fd 0x2f1e10d8bc58632 0xc7406280ed0211))) (q (q (w 0x91c0f1821b0602 0x7cc2ae4bc98492 0x2f3645484509797 0x2f3e321838114b5) (w 0x1d425e8c79d0abd 0x2f562af8bd38f2a 0x19f43b34bd78852 0x163c2ae4bd9892e)) (q (w 0x8cc1ea4bdb8a96 0xe241c5869297bb 0x2f860f7871297bf 0x15fa5f1c6e10e2d) (w 0x103e2078be58bda 0x1a12347c68f12fd 0x1bd41244be781e2 0x2cfe0f78b3e97d3)))) (q (q (q (w 0x11425f5c5891231 0xc943164bed91ca 0x2fc6444888517df 0x2fce10d80ed063d) (w 0xfac1f283ab1565 0x17b43394bf5864a 0xe0455d4bf786f2 0x2fee4fc82ea97f3)) (q (w 0x19a21ffc3ff1641 0x135c55a4395872a 0x3b41bc8aec9643 0x2ffe10287b897fb) (w 0x11421d5c3ab1505 0x14641ca4c0190ee 0xfc43dd43958c86 0x120c24086649807))) (q (q (w 0xafc0ce83d2980b 0xadc1be83cc980f 0x62c1bf83ce9813 0x12c00f82489817) (w 0x11f4240853a981b 0xdac1b6884a981f 0x304e19082fe9823 0x305601d80390215)) (q (w 0xf3a60bc3811709 0x3944f84c198336 0x306e19082fc93e3 0x1d7a60ec1e90ab9) (w 0xe5c3574c1f8fba 0xde43394c218732 0x30962ea8bcc9847 0x2562613c5d71129))))) (q (q (q (q (w 0x6440864959922a 0x12742a2419180a2 0x30a62ee8bec8a8b 0x11424acc5d712b1) (w 0x17b42dc4c2b923a 0x30be1d68318985b 0x91a618c38f0619 0x74c1234bf397e6)) (q (w 0x7e41244c338492 0x2fcc0854c358096 0x30de0ce869297e7 0x30e61858b7b0619) (w 0xf923b0c04b0ec1 0xeae19083eb0756 0x300261dc76f0981 0x20644eb4c3d8bba))) (q (q (w 0x307261fc91311f2 0x2a8c3fd4c1d8a9e 0x11f424085329547 0x83410487f49883) (w 0x15c2154c438422 0x311e0b38336988b 0x31261af835d1095 0x42a343c68709ed)) (q (w 0x224a625c18d01e6 0xf52626c85d06d2 0x275a627c2bf033a 0x275a628c81511ee) (w 0x1eaa629c82511fe 0xb0a224c5cb0892 0xb7455242c38e1e 0x1c3e0f3867e8b97)))) (q (q (q (w 0x1bec35747ab8d5e 0xadc1c483cc98ab 0x62c1c583ce98af 0x1a1262ccc5713ae) (w 0x19c262dc75f0a9e 0x3cc6184c5d8bf2 0x8ac1224c3185ba 0x3186149875c98bf)) (q (w 0x90a0b0c161066d 0x1522631c29b0526 0x5841e74c65891a 0xb2c521416186fe) (w 0x2f2a633c3e507d6 0x313c62c4c698a9a 0x1ade16586b698b3 0x3142635c2b91531))) (q (q (w 0x93c35c4c51921e 0xe3c1c6869298db 0xc941d683e4871b 0x31be39587d2871f) (w 0xb745da89af1321 0xc8c1804c718722 0x21341b1888298e7 0x224c1b1885c98eb)) (q (w 0x31e6373872498ef 0x1d92633c35d18cd 0xcdc2d6812f0daa 0xcdc06186d5866a) (w 0x128426b854898f7 0x8be156822e98fb 0x2f2a63fc5850afe 0xd741f54bcb8b8a)))))) (q (q (q (q (q (w 0x261c5134c81859a 0x8341b48bb09907 0x86c0f18240990b 0x3b4062831d18e6) (w 0x321e191810b021a 0x26dc25e840f0cc9 0x261c175440f8ede 0x1992645c64b1913)) (q (w 0x1f543254c8d8a2a 0x2f2c2e28c8f92be 0x32061948c809923 0x324e166836307cd) (w 0x7bc38b86951539 0xfcc2b34c95931a 0x325e2c884110852 0x2ec417f820513e1))) (q (q (w 0x12f4585842a93e3 0x1524286848d1933 0xca46334c9b8a86 0x27364e6865098cf) (w 0x2ce6167849f1671 0x32763d386e70979 0x12f264fc2250af2 0x327c3128aa518f2)) (q (w 0x1b9c25f4c798b22 0x7cc55b4c9f8e4a 0xb7c170867e9943 0x3d407889629947) (w 0x1d7c28e8692994b 0xac424686188a3b 0x31a2653c2490856 0x188c3334c698b7e)))) (q (q (q (w 0x12c066810c9953 0x13e424e85489957 0x32be3708722995b 0x32c61128aa50af6) (w 0x2bb2659c4a10875 0xca43174bb99772 0x1eae0fa87aa996b 0x32de16a83870619)) (q (w 0x105a65cc3250c5d 0x105e31585990b4a 0x32ee15281df04d1 0x1c4c1ea801716ed) (w 0xab4339401781a2 0x63c1e74b778556 0x1f4a65fc385197b 0x18f446346bb8d76))) (q (q (w 0x2cec29b4cc1916a 0x33162eb86549987 0x330e46a84c51985 0x2362560cac107a9) (w 0x331e10d82250b0a 0x26a2664c965048d 0x1b7c3c549a991a6 0xde457688b48f17)) (q (w 0x42c1e580ed01ee 0x1bdc37986cb0e72 0x2ae40854ccb8492 0x164c02b8ab98492) (w 0x333e27d8656999b 0x1e9a3bfc32b0efd 0x104463c4cd18dce 0x334e0ca810698f3))))) (q (q (q (q (w 0x13024a9c8d312a5 0x134c3154cd59776 0x336626988ce99af 0x336e25f8bbb020d) (w 0x33764698a470ca9 0x1c4266fc4cf0c5d 0x281c1754ce18f76 0x7dc11282d50616)) (q (w 0xcac436889f19c7 0x339e0bc852699cb 0x53454b83f31305 0x252c2dd88cb030e) (w 0x260e3078548829b 0x221c1b882b9029a 0x18a42c5894b1196 0x235c44f81f709f6))) (q (q (w 0x21b44a588d314c6 0x2a5c2378a38829b 0x195c469814d05ee 0x30ea0a6c4fb1296) (w 0x26a40a64a398822 0x32820a6ccdf1296 0x133c31549a98572 0x260a0a6c14d14c7)) (q (w 0x337c329865707be 0x133c315814d09f6 0xf7e3738718829b 0x18ac436859319b1) (w 0x15a42f2888699d3 0x33122f2c1e303de 0x33b64288ceb86ce 0x1b2c26988cf0d9a)))) (q (q (q (w 0x53446a82ef0e32 0xb54196883313d6 0x227c2f28bef116a 0x235c4e7886d0652) (w 0x33c67645e599d2 0xca4419889f0bca 0x33a446b89cf065a 0x233c2c8886c8bcb)) (q (w 0x179666b85e511b2 0x142441980cf10a1 0x14c426149cf89aa 0x1b2c373842b0216) (w 0xc3c39187250dbe 0x33a6266841101ee 0x33b6187871d0211 0x21b4112805719d1))) (q (q (w 0x233c316832d1066 0xb542f2814d11aa 0x2fbc45a8ac3113e 0x86c2c245e599ae) (w 0x33be16a8ced19d3 0x273c0678a4910a1 0x233c20a805719de 0x22d440080f709a6)) (q (w 0x1314561889f17de 0x21b419688330c56 0x17962f288d90c5a 0x19c24e7cc9d0ae9) (w 0x8d42bc4a498bda 0x1b7c370855f0852 0x8d63b887750f2a 0x233c179899f0d99))))))) (q (q (q (q (q (q (w 0x167c2d2886d1652 0x227c4288887019e 0x23541b0836706ca 0x2b3c41985e5029a) (w 0x6841ea45e599ba 0x2b1e2698ac6993b 0xbb24c5c2d51315 0x1a2c3a44cef93f2)) (q (w 0x33c628686708e93 0x1492679c9690f91 0x19c467ac673030a 0x33e6208857499ef) (w 0x1e1467dc76f0979 0x33fe4bc883299fb 0x8d62c6854b0469 0x25b4508ca110ce5))) (q (q (w 0xde41c3871111ba 0x235c2a58ce51316 0x1644112862b0b3e 0xc9c436889f116a) (w 0x13542f288cb0656 0x13545ba4ce592f2 0x18aa672cce511b2 0x340e2d28d0189ba)) (q (w 0x3312672cce5119e 0x26c62cf85d71362 0x291c31584a90ca5 0x3dc55c4a4791a6) (w 0xdac44382b903e6 0x233c266805719ba 0x684523858b0b4a 0x53446a8ce51066)))) (q (q (q (w 0x235c45a85e51196 0x1794672832f1362 0x1a7439a49b190da 0x43234ec4c91312) (w 0x1c6c34d82f30476 0x214429b80cf0f22 0x1954329836f09ce 0x68415c88870bbe)) (q (w 0x53446a8ce51066 0x2f6a11dc5e51196 0x235c2dd8a4783ee 0x139c55cca8f0ca6) (w 0x1cf43ca878d0a6e 0x132411d83d50e6e 0x339441981a11676 0x232c0a688d50cbe))) (q (q (w 0x33c3664bdb8bca 0x227c5ed886c9a0b 0x180a683c9b10646 0xa8e30f86150546) (w 0x34262cf856708ce 0x164c5608b3b0475 0x339441981a100ae 0x232c0a688d50cbe)) (q (w 0x7dc5ba84c50bca 0x159a11dcb7519b2 0x342e2eb8cd98956 0x16645ba823b11ae) (w 0x227c4368d0711b2 0x160a11dc9b10646 0x17f43398313082a 0x53467b43138b32))))) (q (q (q (q (w 0x152c4b685749a0f 0x2a3c55c88d70f26 0x341c2f685f912a6 0x23644a9c5910822) (w 0x21b4400841b0626 0x23744d88323113e 0x169466b423b8476 0x8ee11d88cf0627)) (q (w 0x23645ed895311b9 0x8ec316859910da 0x8ec31784d3119e 0x235c0f98cca92a7) (w 0x167c46780570572 0x18b4269886d0b16 0x235426481a10c5e 0x227c1b588871363))) (q (q (w 0x8ec0a68cdd12a6 0x17944658ce51066 0x3dc26484be829b 0x179606d82fe8477) (w 0xf524a9c64113ad 0xfdc3ee4ab98346 0x332e1b7865a97b7 0x235a66ec96d0e9d)) (q (w 0x18fc4a94ce583ee 0x341e1b682fe92a7 0x1ba5dbc205176d 0x14ea686c6990d4a) (w 0x13544198b3b0342 0x14ea687c4c511aa 0x26ac25e49c99392 0x344e39c83d49a23)))) (q (q (q (w 0x1f22677ccef1311 0x2acc1f149d993b2 0xe3c1d681a91a2b 0x3344261438f864a) (w 0x34660f183029a2f 0x7dc44f835d1835 0x2f2c2ae888703c6 0x261268dc14d11b6)) (q (w 0x15aa68eca7f070e 0x13f4428456b8b3e 0x31406783f30972 0x25143ca82f30abe) (w 0x227c0fb82450de2 0x347e267862f0646 0xe7a690c9ad0985 0x329a691c5150a2e))) (q (q (w 0x167c2ba85db0bda 0x275c15c8551110e 0x1a5436f8b17181a 0x1b0c364876f12da) (w 0xfdc00f810d11ae 0x68407a8ca5003a 0x131c3ff88cd11a2 0x164424a848f0822)) (q (w 0x7610f82230842 0x20cc00fc3270639 0x3b411288b50436 0x227c191831c981b) (w 0x1d6434d810d01a2 0x15c652801d0852 0x23440768c0d0342 0x104426387ff119a)))))) (q (q (q (q (q (w 0x88c10d8591092a 0x7611288b5043e 0x684606ccd50215 0x329e02b8411098e) (w 0x349620884c719a9 0x2c54693c5a90be9 0x1b843f08d1b0aea 0x1dd44d5839b0f2a)) (q (w 0x130c3db87310ee2 0x634298868d0d66 0x235c2a58d250216 0x1ffc46884951536) (w 0x15c2c88411098e 0x88c65388cb064a 0x53446d8225116a 0x10ac61d874e8737))) (q (q (w 0x164420884c70736 0x348458a439b80ae 0x1cc631186488a63 0x78c2ae87990ca1) (w 0xcac31a4d1b98e6 0x38c10683008c6b 0x27c61b489f09a43 0x3f2692c59911b1)) (q (w 0x2c1c53f40fd817e 0x26d64da857a960f 0x264a522ca4514fd 0x1f3c3264d29832a) (w 0x236c46e86371986 0x2aac0854cc3829a 0x1c6c1754d2b879e 0x34be4db8b149a5b)))) (q (q (q (w 0x31624e2c9c50c99 0x199462cca7f0b52 0x1b1c4db89730e72 0x34c631b86c30d8a) (w 0x2d761798b5d05d9 0x1cfc4b98c591919 0x1e143c88787136e 0x79c35c4c598c6e)) (q (w 0x3445ef86850fba 0x227c1e78c4f0192 0x1f943f08c850e7e 0x16b4646888711ae) (w 0x16a42e085bd0b56 0x6843ff88cd11a2 0x16ae0a688db0c6e 0x1ae61c4838b13ad))) (q (q (w 0x32166888739079e 0x7dc2b18a77191d 0xa640c5839e94ef 0x91c62783d5079a) (w 0x34ce3ee87ba9a23 0x345269ac5bd0ebd 0x34560dc81a90752 0xc6a69bc4cf1985)) (q (w 0xf8c5598d3982ea 0x21442798d37075a 0x236c46988011a2a 0x133c46a8325029a) (w 0x19d269dc1871972 0x34dc69c8d3d8a4a 0xf641b1885109e6 0xc940a688db1a76))))) (q (q (q (q (w 0x61c65c84cf11aa 0x32e42678d3c87b3 0x324269dc3251a72 0x235c46c8d3d8a96) (w 0x18dc54d859910da 0x2fbc2c5814d11b6 0xeb469d4d3f864a 0xf644438d3f11ba)) (q (w 0x34ee3058a1687b3 0x23746a0c3ad07d2 0xf641928bef1a7e 0xeb416683e89a7f) (w 0x214427981951a6e 0x34fc4438bf506c6 0x133c41988d507b2 0x20041928cb9159e))) (q (q (w 0xf660a688db11a6 0x344639f86f91a21 0x19fc3ee80c905d9 0x114269bc6af0d26) (w 0x234c2678cad1696 0x167c6728ac09a7f 0x2c3c46c4ce58b16 0x1bcc12382231a87)) (q (w 0x350a6a2c3d50e72 0x233c6a28d478b22 0x339431584d3082a 0x35161ec88cb1002) (w 0x1aa429e846300e1 0x329434284950d5a 0x351c5608c3303de 0x105446780c9019e)))) (q (q (q (w 0x134c00b810d0216 0x33946a2862b098a 0x20043ff88cd11a2 0x1e3439c86f30d8e) (w 0x232c0d083d50e7a 0x329c46c446387b2 0x7d465286ad961e 0x1ffc46688d103ce)) (q (w 0x351e06887dc9a8b 0x25146a4c2f305d6 0x1a4c1e787371a97 0x236465380f5073e) (w 0x234420a8d45161e 0xc1440087ff119a 0xafc15b81a10cbe 0xc4c467805708c6))) (q (q (w 0x15726a2c3d91196 0x25b43ca85751a4e 0xf3c3db87350e6e 0x104407a839f0d1a) (w 0x6843ff88d1194e 0x236446b81f70a96 0x35142c585990b3e 0x15c23182b7057e)) (q (w 0xf64465865f060a 0x2354231c313119e 0x25ec419862b099e 0x2b4656882f29a8b) (w 0x32926a6c0cf0326 0x924631821f057e 0x1a542ba85790216 0x1c6438b896d0d96))))))))) (q (q (q (q (q (q (q (q (w 0x141c4a84d4f8e22 0x12f41f9850d0972 0x234c37286e70852 0x16a463185f492a3) (w 0x1bdc3cd85750aba 0x1f743d889510f4e 0x3140688d4f05d6 0x1ffc46688d115a2)) (q (w 0x2144208854b0cbe 0x15c0fb84cb1a9a 0x13f453e8b2492a3 0x25440d088d51a7e) (w 0x20042658d4d10a2 0x15c1ec88cb11a6 0x25ec4198313119e 0x7dc2cc88d90b16))) (q (q (w 0x18a46a2859f11ae 0x21b269fc86d1a8a 0x18bc26788d508c6 0x235a231c97b1066) (w 0x18a446788d912a2 0xc4c2cc859f0b16 0x20cc1ec88cb1a8a 0x34fc0c3886d12f6)) (q (w 0x8d4260446388c6 0x34465284b907e6 0x339456882bf018a 0x133c3ff88cd11a2) (w 0x353442884fd0822 0x167c46b81f70996 0x61c64d495180ae 0x353442884fd12a2)))) (q (q (q (w 0x87c11184cb0822 0x235c0fb854b1a3e 0x232c267862b0b3e 0x25ec419805707b2) (w 0x236418988cf0b22 0x329416c82ea92a3 0x3442088ca71a9e 0xafc0fb854b15a2)) (q (w 0x167c67288d7056e 0x1ffc46688d10c56 0x68446c859100ae 0x235426683d91196) (w 0x233c4bd883312a2 0x2c1c2bc4c9b8626 0x3446428add0b56 0x43400e849501e2))) (q (q (w 0x34c44288d0f0216 0x13bc279841118b2 0x326c6618b3b09d2 0x254446a81a1099a) (w 0x233446888d90b22 0x232c23188dd0ffe 0x15c0a688db07b2 0x25ec4198313119e)) (q (w 0x16ae2f68c8c803b 0xac43e6861d136e 0x254631b8a9914fe 0x17b41ea89a71919) (w 0x16ec30f86150562 0x3164687848d12a2 0x68466184e909de 0x166431584cf11aa))))) (q (q (q (q (w 0x1ffc46688d1003a 0x237431b897b1066 0x236c1ec88cb08c6 0x130200ec86d029a) (w 0x133c46a43d98822 0x304c5db8c1a88c7 0xc724a8c88706ba 0xe6e10d839b01da)) (q (w 0xf3c15b8d230a6d 0x1cfc688878d189e 0xe6c2bc87a90f4e 0x21442798cc30cbe) (w 0x6844d8888713e2 0x20cc46a80570822 0x1ffc468897b099e 0x162c182814d11b6))) (q (q (w 0x233c436862f098a 0x166446c854b0b4a 0xc8c54d88d712e2 0x2542428c01d113e) (w 0x15e43d087951796 0x152c46784110736 0x21b42c5814d11b6 0x25c42cc88d90b4a)) (q (w 0x227c1918a9b11ae 0x118c42888cb003a 0x7444f83230c5e 0x7444f832319fe) (w 0x145c28789d6803b 0x214667e85328737 0x2ae24a8c9730ee1 0x165c31849b1857e)))) (q (q (q (w 0x2ae62cc863093e3 0xe0c56ec1a313ad 0x2c1e1e683d5197e 0x152c5dbcb7511b1) (w 0x155c3254c1b8abe 0x31660a688db0c42 0x31642ae86470f75 0x191e60d814d11b6)) (q (w 0x89454e841d0af1 0x1a442ab8bb718b3 0x1f4c26a8c1b0c8e 0x25244b6869512be) (w 0x7dc4c587110e2e 0xb540a688db0b26 0x18aa2abc01d116a 0x2ede2cf864789aa))) (q (q (w 0xcac44f855711ae 0x2c522abc83319fe 0x1f84296c64d0a5a 0x18dc38f872112e6) (w 0x26dc3e9852c9837 0x8cc17587111292 0x18dc16a8c1b0616 0xc2c11982ea8a5b)) (q (w 0x1184274875e9837 0x1932642c64d0c96 0x330e2748c9b8c76 0xfcc672c4e70971) (w 0x2c5c4a8864c99ff 0x2f4c21249518c76 0x155c4364bd38ab6 0x343e4b9864a8aaf)))))) (q (q (q (q (q (w 0xf32688c0dd0971 0x1cfc38d87271836 0x34044674c1b85aa 0x1122680c8330aae) (w 0x263423085ef09be 0x19343338b151316 0x1f643f289450c96 0xb543748c1b0e3e)) (q (w 0x347e11283870c6e 0x155c46785a51a01 0x3406311864a8aaf 0x1abc698cca3061d) (w 0x7e40f482bf15ae 0x1c9c37c8245048e 0x284269fc3850706 0xe1c46e8d3f0f52))) (q (q (w 0x1ffc46688d106f2 0x15c00e88b5044a 0x2b4a508c54b0aae 0x7445a82250f52) (w 0x233c2cf88d70a96 0x258a69fc58b0b4a 0xb8407981f9056e 0xc44122824705be)) (q (w 0x1c9c37c8c070616 0x15c5088d3f0e7e 0x16942cf88cf11ae 0x1ffc46688d1044a) (w 0x162c2ab801d116a 0xb7e1b4899681e7 0xc42079c0f31a49 0x331c3ffc24713c2)))) (q (q (q (w 0x106c400841501ee 0x155c45a80f300ae 0x3dc35648cd803a 0x18ac267841511aa) (w 0x2004466838711ba 0x3cc2ab801d116a 0x26bc18846ad8836 0x18dc1c388cd8cce)) (q (w 0x15fc46e821b0bda 0x105407b8b0f0b0a 0x22d40a688db1002 0x164446c8557003a) (w 0x1ab620d80f30d5a 0x234633489e70a6d 0x2c3c3b783d911b1 0xf2446e810b0d86))) (q (q (w 0x22d407b8057070e 0xf262ab84cb003a 0x22d407b8ca708c5 0x350c1ecc557003a) (w 0x86c46644638c56 0x23642bf85850bda 0x155c07b862b07b2 0x237431b801d116a)) (q (w 0x200420a83c908c6 0x236c07986ad0836 0x1a6c3f2414d829a 0xf260d08a5b0216) (w 0x2c405989fd18f9 0x10cc21c802700c2 0x335a058c4d70942 0x3ce0a688cf01e6))))) (q (q (q (q (w 0x15e20a6c599161d 0x1c9c370830f0c4a 0xf6626087790eea 0x3dc26584638822) (w 0x233c466c5910d5b 0x7445a82250aae 0x2e1c46c48cf8626 0xb5444f8329119e)) (q (w 0x3cc465801d116a 0x200420a8ce881e7 0x27f646788d9158e 0x3cc4fe8c9f061d) (w 0x3dc53188d50992 0x762ab801d116a 0x3ce110821d12c5 0x105400e8b0f1675))) (q (q (w 0x23644008a63158e 0x13bc3a9401d919e 0x166400e455789d2 0x2b5200ec8cf11b2) (w 0x2ef408548019342 0x275a467c18d0a2e 0x16a434349a18bde 0x2c5433384df08c2)) (q (w 0x25cc3f08a7f0c9a 0x299c38f8721019e 0xb5431b80f71322 0x221c2e288d693fb) (w 0x7600e886c91af 0x18ec4eb85c90581 0x1c2c32686510c72 0x17043254a118d32)))) (q (q (q (w 0x1d941608b3b8c72 0x1c2c50884e909de 0xe0c1c2868d0d32 0x284631189908e17) (w 0x2c3a603c4110979 0x173c32a4ca78b2a 0x6e40d48098998f 0x142c2ee865a99d3)) (q (w 0x34fe2ca85669a4b 0x1c326a1c1ed0d09 0x18942af470d8cfe 0x32c1764d4585d6) (w 0x354637586929a9f 0x354e33d874307f1 0x192c27684f51a69 0x188c16c8a710d0a))) (q (q (w 0xbcc17580cb01a6 0x326e2768c9a9a6b 0x316a6aacadf1455 0x144429b4c5b8a9a) (w 0x10545874d5789d6 0x18e42de864a9ab3 0xb6c06482ee9ab7 0x174412f4d5d83ee)) (q (w 0x22140f7886a84bf 0x2a944c888429abf 0x358e10482fc9ac3 0xf1604a80970789) (w 0x78615382ab03c1 0x359602b84cd0219 0x2eb20b9c1730d79 0x131c28a89cf0c42))))))) (q (q (q (q (q (q (w 0xcc00746bd8822 0x216e42d84509acf 0x25144b9873105d5 0x35a631b8afe8e63) (w 0x9da6b5c4f31389 0x2a14326409d813a 0x1622542c2dd154a 0x1340864d6d8bee)) (q (w 0x5ec07f4d6f81a2 0x35c60d08d6482f7 0x19d26b9c5b30c05 0x26452183e902f2) (w 0x122c244867082f3 0x35de1b482fa9aeb 0x308435785190cd1 0x35ee30086729af3))) (q (q (w 0xe841f14d7d875e 0x36061af8c129aff 0x27a26c1c4f31051 0xd5400e8bcf0702) (w 0x36161a982fe93d3 0x726c3c3911769 0x17c43334d898c7a 0x5ec18d4d8b8712)) (q (w 0x14f43e786509b1b 0x363e075800e8f9f 0x364602180450639 0x1f3a6c4cd890c95) (w 0x15d23e7c4f30336 0x3ac3d64cd199a2 0x213c1b188849b27 0x3dc68b85749b2b)))) (q (q (q (w 0x17b46784d978822 0x36662ba84c319e3 0x33a23cdc6e70f35 0x366e1f583e3075e) (w 0x1304313c6e70c4d 0x367e07b84111b3b 0x19ca6c4c3531b11 0x3943bd4da1876e)) (q (w 0x25bc2ba4da390be 0x187c6b9861c9b4b 0x11ac05c84a69ae7 0x19926d3c6170c3a) (w 0x16ec5a14da98c6e 0xc740c083189687 0x36ae28a84bc8303 0x36b61fa83f71299))) (q (q (w 0x2b2a6d7c4950859 0x356c6424db186d2 0x16342a58ad29b67 0x1dce3b984c29b6b) (w 0x14f26dbc4950a75 0x2e926dcc4950346 0x142c32c4ba58b1a 0x8626dec3671b77)) (q (w 0xc6210cc34f1b1a 0x11c20a4d8d8742 0x8661d08218882b 0x2f326dfc0b908f1) (w 0x16342ae4dc18a0a 0x1a6c0834dc38a96 0x371e49084509b8b 0x10442658cd5020d))))) (q (q (q (q (w 0xfdc100855e99ab 0x15402789629b93 0x233611288cc92c7 0x2a1631e837b1509) (w 0x1c3a57ccaf90dd1 0x1c3e17682eb01a6 0x334a37ac6f5153d 0x19526e5c0f70992)) (q (w 0x5406a4dcd8baa 0x2e365c6810a9b9f 0x46a6e8c6f90485 0x1b726e9c0ed030e) (w 0x375e4c88dd58e4e 0x1dda6ecc1df0461 0x376e1ab815d00f2 0x114220cc0470831))) (q (q (w 0x22442284ddd91a6 0x309e2ef8c269bbf 0x34fa624cc4918e9 0x177c5ca4c758bae) (w 0x1ade1b186b6972b 0x2e8a1ffc5d907fd 0x11c20b4ba3859a 0x2c62d280b0882f)) (q (w 0x2da2507cd91141d 0x6645b94b698fde 0x314e48f8c5296e7 0x354a1c7c363071d) (w 0x12045cf4d3f87da 0x2d1e2408b46973f 0x329228ec4810a39 0xf40794ca58076)))) (q (q (q (w 0xe6e240839a81e7 0x348a68ac3631a29 0x132c6cb4d238902 0x365e1f68dac9aa7) (w 0x1a7264ac2d51929 0x164462c469d8a2a 0x5e66ba817898b3 0x16e2684c5d91a11)) (q (w 0x36b613085d10bee 0x37862f085d11855 0x1ea26f1c6e50849 0x2f8c2bc4de59a5a) (w 0x379e2a5822515aa 0x379a6f4c7270f39 0xd5c1a04de78b1e 0x316662c855e9bd7))) (q (q (w 0x1c8c3ca86950dc2 0xb54112830f0e3e 0x2dc26f6c1f70a96 0x29e45524b718b26) (w 0x1e8c39387e11bdf 0x8942c785790f52 0xde433a4df18a96 0x69637181a49be7)) (q (w 0x1b8e2ec85cd1855 0x37d60fa81e70d09 0xf3a6fbc4cf1971 0x351c6d94df99376) (w 0x25144b982f305d6 0x170c27489d69a8f 0x18dc6ad8a7f0c9a 0x37f627786509bf7)))))) (q (q (q (q (q (w 0x34bc39a4dff8b86 0x163c6484d2f9312 0x38062a5886b110a 0x380e49783871185) (w 0x3816102820b0f49 0x3494703c5cf177d 0x17747034e098caa 0x38360be81349c17)) (q (w 0x1784707c5d1177d 0x384e2da833e9c23 0x1e92707c4731c1d 0x544145828d03ba) (w 0x193a0a8c0e7059a 0x54270acb19130e 0x18f470a41519c1e 0x381e2398e069c1f))) (q (q (w 0xd1445a8c831631 0x3140a581e309ce 0x141c5df4b19913a 0x385628488c69907) (w 0x2cdc4644b199632 0x17140fe8e0e9c2f 0x230c2e6856c9c1f 0x231c1a288b51c1e)) (q (w 0x2c6428484b71906 0x22140a580c509ce 0x52e074889d02a2 0x230a58cce070ca9) (w 0x99c2b588b51c1e 0x39c25b87a503ba 0x54444280c509ce 0x231c074889d0296)))) (q (q (q (w 0x129a0a5cb191906 0x54630d86170b4a 0x169445d8d6510d5 0x284c1328342896f) (w 0x78c1428d5e9633 0x359412d8d5e9acb 0x289c3ec871b05d6 0x320c58c88b505ae)) (q (w 0x51c0a781b909ce 0x22fc67481a91506 0xcfa0a3ce150ffa 0x22d20a7ca1304ca) (w 0x22fc51387b31c2e 0x174414342658ffa 0xbac442824b03c6 0x330416b8aa7066a))) (q (q (w 0x1c6c3e68729116a 0x18dc52d4b198fb2 0x2c6459b88c91acb 0x22fc13287cd136e) (w 0x230432284e70ffa 0xde470a8c8309fa 0x51e0a3886b07ce 0x290c5a5426585a2)) (q (w 0x2c663fe88bf1192 0x162c2c88a871189 0x15c12082490436 0xc4c56788bb1062) (w 0xb3437c8d5f10d6 0x1ecc0a387d90562 0x139c64182651632 0xcb405841479c2a))))) (q (q (q (q (w 0x26dc52d426595ea 0x22740a58b6a9633 0xb445214147828e 0x22ea0a5c3eb07ca) (w 0x2143da4b6b80ae 0x67c028810a9907 0x19a414e86649c0f 0x52c0d48a829c2b)) (q (w 0x17e433b4e179b36 0x386e2e786589c33 0x16ec2e2856d1185 0x263438b870504ee) (w 0xca444e8d5f05ae 0xac44358e1b118e 0x22d444283e707ca 0x19c098817d177e))) (q (q (w 0x574016802b02ae 0x53c09a456d828e 0x1ff404c814702ae 0x1fc2b68bbf117e) (w 0x186a0a7c14702ba 0x167c2b3456d855e 0x171470fc8c31c3b 0x357c38b870504ee)) (q (w 0x21ac194889d154e 0x4d40be83e70562 0x11c40338157110a 0x51c0ae814f08ee) (w 0x11dc6de88c7116a 0x38860a7814702ba 0x264131c2630f49 0x22fc7108a130262)))) (q (q (q (w 0x57403d81570ffa 0xf820a7c14f028e 0xf8650981311506 0x1ff445f8a8307d5) (w 0x38840be83e49c43 0x53e0a38157029e 0x28262e281f31411 0x11dc6de88c71c3e)) (q (w 0x19c014807f08e2 0x21ac1f2817d02b2 0x22140a382b11506 0x385c4648643029e) (w 0x19e1f588bf0ffa 0x22d450983e10681 0x19e3fe88bf00ce 0x17140fe8a8905e5))) (q (q (w 0x2a26705865887c3 0x284c1f38a131331 0x1e924ccc7fd117e 0x2dc23d2c14f01ce) (w 0x17143e04e1780ae 0x387e43580c503e6 0x18345df840508f1 0x183633b8e190c0e)) (q (w 0x27d45ce84cd1175 0x167c2dd89d71062 0x1f0427484ef065a 0x93430688c90f66) (w 0x5240bf833904a2 0x22f43fd88b90246 0x1ff4541815f10d6 0x1c4439482d7117e)))))))) (q (q (q (q (q (q (q (w 0x25243e987190d96 0x52646080c505e6 0x1fc23884771c39 0x230c6af814902b2) (w 0x3304074889d1c3e 0x51c0058a89118e 0x266445a83e70f4a 0x2e442814f00ce)) (q (w 0x27ac12485911189 0x20c445d84cf00ae 0x1a5400580dd18fa 0x357c17988c30e2e) (w 0x231c074889d1c3e 0xf9c158886b1512 0x266445a80c5028e 0x180a005c885029e))) (q (q (w 0x186c30f856d0b32 0x1fc226847708da 0x1ca419b812302b2 0x227416b897f0e22) (w 0x3140a380e901ce 0x19c1ed8379029e 0x2c52188c90c86 0x266445a88bf0ffa)) (q (w 0x162c54088c48017 0x19e30d861f0bfa 0x4b42cd8d971175 0x116c2a589d7118a) (w 0x18742c585630aba 0x138403385eb0b66 0x22e42aa85c51c1e 0x231c44288bd0ff6)))) (q (q (q (w 0x17342fc861a80cf 0x7f40334149977e 0x1d405781491186 0x934127812302b2) (w 0x257c19a833704a2 0x25fc38887170e52 0x22d4660837905ae 0x1ff445f8b3707ce)) (q (w 0x2c168809b028e 0x19e7048885018a 0x5264a487d31455 0x2efa0a7c59f0c3d) (w 0xf84461814f0b9a 0x22140628075015e 0xb444648e09118e 0x2be44e80670016))) (q (q (w 0x44c011831300c5 0x1f72089c2d1017a 0xbcc1768c8503f6 0x1f943ef871b12e6) (w 0x23042d38d65029f 0x44c24f84a5177e 0x22e41f38379015e 0x2c16888bd0ff6)) (q (w 0x232431b8885018a 0x3824463889d00ce 0x2c16883eb01d2 0x26343ee8c8480cf) (w 0x53c38d897301a2 0x169c6b287e50fbe 0xcb444e8831177e 0xfac43583790652))))) (q (q (q (q (w 0x1fec45c88c107ce 0x1d41688885117a 0x2c0a3806702ba 0x149c4bb40af8c6e) (w 0x2c0a38089015e 0x386c5df40af8cbe 0x57403a80af118e 0x1d6005814700ce)) (q (w 0x2be4628e011185 0x1d44648b370269 0x2c044806702ae 0x2e0a387fd117e) (w 0x2a033c5b9177d 0x267414540759902 0x56409183390496 0x1f4c3888729059a))) (q (q (w 0xabc03340899292 0x133c2a181850132 0x92c3fe88bf0b76 0x1ca41f38379066a) (w 0xb5c062897f0e22 0x291c2c488c480cf 0xaac1578ba31186 0x150c20b81850132)) (q (w 0x19c3fe88bf099e 0x26dc4358a5b1182 0xde403e871712be 0xf9c52188c90e22) (w 0x22403987fd059a 0x227416b80c512fe 0x231c45a8cc100ea 0x22fc00581471476)))) (q (q (q (w 0x192c0f18b5a80cf 0xa9c4a487cd05d6 0xcdc04c872d0e52 0x48c16b837902fa) (w 0xb343fe88bf1926 0x231c03a889d1982 0x57403988b51476 0x51c03381570016)) (q (w 0x564708833c80cf 0x1ff445f8a1300e6 0x19c00582cd028e 0xa2a005c00b1926) (w 0x9641a181451c22 0x19426984b880cf 0x19401a826280cb 0x11bc1f183290426))) (q (q (w 0x51c7098bbf0bb2 0x2a0c03381b50372 0x1ff445f8ce90352 0x19600581450286) (w 0x22fc0d48a8307c5 0x230a03ac00b0ffa 0x2efc4628e011a12 0x232431b85fb0bfe)) (q (w 0x167c2cc80ae8113 0x232431b80890c2e 0x19432c88c71afa 0x6a45418067028e) (w 0x2c3fe88bf19d2 0x19e2cc858080cb 0x6e43fe88bf147d 0xa1a032c00b00ca)))))) (q (q (q (q (q (w 0x2265d185db0552 0xa1c55782a902a1 0x17fc1898da6815f 0x16ec52388c50b32) (w 0xbac38b895f015e 0x21ac04488c303ee 0x6a454181b919d2 0x2c0de88bf0ffa)) (q (w 0x22d44cb889d05ae 0x3304645408980ca 0xb5c2dd8657118e 0x10bc25340af916a) (w 0x15bc30f862b08ce 0x28a446181138b3e 0x330417589490fa6 0x357c0578659118e))) (q (q (w 0x227416b8089110a 0x2a0c0dc8147132e 0x6f445f87fd0352 0x2260058065116a) (w 0x50e38889b71919 0x17b430082eb1192 0x2bc66286171982 0x227410982d70b3e)) (q (w 0x78c45a88c10652 0x19403a808904de 0x22fc67481a91506 0x51c00581bd0ffa) (w 0x53e23384b8815f 0x169425b84a7018a 0x230430d86170c52 0x16ec6be88c90b56)))) (q (q (q (w 0x230441881b90c96 0x1c643658711136e 0x231c17589490fa6 0x3304702889d05ae) (w 0x22140f188b51476 0x19403a8089015e 0x22fc67481a91506 0x61c0da81bd0ffa)) (q (w 0xa2a032c1470016 0x230c2538e0100fa 0x185c463859f0b4a 0x1d632186590c36) (w 0x231c3258b190f99 0x231403a85bb0cae 0x6a4541814700ce 0xa9c1bc81bd1182))) (q (q (w 0x190c67482af0556 0x284c45a8a431192 0x2c0dc87fd00ca 0xe8c1a1400b917e) (w 0x1d61d3833e80cb 0x2efa044c0d30fb9 0x29c417640af8a0a 0xc2a0a3c94512e6)) (q (w 0x15457141518722 0x1954239865684a3 0xf344fc898a84c7 0xe8e26e8414854f) (w 0xf8606781930e25 0x2104217cc571bf5 0x1f9c41d88471056 0x68439c87d3106e))))) (q (q (q (q (w 0x1c4c4a4818f0346 0x37a4552445b85e6 0x347c474446d85aa 0x244c47c88c31256) (w 0x296c4604477915a 0x15b610282de896f 0x145420880f70a61 0x21fc435887d1056)) (q (w 0x1f1a298c87910e6 0x34ba2c0c28b0bc2 0xa0c2dc45ab8a2a 0x1f0c1e181e1055e) (w 0x284c530834502fa 0xd5c03e807308a2 0x1602141c25d001a 0xa0e141825d06ae))) (q (q (w 0x22dc2fdc2d51321 0x9741ab83448c1b 0x19640be82c68cb3 0xd5c368800d0506) (w 0x48418a8b668507 0xa8404c80b30232 0x1062150c17d016e 0xc5621d84350b3a)) (q (w 0x57232cc50708f1 0x278459e472d8a0e 0x291a3d2c387153e 0xc946c647c18f2a) (w 0x28a63cb855c9333 0x2a824cfc99f020d 0x1c5c4a4895f0fa6 0x24ac0fb88ae947f)))) (q (q (q (w 0x2a264f08a9e9503 0x28aa5adcab71061 0x10525b3c3cd12fa 0x19c44904b9d89ae) (w 0x16225d1c48b0912 0x291a684c4870916 0x1c7a6c6c1f714ea 0xb7455283350e12)) (q (w 0x2ec443b88bf06f6 0x291c4b0895a9bd3 0x381643b8e0183ee 0x342448c8de91152) (w 0x2454469863d0b76 0x16ec7024de98bb6 0xca417e4e05922a 0x3814708c8a91c1f))) (q (q (w 0x37a44728beb0bb6 0x9ac0ee81df04fa 0x113c24588d304da 0x24741258487012e) (w 0x122c243857e84db 0x37a62cc857e97d7 0x2464702c4870916 0x323e6478a469c33)) (q (w 0x245443b8bb11152 0x122c5b289210c6e 0x3bc1874e1b8912 0x122c5a440ef85c2) (w 0x291c7084b498912 0x387653f8ba29c23 0x22a418180eb0e65 0x38743ec871b1316))))))) (q (q (q (q (q (q (w 0x16ec70d8877117e 0x9ec136825d1c32 0x24742ed891504fa 0xd241948d6284f7) (w 0x9f459388a884fb 0x22fc53f87d90e36 0x21dc5a489211332 0x25f453f427d8b76)) (q (w 0xb4c59147339516 0x386604b808d1693 0x386e15c81ef04e9 0x32ec13e859f1c31) (w 0x2244227809704d2 0x2474136827b0bd6 0x386a136c44f0896 0x23944548a470e06))) (q (q (w 0x9d213dc34f06aa 0x9f638381f30572 0x266445f822515a5 0x1e744b6827d11ca) (w 0x2ba13ec54b0f26 0x22a44728bb11352 0x195c13e8a471c22 0x24642d2890304f6)) (q (w 0x16ec227858b1a12 0xca4169427d90ee 0x291c45482fd1646 0x1c0e43b8097011a) (w 0xac44cc8a9f117d 0x1e7437c8e191646 0x161c48c827b0e06 0x16ec43b81f304fa)))) (q (q (q (w 0x9ac1348cbb03ba 0x9b42ef8b9512b2 0x9a604b844f0496 0x1572135cb6305fd) (w 0x64c56d426d94ea 0xb541c3830a84f7 0x161e15e89d684fb 0x18dc6ee8b651241)) (q (w 0x1224225848b0c7a 0x2f3c4724703889e 0x22a41a8835d11a6 0x2c8c2cc8919148e) (w 0x1f343e989b70f2e 0x18dc64749a994fe 0x61c15f83d094eb 0xfd42678a93168e))) (q (q (w 0x2c54333855b0bde 0x26dc39f87971b16 0x29fc3e687d90fa6 0xd7446988e50702) (w 0x152c53a88a906a2 0x16642d289191206 0x26a4488861d0b16 0x203c242848b0c6e)) (q (w 0x16ec13f8ba311ea 0x29d45d1427f9bc2 0x304c46688be9353 0x2b3c41e81c901d2) (w 0x72604a808d0a52 0x240c0e484cf1221 0xca430e862f0b4a 0x121424582cd1902))))) (q (q (q (q (w 0x71a0e4c9a91152 0x133c2a08a9309fa 0x23424284890efe 0x25d45d841c7812a) (w 0xe1c6f848139026 0x244428a8813117e 0x26a44548411038e 0x71e5d181c911ca)) (q (w 0x10cc505840300c1 0x121c046848509a6 0x71c48185a50c6a 0x9120e3c9a91152) (w 0x16ec0e341c983ee 0x71c6f48918838f 0x122c2ef8de104fe 0x24620e3c877090e))) (q (q (w 0x2fbc45f8beb156e 0x122c30e82b105a6 0x16ec04b808d090a 0x224213fc89103e6) (w 0x2db2201c8bf1942 0xd8432b834516c6 0x22a42368a46890f 0xde41e183c5090e)) (q (w 0x166448c8097012a 0x36321e1c8bf1aea 0x23921e2c8a905aa 0xf1420184870572) (w 0x22fc48c8891012a 0xca41f143c58b32 0x100c15c88e506c2 0x363445444039122)))) (q (q (q (w 0xf1446982dd0806 0x166448c88bf0786 0x190c16b87ba8787 0xd1c1ad8132878b) (w 0x23921a3c095067e 0xd1c1bc83a1170a 0x1e7439f83c5003a 0x152c4548a470f26)) (q (w 0x9ac1a243479232 0x3fa135c3550cae 0x8540ed831d021e 0x2545d882ff005e) (w 0x43e191862f0aaa 0x8c40ed84ad0601 0x43c1b083c10632 0xd1c191862f04d6))) (q (q (w 0x16646ba89210786 0x22442f5827f0c22 0x113c2258555038e 0x9a42dd8097012a) (w 0x2fbc5a4410f90ee 0x71e2cf8097011a 0x240a134c2b90e65 0x134c41e826b919a)) (q (w 0x2b0c472427f89aa 0xb4a1a3c59f04d2 0x19dc316861d07b6 0x23424284890916) (w 0xb5464543c3812e 0x18dc1a388a903de 0x71c45f83c31242 0x176c371859f1122)))))) (q (q (q (q (q (w 0x113c087891512b2 0x2a4a087c8770b76 0x3a46c041c38386 0xd1e1a78654838f) (w 0xc420a8c2dd02a1 0x68c34643c3844a 0x100e0748994878b 0x2bda236c2b91939)) (q (w 0xae454f4487841a 0x16435186928913 0x18461aa82fe8bd7 0xbca31ac37b1831) (w 0x3f425f46a383de 0x1cce013806081fb 0x18524cac3871a5d 0x43c242848b0b3e))) (q (q (w 0xf3410d8cc89353 0x234c1e083810632 0x24841e38097012a 0x2541a88812812b) (w 0x163c4bd883d00ae 0xb4c15888771232 0x35d40468097078e 0x1214087848b0c36)) (q (w 0x1852046c9a9122a 0x2bcc481808d0b32 0x23608784850916 0x2b0204ac0ed0985) (w 0x25ec41e80570342 0xac44818cdf1222 0x185430d858b0b4a 0x122c04688a903ee)))) (q (q (q (w 0x26a448a810f090a 0x9fc317408d90ee 0x43c30a85991232 0x21dc45f848b090a) (w 0x65457e408d811a 0xd9c454885b05ae 0x1954227844b06c2 0x15c266821911a6)) (q (w 0x246441e88cd117e 0x169443b89030b32 0x43c04688e50c2a 0x25e4bc848b090a) (w 0x22fc2a587031921 0x25c48e427f919a 0x162c4d4891504fe 0x240c2cc891910ee))) (q (q (w 0xb3444886150b4a 0x1214087848b0c36 0x25e441e808d11ca 0x23346fb88be812f) (w 0x246404b891110ee 0x18542d289030b32 0x1214087808d11ca 0x136c0e1427f8916)) (q (w 0x25c488827f107a 0x2462046c08d11ca 0x21dc41e85a504d6 0xcb430a88bf1c0a) (w 0x43c242848b064a 0x146c2fa4097811a 0x16a46cb87b1097a 0x3724111821f0d0a))))) (q (q (w 0x15d46ae8a470abe 0x25b44a287950af2 0x92437786f10ede 0x22fc19188a903ee) (w 0x15c46684110996 0x21dc48c89030a96 0x162c2cc85a50562 0x121424586150c36)) (w 0x43c47a880f08f6 0x70e04689a9122a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14942159955973048942596),(5,869298094390616118),(11,26598766346968594762637317),(14,1523770),(15,100616455266454),(16,130868728892618215167950853),(44,9740205143287027277828),(45,9740205152083120300036),(48,83572548509828),(49,109961364447364),(50,7121289991997915218074),(51,15973802150),(58,1148524020469555370),(66,14942214005766452543494),(68,119988322805688494993874950),(70,1695928),(74,1540314091997560902),(75,1695937),(78,90673421332635070482382865),(84,128451320029296518781566984),(87,1139539363417735222),(88,123708548628632),(91,927846538478362758),(106,163418362088262686699541282820),(119,1396146123604959251),(121,1582191373794258791636246970105860),(126,846835010684047557072074768405),(127,10604445847),(128,12215107735),(135,1941711),(137,8707894650262691020944),(142,828748653367836808),(160,25942680003081725013854013281011702741382419578886),(161,1391682112034029665),(163,1878069770264682516),(164,1391682112235282477),(165,77076621928289072747643014),(166,17114652870),(167,990910679304741012),(168,1396185707433091110),(176,96725650673923516201844767),(184,130869688240410236721250326),(185,7600855791170697257094),(188,77076142272404161911980166),(189,10403119255),(192,101167352037535),(200,84628054184644544429195281),(210,1947304454500553425822304321011718),(225,1695769),(227,106115154485405),(228,89464348029142592689324040),(229,1008911880453062808),(231,169883070341212),(236,124825206662251983023669283),(240,105015105847459),(257,11419197076555677939049360733958707010131013451780),(265,125356406571173),(268,9334921798841802350744),(277,10847144912193109418018),(279,131403854700706),(280,126455515504802),(282,849258000516264605075458523177),(285,1540284405183340569),(286,1148539964193185864),(296,812120101421584147896101838865),(299,6085460710890110692861538700902412),(303,8670816488142069334179),(305,16980222140),(306,123708548628673),(308,38388006945207401260097577),(310,32644834507279761295163428),(317,2398342472200047796249),(318,11437553318590417379366),(321,927844339186688157),(335,124825649438156246720266278),(336,534852363698447890672432349318),(337,9372008967614943248592),(339,30527775301252385926938665),(353,14905257468874591666192),(354,510089633756252594936701231238),(355,927838841628508294),(367,99517413490845),(372,2048741265249344318599826751258632),(388,12617969301671677190183),(393,201),(394,972891882211803272),(414,584365431650461100515561529484),(419,139104060186811),(454,119686534117683002794442758),(455,77076621928286323230351494),(458,1720444883153936415),(461,262472608284849956899566780422),(462,2555776748051376657561661292544006),(463,2555776747748960717202868393869318),(465,14564253849),(468,7600927858112060326022),(469,62266801000143201791901830),(481,11437445230550092947478),(482,1012664271464551554390421651462),(484,2576168106353045822008168984789000),(492,31435871735614796516868118),(495,2810165),(496,2398315446753187569689),(508,1459208065542299652),(509,1459221259950268420),(511,15369609417),(513,102816485245085),(519,124830151204862004619362392),(521,179227241021511),(522,1638599),(523,1769671),(524,1884359),(535,34714232178724922839074593154772590066843644985350),(548,269902968788186869195566759980),(557,42207613631932265999132208283949236244),(561,31435871735616445784309782),(564,130856716443824),(566,11806353092075116109849),(571,4665518767532953097976012763594793),(579,1031427131153162388),(580,732891636823335266546228731940),(587,1513254010118275088),(588,1513262256791060496),(595,1008921229187940496),(603,115460680734267067421147190),(620,1013430875927609497),(626,15237560095721850101786),(654,980480551153464649256701919238),(656,12913288357932669026334),(658,15034212510),(659,17047478430),(662,2576175533992322258557043017588769),(664,41875347376091280486797984678701154344),(674,1013431976714674336),(683,118781573940590636859768898),(692,129757876101284),(693,15369535652),(694,99517413482653),(697,115457101795687594442866727),(704,7600905331866915389580),(707,144294678971646624732516993322805295824902),(717,1148544912532775088),(725,4686035998006323953689),(727,13134581738870691110980),(741,11437445230550361497641),(754,846777897163399321),(757,1582206226354241226135316910358532),(761,1648378493627318318),(762,1648386740300103726),(765,1396149973036736537),(769,1144045712696983726),(774,93698835389548386222252057),(776,1139513522411446420),(787,188574432247858),(794,11806353092076055748637),(803,1900697),(812,8707800064226497896588),(814,139102986404013),(829,14351864145614343290884),(830,14352044320389790793794),(831,14499438098204019703812),(832,101167217803417),(833,1825580282690812405835944039596036),(834,14647012050793696116740),(835,262472305979671133941301526556),(836,128450877253388956818538501),(837,15089733908562725355524),(838,15089787958356128956422),(839,2398342471100536193044),(840,93394131737694472273362980),(841,14610172612439680614406),(842,3481897),(843,3514653),(844,14351918195407746891782),(845,3547417),(846,4685909879624369905686),(849,1387137825308483604),(851,3219725),(853,3350797),(854,3837386678229071609881),(855,14462598659850004201478),(856,129660762420795607546544150),(857,14794640053176776130566),(858,126940679326662691903455254),(859,8707732492637753811089),(860,21103644591356310488466182758950109190),(861,209465153175602),(862,4685968447862754517065),(863,3252501),(864,3252503),(867,3449113),(869,3514649),(870,84628386370159656615223316),(871,3219739),(872,855787295844180131),(874,28683330126454147512456834814838538996538088325138),(875,3416349),(876,16980344941),(877,3547421),(878,237502699683890),(879,3481929),(880,3481959),(881,138554371776636),(882,3514697),(883,3514711),(884,1396149973036736550),(885,3252519),(889,3449129),(890,93393320049403090069430308),(892,3547433),(893,3219755),(896,3416365),(898,3481901),(899,3547437),(900,3416379),(901,4237311745022750506392440503135045280143114246),(902,11252811141231138619396),(903,7971749565248537874576325514248198),(905,2398315446753187594260),(906,837765198806908986),(909,3547445),(910,2547993),(912,3449143),(915,3547447),(916,3383611),(917,3449161),(918,7564011834922329342092),(919,3547451),(920,15385147566806989709348),(921,108312097063049),(927,3547457),(928,3187055),(930,3219781),(931,3252549),(932,11990680904179520684036),(934,252563344724350988826827685894),(937,14499618272979467206722),(938,15705145479),(939,109962035494984),(941,1013431976445870225),(942,33551602663466231138893870),(943,14610298737421724516418),(944,89464347790447414392070149),(945,10872717352),(946,15053020595190753755202),(951,3383639),(953,1589822351414444054),(955,139648849444990),(957,125355198283876),(959,15100977305),(961,89070911914012),(965,2892105),(966,3514721),(967,126454709911654),(970,3416421),(971,3449189),(972,3121509),(973,2924887),(975,8301962680807086891142),(977,3449191),(978,2576121065839630201904018821029924),(981,12961311729172319095035640455412973574),(982,89070643478552),(985,208915733127260),(988,138549337817212),(989,227057339220018),(990,229256362475570),(991,123156175028320),(992,15385071002865149321257),(993,62266579616690819971547270),(994,7527136376017900625984),(995,62267206828508974574551180),(996,1396149973036736534),(997,1026906480504512540),(999,37782916796574630708518941),(1000,119697676230353639839383581),(1005,3137845),(1006,14647012061241271173124),(1014,1148520721598988442),(1018,94568872706092),(1023,257510268550921167363928932360),(1024,2048741264040418498981349084528648),(1064,3579091739248066953286),(1069,128656551936028),(1126,463910897484898329),(1127,3579064684110969749512),(1128,314473645795076575262272897056),(1131,8412553061708635938874),(1179,12986944727089064181789),(1180,1540284404780687391),(1181,1396170314471628838),(1182,197370525270066),(1183,94019318235268),(1184,8301962670360853979270),(1185,193133457167108237248782532614),(1186,3416373),(1187,208915598770235),(1188,3449141),(1189,16980476129),(1190,2150158270771006118228631549427716),(1191,77076068507949713904205980),(1192,4612122918174885347398),(1193,2576170576490284032236265043787782),(1194,169328482099220),(1195,1387164214124494893),(1196,139104127631460),(1197,169328750534692),(1198,1482905),(1199,3481957),(1200,2924853),(1201,12961453738225985678134984434667036678),(1202,2629929),(1203,3383607),(1204,2629943),(1205,31132238197548901095252000),(1206,3383655),(1207,2941285),(1208,15570755765),(1209,3416445),(1210,99517413499014),(1211,1013431976714305681),(1212,1507481),(1213,1499289),(1214,3121473),(1215,169328750534676),(1216,128657961754830),(1217,8744806153361328636064),(1218,209461327675424),(1219,3121461),(1220,1441205211435089945),(1221,1387164214258737193),(1222,1387137825644060713),(1223,15369347236),(1224,1396149973036711961),(1225,106390084249006641569333277),(1226,38388006895683748948795417),(1227,103366241058973),(1228,106115422937254),(1229,15570837657),(1230,208923115102330),(1231,11400484171913575448596),(1232,172881887523589297107181947861687311925254),(1233,125906229436550),(1234,8560320677881603981457),(1235,3137857),(1236,1876175),(1237,3449175),(1238,3137879),(1239,3137847),(1240,1441205211434917905),(1241,12987079838376689074208),(1242,14130701413602044723238),(1243,3383679),(1244,1031425481885515910),(1245,1445725307562475582),(1246,1031427681110368429),(1247,1396146124410372121),(1248,11437445226701466705945),(1249,228702781046816),(1250,37783433305411993916342304),(1251,15570739353),(1252,11843246596168339816480),(1253,11843246596168608317472),(1254,4612172457769041264672),(1255,33249297426094277889032262),(1256,16980082845),(1257,1876184),(1258,127558718529700),(1259,2150158270771006118235229424582662),(1260,217896187293811511616619069460),(1261,7379472288206509449257),(1262,139102785077397),(1263,14966554779),(1264,2548009),(1265,1337599329254555670),(1266,1031427680908771462),(1267,3137889),(1268,626454788301672575493671878688),(1269,15504023768),(1270,14497013941),(1271,139102986444981),(1272,127008962707640),(1273,105563988983872),(1274,129757943210185),(1275,127558718398628),(1276,2629941),(1277,98966919217204),(1278,2576175533690681149008288535715865),(1279,139103590424749),(1280,16980082861),(1281,16980123821),(1282,12654903335411828588576),(1283,2548021),(1284,37783433323401100503883788),(1286,101167351906343),(1287,7600887321315891134608),(1288,1396183508611162137),(1289,7600927858112328761478),(1290,11400556267445663858724),(1291,140203706032311),(1292,1013416029299327112),(1293,1387138925356941332),(1294,15570903224),(1295,1607853794636169308),(1296,15348127970173154623520),(1297,91820294979716),(1298,1148524020201087126),(1299,208915598639163),(1300,15532644956004581916708),(1301,1711437685778587693),(1302,11806208973589176516640),(1303,17114652862),(1304,1148519072331456662),(1305,139102986346669),(1306,846776247359135892),(1307,1139510223138218132),(1308,1860043276859023382),(1309,139102986444973),(1310,196266382622740),(1311,11400650846886532259876),(1312,1139515171880018074),(1313,9408767325230800699526),(1314,210565000568940),(1315,13134568225872584024105),(1316,17114579055),(1317,16980123805),(1318,1441256888481480736),(1319,139102986346653),(1320,139103321948317),(1321,1769673),(1322,1148520721666203798),(1323,139102986395805),(1324,16980074653),(1325,1720444884831969342),(1326,846779545894019226),(1327,1139541010738348096),(1328,9408767324131020636294),(1329,1900769),(1330,846779546565206189),(1331,279253417023684628),(1332,139102986403949),(1333,14497095833),(1334,846779546565075101),(1335,71333523232275341860118673),(1336,208915598639155),(1337,1396185707433091094),(1338,38388006945228295068098601),(1339,37782916828106974120288297),(1340,1720444882952634419),(1341,11585127269531094761514),(1342,1013430876934242449),(1343,208915733127276),(1344,8486529193584326156325),(1345,927847637989965958),(1346,37782732306603249683062825),(1347,129208187412646),(1348,93997782959210404656783396),(1349,1441221704109449264),(1350,129208187412678),(1351,16980418780),(1352,139104060186805),(1354,869297544769216676),(1355,139103322013844),(1356,37783433354953237272592409),(1357,1876152),(1358,89464311009554755215458312),(1359,89464311135655545251635236),(1360,114861087508179586827198500),(1361,170436516528135),(1362,11437445230550093021225),(1363,1387141124380270633),(1364,940942028867007175288410570788),(1365,2629913),(1366,12483518615),(1367,71334187369106840803901597),(1368,15100993689),(1369,7600927850414807957638),(1370,15369699529),(1371,32644797613767974040444964),(1372,15503917240),(1373,1441187619047448601),(1374,2695489),(1375,1337604827618082848),(1376,31434469602905265302405128),(1378,13490389145),(1379,1892553),(1380,99139185693987378546917384),(1381,103366442524829),(1382,103366442524825),(1383,1581209),(1384,26598323548540835505274888),(1386,11363649243207575085076),(1387,1582191373794443236556237485244420),(1388,169328482099236),(1389,2398342472200047820825),(1390,144295842289536806560234485344763241545734),(1391,14056905430107817787428),(1392,37782916828106975730884644),(1393,812120101421584147896101642248),(1394,1396146124611698710),(1395,26598323611591230288461832),(1396,14497161400),(1397,26598766324441800062976008),(1398,104465887043734),(1399,104465886789671),(1400,1843401),(1401,1646776),(1402,15101141176),(1403,842272647731773588),(1404,2398355982999265525792),(1405,2398355982999064150041),(1406,26598323611591230556938248),(1407,1711436586065600541),(1408,1711436584387567645),(1409,238048629997600),(1410,2941225),(1411,435579043897361967706576557386363226685446),(1412,16980345037),(1413,2810185),(1414,31435539694226968511299652),(1415,140203303690438),(1416,188026622509126),(1417,10330573028282805157896),(1418,1720444885033271358),(1419,1540284404982284358),(1420,1860056473280454718),(1421,131403183644834),(1422,8449455559257554714764),(1423,4686035995256873721876),(1424,15369773257),(1426,9408767324130752200838),(1427,1387138925357015081),(1428,125347882704933),(1429,7121294495598011400220),(1430,1720506462113882234),(1431,1062977070777532485),(1432,11400556238304780271652),(1433,1071985917890527405),(1434,1148547111555825837),(1435,77076621928288521381191814),(1436,130855642439825),(1437,208915598762029),(1438,11437445230550093045801),(1439,1026915276597567525),(1440,1144019321196298385),(1441,127555160891501),(1442,1026904281481256984),(1443,314468810017930061360973086726),(1445,17114685630),(1446,1058450378654703789),(1447,1058450378587480221),(1448,12752183431),(1449,209460522156052),(1450,1396207697397170198),(1451,52177918776150750376049100243536674834),(1452,89464348038150891455676424),(1453,3691774914281344386526094347763736),(1454,119997251088368065889599494),(1455,13208364209916567396390),(1456,9408708773487305949344),(1459,38388006913682204338290733),(1460,13904122818233013486354436),(1461,7379517314305567694857),(1462,139101174407316),(1463,1396148323769245737),(1464,89464237222574612355031048),(1465,1062181872851422762905601449992),(1466,1892568),(1467,17114194087),(1468,314463368523481624088825462792),(1469,1582191373794258791633498526580740),(1470,106179065807071620372715647736749119029252),(1471,17114316895),(1472,17113538623),(1473,2109625633168246083508376011325476),(1474,1441187619047579689),(1475,1892536),(1476,2251510887994791519974630409420804),(1477,128452205653178585480462344),(1478,12138353934861957513224),(1479,846777897163530403),(1480,274854729019061305799199555590),(1481,1445684620799877161),(1482,139104127631404),(1483,90673421170501635002310673),(1484,89464347758918368374235141),(1485,3122224120148755144278218918196238449356472324),(1486,15101272263),(1487,2576128492272046993798200480104454),(1488,3137865),(1490,13208332683067894841382),(1491,108202698242202934377373737),(1492,13208332683067693391913),(1493,210562785673286),(1494,4686022494356213792838),(1495,13134969046789176180772),(1496,103366375415972),(1497,127557845835957),(1498,1720444883153961019),(1499,1876121),(1500,8486331036855291912342),(1501,2810137),(1502,154487692656662),(1503,128656552149046),(1504,1008892082800304153),(1505,12819038359),(1506,101167352037528),(1507,101167351922727),(1508,402940849146660120630203632305690672046088),(1509,107599010100150317097525289),(1510,128656552132660),(1511,1720444883153985595),(1512,15938455309578213556260),(1513,2190757759251544668352068463411268),(1514,12138426030394045923364),(1515,2109620692289638907222691686940680),(1516,262470492148165809933201719312),(1517,982954919263072627079889969158),(1518,11806208963692498034720),(1519,119688341966159519812812806),(1520,19647000139807061178581012),(1521,2941237),(1522,127558852591727),(1523,119988322720105808019898372),(1524,11400556238304780255240),(1526,128656552230976),(1527,15570837687),(1528,1044929675845353516),(1529,402940849268354554979701151309569871519752),(1530,62266801000143201255030918),(1531,17113669695),(1532,11806488200064876650521),(1533,176475173437476),(1534,100617461162007),(1535,9297974259800997920892),(1536,15705145384),(1537,227057338966066),(1538,210015244730447),(1539,1540287703718494281),(1540,1441187618846269481),(1541,1441187618846138393),(1542,3246942226540660965384),(1543,1585320401054588960),(1544,1139514621720625180),(1545,869298094457921684),(1546,1261056276323049479),(1547,11806488200064876781609),(1548,1441205211435089949),(1549,15975173135896802664489),(1550,13134568226422339739683),(1551,2150158270771006118239079124484100),(1552,118479416146543790589607942),(1553,17114710079),(1554,9335119966570986971188),(1555,139104126533676),(1556,1139541013557674048),(1557,138554170245244),(1558,129758144053359),(1559,1148524020201087142),(1560,1396148323769114649),(1561,10920940892388331905032),(1562,89464348029139843910148101),(1563,980472087565787576298069237766),(1564,51509167028041400470556865141441429508),(1565,227055057289238),(1566,139104127631400),(1567,564532698138107373520033136656),(1568,1585320401323098191),(1569,125906229436460),(1570,812120101089506725772310945817),(1571,94905178124557991190716439),(1572,869298635421351964),(1573,84628386437721347741392904),(1574,8264992624863697272860),(1575,1441187617638129681),(1576,554629177676250378731163729936),(1577,628911625031406149845175746576),(1578,11031504262140027600902),(1579,1441221704109383721),(1580,487343506080447073778529000614529878794276),(1581,2048768509300306193827614299308036),(1582,17114685662),(1583,49187399129987718660760320031118868488),(1584,33551602663466231138893873),(1585,10920972448372451778596),(1586,1013430876934242385),(1587,77076621928285223718748294),(1588,13134563722822712401961),(1589,309521886043776919736875819033),(1590,1042375133937811755300500570147),(1591,3121481),(1592,572010482949873689),(1593,100617461989524),(1594,139103724937412),(1595,8265010643660253265948),(1596,31133308239319462188605481),(1597,28683330126454147512456834814838538996538088325143),(1598,123709823721632),(1599,1044962120432009378),(1601,13540261456164526620678),(1602,980563363679120083354257047618),(1603,49187115371871671283789461341098680328),(1604,209460522270756),(1606,1720444884832075873),(1607,37783433354956538223435817),(1608,37783433336941040000933929),(1609,869299193298288797),(1610,31132533327438582426968072),(1611,6653214727822437208897846946111496),(1612,31435539694226968511299592),(1613,208915598630941),(1614,1441205211434975257),(1615,170980367073302),(1616,32644797613767974040477737),(1617,14499438109751106387972),(1618,193138595101796555179694358532),(1619,140203236565190),(1620,1720444884026376243),(1621,84628054184646193965113349),(1622,123709555318944),(1623,2941239),(1624,272378244514438206082985115689),(1625,8560302678878136598664),(1626,14497095861),(1627,11437553318590417379350),(1628,14497095863),(1629,128654404575399),(1630,1441205211435089951),(1631,1441205211435032607),(1632,1135009372893569078),(1633,208915598680155),(1634,16980418748),(1635,16980467900),(1637,1139540462862180509),(1638,2048741269480400219812491260272662),(1639,16980385980),(1640,12654961887705280823366),(1641,84628386437707053687554068),(1642,3800358059550829625364),(1643,1900745),(1644,129757943210201),(1645,3468384220218468253716),(1646,2941257),(1647,1843384),(1648,169882734575666),(1649,3800484176835083935785),(1650,118760410349661),(1651,17047478433),(1652,7600927848764735201414),(1653,139103590424733),(1654,217894071489092187435565219848),(1655,29318849481636657039089684),(1656,17113669727),(1657,1445689568937811990),(1658,140203706286303),(1659,17114710240),(1660,13208364209916567371849),(1661,227055460089926),(1662,194070111256646),(1663,118757188673605),(1664,208915598770227),(1665,1646745),(1666,84628386370166254490329113),(1667,1139511872942481556),(1669,139103792046297),(1670,1582216129874555527191914881269764),(1671,229256563998828),(1672,990910678431932569),(1673,230901804302368),(1674,510089633645599152091604164742),(1675,1616843949178667030),(1676,103366240927781),(1677,3712129136497344493447508459798620),(1678,4686036004053637849120),(1679,2576175535806301333335538858893353),(1680,1031425481885720729),(1681,240189081934130612529021452294),(1682,139101979771037),(1683,1648386740300128302),(1684,106390084249006641569308697),(1685,26598766387492194846162952),(1686,238047824592932),(1687,38388006895683748948852761),(1688,973114565064546966433114931204),(1689,1022658462838767802048319635460),(1690,63144577091456966753701091441725644806),(1691,419240837358325359305714266051415610802180),(1692,855785096552390815),(1693,1148546011037622449),(1694,37783433336942139713888297),(1695,22972247214591635689095172),(1696,9408888922420270260384),(1697,982954919004746136508650536964),(1698,107605761608481292780216356),(1699,567611759686263561220191520715571594469382),(1700,119997251088368065554096134),(1701,126045163706886331727814662),(1702,26598766346961997491544072),(1703,1387137825643929619),(1704,10883930309550351187974),(1705,272378244514564324465945534489),(1706,314474552895314696800511041572),(1707,106390158035981287140098077),(1708,1148545463832084614),(1709,208915598762085),(1710,11363649242107258019859),(1711,819749693805731877),(1712,93700237206988899345645609),(1713,1031427681110368419),(1714,1720444885033295934),(1715,108312969625734),(1716,1711437685778554909),(1717,37783433305411993647448093),(1718,129208120033446),(1719,84628054328772927114387461),(1720,84628386370172851560062996),(1721,9371990951015799455918),(1722,2089167),(1723,6789217065776431997076),(1724,65139919988403118505392991128179048454),(1725,17114316975),(1726,17114341551),(1727,7121289991998519304368),(1728,869295345544437908),(1729,5756068766866727477272),(1730,842274297536028820),(1731,1720444883153936439),(1732,14020376775865171681388),(1733,14093884496543895527471),(1734,3984960646211776692265),(1735,99516675170438),(1736,12349530247),(1737,815240603197677592),(1738,7121294492840642314268),(1739,2150185509078721673959301611405318),(1740,7261949466167027599005732030693398),(1741,631411686836544083949765501062),(1742,4501446955131822555158),(1743,302088503041446059126781526041),(1744,140203705983159),(1745,8412530538214551486492),(1746,13171470721769148268614),(1747,8781695137358022049953),(1748,1720444885033402462),(1749,1540300898059354182),(1750,129208119943341),(1751,812120101421584147895967424520),(1752,101167217877149),(1753,980563363679120080605477978178),(1754,1612345298226061350),(1755,106389051217824415410814993),(1756,106389051208817216156344337),(1757,1139540461855670429),(1758,1139540461855711389),(1759,71334740848001240066564236),(1760,1139539363417718836),(1761,13134568225872584187940),(1762,15975276702193544249364),(1763,139653681873022),(1764,107598235323386771469148165),(1765,10330613560679719968788),(1766,139103993036973),(1767,163418362088262686699541307398),(1768,15975348768584749072420),(1769,7969822186296534376471),(1770,170982246203442),(1771,4501446940837164761113),(1772,126455515537575),(1773,5152276789468475225108085965226110),(1775,128656552067116),(1776,138554371317884),(1777,129661131472797063147208772),(1778,197365894365220),(1779,31133566412661804620914708),(1781,855786745148711066),(1782,257522661737785269782520864790),(1783,945879886450987580949023612969),(1784,314467903545007346266996662313),(1785,17114579007),(1786,119988322805682997972582406),(1787,15101075639),(1788,4686022494354267422752),(1789,517250301749810843667535316035428029693958),(1790,1711436585126076493),(1791,1711436584656314445),(1792,3984960646212179370025),(1793,9371972910221762240575),(1794,1892559),(1795,84628386437713650757320721),(1796,1139514072032845878),(1797,139104127205430),(1798,12819316891),(1799,106115490029732),(1801,1067482317055295675),(1802,1720444884831944751),(1803,89464237222574612355031065)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1724140,get4 s1724140 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1724140 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xac46ba87a51241 0x38140fb89190c36 0xc9c43b88a9117e 0x23940e1883d0656) (w 0x26a448a808d012e 0x236242848b021e 0x2f1204bc0c91be9 0x1dbc11d410f83b6)) (q (w 0x9ae195862e8387 0x9fe071832b1371 0x8aa169c36d13a1 0x224179444b9aa2) (w 0x113e38d898a8113 0x1f9223dc0f3061d 0x3dc61d44859606 0x1c0e07b8a388917))) (q (q (w 0xf3a3d2c515193d 0x141442d480f8702 0x141c61548138a12 0x21de409883d90c6) (w 0x224629b84570a75 0x912454c19315f9 0x73c17548bf8d2a 0x234e1f984b8839f)) (q (w 0x142440982611095 0x1146046845091cb 0x102610784090add 0x39c47ac4070971) (w 0x10262f384089207 0x2502488c7d31339 0x23404c4915811a 0x24660468a128133)))) (q (q (q (w 0x1e7a3e1c08d0f85 0x234541479f811a 0x24860468a0e923b 0x2cda163c08d058d) (w 0x2345214941811a 0x26a60468a60933b 0x2da4dcc08d1649 0x2341d440b7811a)) (q (w 0x1f1e04687c68753 0x2aca162c08d0589 0x2341d54a0b811a 0x283e0468c668757) (w 0x33a2509c08d17e9 0x2341c74a43811a 0x29860468d14871f 0xa0a0b9c08d02e5))) (q (q (w 0x2344c04283811a 0x52e046814a9303 0xa82541c08d1b35 0x2342c042a1811a) (w 0x16062028450811b 0x141c25c4a938972 0x12e42b286529567 0x2ca459f88668acb)) (q (w 0x2b4e1b789d09587 0x21f257ec50508a1 0x12c42b34b039b86 0x164c2c789089647) (w 0x21cc2c6887c964b 0x132c4844b37964a 0x239c19288c09693 0x1b6636c8d8c96c7))))) (q (q (q (q (w 0x42a5b2c71b1319 0x17546004ba382d6 0x2e562e78b9497d7 0x8c2509ca611425) (w 0x180404c4a6196ee 0x30a62e78c2897eb 0xbaa633c22d1789 0x141c4814c81947e)) (q (w 0x10142f3856e9207 0x14142f186528adf 0x322e2fc84508bcf 0x114264fc4970a65) (w 0x33262f3894b0ba6 0x371a0a7c14f0a91 0x17542284ce98a0a 0x34261db831e8bab))) (q (q (w 0x2d3422885e91b75 0x2d965b287d8969b 0x48233cc5250cf1 0x19da02fc05f0366) (w 0x10545874d158a1a 0x35d611685849aa3 0x2ee30a80bb0c2d 0x1612688c5091a21)) (q (w 0x17544494d9b8b2e 0x36ee00387b48bab 0x2626eec3590ca9 0x6b404c4de98366) (w 0x2b7c3254e05837e 0x166e251859a95bf 0x36402e81b30231 0x6ce01e844a80bb)))) (q (q (q (w 0x3a225c59912e1 0x141c5e64e118416 0x311e6238c7a9c33 0x31ee102820b0eed) (w 0x7bc4ad89f9182d 0x2f8615c8be09c37 0x32442e286251901 0x387e0f785931c3b)) (q (w 0x2f7a710c6371ad5 0x14ec53c87dd092a 0x26dc4a2878d131a 0x1cd439b873d01a6) (w 0xae40f783d50e26 0x269c5e740d38336 0x388e1c089a79832 0x1f4c6d48b3b0be5))) (q (q (w 0xbac3888949136e 0x1a3434987b70fba 0xf341ea838b0346 0x38960f782b918ae) (w 0x3512713c9f912b5 0x1f943ef871b0f2a 0x38543ae86649c53 0x38ae0cd8e209c2b)) (q (w 0x14da716c7990ac5 0x173c61e4e2f831e 0x173c2ee8bcc987b 0x38ce4db8bce9c63) (w 0x236a71ac5a91c29 0x13bc70a4e37979e 0x2241754e3989d2 0x36ae1f78daa8113)))))) (q (q (q (q (q (w 0x11fc3a64e3b8ede 0x38f61c58cbc8e9b 0x1a4a044cdf50111 0x2f7a0c4c189032e) (w 0x6646db4e3f857e 0x39060b584be9b6f 0x952721c0bf01a9 0x15341be8c5598aa)) (q (w 0x1ca43dd83370672 0x391606c89fa8673 0x212a723cc190f05 0xf341e782b90336) (w 0xf52725c3511c93 0x66c6b54e4d8572 0x18dc727c5151ad7 0x394e15c88929ca3))) (q (q (w 0x8c272ac20b0f7d 0x395e18f833f054a 0x396618f81df067d 0x197272dc5cf08a1) (w 0xfc2614e5d86de 0x396472b4e5f8076 0x39662858dc69caf 0x3932730c1a702a5)) (q (w 0x14546034add95ba 0xafc0d24e639216 0x3762732c3cd079e 0x29e44c642a5854a) (w 0x1cd439b89b7128a 0x14ca6ecc2b9079a 0x68c3c689d7091e 0x27144a887d7031e)))) (q (q (q (w 0x399e31b85150f66 0x2e7a734cce112b5 0x39ae3338d8b0bde 0x396a0d3c1a71bd1) (w 0x17bc6464de98bba 0x22441c489d712a6 0xf3c71e8d571b6e 0x1de43b7873f0f0a)) (q (w 0x104425e819b0a2a 0x14542088bab0a2a 0x1dbc58a8e629cdb 0x6c06a4e63936e) (w 0x39c605f84c09cdf 0x203a66eccdd0851 0x14bc1e74e279c4e 0x39ce15f86928a5f))) (q (q (w 0x39d64258d691131 0xb6416d80391b9d 0x7bc4c6824905e6 0x29c29d4dcf8572) (w 0x16862d089f49cef 0x1122736c4c71cd9 0x192c27784e915ba 0x38f462b86370f66)) (q (w 0x39e600c825695bb 0x234273dca2b15b9 0x163c5e54e7d8a2a 0x24dc4eb4e7f8a96) (w 0x13cc0a349379122 0xf3c71f83d49d03 0x353a0c4cc570312 0x624044c08905b6))))) (q (q (q (q (w 0x38fe27a8c509a9f 0x1142730c1311cc1 0xffe1ff8e838b9a 0x207447d89171a9d) (w 0x35a2742c71b0e7e 0x2f3c44f4e878fb2 0x102c104800e9d13 0x24c47428e869d17)) (q (w 0x3a1e4fc82f29d0b 0x1c6c3838e7905e5 0x2cec73d4e798002 0x1abc37d8e790fb2) (w 0x7bc15c8e4d0346 0xb6403582569cf3 0x37644c6838917be 0x251438082b903de))) (q (q (w 0x1c6c6a7406b8dfa 0x39ee3ec86fd8e7e 0xffc4fa4e8d9ad2 0x27d610887be87ff) (w 0x26dc4a28a7905d5 0x3a3e1e787350e6e 0x345a748c3591105 0x345e6da84c70822)) (q (w 0x206447c8e8d10bd 0x2222749c92d1226 0x3a5e4768e959922 0x12f274ccc431761) (w 0x345a74dc411098e 0x2bb418c80ed0436 0x3a7e582857a9d3b 0x9b6311862104d9)))) (q (q (q (w 0x1c42310c2d71cd1 0x38ac4584d339a66 0x30243d54e2b909a 0x39a60fe82f28f57) (w 0x352750c63d0c41 0xe6a751c2d905b6 0x155c3574ea584a2 0xe1c1c088b48aaf)) (q (w 0x84410487629d4f 0x259c4db8dee9d53 0x3aae110875c9bdf 0x3ab62f6821b0b05) (w 0xc2c18680f901e5 0x39de0518e769d5f 0x8ba758c5cf1801 0x8be2c2857f03b6))) (q (q (w 0x22225c9cb931709 0xb42064eb3931a 0x10361b68aca805b 0x3ad601d803d0621) (w 0x3aaa1e2c18f0789 0x18fc320830b091e 0x37bc53c866b0a66 0x3aae4db89670cd2)) (q (w 0xf4a75bc32b0c21 0x254a75cc2bf032e 0x3ec185829b09e2 0x296c53c866b1d56) (w 0x26dc3b78967097e 0x36d2185c5151b6e 0x2bf432e4953844a 0x824108878e8cbb))))))) (q (q (q (q (q (q (w 0x2d7e1128b5e8423 0x361606d832b1b09 0x36de32a85cf1799 0xcac08d4eab9a4a) (w 0xdbc441411b81b6 0x2dd44574ebb86da 0x3afe4dd8b849d7b 0x341e06d832b1a0d)) (q (w 0x3aee75d8a011105 0xe1c60d87e51629 0x5444d786689d83 0xcac55c4ec38c86) (w 0x3b1e45889311d8b 0x1f220bec17d0265 0x30a432a4ec98f4a 0x2d943264ecb86b6))) (q (q (w 0x21325b2c8ed1112 0xd645004ecd9832 0x1cd44db84b69d9f 0x269c569884e9da3) (w 0x37644428ecf003a 0xd6c7044ed38a2a 0x3b5676788849c13 0x1ac76a4ed79c9a)) (q (w 0x22f445c87fb0112 0x3b5c39b89450702 0x213c28a8ea70336 0x25ec7698ea71c12) (w 0x37bc5ba889680d7 0x2e4c72487350a2a 0xd12704c2d5070e 0x216a0bec33f02fa)))) (q (q (q (w 0x2394130865b0bd2 0x197242dc35902fa 0x38241ac817d04c2 0x1f945e7465d94b2) (w 0x197400e83871836 0x3ada035c4d500d6 0xd6c755465d81c6 0x37bc75e48e58cba)) (q (w 0xe1c4728ecd0e6a 0x239632e889d0a2a 0x382611285151d85 0x1f9439f8c171d75) (w 0x392600e8d071d12 0x1f94425873f182d 0x1e0a755cbcf134e 0xdac51b82fb0416))) (q (q (w 0x269c42680e30656 0x747538e491d56 0x13544bd806b11ca 0x23961b58a0080d7) (w 0x2ac1b7847100fd 0x4640ab8155004e 0xcdc0c380ed0246 0x1c9c397880f196e)) (q (w 0x190c5e787e50e7e 0x34442848a59003a 0x21ac16a838701ba 0x13c42498538804f) (w 0x6c3428b690ebe 0xa6c56c895503a6 0x3e407d863f0c82 0x1e3465b8a5b0cd6))))) (q (q (q (q (w 0x1cf44b389b7128a 0x306457c87350e6e 0x21d401388490336 0x21ac1c387ef10e2) (w 0x341c42440278a2a 0x21a432e801d134e 0x21ac1c384d5004e 0x2262013c97b00d6)) (q (w 0x2e141e683cf0a5a 0x39e475182f280d7 0x1fec4428d5f131a 0x160203fc8bd1172) (w 0x12e422488c30b4e 0x139c27784e91bf6 0x315c326864b057e 0x1cfc4b983cd1c7a))) (q (q (w 0x14543f287df1bb2 0x22f446386371aca 0x1f1a055c7fb1172 0x98419f83450542) (w 0x3c481807908a2 0x208c141835701ba 0x14b41e7406b80d6 0x111c12a4119879a)) (q (w 0x1b4c37f8123825e 0x32dc19a8337017e 0x1cbc17986b3010a 0x8cc0d1871b0e4e) (w 0xf3471e87e5043a 0x190c7618c09101e 0x1ac28a801d1c6e 0x2e1408c88211236)))) (q (q (q (w 0x300a035c2d5026e 0x390a097c8fd0c6e 0xb54175895503ea 0x9f410e812f0467) (w 0x259c4a28eb5196e 0xb5403587350e6e 0x13544bd81030156 0x1ae06e8137004e)) (q (w 0x1f4c6fd8b3b15b9 0x1fc72689490346 0x22f445c87fb110a 0x2ae130845080ff) (w 0xd5c007833f1206 0x111e3fe82558506 0x1d742d085911175 0x13bc27485bb1186))) (q (q (w 0x2cec326864b1456 0x25cc3798da91b9e 0x1cdc39c89b7128a 0x111c442807f0e6a) (w 0x22e446386370a2a 0xe041c583891d4e 0x4dc0358379070e 0x9c26a897b0206)) (q (w 0x231c746884e80d7 0x1fe3fd88b9117a 0x46660c811910c5 0x8cc74285db0ad1) (w 0x3a4c73a812f03c6 0x87459e898d05d6 0x3ad465b827d1316 0x1cdc4b3894512e6)))))) (q (q (q (q (q (w 0xb5408181190e6a 0x25ec013806b00fe 0x25ec035807f070e 0x37ec461406b804e) (w 0x315c44282bf1a42 0x25cc5c283cd1c7a 0x12dc3f287df0e7e 0x18dc1958d851d4e)) (q (w 0x22e445e88c7113a 0x3b0c00e407f8ff6 0x3b1c28a8d85044a 0x339432441199162) (w 0xcf414285bb0066 0x114413083450542 0x954007890300f2 0x4be141835701ba))) (q (q (w 0x35943ef89730ff2 0x8ce31b8d851106 0x38244418ec5112d 0x3e40914285870e) (w 0x8745398335066e 0x1b3c37d87270e5e 0x145435787e51d86 0xe1c3fb88a71d12)) (q (w 0xcac6d8412385ba 0x38f415f82850246 0x8cc00e8c09079a 0x46431b8137170a) (w 0x1ac4bd807f070e 0x3592091c4d5004e 0xa1639a8233936e 0x1fc1c381190246)))) (q (q (q (w 0x1ac01384d512f6 0x18dc76883ce80ff 0x39b445d41198336 0x230c4f885a1118a) (w 0x25cc3288a2b0b76 0x221415c83d50e6e 0x46475382ff06a2 0x38c195819b09e6)) (q (w 0x22f4463889d109e 0xbfa08cc7fb1172 0xcac00e81239c96 0x22c443189a701c6) (w 0x29cc6e983ce8543 0x48c3f2801d0e4e 0x2134071832b1aca 0x48e1c382a11832))) (q (q (w 0x359476385151bdd 0xe1c0918735136e 0x25ec035807f0232 0x39ba035c02709aa) (w 0x9f44aa81d301f2 0x21a416a82eb196e 0x46a03fc7ef10e2 0x29cc1e780ed030e)) (q (w 0x1c9c03f8d85003a 0x35943f2873f0e36 0x21fc26a8103026e 0x1ac4358387004e) (w 0xa1460c411992f6 0x9c43f81191092 0x25ec035886b070e 0x1ae12e817c804f))))) (q (q (q (q (w 0x195408cc3591d65 0xb546f78c290e22 0x22243e2817c8237 0x4642848505131a) (w 0xa865ba88ea8247 0x113c3f2411b8236 0x23a408d88cb176a 0x21bc45b84d513a6)) (q (w 0x46e4bd80270a2a 0x25b43dd866116bd 0x291a223c58f0a96 0x1e4c08c812314d2) (w 0x232c16a84470e22 0x274c47482a10722 0x135408d88b710de 0x228208cc02712f6))) (q (q (w 0x9c26a811904d6 0x35944d78b3c8233 0x48e2ed8b648237 0xa8625c856709ce) (w 0x99c2c88c2d0d79 0x160400788e10b9a 0x167c150840b0802 0x23ac4768637100a)) (q (w 0x95469a885284cf 0x111c74b87110f9a 0x238c0fb858f0a96 0x18dc402880311be) (w 0x232c1bc88ed05aa 0x13cc09144478722 0x37425788530ace 0x111c47482670b3e)))) (q (q (q (w 0x18dc08d83911196 0x25ec45b82d511d6 0x31458f411b91da 0x48c27988528247) (w 0x46a091c8ed01ba 0x9c437811909aa 0x25d42a58e948237 0x271c13f858b11d2)) (q (w 0x38c47688050602 0x29c455242678656 0x124e3738e9a888f 0x99c45044af8fc6) (w 0x18dc43788eb0236 0x46e013811911da 0x173454381db0ad1 0xa842c0840b001e))) (q (q (w 0x262a133c8050b2e 0x73c47642a18e22 0x26dc3dd854d1c72 0x99c47481f70542) (w 0x15c431b88df0a2a 0x228409188ed05aa 0x25ec45b8ab90656 0x9c43781190236)) (q (w 0x395417d402789aa 0x217462685e48233 0x2b4c6a7885c8237 0x251439a8b851126) (w 0x243c59e871f12ce 0x48e1c3881511ee 0x48c133cb751249 0x21e44bd88c109aa)))))))) (q (q (q (q (q (q (q (w 0x1d72091c02711ce 0x2244a4873918ae 0x118426f875f0d0e 0x29fc3d986670b52) (w 0x3b0460d87d90fca 0x48c49386371a3e 0xe1c40a88f7121e 0x239c43c897b1182)) (q (w 0x28dc08c4123804e 0x2a94133411986d6 0xe1c60b873512ce 0x235408c889305ba) (w 0x230426a832b0cba 0x38c473887912f6 0x46601381231156 0x3ae43d98d5b1c7d))) (q (q (w 0x147c39f897318ae 0x37c43d487a10a36 0x99e1c3841112a6 0x239c1338ae91209) (w 0x16441214267924e 0xc042d081e3120a 0x1ce449185bb0de6 0xae45c28b6704d2)) (q (w 0x9a611280e3070e 0x46c69082671245 0x2ae449282691126 0x22ac08c89270656) (w 0x230443c88e70246 0x9e4bd84d5004e 0x4663ee81eb05d5 0x46e4ad87db179d)))) (q (q (q (w 0x68c1e980a70a79 0x99e28c8e2e8247 0x26dc39f852f1629 0x19fa134c7cd0fb2) (w 0x38d453f42a183d6 0x5244ab44b7991a 0x13c62b884188293 0x9f228ccead0ccd)) (q (w 0x259c4db87bb0ae6 0x14b631b82d5070e 0x1c6c1ea80891ce5 0x2a24552452f8e7e) (w 0x15ce02a80f28a73 0x254a2f2ca1515b1 0x18fe4c5871112da 0x274c499890d125e))) (q (q (w 0x23244408b750626 0x19064bd802709aa 0x22ca06fc0df0eed 0x1906013864112ba) (w 0x197663d80db1aed 0x19860ae80790f59 0x19ae39a89b714f1 0x377a2f4c5e90cb5)) (q (w 0x1ace5a68d25198e 0x1b22369c0f71d91 0xb3c53746ff8dc2 0x51c362472f8f86) (w 0x7dc0f784488ebb 0x199429580a88f8f 0x13bc59d85a900e2 0x26dc4b987b3190a))))) (q (q (q (q (w 0x1cd439b873b1532 0x34462782bf00a2 0x352417986a917be 0x161a038c6370342) (w 0x10c72b40a99676 0x1cee52b88528b0f 0x327a2bbc2990aed 0x1db63468b9f0eda)) (q (w 0x20b23edc32305fd 0xaa430149038572 0x180e15c8b708553 0x219c14180e50ec5) (w 0xbc49f49759092 0x1f6c1918bb11b22 0x24fe00e8355067e 0x26f24d3c9ad14f1))) (q (q (w 0xbc5ff49ad86a2 0x26be1b482fd05fe 0x11424dec78d181d 0x67435749f18ba2) (w 0x82c1028762942b 0xd444164a3790ce 0xd4c4244a699066 0x170c5a3486d90da)) (q (w 0x17140f98e2c94df 0x28345d24a799456 0x13fc3294a8992da 0x1340108bd09573) (w 0x1f6a010c06d03fe 0x22541a982831b46 0xd4c74c41ff90be 0x7fe0ff89ad1096)))) (q (q (q (w 0x37bc1e184bb174d 0xe1c39a896712da 0xf3c0b28e6495f3 0x28dc17e4b1f98ae) (w 0x91a5a6c86706d2 0x1e44fd4b6580ae 0x22f25dac28302ba 0x8143bd4bd19d82)) (q (w 0x217c1b48bb10416 0x219c4ba8af697ff 0x1cfc58f8b1492eb 0x30b63e687d9136e) (w 0x2f2636386f31791 0x69261bc18b186d 0x2f2439c416582ca 0x2e9e66e8ba6834b))) (q (q (w 0x12fa63dc20b15ed 0x16f46304c9f968e 0x14641884c618b86 0x1de44d587270fc2) (w 0x10a425d8b148a33 0x25d225dc7590fca 0x105c0584975946e 0xc9c3174cb789ae)) (q (w 0x120c2408bac99bb 0x1e5c2af4ce588fe 0x73c32686250fa6 0xc9c3194d078c6e) (w 0x12045e84d1189b6 0x1c643728c9697a3 0x140e2818a569a43 0x220c6ee82631849)))))) (q (q (q (q (q (w 0xafc0b68b90984b 0xe1c15386690cce 0x1c444b3827d0442 0x98c72d416d9316) (w 0x725c8c65504fb 0x16ec16e865506aa 0xae40f98ca10a72 0x98c2da8bbe8a73)) (q (w 0xde4753833f0caa 0x2aae5558bf88b6b 0x377a27fc4ff0bd1 0x152c11545e38bc6) (w 0x377427f8bea8457 0x1c9c4c844ff86b2 0x28560c58a148bd3 0x10443b78b111511))) (q (q (w 0x20e43bf88a49513 0x30967488c2497d7 0x24521b6c36d14a1 0x2abc12c82610eaa) (w 0x65c1ea4287850e 0x29461aa8e90832f 0x105a016c4710059 0x175c3714417973a)) (q (w 0x1b8e2ef8de088e3 0x2b2a06dc0db1c89 0xfc3a64b9d86be 0x34962c88dec8e9b) (w 0x2d7a0a7c4f9029d 0xa0c6ed4b5f8b1e 0x316e1f88c5a9a9f 0x2ed2359c35b0d65)))) (q (q (q (w 0x3d44674bb586ae 0x357e0fe8e1c919f 0x2542143c357050d 0xd5c330495189d2) (w 0x861fb80208cc3 0x24da1e4c4c90791 0x31043b64937981e 0x233e26488ce8edb)) (q (w 0x82330c2830cc1 0xad40544021819a 0xc2e263830a8153 0x592620c4c71ccd) (w 0x5961e783cd0146 0x35de1ad83591095 0x24fa6c2c6230619 0x264249fc3790702))) (q (q (w 0x32a64b389b71952 0xfe01f803d0af1 0x20b453482051761 0x12d4104856a9b47) (w 0x2c62104c59f1766 0x19346d187cd0702 0x1eb410488411a7a 0x14da104c63701d6)) (q (w 0x1314208851519fa 0x3ae473544b59766 0xe044db873f162a 0x170c53487cd0fb2) (w 0x152c68d8d3d0c9a 0x1f6c25a859f1082 0x20fc0cd84f30412 0x2bcc41c859119be))))) (q (q (q (q (w 0x82641b87e70c6e 0x20fc52d8515095d 0xe045798cdf1072 0x20a456583531066) (w 0x34f2104c6370412 0x1e6432644b58b1e 0x1e662c7854b0abe 0xf1c1048ab10c81)) (q (w 0x16042b342098cbe 0x2c665c3884294d3 0x2ac401342098412 0x8261e38209004f) (w 0x27a267ec4cf13d9 0x12b417f836b1206 0xb4c31788290336 0x8244228cfd107e))) (q (q (w 0x9e1e380268413 0x826013882b0412 0x134c41c851518f1 0x133c41f8387098a) (w 0x20ac58c88310c5e 0x13d45a342098412 0xae45b349038c9a 0xf1c66f864093d3)) (q (w 0x1142104c2090cbe 0x61c1588cad04be 0x97e1c383cf1516 0x210c333859917c9) (w 0x97c39a8af9136e 0x105c65b88390b26 0x18dc6c982f905ee 0x21044f4882d099e)))) (q (q (q (w 0x20ac1918831070e 0x240c58f425f8656 0x10443d08df112e6 0x53c22885a712a6) (w 0xf3c5458187057e 0x20dc3f38af918ae 0xe1c29486371076 0x210c42088390b26)) (q (w 0x20ac12f8cb716ea 0x133c191832b1062 0x10ba12fc4cf13a6 0x1cfc4b989b1197e) (w 0x3594481c7e50fbe 0x20ec41b87e71517 0x2c6641f8831070e 0xa161c382851709))) (q (q (w 0xa14416820d131d 0x97c58c8841107e 0xc8c19588311056 0x14e42cc884284bf) (w 0x15944204285870e 0xdac416862b050a 0x133c27d865705ee 0x211441583231062)) (q (w 0x20e2142c32b04be 0x20dc3f384d30616 0x1cf43c687351076 0xb4c60c88288617) (w 0x210c2c78af88a73 0x20a429c830b16ea 0xe1c415884105a6 0x97c42283231062))))))) (q (q (q (q (q (q (w 0x15961958285107e 0x14e4414830b0c55 0x20fc2b282d30b3e 0xe1c12f8845050a) (w 0xcac19188311056 0x152c6ea8aa484bf 0x82612f8208850b 0x56412fc17501fd)) (q (w 0x5ec228850700fa 0x5661ab831b169e 0x63c39f8973085d 0x3a3c3f287df0346) (w 0x5640d1c379162a 0x20a44188e1f105a 0x1f9c7468ec10c6e 0x134c41c883b106e))) (q (q (w 0x210408d88330a2a 0x5665a284cf107e 0x29644218e6d1051 0x20cc0ac8845170e) (w 0x20dc3f38b450236 0x20e4267883f1076 0x33ec377415989a6 0x20bc54d81588617)) (q (w 0x1b0407e8b5c82b3 0x26c471e8c570d26 0x1f8c39f871b0dce 0x26c207ecb150fca) (w 0x17bc35c8251157a 0x10be20886bd12a2 0x73229cc0e70f59 0x1eb409884071b7e)))) (q (q (q (w 0x141c03e815b02ba 0xa0c29c83570bc2 0x1b065a784508acb 0x20b441985650346) (w 0x21045a28e1f0236 0x20a431b8515078e 0x1f9c41b883b1d1a 0x13bc62041a3907e)) (q (w 0x104435e842f0bde 0x1b02217c3890b22 0x17042b3882d080a 0x25cc3258add0b76) (w 0x32343f287df0e7e 0x10bc421857f0bda 0x13141bc83811066 0x3a344148637082a))) (q (q (w 0x20fc3f388371076 0x134c41c81a30aaa 0x20dc3f380fd099e 0x20fc28a84c51076) (w 0x20b207ec305099e 0x12a432b835901a6 0x1f9c4198a591052 0x1454262883b106e)) (q (w 0x305c569882c81a7 0x2f3c41487e50e7e 0x3f442280d31c46 0x20e40ac832f0c52) (w 0xf1c26784d3107e 0x167c0d140d3905e 0x18c466f8ae91072 0x20a207ec82f01a6))))) (q (q (q (q (w 0x139c27e864d1cf6 0x18dc41d88370fce 0x356c2e18c1e82b3 0x1b742ae8dc91936) (w 0x18dc37e879d0fb2 0x161c12a44058b26 0x2454330455d86ae 0x29943d685390012)) (q (w 0x101441483570506 0x20b42a58ea11066 0x20e45ba8e1f1086 0x1f9c4208b45196e) (w 0x56431b883b106e 0x1594360415993a6 0xf1c1bc83811066 0x38a429c88d28b0f))) (q (q (w 0x3a844198d650506 0x99c6c5876c8c63 0x26dc39f878d0246 0x1f5c13485a70b86) (w 0x114457087cd0fb2 0x139c28381cf0c9a 0x20b40d185870c62 0x2d142c7854b096a)) (q (w 0x3a3441486371082 0x1f9c41b883b107e 0x131c21741239086 0x20ec41b87e704cf) (w 0x1f3456e4269907e 0x1af473185ef0e6a 0x20dc3f38515098e 0x164420d86451076)))) (q (q (q (w 0x1554421883f04d2 0x20e2134c1590246 0x5640918269156a 0x68e0ac81a28247) (w 0x15fc29c85f71525 0x9a62cb84151aea 0x11442fb84150afd 0x68c2cb82690a0e)) (q (w 0x20fc74688290836 0x1f9c41b883b02b2 0x6439f8e248347 0x28ac504845b0fb2) (w 0x6631b865f0572 0x20b46d6856508a1 0x2d1408d88330032 0x3a3441483c71082))) (q (q (w 0x15c43f388371076 0x16741ff883f0a2a 0x56409181a31072 0x20bc1e380fd065e) (w 0x4ec1e5401981a6 0xae45cb827717be 0xbcc414882d0112 0x1c6c3838a5906b2)) (q (w 0x38043ce88330e7e 0x1f9c32985bb148e 0x2d1432b883b106e 0x2dd442140fd9082) (w 0x13ec54784fb01fa 0xc4c73688388247 0x210c07e85091052 0x20fc41d88370fce)))))) (q (q (q (q (q (w 0x21144e98b750246 0x20ac41780d30032 0x136c32040198412 0x356c0b687c881a7) (w 0x1c443ec87e512ce 0x18dc1c3898b1836 0x356c27a89d681fb 0x146c28f81650f66)) (q (w 0x10443d08df112e6 0x14a41898beb12a6 0x2be41e682bf18ae 0x1fdc45388a30b1e) (w 0x21a4558889d070e 0xf1c32f80d31d7a 0xae42dd8ca08247 0x10e209dcc251296))) (q (q (w 0x169426c84a1022e 0x1b844a988a515ea 0x4ec44f81510e46 0x13ec0698225082e) (w 0x19044bd8869113a 0x34c75e83c70cbe 0xf1c32081231162 0x4ba08bc8ad0cbe)) (q (w 0x10144274123985a 0x22e45e881f704aa 0x3a9c1bc87fd0ff6 0x1014091884e825f) (w 0xf1c3208529025e 0x2f440fb86370cbe 0x48e3fe87fb1172 0x7409183131175)))) (q (q (q (w 0x25ec06988851d42 0x7dc00c865f078e 0x347c1f685e48247 0x2f4425a858f0246) (w 0x25ec2a5863703ee 0x375403f41238032 0x25541e787b3027a 0x14b438887350f9a)) (q (w 0x48c435838705aa 0x45c31b854b12f6 0x3f203fc2090032 0x21f4462881d122e) (w 0x34c03f8b7512f6 0x6408b865f078e 0x2ac423b407f8412 0x48e43d83c70ae2))) (q (q (w 0x1fc0918b751255 0x197c1e3864101a6 0x1aea03fc2090032 0x252a091c2d70a96) (w 0xe1c097c8c71c16 0x56632186208277 0x190409d8ce3025d 0x252a097c3c70cbe)) (q (w 0x4bc43f813b987a 0x197c1e38641004e 0x1fc1048019022e 0x9dc0368eae825f) (w 0x1f245cb82b901f6 0x177c4b38705112e 0x218438887170b76 0xe1c16a898b1296))))) (q (q (q (q (w 0x245c47d88c514b2 0xf1c3208b751262 0x15ca036c1f70cbe 0xafc62a4165809e) (w 0x31f4484416d8572 0x28b4124818702ca 0x300c310854d02da 0x1ce438b869505ae)) (q (w 0x2dbc5ba89171292 0x7dc4ad871112ce 0x61c51641a3843a 0x68c592823909b2) (w 0x1ba43e480c302ce 0x2dd449888c509f6 0x1ce45518337066a 0x1c444a489670e52))) (q (q (w 0x3a9c32182d712b6 0xf1c320806d003a 0x197c06981f70cbe 0x2dd443e406d878e) (w 0x34c097802700da 0x45c03f865f078e 0x2562013c2090032 0x24b44a5806d8b9e)) (q (w 0x197c1e3864100fe 0x199a013c019004e 0x34c4e9407f936a 0x9c32f83c70187) (w 0x198c2ba40198032 0x1ce45c28448804f 0x16a43af80891292 0x193464d866708c2)))) (q (q (q (w 0x1bf43ec87e514fe 0xafc0cb40898c6e 0x74555810c822f 0x2ec46398351018a) (w 0xc42097c0190326 0x3dc4b38ca91d5a 0x65e2e28d5482cf 0xf220d1c5c518d5)) (q (w 0x3182104c38701ee 0x347456086670a22 0x68431b89031a5e 0x170c53b4239870e) (w 0x12f2134c59307ea 0x1f346cb876f0a36 0x73c3d982d905b6 0xffe2c981f71a0e))) (q (q (w 0x313c6a48bdf1629 0x26ac39f871b0fc2 0x1a1c26f84bd0ef2 0x29d42de841107fe) (w 0x7dc13480571a9a 0x10166998d4887ff 0x1be43768c5718bd 0xfdc3ec80070e7e)) (q (w 0x341c3d982d905b6 0x105e2c981f7039e 0x2f9a07ecd1f01f9 0x36d40c4810b043e) (w 0x1f644b6873f0d36 0x1e643d983f70f9a 0x64c26580570c6e 0x2d1c35c8b148893))))))))) (q (q (q (q (q (q (q (q (w 0x25b44db85750bde 0x91410f8ca488b7 0x1b0c3778cab0216 0x112427684f508b6) (w 0x64c56082b7057e 0x132c02b858f0a96 0x146c22d44498822 0x1cfc6c58c4f097a)) (q (w 0x1f343ec876f136e 0x18dc3cc87b307ea 0x1044265858f0a96 0x11de26f84bc88b7) (w 0xfd42e1845717a5 0x15d42f7868688af 0x13663b7896d08ee 0x15242a081ab0a4d))) (q (q (w 0x13643a7842b091a 0x213427e845b08ae 0x197c26584110892 0x1fdc294858f0a96) (w 0x115e02b88a71146 0x356c64d85c30d71 0xc8c22b88a488b7 0x305222bc4cf0c5e)) (q (w 0x152c224803f0dfe 0x243a27ac1930b1e 0x1e62288c4830d7a 0x13d41f688f709e6) (w 0x163c28884cb0c6e 0x99e13385aa89eb 0x217462683231595 0xf468b452d9156)))) (q (q (q (w 0x8d46d545398076 0x1ae42b9c3ed0acb 0x17bc2778539057e 0x25445608d2f138a) (w 0x14b40d085150d7a 0x132c28884f50822 0x15c31b84b50b1e 0x35ac6d8885689eb)) (q (w 0x241419185150992 0x115c27a88a5111a 0x36d222bc637096a 0x1f644b6873f17ba) (w 0x3c426044f58f9a 0x170c3af82350d0a 0x192c6ad8c9b0ab2 0x7a40fc819309ea))) (q (q (w 0x10aa11ac4110996 0x13d4395818718ca 0x161e208858f0fa6 0x170c21484d90e9d) (w 0x161c325864d0ab2 0x104411a884d09fa 0x1fdc45188a70996 0x14a4267862f0646)) (q (w 0x15c2c7854b0c6e 0x205447b823489b3 0x18dc0c984f51ad2 0x13d62c785110032) (w 0x34bc29c8573085d 0x13d429684110a2a 0x163c26c84cb0a22 0x6422b8637096a))))) (q (q (q (q (w 0x25cc22d864a885f 0x2bac08582bf0d8a 0x116e0c986371a56 0x215c4828e230039) (w 0x2ec416f8cdf06a2 0x10bc452888d0646 0x12d400c845703c6 0x25941e7442f8c6e)) (q (w 0x112222bc387153a 0x115c45e88b90ff6 0x8d2224c19300ae 0x112431b88cd0ff6) (w 0x12046a988bc846b 0x132c5d344498906 0x163c1f783ed1172 0x38444cb445780ae))) (q (q (w 0x221442783690ada 0x8d4466889d0ffa 0x163c2a5844908ae 0x8d600c8637096a) (w 0x313c62b8a6f1629 0x1cd43f0864b1ab6 0x1c7c4b3872112e6 0x22ec1c380f70786)) (q (w 0x10bc11a88f11012 0x91211ac0190c6e 0xde410d83cf12ca 0x10be1918aed063a) (w 0x38aa224c4cf16e9 0x22bc22488ab0a2a 0x136645f86c888af 0x3b422d810b007a)))) (q (q (q (w 0x64c2c98057085e 0x3ac63387f489eb 0x7cc0978c73112e 0xc8c00c810303c6) (w 0x35ac66f8c50825f 0x20c21e84410886 0x13d415b82bf0902 0x115c191812f1582)) (q (w 0x164c02b86370996 0x20e00c8193026e 0x337c2658e4f11ed 0x6404188a30646) (w 0x25cc6fd40838c6e 0x34bc085838b0d8a 0x145415b82bf01da 0x2f0442e8ac1085e))) (q (q (w 0x1106265859300ae 0xe044f485ab1899 0x645658353003a 0x1fac42c84408887) (w 0xc8c00c8cfd0886 0x1e0c11688608883 0x31cc07580e9178a 0x40c191844103c6)) (q (w 0x1534514422d8032 0x37ec35c87d30b7a 0xafc1c584ef09d2 0x2b0469789c5056e) (w 0x112445581a10a2a 0x132c2c980570c6e 0x1cba220c8a70fee 0x745e684578bc2)))))) (q (q (q (q (q (w 0x22ac28a8d2f0702 0x220c2cc8a8d0892 0x22bc22081e303e6 0x105411687f9109a) (w 0x36c4445422d8032 0x228c42a8a790646 0x8d4041822d07da 0x3dc22d40838b26)) (q (w 0x2d2440e8917118a 0x243c22d422d91f6 0x394440a88c101ee 0x13d672888f688b7) (w 0x8b422484cb08b6 0xda40ae422d80ae 0x34ac0168897030e 0xe1c07b84b913d2))) (q (q (w 0x218446280e909fa 0x133c2248b49115e 0x231222dc22d00ae 0x245c47d89250472) (w 0x15b463f4239903a 0x230442781a3110a 0x170c64f45598c6e 0x67462b864b1ab6)) (q (w 0x146440a87350f9a 0x3dc10481671a56 0x18dc2208559070e 0x164c11c85990996) (w 0x82447b416780ae 0x3a9c69742399172 0x221428a80e915ee 0x110644e88c1109e)))) (q (q (q (w 0x22ac42e8c4d132d 0x78c0f984410412 0x8b422d823902ce 0x20c02b8637082a) (w 0x215a041c2350032 0x24142648e510886 0x59e19180190892 0xe1c2248a8b1209)) (q (w 0x23c440481671176 0x20c48488a51202 0x33f44344083846a 0x8b6728887882cf) (w 0x1f3211ac0eb0f1d 0x2b2c515886d1c66 0xc8c43c8849169a 0x59c265822d10d2))) (q (q (w 0x20c43980830032 0xf3c61d873482cf 0x132c07b8411070e 0x1434586422d90d6) (w 0x15242a183f3091a 0x104407484fd0972 0x21a426788490996 0x163411681870326)) (q (w 0x684116444190e6 0xd4c565422d90f2 0x21cc11680188887 0xb7a116c0190882) (w 0x112443e42df946e 0x116e28a89948883 0x110428cc87910d6 0x59c0418019045a))))) (q (q (q (q (w 0x149c48a89768107 0x29b453287c302cf 0x14ec3c5842a845b 0x2c5c2748a048ab3) (w 0x275c07a83c88ae7 0x123c24a85730d72 0x1af42f785f10ab2 0x68431b858f0822)) (q (w 0xf2602b84c90a2a 0x215c42e80570411 0x11244954587909e 0x33f446188cd0b3b) (w 0x2ffa2fbc9070032 0xae43c488951326 0x3b40858aeb0d8e 0x34bc461837915da))) (q (q (w 0x248c0d085150412 0x15c26586370bee 0x301a2fbc9070032 0x17dc43d46318ede) (w 0x22c2041c083115a 0x42a2fbc08319fa 0x3b4097821b09b2 0x132c5768e9d0632)) (q (w 0x684191859300ae 0x10ba26cc5150032 0x1cd40768e63025e 0x13641bc83cf0d3a) (w 0x6842c980570996 0x2b02097c5150032 0x22640f184d98572 0x218c07489af18e6)))) (q (q (q (w 0x242c2c98057025e 0x249c00c81a10646 0x20c49688b10bee 0x23342248930825f) (w 0x1e9450845f79216 0x3dc2fb89270412 0x15c09788c7070e 0x20c48580190996)) (q (w 0x3532041c08310fe 0x4be02b81f70996 0x2164104c3ff10c1 0x17de26587eb10aa) (w 0x222c3f983ff112d 0x17dc2ae8ce50cc3 0x387c294812f0996 0x7422483790c6e))) (q (q (w 0x4be00c84cf0702 0x64c0678e87079d 0x18dc70f86608d3b 0x85c14346618996) (w 0x245430786130012 0x299429385430a82 0x19841ab828314da 0x18dc173865f19ca)) (q (w 0xa1e27e85290996 0x1a1c40e84e10671 0x153c2a5871119ca 0x62c0ce83f10a9a) (w 0x389c310895b039e 0x18ac143801d05ae 0x133c29484cb0bee 0x1a7431b8e1f04d2))))))) (q (q (q (q (q (q (w 0x4bc224801903ee 0x326c35c412f8106 0xf8437e82bf0fb2 0xa1c2ae8856850f) (w 0x641bc8381003a 0x2024478890103ee 0x18dc5928d5f111a 0x242453a85bd0b86)) (q (w 0x741ab822c850f 0x1a7442b84fd1d42 0x357c2a5888d050e 0x202c2248b251212) (w 0x6432f84cf025e 0x4be04181f70c6e 0x23dc48783ff1249 0x37ea116c4cb102a))) (q (q (w 0xf22143c071130e 0x28fa19cc5150a72 0x275c1e4c0710b7a 0xe2c1348339103a) (w 0x68456082bf0712 0xce62c981f700ae 0xfbc1f6856511f5 0xce428889168abb)) (q (w 0x14544e284e90aba 0x164c31b822d0342 0x15c0fb84cb1a9a 0x11e424f87c28673) (w 0x115e22b82170066 0x139c228807d0bc2 0x217420b8b4f0506 0x205447b88171126)))) (q (q (q (w 0x18dc70f830505ce 0x7dc1e486b88a23 0x11f423f85588793 0x30545dd8e5e8abb) (w 0x1ed42f98bac8acb 0xf2404283ef088a 0x2714274855d0aca 0x68456082bf0a2a)) (q (w 0x7419c85710a22 0xde41c0838b0712 0x35342c982690c6e 0x6402b81f70996) (w 0x2d1c4b98d5a8793 0x2b047478737056e 0x1efa2aec1f7079e 0x61c2ae45f781ce))) (q (q (w 0x26403c809b02ba 0xd5c1da83b30f7e 0x205c2c982690a22 0x139c31b8e1f1126) (w 0x205418288f7082e 0x103a288c85d0bee 0x1534388868709be 0x144400e815912b6)) (q (w 0xffc20b85991aea 0x205447b890f045a 0x353413483050c6e 0x6402b81f70996) (w 0x38ec6a341598792 0x1cd439b84810076 0x6844c48d2f1a56 0x15c26583c902b2))))) (q (q (q (q (w 0x5660fb86370032 0x313c62b8e3d050d 0x145474687371a5e 0x23c440489051a8e) (w 0x7dc09781591202 0x105404186370032 0x30dc6a586f0825f 0x18aa0accac10492)) (q (w 0x225415c81590b16 0x20646a6885f04aa 0x15c40d891311f2 0x1ce40c44159899e) (w 0x2b9c0c4c6c70fba 0x217c0c980cf021a 0x5640fa8ac304aa 0xde41c08389003a))) (q (q (w 0x206c48988f91032 0x566267801900ae 0xafc4a28d490d25 0x2b0439b851f0be2) (w 0x18dc1e78e8f1bf2 0x2c545d0842a845b 0x150c2a4850d091a 0x10441168287830e)) (q (w 0x244c47c88190b22 0x241c2ce84cb00ae 0x22442f84fd099e 0xf2647c88191226) (w 0x17bc28d84910f8d 0x362c69b8a7f0856 0x25cc39586670cd2 0x1ce407a89b7128a)))) (q (q (q (w 0xf3c69587350e6e 0x79c0fa84cb00ae 0x103e31b84110b22 0x15c2c88411050e) (w 0x13f41e4859d0996 0x133c0ac808910be 0x132c48988f91032 0x12da044c9070032)) (q (w 0x1c444a489b70fa6 0x27220acc5150c6e 0x79c69b89b1092a 0x13a40ac807103ea) (w 0x27141c5838909de 0x3a3413385151a5e 0x132c04489230342 0x206447c8913120e))) (q (q (w 0x20c31b8019025e 0x11246a682088113 0x1ff444284cb04aa 0xe1c75388b90ff6) (w 0x14a40fb8bd106f2 0x15c31b8e1f099e 0x82622488c4825f 0x2f444fe87fb07fe)) (q (w 0x22e2143c4cb0a52 0xa1c1f683f10bca 0x4be0fb8593025e 0x23c440480fd1175) (w 0x13a40ac40fd97a2 0x23042b88071082e 0x2f441c383390ff6 0x353431b823904d2)))))) (q (q (q (q (q (w 0x56602b81f70996 0xa1e2d589fd1181 0x15c097823902b2 0x3f65e8863701fa) (w 0x230c70185ab13f9 0x2245e880fd11f2 0x22604180190cbe 0x134029840517bd)) (q (w 0x212207ec54b0c6e 0x35343f8886704aa 0x152c2c6819701fa 0x199207ec379099e) (w 0x356c2e185f3168e 0x25244db87d314fe 0x2146a487b50e22 0xe241c5863717be))) (q (q (w 0x120c24089ce825f 0x10442c680fd02b3 0x132c3f784410a96 0x644388381003a) (w 0xecc0b3809881fb 0x212427e8255076a 0x59e26787f110ce 0x1a740b386210039)) (q (w 0x152c2c6819701fa 0x18dc00c865f0882 0xe246528cd481fb 0x25b401384bc82cf) (w 0x9e08686c30ede 0x9c43a805302cd 0x9543e58193019e 0x10442c687f110ce)))) (q (q (q (w 0x7422088710a96 0x132c26783790702 0x7b410081fd0032 0x326c16d82028473) (w 0x25cc1768a7f1ab6 0x33c1e78737128a 0x7b410081fd0326 0x245453e80988673)) (q (w 0x95427e83b50766 0x133c3f888670f96 0x1ef43b884768793 0x19346ad85c30d0e) (w 0x7416b812314fe 0x14a431b83390792 0x21c43f781fd0996 0x6422084110a96))) (q (q (w 0x152c208858d02b2 0x132c07e82390882 0x22404188730032 0x48e24a86b881fb) (w 0x1e1c448853b0bde 0x351c28a86bd12a2 0x163420886370342 0x8e6265887902b3)) (q (w 0x8e440a85150a71 0x145424a8a208473 0xce60ce86371a8e 0x68428a8565025e) (w 0x21c4265823910f2 0x6431b84cb19ca 0xf262d588788473 0x2b9a11cc0190472))))) (q (q (q (q (w 0x1f7434280530192 0x34da1ffc75f0d72 0x2a6438d878d1cee 0x356c2de87d90fae) (w 0x13bc27483ff87fe 0x68428a8565138a 0xe241c5863710f2 0x1f8c0d089bc880b)) (q (w 0x105e31b8c05121e 0x132c20b88710809 0x8040f683c90032 0x3f443980190472) (w 0x21aa07ec0890106 0x300c3884239870e 0xb544fe8ad9080b 0x8e42658ce510d6))) (q (q (w 0x9a11cc5290c6e 0x10442c6816700a6 0x33c10484cb0a96 0x221412a884f0326) (w 0x3a9c45e88b90ffa 0x9e2678379070e 0x21aa0b3c5e10c3d 0x375a104c52913fa)) (q (w 0xfc445c849185aa 0x1f9416a85e887e3 0xfc41048c05117a 0x7f410081ed004e) (w 0x27f2013c6370472 0x240447888bb070e 0x4ba013c529004e 0xffa097c33902b2)))) (q (q (q (w 0x13a4097820103da 0x68428a89c509de 0xe2445c87fb1182 0x105c31b83870716) (w 0xfc4143412f8996 0x18dc2658417025e 0x22ec22d8904825f 0x6407e8027025e)) (q (w 0x250a013c0890106 0x327405480fd9cee 0x224013887a8153 0x2260c38cac804f) (w 0x3143128baf0971 0x25143ca82f305d6 0x226415c8b710de2 0x572097c59303ee))) (q (q (w 0x1cc3dc815981ce 0xed41d989150132 0x208c12a828306ae 0x152c310420989fa) (w 0x190c22489310473 0x337a143c1f7003a 0x4bc1438209065e 0x132c6a6886309fa)) (q (w 0x7dc1738103078e 0x4be267801900ae 0x30ac371807d08ad 0x22641418b4f107a) (w 0x218c4118ac10572 0x6842c982e706f2 0x24b40fb84cd1a9a 0x7dc0d08e8f00ae)))))))) (q (q (q (q (q (q (w 0x8264938515125a 0x82446383870da5 0x389c00e8927099a 0x7dc09789270342) (w 0x9c496890b0032 0x1cd41e740838106 0x8260678a66825f 0x9e013808310fd)) (q (w 0x2b9c08681f50311 0x20e0c980cf1a9a 0x35246fa80c916b9 0x1c6c6278bdf0313) (w 0xc8c0ff42878e7e 0x2ec46b189f483ff 0x22ac42e832306a6 0xece26789d28673))) (q (q (w 0x64c09743b5804e 0x24146b48856825f 0x2bac39b805712e6 0xae41f8cbc107aa) (w 0x26b4076889307ff 0x22ac43c832315da 0x22bc28a8e9a88af 0x1cd4576876f114a)) (q (w 0x2f041f883d501da 0xde4728845687e3 0x7fc15c83f088b7 0x116c19c884d1092) (w 0x7fe1bc84c50aaa 0x48a1f8c3230885 0x15cc2ac85ef091e 0x164428a84110d7a)))) (q (q (q (w 0x229443488af00ae 0x6841f887f71146 0x105c0ff81370672 0x394c6434123898a) (w 0x22ac02b8323135a 0x1bcc1198879120a 0xf3c39a87390d8e 0x8ce2d5833883ff)) (q (w 0x48c2628bc103fd 0x110c09b82328887 0x279c69441238246 0x110e31b8515191a) (w 0x115a1ffc0ed07fd 0x212a221c1370886 0xc8c4d68aed07fe 0xffe262884d1092))) (q (q (w 0x1afc06b801113f5 0x14ec05f849517be 0x1a6c3c68d710216 0x145464687e50fc6) (w 0x229c452886900ae 0x6841ff83f10fee 0x18dc1bc84430672 0x64c6fc4011898a)) (q (w 0x4411980d78c6e 0x165c6ba857f0bda 0x20a008c4150246 0x2054482887900ae) (w 0x48e20b84f51ca2 0x1a1c2d485510ae9 0x29fc3d9845d08ee 0x1de43d487d90852))))) (q (q (q (q (w 0x15c2c884110eb2 0x23dc4828925050e 0x12da119c417102a 0xa1c13387d90fca) (w 0x2e2a133c5150c6e 0x36ac47d87750b22 0x15c13383ef07da 0x271427484ef0aca)) (q (w 0x99e31b81a10a2a 0x1f1c56e89f900e1 0x1f9453f8c8d0bde 0x23c448482870fb2) (w 0x271427784e904ce 0x8cc0d085150aca 0x48c20b86370aaa 0x35bc1fd842680e3))) (q (q (w 0x1e443c4869b0e56 0x1d1c02984950a76 0x3f2091c75f13ae 0x25cc3c68c9d1676) (w 0x1f943ef87e30e7e 0x13bc09185ef0cca 0x145420889c512a2 0x21cc43c887d0342)) (q (w 0x155403887ef10e2 0xe241c584170c6e 0x29fc2dd8cd880e3 0x205447b82870fb2) (w 0x36aa07ec4c5082e 0x1f943f182870dce 0x68428a8565191a 0x131420b863701fa)))) (q (q (q (w 0x10542cb857f0bda 0x25cc3c680a881fb 0x1f8c27784e90e7e 0x32344e287e50fbe) (w 0x21c443c81a10a2a 0x15fc2f680fd0fde 0xe2c1c480710b2e 0x131420b84150c6e)) (q (w 0x15c207822c8153 0x117424c40fd8b22 0x1f4c214842b14fe 0x62438c89490dca) (w 0x15c61b86990ece 0x1fa091c19d0316 0x3f409185f10446 0x241449284110b22))) (q (q (w 0x105c31b881511ee 0x62461b407f8b56 0x315c1e7881511ee 0x1f9439f871b1312) (w 0x165c2bf85ed0cce 0x105c05483c900fe 0x105426286370022 0x123c24a89a08023)) (q (w 0x16442b985590d7a 0x2752054c5150822 0x231407ec597045e 0x230402b81a10152) (w 0x21ac45d88b90ff6 0x10541c3838b0712 0x2492091c4c5082e 0x8b648288c1119a)))))) (q (q (q (q (w 0x4409182338b56 0x131408181230a62 0x4620a801101fa 0x10bc1f981e30ad5) (w 0x34ac39f80ed0976 0x15c1c081931576 0xae40d28c168247 0xc8c2c881230a5a)) (q (w 0x2414455892500ae 0xe042d5838100fe 0xe0475f852c8247 0x99c4dd898884cf) (w 0x25c61b42678702 0x25fc4ad881511ee 0x1c6c4c48c57079e 0x105c33387e50e7e))) (q (q (w 0x15fc2f680d704ce 0x105431b81230b2e 0x25e1c083c90702 0x291206bc3810465) (w 0x17b42b486670b76 0x35c2cb857f045e 0x741c080970a32 0x6426284150022)) (q (w 0x461da8637004e 0xfc40c9845b03fd 0x241445583390996 0x7fe2cf8bb28247) (w 0x229445780570151 0x14542b281ff1146 0xe2c09181a1082e 0x12bc45742678712)))) (q (q (w 0x7fc28a8a5b114a 0x18dc09184c904ce 0x132c26489048247 0x48c038807e83ff) (w 0x1c41e4407f83fe 0x1fc2cf8bb310d2 0x2a2038c1ff13d6 0x230446280570342)) (q (w 0x21ac45d88b90ff6 0x105c1c3838b0712 0x8cc298407f83fe 0x27ac0ff810300fe) (w 0x7180e2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,14942159955973048942596),(5,869298094390616118),(8,9298136404228440039489),(11,26598766346968594762637317),(12,8523358232),(14,1523770),(15,100616455266454),(16,257522057164194992526507319301),(19,1135032463845744705),(22,125357748953229),(31,1612345848116297735),(44,9740205143287027277828),(45,9740205152083120300036),(46,7969700589106730508421),(47,65289410679056260041703569),(48,83572548509828),(49,109961364447364),(50,7121289991997915218074),(51,15973802150),(53,846779545894019228),(54,16980484196),(56,41875327093686513202646431891133571097),(58,1148524020469555370),(65,172878065485981750331012313990240239943686),(66,14942214005766452543494),(68,123709555318817),(70,846773498580123788),(74,1540314091997560902),(75,38053695134325763592481913587727032345),(76,95668115996806),(78,90673421332635070482382865),(85,112162736808107),(87,1139539363417735222),(88,123708548628632),(91,105015240040582),(93,130857723297937),(97,139653346230425),(105,139652540924057),(106,163418362088262686699541282820),(107,38219848633798575845139973168181878809),(109,729669461565677620),(111,9371761230047717007486),(119,1396146123604959251),(121,1582191373794258791636246970105860),(126,1040457422568210614),(127,10604445847),(128,12215107735),(135,828762947824410776),(137,8707894650262691020944),(139,1441187617638162449),(140,983017480915911197967628943364),(141,4685909879624168808484),(142,828748653367836808),(151,1855518784765534233),(157,16980385832),(160,25942680003081725013854013281011702741382419578886),(161,1391682112034029665),(163,1878069770264682516),(164,4686036000204541804589),(165,9408708775686396182662),(166,17114652870),(167,1013428677172789396),(168,1396185707433091110),(172,8117414157133615825029),(176,96725650673923516201844767),(178,1582208708279871308746537518120969),(179,1044949476518002861),(182,17613853133046236291952358486117171206),(184,130869688240410236721250326),(185,797232802361991302),(188,77076142272404161911980166),(189,10403119255),(190,103366643761308),(192,101167352037535),(196,119997251088368065889640454),(200,84628054184644544429195281),(203,38388006927212796845596708),(209,309521885785522502704942096409),(210,53339005747377583416729117661046448136),(211,783714856385847430),(217,252563344060155608334577418256),(225,1860039978726645785),(227,106115154485405),(228,89464348029142592689324040),(229,1008911880453062808),(231,4686035995256739479588),(236,124825206662251983023669283),(240,105015105847459),(255,123158724812825),(257,11419197076555677939049360733958707010131013451780),(260,2287643992258494275606),(264,1035953820524650598),(265,125356406571173),(268,9334921798841802350744),(277,88859774429864186681286690),(278,69521499670006186899742745),(279,1044962120432009381),(280,126455515504802),(282,1035927430970384486),(284,4501469480276046815268),(285,1540284405183340569),(286,1148539964193185864),(296,812120101421584147896101838865),(298,7969849226587675009158),(299,6085460710890110692861538700902412),(303,10805772439),(305,16980222140),(306,123708548628673),(308,4612140924325849374761),(309,14496997529),(310,4538385488073688784932),(317,2398342472200047796249),(318,16980484284),(319,125906229338246),(321,102815948365981),(322,36876037982423024912449577),(335,124825649438156246720266278),(336,973040820109890091590711558148),(337,9372008967614943248592),(338,15436439719),(339,30527775301252385926938665),(340,1144045712696983723),(353,14905257468874591666192),(354,58337570675921678262050950),(355,97318390186118),(361,16980025501),(367,815246650846314536),(372,2048741265249344318599826751258632),(388,12617969301671677190183),(389,163283785678918),(393,201),(394,972891882211803272),(414,584365431650461100515561529484),(419,139104060186811),(438,139103321890973),(454,119686534117683002794442758),(455,9408708772936878891142),(458,1720444883153936415),(461,262472608284849956899566780422),(462,2555776748051376657561661292544006),(463,2555776747748960717202868393869318),(465,14564253849),(468,869299743725060230),(469,7121289989799294533766),(473,1876193),(474,1135030814578303041),(481,11437445230550092947478),(482,123616244075262640916799494),(492,31435871735614796516868118),(495,2810165),(496,2398315446753187569689),(508,1459208065542299652),(509,1459221259950268420),(513,102816485245085),(514,169882734321714),(516,1044961021390069893),(518,139100570427549),(521,179227241021511),(522,1638599),(524,1884359),(544,15100330024),(547,940928126220059082455077281833),(548,1892577),(549,15503646901),(551,1950114167680049193),(552,1917132),(561,31435871735616445784309782),(564,130856716443824),(566,11806353092075116109849),(568,15906676860),(573,421963096293697819982762478461981328277508),(578,210560839303200),(579,1031427131153162388),(580,732891636823335266546228731940),(581,1860035029313708057),(584,4501446940837164785689),(585,1932100871501103177),(587,1513254010118275088),(588,1513262256791060496),(595,1008921229187940496),(599,1724935288642060361),(602,4612235514213554298921),(620,31434469589394466420293640),(626,15237560095721850101786),(632,1630311),(639,1139534413333635112),(641,139103321940125),(652,67706561085287940575526937),(654,980480551153464649256701919238),(656,12913288357932669026334),(658,15034212510),(659,17047478430),(663,589382020818824303714407374620712511971334),(674,1013431976714674336),(683,20771337609745775615846075549136060422),(684,2109610787560398836092710112460808),(690,423386745632137223),(692,129757876101284),(693,15369535652),(694,99517413482653),(695,1044961021390069924),(699,108202919607636519910105135),(704,15705350341),(707,37222440814555701868257247352846516249),(717,1148544912062808209),(720,15839568073),(727,13134581738870691110980),(730,76471494886121965623959606),(741,11437445230550361497641),(746,9335119977567713230892),(753,9335119983066949713964),(754,31435797993673398440861732),(755,16980418765),(757,1582206226354241226135316910358532),(762,1648386740300103726),(763,1008895387510153312),(765,1396149973036736537),(769,89464237222583958203867144),(774,93698835389548386222252057),(776,1139513522411446420),(784,549493034568818724),(787,188574432247858),(792,1860043277261799497),(794,11806353092076055748637),(799,3800484182882397888553),(800,139653010686105),(803,1900697),(812,8707800064226497896588),(814,76773578762594728556044414),(821,1445725305683034163),(828,1148548761897123998),(829,14351864145614343290884),(830,14352044320389790793794),(831,14499438098204019703812),(832,101167217803417),(833,1825580282690812405835944039596036),(834,14647012050793696116740),(836,128450877253388956818538501),(837,15089733908562725355524),(838,15089787958356128956422),(839,2398342471100536193044),(840,93394131737694472273362980),(841,14610172612439680614406),(842,3481897),(843,3514653),(844,14351918195407746891782),(845,3547417),(846,2398355981898612973593),(849,1387137825308483604),(851,3219725),(853,3350797),(854,3837386678229071609881),(855,14462598659850004201478),(856,129660762420795607546544150),(857,1139515171880017964),(858,126940679326662691903455254),(859,8707732492637753811089),(860,21103644591356310488466182758950109190),(861,209465153175602),(862,4685968447862754517065),(867,3449113),(869,3514649),(870,84628386370159656615223316),(871,3219739),(872,855787295844180131),(873,38386973837465631710421017),(874,28683330126454147512456834814838538996538088325138),(875,3416349),(876,76472675121944018016419881),(877,3547421),(878,237502699683890),(879,3481929),(880,3481959),(882,3514697),(883,3514711),(884,1396149973036736550),(885,3252519),(889,3449129),(890,93393320049403090069430308),(892,3547433),(893,3219755),(895,2941209),(896,3416365),(897,15237474524029119815705),(898,3481901),(899,3547437),(900,3416379),(901,4237311745022750506392440503135045280143114246),(902,11252811141231138619396),(903,7971749565248537874576325514248198),(905,2398315446753187594260),(906,837765198806908986),(909,3547445),(910,2547993),(912,3449143),(915,3547447),(916,3383611),(917,3449161),(918,7564011834922329342092),(920,15385147566806989709348),(921,108312097063049),(925,9335043398780720775196),(927,3547457),(928,3187055),(930,3219781),(931,3252549),(932,11990680904179520684036),(934,3763460089245669244944),(937,14499618272979467206722),(938,15705145479),(939,109962035494984),(941,1013431976445870225),(942,1265580220942295060),(943,14610298737421724516418),(944,89464347790447414392070149),(945,10872717352),(946,15053020595190753755202),(951,3383639),(953,1589822351414444054),(955,139648849444990),(957,125355198283876),(959,15100977305),(961,89070911914012),(966,3514721),(967,126454709911654),(970,3416421),(971,3449189),(973,2924887),(975,1013416030708703366),(977,3449191),(978,1400689309610868758),(981,3568225410830828503389053222119651370225238022),(982,89070643478552),(988,138549337817212),(989,227057339220018),(990,229256362475570),(991,123156175028320),(992,15385071002865149321257),(993,6899906537417474179206),(994,7527136376017900625984),(996,1396149973036736534),(997,1026906480504512540),(999,37782916796574630708518941),(1000,119697676230353639839383581),(1005,103366375415956),(1006,14647012061241271173124),(1014,1148520721598988442),(1018,94568872706092),(1023,257510268550921167363928932360),(1024,2048741264040418498981349084528648),(1031,1441221704109482016),(1033,139103926198300),(1064,3579091739248066953286),(1069,9334894769545576546332),(1083,128657692524572),(1096,12986944728738331992096),(1108,26598766346969694072938504),(1126,463910897484898329),(1127,53328394526728),(1128,314473645795076575262272897056),(1131,8412553061708635938874),(1138,16980025517),(1146,990910679035838597),(1160,230913347657850),(1162,1013405584475791494),(1164,869299743993495686),(1166,106114751643782),(1168,828762947555868816),(1179,3925075450783760364111038990293330569898098694),(1180,1540284404780687391),(1181,1396170314471628838),(1182,197370525270066),(1183,9334876759543167590463),(1184,9408708775135029731462),(1185,193133457167108237248782532614),(1186,3416373),(1187,208915598770235),(1188,3449141),(1189,16980476129),(1190,2150158270771006118228631549427716),(1191,77076068507949713904205980),(1192,563003285842886726),(1193,13208332683067894718505),(1194,169328482099220),(1195,1387164214124494893),(1197,169328750534692),(1198,1482905),(1199,3481957),(1200,2924853),(1201,12961453738225985678134984434667036678),(1202,2629929),(1203,3383607),(1204,2629943),(1205,31132238197548901095252000),(1206,3383655),(1207,2941285),(1208,15570755765),(1209,3416445),(1210,842272639073714204),(1212,1507481),(1213,1499289),(1214,3121473),(1215,169328750534676),(1216,15705317597),(1217,8744806153361328636064),(1218,209461327675424),(1219,3121461),(1220,1441205211435089945),(1221,1387164214258737193),(1222,1387137825644060713),(1223,15369347236),(1224,1396149973036711961),(1225,106390084249006641569333277),(1227,103366241058973),(1228,106115422937254),(1229,15570837657),(1230,1148524020670529670),(1231,11400484171913575448596),(1233,125906229436550),(1234,8560320677881603981457),(1235,1544804497485185075),(1236,1148522920890466438),(1237,3449175),(1240,1441205211434917905),(1241,12987079838376689074208),(1243,3383679),(1244,1148522920622030982),(1247,1396146124410372121),(1248,11437445226701466705945),(1249,228702781046816),(1250,37783433305411993916342304),(1251,15570739353),(1253,11843246596168608317472),(1254,4612172457769041264672),(1255,33249297426094277889032262),(1256,16980082845),(1257,1876184),(1258,127558718529700),(1259,2150158270771006118235229424582662),(1260,217896187293811511616619069460),(1261,7379472288206509449257),(1262,139102785077397),(1263,14966554779),(1264,2548009),(1265,1337599329254555670),(1266,1031427680908771462),(1269,15504023768),(1270,14497013941),(1271,139102986444981),(1272,15906472109),(1273,105563988983872),(1275,127558718398628),(1277,98966919217204),(1279,139103590424749),(1280,16980082861),(1281,16980123821),(1283,2548021),(1285,869292046472691846),(1286,101167351906343),(1287,9408708771837367287942),(1289,58337607600940520832213126),(1290,118477608307068424572575750),(1291,140203706032311),(1292,1013416029299327112),(1293,1387138925356941332),(1294,15570903224),(1295,1607853794636169308),(1297,91820294979716),(1298,1148524020201087126),(1299,208915598639163),(1301,1711437685778587693),(1303,17114652862),(1304,1148519072331456662),(1305,139102986346669),(1306,846776247359135892),(1308,1860043276859023382),(1309,139102986444973),(1310,196266382622740),(1311,11400650846886532259876),(1312,1139515171880018074),(1313,869290396399935622),(1315,13134568225872584024105),(1316,17114579055),(1317,16980123805),(1318,1441256888481480736),(1319,139102986346653),(1320,1139514622123343916),(1321,1769673),(1322,1148520721666203798),(1323,139102986395805),(1324,16980074653),(1325,1720444884831969342),(1326,846779545894019226),(1327,1139541010738348096),(1328,140203168948386),(1329,1900769),(1331,279253417023684628),(1332,129758077452517),(1333,14497095833),(1334,846779546565075101),(1336,208915598639155),(1337,1396185707433091094),(1341,11585127269531094761514),(1342,1013430876934242449),(1344,8486529193584326156325),(1345,77076142290422958602297478),(1346,37782732306603249683062825),(1347,129208187412646),(1348,124828380101244950839754825),(1350,129208187412678),(1351,16980418780),(1352,139104060186805),(1354,869297544769216676),(1355,139103322013844),(1356,37783433354953237272592409),(1357,1876152),(1358,89464311009554755215458312),(1359,89464311135655545251635236),(1360,114861087508179586827198500),(1361,170436516528135),(1362,11437445230550093021225),(1363,1387141124380270633),(1364,940942028867007175288410570788),(1366,12483518615),(1367,71334187369106840803901597),(1368,15100993689),(1369,972890232608497812),(1371,32644797613767974040444964),(1372,139104060448973),(1373,1441187619047448601),(1375,1337604827618082848),(1376,31434469602905265302405128),(1377,125355868725285),(1378,13490389145),(1379,1892553),(1380,99139185693987378546917384),(1381,103366442524829),(1382,103366442524825),(1383,1581209),(1384,26598323548540835505274888),(1385,16979959965),(1386,11363649243207575085076),(1387,1582191373794443236556237485244420),(1388,169328482099236),(1389,2398342472200047820825),(1391,37783433354957087979618340),(1392,37782916828106975730884644),(1393,812120101421584147896101642248),(1394,1396146124611698710),(1395,26598323611591230288461832),(1396,14497161400),(1397,26598766324441800062976008),(1398,104465887043734),(1399,104465886789671),(1400,1843401),(1401,1646776),(1403,842272647731773588),(1405,2398355982999064150041),(1406,16980459741),(1407,1711436586065600541),(1408,1711436584387567645),(1409,107602883934420192935084068),(1410,2941225),(1411,435579043897361967706576557386363226685446),(1412,16980345037),(1413,2810185),(1414,31435539694226968511299652),(1415,140203303690438),(1416,188026622509126),(1417,10330573028282805157896),(1419,1540284404982284358),(1421,131403183644834),(1422,8449455559257554714764),(1424,15369773257),(1425,1062977070777999577),(1427,1387138925357015081),(1428,125347882704933),(1429,7121294495598011400220),(1430,1720506462113882234),(1431,1062977070777532485),(1432,11400556238304780271652),(1433,1071985917890527405),(1434,1148547111555825837),(1435,126457259827301),(1436,130855642439825),(1437,208915598762029),(1438,11437445230550093045801),(1439,1026915276597567525),(1440,1144019321196298385),(1441,127555160891501),(1442,1026904281481256984),(1444,1035937872303824921),(1445,17114685630),(1447,1058450378587480221),(1448,12752183431),(1449,209460522156052),(1450,1396207697397170198),(1451,52177918776150750376049100243536674834),(1452,89464348038150891455676424),(1453,3691774914281344386526094347763736),(1455,13208364209366676987945),(1456,9408708773487305949344),(1457,1008908027799535670),(1458,89464347903039054343880729),(1460,13904122818233013486354436),(1461,7379517314305567694857),(1462,139101174407316),(1463,1396148323769245737),(1464,89464237222574612355031048),(1465,1062181872851422762905601449992),(1466,1892568),(1467,17114194087),(1468,314463368523481624088825462792),(1469,1582191373794258791633498526580740),(1470,106179065807071620372715647736749119029252),(1471,17114316895),(1472,17113538623),(1473,2109625633168246083508376011325476),(1474,1441187619047579689),(1475,1892536),(1476,2251510887994791519974630409420804),(1478,12138353934861957513224),(1479,846777897163530403),(1480,2072764),(1481,2398355981899552628777),(1482,16980484140),(1483,90673421170501635002310673),(1484,89464347758918368374235141),(1485,3122224120148755144278218918196238449356472324),(1486,106115221594269),(1487,2576128492272046993798200480104454),(1489,84628054283725385901481992),(1490,13208332683067894841382),(1492,13208332683067693391913),(1493,210562785673286),(1495,13134969046789176180772),(1496,103366375415972),(1498,544750141209241382111973376052),(1499,1876121),(1500,8486331036855291912342),(1502,154487692656662),(1503,128656552149046),(1504,1008892082800304153),(1505,12819038359),(1506,101167352037528),(1507,101167351922727),(1508,69954355694689031828026705914550755336),(1509,107599010100150317097525289),(1510,128656552132660),(1511,1720444883153985595),(1513,2190757759251544668352068463411268),(1514,12138426030394045923364),(1515,2109620692289638907222691686940680),(1516,262470492148165809933201719312),(1517,982954919263072627079889969158),(1520,2398315445104255696916),(1521,2941237),(1524,11400556238304780255240),(1526,128656552230976),(1527,15570837687),(1528,1044929675845353516),(1529,402940849268354554979701151309569871519752),(1530,1148549307223376006),(1531,17113669695),(1532,11806488200064876650521),(1533,176475173437476),(1534,100617461162007),(1536,15705145384),(1537,227057338966066),(1539,1540287703718494281),(1540,1441187618846269481),(1541,1441187618846138393),(1542,3246942226540660965384),(1543,1585320401054588960),(1544,1139514621720625180),(1545,869298094457921684),(1546,1261056276323049479),(1547,11806488200064876781609),(1548,1441205211435089949),(1549,15975173135896802664489),(1550,13134568226422339739683),(1552,118479416146543790589607942),(1553,17114710079),(1554,1139513522141954092),(1555,139104126533676),(1556,139104127287360),(1559,1148524020201087142),(1560,1396148323769114649),(1561,10920940892388331905032),(1562,89464348029139843910148101),(1564,51509167028041400470556865141441429508),(1565,227055057289238),(1567,564532698138107373520033136656),(1569,125906229436460),(1570,812120101089506725772310945817),(1571,3501383072076922303766703468608220092350824471),(1572,869298635421351964),(1573,84628386437721347741392904),(1575,1441187617638129681),(1577,628911625031406149845175746576),(1580,487343506080447073778529000614529878794276),(1581,250093812170447533423001124868),(1582,17114685662),(1585,10920972448372451778596),(1588,13134563722822712401961),(1590,1042375133937811755300500570147),(1591,3121481),(1592,572010482949873689),(1593,100617461989524),(1594,139103724937412),(1595,8265010643660253265948),(1596,31133308239319462188605481),(1597,842272647731642501),(1599,1044962120432009378),(1600,37782916828106973113630756),(1601,13540261456164526620678),(1602,980563363679120083354257047618),(1604,209460522270756),(1605,17114718412),(1606,1720444884832075873),(1607,37783433354956538223435817),(1608,37783433336941040000933929),(1609,869299193298288797),(1610,31132533327438582426968072),(1611,6653214727822437208897846946111496),(1612,31435539694226968511299592),(1613,208915598630941),(1614,1441205211434975257),(1617,14499438109751106387972),(1618,193138595101796555179694358532),(1619,140203236565190),(1621,84628054184646193965113349),(1623,2941239),(1624,272378244514438206082985115689),(1625,8560302678878136598664),(1626,14497095861),(1627,15101141144),(1628,14497095863),(1629,128654404575399),(1630,1441205211435089951),(1631,1441205211435032607),(1632,1135009372893569078),(1633,208915598680155),(1634,16980418748),(1635,16980467900),(1636,16980418785),(1637,1139540462862180509),(1638,2048741269480400219812491260272662),(1639,16980385980),(1640,12654961887705280823366),(1641,84628386437707053687554068),(1643,1900745),(1644,129757943210201),(1645,3468384220218468253716),(1646,14497013913),(1647,1843384),(1648,169882734575666),(1649,3800484176835083935785),(1651,17047478433),(1652,1144053409278304382),(1653,139103590424733),(1654,217894071489092187435565219848),(1655,29318849481636657039089684),(1656,17113669727),(1657,1445689568937811990),(1658,140203706286303),(1659,17114710240),(1660,13208364209916567371849),(1661,227055460089926),(1662,15100993717),(1663,118757188673605),(1664,208915598770227),(1665,1646745),(1666,84628386370166254490329113),(1668,1148520721598955670),(1669,139103792046297),(1670,1582216129874555527191914881269764),(1671,229256563998828),(1672,127558449815705),(1673,230901804302368),(1674,140203706007647),(1675,31133566534280436378812438),(1676,103366240927781),(1677,3712129136497344493447508459798620),(1680,6267848945353055470842849171677192),(1681,240189081934130612529021452294),(1682,31133566426172603503026198),(1683,1648386740300128302),(1684,106390084249006641569308697),(1685,26598766387492194846162952),(1686,238047824592932),(1688,973114565064546966433114931204),(1690,63144577091456966753701091441725644806),(1691,419240837358325359305714266051415610802180),(1692,855785096552390815),(1693,1148546011037622449),(1695,22972247214591635689095172),(1696,9408888922420270260384),(1697,982954919004746136508650536964),(1698,107605761608481292780216356),(1699,567611759686263561220191520715571594469382),(1700,119997251088368065554096134),(1702,26598766346961997491544072),(1703,628940037776913478527738871934),(1704,140203303690440),(1705,272378244514564324465945534489),(1707,106390158035981287140098077),(1708,1148545463832084614),(1709,208915598762085),(1710,11363649242107258019859),(1712,93700237206988899345645609),(1713,1031427681110368419),(1714,1720444885033295934),(1715,108312969625734),(1716,1711437685778554909),(1718,129208120033446),(1720,84628386370172851560062996),(1721,9371990951015799455918),(1722,1044962120432017571),(1723,1139514622123278364),(1724,65139919988403118505392991128179048454),(1725,17114316975),(1726,17114341551),(1727,7121289991998519304368),(1728,869295345544437908),(1729,5756068766866727477272),(1730,1396183508611162134),(1731,1720444883153936439),(1732,14020376775865171681388),(1734,3984960646211776692265),(1735,99516675170438),(1736,12349530247),(1738,7121294492840642314268),(1739,2150185509078721673959301611405318),(1740,7261949466167027599005732030693398),(1741,127008962560166),(1742,4501446955131822555158),(1743,302088503041446059126781526041),(1744,140203705983159),(1746,13171470721769148268614),(1747,8781695137358022049953),(1748,1720444885033402462),(1751,812120101421584147895967424520),(1753,980563363679120080605477978178),(1754,1612345298226061350),(1755,1139522868528709684),(1756,106389051208817216156344337),(1757,13540207406371123019780),(1758,1139540461855711389),(1760,1139539363417718836),(1761,13134568225872584187940),(1762,15975276702193544249364),(1763,139653681873022),(1764,107598235323386771469148165),(1765,10330613560679719968788),(1766,139103993036973),(1768,15975348768584749072420),(1774,139104060137645),(1775,128656552067116),(1777,129661131472797063147208772),(1778,197365894365220),(1779,31133566412661804620914708),(1780,2072813),(1781,855786745148711066),(1785,17114579007),(1786,119988322805682997972582406),(1787,15101075639),(1789,517250301749810843667535316035428029693958),(1790,1711436585126076493),(1791,1711436584656314445),(1792,3984960646212179370025),(1794,869290396399902854),(1795,84628386437713650757320721),(1797,139104127205430),(1798,12819316891),(1799,106115490029732),(1801,1067482317055295675),(1802,7748194942241065255946335701008450),(1803,89464237222574612355031065),(1804,1053963820920447028),(1805,4685765761137155350569),(1808,38388006895683750492110877),(1809,572010483352559645),(1816,139104127189044),(1824,1540282755513311263),(1827,96720043016884332018540606),(1830,1441187617906696224),(1835,8486358061202238005398),(1836,9372085528807869751422),(1837,16980484300),(1838,139102986281117),(1840,56826413320329801267052684),(1841,8377259148538916634399039143215166),(1844,1387164214124453908),(1848,1540279455770124307),(1851,12986944728738331762705),(1854,38387896215218208723419168),(1855,13134644787066249257001),(1856,15385147560757058314260),(1857,15906676940),(1861,1031432628711235718),(1869,1540287703919870025),(1870,3854113441943308833141401689243721),(1871,10957861432924001845286),(1872,563003833450930212),(1874,29961965646352615401808146135582077422675828219910),(1876,125906229436456),(1880,139104127385640),(1885,1139509672307753004),(1893,1139516271391645760),(1895,16980074669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1724140 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35a03fc1ff012d 0x7403f851913d6 0x9c00c801100e2 0x3ac3df4011876a) (w 0x1fe2ec856680e3 0x1a6c37c82b117e5 0x2c5c23887790c32 0x25e0d083790d72)) (q (w 0x25c73187351311 0x12542f685ef0b3e 0x1af4463848d091e 0x10442c888cd0ab2) (w 0x68441088fd1236 0x14544858057099a 0x12ac2388566812f 0x25c498859713d6))) (q (q (w 0x441da8027124e 0x46008887f0032 0x86c3318095063d 0x1dbc4b68db50aea) (w 0x9e1bc84110a96 0x25634c87670931 0x170c2148c6f0c95 0x7cc26c409787ea)) (q (w 0x35e0fe81968153 0x48e2e485c10ec9 0xd542da419789d2 0x2132119c387127e) (w 0x15c05485030326 0x21a445688ab0b26 0x1c44013844084cf 0x33c5f082f310f6)))) (q (q (q (w 0x9e59484cb0326 0x15c05481871305 0x162c013885f1092 0x13ec281894b0c56) (w 0x32ec18f4027899e 0x196c19f817b1c26 0xa1e284835b1482 0x164c02b8bc10151)) (q (w 0x99c013892310f2 0xde41378233050e 0x15c05440278206 0x99e43488ad0b26) (w 0x3534560859310bd 0x158219cc0570572 0x3c462d84210b7e 0x224429d8d57126e))) (q (q (w 0x1b2c3c6895f020e 0xaf402687190e2e 0x33c1f08d4d05e6 0x21ec43a88711092) (w 0x15941338b290672 0xe2c01381a10a2a 0x8cc26582870712 0x9e081837904de)) (q (w 0x2cfc14383e110ad 0x9c43988a50572 0x9bc11983790206 0x213c28188c0804f) (w 0x132c0548d4d0342 0x22740fe859300ae 0x9c461886b1176 0x20a013c233070e))))) (q (q (q (q (w 0x7dc40c88f91226 0x216c42540839a9a 0x20e02b8082850f 0xce643c84ff10cd) (w 0xce4041c083050d 0x133404142878996 0x20c76788668107 0x20e61286b3050e)) (q (w 0x9c0418ecf1119 0x21e2013c3790466 0x12a454740838276 0x74013823393a6) (w 0x9e00c80110702 0x252a143c3551721 0x99c52843399bd2 0x215c0fb869c8703))) (q (q (w 0xe1e43988a5120e 0xe061c082631b6d 0x1bcc42f86031aed 0xf3c59f87390d3a) (w 0x204a1c4c05706b2 0x28042e78b3f0d3a 0x29641c486550cae 0x30643358cee8713)) (q (w 0x20c4248515019e 0x29645e083810712 0x2b4219cc2870672 0xce41c34381819e) (w 0x2dc2143c28714b2 0x29ca19cc2b9157e 0x2fe407b873512ce 0x252a1c3c84910d6)))) (q (q (q (w 0x14342a0849d1cb6 0x133c39a89b70cd2 0xe2632183cf09f6 0xe2e42788cd10c1) (w 0x11241c581930711 0xe1e1b68cfd070e 0x1f6a0d2c1a507a5 0x18bc1b58a330966)) (q (w 0x388c42543b58646 0x69415c83b51126 0x2f0419189710b16 0x34ac07b88c0876b) (w 0x2f041da85871c46 0xb4c02b81ff0c86 0x6842428bce876b 0xe1c1da83c990f2))) (q (q (w 0x22ec13d8856870f 0x276a1daccfd06da 0xed627d83b51466 0x22ec42b83230819) (w 0xed44828c711c46 0x21321c3c38710e6 0x1f2c4ad43b59d76 0xf860fb895a87a7)) (q (w 0xf8444a8c271995 0x1c6c60b83b507a6 0x143433487e50e7e 0xe240c381930a86) (w 0xe1c32184cf09f6 0x164c5f483e08713 0x99c1da43d383ee 0x248a133c8ab1c46)))))) (q (q (q (q (q (w 0x26dc4a283e1179e 0x99c40787350e6e 0x2b4c70d889284cf 0x99c0d08bc11156) (w 0xf22133c3870712 0x242209dc2670276 0x46c48284490472 0x21cc452890703ee)) (q (w 0x7432183870276 0x9c0088019050e 0x31d454685808033 0x8cc00c40278b3e) (w 0x277430840118022 0x251456c401986aa 0x4ee65284c08237 0x1e944c889a70475))) (q (q (w 0x8ee67d87108473 0x212a133c0570671 0x220a143c35306a2 0xa1e143884d06ae) (w 0xce6424836910cd 0x21821c3c5a313ed 0x168c66b438984f6 0xf26750801c876b)) (q (w 0xfc66b480cf16a5 0x1243ca8baf086d 0x46189801087ff 0x24c15580ff15d9) (w 0x27da049c323178a 0x10cc05a8061004a 0x1e3a012c401086e 0x2d644b80618506)))) (q (q (q (w 0x9626985a30049 0x8e2155c7790979 0x8e607b84c90a2a 0x1222200c4c91365) (w 0x36c5da440d83e6 0x105e00487ac881f 0x25fa08cc1190d09 0x250a217c2d719c2)) (q (w 0x93c53d44378142 0x77458d444385c6 0x116e36f842a88af 0x19d4339852317e9) (w 0x7cc6e8879c88e3 0x11c223bc58f1cfe 0x51c39b44858136 0x127c16781668913))) (q (q (w 0x10262cb840882cf 0x1fb425bc17f0a49 0x94e1298b568977 0x98c32a85b308a1) (w 0x194a26fc67304c7 0x230227ac5dd0a16 0x21e227fc8d506f6 0x1e1c29b450383de)) (q (w 0x114428085448a17 0x192a288c6710bf2 0x34044c84519930a 0x147e1db83188a37) (w 0x2ea2296cb8d0851 0x1442298caa5195e 0x14463388601122a 0x3a049c0930461))))) (q (q (q (q (w 0x2ec43ed81dd01ca 0x36441db8353067e 0x18f421745398646 0xa7e126829e885f) (w 0x13d632984f51cb5 0x151616a82d71169 0xd6e1ad83b709bd 0x11c22aec5dd1571)) (q (w 0x12241e745619372 0x15ce4e583ce8913 0x161e04c89a91af5 0x30cc12382231949) (w 0x165e46688a4848f 0x27622ceca7d0ac1 0x3dc1e145ab81ee 0x39607287f48b6b))) (q (q (w 0xf3a2f4c2011a85 0x152c6a945ef99e6 0x130c3cd8dc28be7 0x78c26580f70a1a) (w 0x100c28884110b8a 0xcbc43e887310f6 0x133c2248a5313a6 0x1fc443c886719be)) (q (w 0xf1c081886b10fe 0x14342f68d528c23 0xde46f986730c27 0xdec16e8afa8c33) (w 0x184400e886b0cb7 0x19864b08dc28c23 0x7ac56c81fb1a6d 0x1044220466395b2)))) (q (q (q (w 0x10c443984cb161a 0x162c07484b907e6 0x18ac197850d091a 0x133c66f85430a92) (w 0x18440c3887909fa 0x198a308c3c70206 0xe0c15e870b130e 0x13bc4e64663870a)) (q (w 0x321431d8123129a 0x7ec06486850d16 0x2b644aa8b3b03d6 0x327439b894512e6) (w 0x2c6c33c46658342 0xd044cb81dd0262 0xdec00e8353067e 0x3aa4201466986f2))) (q (q (w 0x146e2e2851a8cd7 0x2642335c66b10f6 0x25cc335801d05ba 0xf3c39a873712ce) (w 0x21fc29486690342 0x198c332466990ce 0x21d443887ef10d2 0x229438188ae8cc7)) (q (w 0x10540ff8ca70bf6 0x1cd44b385290626 0x22b2332c1a1079e 0x25cc33285fb0a36) (w 0xf3c39a873712ce 0x19a443f81a10cc6 0x46228dc8670c22 0x1d7c08cc2ed0192))))))) (q (q (q (q (q (q (w 0x13a431186390c23 0x2a6400b894509de 0x1842331c737139a 0x192c328862309de) (w 0x21aa308c63b1676 0x7f456c451b8a36 0x13d628484f48ccb 0x146a334c9670bf5)) (q (w 0x32415044f589ea 0x25fc4ad86af01a2 0x1ca439f871b02c2 0x1f343ec82bd056a) (w 0xb5c31e864b1532 0x14ec20f805a8543 0x1a6c3c684c30216 0x1f343ec87d70ede))) (q (q (w 0x1844325405b8992 0x19ec28b869f00b6 0x3240f58ca51a6e 0x16e17682eb01a2) (w 0xf3c6918e41073d 0x1f643b7873f03d7 0x684311864b0f9a 0x1ce40f5451b8992)) (q (w 0x16c38889490ede 0x68415e82b50a36 0x198c64e405b8992 0x16e26481a100b6) (w 0x188c3af84e91389 0x7ae0d082eb1a92 0x130c085841f092d 0xe7c3a9816b0ed2)))) (q (q (q (w 0x14ec29b83cf09d2 0x1dbc365878d0e72 0x7ac38887191292 0xaf415a82710736) (w 0x17242e084c90342 0x4663ee811883d7 0x107e3af863b1909 0x1ca439c816113ad)) (q (w 0x2714388894909d2 0xad4138839b12b6 0x170416b863d057a 0x141c22842718b92) (w 0x16e150805a857b 0x298c43482a190f2 0xc1432f859f12e2 0x125e3f7887110ea))) (q (q (w 0x7ae0d0827103d5 0x5c39b89450231 0x25443af81eb193a 0x6840a6887d0822) (w 0x13144348879082a 0x274c439897114c6 0x17042e483130b3e 0x21d4182865f092e)) (q (w 0x2c0a138c7ef10e2 0x18b43cb88730b32 0x78c6c487d30626 0xc8c0748acb0602) (w 0x125e138887b0b8a 0x1dbc25e850d0a21 0x370c3c984cb0822 0x1fc4189844110e6))))) (q (q (q (q (w 0xa84138887b0b8a 0x171424b88691586 0x21c43f7827110f6 0xc1432f887f10ea) (w 0x18f4687427189ea 0xedc1e7801d0e6e 0x9c443342a186f2 0x21f420a814c84e3)) (q (w 0x125e18988731b86 0x2b0c175871712be 0x194c2dd8a8f10f6 0x74434850905ae) (w 0x13d4138835b05a6 0x25cc6c2864a84e3 0xf3c39a873712ce 0xc3c312857c86b7))) (q (q (w 0x1de43ba87270dc2 0x19cc309867489eb 0x18e409c864e8a23 0x354c3bc85f502e2) (w 0x366228dc4110986 0x1c8c39286e10dce 0x193c31c851c8afb 0x1edc1c284e70a36)) (q (w 0x1a2c3428b690972 0x842ad83f307ea 0x17142a58229044e 0x274c2c5887b0d5a) (w 0x64c3f788710c56 0xc4c43984cb01ee 0x34a2010c0c7018a 0x133c43c8c191702)))) (q (q (q (w 0x41c08580530042 0x1cd43c287930f9a 0x21f4208848b0d86 0x105407b84cb029a) (w 0x197c435831310e6 0x9c442488670326 0x14945248d528043 0x89c5b4815f0a2e)) (q (w 0x1ab42a585290452 0x274c2c5887b0106 0x57e18988730c56 0x49428b86b10e49) (w 0x745b486191862 0x6411482270a96 0x167c31486ad10f6 0x14c06380cd0b16))) (q (q (w 0x41c06788690216 0x3dc208848b0d86 0x64c18988730996 0x14d200cc4cf10f2) (w 0x18740b8848d0272 0x354c26185ed0ef2 0xf2c5b482b10a2e 0x1ab430c8229044e)) (q (w 0x342c43d8b370a96 0x57c26788790032 0x42c06680c700a6 0x1b0c39a8785020e) (w 0x53443e84110916 0xc4c43984150996 0x6643580f70326 0xeec29282630ce1)))))) (q (q (q (q (q (w 0x3361aa8ccf09be 0x2124010801910fd 0x261c4bf401984e2 0x7ac4e14021944e) (w 0x1324279805b028e 0x1fa02dc0cf0326 0x28f424b407f8b02 0x274c43d8ac30b8a)) (q (w 0x16c43c413990ce 0xc144b88a6310d2 0x57e3f7887110ea 0x3143ec80ed1b89) (w 0xa8468d865115da 0xc8c66f887909e6 0x9c442481930032 0x21e20b8c8670b8a))) (q (q (w 0x33c02d8139099e 0x21ec2a5817110d2 0x132c0a6887d0b3e 0xc141898873082a) (w 0x162c3f7887110ea 0x9c4424886702be 0x2f1202dc65f0032 0x31ca09cc32314c2)) (q (w 0xc8c5e281db095a 0x57c225813882bf 0x7ae081817193da 0x19cc33a85b70975) (w 0x174c32a894f06e2 0x2a3c2f384fb1802 0x36d2131c1eb078e 0x21f44a780ed15de)))) (q (q (q (w 0x13240a68655020e 0x20c43984150b76 0x21240678313092e 0x257c434887b1586) (w 0x1c6438b896d0d96 0x98c56182f30e22 0x21fc0f58869019e 0x9c4424819300b6)) (q (w 0x1d1c1fd40198032 0x2c044be8c1880b7 0x134296408386f6 0x1c34160404d87ee) (w 0x42c1e580c700a6 0x122c3618735020e 0x7ae265819301ee 0x299a131c54b0a21))) (q (q (w 0x10dc573427181ee 0xdfc1be82d70d1e 0x138406882028543 0x192c0ea85ad0182) (w 0xcdc4bf895b144e 0x1ca44a28973066a 0x18f41e787350e6e 0x51c28542c185ae)) (q (w 0x10de06784f30992 0xb02225c99f12a9 0x68457d42a18542 0x15d224bc37b05ba) (w 0x152c33985ed127a 0x7b46a3873689bf 0x1a4c4a1868507aa 0x137e20884de8a17))))) (q (q (q (q (w 0x363a285c1a10a15 0x121c201806b80d6 0x25d2106c351041a 0x7aa243c26f026e) (w 0x18640268229044e 0x13620886ad0a96 0x641378b7510fa 0x64c07b87ef10e2)) (q (w 0x132c267862b0b16 0x1fc4106887b10e6 0x32dc00c84871092 0x2cdc02641eb8206) (w 0x64137814d10fa 0x21ac07b87ef10e2 0x21ec20a88730326 0x7ac43c83130992))) (q (q (w 0x6410684871092 0x2c72026c86b0fe2 0xd40248aeb0562 0xd60d0820f0816) (w 0x14342f685f310f9 0x19cc439858b0b32 0x21ec579862d1be6 0xd5c3b18079006a)) (q (w 0x31406788490506 0x13242f7844b06f2 0x337c43c81a101ee 0x21ac0268869065e) (w 0xd600c83c70206 0x3fc60084091cad 0xd5c5368b4f0ec6 0x21e2026c3b70506)))) (q (q (q (w 0x19d4531850d086e 0x13442481930b3e 0x64081820d10d2 0xd41db887f0fe2) (w 0x10442a589ce809b 0x17f4265887d166e 0x19cc439850d0bda 0x21ec1db83130cea)) (q (w 0x2b2a01ac035009a 0x13609b83230672 0x4ba0f5c26f05bd 0xdec16e899112ce) (w 0x4be01a801d10d6 0x4bc19781eb1091 0x1cd44c4887919be 0xb741bd899112ce))) (q (q (w 0x641e3810310d6 0x250a097c035003a 0x327429e837d014e 0x145c39f878d1312) (w 0x2c044e287d90fae 0x21e45e084c909e6 0xc8c0268cdf1092 0x1fbc43a801904de)) (q (w 0x21fc01a801d0c7a 0x12145b4404d825e 0x7b421787f10192 0x11042a586210402) (w 0x21fc02688690c7a 0x741bf837d06f2 0x7ae1d9887b006a 0xb040c387f10b39)))))))) (q (q (q (q (q (q (q (w 0x21c443a801904de 0x21a443f812f0fde 0x133c01a801d009a 0x21ca0f5c4fd03d6) (w 0x21ec43e8b3709be 0x18f44e98b750626 0x176c66c420f85ae 0x1eec3a742df8b3e)) (q (w 0x152c24a80530856 0xb7c43d850b166e 0x18f40a6887d0822 0x134c20a887305ae) (w 0xde41be837f041e 0xa8406880c90582 0x13243f788710342 0x21e400c826f10ea))) (q (q (w 0x74026886903d6 0xa820f5c87f006a 0x9bc18988730996 0x1fbc43888750032) (w 0x7ac42480cf0326 0x21a443f8035003a 0x33d462e4035809a 0x1414600804d8bf2)) (q (w 0xd42ef86531296 0xad41e641eb8032 0x7ec6a4420f8706 0x320c2fa41198232) (w 0x58c5d141fb8906 0xa860fb824882c7 0x85215ac1db0631 0xda417a831d03b6)))) (q (q (q (w 0xb060aa815d155a 0xb7e6c88a230639 0xce6045814d0461 0xce40e681751241) (w 0xce60e38323178a 0x1934328863d11ad 0x3c1918d908813 0x10be25489ec8817)) (q (w 0x10de6ad8b3b1129 0xc74255805f01fd 0xad40ed83bf1372 0xc8c6c880e90602) (w 0xcc17f8369042a 0x17e07483230602 0x5d407f83bd034d 0xb0410a82df056a))) (q (q (w 0x3644217805f005a 0xcc17f836906a6 0x3a2c07483230602 0xc8c6c880e90602) (w 0x5ec5188134805b 0x337c26a833902aa 0x85401584b906a6 0xb44d182ff06d2)) (q (w 0xc8c1808d91085e 0x12e4269841501d2 0xae074842f005a 0xac0ed84d51789) (w 0xc8c180802d0972 0x172a015c0e9085e 0x1714550402d86f6 0x17e2c98bca8067))))) (q (q (q (q (w 0x4d62e685d917d9 0x9d20aacb3b1909 0x2e5c0a0824d0566 0x193c3ec86db0e0e) (w 0x13cc0a0c5c50c7a 0x12b44e9424d832a 0xcd414b86668583 0xb0447442df8726)) (q (w 0x33c28488528583 0xc8c0498bc48673 0xbcc19c8a8e8127 0x9c475442f8e36) (w 0x155452f859f192e 0x15c56844418eb2 0x1fb41528d088897 0xff61fe8450890b))) (q (q (w 0x192243c19b07a9 0x1961ab8a4304b2 0xb1613082c50515 0x20a2254c2d712ad) (w 0x2cc417544ab8806 0x137e0f782d5044a 0x1872285c5150985 0x16f432445118946)) (q (w 0x2334475451b8c72 0x20d465b8b7511c2 0x1614475453590de 0x189402f886e8ab7) (w 0x1f4c38d879705d6 0x160651581fd0fb2 0x1f0a2dbc1951c41 0x1f142e8828b059e)))) (q (q (q (w 0x2b422e5c80517da 0x23840fb8057099a 0x372a2f3c31310de 0x17be4aa87190d96) (w 0x6542b585e711d1 0x3844508853106a 0xbc06280eb01ce 0x30a44a545f38062)) (q (w 0x184e2d28cb28c23 0x18462f9861111cd 0x1f12309c4d70c25 0xc7c07681050112) (w 0xa3414483730676 0x86c15885bb1112 0x9141248a471cfe 0x1c5c365869512be))) (q (q (w 0x7dc02b82f30e32 0x23ac2c6886f065e 0x3842248cdf106a 0xbc06284cf01ce) (w 0x239c30988e10052 0x23b401180310be6 0x2282011c2e70c22 0x23a2011c02301d6)) (q (w 0xbc01880230ad6 0x133c29a88b68047 0x29463180948053 0x10a421580f507ea) (w 0x1b9434a85750212 0x1c6438b896d0d96 0x152c56882f30e22 0x132c02b81f70b1a)))))) (q (q (q (q (q (w 0x228443780318822 0x337c47580290646 0x31440188e30892 0x20d41d988e90a52) (w 0x2a7420e855e8053 0x164c0fb854b1bce 0x2b5438b895f0d2a 0x22422488ea8113)) (q (w 0x2284437897b116e 0xecc474802912ba 0xcbc3164029818a 0x16646a882e70c82) (w 0x106c437808911d6 0x41601480c5116e 0x14542f68da911d9 0x23bc2bf82f70cae))) (q (q (w 0x2dd4587862d0966 0x239c46688eb0b32 0x257441a88b70052 0x372c36189b710de) (w 0x20d420a80e910a6 0x22dc08288a112ba 0xa4473841b018a 0xa2637f8db4820b)) (q (w 0x214c475821b0d9a 0x25c40748599178a 0xa447380c50646 0x414437897b106a) (w 0x1bac1158dc88677 0xa3c0e88693194a 0x424150824513e6 0x1c5c365869512be)))) (q (q (q (w 0xbcc0c6819f0e32 0xcec45081f70bce 0x31440188e311be 0x239c26683050046) (w 0x21bc02b85930052 0xb04082897b106a 0xa60a688ea8047 0x19d41bc83b70c19)) (q (w 0x63626988e0820b 0x8e011831311c1 0x35ca0cfc39114cd 0x22e059808b0946) (w 0x152c2c78da5148d 0x19d40bf83408167 0x258a0bfc9a90b0e 0xe641cb80f90aa6))) (q (q (w 0x2a941878579153a 0x1c5c4b3896d0d2a 0x89416a82eb0e22 0x2222115c4110b22) (w 0xb060f181ef131e 0x5740ad81310399 0x1e42e5850702ce 0x20d446688b713e6)) (q (w 0x110219dc28311c2 0x34821b9c057085e 0x18f417589491222 0x4d4690439985ae) (w 0x145408288ee826b 0x259c3b784bd0a1a 0x1d0c1fd84290e9e 0xb6416d80d10cf6))))) (q (q (q (q (w 0x13bc09a82eb05e6 0x10442c8880311be 0x15c1cc88cb0aaa 0x14541118d26820b) (w 0x1cc425e85790aea 0x1d3c3a8876f12da 0x10a424783fa8733 0x1ec43a183990856)) (q (w 0xb6c06887dd0cf6 0xbac179862505b2 0x4d402b84110b22 0x15541b988ed020a) (w 0x1064262880311be 0x335c470862b00ae 0x88c09d41058ae2 0x2e941288dc9043e))) (q (q (w 0x1dbc4b686e512be 0x164438887190e2e 0xcea09ac54b0822 0x1714429888906ae) (w 0xb5c57080cf1196 0x237c09a82eb05e6 0x23842c884c511c6 0x232a19dc83511ce)) (q (w 0xb5c06783390e76 0x323a19cc2eb05e6 0x13bc274894d0b7a 0xb6406888ed0676) (w 0xbac17983390c46 0x41447481351aba 0x200c47188df106a 0x238431584c50046)))) (q (q (q (w 0x7ea082c8e719ae 0x15ec1288c630aa2 0x25b437286950af2 0x3ec38887190e2e) (w 0x89416a83d905d6 0x41219cc4110b22 0x18ac267862b09aa 0x7dc16088e8820b)) (q (w 0xc3a082c1050583 0x63219dc6dd0e4e 0x18ac4ae8835119a 0x4144508971116e) (w 0x6362c88b64820b 0x11ea151c49b0545 0x23aa1ecc2dd1862 0x2334014442f961e))) (q (q (w 0x238445b886f082a 0x23ac082886e8053 0x2c141224441970e 0x4ea23dc5911b6a) (w 0x1b943738dc904a2 0x4ee3d087a70f2a 0x1a4c58b8b0b04a1 0x157c2d486851b2e)) (q (w 0x152c2c88a471b92 0x1e4a251c41103ee 0x15d425185359512 0x152c2c888cf0276) (w 0x88c09a8d5d0822 0x7dc02b847b043e 0x233445b8cdf11ce 0x237c45084d5106a))))))) (q (q (q (q (q (q (w 0x23ac437880311c6 0x167c47484c5170e 0x25745e1413b8882 0xab433b88ee8947) (w 0xc64118850d0a2a 0x239c25182b51d3a 0x31cc5dc859f11d2 0x20d446688b70046)) (q (w 0x4ec43788eb12ba 0x133c5c388e10882 0x372a09dcaf30c5e 0x281c53942b5819e) (w 0x145c34143198952 0xe8c082842e8883 0xe8e437813b0c52 0x25b434a895f18b1))) (q (q (w 0x262c2a587110e2e 0x23a447588e103ee 0x162c2cf85990b4a 0x18ac1d180d2885f) (w 0x4ec45b832f085e 0x36821d1c2e710de 0x59c3e1442f8bfa 0x1fc2c088e88947)) (q (w 0x128c470888911de 0x414475842f100a 0x113409d886f0c52 0x2f5a251c4d30746) (w 0x12e41f984cb0822 0x7dc2a580570a0e 0x169447488eb11c2 0x18ac2c5859f0b32)))) (q (q (q (w 0x20d443780230946 0x128e09d83a3064e 0x1c12887b50731 0x4d44678d5d1a6e) (w 0x12e427384fd11ce 0x87c5eb83f307ee 0x132c208847b0446 0x7dc40188e311be)) (q (w 0x23ac47080570a96 0x167c2cc85a511d2 0x21bc011862b0b16 0x4ec1d18327106a) (w 0x10545468bec800f 0x18a408288eb09a6 0x21bc09d84a3000e 0x1c76588ec800f))) (q (q (w 0x112401888ea800f 0x1b3447383b311d2 0xc4c38c88e10d96 0xc9c41a80cf05e6) (w 0x238c00388530746 0x4ec43782c11006 0x23b431e87ba800f 0x152c2af83f3152e)) (q (w 0x8e011844911d6 0x237c5ba813511d5 0x8c47384cd11c6 0x1c4438b895f0b26) (w 0x1c46582d705d6 0xc4c470886f0582 0x4ec1d18327106a 0x41420a855a8047))))) (q (q (q (q (w 0x91410d80230c52 0xc4c47080570b26 0x1a541d18327106a 0x232c16b82eb0e2e) (w 0x4ec43782c1000e 0x18f40a182ea8047 0x15fc47688ef0bda 0x239c20a8373029a)) (q (w 0x135426788e1106a 0x41426288eb0626 0x8c474859f0c56 0xb0400388cb05ae) (w 0x70c361400790de 0x132c02b81950216 0x100a011c51501ee 0x232c0118853045e))) (q (q (w 0x22dc46688eb18e2 0x166422488e710de 0xa446688ef11d6 0x22dc18988e1082a) (w 0x22844ae8323106a 0x1e09d886f000e 0x8e2a582250675 0x2b7a014cb110639)) (q (w 0x416640826d0c4a 0x1c09aca4b10bd 0x21dc2d985888277 0x50e32286550cae) (w 0xd3c42583190039 0x292c07b814306ca 0x4ee00880cf0276 0x1ad20a1c05707a5)))) (q (q (q (w 0x329428e837f025a 0x15d423f8699142a 0x1d143a387410bea 0x87c69f83f90e86) (w 0x11741f680510446 0xa846348c350486 0x163c6c6855f007e 0x25240fe82d70a96)) (q (w 0x257c34a871112da 0xae40a184a90e2e 0x9dc22f8562825b 0x61429341c38b8e) (w 0x82607b8208845f 0x2122136c6690e21 0x151417542098412 0x2fc0e98b8884ef))) (q (q (w 0x29cc0a88a7b0cce 0x2fe16f801b0722 0x74e0fe823b05e1 0xb066da896f1b85) (w 0x145416fc4930e49 0xc662e28a1e85e3 0x10440e9405f80be 0x104429841d385ae)) (q (w 0x4940938b7c863b 0x49e321833714f6 0x246219dcbab0cd9 0x6fe1f583e3037e) (w 0x11c218cc3191cfd 0x2aa21b9ca7d1352 0xe021ccc79512e6 0x17a46a443a3832a)))))) (q (q (q (q (q (w 0x1e540f980328767 0x65c32543d392e6 0x7ac42141978c9a 0x56603c815888bf) (w 0x124e10582050f1d 0x242402b8bc91a25 0x1354269884308be 0x18b42c580111266)) (q (w 0x66c191862f098a 0x149e19189788947 0x1a6c55d8bfd0215 0x236458087d90e7e) (w 0xae402b889706a2 0xc4c25189091692 0x21840cd85271086 0x24c400889330056))) (q (q (w 0x4ac27244a390fa 0x31c2b18d970a1e 0x1f343e981410f2e 0x17c327854f0a9a) (w 0x24ac2c585c503e6 0x2bcc54d8bef1212 0x23ac48b88fb103a 0xc8c0ca84f30c7a)) (q (w 0x5064bc88428257 0x236443088970256 0x23ac1a4835f06ba 0x24c4191887d0946) (w 0x18bc0af81388257 0x23ac008893312f2 0x4ae191812b06c2 0x4ac09cccdf1249)))) (q (q (q (w 0x43c3c7412b8646 0xbf417f802f01c6 0x1022095c3230256 0x37a4329440992fa) (w 0x9360f9824c8947 0xf8c1f282c90f3d 0x24ac10882fc89cb 0x93427289248423)) (q (w 0xcfc46c8b911262 0xbf4495889703ba 0x210c0e88d63171e 0x3a4071878f10c2) (w 0x207c40e80c501d6 0x139643e891711f6 0x2e6c5bd854f18d9 0x1f6434d87d3020e))) (q (q (w 0x87412781d88a1f 0x49419b41d98a9e 0x19fc34286af071a 0x259c5b7850f018e) (w 0x93e3e681d90e52 0xbfa063c0c701e5 0xb241f1438d89ca 0x143e566884289cb)) (q (w 0x18dc46c83a71265 0x8d417d45278c7a 0x231211ac493171e 0x32aa17dc12b0472) (w 0x193c1cc824f0d8a 0x290c0f9886109e6 0x20740a5887d030e 0x171448b88fb103e))))) (q (q (q (q (w 0x131404d82dd0b16 0x32d4316899d11b2 0xbec49983a7075e 0x4ac462881f0a4e) (w 0x225c287838d06f2 0x2e44498414b846a 0x84409c814b046b 0x381c65580c68297)) (q (w 0x1a6c1878c31049a 0x1f343ec896703b2 0xb742e281f30c9e 0x31e27981950c7a) (w 0x13240638a9b1255 0x245c47d881d01ee 0x4ac09c88c510fa 0xd7444b835f10c2))) (q (q (w 0xd2446c83611262 0x34c2063c1410296 0x104c3a6874b0442 0x346412441398982) (w 0xd845c84141818a 0x31e19480c68297 0x23140ecc1a115b5 0xae442188d90256)) (q (w 0x44499895d08be 0x239444b80c711d6 0x24941b683888423 0x210c22f82b90422) (w 0x2314472889712ba 0x4449988d90256 0x19fa108c0c711d6 0xcdc3b081090182)))) (q (q (q (w 0x1b2c10e82210d5e 0x62c0ce87090d2a 0x1c7c39187250ffe 0x2d244c880f715b6) (w 0x2bc42c5890900ae 0x245c47d881d14c6 0x24c431e837b05ba 0x231442188d90422)) (q (w 0x24cc22f82b90256 0x62e06388eb0022 0xae40c581d91249 0x44499845f11b2) (w 0x231406388eb1086 0x259c6b0418b8256 0xdec16e89890e6a 0x44499845f11b2))) (q (q (w 0x231406388eb1086 0x17442dc41d98256 0x3140a784510bf2 0x15c0858109030e) (w 0x92c18989091692 0x1c9438486cb066a 0x133c4c880f70e3e 0x62c44b81d9124a)) (q (w 0xdec16e884308be 0x44499812b118a 0x24c431e80c711d6 0x53e4ae88d90422) (w 0xae40c5c05715d5 0x242407b81931692 0x1dfc590884308be 0x44499812b118a))))))))) (q (q (q (q (q (q (q (q (w 0x24220ecc0c711d6 0x132401282b90316 0x2314081812f01ee 0x24940cd84190256) (w 0x24cc106889703b2 0x218406388eb0022 0x53c40f89a30806 0x9640f827f1086)) (q (w 0x259c3b789390271 0x1cd402b80510096 0x6842648c9d15d6 0x1ac57b413981ee) (w 0x207c1a884930806 0x1bc470b406b829e 0x162c57883d31212 0x207409c892514c6))) (q (q (w 0x24c449588c511f6 0x94097806b112e 0x23ac00889330256 0x24cc09782b9018e) (w 0x4ac06388eb0022 0x210a012c06b112e 0x53c066802512ba 0x31c47580111266)) (q (w 0xa342f089f0804b 0x37440f8e61058e 0x1e405a406b86ae 0x225c03580b5912e) (w 0x31e0c4869280d7 0x2e40bf40cd9286 0x1784203815d08f2 0x2e607383570a0e)))) (q (q (q (w 0x2e4026c04d08a1 0x9bc14180b50f1e 0x188c0aa40b9903e 0x25144b9898d0312) (w 0x2e444b846d0e6e 0x245c47d881d1086 0x944578a591262 0x14a4008893310fa)) (q (w 0x161c080805c8173 0xa0c1ab8e61042e 0x171444b80b500d6 0x2a042c582eb147e) (w 0x274c31582d51256 0x25ec26a80dd118a 0x2964498887d0172 0x24cc01288af103e))) (q (q (w 0x311c3e4405d8022 0x289c4b3872909d2 0x9a451f87d90e22 0x2a042c58c1b07c2) (w 0x274c315837b1256 0x23ec4bd84d5118a 0x242416b8137122e 0x94457887d0626)) (q (w 0x1ae02e88d90c7a 0x13a436782530ea5 0x289c3578ca509de 0x42c4d881611812) (w 0x1ca436587390fa6 0x18f438887191292 0x68457380c901a2 0x263c54040b985ae))))) (q (q (q (q (w 0x15c05c82eb03c6 0x24c40358843099a 0x245c47d881d15a6 0x17446c82d7026e) (w 0x22bc43e83131212 0x2e45534101804a 0x50c49582331262 0x207442184cd00ae)) (q (w 0x236409b891711f6 0x22bc189890900ba 0x40444b82b9004a 0x181467b405d90fa) (w 0x18ac49885090ca6 0x24cc02e84d500d6 0x1eaa02ec5290022 0x15c1c0406b9362))) (q (q (w 0x14140264101899a 0x13649985df0ca6 0x275c2758129027d 0x13c14c838501e6) (w 0xa8412183cb00aa 0x66c15c81c318d2 0x1c1434a87190d2e 0x252439c871712be)) (q (w 0x275a094c1f715b2 0x9a408b8cbf0706 0x13cc2448d5b1936 0x4a444b804d1262) (w 0x2cdc48b88fb103a 0x2b644a487d30e72 0x404421897b118a 0x21840cd83131212)))) (q (q (q (w 0x4443e81f700ba 0x13601288af0a52 0x326c134811713ad 0x236476789311ab6) (w 0x20741c2838306f6 0x1f4c39c891711f6 0x22bc0fb8ad91292 0x252439c8c19004a)) (q (w 0x210c4bd88c515b2 0x66c18989090202 0x21f40fb805d10c2 0x592094c025115e) (w 0xa8412183cb070a 0x32c09488970572 0x252434a8739009a 0x25ec4628ad90e2e))) (q (q (w 0x2cdc0fb81011086 0x94457891711f6 0x242402e88610336 0x432026c87d0626) (w 0x13cc02b80cf0eba 0x131426a89311086 0x13449589d30466 0x66c189890910fa)) (q (w 0x94457805d10c2 0x22bc2668ae6809b 0x15c0ca80cf004a 0x231416a899b1086) (w 0x94457859f17de 0x17643e804d11d6 0x24ac02e83b51211 0x4a608c815480bb)))))) (q (q (q (q (q (w 0xb341b189a50225 0x21f44c688970bb6 0x231416a82eb03c6 0x94457859f17de) (w 0x34406480f28227 0xb547038109061e 0x15c095c0f71896 0x23ec48484cd10fa)) (q (w 0x210c01288af122e 0x1344758bef118a 0x259c36583b50b3e 0x14a408987110e32) (w 0x2184495804d11d6 0x167c4cd405d80ba 0x13402e88eb0227 0x514145405d9256))) (q (q (w 0x196521806504b2 0x402097c59f17dd 0x22bc02e887d03ee 0xcb44214139804a) (w 0x61c18989090272 0x23ac1d383e307ce 0x23aa0a2c861009a 0x4e20a7c04d065a)) (q (w 0x24240a78843032a 0x7dc1f882348273 0x94457805d10fa 0xbba0a7c14f1086) (w 0x210c16a80cf04da 0xf8c0df88c506f2 0x514499814f1afe 0x7dc02688eb103e)))) (q (q (q (w 0x94457805d10fa 0xd1c498414590c2 0x1c1413a85bb0b8a 0x33c4628ad50e2e) (w 0xd0c421831b0496 0xf940b98e0502ea 0xac402e887d03ee 0x207c48e83a50592)) (q (w 0x13447582cd112e 0x4e20a7c025115e 0x21840a2814f0626 0x51618989088273) (w 0x53e57086911319 0x21f40fb8313166e 0x17142798025115e 0xd2c498889700ba))) (q (q (w 0x23ac4308139069e 0xcb45624139809a 0xfac168891882ab 0x2464272416587ca) (w 0xd340b281b91486 0x42c08d86c482cb 0x15c19288c501ee 0x61c0da8843099a)) (q (w 0x94457805d03ee 0x59443e83131212 0x207c02688eb0272 0x210c26686d282e7) (w 0xc4c4848025115e 0x4e40b989411266 0xe844628379103e 0x594196804d11d6))))) (q (q (q (q (w 0x134475881f0272 0xa8408d86f082eb 0xc9442188c500ae 0x5d41f382b1065a) (w 0x242459b816502e6 0x207c09c834d0626 0x21f40fb804d11d6 0x46e01288af00ba)) (q (w 0x9445781f70065 0xce02e887d0b26 0x207c1c7812b1189 0x94457891711f6) (w 0x259c43e804d11d6 0x210c38c86cb0e22 0x37ec28a8e768257 0xa3c0958933072a))) (q (q (w 0x133402b82a1048a 0x245c47d881d1086 0x1a543c68711136e 0x1f4c01988970b26) (w 0x1c6438b895f1292 0x21f40fb82d705d6 0x4ae01288af00ba 0x4ac0da832d07d5)) (q (w 0xcc44b82cd06c6 0x1c5c4af804d11d6 0xb5c17589490fa6 0x21f40fb811b11b2) (w 0x51401288af00ba 0x1344758a4b1262 0x341456788428067 0x1c64365804d11d6)))) (q (q (q (w 0xb5c019886105d6 0x21f40fb811b11b2 0x4ae01288af00ba 0x2fbc42182b51189) (w 0x4ac48485a502aa 0x1c64365804d11d6 0xb5c019886105d6 0x21f40fb811b11b2)) (q (w 0xce01288af00ba 0x195a026c3590cad 0x364030405d869e 0x3661928a1280c3) (w 0xfac1f282cb1231 0xdf42ab8a268237 0x25144ad412b86fe 0x5161b28dcc8273))) (q (q (w 0x19d204fc09f0855 0xf7c25f4155875a 0xb5407b8b4905d6 0x150c46284310a1a) (w 0x12e40de8df70a92 0x218427e84cf0c56 0x3140198925019e 0x5ce4218025115e)) (q (w 0x24cc2b081bb0b39 0x5cc475832f0022 0x13f42678cdf103e 0xcc49280cf10c2) (w 0x5ce4218025115e 0x133c0b989d31501 0x5ce0128033124a 0x133c499881f0b39))))))) (q (q (q (q (q (q (w 0x440128cdf065e 0x5d64758033124a 0x24245a48a810895 0x1064058817f93a6) (w 0x133c0b98025115e 0x61c01989251086 0xc4c0bf417582ea 0x5d427e88610326)) (q (w 0x9445788eb099e 0x5cc4218033124a 0x1b2c5a48b1282eb 0x24244aa80570e32) (w 0x24946fb8cb7118a 0x9445788430066 0x5ce43e817502e6 0x37a4019894b1249))) (q (q (w 0xb1c2528b3282eb 0x317433985231352 0x249440f84510bf2 0x5fe00889330066) (w 0x23d20c5c1c10eb5 0x1b443c780e181c2 0xcc49284d109f2 0x4cc52e41b582e6)) (q (w 0x4449983bb0f1e 0x5cc26880e1036a 0x5fc019892509f2 0x22bc5c9887c82ff) (w 0xedc46282d5004a 0x22bc1bc80111266 0x277c1a041b5804a 0x4449981c38cea)))) (q (q (q (w 0x5fe0bf8897036a 0x7042fc898114f9 0x136c49984710ce6 0xcc492881f0022) (w 0x11a422841b582e6 0x62c53e8b350cde 0x70440f82c7094a 0x26a4019892502e6)) (q (w 0x4426d89330776 0x5cc0198925103e 0xf1c0ba817f06ee 0x24ca0bfc025036a) (w 0x136c4e9418b8022 0x6d60b98033124a 0xb1c28080ab0119 0xd5c0308e6102ba))) (q (q (w 0x6dc40f8897016a 0x186019892502e6 0xdca055c5c5029d 0x2cdc03080ab09ce) (w 0x24ac54084db1a06 0x24c440f887d036a 0x6dc01288af02ea 0xcc492817302fe)) (q (w 0x8740b640338316 0xdec15386e9066a 0x25ec0b08c09118a 0x16f44b387290e72) (w 0x2a0408287111292 0xc4c43e8b3707c2 0xb5c0b98917103a 0x236431e8025115e))))) (q (q (q (q (w 0x15540ba89310066 0x940da892a804b 0x23ac5678172804b 0x173c3294025804a) (w 0xe8400889f28067 0x209c0068009063e 0x1c5402180451a12 0x1ff4048808f010e)) (q (w 0x21e1e0831e80c3 0x1ff40228043003d 0x2ae2d68c84803f 0x7c3fe80451789) (w 0x624055864a816b 0x1ca44a28973066a 0xdc4c487350e6e 0xb5c31e88071022))) (q (q (w 0x2ac1bc8b508157 0x31a055c0610ffa 0x1c6c6058c4f1812 0x201c40880370e7e) (w 0x10442658c44818f 0x2c4224880b004a 0x11c4088037012a 0x302440b800d082e)) (q (w 0x298c2c58c0b189e 0x11843ac80ab102e 0x31c3ec864b0c9a 0x18431e800d082e) (w 0x13841bc8336829f 0x33c3be84f7063e 0x1ca44a2897f0312 0x11840a787350e6e)))) (q (q (q (w 0x31c3ec864b0c9a 0xd43fc82d70156 0xdc02180b50646 0x18f43fe8045100e) (w 0x7c20b882300c2 0x3400480110eee 0x1ff41928d90803f 0x7e00f8805006b)) (q (w 0x194c2ae85cf0ea9 0xdbc72340ab89f6 0x252432a87f50e72 0x36341f085bb1726) (w 0x2a6c3f880251036 0x1fe416b8047029a 0x7c004800d0816 0x11418b837900c2))) (q (q (w 0x344f987fd0086 0x337c40b40b58012 0x14143aa40b5816a 0x19cc2ef85f90ca6) (w 0xf3c72683790fea 0x206c1f089490e72 0x2ac3df81a10466 0x2d419384170fe2)) (q (w 0x1843fe840b0ff2 0x34004877713e6 0x197c043401f803e 0x23c0228043003e) (w 0x18419887fd0122 0x15c5ac401f806a 0x1862f68676806b 0x1dfc38d898b0ff1)))))) (q (q (q (q (q (w 0x23344a987e90f52 0x169421c4087803e 0x1fc2048c0470082 0x1274048880b010e) (w 0x206c023814d004a 0x105a055c4cf13a6 0x202c4bc80b5919a 0x943f8862d0b4a)) (q (w 0x34023801f029a 0x7c00680b4818f 0x37cc5248cb0829f 0x1fe429282d50822) (w 0x2d400f808f0656 0x53401287f10156 0x31c0068047003e 0x23c189880a811f))) (q (q (w 0x11342d282a2811f 0x2d62cc85848157 0x92063c047008a 0x201456787f1029e) (w 0x2ac40588270022 0x207a055c08f018e 0x11c02285910b0a 0x134c04840c78b16)) (q (w 0x31c40581618936 0x1902055c0ab0fe2 0x202c0638acf011e 0x11bc02084d5062a) (w 0x1fa43f880ab08d6 0x53c05a881e811f 0x40c02380450fe2 0x1146cd408f811e)))) (q (q (q (w 0x134c21a40b5808e 0x11c020808f1016 0x23e055846b08de 0x132c66d40c799be) (w 0x314088841701ee 0x11bc239800d0972 0x61c0b0880b0156 0x150428680c7003e)) (q (w 0x2ac23584730a92 0x23e04784cf011e 0x92055c5990049 0x17f401240c78b2a) (w 0x5862c280248223 0x8c20b6c5830049 0x17fc01241738ae2 0x5fe4f5802482eb))) (q (q (w 0x920c5cb0f0049 0x31fc01241b596ea 0x7666538024836f 0x920a6c14d0049) (w 0x28bc012420d98ea 0x8c656380248423 0x9211ac5690049 0x3564012424b950e)) (q (w 0x93e6b68024849b 0xa92033c0670049 0x35d401242538ae2 0x9fe2cd802484db) (w 0x92145c571166d 0x15c472b42a3970e 0xa9e2248024854b 0x92164ca8d0049))))) (q (q (q (q (w 0x3f40124027804e 0xb2e2b8838a81fb 0x24a116c5710459 0x15c424240938ae2) (w 0x4ee09d802485df 0x9217dc5711771 0x15c40454315885e 0xaa62b882a88117)) (q (w 0x9640d80b50049 0x274c0a680870ef5 0x27cc0088777008e 0x242043c00d0012) (w 0x1d8c04387570942 0xa9a043c009001a 0x1eb43b1801f119a 0x1d5c02180411432))) (q (q (w 0x24043804704ca 0x1efa043c4cf001a 0x340048087098e 0x1dec0fb83388123) (w 0x13544ae89d313f6 0x1ddc0a688cd0f5a 0x1efc00f8047006e 0x240488763010e)) (q (w 0x61c7104037801a 0xcb408e811f0f06 0x1454020804309aa 0x444f980870f7e) (w 0x1d52020c00d0012 0x1043d688cd049e 0x7c0238045006e 0x240488763011e)))) (q (q (q (w 0x4ec4004037801a 0x94151832913f6 0x15c46680f7004e 0x1d8c00f8047008a) (w 0x27cc01b87b90122 0x9600680090022 0x27cc0128acf0f59 0x9600680090022)) (q (w 0x25743d4844f13f5 0x5343bd814f12a6 0x1ee401287770466 0x1d8c00f8047006e) (w 0x1d5a00fc00d0012 0x34004801f0626 0x3631b81288013 0x334a007c009001d))) (q (q (w 0x2c427401f819e 0x101c32c4025916e 0x1060048098806f 0x2472021c0091231) (w 0x2416340458012 0x21e0048940808f 0x26a2047c0091339 0x244dc40918012)) (q (w 0x2d600480b68133 0x282a05bc0090751 0x241d5411d8012 0x4a60048a0e823f) (w 0x5e209dc0091485 0x24126414f8012 0x9360048a8282f3 0x3812127c0091b1d)))))))) (q (q (q (q (q (w 0x244f242658012 0x9560048254854f 0x359a0dfc009037d 0x240d342c78012) (w 0xc6e00489a2834f 0x192162c0090589 0x240b240658012 0x36600480d882cb)) (q (w 0x16da004c0090235 0xa0c0be411b8a2a 0x6b408e417d84ba 0x17aa004c009037e) (w 0x2a7c0e482910142 0xb541878b3d02d6 0x3b460640a1844a 0x14c571416b95da))) (q (q (w 0xe4c2f8833a80a7 0x17546ee41ad8c86 0x136137804d0a0a 0x274c0da8ce31245) (w 0x239c26a804d09fe 0x25ec4608879159e 0x248c37a8956809b 0xae40f789d3036a)) (q (w 0x230416a804d1126 0x13544bd88e710f2 0x1a54150404d959e 0x1a8c02b85930e2e) (w 0x224c48289230572 0x33c76783130466 0x20fc0f58a5910ba 0x6fe4738929009a)))) (q (q (q (w 0x6fc1d3834f0385 0x23020dfc92914b2 0x9761bc83ad04e2 0x19cc2f68b5f0421) (w 0x842138c8c110f2 0x1314269890503a6 0x1c444b682711972 0xb5c119892312ae)) (q (w 0x292c42e80cf04ba 0x972138c50d107e 0x9c442e8675019e 0x241212ec83f1496) (w 0x8cc49142718462 0xae44828143063f 0xed409689228663 0x239c00c83310462))) (q (q (w 0x7441f889304ba 0x24a4493804d037e 0x15c26582e88033 0x7ac5e0831f120a) (w 0x33c1898a0311ce 0x7400c8ad310ba 0x24a4026883f037e 0x2d8c54d4019924e)) (q (w 0x15c38b8695153a 0x33c43c81ef0d46 0x20544878030809b 0x44026892310f2) (w 0x2ac125404d819e 0x1a542c982450436 0x6fe0fe82f30e2e 0x174c0bf80c71645))))) (q (q (q (q (w 0x21e402b81bf1246 0x2b3c41f80cf009a 0x5144498a4b10ba 0x136482801111ce) (w 0xe44663834f0039 0x6fe00888e719c6 0x21e2125c5d30b41 0x23041258923037e)) (q (w 0x239c26982311972 0x13401941bf8022 0x3dc539404d837e 0x1c444b382a316c6) (w 0x2b3c41f80110952 0x28ec449805d003a 0x44473804d15fa 0x17400e82d70db2))) (q (q (w 0x44473804d15fa 0x2bf4547892310f2 0x664938019009a 0x16403786a70d41) (w 0x16657e84a2809b 0xd1a093c443024d 0x2e4449341bf84fa 0xca408782148497)) (q (w 0xd847078b6d005e 0x22ac4f7892684bb 0x12cc5b6427d8032 0x9f400c88ab124e) (w 0x6445583290c5e 0x25ac133827084fb 0x2f0443c88c109fe 0x257441f892705a6)))) (q (w 0x9f447380191156 0x92c1aa8171003a 0x224c49189290206 0x249c00c88ab11ca) (w 0x5c613e88e70022 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,1572928),(4,7121289991998519222425),(5,869298094390616118),(6,517280375573839717718348803775105830428678),(7,1327236),(8,1040449),(11,26598766346968594762637317),(12,123153624596533),(14,1523770),(15,84628386437720248095547414),(16,563000534916046868),(17,36876037982419176286134294),(18,846776789799190556),(19,139103590465638),(20,12618401709365224210502),(21,140200014946461),(22,11437445232199628939305),(24,17115859206808824972088180706539372550),(25,16980467932),(26,732891939128613175295111102489),(27,8707800064223880511621),(31,1612345848116297735),(32,11678236816),(33,106115691405456),(34,12953460894),(35,11879686302),(38,188188647669256628425568886788),(41,812120101421584147896101707793),(44,2072810),(45,1787984032748314628),(46,139102986444987),(47,309521885785527021149855522857),(48,140202632265839),(49,109961364447364),(50,584366036150313937223810293917),(51,15973269606),(53,3568251274284576785656348202509811981467402246),(54,16980484196),(56,1008905833206161504),(58,1148524020469555370),(63,128658431582413),(65,4612122903329330618397),(66,14942214005766452543494),(67,1148524020402225309),(68,31133566426172603503026196),(69,9371990935068652675175),(70,846773498580123788),(71,140200686117008),(72,140200551866512),(73,824258248483995751),(74,237708971168674583382570696710),(75,2535603289261842384422832974643208),(76,140200551833744),(78,90673421332635070482382865),(79,812120101089506725772310880273),(80,231996578817230496323125107838576020989261883807678468),(84,31435797845041965414219784),(85,1908838),(87,1139539363417735222),(88,123708548628632),(89,33249445000048515221987369),(90,12819243169),(91,106115691372688),(92,231232670102095071045420187892564233558464019489161222),(93,130857723297937),(95,34896853230242715430960374287311592325429187485702),(97,139653346230425),(99,15638241382),(102,419240837358325360212851415673300687388678),(105,139652540924057),(106,163418362088262686699541282820),(107,38388006927212796845662253),(108,869298094457856157),(109,729669461565677620),(111,9371761230047717007486),(112,990910679035879557),(114,6678496062889744572460),(119,1396146123604959251),(121,1582191373794258791636246970105860),(126,1031443624968503398),(127,10604445847),(128,240182432473111279504160170009),(130,4612172464368526991396),(135,828762947824410776),(136,17114718310),(137,15369511065),(139,1441187617638162449),(140,119997251088368066158075910),(141,4686035998007867187225),(142,106114751766686),(143,869298094457921696),(145,123315045777652445849600045),(147,3501389872573015421419716306270022617006129156),(148,1148524019999678624),(149,517249969057436205706030699464956550709254),(150,2555838656235978549494469877899289),(151,15369511095),(154,1139536063003131932),(156,229252134248484),(157,106114550341789),(160,732917329448656765746627649544),(161,30528070435645666550423577),(162,139103993077933),(163,1878069770264682516),(164,4686036000204541804589),(165,16980123829),(166,17114382438),(167,9408708773486836170896),(168,1396185707433091110),(170,140202632290487),(172,8117414164280642871429),(175,977381736601378968),(176,127556637737062),(177,10330573032681254363144),(178,106115422945437),(179,127557107556497),(181,470472529962809583681530961928),(182,1071984267951915110),(184,1026943868665069593),(185,95668720124007),(186,16040452198),(188,140203303436390),(189,10403119255),(190,103366643785891),(191,15369699430),(192,101167352037535),(196,119997251088368065889640454),(197,140203303420006),(198,89464311009550906924777497),(200,84628054184644544429195281),(203,1010273924621969205002758537261),(207,4685738737340367683604),(209,309521885785522502704942096409),(210,2051917675033296449106136915877141136426606600),(211,95668317429913),(214,38387195225430408647106607),(217,252563344060155608334577418256),(218,1769574),(219,1044943977416245350),(223,139101174464699),(225,1148522371202113692),(227,106115154485405),(228,89464348029142592689324040),(229,1008911880453062808),(231,4686035995256739479588),(233,2089338281477061417178066940436500),(236,140203102093414),(240,105015105847459),(245,140192094945305),(253,38085258972452033805811718),(255,123158724812825),(257,11419197076555677939049360733958707010131013451780),(260,5755663404414403936281),(262,139103590449254),(263,1441187618577834029),(264,17114316902),(265,125356406571173),(268,9334921798841802350744),(277,21103583714415427064346838364510781446),(278,67707225415760481077239833),(279,17047478463),(280,1646694),(281,2072805),(282,129757741351014),(284,572010483151200281),(285,169880855445574),(286,1148539964193185864),(291,3300651863962563972450557570369421422276706308),(294,9408708775686396313757),(295,12148031637),(296,812120101421584147896101838865),(297,11476983911),(298,972881985667440797),(299,6085460710890110692861538700902412),(302,76472970675218252400263320),(303,10805772439),(305,631406847849362328707794395161),(306,106114550341785),(308,4612140924325849374761),(309,14496997529),(310,1044943977483362406),(315,1387210952025743396),(317,2398342472200047796249),(319,1148528417710415974),(321,102815948365981),(322,36876037982423024912449577),(323,851283137400242204),(324,1265568126918533158),(325,109958210052197),(335,1022571720197425513278413840422),(336,89464348029142593159110664),(337,1507430),(338,7010609527556194615399),(339,125906699329684),(340,1144045712696500327),(341,237500820553798),(346,10330613560681330614297),(350,15705284765),(352,3984960646213118771236),(353,14905257468874591666192),(354,584378730055891841214181515404),(355,13221798050),(356,129208187142246),(357,55011880640527521374502937),(367,1400676115471384649),(375,9408681751337839542375),(376,1400689310013595721),(381,6789226077373800300647),(388,12617969301671677190183),(389,163283785678918),(393,201),(394,140200283398246),(396,37783433332437439970910249),(397,15369412773),(398,31133566426176451928014889),(414,584365431650461100515561529484),(419,139104060186811),(429,37782916652445147303510038),(448,26598323548540835773751304),(451,15369576612),(461,262472608284849956899566780422),(462,2555776748051376657561661292544006),(463,2555776747748960717202868393869318),(465,29319697991322303774007304),(473,983017482207241834319828893702),(474,1876169),(481,11437445230550092947478),(482,123616244075262640916799494),(484,837738256744751140),(492,421963096293707725014234013504468852801540),(496,1387164214527172649),(508,1459208065542299652),(509,1459221259950268420),(510,15705120965),(511,69290715334167639861748295734005104649),(512,12987079838376688615449),(513,102816485245085),(514,169882734321714),(516,11843836618302697742428),(518,89464311135661043279568937),(519,4462593156786105411270135023607860),(522,1638599),(527,980563363679048020811141709890),(539,1711493214270103659),(544,16118816500653607469545739104427229188),(547,940928126220059082455077281833),(551,1950114167680049193),(552,1917132),(555,131403183644837),(557,128452205653182433972502536),(561,31435871735616445784309782),(564,130856716443824),(566,11806353092075116109849),(571,37782732347126299540922406),(573,31133566426164905914957832),(579,1441205211434975261),(581,1860035029313708057),(584,4501446940837164785689),(587,436884901942714393),(588,1513262256791060496),(593,2072796),(595,1008921229187940496),(596,1387164214527172653),(597,6899897525270080618520),(599,1724935288642060361),(602,4612235514213554298921),(603,15034212507),(605,9408848406516499669162),(620,31434469589394466420293640),(623,31435871586986662495100969),(632,1630311),(634,103669447779559916049842198),(641,1008859096646262821),(645,12618144956902229458966),(648,1071984268153323665),(652,4612235516959917588512),(653,1711436585059000412),(654,980480551153464649256701919238),(655,1148520721666203814),(656,12913288357932669026334),(658,15034212510),(662,2109588498292167009418566680363016),(663,589382020818824303714407374620712511971334),(666,107903418626640142393868361),(668,1148520721599078557),(674,102266795630643),(684,2109610787560398836092710112460808),(690,423386745632137223),(694,99517413482653),(695,1044961021390069924),(697,29319919527920163474620448),(699,108202919607636519910105135),(702,770075777293893655572324597782),(715,60452932272498995852812313),(725,26598655675514100539138068),(727,13134581738870691110980),(730,11437445230550092947481),(753,9335119983066949713964),(754,31435797993673398440861732),(756,119989614136321549866778630),(759,3578916077418162888724),(762,1648386740300103726),(763,1008895387510153312),(765,1396149973036736537),(769,89464237222583958203867144),(787,188574432247858),(792,1860043277261799497),(794,11806353092076055748637),(799,3800484182882397888553),(800,139653010686105),(803,1900697),(813,292766415063351321),(814,76773578762594728556044414),(816,11400574282943886336036),(818,1387164214258737197),(830,14352044320389790793794),(831,14499438098204019703812),(832,101167217803417),(834,14647012050793696116740),(836,128450877253388956818538501),(838,15089787958356128956422),(841,14610172612439680614406),(842,3481897),(845,3547417),(849,1387137825308483604),(853,3350797),(855,14462598659850004201478),(859,8707732492637753811089),(861,209465153175602),(867,3449113),(869,3514649),(870,84628386370159656615223316),(872,855787295844180131),(874,28683330126454147512456834814838538996538088325138),(875,3416349),(879,3481929),(880,3481959),(882,3514697),(883,3514711),(884,1396149973036736550),(889,3449129),(892,3547433),(893,3219755),(896,3416365),(898,3481901),(900,3416379),(903,7971749565248537874576325514248198),(905,2398315446753187594260),(909,3547445),(910,2547993),(912,3449143),(915,3547447),(916,3383611),(917,3449161),(918,7564011834922329342092),(921,108312097063049),(927,3547457),(931,3252549),(932,11990680904179520684036),(937,14499618272979467206722),(943,14610298737421724516418),(946,15053020595190753755202),(951,3383639),(953,1589822351414444054),(955,139648849444990),(966,3514721),(970,3416421),(971,3449189),(977,3449191),(982,89070643478552),(989,227057339220018),(990,229256362475570),(992,15385071002865149321257),(996,1396149973036736534),(997,1026906480504512540),(999,37782916796574630708518941),(1000,119697676230353639839383581),(1006,14647012061241271173124),(1014,1148520721598988442),(1024,2048741264040418498981349084528648),(1064,3579091739248066953286),(1096,12986944728738331992096),(1108,26598766346969694072938504),(1126,463910897484898329),(1128,314473645795076575262272897056),(1138,16980025517),(1181,1396170314471628838),(1185,193133457167108237248782532614),(1186,3416373),(1187,208915598770235),(1188,3449141),(1190,2150158270771006118228631549427716),(1192,563003285842886726),(1193,13208332683067894718505),(1194,169328482099220),(1195,1387164214124494893),(1197,169328750534692),(1198,1482905),(1199,3481957),(1202,2629929),(1203,3383607),(1204,2629943),(1205,31132238197548901095252000),(1206,3383655),(1209,3416445),(1212,1507481),(1213,1499289),(1219,3121461),(1220,1441205211435089945),(1221,1387164214258737193),(1222,1387137825644060713),(1223,15369347236),(1225,106390084249006641569333277),(1228,106115422937254),(1229,15570837657),(1234,8560320677881603981457),(1237,3449175),(1240,1441205211434917905),(1243,3383679),(1247,1396146124410372121),(1248,11437445226701466705945),(1250,37783433305411993916342304),(1251,15570739353),(1254,4612172457769041264672),(1255,33249297426094277889032262),(1256,16980082845),(1257,1876184),(1258,127558718529700),(1259,2150158270771006118235229424582662),(1263,14966554779),(1264,2548009),(1265,1337599329254555670),(1270,14497013941),(1271,139102986444981),(1279,139103590424749),(1281,16980123821),(1286,101167351906343),(1291,140203706032311),(1293,1387138925356941332),(1294,15570903224),(1298,1148524020201087126),(1299,208915598639163),(1301,1711437685778587693),(1306,846776247359135892),(1308,1860043276859023382),(1309,139102986444973),(1311,11400650846886532259876),(1315,13134568225872584024105),(1317,16980123805),(1318,1441256888481480736),(1319,139102986346653),(1321,1769673),(1322,1148520721666203798),(1323,139102986395805),(1324,16980074653),(1325,1720444884831969342),(1331,279253417023684628),(1332,129758077452517),(1333,14497095833),(1336,208915598639155),(1337,1396185707433091094),(1346,37782732306603249683062825),(1348,124828380101244950839754825),(1351,16980418780),(1352,139104060186805),(1354,869297544769216676),(1357,1876152),(1358,89464311009554755215458312),(1361,170436516528135),(1362,11437445230550093021225),(1363,1387141124380270633),(1367,71334187369106840803901597),(1368,15100993689),(1369,972890232608497812),(1371,32644797613767974040444964),(1376,31434469602905265302405128),(1377,125355868725285),(1380,99139185693987378546917384),(1382,103366442524825),(1383,1581209),(1384,26598323548540835505274888),(1385,16979959965),(1386,11363649243207575085076),(1387,1582191373794443236556237485244420),(1388,169328482099236),(1394,1396146124611698710),(1395,26598323611591230288461832),(1396,14497161400),(1397,26598766324441800062976008),(1398,104465887043734),(1401,1646776),(1406,16980459741),(1407,1711436586065600541),(1408,1711436584387567645),(1410,2941225),(1411,435579043897361967706576557386363226685446),(1412,16980345037),(1414,31435539694226968511299652),(1419,1540284404982284358),(1421,131403183644834),(1427,1387138925357015081),(1428,125347882704933),(1429,7121294495598011400220),(1430,1720506462113882234),(1431,1062977070777532485),(1436,130855642439825),(1437,208915598762029),(1438,11437445230550093045801),(1440,1144019321196298385),(1441,127555160891501),(1442,1026904281481256984),(1445,17114685630),(1450,1396207697397170198),(1453,3691774914281344386526094347763736),(1455,13208364209366676987945),(1456,9408708773487305949344),(1457,1008908027799535670),(1461,7379517314305567694857),(1464,89464237222574612355031048),(1465,1062181872851422762905601449992),(1467,17114194087),(1468,314463368523481624088825462792),(1469,1582191373794258791633498526580740),(1471,17114316895),(1473,2109625633168246083508376011325476),(1474,1441187619047579689),(1482,16980484140),(1484,89464347758918368374235141),(1486,106115221594269),(1487,2576128492272046993798200480104454),(1490,13208332683067894841382),(1496,103366375415972),(1499,1876121),(1502,154487692656662),(1503,128656552149046),(1504,1008892082800304153),(1506,101167352037528),(1507,101167351922727),(1510,128656552132660),(1513,2190757759251544668352068463411268),(1514,12138426030394045923364),(1515,2109620692289638907222691686940680),(1516,262470492148165809933201719312),(1517,982954919263072627079889969158),(1520,2398315445104255696916),(1521,2941237),(1527,15570837687),(1528,1044929675845353516),(1531,17113669695),(1533,176475173437476),(1536,15705145384),(1537,227057338966066),(1539,1540287703718494281),(1540,1441187618846269481),(1541,1441187618846138393),(1542,3246942226540660965384),(1543,1585320401054588960),(1544,1139514621720625180),(1545,869298094457921684),(1546,1261056276323049479),(1548,1441205211435089949),(1550,13134568226422339739683),(1552,118479416146543790589607942),(1553,17114710079),(1555,139104126533676),(1559,1148524020201087142),(1564,51509167028041400470556865141441429508),(1565,227055057289238),(1567,564532698138107373520033136656),(1569,125906229436460),(1571,3501383072076922303766703468608220092350824471),(1572,869298635421351964),(1573,84628386437721347741392904),(1575,1441187617638129681),(1577,628911625031406149845175746576),(1582,17114685662),(1585,10920972448372451778596),(1592,572010482949873689),(1593,100617461989524),(1595,8265010643660253265948),(1596,31133308239319462188605481),(1597,842272647731642501),(1602,980563363679120083354257047618),(1604,209460522270756),(1605,17114718412),(1606,1720444884832075873),(1608,37783433336941040000933929),(1609,869299193298288797),(1610,31132533327438582426968072),(1611,6653214727822437208897846946111496),(1612,31435539694226968511299592),(1613,208915598630941),(1614,1441205211434975257),(1617,14499438109751106387972),(1618,193138595101796555179694358532),(1621,84628054184646193965113349),(1624,272378244514438206082985115689),(1626,14497095861),(1628,14497095863),(1630,1441205211435089951),(1631,1441205211435032607),(1632,1135009372893569078),(1633,208915598680155),(1634,16980418748),(1636,16980418785),(1638,2048741269480400219812491260272662),(1640,12654961887705280823366),(1644,129757943210201),(1645,3468384220218468253716),(1646,14497013913),(1649,3800484176835083935785),(1651,17047478433),(1652,1144053409278304382),(1653,139103590424733),(1654,217894071489092187435565219848),(1656,17113669727),(1660,13208364209916567371849),(1663,118757188673605),(1666,84628386370166254490329113),(1670,1582216129874555527191914881269764),(1672,127558449815705),(1674,140203706007647),(1675,31133566534280436378812438),(1680,6267848945353055470842849171677192),(1682,31133566426172603503026198),(1684,106390084249006641569308697),(1686,238047824592932),(1690,63144577091456966753701091441725644806),(1692,855785096552390815),(1693,1148546011037622449),(1696,9408888922420270260384),(1698,107605761608481292780216356),(1699,567611759686263561220191520715571594469382),(1702,26598766346961997491544072),(1703,628940037776913478527738871934),(1709,208915598762085),(1710,11363649242107258019859),(1714,1720444885033295934),(1716,1711437685778554909),(1720,84628386370172851560062996),(1724,65139919988403118505392991128179048454),(1726,17114341551),(1727,7121289991998519304368),(1728,869295345544437908),(1729,5756068766866727477272),(1731,1720444883153936439),(1734,3984960646211776692265),(1738,7121294492840642314268),(1739,2150185509078721673959301611405318),(1742,4501446955131822555158),(1743,302088503041446059126781526041),(1744,140203705983159),(1747,8781695137358022049953),(1748,1720444885033402462),(1751,812120101421584147895967424520),(1753,980563363679120080605477978178),(1754,1612345298226061350),(1756,106389051208817216156344337),(1757,13540207406371123019780),(1758,1139540461855711389),(1760,1139539363417718836),(1761,13134568225872584187940),(1763,139653681873022),(1764,107598235323386771469148165),(1775,128656552067116),(1777,129661131472797063147208772),(1778,197365894365220),(1781,855786745148711066),(1785,17114579007),(1786,119988322805682997972582406),(1787,15101075639),(1790,1711436585126076493),(1791,1711436584656314445),(1792,3984960646212179370025),(1795,84628386437713650757320721),(1797,139104127205430),(1798,12819316891),(1799,106115490029732),(1802,7748194942241065255946335701008450),(1804,1053963820920447028),(1805,4685765761137155350569),(1808,38388006895683750492110877),(1816,139104127189044),(1836,9372085528807869751422),(1838,139102986281117),(1844,1387164214124453908),(1848,1540279455770124307),(1854,38387896215218208723419168),(1855,13134644787066249257001),(1856,15385147560757058314260),(1857,15906676940),(1869,1540287703919870025),(1871,10957861432924001845286),(1872,563003833450930212),(1874,29961965646352615401808146135582077422675828219910),(1880,139104127385640),(1895,16980074669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1724140 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5c4125c95d107d 0x249c11980191156 0xc8c11688788033 0x5c64e984d31536) (w 0x5c4063831b13a9 0x44494417193a6 0x440c5892884cf 0x1054316832911ce)) (q (w 0x9c60da80ab09a6 0x21e418989ed0459 0x76c038427d84e2 0x1c617f82fd178a) (w 0x1e4c10d876f0051 0x17140f98e7f0582 0x104400c835d1126 0x116a014c32300e2))) (q (q (w 0x42c05e86c9091a 0xa0410580ed00c6 0x18e191810305f6 0x2f14086821b0511) (w 0xac40318301018a 0x2641db81a506ea 0x72c5e0816b06f2 0x239c00889290056)) (q (w 0x15c19180710052 0x40c00c8645045a 0x5c4491858d098a 0x9c426989050822) (w 0x2c6a014c87904fa 0xf8c33981dd04f2 0xd2470783a700ea 0x18e194863d003a)))) (q (q (q (w 0x2b32014c0290495 0x17dc0ae40718656 0x1cc14181b9069a 0x21e203ac85d0086) (w 0x1c7c4a280bd931a 0x20fa0b8c2d51126 0x696316832d0bf6 0xb5443c8aa5018e)) (q (w 0x39fc05581a48397 0x1c5c4af801910f2 0x72c49182d5017a 0x2f6473889302e2) (w 0x21e4552811100cd 0xb5405e80111252 0x19e0b886e90436 0x72405ec21b02c1))) (q (q (w 0x24142c98057082a 0x21e473f80ab0462 0x255c38b869512be 0x20fc16a80191246) (w 0x3dc5aa816082e3 0x241402b8a9d082a 0x1a5443c883f076a 0x2c9c388871712ce)) (q (w 0x167c16a887903de 0x6964cd817182e2 0x16444e984dd1209 0x84420684df1246) (w 0xde447386410572 0x2c9c38b869502e2 0x39fc491417190f2 0x5c40d2859f0156))))) (q (q (q (q (w 0x21e4593871712be 0x19e44980670032 0x7fa0b8c13b010d 0x696262862b0b4a) (w 0x2dc415c8cb911cd 0x24143ce80570df2 0x2ac2d288791cfe 0x644e9862b1246)) (q (w 0x14d448241cb9182 0x18a449188791cfe 0x642cf80ab0b4a 0x1bc43ca8e7e8497) (w 0x24a45b8814d04e3 0x105447380110572 0x248c00c805717de 0xc4c41f8879120a))) (q (q (w 0x20fc0d281cb0496 0x27424c42799182 0x10ac2dd876b08aa 0x1b9464b81190852) (w 0x1bc437b8701128a 0x7642c884110492 0xed4482841500ae 0x2d8c00882b91252)) (q (w 0x92c13c8a9b10f2 0x205428181a50396 0x276460883f11ee 0x4663f6817b14a9) (w 0x276033809d1125 0x274033897b1181 0x19d412984ba80cf 0xa4455409d8a3e)))) (q (q (q (w 0x5c40e1406780ce 0x32c2f441719afa 0x6966dd85f48197 0x259c39489b7017d) (w 0x289c01081cf0f9a 0x19d205fc2d70c7a 0xedc0338deb096e 0x135419381208387)) (q (w 0x8944cc88c08243 0x3f20e5c8790436 0x3ac63d424b882a 0x256c544871081d7) (w 0x2d8c23d81cb11aa 0x24a400881ff11ce 0x248c01488ab03ee 0x241443c8057060a))) (q (q (w 0x152c75080188397 0x21e401488ab03ee 0x217406780308033 0x72c00c88d50386) (w 0x243c40a897b107e 0xc4c482892310f2 0x254a00cc0291156 0x6446082d51bca)) (q (w 0x241401488ab03ee 0x6643c89230626 0x70c42e403193a6 0x22ac4ad8d4d11aa) (w 0x78c4c741c38052 0x239c00889290386 0x15c1168d2117de 0xc426284d5107e)))))) (q (q (q (q (q (w 0x19c2ed8879120a 0x641da80190b3e 0x159c10382c68033 0x19c2ed80c7046a) (w 0x17dc5e040318032 0x3dc4608b6304da 0x20fc02b8ae70212 0x24142628115082a)) (q (w 0x2ac118862d036a 0x70e062801910f2 0x3d40eb828f0365 0x9140e180a301ee) (w 0x1a541508109021a 0x1c6438b80570d96 0x4542c982f3107e 0x6d448281f7098a))) (q (q (w 0x2ac118862d1156 0x21e448780c50052 0x45601889230032 0x18b45b1814d04cd) (w 0x6411884150156 0x55c03a8e0c8367 0xcbc63b81151926 0x19c137862d060a)) (q (w 0x2004067885d057a 0x15c0188923098a 0x6cc07b890510f2 0x135441f80291156) (w 0x8c40da84150592 0x369a03ac0190156 0x217403a813b02ea 0x200419780cf059a)))) (q (q (q (w 0x15c0d9830501ee 0x241426284d5107e 0x8c431688ab036a 0x21e403380290156) (w 0x6601889230032 0x22014c1f70701 0x4c40ad40098696 0x353c00781cd00f2)) (q (w 0x72018c3570506 0x2b4c52c889b025a 0x2e44ad40678022 0x11a401840759a9a) (w 0x98415484511672 0xd5c0078079011a 0x226c03a801d0506 0x2b0405480c50562))) (q (q (w 0x2194033893515a2 0x247c0fb80571a9a 0x13340d088ff104a 0x211c189890d0b1a) (w 0x1c00880190c82 0x2e600380111102 0x325a08ac0111101 0x15620adc7390e56)) (q (w 0x187c349848d02de 0x32744c482b10522 0x34840c4815b1362 0x164420884cd0342) (w 0x7bc26c415b80ae 0x15c0ad85db1136 0x23fc412891f0b22 0x24bc2cf88810342))))) (q (q (q (q (w 0x211c189890d0172 0x1c00886410032 0x123c277853c8173 0x7dc2c7810482df) (w 0x194c2ee8dc682eb 0x105405582c919d2 0x1c00889350462 0x29c1cd41b38172)) (q (w 0x1fa053c53d0a6e 0x2aca063cdc7018e 0xa45688865018a 0xff424d843b0092) (w 0x70e0fb8dc709a6 0x2abc24f8037042d 0xc4141835700fa 0x742dd889b0562))) (q (q (w 0x2a45608507018a 0x21945688075020a 0x243408080570b26 0x132444081f70386) (w 0x68447f8825123e 0x6cc063892f1b8e 0x64320884705ce 0x1c00880b90156)) (q (w 0xde11884148063 0x2e401880ab0592 0x236c1f0887e8063 0x274c44a4075925a) (w 0x11fc241857480fb 0x2e6189888c8153 0x21d2063c325185d 0x6ce569888f131a)))) (q (q (q (w 0x216209ec13d05d9 0x14cc607813d0366 0x12f209ec48108fa 0x8ea0d9c48108fe) (w 0x238a0e1c48108fe 0x295c02e88590336 0x70c09e82d7003a 0x11f42998c0f09ce)) (q (w 0x6ca09ec91b0902 0x4f609e87850ede 0x332448980b310e9 0x6427d86530b76) (w 0x246c241847f027a 0x15c2c88c98827b 0x6ce240847f08fa 0x70e2a5858d0151))) (q (q (w 0x72e09e84c514a5 0x240409e84c70031 0x332448941cd8396 0x15ec3d4871b1316) (w 0x120c55888bd044a 0x73448d858b08fe 0x4f4262862b10ea 0x734265883a839b)) (q (w 0x4f609e81cb1202 0x2c448084cb0365 0x4448f81eb09e2 0x26fa058c83b11c6) (w 0x8942bd87a90e4e 0x11fc315858b10ea 0xb5465c88bd0906 0x20ec0588cb9117a))))))) (q (q (q (q (q (q (w 0x13d426140b1899e 0x1204241847f01ee 0x287419288bd044a 0x20ec26488751076) (w 0x72e05880190b4a 0x89448f80c71179 0x26dc2bd8da90436 0x15c215874f12da)) (q (w 0x72c48084cd0b22 0x120c23f847d10ea 0x6441d813d0902 0x15c2ac40c78162) (w 0x11fc23e84cd0b22 0xc4c48041cb8902 0xc40d081eb0396 0x2c400c80c711c6))) (q (q (w 0x2f8c56c40319076 0x152c0fb88bd0152 0x274c3198913064e 0x2a601884dd0b4a) (w 0x2a42c789d31225 0x2d7a054c03109ba 0x272058c98b17c6 0x741938d11076e)) (q (w 0x1c6c4c583e1117a 0x240401881c30f52 0x2edc489409d8152 0xc204ec031013a) (w 0x167c48940c792f2 0x15ec3d4871b1316 0x31c19388bd044a 0xc4241847f013a)))) (q (q (q (w 0x27605489010b22 0x247c008811311c5 0x72063c031013a 0x1c6c447895b0012) (w 0x2cc0fb87a90b8a 0xcb406389130386 0x27448f801111c6 0x120c23f80a91202)) (q (w 0x2643a8031027a 0x6d2018cdf70031 0x2aa04ec4d50012 0x135c00c40a98012) (w 0x2a6054862c818f 0xfea089c0090461 0x34410e85930e92 0xc3c213842b0192))) (q (q (w 0x1a6c39386df0212 0x3dc26187790eea 0x120423f847d0996 0xb54479843d101a) (w 0x44c4808057117a 0xc9404e883b10ea 0xdc0c5409d8152 0x238c008891f0153)) (q (w 0x240558009013a 0x21c6be813a8013 0x2760de8018810f 0x62089c4cf0031) (w 0x13ec00c413d89b6 0x6ee0dd80188317 0x620dec4fd0031 0x127400c41c389f2))))) (q (q (q (q (w 0x73629180188397 0x620ebc53f0031 0x129400c41ff8942 0x6c60d88018842f) (w 0x620d7c1af0031 0x71400c41ab8356 0x7060e08018838b 0x6210ec5490031)) (q (w 0x150c00c422d8a82 0x662a38018846b 0x129a129c5290a49 0x5dc69c42678a52) (w 0x14e266805282ef 0x2f120b8c3a702e1 0x164401a426d8646 0x57e26a815e806b))) (q (q (w 0x5e213cc18b0cad 0x7fc30f41798156 0x72c0e1822c84fb 0xa260e1821c8503) (w 0x240445e88cd1075 0x6d443a85a512ba 0x18ac00488a713da 0x1dcc60742a18226)) (q (w 0x238c45e81a101ee 0x120423f83290646 0xa842648009114e 0x2c3467f88508553) (w 0x135407189c70b16 0x229c240847f08fa 0xc4c48084c70012 0x6cc05540098542)))) (q (q (q (w 0xc4c48084c710ea 0x18b4004883b0542 0x26004883b0552 0x20ca071c1b10081) (w 0x5460a8830f01ee 0x2e0a01ac9e10069 0x6ce16e8391044a 0xe7a150c1db02e5)) (q (w 0x2456b42a98012 0xb4e00487d0857b 0x1a4a101c0090405 0x243af42e98012) (w 0xc7e0048b7a85f7 0x1aba042c0090109 0x2434643318012 0xcee00487648673))) (q (q (w 0x19f21a1c0090ea5 0x244eb43558012 0xd960048c2086b3 0x32921b6c0091871) (w 0x241ce436f8012 0xdde00486d486e7 0x2c1a1c0c009188d 0x2468643898012)) (q (w 0x3ce00480f28717 0x35e21c6c0091909 0x2469a438f8012 0xe560048d968727) (w 0x351a1ccc0091b65 0x241e2439d8012 0xe86004852e873f 0x2521d4c0091285)))))) (q (q (q (q (q (w 0x244a640958012 0x48e00481228757 0x2f62123c009048d 0x241ec43af8012) (w 0x8ae004822a8777 0x4aa035c00900d5 0x24006412b8012 0x33600480cc801b)) (q (w 0x2820cbc009032d 0x2409340a18012 0x56e004815a824f 0x20c2004c009083d) (w 0x20e43f388370456 0xf16089862a8783 0x9aa1e9c2230735 0x70c5df43d9827a))) (q (q (w 0xf961948a9a87bf 0x32e40da8c951191 0xe8c43243f191de 0xfc452584c50226) (w 0x243402b81ef11de 0x251435143f18626 0x2dc443286f1019e 0x19e02b82b900ce)) (q (w 0x131452c8d4d10c9 0x19c0a181b511ba 0x243402b83f10572 0x7bc1198313125e) (w 0x50e063841480cf 0x2cf21f8c4f3039d 0xd8c06c4035806a 0xb544f181c881b3)))) (q (q (q (w 0x10e4045873287f7 0xff60ff808b8866 0x102203c38306b1 0x186a205c1b1038a) (w 0x167c4d2440d808e 0x47404783e28827 0x32f208ec1b1038a 0xe6c60341b186fe)) (q (w 0x9361af824c882f 0x90c1afcb051b69 0x107e04c86728833 0x6a60d483a507cd) (w 0x112213c043067d 0xd2408f8d7f02ee 0x25940c6411f8642 0x48e0918dfc82ef))) (q (q (w 0xdec01689691709 0x6ee0dd80408643 0x17e462e81cd0819 0x19cc10b8098885f) (w 0x9f62d2827c8863 0x128a219c18b0ca5 0x38040da44358316 0x211c1b385bb01a6)) (q (w 0x24bc03386570ca6 0x22cc72e889b151e 0x396452c88dd149e 0xce28480331102) (w 0x412033c1130369 0x5643bb40d383fa 0x19720acc3690ada 0x66c42388650656))))) (q (q (q (q (w 0x82c18044398342 0x37e06f87770656 0xcac06f82050d01 0x21940de815881bf) (w 0x10e406f88470326 0x7e45cc40df830e 0xd141d2813282b3 0x312c0794345867e)) (q (w 0x874673822c81e7 0x34a1d2c1130316 0x87c1d540d38b8a 0x104423d843992a2) (w 0x7dc2c981050b7a 0x35145ed80088877 0x25143ca897305d6 0x194a21ec1050b7a))) (q (q (w 0x62c1d2862b0c1e 0x6fa1d2c113126a 0xc1c25f41bf869e 0x55c0988044860f) (w 0xa3c05183a88263 0x1ba407d83cd079e 0x1ce438889670f92 0x2e5432940a39292)) (q (w 0x7040d7804082af 0x117422c8424835f 0xd3e14d85f4851f 0x3a11ec66f0479) (w 0xd621d4c20b040a 0x304443144258b86 0x46e264811a8887 0x35a0e2c1c507d1)))) (q (q (q (w 0x38c1f440d78b1a 0x60c51240e3838a 0x11265678888838b 0x2c4225cbf719c5) (w 0x4444d826b1106 0x25ec44284d510ce 0x6d42cf8449112a 0x2c641684d50c8e)) (q (w 0x1f20c2c18504a5 0xdbc260407d8226 0x2b44388819d0ede 0x6f425c80c505e6) (w 0x88c10f83f307ee 0x353423d8bd71096 0x221419188831586 0x152c46684110996))) (q (q (w 0x155405c80ab00ae 0x18bc315858b00fa 0x222c44488670226 0x34ec316407d8162) (w 0x9ae192819d96c2 0x2232018c03100f9 0x2c405585a5119a 0x219c0188885078a)) (q (w 0x212c0728d808063 0x2334442407d9106 0x19542e985e281cb 0x2cba226c3670893) (w 0x7d415e8daf184e 0x63414881e303ce 0x89459e8a9d19da 0x15c16a85550b22)))))))) (q (q (q (q (q (q (q (w 0x12c410641e7899a 0x1b7c0f3817f151e 0x1b0c36489670d2a 0xc4445888d1a0a) (w 0x22142cf80b1019e 0x113442583b510ce 0xd8422441e7825e 0xc20f3c1e71106)) (q (w 0x7d605880cf0bde 0x7d60fa8a4b1095 0x32e408084d31119 0x79c56181f5110a) (w 0x2c4018819510ce 0x220a0f3ca4b1096 0x2e20f3c1e70296 0x39444641f58836))) (q (q (w 0x396058886703ea 0xc041de82a11789 0x57c208824f02d6 0x684072832313da) (w 0x15c00881031136 0x13340f3888910ce 0x2c401881f5111a 0x4444d81f502f2)) (q (w 0x2a2072c1e71112 0x14240ab40a98156 0x8cc5618d4d1096 0x219c0188057099a) (w 0x220c05881e71112 0x2b92072c0b901ca 0x76c1364157844a 0x2c40818bb100fa)))) (q (q (q (w 0x10ea03ec8831892 0x22240d08ad10192 0xfd41fb888b0fe6 0x22642a5841117ae) (w 0x15c0fb859301ca 0x76e01880b10992 0x221c31e82d71b39 0x221410d81db1332)) (q (w 0x10442a588cd08f6 0x39444c80310992 0x79e0fb80b100ae 0x2fc405ec0bd07f5) (w 0x2a4055889b0022 0x2c402b859303ce 0x5fa0f3c415111a 0x83646680fd81fa))) (q (q (w 0x2c41e38bef17e2 0x7d420a888d10ce 0x28e4361443b8b3e 0x68444d810b0152) (w 0x225421d88890022 0x15c01884c903ce 0x219c05881f5111a 0x17642e68dde83cf)) (q (w 0x76c44a859f02b6 0x2224008889b0152 0x2234018888b0fe6 0x56e058886703ea) (w 0xc5c1b7809b016d 0x86c10f822307ee 0x104423d854b17ae 0x162c05588951586))))) (q (q (q (q (w 0x56c5f7812f064a 0x79c07680f7110a 0x219c0fa888d00ae 0xc405884c91116) (w 0xeb473e889a816f 0xc405884c906f2 0x30ec3e6864c82b7 0x18f40ad8aed01da)) (q (w 0x1f444384f3032a 0x10444668885023e 0x2c426480e51132 0x220c19482a30062) (w 0x2bcc446407d816e 0x2dc441832900fa 0x13cc2048c1880fb 0x2a6c4258379076e))) (q (q (w 0x2214191802b02d6 0x2a402b8411119a 0x440d0889b0172 0x39444c807d1112) (w 0x220c01880b10992 0x2872018c867016e 0x168c1c382a705ea 0x19cc22b833e80fb)) (q (w 0x2de0c98caa8163 0xaa205cc3b70549 0xa4402b82bf02c6 0x56e284837081cb) (w 0x76e22e84590859 0x2b920f3c3611825 0x6c12241f581ee 0x18ec17d42a5802a)))) (q (q (q (w 0x143460342a78c72 0x6160c2867285eb 0x19c433983b104a5 0xc5e1d3867285f7) (w 0xcfe4e88367000d 0xdc64398d8d120d 0x6ea204c1af0439 0x61462e41ab8356)) (q (w 0x144c1a141858bf2 0x2e7c2fa81fb0f5e 0xfc5d285750536 0xa742bb403f8a96) (w 0x23a409a892c8377 0xa6e089862e826b 0x381c0ac8ca306c9 0xc1c3bc869b0df2))) (q (q (w 0x3dc112830f0786 0xa762c785150992 0xc2183ca531149 0x11c046416782ce) (w 0xcc40fc867e811b 0x370c60e82e10526 0x2a945af8cbf079a 0x25b439f87970136)) (q (w 0x1f643e9809112ce 0x2a14328801d0f9a 0x2f4a149c58d06f2 0x131c2088c790a56) (w 0x213406e84b907e6 0x1fdc14984e709e6 0x4445983791146 0x378a149c54b0b1a)))))) (q (q (q (q (q (w 0x104463c87a70a56 0x12e41f984c712a6 0x1634279884d01ba 0x1cc06d815c81bb) (w 0x5761418357034e 0x1cdc4b38973088d 0x213460c82e18e6a 0x741dc809102ba)) (q (w 0x22cc1bc80dd150a 0xa4c2e280310022 0xcf406d815281bb 0xa1c0c3828300e6) (w 0xb8460c83cf109a 0x2a1400e8091059e 0x171401880dd09ce 0x22cc1bc82930b76))) (q (q (w 0x174421740db8022 0x227c16e831c81bb 0xde400c81c10122 0x11c2348bcc8033) (w 0x37400c81cd0cde 0x18240eb86708033 0x57615c847682a7 0x103200cc1530031)) (q (w 0x7343378bcd0bc2 0xa120a9c22d01ba 0x24444f863d05ba 0xc400c8153042e) (w 0x21a411280db02ba 0x4445981b50c56 0xde444e88ad060e 0x36e53588a08033)))) (q (q (q (w 0x4406d40198032 0xae40f9841881b7 0xb7400e8ecf0062 0x21a40da8225063a) (w 0x162c317832d1142 0x18ac44e830706f2 0x6645680191162 0x18142fc8dc10ca5)) (q (w 0x8b6459862b0ce6 0x32fc6ad8c9b080d 0x114c0e18c191362 0x22c445187f7179a) (w 0x1e844b987a90e7e 0xa4e33985ed16be 0x356c64d83830849 0x30644d88cbf0ca2))) (q (q (w 0x25cc3d4873f09e6 0xa4c20482cf8f42 0x57445187f7050e 0x17b45af82251162) (w 0x70c5e642878ce6 0x14ca149c1af043a 0x9142af84210846 0x2f3423a828d03c6)) (q (w 0x69c207428d89ce 0xa4c14682cf109a 0x1e543c682870da2 0x1ea43d087a70df2) (w 0x17e4305850d16be 0x17b430286090c02 0x228c3fb86730cea 0x574018854b0b1a))))) (q (q (q (q (w 0xa120d3c2251162 0x227c31e82dd06f6 0x228411688b1034e 0x18ac3178869065a) (w 0xc1c0da80db1166 0x337400c889d115a 0x36e1a580308033 0x2c220d3c1851799)) (q (w 0x22c40d3822d8a0a 0xa1626a8018834f 0x8cc45642878aaa 0xc1a143c8b1050e) (w 0x532146c8a509a6 0x31c0a188a5119a 0x69c71884328287 0x9c430142939162))) (q (q (w 0x17842e88bcc84e3 0x17e421880dc859f 0x1b94564847885c3 0x15d402087a700ee) (w 0x73433985ed0c02 0x70c0e5828102a6 0xc416782e1179a 0x227465c88a104e2)) (q (w 0x152c26588cd0822 0xc1c02b8593036a 0x54e166803080ef 0x44c4348077105d) (w 0xb86466889c80ef 0x2a2187c82f064a 0xcf643484d30b2e 0xc9444e832d105e)))) (q (q (q (w 0x7c4029824686cb 0x2bac56086f30e56 0xc423682b90e72 0x15c20885910342) (w 0xba415b824680a7 0x2dfc2ac424781ea 0xf0e04d84950132 0x101e0788685048d)) (q (w 0xdbc203822306bd 0x15c2c881e903f2 0x10261fb836e86bf 0x11ec5eb821f0446) (w 0x14a207cc0d06be 0x3a7a167c8a3059e 0x101e1b784070446 0x10a40b781e900b5))) (q (q (w 0x1b943c68245048e 0x15d43d487a70df2 0x6842038553043e 0x16e02b84110b22) (w 0x123404c8d150ab1 0x92205dc6150176 0x35c430f801b0562 0x156434d86f9091a)) (q (w 0x10442c881a10556 0xefc33a401b80ae 0x15441e94047808e 0x15d42bd816f048b) (w 0x1d3c395896d0f12 0x11c30f848d0856 0x1fdc02d801b0a1a 0x2ec2f688a300a6))))))) (q (q (q (q (q (q (w 0x16442088057059e 0x22840d081eb0152 0x15c0d083c28037 0x11c00d8c0c808f) (w 0x22942c8841100ae 0x44c26980a90342 0x40c0f5832f0526 0xd944508629098a)) (q (w 0x6c26a882e8037 0x228c3fb840e8037 0x15c208858f0a96 0x227408980470342) (w 0x104426a882f119a 0x2a6c456858f098a 0x134c45288690036 0x2272029c01b0546))) (q (q (w 0x14c45083ad067a 0x2ec567882e8177 0x227a05dc0531142 0x39fc018834b1602) (w 0x1e84426879512e6 0x17b430085750276 0x34ec1f483e3142e 0x21a44668411113a)) (q (w 0x1354417862d0226 0x22942c6854b0176 0xa8c54d88ad09a6 0x6e00d80531142) (w 0x102c0a1826b1139 0x20bc6be8869034e 0x14c450801b050e 0x274c00c830e8037)))) (q (q (q (w 0x14e00d8307036a 0x1ce436380f50215 0x68426680571816 0x42c1af8dc28177) (w 0x1f643e9869b0f2e 0x133402b85bd1ab6 0x5dc60441438342 0xd620bbc2b70446)) (q (w 0x10441e141438286 0x91e1db8254834f 0x1fdc05d81770285 0x2134123889f1146) (w 0x9c401884e909e6 0x14c45081a1034e 0xa4c03b84cd036a 0x164c00c882f00ae))) (q (q (w 0x6c18389d3115a 0x1cfc1bc89888177 0x193428687d90cea 0x69e0d0863d138a) (w 0x1cfc34d80e51939 0x143469485730f22 0xedc1238675109a 0x197c3fb81a7003a)) (q (w 0x228418281a1099a 0x39427780ba81cb 0x228419782710062 0x21a402b81b500a6) (w 0x22b403b8307105e 0x6c4e980190526 0x94a00cc01b0c5e 0x714129401b8306))))) (q (q (q (q (w 0x17b4611893a80a7 0x259c4b6857b0af2 0x1e9c3738c0680ef 0x3b450640bb8af6) (w 0x3b608989d281cb 0xa3420d88cd0495 0x4bc43489d3113a 0x6445980111142)) (q (w 0x7144cd882e838b 0x22cc00888a10b3e 0x91e14281c58032 0x61c1f4837914b5) (w 0x1de434d810b0497 0x15c26689ab0fc2 0x227c321832501ca 0x1b846da821b1332))) (q (q (w 0x22740e288ad0eea 0x91c4178869119a 0x22cc00888a1051a 0x60402240e58032) (w 0x1b846da821b01ca 0xc940e288ad0eea 0x20bc43488cd113a 0x6445980111142)) (q (w 0x14546038247051a 0xa3426680191166 0xb82072c247105e 0x20bc07281131972) (w 0x444508869048e 0x39614680191166 0x741a6813107cd 0x386411c8c7106f2)))) (q (q (q (w 0x3140c38195109a 0x3dc5de81090216 0x44c01b82c90a2a 0x2fbc44e81b5098a) (w 0xcb441780570156 0x228407288690546 0xa3400c88b30022 0x27e052809e806f)) (q (w 0x231a052cb6b10d5 0x20aa072c845092e 0x1b34486413183d6 0xc8c6398af3018a) (w 0x20c3ec88c90d36 0x44440863d0c9a 0x121c0f184aa8303 0x1dc37787350486))) (q (q (w 0x2a42c882250822 0xae400888471062 0x32470380f2838b 0x20045de83fb01a2) (w 0xc9401b88c701ee 0x164c02b88fd0652 0x91e46682a281e7 0x21fc097820d118d)) (q (w 0x1c7a106c41b082a 0xa7412ac3fb07fe 0x22c19481ff006e 0x163c2a585a515d2) (w 0x24b4278822503e6 0x208407b83b50462 0x197c081887f11fa 0x231a045c90b09a6)))))) (q (q (q (q (q (w 0x242c269808b1972 0x44476820d0117 0xa8c5e3847a83ff 0x15c0ff892d03e6) (w 0x4447683250116 0x91a0ffc10310fe 0x23b4266851501e6 0x22c49688c70022)) (q (w 0x21fc00888ed0117 0x119402640f383fe 0x13613982750026 0x1f4c12b8b3b0255) (w 0xbcc38b89490e0a 0xc00080150026 0x101409540018072 0xe4ad863d05ae))) (q (q (w 0x1421f838b04ad 0xe22002c3310df6 0x140cb863b0246 0x121c59d80030552) (w 0xcc437d8001073e 0xf341ea818f0072 0x256c00882a88007 0x7bc1e6871715b2)) (q (w 0xae41ea818f0072 0x4400141239362 0x1f7417589490fa6 0x1c1437d8001000a) (w 0x7bc091833105d2 0x63c4d883cd090e 0x601c82b907aa 0x161aa863b032d)))) (q (q (q (w 0x22e441b83270545 0x1f746448004831f 0x1aa435286ab031e 0x4c23285c100de) (w 0x9cc13a804d0b22 0x7bc34a87050486 0x48441b40058072 0x13a427783ab1172)) (q (w 0x5416d82d914e2 0x2cec35182eb018a 0xa5400287d50e2e 0x121c0f7820f0532) (w 0x61c64e89b1079a 0x12401c82b907aa 0x386c4c38002800b 0x48c000870512b6))) (q (q (w 0x26c40f782b9000a 0x3dc2648aea8003 0x81c01840038342 0x29cc2778380800b) (w 0x18dc1c88a27128e 0x1c44394896705aa 0xfc2009c9490fa6 0x13a4009404985aa)) (q (w 0x72009c95b017e 0xde41c883e30696 0x24bc00888e8809b 0x2fe245871080df) (w 0x486166834b07cd 0x6e409d8259084d 0x63e28286528247 0x65428a80f719b5))))) (q (q (q (q (w 0x7fe42b8197819e 0x81e52984c71071 0x14dc106c6310f09 0x17b411b857a841f) (w 0xac42dd8617192e 0x25cc39583d50ca2 0x1e1c3c4896d0e7e 0x164420887850f22)) (q (w 0x90e2ed8030846f 0x91e15882b90c3e 0x1e8c2bd82450ae9 0x19442dd86150bda) (w 0xf5439b873912e6 0x264c6dc848d048e 0x164411b816f0a7a 0x10540ec84111056))) (q (q (w 0xc4c2cf84c51072 0x211c3f3883713a6 0x20d4279819b0022 0xadc6f983d082df) (w 0x1cfc4b9851b0736 0x1f9c41b87a90f42 0x9b401b41d98a1a 0x20c46ad87d90742)) (q (w 0x254c01f821b0446 0x145c20881d90af2 0x13cc0cd87e7106e 0x81a01fc54b0b26) (w 0x66c10741d9898a 0x123c3e7420789e6 0x2a4103803f0b86 0x20ac0ec8011108e)))) (q (q (q (w 0xe4c0658008807f 0x1e1c38d8973028e 0x14f42e185bd0f22 0x32e279819b0f9e) (w 0x2bf20a3cb390061 0x10cc2ef8653030a 0x2394018419b8bbe 0x81e1b5803083b3)) (q (w 0x43e17e810f0125 0x46415681df02e5 0x211a08cc51f1b42 0x194c0ad80110336) (w 0x20cc70085bb0caa 0x2104173882b078e 0x17e402c415b8466 0x44423815b1b42))) (q (q (w 0x19d400d8aec82b7 0x57c0b98bc48037 0x27b400d83bd0646 0x44423815b105e) (w 0x14c0aa401b886a 0x55631384bc80a7 0x190c417815b85ae 0x104428a883304ba)) (q (w 0x169441c84c50432 0x211c09788410a96 0xc943178bef00a6 0x6c41a8a03086a) (w 0x4405488468037 0xa8a0afc01b106a 0x6e00d815f064a 0xb0a0afc21b02d9))))))))) (q (q (q (q (q (q (q (q (w 0x9941f44085810a 0x5ce767803082db 0x1be456a82a50141 0x7dc3d4871b0e4e) (w 0x20a2050c22516be 0x654080419b81ee 0x39c03d872c83bf 0x1c444b38ae480f7)) (q (w 0x88c0dd829e841f 0x6ee4b68c630566 0xc211bc35d0061 0xd5c018424586d2) (w 0x95e1b18030848f 0xc2105c20b0061 0xd440184205840a 0x9b62f0803084b3))) (q (q (w 0xdd2139c5d10061 0x9bc109427584de 0x85613782148427 0xc203cc0790061) (w 0x96c018426184c2 0x1ce039803084b7 0xc2142ca3b0061 0x4a401842878d6e)) (q (w 0xa3664980308253 0xc2149c56d0061 0x15bc01842838506 0xa664c78030852b) (w 0xc214fca030061 0x9bc21b42a5946a 0xace1628030855b 0xc2032c0650061)))) (q (q (q (w 0x9bc12e4145828a 0x5f60be803084bb 0xc2075c0eb0061 0x36401842c38826) (w 0x37606e803081b3 0xc206fc0df0061 0x47401842c5881a 0x2c613780b0823b)) (q (w 0xc2046c08d0061 0x134018426f8752 0x4860908030809b 0xc2091c1230061) (w 0xb1c181403193fe 0x6f407482930972 0x31ca149c113048a 0x5f400742c784de))) (q (q (w 0x5f600e80eb81d6 0x2aa164c329000d 0xb3642388c9119a 0x44c3158313121a) (w 0xcac16480111102 0x2de2164c29b0646 0x47409442cf81ee 0x4761648329046e)) (q (w 0x82c0074129800e 0x20e2105c2a50606 0x167c1898841063a 0xadc2d881fa854b) (w 0x49413d8b5f057e 0x23344048857120e 0xa944e9865f14a6 0x1c243708335066e))))) (q (q (q (q (w 0xdec016871f0e46 0x18f4098862b05ba 0x3d41fa8094824b 0x10a421582bf056e) (w 0x1a6c37283cb0216 0x132c3d487a70e7e 0xd7c1fb8bd6812b 0x1044265854b06de)) (q (w 0x1bcc0a0810c8217 0xafc1e587390d8e 0x87c1118c0d0216 0x132c0c980951b6a) (w 0x13b429040958822 0x1dbc36b8c07027e 0x31408686c30d8a 0x4fe26583330606))) (q (q (w 0x1e8428680610ae9 0x1b22030c7bd02aa 0x1a41fb81f90d12 0x1e040628685021a) (w 0x42c265813f0606 0x1841718c0d05ca 0xde41be837f04de 0x152c2658411012a)) (q (w 0xc4c46188bb014a 0x197c315858b0b3e 0x22e43fd863d0262 0x494418884f0326) (w 0xc8c16481130526 0x6d4094829b0656 0x242a030c17d0226 0x2561898069919a)))) (q (q (q (w 0x231c0988113036a 0x18442282c90646 0x9e4094829b0656 0x1ebc2d785f480c3) (w 0x1e5433f80810aea 0x7a40fc835f12da 0x2f5c3a7875101e2 0x132c2a584290a5a)) (q (w 0x75c06e40818822 0xfcc25c83df18ba 0xc4c45d80a50102 0x1fec45c88c30326) (w 0xc8c07681251062 0x197c089862b0b16 0x7417b80070262 0x474030824504b2))) (q (q (w 0x206164829b07b2 0x20446380951089 0x81c00381310646 0xa6c1ec811d00c2) (w 0x49422140818592 0xc8c0898081109e 0x91412c801d000e 0xa6c1ec811d00c2)) (q (w 0x18608981b50592 0x20a2040c25901d5 0x211204ac8570596 0x2bfa034c8c700d2) (w 0x25cc01688c71982 0xb639a873712ce 0x104404b89510285 0x22ec26480a50b1e)))))) (q (q (q (q (q (w 0x1fec45c88311186 0x45c0d88c090c7a 0xb404a80e50c6a 0xb600e8131012a) (w 0x12b45bb82a10601 0x257419189ed178a 0x914074820a812f 0xb46218298818b)) (q (w 0x25c062831300c2 0x764054895d0102 0x25e6c18844805b 0x745d8865b1191) (w 0x211c06f808104de 0x1c6016801100e2 0xb1a040c08300c1 0x219404088c9049e))) (q (q (w 0x1c412c801d048a 0xb400881d9126a 0x81427981808107 0x23244bd88470106) (w 0x91400e88650102 0x76449a807104b2 0xb60308011005a 0xb400382371c1d)) (q (w 0x5bc414402d84de 0x25ec4644061908a 0x1b2c70383ba80e3 0x324388871912ce) (w 0x7dc400895b01a2 0x167c03f8bbe8103 0x4bc4648185025e 0x94420b4083800e)))) (q (q (q (w 0x1e9c2de86e50dce 0x10442a585750166 0x17146ca8024818b 0xc5c2a28d8d0746) (w 0x88c1fa80c50bda 0x152c208847b17ae 0x20c445d828b014a 0x1c56783130152)) (q (w 0x21ac0fb87fb1172 0xc4c41888bb099a 0x230c4648007159e 0x380446e40c58106) (w 0x219406c81650b8a 0xc9426680570746 0x25e442340df83ee 0xa8c486832501be))) (q (q (w 0x22044978af3064a 0x97c0ce40df864a 0x3502072c325144a 0x3943008bef04ca) (w 0x31419280df142e 0x20aa041c0070106 0x9fc20a40c58412 0x2b3c41540df829a)) (q (w 0x20c2a5849101d7 0x37c1bc865f078e 0xe9c00e863d011e 0x2c5c0ea844081e3) (w 0x9dc19a83370986 0x34406487090dce 0x299c38f87250e22 0x3dc2fd848b026e))))) (q (q (q (q (w 0x2a6c196882b018a 0x131c20880f110f6 0x20c16a830510e6 0x37c1bc865f078e) (w 0xe9c00e863d011e 0x31618988710fde 0x23c54d83d70585 0x32c414b82e881e3)) (q (w 0x37d420885910a2e 0x23e440c890705be 0x3040f1831301e2 0x255413b8335066e) (w 0x1c7c4a28709164e 0x18f40628ce3167a 0x23c00e809b01be 0xb541828379074e))) (q (q (w 0x30632f83c70106 0x241a062c32d02d9 0x2a446680df8626 0x35f406240f19082) (w 0xeb407888c2818b 0x38a085c87b159e 0x14e6be832500a6 0x38e46188cd1081)) (q (w 0x2b3c108805301be 0x98a06fc87b0216 0x17ea085c41b0516 0x132c08583790afa) (w 0xa2c2a5841101ee 0x10540a680eb0836 0x2b3c07240eb8836 0xdba075c0eb10d6)))) (q (q (q (w 0x1b2c3728109013e 0x22e41798ad10e32 0xfdc23d8223043e 0x164c265805717ae) (w 0x27e20881f70a96 0x231c2a285c51b19 0x946ca8367010e 0x20c404f80cf109e)) (q (w 0x1054075814d078e 0x42619683250836 0x1c6c1b984a90109 0x3ec3d4829100aa) (w 0x254c18e841908f6 0xb541128d250076 0x7dc1e3865f0212 0x1054075814d0b26))) (q (q (w 0x18fc0a6403b8836 0x15620d841501d6 0x27c19f80cf0129 0xa6c072808300d2) (w 0x5341e3865f0206 0xec20d841501d6 0x394418403b80aa 0xee567803b00aa)) (q (w 0x19cc02ac60b0c59 0x2a6c06f82d1011e 0x38c43d40858076 0x1a426f8082813f) (w 0x29a2075c65f039a 0x164407586770c0e 0x167c5a582b10836 0x167c5a5807e81d7))))))) (q (q (q (q (q (q (w 0x27c66280eb1802 0x54c1ee8b4b02f2 0x106c1e383db008a 0x21419683250076) (w 0x167c741861680ff 0x21603f803b01be 0x27e388876f1d35 0x159a042cc8b0109)) (q (w 0x2142ec861f08ce 0xec03f80df0b3e 0x18c27983188077 0x1fe0168069012a) (w 0x13cc61d87cd0c9d 0x104407b80630b8a 0x21ac415887f1092 0xa8c20d80e500fe))) (q (q (w 0xb41948cb5098a 0x2a4414d803b0032 0xca412683e501be 0x182c567803b0032) (w 0xec00c83290c5a 0x186c17d821680c7 0x19cc1d8808f008a 0xbec14d406380c6)) (q (w 0xca431680630c0a 0x144201dc03b0032 0x1f0438f40638b4a 0xa6c1948aa50032) (w 0x2ac2dd80df10e6 0x85c30e861b0b3e 0x18c45d82fb05ba 0xde41d8808f008a)))) (q (q (q (w 0xc5c50b8673003a 0x7d400c40458076 0x18e19683291072 0x2d7c3d487270536) (w 0x22ec11285ed01be 0xec6be840b04d6 0x1fe07680450222 0x242c0608aa70519)) (q (w 0x21c09d801d0466 0x2d7c15a80df012a 0x1c944a286e10d96 0x35f4031871f0e46) (w 0xcb441c807f0bda 0x22ec11283290032 0x114088803b064a 0x14e1d6805280ff))) (q (q (w 0x11401d823d0189 0xf8c1a4801c810b 0x2b941bc83bb0032 0x3dc18880ef02b2) (w 0x21439386f91072 0x22ec1128b5f0f52 0x37c04d828b00a6 0x23c403f8a9b029e)) (q (w 0x4442f68d7d0076 0x21ca029c313008a 0x14e01d80530626 0x7202ac04500aa) (w 0x5c438f81ef0272 0xca41ee80630032 0x21cc45d822500aa 0x2fbc0a981110076))))) (q (q (q (q (w 0xc4c02280530c16 0x1162e281528077 0x5742dd84331215 0x241c11281f3156e) (w 0x44c19189d31176 0x21cc15c80a90536 0x14e016803b000e 0x2a414d832300d1)) (q (w 0x15621a83d910fe 0x9c42e2805716b5 0x44c4e980e303e6 0x1c09882b90152) (w 0xf6401683230076 0x14e02980550536 0x1f74211851d0979 0x1e5437382eb0abe))) (q (q (w 0x170c2de804f0e36 0x1e843d382bf056e 0x1064160847b0f52 0x10440fb854b1b6a) (w 0x18e2cf887a80ab 0x1fe09e89d310f5 0x3174042c28108a1 0x186c109826c810f)) (q (w 0x3c0d780b503c2 0x72c0e180e1043a 0x8a407c81a4811f 0x1dc1868575044e) (w 0x1c441fb896712da 0x197c0fe86650bca 0x26e20882d50a96 0x85c2dc825b0081)))) (q (q (q (w 0x26c060c0dd04e6 0x19bc0478c010b4e 0xde44388087039a 0x23e0e58c00810f) (w 0x18040d782891801 0x21c5a58673011e 0x1fc145886b13a6 0x644158327027a)) (q (w 0x1c0f587ef00a6 0x21cc033829b0076 0x163c22580a080ff 0x202445d8907010f) (w 0x40c03f80530032 0x6d44e9829b064e 0x70c228408f827a 0x25ac461409b843a))) (q (q (w 0x16ec2288d8d04da 0xee430d801d0a8a 0x61c0d780b5055e 0x6401d80070136) (w 0xa6c193807f00a6 0x26e09e81b513a6 0x26e04d81cb08a1 0x1dc388898d0181)) (q (w 0x230c20882d5044a 0x31740e685f90b22 0x7342fc80c080ef 0x231a050c09b18ba) (w 0x36342dd85c50866 0xc640c588c6816b 0x70410b821d09ce 0x2d431185450122)))))) (q (q (q (q (q (w 0x26c03b8ce30142 0xa6c19380530032 0x4f40da808f13a6 0xa2203bc37900fe) (w 0x18040d784510396 0x1dc5a5813d0ce6 0x242c17783c880ef 0x6ac0c7813301fe)) (q (w 0x70c315821d0c0a 0x1dc19784510226 0x7dc2a5829b0076 0x85c03f80530032) (w 0x33e2047c6010082 0xfcc2af879312da 0x152c10e80ad08f2 0x114431586050386))) (q (q (w 0x6403f858f03ee 0x10410b85ed00a6 0x19d40e6808f0c02 0x2e2020cb4b0ce6) (w 0x102047c34102f6 0x33c42f40418226 0x1a6c0c381ab021a 0x70c20882ab043a)) (q (w 0x210448380570996 0x1fc029801913a6 0x273a048c1cb00ee 0xaac38d898d0c4a) (w 0x24204dc5910822 0x180428684510226 0x1045a586730cea 0x2462c88cf88083)))) (q (q (q (w 0x374162866f0109 0x85c0898e010b76 0xefc1db801d0132 0x19c020829b065e) (w 0x14c00c807f00ee 0x171442240858076 0x3804042812d086a 0x7400c80070cbe)) (q (w 0xcbc0338041076e 0x14c01d807f00ee 0x6ac10e40858536 0x22a442f40a1837a) (w 0x241c02b84cb0142 0x44c4e980851082 0xef400e821705ae 0x19c02083b70132))) (q (q (w 0xa6c03f8077065e 0xec00380530032 0x33c74040418626 0x1de071890680a7) (w 0x614020407f99c6 0x125401f405980b2 0x6403088410196 0x16442288370fce)) (q (w 0x131c01d80071052 0xfe18988390082 0xfc01681c51055 0x10401d80071072) (w 0x22e41cd403f8626 0x36e44c982250446 0xae40d084cd031a 0x1cf43c687390de6))))) (q (q (q (q (w 0x1cd44b38a711546 0x25cc32885c90b82 0x216279846d0e6e 0x29c404289c11175) (w 0x1cd439b896712e6 0x22ea042c4f308da 0x1314682810701ee 0x33c029862f0d8a)) (q (w 0x2140168019065e 0x2a4098809500d2 0xec003803f0342 0xfe02c83130082) (w 0x3dc112820f1315 0x10e2029c8bb120e 0x104423d88b90ff6 0x3440648057119a))) (q (q (w 0x5d40fb85bd15a2 0x14c02b80e304d2 0xcbc54d862f098a 0x4c403481a10032) (w 0x1c02080590626 0xc6c07140858076 0x2642da88ba8133 0xde44b387951cfe)) (q (w 0x11b405887350e6e 0x214016840306a6 0x1c054813100d2 0x16418980410076) (w 0x714016403f807e 0x10401f83131072 0x3c204cc03b000e 0x641978a9b00aa)))) (q (q (q (w 0x20ac2c882250132 0x1f9c01d80070152 0x211441b83131072 0xfe01f883100b2) (w 0x9a421e87a10121 0x1f9c0168019168a 0x152c4158591106e 0x14e404b40999082)) (q (w 0x1f4c4c686510032 0x17143cb8623147e 0x26473f81f3096a 0x21146d085ed1082) (w 0x91a04cc82b0b22 0x18400c808f0136 0x2a6c4e98323098a 0xec41c882b0132))) (q (q (w 0xc5402c83130082 0x19d42868da10bda 0x3362030c03f076e 0xc2c12440998486) (w 0x242c02b85910822 0xeac1f784bc8143 0x14dc44882d909d2 0x1e344c68b3b182a)) (q (w 0x1dbc4a289730d8e 0x1cdc39c873d0192 0x11b45f080170e6a 0x26415c81ef0142) (w 0xc8c26281eb0032 0xc4c54d89d30b3e 0x19d4286831500b2 0x1840d0803f076e)))))))) (q (q (q (q (q (w 0x5e020803b000e 0x23e427786850011 0xab416c8a711032 0x1e544b9898d1cfe) (w 0x1cdc06880c9128a 0x6840f5846d17c2 0x28619181188013 0x2448584cd0135)) (q (w 0x23a004c1eb0032 0xbba047c3b7048e 0x23c12989df0306 0x18400b80a10012) (w 0xc5433a85ed0a1a 0x1c01f83b71b42 0x16418980410076 0x5e208823a8013))) (q (q (w 0xfe4858075099a 0x16c1f08445187d 0xaac606871b01ea 0x6842088565008e) (w 0x3442c88057099a 0x69c57384ef09d2 0xb5c266805702ee 0xf3a023c1a10032)) (q (w 0x1cdc3e98c4f0256 0xf842de839d1292 0x23c4483837103ee 0x18f40d082d71012) (w 0x7401f804700b7 0x51c20f403f8032 0x17b4020818508a2 0x240548313007e)))) (q (q (q (w 0x10401d80070262 0x25b4048403f80b2 0x24b403a854b0e22 0x76c1bb40479216) (w 0x1ce427181690e56 0x6844c48519066e 0x332030c4cd0c7a 0x1d63638949182a)) (q (w 0x1ca46018df300c1 0x33c2c8863d0a1a 0xb5c02b8ae70192 0x1860d0805b099a) (w 0xf840d888f900d5 0x1c4439a8c1512b6 0x2b9c06480610d86 0x11c02d84cd00ae))) (q (q (w 0xfc28686710bda 0xb5c18980a900b2 0x640988009003a 0x10401d80070342) (w 0x274c2cf8098807f 0x11b201fc03f008f 0x10401f81ef17f6 0x4c4004801d05ae)) (q (w 0xfe01d80070032 0x1a5439c80010491 0xae417587171292 0x15443dd400183de) (w 0xce427784e90676 0x6c460489b1144e 0x1c444a487390fa6 0x2d1202dc63d05ae))))) (q (q (q (q (w 0x16c4ad81e30532 0x20dc42285910002 0x4c401f87e71072 0xc4c020801905ae) (w 0x7401d800700b2 0x43a000c0a90012 0xb4191802b04ea 0x16401d80a90002)) (q (w 0x9441b740018012 0x1ce40f281f10e56 0x5dc2088aeb1582 0x13342c881a108da) (w 0x22ec41888b9014a 0x2a409882b90642 0x10401d8007005a 0x4004801d0626))) (q (q (w 0x4c454d807e8057 0xdec00c8313065e 0x401580851062 0xec0038009003a) (w 0x61898415029a 0xeac1ca8bd5051d 0x89c10f886a8013 0xfe1a785748057)) (q (w 0x1ec458b87750dc2 0x131c2a586850012 0x21aa004c03d0822 0x13c00a871b1436) (w 0xfdc6e48bd70f3a 0x1e4c4b6803e802b 0x1a1400487b11b86 0x2601e84110a96)))) (q (q (w 0xfe43882251171 0x1b94603828f1d49 0xbac38887190ede 0xb6c01e82231b1a) (w 0x131c20880150012 0x25ec015803f0a96 0x18ac2c5895d0032 0x10400084d5036a)) (q (w 0x34b43bc404f8cbe 0x13c43580f90982 0x197c00a800905b6 0x257400c862b0b16) (w 0x104402084c70a96 0x13540da803f0056 0x4c00112f6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2089112),(1,3578961114515223289864),(2,125905155678252),(3,1572928),(4,9408316914682609066020),(5,869298094390616118),(6,63144577096415981166736575117937287174),(7,1327236),(8,1040449),(9,172884213550828036222991343758685491134470),(10,30242046524799125747468833312058146821),(11,1391668916015267913),(12,17114234932),(13,139100503080984),(14,1523770),(15,84628386437720248095547414),(16,563000534916046868),(17,36876037982419176286134294),(18,846776789799190556),(19,139103590465638),(20,250090486259217874363533697032),(21,100062470660131),(22,1482796),(24,139103590424620),(25,139654956556414),(26,255037713276640295870957649945),(27,1474612),(29,2089153),(31,100062470889511),(32,2089056),(33,106115691405456),(34,869292043251064933),(35,1876012),(36,38388006895662307666591773),(38,58337459990928340428447788),(41,564561110920192889990607609881),(42,170158465513752710767424224637591943954438),(46,139102986444987),(47,309521885785527021149855522857),(49,15637184552),(50,584366036150313937223004954668),(51,835680),(52,76169706153089825214619689),(54,16980484196),(55,139653279121508),(56,139648245415990),(57,86321394720812),(58,573050128741584276843137867992385116643344),(59,68916151235402048757071913),(60,86321126219820),(61,923341288442667141),(62,125907571744916),(64,137490194910523502384380187443895348674568),(65,4649142509858837676085),(67,5172269495107302270586298449461254),(68,31133566426172603503026196),(69,41875306734514348552307328515989381145),(70,846770199038361644),(73,824258248483995751),(74,60453006298219400678154268),(75,9297861658260877844504),(78,106113677893728),(79,1391668916216643657),(81,765066591610577739871248777222),(83,479135186863247045812360197686505393881094),(85,1908838),(87,1139539363417735222),(89,33249445000048515221987369),(91,84628054292737532824330245),(93,272378244514546306768901292070),(94,38551628052386442851203646535502053384),(95,1391660668067176473),(97,139653346230425),(99,14564270176),(105,563007134804385837),(106,163418362088262686699541282820),(107,314474552710833743613588316205),(108,106115154288684),(109,106115557187628),(113,68915487017480468155670569),(118,1876064),(121,76170738923044578468929561),(126,125907370426470),(128,240182432473111279504160170009),(130,4612172464368526991396),(137,1777760),(138,17046183976),(141,572025878662586393),(143,106115422937269),(144,869299194237812780),(145,7121289991996975587372),(147,427415755685924351888863206407067406483460),(149,63140865363456567636623088149843804166),(151,15369511095),(154,1026888891472805916),(162,139103993077804),(164,4686036000204541804589),(165,16980123829),(168,93698613893546147033006118),(169,12953460780),(170,4501446958431565561906),(171,11437445226701668032534),(172,89464348029135995418124293),(173,36875853483471385083207733),(174,37782732347135645389758502),(175,1071984267951390759),(176,127556637737062),(177,10330573032681254363144),(178,106115422945437),(179,127557107327020),(181,470472529962809583681530961928),(185,16980074540),(191,15369699430),(194,17114685537),(196,119997251088368065889640454),(197,16980353120),(199,16980476109),(200,84628054184644544429195281),(203,38386973837461783285309465),(205,702645108444725271),(207,4685738737340367683604),(209,309521885785522502704942096409),(212,7121289991997982236829),(214,38387195225430408647106607),(217,314468205850091591984893730852),(218,1769574),(219,1044943977416245350),(221,68627399133161624460146278420250435620),(222,14832345184),(223,16980123835),(227,106115154485405),(228,89464348029142592689324040),(231,4686035995256739479588),(233,2089338281477061417178066940436500),(239,29319144589002841736323097),(243,1139516820879220884),(255,4056868196409564960906348052520985),(257,1393944955634237999951901235275096629882961924),(262,1589827299619569737),(263,1391642524984328214),(266,1026911435622481965),(268,9334921798841802350744),(277,2576121057377186358089761547386886),(278,2072781),(279,17047478463),(280,1646694),(281,2072805),(282,999920078052130912),(284,572010483151200281),(289,15906676780),(293,945844527474021458367319121953),(296,812120101421584147896101838865),(298,232739022897969732928537346892591966221287277308706838),(299,106115556941868),(302,76472970675218252400099373),(304,129205167022124),(307,941364485729419361),(308,4612140924325849374761),(312,309516143387771246825305350152),(318,129755862401120),(321,102815277228076),(322,139102986444844),(323,8707732487689481625644),(325,109958210052197),(326,869299192425848876),(330,1044961021389996076),(332,15369273388),(333,1507424),(334,51510160957731330885865589017038495750),(335,16980123692),(337,1507430),(339,1783494180170465346),(340,311979932621640291905047756806),(342,1711493211115839533),(345,584378730055891841213107634220),(346,10330613560681330614297),(350,163424709612943488351884935172),(358,76775386548006004766351401),(359,38386641665464065440514056),(361,14611532742963090702365),(367,1400676115471384649),(372,1783450743219552262),(376,1400689310013595721),(378,1540353675020140617),(388,12617969301671677190183),(393,201),(396,37783433332437439970910249),(399,163424709428498565612926271492),(415,16979828800),(417,1769972933713297474),(418,869298094726267036),(419,139104060186811),(428,262470491963644309505084358662),(429,37782916652445147303510038),(438,6287710403957583072697317876432900),(439,19948973277232295430979588),(441,311980235037580650697946431494),(451,15369576612),(454,119697676230361338300080194),(455,7951650389209365051915210374381574),(460,119697676230361337964535874),(461,262472608284849956899566780422),(465,29319697991322303774007304),(466,139646433460320),(469,262470491963644302907209203716),(471,32039854998554296940249104),(473,983017482207241834319828893702),(474,1876169),(480,4056932576848501045460045832421400),(482,1900640),(496,1387164214527172649),(508,1459208065542299652),(509,257522055577684927996519170056),(510,628943665624409600370368372832),(512,12987079838376688615449),(516,2048704130070959944093166811144208),(522,1638599),(524,257522661737785265933424836644),(537,16980476000),(538,2072672),(542,567611759321180188354387697640571591229446),(551,1950114167680049193),(552,1917132),(561,31435871735616445784309782),(566,11806353092075116109849),(573,31133566426164905914957832),(599,1724935288642060361),(632,1630311),(645,12618144956902229458966),(674,102266795630643),(725,26598655675514100539138068),(756,119989614136321549866778630),(762,1648386740300103726),(765,1396149973036736537),(769,89464237222583958203867144),(792,1860043277261799497),(799,3800484182882397888553),(816,11400574282943886336036),(818,1387164214258737197),(842,3481897),(845,3547417),(861,209465153175602),(867,3449113),(869,3514649),(880,3481959),(882,3514697),(883,3514711),(884,1396149973036736550),(889,3449129),(900,3416379),(903,7971749565248537874576325514248198),(905,2398315446753187594260),(909,3547445),(910,2547993),(912,3449143),(927,3547457),(931,3252549),(951,3383639),(966,3514721),(970,3416421),(971,3449189),(982,89070643478552),(997,1026906480504512540),(1126,463910897484898329),(1128,314473645795076575262272897056),(1186,3416373),(1187,208915598770235),(1188,3449141),(1192,563003285842886726),(1194,169328482099220),(1195,1387164214124494893),(1197,169328750534692),(1198,1482905),(1199,3481957),(1203,3383607),(1206,3383655),(1209,3416445),(1213,1499289),(1220,1441205211435089945),(1221,1387164214258737193),(1222,1387137825644060713),(1243,3383679),(1254,4612172457769041264672),(1256,16980082845),(1257,1876184),(1271,139102986444981),(1301,1711437685778587693),(1315,13134568225872584024105),(1317,16980123805),(1318,1441256888481480736),(1336,208915598639155),(1354,869297544769216676),(1357,1876152),(1362,11437445230550093021225),(1383,1581209),(1386,11363649243207575085076),(1388,169328482099236),(1396,14497161400),(1397,26598766324441800062976008),(1401,1646776),(1419,1540284404982284358),(1428,125347882704933),(1429,7121294495598011400220),(1430,1720506462113882234),(1437,208915598762029),(1440,1144019321196298385),(1441,127555160891501),(1442,1026904281481256984),(1465,1062181872851422762905601449992),(1482,16980484140),(1486,106115221594269),(1506,101167352037528),(1515,2109620692289638907222691686940680),(1520,2398315445104255696916),(1536,15705145384),(1573,84628386437721347741392904),(1575,1441187617638129681),(1577,628911625031406149845175746576),(1592,572010482949873689),(1606,1720444884832075873),(1608,37783433336941040000933929),(1614,1441205211434975257),(1628,14497095863),(1633,208915598680155),(1634,16980418748),(1638,2048741269480400219812491260272662),(1640,12654961887705280823366),(1653,139103590424733),(1656,17113669727),(1675,31133566534280436378812438),(1684,106390084249006641569308697),(1702,26598766346961997491544072),(1709,208915598762085),(1710,11363649242107258019859),(1714,1720444885033295934),(1716,1711437685778554909),(1731,1720444883153936439),(1734,3984960646211776692265),(1738,7121294492840642314268),(1743,302088503041446059126781526041),(1754,1612345298226061350),(1758,1139540461855711389),(1761,13134568225872584187940),(1764,107598235323386771469148165),(1785,17114579007),(1791,1711436584656314445),(1795,84628386437713650757320721),(1797,139104127205430),(1802,7748194942241065255946335701008450),(1808,38388006895683750492110877),(1844,1387164214124453908),(1848,1540279455770124307),(1855,13134644787066249257001),(1872,563003833450930212),(1880,139104127385640)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1724140 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x13e5ca818f1801 0x1c44051876f0611 0x17d46684059807a 0xd0c1d587af1ce2) (w 0x1641768c0108a6 0x8a4027887f12a2 0x2ca4100886b05aa 0xec003800903ee)) (q (w 0x18ac2c5865f13a6 0x131c2a5895d0032 0xf402081850822 0x13540da803f0056) (w 0x1aea004c00112f6 0x13c43f8d5b0c72 0xb5426a81b50a96 0x257400c897b10d6))) (q (q (w 0x1984332402b8002 0x21ac0158b290b7e 0x13540da89d312f6 0xae000895d0032) (w 0x17b43b782f50ce1 0x10446e180b30f26 0x2bc329403d83ee 0xf42dd85bd118e)) (q (w 0x25ec004802b044a 0x257400c84d5036a 0x1040c284c70002 0x113c02a88c68013) (w 0xe400e83ed02e6 0x11ec1f0855f0572 0xec00381f70832 0x64315858b12f6)))) (q (q (q (w 0x1ea438d854b12ba 0x246da87a10f2a 0xe600084d5036a 0x17a410182d301a9) (w 0x2b644aa887f03da 0x118c33280f9009e 0x21c43f7886b0056 0x1b9c6e48b170072)) (q (w 0x1e9c38d879512e6 0x246da87a90f42 0x1042638411030a 0x18ac2c5897b0206) (w 0x6d42a5895d0032 0x21ca004c00109aa 0x2440488bb010e 0x6d44bd81030626))) (q (q (w 0x44ae801909aa 0x131c20880ba8013 0x37cc339850d0bda 0x241c2c5804106f2) (w 0x25ec46182250626 0x18ac004806313a6 0xae00084d5036a 0x104416f8cf10af5)) (q (w 0xac55287230dc2 0xc4c483858b0082 0x8944ae801905aa 0x18c4e9897b1186) (w 0x13540da862b0012 0x1414c40018002 0x1c0088070800b 0xda004c001159e))))) (q (q (q (q (w 0x13544ae81b50c7e 0x22040088001121a 0x4003806f0022 0x30c1898acf0012) (w 0xda004c001159e 0x15c301802d0312 0x1ce44a286f31102 0x211c47f88250e6e)) (q (w 0x440048af3121a 0x41e38a9b00de 0x211c0fb83a28033 0x4401988650012) (w 0xae4526402b8002 0xac01b802d02d6 0x68426682cd0822 0x24d41d282a30c5a))) (q (q (w 0x2a6c037884700ae 0x24579890d078e 0xd6201cc0010022 0x1f4c15b81631986) (w 0x262462785bd0d96 0x41438c8949193a 0xdc0fb818904d2 0x164c01c846d005a)) (q (w 0x1bc47f882500ae 0xa6c26683c71536 0x24579890d108e 0x220400c80010022) (w 0xa9a00cc0010022 0x45201dc3991bfe 0xadc174403d8002 0x32744c48c4f02c6)))) (q (q (q (w 0xec3ec873f0d36 0xfe00888ff104a 0x1bcc01b86030059 0x24d401c87390056) (w 0x6401e8057007e 0x2a6c037829b099a 0x444238af3121a 0x660048001078e)) (q (w 0x2204004825d0599 0xae000890d053e 0x7cc01583a3006d 0xa7c432890d00ae) (w 0x24bc1898881098a 0x2a6c316862f0066 0x240008847126a 0x552015c019000e))) (q (q (w 0x10442a582d70c86 0xe410c801c8073 0xcfc0ef80950a2a 0x133420d855501e6) (w 0xa7c431403983ee 0xd201fc019000e 0x95c00e800b0722 0x64003816501b2)) (q (w 0xd40ef803e806b 0x240fb82a30072 0xd60158019000e 0xbc10a81dd0689) (w 0xbe1a48a9505fe 0x106c004814b00d1 0x1c01a82a3006e 0x94420440398032)))))) (q (q (q (q (q (w 0x345c3d386e50852 0x2f140e8821b1b6a 0x164c02b84cd0126 0x145420881ad0822) (w 0x7401c825d11fa 0x15540158009005e 0xa8c01b802d099a 0x4dc00c8007006a)) (q (w 0x1a40e388628073 0x274412e8094807f 0xa8c01c803f06c2 0x106c01a8037005a) (w 0x155400c80070012 0xcfc5798856806b 0xb4015801901e6 0x49a01cc0350aaa))) (q (q (w 0xaec384869502b2 0x6cc16e871f0e46 0x7cc112829d0722 0x97445d403f8b1e) (w 0x242c017801d007e 0x18b42d2880911e2 0xb41518039026e 0xac00c80070012)) (q (w 0xba2017c0350aaa 0x171c1fc81bb0e8e 0x291c2af801d01ea 0x12c0288219003e) (w 0x14c365869512be 0x1c4438c87170746 0x152c0fb85551cd2 0x33c26488090b1e)))) (q (q (q (w 0x7c19f8856803f 0xd4004890b053e 0x1c151802f006e 0xf0200fcaf30032) (w 0x2bcc0a580370036 0x2114151829f03e6 0x640038009003e 0x24415401b8056)) (q (w 0x6c43f401f8036 0xd847588654805f 0x292c42482b5006e 0x212415a8036806b) (w 0x14142ee8dbd13de 0x142c3bc869b006a 0xda01ac4c901ee 0x190c2a589ef02b6))) (q (q (w 0xe626484110a2a 0x51401b80cf03a5 0xe42598c0103ce 0xcfc00e8849045a) (w 0xd44358cb90432 0xa8c00488730822 0x6400385150992 0x6c00f802f15e6)) (q (w 0x2a6c43d401b8056 0xae0f781de803f 0xa7c32a8361006e 0x2a6c4208135120e) (w 0x64003800900da 0xbe269801b003e 0x2ba465c859f00ed 0x2400f802f0c66))))) (q (q (q (q (w 0x64003801b0546 0xbc54d892c805f 0x6e31781130036 0x21ca017ca9b120d) (w 0x28ac3e987971cfe 0x4486802d0546 0x31c445d40358036 0xdc16b814901b2)) (q (w 0x215c0b2801d006a 0x20e400c80070236 0x243400d829b0012 0xbe579802f0002) (w 0x74279863d00bd 0xb40e3811f10ca 0x23341668083006e 0xa8c316854b1102))) (q (q (w 0x24423802f0036 0x640038a9b125e 0x38a01ac29b0002 0x7c01780091536) (w 0x1c097887a803f 0x83469440398032 0x5c4c6403f899a 0x1454266803705ae)) (q (w 0x59406c801d038e 0xa6c28a803f10be 0x1c09780350036 0xbc00f80390032) (w 0x100414d40178546 0x2e74424401f806a 0x1e3473f801f032a 0x19243e987d70f2e)))) (q (q (q (w 0xa8c01a829b0c6e 0xb42e28019000e 0x212200fc01b002e 0xd431b8b9d1922) (w 0xa8c2a5802f0b1a 0xb400c8007002e 0x6c14d801f09e6 0x74638800a803f)) (q (w 0x35c0b280d904ae 0x152c14d801f006e 0xbc00d8035002e 0x2e00c80070546) (w 0xd400d811b1091 0x10f201cc00b0536 0x359446887df09de 0xa43f588550a2a))) (q (q (w 0xde401c805703ee 0x18dc1f583e3030e 0x35c0a9858d099a 0x152c14d801f006e) (w 0xbc00d8035002e 0x2c00c80070546 0x1c4428a86308053 0x212426681f712b6)) (q (w 0x152c06b80db003a 0x7c01b800b0052 0x5c1518019000e 0x6c01780350536) (w 0x13cc06780208017 0xa406d801d0016 0x152c00f803701ae 0x1c14d80170546))))))) (q (q (q (q (q (q (w 0xd4017801b0032 0x5e0a9804c8017 0x5c18c8a9b1081 0x361c00e8165012e) (w 0x6400384af1aca 0x20ac28a86370c8a 0x2c00d829b005e 0x324200bc0350012)) (q (w 0x26dc125401f8c6e 0x20a46b48e210f9a 0x152c00f815301b2 0x5c418812f1082) (w 0x6400382a30b22 0x145400d882b0c6e 0x2c14d84c7006a 0xff2005c02f0012))) (q (q (w 0x9840464017818e 0x107441c401988a2 0x9f42bc81c90abe 0x16ec4b6869512be) (w 0x262c6c687110e2e 0xc94418822505aa 0x152c194803703ee 0x20ac08981b50b1e)) (q (w 0x44238011000e 0x363402280090016 0xb544158435108a 0xca401b83251062) (w 0x44238011000e 0x2408981b50016 0x6c4e988408037 0x5a00dc0090226)))) (q (q (q (w 0x21fa00bc0090002 0x2fc56c401f80d2 0x21cc43584cb0822 0x14c06980e28043) (w 0xf142c585a50042 0x3b4594801b0012 0x243402b82708043 0x1bc00888810626)) (q (w 0x40108325000e 0x86076801b0016 0x2324440822502b9 0xca4003806f0022) (w 0x401080370646 0x8603380ed0016 0x232444088cd1219 0x233470584328053))) (q (q (w 0x14c00583250036 0x3b419480370036 0xc940338021003e 0x72017c0090016) (w 0x212402e80cf033e 0x21ac07b833f0316 0x400f8029005e 0xf1c010801b0012)) (q (w 0x2c1948037064a 0x13c400b402f80ce 0x19c01785a5002f 0x1c00883a4805f) (w 0x860008021005e 0x3c75082830039 0xfcc0de84b901ce 0x10446a68bd710ca))))) (q (q (q (q (w 0x243402b83a50996 0xc4c2c781f70a96 0x2204497811300ce 0x4003801101da) (w 0x8401680370036 0x8d4117828c801f 0x6441b7402f813a 0x88c10f80150982)) (q (w 0x132c208876f0d96 0x22e4388871908f6 0x254067808905e6 0x24000802f002b) (w 0x44c005800f064a 0x19c2a5801b00ae 0x84016803703ee 0xbc0de8014805f))) (q (q (w 0x15c071854b03ee 0x8401680370036 0x2c007832500ce 0x3dc01140158012) (w 0x243445d863705aa 0x6c0008015120e 0xa7c00f802d006e 0x3c19280670042)) (q (w 0x367a00ac0090016 0x18dc2a582d50996 0x220443d886b10e6 0xdc00d8001002a) (w 0x8414f801f005a 0x2c007832500ce 0x1dc43d40158012 0x2403380150516)))) (q (q (q (w 0x3b4005800f064a 0x169400b8066801f 0x48c1f3400f801e 0x561bc801d04ae) (w 0xb440dc8b4107cd 0xf1c19f8848802f 0x7e0b9801c8037 0xca401b81970035)) (q (w 0x133443580011102 0xc94415800f10e6 0x6e00583130012 0x31c442481530029) (w 0x21fc08d81490472 0x2204007887b0036 0xb54004882b0002 0xca401b832510d6))) (q (q (w 0xacc60040158016 0x484021807302ce 0xa5200dc2570246 0x5c009826703c6) (w 0x95c30f801b003a 0xca401b81530486 0x1fbc438832510d6 0x220400a859f0626)) (q (w 0x2c424800f0002 0x1c6c4b9800c802f 0x3f200dc7790ee2 0x3dc00d850b0822) (w 0xca401b8017082a 0x1fbc438832510d6 0x20ac1898873099a 0x444080150012)))))) (q (q (q (q (q (w 0x3c08d800f0016 0x2441580011102 0x65406785aa802f 0xd9c00e88490722) (w 0x21fc2eb8cc5068e 0x21cc2668015002e 0x2204415886b0626 0xc9400780090002)) (q (w 0x560058329006e 0xb542a28b2b0049 0x2cb40904017878e 0x54c1a680650c2e) (w 0x10c03283e68037 0x78c0f7828702a6 0x163c12a4021869a 0x152c112815709e2))) (q (q (w 0x542d284d30462 0x8e0058329006e 0x2ac02b85930179 0x25442b8415005f) (w 0x217c3e5819b0046 0xca401b8829109e 0x240058325002a 0x211c0248844806b)) (q (w 0x1c6436582b48073 0x57a01fc0cf15aa 0x26dc33686e90bda 0x190c1c889670156) (w 0x255c00e822b0e22 0xe428a829f037e 0x211c3f388371072 0x2400081f7007e)))) (q (q (q (w 0xb5420a8015001e 0xfe0058329006e 0xac167801f1259 0x33c08d84c900ae) (w 0xfc420892f120e 0xca401b800f0002 0x7e004800b002a 0x231c1428145015d)) (q (w 0x232445d811b0056 0x3c000801f1062 0xc9400a8329006e 0x55a00fc0090016) (w 0xfe07b82b50e3a 0x7e01a8313003d 0x38843878199071d 0xe5c0df80690c6e))) (q (q (w 0x12bc07c86e902a2 0x894231809f05e2 0x20dc3f382d50b22 0xd641c84c70a2a) (w 0xe40db81ef0009 0x44238035004e 0xca401b8325001e 0xed420a859f002a)) (q (w 0x2432013c00b0012 0x1314002802b03fe 0x3c000817f036e 0x541948037064a) (w 0x2c1da84150b3e 0x9c01f801f004e 0x541948037001e 0x231a013c01f0016))))) (q (q (q (q (w 0x22ec08d802b0062 0x401388311192 0xca401b8325001e 0x2c00483b5002a) (w 0x25407e4027803e 0x7c1da8415004e 0x5400583250012 0x34121801a803f)) (q (w 0x1c844a289730fc2 0x55c47888090e3e 0x31c400e80fd119a 0xdc192800f0c6e) (w 0x167c00f80150652 0x3dc00583b5082a 0x3403480fc801b 0x7c6758015064a))) (q (q (w 0x2c00483b5082a 0x7bc1218020801b 0x7bc10782ea8037 0x6dc0b080050436) (w 0x400680f70052 0xdc09b8017002a 0x7c2cf83250652 0x1600583b5082a)) (q (w 0xbc40a8801b0455 0x20dc41c80fd044a 0x400288470fce 0x4dc00b8015001e) (w 0x7c1928329006e 0x2c00483b5082a 0x32345a18946800b 0x1c444a489b70fa6)))) (q (q (q (w 0x18dc00e81ef05d6 0x231c1ee834d1b2a 0x33ac00288c9004a 0xf1c00780010b3e) (w 0x7c09b8017002a 0x2c1928329006e 0xd9c0a480f2800b 0x232401288c31b2a)) (q (w 0x4dc00b83c71062 0x3c0458844801b 0x2c1928005002a 0x7c1e3833f0012) (w 0x55c1568e148037 0x13a44b389b70fa6 0x252407b851509de 0x210447c81cf0e22))) (q (q (w 0x6c31b814905d6 0x4dc00b801503de 0xdc00f8005001a 0x2c00783250652) (w 0x48200bc0010012 0x31c41bc801d0246 0xdc002800d0472 0x2c00783250652)) (q (w 0x5c12b80010012 0x1ec00c401b803e 0x48c0d487ad00f2 0x2d14009801d0506) (w 0x4dc00d87e7106e 0xca401b8005001a 0x24005800f064a 0x5c12b81530002)))))))) (q (q (q (q (q (w 0x292c4224013803e 0xba00cc01f0012 0x8c20a890b00d2 0x3c192800d01ee) (w 0x4d40fb80010012 0x7c09b83c7000a 0x540058329006e 0xa12009c0130032)) (q (w 0x7c00b80130a12 0x312c70383728027 0x259c36582210bf6 0x1c4438c83fb0102) (w 0x24344c5859300ae 0x24bc18984c901ee 0x4c41288ff108e 0x5400f8005001a))) (q (q (w 0xf1c1948325006e 0x3c00580090002 0x25cc1d9803a800b 0xb9c197400d928a) (w 0xe146294013860a 0x18e402884ef0706 0xc4e6835b0c76 0x220415c85c50346)) (q (w 0x3dc0098037005a 0x4442389350342 0x3240064013800e 0x68464e87130e6e) (w 0x25146ae800c802b 0xe6c1d7853a801b 0x170c2de80a709d2 0x132402b823f020a)))) (q (q (q (w 0x356c095401783ee 0x58c03a82a90fa6 0x1e1c15f8989002e 0xadc00687370d8a) (w 0xdc0fb80150572 0x4c46483231102 0x68447f88250992 0x1c0088935108e)) (q (w 0x4401980090016 0x3c00280070002 0x1401e8006801b 0x34023806e8027) (w 0x11b400ac001000a 0x3c00488470026 0x400280070022 0x2cec311838c8027))) (q (q (w 0x20940c48015131a 0x3c004884711fe 0x440198935006e 0x25140008005000e) (w 0x2204009873712e6 0x400280070022 0x243402b80028027 0x220415c88c900fa)) (q (w 0x4c016832301d2 0x211c005800d00de 0x1c00080090022 0xaf2001c00f000a) (w 0xc7c1c1824103ca 0x2dcc05b8aeb06da 0xae40d084cd00ae 0x1b1c39a89670e7a))))) (q (q (q (w 0x25cc53887390de6 0x36279846d0e6e 0x243403e82f9070d 0x19442e2806f001a) (w 0x13cc236873712e6 0xc8c464802d11fe 0x3dc666400d8022 0x1bc48681f3099a)) (q (w 0x3449a82330626 0xb419182b91192 0x2442381a10016 0x440018865001e) (w 0x2e0008005000e 0x33c00781a117c1 0x24423800b006e 0x1c008800310ca))) (q (q (w 0x1ba006c001000a 0x4040f181f70532 0xdc0068313121a 0x2442381a10016) (w 0x440018865001e 0x22040008005000e 0x400280070022 0x0)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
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
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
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
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h28 h30 h43 h56 h58 h59 h60 h64 h73 h84 h105 h107 h109 h120 h124 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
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
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have u106 := (R (R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107) u109 109)
  have u42 := (R u106 Z2117 106)
  have good : Claims4 f s1724140 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3908,(R u1 Z6 1),(R u1 Z6 1)⟩,Z884,(R u106 Z1752 106),(R u120 Z2841 120)⟩,⟨⟨(R u7 Z305 7),(R Z3998 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1119,(R u37 (R u7 Z1973 7) 37),Z3320⟩,⟨⟨(R (R Z545 u73 73) u107 107),Z4103,(R (R Z545 u73 73) u107 107),(R (R Z545 u73 73) u107 107)⟩,(R (R Z1338 u89 89) u122 122),Z2370,Z3528⟩,⟨(R u71 Z748 71),Z1557,(R (R Z2642 u113 113) u123 123),Z3753⟩⟩,⟨⟨⟨Z61,Z3935,Z61,Z61⟩,Z922,Z1831,(R u57 Z2923 57)⟩,⟨⟨(R u7 Z340 7),Z4019,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1163 71),(R u120 Z2054 120),Z3352⟩,⟨⟨Z598,Z4131,Z598,Z598⟩,Z1421,Z2406,Z3575⟩,⟨Z777,Z1580,(R u120 Z2685 120),Z3786⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3954,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z991 u28 28),(R u37 Z1879 37),(R u57 Z3117 57)⟩,⟨⟨(R u1 Z392 1),Z4043,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1205 u56 56),(R (R u43 (R Z2194 u41 41) 43) u59 59),Z3425⟩,⟨(R Z678 u30 30),(R (R Z1496 u89 89) u125 125),(R Z2482 u128 128),Z3620⟩,⟨Z802,Z1603,Z2762,Z3840⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3975,(R Z188 u84 84),(R Z188 u84 84)⟩,Z1058,(R u37 Z1913 37),Z3226⟩,⟨⟨(R u106 Z481 106),Z4067,(R u106 Z481 106),(R u106 Z481 106)⟩,(R u57 Z1251 57),(R u37 Z2285 37),Z3467⟩,⟨(R u7 Z707 7),Z1539,(R Z2566 u58 58),Z3666⟩,⟨(R (R Z859 u89 89) u113 113),Z1653,(R u120 Z2795 120),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3915,(R u65 Z19 65),(R u65 Z19 65)⟩,Z899,Z1757,(R u120 Z2891 120)⟩,⟨⟨(R u71 Z320 71),Z4002,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1125,(R u101 (R u71 Z1999 71) 101),Z3325⟩,⟨⟨(R Z570 u28 28),Z4109,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1358,(R u106 Z2374 106),Z3536⟩,⟨Z761,Z1562,(R (R Z2646 u113 113) u123 123),Z3760⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3939,(R u65 Z66 65),(R u65 Z66 65)⟩,Z935,Z1842,(R u124 Z3098 124)⟩,⟨⟨Z360,Z4024,Z360,Z360⟩,(R u71 Z1171 71),(R u106 (R u105 Z2144 105) 106),Z3375⟩,⟨⟨Z606,Z4152,Z606,Z606⟩,(R u124 Z1433 124),Z2435,Z3589⟩,⟨Z787,Z1584,(R u37 Z2703 37),Z3792⟩⟩,⟨⟨⟨Z141,(R Z3960 u84 84),Z141,Z141⟩,(R Z996 u28 28),(R u37 (R Z1888 u5 5) 37),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z443,Z4049,Z443,Z443⟩,(R u120 Z1217 120),(R u43 Z2230 43),Z3436⟩,⟨Z683,Z1527,(R Z2487 u128 128),Z3641⟩,⟨Z806,Z1614,Z2773,Z3866⟩⟩,⟨⟨⟨Z258,(R Z3981 u84 84),Z258,Z258⟩,(R Z1072 u69 69),(R u101 Z1933 101),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u106 Z485 106),Z4073,(R u106 Z485 106),(R u106 Z485 106)⟩,(R (R Z1309 u28 28) u30 30),Z2332,Z3488⟩,⟨(R u7 Z720 7),Z1543,(R (R Z2589 u113 113) u122 122),Z3690⟩,⟨Z868,(R Z1657 u128 128),Z2799,Z3896⟩⟩⟩,⟨⟨⟨⟨Z35,Z3919,Z35,Z35⟩,Z910,(R u43 Z1773 43),(R u120 Z2898 120)⟩,⟨⟨(R u71 Z328 71),Z4007,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1137 7),Z2024,Z3333⟩,⟨⟨Z584,Z4119,Z584,Z584⟩,(R (R Z1366 u28 28) u59 59),Z2385,Z3563⟩,⟨Z769,Z1566,Z2657,Z3764⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3943,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z966 u84 84),Z1856,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨⟨(R u71 Z365 71),Z4032,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1182,(R u106 Z2154 106),Z3385⟩,⟨⟨Z628,Z4160,Z628,Z628⟩,Z1447,Z2444,Z3610⟩,⟨Z794,Z1589,(R u37 Z2716 37),Z3821⟩⟩,⟨⟨⟨Z158,Z3964,Z158,Z158⟩,Z1032,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u109 109),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z454,Z4054,Z454,Z454⟩,(R u120 Z1228 120),(R u106 Z2262 106),Z3445⟩,⟨Z696,Z1531,(R u57 Z2499 57),Z3653⟩,⟨Z811,(R (R Z1630 u30 30) u64 64),(R u120 Z2783 120),Z3875⟩⟩,⟨⟨⟨(R Z272 u5 5),(R Z3985 u84 84),(R Z272 u5 5),(R Z272 u5 5)⟩,Z1089,(R u101 Z1938 101),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R u43 Z497 43),Z4079,(R u43 Z497 43),(R u43 Z497 43)⟩,(R (R Z1313 u30 30) u58 58),Z2344,Z3509⟩,⟨Z728,Z1547,Z2594,Z3718⟩,⟨Z876,(R u37 (R u1 Z1678 1) 37),Z2824,(R Z3900 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3927,(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z916 u84 84),(R (R Z1817 u97 97) u107 107),(R u120 Z2908 120)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4015,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1146 7),(R Z2035 u56 56),Z3338⟩,⟨⟨Z594,Z4123,Z594,Z594⟩,(R (R Z1389 u89 89) u123 123),Z2392,Z3569⟩,⟨Z773,Z1572,(R u124 (R u120 Z2678 120) 124),Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3948,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z977,Z1869,(R u57 Z3110 57)⟩,⟨⟨(R u71 Z369 71),Z4036,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1193,(R (R u106 Z2169 106) u122 122),Z3395⟩,⟨Z659,(R Z1472 u30 30),(R Z2459 u64 64),Z3616⟩,⟨Z798,Z1594,(R (R Z2748 u113 113) u125 125),Z3830⟩⟩,⟨⟨⟨Z163,Z3969,Z163,Z163⟩,Z1051,(R u37 Z1908 37),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z477,Z4060,Z477,Z477⟩,(R u57 Z1244 57),Z2267,Z3456⟩,⟨Z702,Z1535,Z2560,Z3660⟩,⟨Z833,Z1635,(R u120 Z2791 120),Z3879⟩⟩,⟨⟨⟨Z290,(R Z3992 u84 84),Z290,Z290⟩,Z1103,Z1957,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u43 Z509 43),Z4091,(R u43 Z509 43),(R u43 Z509 43)⟩,Z1328,(R u106 Z2366 106),Z3515⟩,⟨(R u71 Z740 71),Z1553,(R Z2618 u59 59),Z3724⟩,⟨Z880,(R Z1734 u42 42),(R u120 Z2834 120),Z3904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3909,(R u1 Z7 1),(R u1 Z7 1)⟩,Z887,(R u106 Z1753 106),Z2858⟩,⟨⟨(R u7 Z315 7),Z3999,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1121,(R u37 (R u7 Z1974 7) 37),Z3321⟩,⟨⟨Z546,Z4104,Z546,Z546⟩,(R (R Z1339 u89 89) u122 122),Z2371,Z3530⟩,⟨(R u71 Z749 71),Z1558,(R Z2643 u113 113),Z3756⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3936,(R u65 Z63 65),(R u65 Z63 65)⟩,Z924,Z1833,(R u57 Z2925 57)⟩,⟨⟨(R u7 Z342 7),Z4020,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1165 71),(R u120 Z2056 120),Z3353⟩,⟨⟨Z599,Z4147,Z599,Z599⟩,(R u124 Z1424 124),Z2418,Z3577⟩,⟨Z778,Z1581,(R u124 Z2687 124),Z3787⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3955,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z992 u28 28),(R u37 Z1880 37),(R u57 Z3118 57)⟩,⟨⟨(R u1 Z398 1),Z4044,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1206 u56 56),(R (R u43 Z2195 43) u59 59),Z3432⟩,⟨Z679,(R Z1497 u125 125),(R Z2484 u128 128),Z3632⟩,⟨Z803,Z1604,Z2770,Z3841⟩⟩,⟨⟨⟨(R Z191 u84 84),Z3978,(R Z191 u84 84),(R Z191 u84 84)⟩,Z1060,(R u37 Z1914 37),Z3231⟩,⟨⟨(R u106 Z482 106),Z4068,(R u106 Z482 106),(R u106 Z482 106)⟩,(R u57 Z1253 57),(R u37 Z2291 37),Z3469⟩,⟨(R u7 Z713 7),Z1540,(R Z2567 u58 58),Z3668⟩,⟨Z864,(R Z1654 u128 128),Z2796,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3916,(R u65 Z22 65),(R u65 Z22 65)⟩,Z907,(R u106 Z1758 106),(R u120 Z2892 120)⟩,⟨⟨(R u71 Z321 71),Z4003,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1126,(R u101 (R u71 Z2000 71) 101),Z3327⟩,⟨⟨(R Z571 u28 28),Z4112,(R Z571 u28 28),(R Z571 u28 28)⟩,(R (R Z1363 u28 28) u59 59),Z2375,Z3545⟩,⟨Z764,Z1563,Z2647,Z3761⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3940 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,Z943,Z1843,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨⟨(R u71 Z361 71),Z4027,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u71 Z1172 71),(R u106 (R u105 Z2145 105) 106),Z3380⟩,⟨⟨Z609,Z4153,Z609,Z609⟩,(R u124 Z1436 124),Z2437,Z3591⟩,⟨Z788,Z1585,(R u37 Z2706 37),Z3816⟩⟩,⟨⟨⟨Z155,Z3961,Z155,Z155⟩,Z1023,(R u101 Z1889 101),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z446,Z4050,Z446,Z446⟩,Z1222,(R u43 Z2232 43),Z3437⟩,⟨Z685,Z1528,(R u57 Z2490 57),Z3644⟩,⟨Z807,(R (R Z1627 u28 28) u30 30),(R Z2776 u56 56),Z3868⟩⟩,⟨⟨⟨Z261,(R Z3982 u84 84),Z261,Z261⟩,(R Z1073 u69 69),(R u101 Z1934 101),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u106 Z486 106),Z4074,(R u106 Z486 106),(R u106 Z486 106)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2333,Z3501⟩,⟨(R u7 Z722 7),Z1544,(R (R Z2591 u113 113) u122 122),Z3691⟩,⟨Z869,(R Z1658 u128 128),Z2804,Z3897⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3920,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z912 u84 84),Z1788,(R u120 Z2904 120)⟩,⟨⟨(R u71 Z330 71),Z4010,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1139 7),Z2026,Z3334⟩,⟨⟨Z586,Z4120,Z586,Z586⟩,Z1372,Z2386,Z3564⟩,⟨Z770,Z1568,Z2663,Z3775⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3944,(R u65 Z71 65),(R u65 Z71 65)⟩,Z971,Z1865,(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩,⟨⟨(R u71 Z366 71),Z4033,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1183,(R u106 Z2156 106),Z3386⟩,⟨⟨(R (R (R Z647 u69 69) u73 73) u109 109),Z4161,(R (R (R Z647 u69 69) u73 73) u109 109),(R (R (R Z647 u69 69) u73 73) u109 109)⟩,Z1459,(R Z2456 u64 64),Z3613⟩,⟨Z795,Z1590,(R u101 Z2729 101),Z3823⟩⟩,⟨⟨⟨Z159,Z3965,Z159,Z159⟩,Z1041,Z1905,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z457,Z4055,Z457,Z457⟩,(R Z1229 u84 84),(R u124 (R u106 Z2263 106) 124),Z3446⟩,⟨Z699,Z1532,(R u57 Z2503 57),Z3654⟩,⟨(R u1 Z814 1),(R (R Z1631 u28 28) u64 64),Z2784,Z3876⟩⟩,⟨⟨⟨Z287,(R Z3987 u84 84),Z287,Z287⟩,(R Z1097 u30 30),(R u101 Z1939 101),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z499,Z4081,Z499,Z499⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2345,Z3510⟩,⟨(R u71 Z733 71),Z1549,Z2607,Z3719⟩,⟨Z877,Z1712,(R Z2829 u56 56),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3928,(R u1 Z43 1),(R u1 Z43 1)⟩,Z917,Z1818,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z334,Z4016,Z334,Z334⟩,(R u7 Z1148 7),(R u120 Z2049 120),Z3339⟩,⟨⟨Z595,Z4128,Z595,Z595⟩,(R (R Z1390 u89 89) u123 123),(R u43 Z2394 43),Z3570⟩,⟨Z774,Z1574,(R u120 Z2679 120),Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3949,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z982,Z1870,(R u57 Z3111 57)⟩,⟨⟨(R u71 Z370 71),Z4038,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1194,(R u43 Z2188 43),Z3397⟩,⟨Z663,Z1475,(R Z2460 u64 64),Z3617⟩,⟨Z799,Z1595,Z2753,Z3833⟩⟩,⟨⟨⟨Z164,Z3970,Z164,Z164⟩,Z1053,(R u37 Z1910 37),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z478,Z4063,Z478,Z478⟩,(R u57 Z1245 57),(R u124 Z2268 124),Z3458⟩,⟨Z703,Z1536,(R Z2562 u58 58),Z3661⟩,⟨(R u65 Z840 65),Z1637,(R u120 Z2792 120),Z3880⟩⟩,⟨⟨⟨Z291,(R Z3993 u84 84),Z291,Z291⟩,Z1109,Z1958,Z3317⟩,⟨⟨(R u43 Z512 43),Z4093,(R u43 Z512 43),(R u43 Z512 43)⟩,(R Z1335 u89 89),(R u106 Z2367 106),Z3519⟩,⟨(R u71 Z742 71),Z1554,(R Z2619 u59 59),Z3733⟩,⟨Z881,(R Z1737 u42 42),(R u120 Z2836 120),Z3905⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3910,(R u1 Z17 1),(R u1 Z17 1)⟩,Z895,(R u106 Z1755 106),(R u120 Z2886 120)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4000,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1123,(R u101 (R u71 Z1988 71) 101),Z3322⟩,⟨⟨(R Z567 u28 28),Z4107,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1341,(R u106 Z2372 106),Z3531⟩,⟨(R u71 Z751 71),Z1559,(R (R Z2644 u113 113) u123 123),Z3758⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3937,(R u65 Z64 65),(R u65 Z64 65)⟩,Z926,Z1839,(R u57 Z2927 57)⟩,⟨⟨(R u7 Z343 7),Z4022,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1167 71),(R u120 Z2057 120),Z3372⟩,⟨⟨Z602,Z4148,Z602,Z602⟩,(R u124 Z1427 124),(R (R Z2430 u107 107) u109 109),Z3578⟩,⟨Z780,Z1582,(R u124 (R u120 Z2690 120) 124),Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3958,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z994 u28 28),(R u37 Z1883 37),Z3158⟩,⟨⟨Z440,Z4045,Z440,Z440⟩,Z1210,Z2223,Z3433⟩,⟨Z680,(R (R Z1498 u89 89) u125 125),(R Z2485 u128 128),Z3633⟩,⟨Z804,Z1605,Z2771,Z3854⟩⟩,⟨⟨⟨(R Z192 u84 84),Z3979,(R Z192 u84 84),(R Z192 u84 84)⟩,Z1064,(R u37 Z1915 37),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z483,Z4069,Z483,Z483⟩,(R u57 Z1254 57),(R Z2299 u41 41),Z3477⟩,⟨(R u7 Z714 7),Z1541,Z2579,Z3670⟩,⟨Z865,(R Z1655 u128 128),Z2797,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3917,(R u65 Z26 65),(R u65 Z26 65)⟩,Z908,(R Z1761 u97 97),(R u120 Z2895 120)⟩,⟨⟨(R u71 Z322 71),Z4005,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1128,Z2011,Z3328⟩,⟨⟨(R Z572 u28 28),Z4113,(R Z572 u28 28),(R Z572 u28 28)⟩,(R (R Z1364 u28 28) u59 59),Z2382,Z3546⟩,⟨Z765,Z1564,Z2650,Z3762⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3941,(R u65 Z68 65),(R u65 Z68 65)⟩,Z958,Z1844,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩,⟨⟨(R u71 Z362 71),Z4028,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1174 71),(R u106 (R u105 Z2147 105) 106),Z3382⟩,⟨⟨Z611,Z4156,Z611,Z611⟩,(R u124 Z1439 124),Z2439,Z3593⟩,⟨Z790,Z1586,(R u37 Z2710 37),Z3818⟩⟩,⟨⟨⟨Z156,Z3962,Z156,Z156⟩,Z1025,(R u101 Z1892 101),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z451,Z4051,Z451,Z451⟩,(R u120 Z1223 120),Z2241,Z3439⟩,⟨Z690,Z1529,(R u57 Z2493 57),Z3645⟩,⟨Z809,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u120 Z2780 120),Z3873⟩⟩,⟨⟨⟨Z264,(R Z3983 u84 84),Z264,Z264⟩,(R Z1075 u69 69),(R u101 Z1935 101),(R Z3237 u59 59)⟩,⟨⟨Z493,Z4077,Z493,Z493⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2339,Z3505⟩,⟨(R u7 Z723 7),Z1545,(R (R Z2592 u113 113) u122 122),Z3696⟩,⟨Z873,(R u37 (R u1 Z1666 1) 37),Z2806,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3925,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z913 u84 84),(R (R Z1813 u97 97) u107 107),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R u71 Z331 71),Z4011,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1143 7),Z2029,Z3335⟩,⟨⟨Z588,Z4121,Z588,Z588⟩,Z1373,(R u43 Z2388 43),Z3566⟩,⟨Z771,Z1569,(R u120 Z2674 120),Z3776⟩⟩,⟨⟨⟨Z87,Z3945,Z87,Z87⟩,Z973,Z1866,(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩,⟨⟨(R u71 Z367 71),Z4034,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1184,(R u106 Z2158 106),Z3388⟩,⟨⟨(R (R (R Z651 u69 69) u73 73) u109 109),Z4167,(R (R (R Z651 u69 69) u73 73) u109 109),(R (R (R Z651 u69 69) u73 73) u109 109)⟩,(R Z1469 u30 30),Z2457,Z3614⟩,⟨Z796,Z1591,(R u101 Z2736 101),Z3824⟩⟩,⟨⟨⟨Z160,Z3966,Z160,Z160⟩,(R Z1046 u5 5),(R u37 Z1906 37),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨(R Z462 u42 42),Z4058,(R Z462 u42 42),(R Z462 u42 42)⟩,(R u57 Z1239 57),(R u124 (R u106 Z2265 106) 124),Z3449⟩,⟨Z700,Z1533,Z2541,Z3656⟩,⟨(R u1 Z817 1),(R (R (R Z1632 u28 28) u30 30) u64 64),Z2788,Z3877⟩⟩,⟨⟨⟨Z288,(R Z3988 u84 84),Z288,Z288⟩,(R Z1098 u30 30),(R u101 Z1940 101),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨(R u43 Z500 43),Z4082,(R u43 Z500 43),(R u43 Z500 43)⟩,Z1325,Z2349,Z3512⟩,⟨(R u71 Z736 71),Z1550,(R Z2615 u59 59),Z3721⟩,⟨Z878,Z1724,(R Z2830 u56 56),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3929,(R u1 Z44 1),(R u1 Z44 1)⟩,Z919,Z1822,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R u7 Z338 7),Z4017,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u7 Z1149 7),(R u120 Z2051 120),Z3341⟩,⟨⟨Z596,Z4129,Z596,Z596⟩,(R (R Z1391 u89 89) u123 123),(R u43 Z2395 43),Z3572⟩,⟨Z775,Z1577,(R u124 Z2681 124),Z3783⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3950,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z983,(R u37 Z1873 37),(R u57 Z3112 57)⟩,⟨⟨Z386,Z4039,Z386,Z386⟩,Z1196,(R (R u43 (R Z2191 u41 41) 43) u59 59),Z3412⟩,⟨Z665,Z1487,(R Z2461 u64 64),Z3618⟩,⟨Z800,Z1597,Z2758,Z3835⟩⟩,⟨⟨⟨Z178,Z3973,Z178,Z178⟩,Z1054,(R u37 Z1911 37),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R u106 Z479 106),Z4064,(R u106 Z479 106),(R u106 Z479 106)⟩,(R u57 Z1248 57),(R u124 Z2269 124),Z3463⟩,⟨Z704,Z1537,(R Z2563 u58 58),Z3663⟩,⟨(R u65 Z843 65),Z1643,(R u120 Z2793 120),Z3881⟩⟩,⟨⟨⟨Z293,(R Z3994 u84 84),Z293,Z293⟩,Z1111,(R u37 (R u7 Z1962 7) 37),Z3318⟩,⟨⟨Z514,Z4099,Z514,Z514⟩,(R (R Z1336 u89 89) u122 122),(R u106 Z2368 106),Z3521⟩,⟨(R u71 Z745 71),Z1555,(R Z2620 u59 59),Z3745⟩,⟨Z882,(R u106 Z1749 106),(R u120 Z2837 120),Z3906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3913,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z897,(R u106 Z1756 106),(R u120 Z2889 120)⟩,⟨⟨(R u71 Z319 71),Z4001,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1124,(R u101 (R u71 Z1997 71) 101),Z3324⟩,⟨⟨(R Z569 u28 28),Z4108,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1353,(R u106 Z2373 106),Z3534⟩,⟨Z758,Z1560,(R Z2645 u123 123),Z3759⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3938,(R u65 Z65 65),(R u65 Z65 65)⟩,Z932,Z1840,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨⟨(R u7 Z344 7),Z4023,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1169 71),Z2059,Z3373⟩,⟨⟨Z605,Z4151,Z605,Z605⟩,(R u124 Z1430 124),(R (R Z2434 u107 107) u109 109),Z3579⟩,⟨Z785,Z1583,Z2700,Z3791⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3959,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z995 u28 28),(R u37 Z1885 37),Z3166⟩,⟨⟨Z441,Z4048,Z441,Z441⟩,(R u120 Z1212 120),(R u43 Z2228 43),Z3434⟩,⟨Z682,(R (R Z1499 u89 89) u125 125),(R Z2486 u128 128),Z3635⟩,⟨Z805,Z1606,Z2772,Z3861⟩⟩,⟨⟨⟨Z247,(R Z3980 u84 84),Z247,Z247⟩,Z1067,(R u101 Z1932 101),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u106 Z484 106),Z4072,(R u106 Z484 106),(R u106 Z484 106)⟩,Z1288,Z2329,Z3481⟩,⟨(R u7 Z716 7),Z1542,(R (R Z2588 u113 113) u122 122),Z3689⟩,⟨Z866,(R Z1656 u128 128),Z2798,Z3895⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z3918,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,Z909,Z1765,(R u120 Z2897 120)⟩,⟨⟨(R u71 Z327 71),Z4006,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1135 7),Z2022,Z3331⟩,⟨⟨Z576,Z4118,Z576,Z576⟩,(R (R Z1365 u28 28) u59 59),(R u43 Z2383 43),Z3550⟩,⟨Z768,Z1565,Z2651,Z3763⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3942,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z964 u84 84),Z1855,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩,⟨⟨(R u71 Z364 71),Z4029,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1175 71),(R u106 (R u105 Z2152 105) 106),Z3384⟩,⟨⟨(R Z621 u5 5),Z4157,(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1441 u84 84),Z2442,Z3596⟩,⟨Z791,Z1588,(R u37 Z2712 37),Z3820⟩⟩,⟨⟨⟨Z157,Z3963,Z157,Z157⟩,Z1028,(R u101 Z1896 101),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z452,Z4053,Z452,Z452⟩,(R u120 Z1224 120),(R u124 (R u106 Z2261 106) 124),Z3443⟩,⟨Z693,Z1530,(R u57 Z2497 57),Z3652⟩,⟨Z810,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u120 Z2781 120),Z3874⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z3984 u84 84),(R Z269 u5 5),(R Z269 u5 5)⟩,Z1076,(R u101 Z1937 101),Z3257⟩,⟨⟨Z496,Z4078,Z496,Z496⟩,(R (R Z1312 u28 28) u58 58),Z2343,Z3508⟩,⟨(R u7 Z725 7),Z1546,(R Z2593 u122 122),Z3716⟩,⟨Z875,(R u37 (R u1 Z1672 1) 37),Z2817,(R Z3899 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3926,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z914 u84 84),(R Z1814 u97 97),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R u71 Z332 71),Z4012,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1145 7),(R Z2034 u56 56),Z3337⟩,⟨⟨Z589,Z4122,Z589,Z589⟩,(R Z1388 u89 89),(R u43 Z2389 43),Z3568⟩,⟨Z772,Z1571,(R u124 Z2675 124),Z3778⟩⟩,⟨⟨⟨Z88,Z3946,Z88,Z88⟩,Z976,Z1868,(R u57 Z3106 57)⟩,⟨⟨(R u71 Z368 71),Z4035,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1187,(R u106 Z2161 106),Z3390⟩,⟨Z652,(R Z1470 u30 30),(R Z2458 u64 64),Z3615⟩,⟨Z797,Z1592,(R u101 Z2742 101),Z3825⟩⟩,⟨⟨⟨Z161,Z3968,Z161,Z161⟩,(R Z1049 u5 5),(R u37 Z1907 37),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨(R Z465 u42 42),Z4059,(R Z465 u42 42),(R Z465 u42 42)⟩,(R u57 Z1242 57),(R u124 Z2266 124),Z3452⟩,⟨Z701,Z1534,Z2547,Z3658⟩,⟨(R u1 Z825 1),Z1633,(R u120 Z2790 120),Z3878⟩⟩,⟨⟨⟨Z289,(R Z3989 u84 84),Z289,Z289⟩,(R Z1102 u30 30),(R u101 Z1941 101),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u43 Z503 43),Z4089,(R u43 Z503 43),(R u43 Z503 43)⟩,Z1326,(R Z2351 u42 42),Z3514⟩,⟨(R u71 Z739 71),Z1552,(R Z2616 u59 59),Z3722⟩,⟨Z879,Z1728,(R u120 Z2833 120),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3930,(R u1 Z45 1),(R u1 Z45 1)⟩,Z921,Z1825,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R u7 Z339 7),Z4018,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1151,(R u120 Z2053 120),Z3351⟩,⟨⟨Z597,Z4130,Z597,Z597⟩,(R (R Z1393 u89 89) u123 123),(R u43 Z2401 43),Z3574⟩,⟨Z776,Z1579,(R u124 (R u120 Z2684 120) 124),Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3953,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z989,(R u37 Z1874 37),(R u57 Z3116 57)⟩,⟨⟨(R u1 Z389 1),Z4040,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1199,(R (R u43 (R Z2193 u41 41) 43) u59 59),Z3415⟩,⟨(R Z675 u30 30),(R (R Z1495 u89 89) u125 125),Z2463,Z3619⟩,⟨Z801,Z1598,Z2760,Z3837⟩⟩,⟨⟨⟨Z185,Z3974,Z185,Z185⟩,Z1056,(R u37 Z1912 37),Z3211⟩,⟨⟨Z480,Z4065,Z480,Z480⟩,(R u57 Z1250 57),(R u37 Z2278 37),Z3465⟩,⟨Z705,Z1538,(R Z2565 u58 58),Z3665⟩,⟨(R u65 Z849 65),Z1644,(R u120 Z2794 120),Z3882⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z3997 u84 84),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1117,(R u37 (R u7 Z1971 7) 37),Z3319⟩,⟨⟨(R (R Z541 u73 73) u107 107),Z4101,(R (R Z541 u73 73) u107 107),(R (R Z541 u73 73) u107 107)⟩,(R (R Z1337 u89 89) u122 122),Z2369,Z3524⟩,⟨(R u71 Z746 71),Z1556,(R (R Z2641 u113 113) u123 123),Z3746⟩,⟨Z883,Z1750,(R u120 Z2839 120),Z3907⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
