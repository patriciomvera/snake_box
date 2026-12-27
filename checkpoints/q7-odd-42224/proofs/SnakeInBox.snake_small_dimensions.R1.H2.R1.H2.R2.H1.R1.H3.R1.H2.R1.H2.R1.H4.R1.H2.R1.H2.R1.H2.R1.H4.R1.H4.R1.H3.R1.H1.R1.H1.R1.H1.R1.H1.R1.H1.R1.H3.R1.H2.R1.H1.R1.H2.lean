import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2299438 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105564391079976) (lf 57349) (lf 57349)) (lf 1026915284316078212) (lf 51132995510293) (lf 16980599003)) (node (node (lf 1302663) (lf 123157785346106) (lf 1302663) (lf 1302663)) (lf 62126769446953) (lf 139103322218715) (lf 3457315)) (node (node (lf 118209782145171) (lf 16913186940) (lf 118209782145171) (lf 118209782145171)) (lf 4362592303) (lf 13134568226422340206660) (lf 3539297)) (node (lf 14966579355) (lf 5436383241) (lf 139104127590605) (lf 12885426183))) (node (node (node (lf 1089541) (lf 12886310976) (lf 1089541) (lf 1089541)) (lf 26940786663433) (lf 972895731106496662) (lf 8255168575)) (node (node (lf 10805715081) (lf 16644571200) (lf 10805715081) (lf 10805715081)) (lf 3959840803) (lf 8265136760400524181660) (lf 3506487)) (node (lf 84628054252200188107210772) (lf 864796144299262110) (lf 108203214755541699262988326) (lf 3244399)) (node (lf 87046200935750735069642768) (lf 1794255) (lf 131407344681134) (lf 15436144742))) (node (node (node (lf 1237127) (lf 1597620) (lf 1237127) (lf 1237127)) (lf 102816082665643) (lf 136903762026649) (lf 3195139)) (node (node (lf 46731190542357) (lf 2031683) (lf 46731190542357) (lf 46731190542357)) (lf 93696104703966975552176150) (lf 53332690051105) (lf 3522881)) (node (lf 10404369013426366930962) (lf 140750441922720) (lf 7047274537) (lf 3252619)) (node (lf 8264866511433774596240) (lf 14832738445) (lf 974899) (lf 10201194520))) (node (node (node (lf 95118293082253) (lf 13893025846) (lf 95118293082253) (lf 95118293082253)) (lf 7449468967) (lf 14698569883) (lf 3490067)) (node (node (lf 117110136348821) (lf 2031695) (lf 117110136348821) (lf 117110136348821)) (lf 1126004372998078634) (lf 9445746396616225063072) (lf 3391829)) (node (lf 720662262378037388) (lf 6778691653) (lf 16040943843) (lf 3506559)) (node (lf 11611218083) (lf 7583965201) (lf 974903) (lf 10469531676)))) (node (node (node (node (lf 548899) (lf 13892911144) (lf 548899) (lf 548899)) (lf 30239724216359) (lf 12544200348022960848916) (lf 1135045110511911098)) (node (node (lf 1695919) (lf 16644522042) (lf 1695919) (lf 1695919)) (lf 106114751783085) (lf 139103053766813) (lf 3424553)) (node (node (lf 7896026205551422750854) (lf 16644833376) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 4228341815) (lf 1603340847951945796) (lf 3457381)) (node (lf 1318945) (lf 12101532535097922191368) (lf 1135037413930598572) (lf 1597575))) (node (node (node (lf 13221568645) (lf 14228488276) (lf 13221568645) (lf 13221568645)) (lf 10920940892388331929608) (lf 6510288981) (lf 1720442135784570974)) (node (node (lf 1812111379) (lf 14227767363) (lf 1812111379) (lf 1812111379)) (lf 12148170899) (lf 1826911) (lf 3440955)) (node (lf 88520954929301) (lf 4362592313) (lf 127008828350631) (lf 3408241)) (node (lf 123705863954585) (lf 1925339) (lf 62129856913457) (lf 2031751))) (node (node (node (lf 22541666164741) (lf 1753268) (lf 22541666164741) (lf 22541666164741)) (lf 1053944579064422562) (lf 6376104027) (lf 3350935)) (node (node (lf 117108257235091) (lf 14227767375) (lf 117108257235091) (lf 117108257235091)) (lf 104465887019158) (lf 12986944728738600517712) (lf 3342663)) (node (lf 120409073885339) (lf 1597507) (lf 7584161833) (lf 3375485)) (node (lf 8265006124671490523280) (lf 647239) (lf 811091) (lf 123155503644696))) (node (node (node (lf 918820095555379332) (lf 125356540198966) (lf 918820095555379332) (lf 918820095555379332)) (lf 11745452199) (lf 68725987057755) (lf 3375385)) (node (node (lf 7822230220957683957892) (lf 14363033684) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 9224227823600260169882) (lf 6778806307) (lf 3539285)) (node (lf 990879889489035404) (lf 55531042021381) (lf 9224444023324234498218) (lf 10469212167)) (node (lf 15369347235) (lf 5704933395) (lf 17181909224) (lf 116558702215196)))) (node (node (node (node (lf 1335429) (lf 125355600674856) (lf 1335429) (lf 1335429)) (lf 100616656707747) (lf 990910679573217428) (lf 141304224768221)) (node (node (lf 3288473609) (lf 12885549120) (lf 3288473609) (lf 3288473609)) (lf 106114751733905) (lf 139103322218701) (lf 3195179)) (node (node (lf 18143619768329) (lf 16644866148) (lf 18143619768329) (lf 18143619768329)) (lf 4228309023) (lf 130307766132933) (lf 3408231)) (node (lf 35736342732825) (lf 745551) (lf 7584211051) (lf 14228185172))) (node (node (node (lf 13221666949) (lf 15436447846) (lf 13221666949) (lf 13221666949)) (lf 15637749927) (lf 123709622509781) (lf 1720439936224313406)) (node (node (lf 14161191059) (lf 15033172035) (lf 14161191059) (lf 14161191059)) (lf 12550824099) (lf 12913153249393756454942) (lf 3277117)) (node (lf 972865490711134356) (lf 35738356162593) (lf 1071984270166769830) (lf 3506545)) (node (lf 123705863938201) (lf 6241787981) (lf 13577312605488510992464) (lf 92369177608216))) (node (node (node (lf 1677860873) (lf 1474672) (lf 1677860873) (lf 1677860873)) (lf 130303739125901) (lf 104576584825608357357961242) (lf 3244301)) (node (node (lf 86321931657349) (lf 15033172047) (lf 86321931657349) (lf 86321931657349)) (lf 35737953558569) (lf 12986944727638820388896) (lf 3457353)) (node (lf 981886983952621714) (lf 811075) (lf 136904835899561) (lf 3473789)) (node (lf 6644097059) (lf 1695943) (lf 2056419) (lf 16644243480))) (node (node (node (lf 647185) (lf 138550679928886) (lf 647185) (lf 647185)) (lf 16040452263) (lf 53332555767837) (lf 3490073)) (node (node (lf 10256524826167014998022) (lf 14227996756) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 8389140509) (lf 15504023779) (lf 3277151)) (node (lf 4228112407) (lf 1026932878448541828) (lf 68726792478821) (lf 1409031)) (node (lf 15369347241) (lf 14698602707) (lf 2056315) (lf 126454307012636)))) (node (node (node (node (lf 1335443) (lf 138549740404776) (lf 1335443) (lf 1335443)) (lf 127005875364007) (lf 119311441649815) (lf 140754468946140)) (node (node (lf 5436219409) (lf 123158187999296) (lf 5436219409) (lf 5436219409)) (lf 1466419) (lf 121510330736797) (lf 3359031)) (node (node (lf 31337759285257) (lf 138553901154406) (lf 31337759285257) (lf 31337759285257)) (lf 106115691372719) (lf 1892455) (lf 3539303)) (node (lf 35736342700049) (lf 1695949) (lf 7449960551) (lf 15033491552))) (node (node (node (lf 188423) (lf 12215287862) (lf 188423) (lf 188423)) (lf 58827831861283) (lf 123709622509721) (lf 141304224555201)) (node (node (lf 7748434236364146507923) (lf 15435874371) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 30239992635415) (lf 1008928926440472734) (lf 3408193)) (node (lf 50029725442067) (lf 141300197744817) (lf 7047274597) (lf 3424627)) (node (lf 106113677861009) (lf 14832738501) (lf 13577312604388730732592) (lf 102264782405656))) (node (node (node (lf 92918464454789) (lf 105565330604086) (lf 92918464454789) (lf 92918464454789)) (lf 1062946280693907596) (lf 14832853147) (lf 3260687)) (node (node (lf 117108257235077) (lf 15435874383) (lf 117108257235077) (lf 117108257235077)) (lf 1531963) (lf 141302345474209) (lf 3244363)) (node (lf 6241361941) (lf 1859779) (lf 109412288176133265261609002) (lf 3383707)) (node (lf 1400995) (lf 6510223437) (lf 1859763) (lf 12080873500))) (node (node (node (lf 1187975) (lf 12482895930) (lf 1187975) (lf 1187975)) (lf 35737416622121) (lf 68725718556749) (lf 3277083)) (node (node (lf 118207768879251) (lf 15302574180) (lf 118207768879251) (lf 118207768879251)) (lf 1564735) (lf 15504007331) (lf 3440993)) (node (lf 12819112095) (lf 963883583311200390) (lf 68726792429645) (lf 12214255623)) (node (lf 12148121733) (lf 1744981) (lf 1007707) (lf 11544100904))))) (node (node (node (node (node (lf 155655) (lf 11274838056) (lf 155655) (lf 155655)) (lf 1368103) (lf 12544200349672429731908) (lf 16980598971)) (node (node (lf 1433735) (lf 125356808634426) (lf 1433735) (lf 1433735)) (lf 62125695639569) (lf 123709890977949) (lf 3227943)) (node (node (lf 118209782210711) (lf 125359358771296) (lf 118209782210711) (lf 118209782210711)) (lf 4362592287) (lf 1603340847951945826) (lf 3375461)) (node (lf 12819095703) (lf 5973254153) (lf 139104127590573) (lf 12886007872))) (node (node (node (lf 4630585349) (lf 1409091) (lf 4630585349) (lf 4630585349)) (lf 57727649128487) (lf 999917878962077846) (lf 7986864191)) (node (node (lf 11879587985) (lf 138551351017536) (lf 11879587985) (lf 11879587985)) (lf 12282405043) (lf 9298167940976811344028) (lf 3522871)) (node (lf 84628054252196339615170568) (lf 864796144030826654) (lf 108203214782563847118569510) (lf 3285391)) (node (lf 106113677910173) (lf 1925327) (lf 131407076245678) (lf 917511))) (node (node (node (lf 1368199) (lf 1474639) (lf 1368199) (lf 1368199)) (lf 102815948431523) (lf 136904298930329) (lf 3227907)) (node (node (lf 46730922074117) (lf 2031811) (lf 46730922074117) (lf 46730922074117)) (lf 93696104730989123407757334) (lf 53332690018337) (lf 3547567)) (node (lf 102815008792731) (lf 1153027620231053472) (lf 7584161893) (lf 3449251)) (node (lf 8265006124671624773784) (lf 15906480269) (lf 1007715) (lf 13892780056))) (node (node (node (lf 112711552868493) (lf 116560447045686) (lf 112711552868493) (lf 112711552868493)) (lf 11879702695) (lf 9224371956933029675162) (lf 3211543)) (node (node (lf 117110136283269) (lf 2031823) (lf 117110136283269) (lf 117110136283269)) (lf 1126004372998078618) (lf 1859683) (lf 3424597)) (node (lf 990879889489084564) (lf 5704818693) (lf 16846282987) (lf 3539327)) (node (lf 12148088995) (lf 62128917192721) (lf 7986798647) (lf 13087506460)))) (node (node (node (node (lf 9518817198302440767492) (lf 116559507521576) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628540153895) (lf 12544200349672429617172) (lf 2072701)) (node (node (lf 927837191354318982) (lf 138550948364346) (lf 927837191354318982) (lf 927837191354318982)) (lf 106114751783081) (lf 123709890928845) (lf 3457321)) (node (node (lf 1253401) (lf 138553498501216) (lf 1253401) (lf 1253401)) (lf 4228341807) (lf 130307766132963) (lf 3506533)) (node (lf 35736342749209) (lf 12101532535098593296392) (lf 1067481769849749676) (lf 1105999))) (node (node (node (lf 1155205) (lf 1753260) (lf 1155205) (lf 1155205)) (lf 10920940896786378440712) (lf 53332287332377) (lf 1720442135784570942)) (node (node (lf 82814444134824463330082835) (lf 14228676692) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12550856883) (lf 6510338139) (lf 3522875)) (node (lf 119307280507029) (lf 4362592305) (lf 1071984270166999238) (lf 3441009)) (node (lf 123708011454623) (lf 1053962173398220994) (lf 62129856716849) (lf 16912449543))) (node (node (node (lf 1677795333) (lf 15033860192) (lf 1677795333) (lf 1677795333)) (lf 11879686315) (lf 6241869851) (lf 3482023)) (node (node (lf 99516339626131) (lf 14228774996) (lf 99516339626131) (lf 99516339626131)) (lf 100617260679318) (lf 12986944728738600517664) (lf 3375433)) (node (lf 102815008776339) (lf 565315) (lf 136904835916005) (lf 3391869)) (node (lf 1335331) (lf 778319) (lf 811059) (lf 125354526933016))) (node (node (node (lf 918828891648401540) (lf 126456051843126) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819226795) (lf 68725718605909) (lf 3408153)) (node (node (lf 1237015) (lf 123159530176596) (lf 1237015) (lf 1237015)) (lf 4362559517) (lf 7181492323) (lf 3359067)) (node (lf 1302559) (lf 125908377247941) (lf 1941613) (lf 10470088732)) (node (lf 15369412771) (lf 14430150867) (lf 17181909208) (lf 14362574876)))) (node (node (node (node (lf 1597573) (lf 126455112319016) (lf 1597573) (lf 1597573)) (lf 100617059377319) (lf 972894631594852500) (lf 141304224653533)) (node (node (lf 5435957257) (lf 13893107776) (lf 5435957257) (lf 5435957257)) (lf 797232803100295312) (lf 123709890863261) (lf 3309867)) (node (node (lf 48930482233367) (lf 138553766936676) (lf 48930482233367) (lf 48930482233367)) (lf 106115691405495) (lf 15906709733) (lf 3424615)) (node (lf 53328528777241) (lf 876623) (lf 7584211047) (lf 1753095))) (node (node (node (lf 1613957) (lf 1409136) (lf 1613957) (lf 1613957)) (lf 128104447402121) (lf 136903762043093) (lf 14093861976347205419070)) (node (node (lf 10403111059) (lf 15033983072) (lf 10403111059) (lf 10403111059)) (lf 12550824083) (lf 123710025195735) (lf 3326269)) (node (lf 972861642219094152) (lf 4362543153) (lf 1071983720075411622) (lf 3539313)) (node (lf 106113677893777) (lf 7315529805) (lf 13577312605488510992432) (lf 11543969816))) (node (node (node (lf 2751602697) (lf 2031796) (lf 2751602697) (lf 2751602697)) (lf 11879686285) (lf 14967087323) (lf 3162383)) (node (node (lf 99516339658901) (lf 15034081376) (lf 99516339658901) (lf 99516339658901)) (lf 35737953558553) (lf 141302345490593) (lf 3490121)) (node (lf 1286173) (lf 1614019) (lf 128108541542568) (lf 3506557)) (node (lf 6644129827) (lf 1827023) (lf 2056403) (lf 138548666662936))) (node (node (node (lf 647199) (lf 105565599039546) (lf 647199) (lf 647199)) (lf 16040583343) (lf 68725987057741) (lf 3522841)) (node (node (lf 10256632915856606773254) (lf 16644735060) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 173727132631068) (lf 15772459235) (lf 3318163)) (node (lf 86441664369572614550798358) (lf 1026937276495052932) (lf 68727060930661) (lf 1409159)) (node (lf 12148088965) (lf 14430134419) (lf 1024123) (lf 10469900316)))) (node (node (node (node (lf 1597587) (lf 1474732) (lf 1597587) (lf 1597587)) (lf 6715398561535624495238) (lf 118211661586583) (lf 139105000063196)) (node (node (lf 82209907429036952849055752) (lf 125357211287616) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3959873587) (lf 139103053717661) (lf 3408183)) (node (node (lf 31338296188937) (lf 2031728) (lf 31338296188937) (lf 31338296188937)) (lf 106115691372703) (lf 61029808365639) (lf 3359083)) (node (lf 53328528744465) (lf 1679555) (lf 7449927727) (lf 15301640199))) (node (node (node (lf 319495) (lf 12483723322) (lf 319495) (lf 319495)) (lf 1342104577880973346) (lf 136903762043033) (lf 141303956119745)) (node (node (lf 1220629) (lf 15436636262) (lf 1220629) (lf 1220629)) (lf 93694038668630720082395158) (lf 1843297) (lf 3440961)) (node (lf 50031738724379) (lf 141300197744801) (lf 57731273498665) (lf 3473779)) (node (lf 123705863905425) (lf 15906480325) (lf 1007735) (lf 105563317338136))) (node (node (node (lf 92919001325701) (lf 12214362166) (lf 92919001325701) (lf 92919001325701)) (lf 3288719399) (lf 14967070931) (lf 3293455)) (node (node (lf 117110136316053) (lf 15436734566) (lf 117110136316053) (lf 117110136316053)) (lf 94905178124557991190806554) (lf 141302345441441) (lf 3260747)) (node (lf 88521223397517) (lf 1613893) (lf 16040960235) (lf 3408255)) (node (lf 1466531) (lf 62128917192781) (lf 1728691) (lf 100066027552796))) (node (node (node (lf 1302673) (lf 13893058618) (lf 1302673) (lf 1302673)) (lf 62125695688745) (lf 68725718556701) (lf 3326235)) (node (node (lf 100615985504407) (lf 15436791910) (lf 100615985504407) (lf 100615985504407)) (lf 35738356244535) (lf 15772442787) (lf 3473761)) (node (lf 14966595743) (lf 1035941177349128326) (lf 139104127639781) (lf 12214919222)) (node (lf 15369412781) (lf 51132995625029) (lf 1007675) (lf 12080971816))))) (node (node (node (node (node (lf 286727) (lf 13087604776) (lf 286727) (lf 286727)) (lf 30239321546787) (lf 12544200349672429731860) (lf 16846250171)) (node (node (lf 1433759) (lf 126456320278586) (lf 1433759) (lf 1433759)) (lf 62126769446929) (lf 139103053766869) (lf 3375401)) (node (node (lf 6715326495144419672198) (lf 126458870415456) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 34638576148527) (lf 1603338648727339076) (lf 3391845)) (node (lf 14966579351) (lf 5973352457) (lf 130307497500845) (lf 1597447))) (node (node (node (lf 10000343173) (lf 1597612) (lf 10000343173) (lf 10000343173)) (lf 10920724719606218145800) (lf 999917328870719638) (lf 7986733119)) (node (node (lf 14027202705) (lf 1597519) (lf 14027202705) (lf 14027202705)) (lf 12550840499) (lf 9298167940976811278492) (lf 3359035)) (node (lf 84628054252200188107210760) (lf 860289795624386718) (lf 128108608643239) (lf 3309935)) (node (lf 123705863954589) (lf 1794243) (lf 62129856946257) (lf 1106032))) (node (node (node (lf 1630343) (lf 1695924) (lf 1630343) (lf 1630343)) (lf 129205167038635) (lf 1117015867454570708) (lf 3252619)) (node (node (lf 86321931657363) (lf 16912449603) (lf 86321931657363) (lf 86321931657363)) (lf 93696104730988573316399126) (lf 53332689952801) (lf 3211591)) (node (lf 102814874558611) (lf 1153027620231053472) (lf 62129454227497) (lf 3187075)) (node (lf 8265006124671624773776) (lf 8707854109071898083468) (lf 1007699) (lf 116558433779736))) (node (node (node (lf 95118293049477) (lf 14362787894) (lf 95118293049477) (lf 95118293049477)) (lf 12819243183) (lf 1810525) (lf 3227927)) (node (node (lf 6641530511650192507012) (lf 16912449615) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1126004372998013082) (lf 6913040483) (lf 3473749)) (node (lf 990879889489084556) (lf 6778560517) (lf 15772442795) (lf 10200743943)) (node (lf 15369314467) (lf 1728595) (lf 141303956185305) (lf 10469629980)))) (node (node (node (node (lf 1106053) (lf 14362673192) (lf 1106053) (lf 1106053)) (lf 56628540203047) (lf 121510599237781) (lf 1711436586065690716)) (node (node (lf 1187857) (lf 12885450816) (lf 1187857) (lf 1187857)) (lf 106114751766697) (lf 139103322218709) (lf 3506473)) (node (node (lf 18143619768341) (lf 126459138850916) (lf 18143619768341) (lf 18143619768341)) (lf 4228341791) (lf 128108474425541) (lf 3539301)) (node (lf 53328528793625) (lf 12101532535098593280008) (lf 1135037413527748780) (lf 1695879))) (node (node (node (lf 13221601413) (lf 15033794656) (lf 13221601413) (lf 13221601413)) (lf 89464347826477860678582280) (lf 5973385241) (lf 1720442135784439870)) (node (node (lf 10134659219) (lf 1753155) (lf 10134659219) (lf 10134659219)) (lf 12282388643) (lf 6510338079) (lf 3195197)) (node (lf 720660063086346376) (lf 4362592289) (lf 1071984270166999206) (lf 3457393)) (node (lf 88521223381137) (lf 1679437) (lf 62129722499121) (lf 16912539772))) (node (node (node (lf 2751537157) (lf 15302295652) (lf 2751537157) (lf 2751537157)) (lf 11611234445) (lf 6376087635) (lf 3514795)) (node (node (lf 117108525670547) (lf 1753167) (lf 117108525670547) (lf 117108525670547)) (lf 104465886920854) (lf 12986944728738600452128) (lf 3408201)) (node (lf 120409073868947) (lf 581699) (lf 128108608659625) (lf 3416479)) (node (lf 2886000675) (lf 909391) (lf 679987) (lf 126454038577176))) (node (node (node (lf 139271) (lf 12214730806) (lf 139271) (lf 139271)) (lf 16040452267) (lf 53332555767885) (lf 3424537)) (node (node (lf 30238247673875) (lf 125358553464916) (lf 30238247673875) (lf 30238247673875)) (lf 8389140539) (lf 6913024035) (lf 3490139)) (node (lf 4228128799) (lf 125908377182341) (lf 62129722712165) (lf 11274616839)) (node (lf 12148121769) (lf 14698586323) (lf 16712007896) (lf 123155772080156)))) (node (node (node (node (lf 1204359) (lf 11275206696) (lf 1204359) (lf 1204359)) (lf 127005875314855) (lf 990909030104334484) (lf 1153060609606910172)) (node (node (lf 3288604689) (lf 116561118134336) (lf 3288604689) (lf 3288604689)) (lf 864788446912544912) (lf 139103322218653) (lf 3178801)) (node (node (lf 18143619751945) (lf 15435956326) (lf 18143619751945) (lf 18143619751945)) (lf 106115691405487) (lf 15638241477) (lf 3457383)) (node (lf 35736342732817) (lf 876611) (lf 62129856897071) (lf 1753223))) (node (node (node (lf 1105927) (lf 2031788) (lf 1105927) (lf 1105927)) (lf 1044931881915957384) (lf 119311441764505) (lf 141304224751841)) (node (node (lf 14161207443) (lf 15301640259) (lf 14161207443) (lf 14161207443)) (lf 12148162708) (lf 123710025162911) (lf 3350935)) (node (lf 972865490711134344) (lf 35737953509409) (lf 1908841) (lf 3359091)) (node (lf 123705863938193) (lf 7315497029) (lf 13577312605488510795824) (lf 12080840728))) (node (node (node (lf 2751668233) (lf 16912908412) (lf 2751668233) (lf 2751668233)) (lf 15906250925) (lf 14832853203) (lf 3211535)) (node (node (lf 117108525703317) (lf 15301640271) (lf 117108525703317) (lf 117108525703317)) (lf 31339772715033) (lf 141302345474265) (lf 3539273)) (node (lf 2214830101) (lf 1630403) (lf 136355080077480) (lf 3539325)) (node (lf 10699552943005631823907) (lf 1958095) (lf 2056371) (lf 92369446043676))) (node (node (node (lf 647215) (lf 12482797626) (lf 647215) (lf 647215)) (lf 8781505959783715651750) (lf 53332555702301) (lf 3195163)) (node (node (lf 87421443301523) (lf 138552693194836) (lf 87421443301523) (lf 87421443301523)) (lf 173731159162908) (lf 15369789603) (lf 3375457)) (node (lf 10805829787) (lf 1630279) (lf 62129722662989) (lf 1474567)) (node (lf 15369412777) (lf 14698569875) (lf 8389615707) (lf 16644276252)))) (node (node (node (node (lf 1597603) (lf 12215222326) (lf 1597603) (lf 1597603)) (lf 8486285992611741450374) (lf 999917878962176198) (lf 140754468831452)) (node (node (lf 9731940489) (lf 126456722931776) (lf 9731940489) (lf 9731940489)) (lf 3691405347) (lf 139103053652125) (lf 3424567)) (node (node (lf 48930482233353) (lf 16912449648) (lf 48930482233353) (lf 48930482233353)) (lf 105015911309487) (lf 108203214782563847118798918) (lf 3391851)) (node (lf 53330676293657) (lf 1794253) (lf 110620845065368920025317422) (lf 15301927012))) (node (node (node (lf 581639) (lf 12886376512) (lf 581639) (lf 581639)) (lf 1342130966160039970) (lf 136904298930389) (lf 141304157438144)) (node (node (lf 46730922074131) (lf 917571) (lf 46730922074131) (lf 46730922074131)) (lf 93696104730989123407855654) (lf 53332690051161) (lf 3473729)) (node (lf 10404224882845128286226) (lf 106115624206496) (lf 7584161895) (lf 3506547)) (node (lf 123708011454617) (lf 13758931085) (lf 974947) (lf 10201096216))) (node (node (node (lf 756683911430455428) (lf 13087719478) (lf 756683911430455428) (lf 756683911430455428)) (lf 7449485359) (lf 16846151899) (lf 3326223)) (node (node (lf 99516339626117) (lf 917583) (lf 99516339626117) (lf 99516339626117)) (lf 138001528610971) (lf 9445746397716005191840) (lf 3342667)) (node (lf 121506840682651) (lf 5704884293) (lf 15906726115) (lf 3441023)) (node (lf 1859747) (lf 7584096337) (lf 137454121795762) (lf 102265050841116))) (node (node (node (lf 1433745) (lf 116560715481146) (lf 1433745) (lf 1433745)) (lf 62126769446959) (lf 105180088500219139439820828) (lf 3440927)) (node (node (lf 118208171548823) (lf 1753200) (lf 118208171548823) (lf 118208171548823)) (lf 4362592315) (lf 8634112179769926238370) (lf 3490145)) (node (lf 10671579287) (lf 5436399685) (lf 130307900350637) (lf 12482723847)) (node (lf 15369347205) (lf 51132995624981) (lf 8255135803) (lf 100066832859176))))) (node (node (node (node (node (lf 548883) (lf 11274936360) (lf 548883) (lf 548883)) (lf 56627600613411) (lf 12544182333624451366932) (lf 16846119099)) (node (node (lf 1695903) (lf 12483166266) (lf 1695903) (lf 1695903)) (lf 11216124826914795094032) (lf 121510733455517) (lf 3408169)) (node (node (lf 7895918115861830975622) (lf 15033303136) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 34638576148511) (lf 1603340847750594628) (lf 3424613)) (node (lf 14966841503) (lf 12101532535098593296452) (lf 139104127393965) (lf 1105987))) (node (node (node (lf 1122437) (lf 1695916) (lf 1122437) (lf 1122437)) (lf 10920940896786848227366) (lf 1777753) (lf 7449862207)) (node (node (lf 1204243) (lf 1695939) (lf 1204243) (lf 1204243)) (lf 12148170915) (lf 9298167940976408625308) (lf 3391803)) (node (lf 84628054252200188107194376) (lf 1581121) (lf 128108608413863) (lf 3375473)) (node (lf 106113677910169) (lf 1925315) (lf 62129856946225) (lf 2031623))) (node (node (node (lf 1122313) (lf 14228553812) (lf 1122313) (lf 1122313)) (lf 1053937981860438178) (lf 1008925627905638552) (lf 3285391)) (node (node (lf 99516071190675) (lf 16913031292) (lf 99516071190675) (lf 99516071190675)) (lf 104465887019174) (lf 53332555735073) (lf 3227975)) (node (lf 120407060603027) (lf 140750441808032) (lf 7047258153) (lf 3219847)) (node (lf 8265006124671624741008) (lf 663631) (lf 1007667) (lf 14362542104))) (node (node (node (lf 112711552966797) (lf 123157516910646) (lf 112711552966797) (lf 112711552966797)) (lf 16040468655) (lf 53332555817045) (lf 3326231)) (node (node (lf 7822122132367603810436) (lf 16913129596) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1126002723126591642) (lf 7181475939) (lf 3490133)) (node (lf 990878240020267148) (lf 55531042086981) (lf 16846250155) (lf 10201653272)) (node (lf 12148121763) (lf 6107603027) (lf 140754200363224) (lf 13892812828)))) (node (node (node (node (lf 1204357) (lf 123156577386536) (lf 1204357) (lf 1204357)) (lf 88858040197222780681601030) (lf 990910679573217476) (lf 141304224768237)) (node (node (lf 2214731785) (lf 13087801408) (lf 2214731785) (lf 2214731785)) (lf 106114751766673) (lf 123709890928797) (lf 3522857)) (node (node (lf 13745439023113) (lf 15301738596) (lf 13745439023113) (lf 13745439023113)) (lf 4228309039) (lf 15638241507) (lf 3359079)) (node (lf 53330676293663) (lf 647245) (lf 1957999) (lf 14227767303))) (node (node (node (lf 1220741) (lf 15302230116) (lf 1220741) (lf 1220741)) (lf 10920940896786848227336) (lf 6510288921) (lf 1720442135247568958)) (node (node (lf 10403094675) (lf 1753283) (lf 10403094675) (lf 10403094675)) (lf 12282388627) (lf 6376087583) (lf 3244349)) (node (lf 7969714099905612644488) (lf 35738356228145) (lf 1044962122311188646) (lf 3482023)) (node (lf 106113677893785) (lf 5436448837) (lf 62129454063665) (lf 85772107743256))) (node (node (node (lf 22541666230281) (lf 15436513382) (lf 22541666230281) (lf 22541666230281)) (lf 15906218155) (lf 6376087579) (lf 3547567)) (node (node (lf 117110136283283) (lf 1753295) (lf 117110136283283) (lf 117110136283283)) (lf 855784546461073558) (lf 12986944728738332016672) (lf 3424585)) (node (lf 981871590655615122) (lf 680003) (lf 136904835915945) (lf 3441021)) (node (lf 3422871587) (lf 1712335) (lf 13651140118577370775602) (lf 10201464856))) (node (node (node (lf 253969) (lf 16644489270) (lf 253969) (lf 253969)) (lf 12819226791) (lf 68725987057749) (lf 3473689)) (node (node (lf 30238650343447) (lf 126458065109076) (lf 30238650343447) (lf 30238650343447)) (lf 8389091357) (lf 7181459491) (lf 3277149)) (node (lf 6375612447) (lf 954875284410613892) (lf 68727060930667) (lf 11275395112)) (node (lf 11611218053) (lf 14295916691) (lf 140754200363224) (lf 125354795368476)))) (node (node (node (node (lf 1335431) (lf 16644374568) (lf 1335431) (lf 1335431)) (lf 127005875298467) (lf 990910679573102740) (lf 140754468946156)) (node (node (lf 5436088337) (lf 14362869824) (lf 5436088337) (lf 5436088337)) (lf 864788446912512144) (lf 139103053717709) (lf 3309873)) (node (node (lf 31338296188949) (lf 16644882534) (lf 31338296188949) (lf 31338296188949)) (lf 106115691405471) (lf 1062977070778040516) (lf 3506535)) (node (lf 53330676293661) (lf 12175328519692063703106) (lf 7584210991) (lf 15033171975))) (node (node (node (lf 73735) (lf 16912842876) (lf 73735) (lf 73735)) (lf 1400875) (lf 136904298930391) (lf 141304224751809)) (node (node (lf 12013756563) (lf 15302418532) (lf 12013756563) (lf 12013756563)) (lf 1499191) (lf 1008928926708908190) (lf 3375425)) (node (lf 972865490711117960) (lf 11806208975238511067168) (lf 62129454243941) (lf 3391859)) (node (lf 123708011454621) (lf 15906513101) (lf 13577312605488242360368) (lf 100065759117336))) (node (node (node (lf 84122371432581) (lf 102266795671606) (lf 84122371432581) (lf 84122371432581)) (lf 15906218125) (lf 16846135515) (lf 3244303)) (node (node (lf 99516071190661) (lf 15302516836) (lf 99516071190661) (lf 99516071190661)) (lf 35737953443865) (lf 123709890961569) (lf 3195211)) (node (lf 51129237020685) (lf 1728707) (lf 7449960491) (lf 3359103)) (node (lf 1368227) (lf 1712209) (lf 1859795) (lf 11544002588))) (node (node (node (lf 9961593105864873607174) (lf 13087752250) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1450033) (lf 68725987057693) (lf 3244315)) (node (node (lf 100615582834835) (lf 15034138720) (lf 100615582834835) (lf 100615582834835)) (lf 173731159212060) (lf 15772475619) (lf 3408225)) (node (lf 10805829783) (lf 12027736546106338197510) (lf 68727060930637) (lf 1474695)) (node (lf 15369314437) (lf 8043744303020015894674) (lf 1007723) (lf 138548935098396)))) (node (node (node (node (lf 873787397950718084) (lf 12483657786) (lf 873787397950718084) (lf 873787397950718084)) (lf 1384489) (lf 999917878962176150) (lf 8255299679)) (node (node (lf 10805715085) (lf 12885819456) (lf 10805715085) (lf 10805715085)) (lf 3691405331) (lf 9298167940976811344076) (lf 3473719)) (node (node (lf 84628054144109948558278664) (lf 16913465468) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 105015911309471) (lf 108203214782563847118798886) (lf 3211631)) (node (lf 53330676293649) (lf 1925325) (lf 131407344877774) (lf 15435874311))) (node (node (node (lf 1122439) (lf 1474627) (lf 1122439) (lf 1122439)) (lf 1342130966965370923) (lf 123709622493337) (lf 141303889002688)) (node (node (lf 15944596496389) (lf 1597552) (lf 15944596496389) (lf 15944596496389)) (lf 93696104730989123407855638) (lf 53332690051153) (lf 3506497)) (node (lf 10404368998033204142098) (lf 140750441922736) (lf 62129454243881) (lf 3539315)) (node (lf 123708011454609) (lf 15906611405) (lf 974931) (lf 13087473688))) (node (node (node (lf 1207006483456303108) (lf 12214460470) (lf 1207006483456303108) (lf 1207006483456303108)) (lf 7449468971) (lf 14967070875) (lf 3490065)) (node (node (lf 117108525670533) (lf 1695856) (lf 117108525670533) (lf 117108525670533)) (lf 855786745484361882) (lf 9445746397716005126304) (lf 3375445)) (node (lf 121506572230805) (lf 6778626117) (lf 15906726059) (lf 3473791)) (node (lf 11476983971) (lf 6510223377) (lf 974951) (lf 105563585773596))) (node (node (node (lf 1695889) (lf 14362820666) (lf 1695889) (lf 1695889)) (lf 35737416572945) (lf 123709890978005) (lf 3178785)) (node (node (lf 118209782161559) (lf 2031830) (lf 118209782161559) (lf 118209782161559)) (lf 4362592311) (lf 1876069) (lf 3514795)) (node (lf 12819095707) (lf 5973352519) (lf 139104127639725) (lf 12483354682)) (node (lf 15369412741) (lf 46734814781461) (lf 16980599019) (lf 102265856147496))))))
set_option maxRecDepth 524288 in
private def p2299438 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb22106c5e3041929261f68a4893870aac4e149cb8536272a107c03b041d16761e6859c89630f2c2584377807a0dda079c03901e503c601c80f086df0d4c1b7405d807e0172083c041020d04260208108820b0104082421d8086087210dc043043512de1e984b687ef0d5c1fb437186a60dc21b9c35306e5167e1ea859e8b430f542d045a387aa168a27ec35909f912e61e984b886f30d541bc437b86aa0dea4eac3d313a9255e02089569507164c272851e95031094467464183e2220a172c2e500ed002e320800a94ff0d841c44a7d8b6216e42c8828312fd1aae36186aa8d4b1d6435249a9814626a239ac7590e6929ee12182e08daf18141704397872e167436b87470e3d29e63148a778952107253ac103059129ce1df83c104b129c607f842294bb21ec52e474585561c8e302824505c11c163a687050a1119fe1b083ff87fe100a329c0770ca61d1433f465980fa01ec19242e58e46196216fc2e50baa0b7a537c45708b20b8a1ffc5c907fe1412536c0f9083d29ae1ea83d10a6129a618d83190115299e02180450a6129962e2840294c716fc2024a6187ba16e2253c4f10a55128e253839d0945297e075841e94bb1dfc0454a5b81d612a420f4a59828a058a52bc74f0c1929562f9862c94a713e42ee4a518842108c1f884b6949f0a3419f4a4d886e107a034c3c100d11b7636e83969497139429d89e31422140a524c48508c5291e1ef838a934f0b2c164826f134d29162eb853294871be42684a4189d613b44934a3f88de101251ec5c5080928ee07780ed0c89283e1b08a0e947317342024a378c7628d621b85ea9467085c4be4a31851e0a2404541b5836a01da384c7090a0128be0c984d093671834384c9b30e1127ee2178a1c8ce710bc4fd466d8e8619b2327c64f0ce5195632a8076945b139428e4a2b81b60ad2345c0e10569192e325868a945318dc2f44a2783ae25f2498c5d5003202b449882cb04de0b22344c7430d11289606089fa8ce325cc268464d840619c4116864d0d1924b61178337125a1a22511c5d5056928861ee819d071a0cdc50fc92d0d9d28761ee84d09437040416546d98db20e5a50cc96f13fd285e0ce8a1585020b5c02a822f024e284e345872f0cdd28464d08686941f13942804a0d8ba6282e07f842094130d842a18508940f10ac0ce812093e302cc4f84a05887617b2501c47113fd280628285c9080d27fe2148361081527f621d85ea93f7064c4fb49f9885a27de02a812693eb110c2f549f38c6e1872377c0ff0591084610882c68db71bbc323c3970c8e1b6a182c209060a0af24f8c17d02a127be37f867093db24b433641bb85460b2a0d4c1a9037527ae2a483dd071527a607f82ca93cf178c10582bc868b01f414783250689279601c803b0581278e29d820b044d2786155831305c5277e22c814e93bb028c04549db89660fc420e45638ac617724ecc0d90825248e14283e30b7109b62ad85a104e609b417041c98bc20bfc2c9853f1245070e0e1807b0391275e048808f066d27560c0845f096d274e1c48093070d18c627285df0a3d18be31885bb0c5d27462e085c70c59273e1388267046927363a786e38e861b8a4e5c5e106120afa4e4c9c30116050c18f82e2938709044e149c78b2616c24e2c6d7072d270e18e82e093830a8c15a49bf84860b9a4dec0d50ccf126c1f584108c93199c1cb86490db926b618a89ac93730b8c17381791371260e23784d08e1f260c38749bb86260b224dcc26b011526de2c9851e936b0eec1dc861485d3181c17449b38e5e1d424d8c211055a0b2a4d7c1bd088604d24d6c317011526ae384872f0dc926a613289a782f2022a4d2c28b0115268e39489a18e9a1c1233ac7470ce925be26886e192de1b824cfc2a9133b031c15a499b8b06185a348c7470d2126662ea861a932f07c440d499583da20ba455c8ab003d264e3c888cb01151c1e3a1870690ef21dc3bf801e932320f442a863710a5263e2a585e6931b18a44c5c7570de9262615482b4930f24cc3424985886617aa4c1c7590e4d2606184862c8d331a643ac866892ff01dc1cb86550e8e1b5a4bec2c70596060c083497b86b6104a4bcc48f082125de24d861892eb152c2f449738d7e1bf637f86fc8a2b179428a841292e311042f6474b8e9625be3a686f692db0fac210496b927a1ca24b4c62912cf1d5c39349658552033c15a47138e861c4a351c64f0d45258e23881970995258629a85ec8eaf1d643ab495f85ae0cda4aec7130e861d724adc2a30591256630185dc92af05f4059810492ab164c2d94953895218a24a8c75d0d3b1d0c34e494f85460854163852f0a6213dc13985a0929b10cc2f6494b87da17724a4c56b0c2d251e1f5841c837706ec04547358e6a173a4a2c5e30a3e172c16049438d92197603b86490cb925060d581bf011524fe05d82b48dcf1934373424984b20764124493d8e9a1d2a49dc4410bd524e638189378eb21c3a49ac6b712671d6434c4931803e0874497c0ad059524b63a186ba8c8b002c03b86410e8e1952321c00b0c8a190a495c72f0e111b0632786c092531d34370492780160e5c32187410db11a560a482e6836b194c3a28694834b06d40d2808a924b220c43e836108050e9e1d3801e9247082c168851f0b960af2106c20d0b2a147a23ac3db08ea1342490c2d30f69) (q (ReplayFast.packedGroup 6 0x248c550c3db12fd2a7e211841f008a0fc41f9801d06ad2a5e47e890f08460dd402a8a7f8a8e29fa540c6350f32212c47b841f07e6079c1ab44df91d623c4474819d05020cdc35b86bb00aa10bc3ab86cf0c5a27ac254837508450f3e46186190c3a17442e985f10bfe18042b585870b060f3c0438a970bd50f3e17d83d3079e0f4446f84df0502234c0ce83370d6e24cc4e580eb15012a5e2f082fb0036007400f872d0502151454b83550bc20a6c4e589e7057a03ac39c8737040610dc2128533096e02142d04a978d3e24cc34e87150d6e1d742dc83370c5a0f5c0ce84a909be1d3203fc06b118601fc3ee887b10fa1ee40c880c11542021c31a8881110e11c421582ff05020cdc35b86b90d761afc49989290cda1bf451c8a6280ff2abc03f863505f6230c54f82eb0fda1fcc529c19d076f0a04564407f80d601fc55080878c3218742ff86010b0e004a03fc2eb0fcd01ae03588bf10360374015c02b02d101ae54b83b7073201fc04383a1108a01ac0b48165019605421dbc81f0f660edc4618a52959706745604ac78036007438d4a5385f620a44158437105a067455e86bb0d7e19b436786fd158220ca1dbc7b30ee6230c1db8635103e0bec5298abd108e212c42886bb0d7e06745634ac9866e1aec35f8ac78cda2b1636786fd15812b0e2eb841c958310ac02a854907ba27e455fc38d08021342529c2fb157a1adc4998a5310512af6416883315770674140833694a7272c075882b14a6174c20f89d51576058a529c61b0ad6294c55e857b106620bc02a854905022824508822e94a7107c21089d506f6058c0658355054e294a55ec3f107e60d5c00e83c302d22aee05d882d0f0e20ca1dbc81b11860adc30c85d30be217fc55d887f076e2af44ab818502c6032c0824abb85fe178415b8abb0d3a1d7431684a910562af630e841f083a255c1bd8165131e0f0c2c54abb939603ac1db882a95731d5c31543b78c3a108420f837b131e162c1db83c309c227540b24a97856e2a5a4e2c19308e210ac4e28a24956f186430e85ff0c02161c5464ab193ce261c1134aa58612178414d82d513962a2415e4aa191862ad45588aa1154a1fdc175888a954b2a943ee80c1155218d44408787110d2a9617d8aa50c6a0bac3ec87ed0fe6079c0ce82810e5e0cdc15486bb056a19b405d89f8954b0bac5524ab591122ace17587f495631ee4557c2eb0f5d2ab630c861d0bfe18042c38aab803a006c3a14aa98c3218742ff86010b0e2a9e00e801b10ed2a9630c861d0bfe18042c38aa3803a006c3974a638182049c0908049009e2a8c23884d108160f1c1a58a8914c60af2551c8b111a22a244574aa190fa2a7e17587e8953b0dd454dc055085e27aa54cc6190c3a17fc30085870f1b00743c64a97906a20dc45f88bb10412a5621b87c6951308245444a9390e622ec4454a9192162a3e21b8900951b007400d8740951718dc31a88989513081451d4a878ad61872524c3630815285e06086370c6a226444f8471032619cc4e2c3dd128719b452149318b721a2439548c78792250c1bb48b39166108a461c2d105a61ec245fc7d705d6207a45dc63706820d1c1328325116f01ec14948b381d6272a457c5e1057922ae40388030c8904260be80b30211229e2e98410914b22c446887970c89223e13e856f12fd21761a486f30c89210612186d700391c8e159872300352096303846289e713cc2ee480585660ac41d247e38292181c4f0414b85120a3c3f140f585660fbc07a814b01711f8e4d6808b02860b7a0a6c4590c0e05343dfc2b105cd1e462e98412829b181c1d2814d05660b9a0a6c14d07491e3600d876a8f13006c39e4787885e285a3c2c0151261007e3d2801e8e9b1e643a647478f5a1d1a3a1c7670e851d063d487408e7f1dec39f473d8f061cf239dc7770e751dae3c888aa8e731e5439c47378f421cda397c76b0e5d1cb63ce872c8e3b1dbc38e471b8ee61c6a3acc60114910eae3c683aa8de71e2c37946b5806a1ad21aac04506a90d263c3834886f30f441bc437b87a20dea37fc78d0dfd0dde1e4834d06ed0eae3c483aa803b00741d5401380260eaa00dc01b0755007e45f801e8e9b22cc00f4747918e007a3a1c7bf003d1d06461801e8e7f217400f473d911e007a39dc841003d1ce6457801e8e6f22ec00f472f8fc6007a396c8b7003d1c76402801e8e37209400f46ff914e007a379c8a5003d1ad63c2801e874b0e9400f435586aa007a1a4c349003d0d5e1ab801e87370e6c00f435386a6007a1acc359003d1ace35a86b28cf71ad433d40778de601da341c7410d0519963a086648d8f1d0436346c38e8e2712005c74700151ab63a386ac8d1f1b0c347467d8e8619f2367c7430d9d19863a686608cbf1d3432f46a78e9a1a9a32dc6ff0cb502ae37f80aa81371bfc04d46d38dfe1b4a0eac72f03a91c56397872c8ddb1cbc38a46d18e5e1b422acc7590ab111463ac84508b9f1cec2e746eb8e7a173a340c73f0b9d19f639c85ce8cc31cdc2e745598e36156232fc71d0ab1114637584508cb71bb422841d58d0207520b9c67d02e502ae33080aa8137197c04d40778cb601da32bc65700ed285e2a48a169263006c4984a3b807228ea50ac54914290d1603d834493930aac4e44397879a0e5a520c351148128962148a2484db0f541364a858556) (ReplayFast.packedGroup 6 0x75c10e4ac587ba16dc399872b0e62193c5624a8b90e622040ce82a305ae0a04565833705f2256c16382b50202085c017887689bf18dc035847509be2164545899095bf040c56ec4b708392b0656085b695b71bf43984ad5854607ac0ff873d02022b5256cc0cb0e792b2621580c108e21012545ca8b08560154545863707ba15241518ac911360d841c686cd1252268415a8ad781762802564c63703f6208226fc47509be2b2256ac2c905962b4e137821c95a3006400880e6959f17ec0e54acb8d7e1bf435d86cf0cda0b5c56544df85ae0a0402a8549045e192c35e82fd05ae18d455e833705d6067442587ed0546137c06e82b495930b5c140863510ce067417e8ac8959b14ac29782710b412b1e1b08504950f119c23686dc88eb1ed423a8a870f8d289e017851304020064513495593421ca44aa4a87950e1f3a55dc3df07b22aca543c5eb086e1f242f4853507ba2aec54387cb0a261872560c7310dfa1342543ca870b72268c5044abb8502191c3d944758f6e11d43dc4aa78b221b0a54bc4f10da21c542dc85b70ad6163c28b852b06b60dd41c344758c6e1eec054c2a30151072e2ef85930c5502a63d982eb03ce07e415a87af01961d0a035c06b039623d43e9888b123e02a423a4a8f8d9e1caa459c54706c2280223ac85500561e04485847512391e0654785ea88eb222c21583090bf6178442a829b05aa239446287ab106e11d44f389cb057a2464076820512ea17a4489853500aa22cc1ee838d0d961b34368875712521e0431684c113fd2a4e06087f68153247c4c88a93005702ec06087f7005602a2549c8a30c76242c21583090bf6178448e829b05aa239446287ab106e11d44e582bd01da081402a88b30a920f741c686cb0d9a1b443ab89290f0218b4260840a88eb0a6c16a83090bf62a0421585e10d4224cc34e89ef08ea1d74557862d095a2a5a0e5c06b056e072c43988890c6e0edc54942f780262a9a0e5c06b03960bdc55b4a8d80262a32349c8e30d252ade47188350d27021c55b423d80ee0b943498679047a04fc16d42f791e60bdc3e84ab3895612b44bf4aaf809e066c0934a6380aa1524117447588e2064c16a8a810856178433486df0dea298c23a84cb09a21a74255875d0c56164425683e312fd0bde450891b0c72242416a89c505ed2916522842485ef20d442989570fe9072e03582f703952ab64148a999196021c54c4a63885612ec16a819314c52aa60098ac6953f186430088d7010e007400d872c911b0fa420242f785ee223415b88ba942f007400d80130e75223617b88208f1318dc410478187ba10ac37d866f0ebe13444fc862b08ce11b40618591124d0bde18482f68d5f20f44c8884513e61864043857f0b0e180400e801b0e750bde323863705ee2252323c61d0c8e09541a346478c32180430e85870afe224c043801d0f110bde14d82d50c6e227c2fd8a81151610ac4488781153e191c50b82f68c8f0a6c16a85fb150217842158891111a1e0435786b10d8e191c4f389cb057a0ddc07682050c860124061812700fe27aa323c6a10d3a1bf43ae862d0c5612b4255859105ca191c1f1846d09a12a7e0c9818d03362a5e17b86ad0ca92a062f082090b2e0af44a8862a83970adc3dd863711761f0c0e5406b80d620d4035891f10a627964448ab312af079c2f382b502d2175412b861a8bcf03740658740879f10dc2f343b790f60eda035c06b111621541e78836924701541408549144122ce1b0872583f6244a12fc5fb0c560b6c12f855700ee1c942ce43cf879e0bac3fb43cf879e02a4227c0cb05f7079c3a340a982c60ad405b82a70e8d01fe368866e80d7230c035807f015221ec43e87b905f60ede0438aa885f718d44408887033a0bfc1db40a981521ed417d83cf80ca03740b442fb83ce088c3a141cb810e2ab2054c2fb11860f3c31a80a9004201940b480bb01ba20fc4218847109621440ce842b05020cdc35b86bb126619b4552804f024d02a631a82fb0152179426f819d0de20a0419b86b71266137c0ce82fb0de20a0419b844f0536279c2f085fb057a080c0e546f190a2079c111801e83971adc35d86bf0eae19b436786fd0c56163c5608851122a079c296801f0bb2072a26fc84b03ce088c3a6444f908e079c3b582238552072e06582b4815318d40548223119e0f4c1e888b281530bec34d869f0d4224cc34e86a70c9627bc35b875d09be0bec14d8153056e17842fd862b0c5a0f34254844f033a10ac25684ab066e09fc13c828110a223f43d1807705ca1a4c33c80a905b6155c11e81cb003e032c1f981630963255c20f40a9827e02a40768120889f0f342fd82fb0f2e241c14085970b220cdc0c5819900ee0b9434986f109620a6c22782db047a081402a822489bf23ac55d88f084470bec14d89e70c6a17842fd89cb057a279407580ef0412137c4918a81033a10ac19b827f0502088c11088c711ba22f454480c3024e0d8c33786d107112a0614d82fb0bc20af410489cb01de27942fd89e7116223444838281066e015421685490332043455282e5118e0d8c37883890d961b343ab89290c5a102c22484b092471adc35d86bd0d7e1d5c33686cf0e2a1bf4315862d09522a040ce84ab1246186c2e9841f158223f2491c42b079a15ac2bf85870b062a5c1408591153e22b447c85450b72))) (q (ReplayFast.packedGroup 6 0x13225d3c1fb03fe07ac5ce4ba5856a0aa415381fb03fe1c6a5d1c905174328dc47d450f8546152c4e081ff0a1e039c3c285dc973f20ac51b882c973b1f5c111871a97031fc406e8b8097371f6c06e873e970710ac2378b830c192e661e383c9166a2a3c1c54b978da21b925cac2d505ae21625c9c2a9054e1d025c8c42b07c6066c4c14b8f885a0f740c98982971b10ac2b9854500aa0d845c54b0b87ba1524306874f0ea21d4c36787150dfa27ac2dc85b1099209ec141859316152e26237860d0e9e1b8c3838b88971711bc1ee860d071a1b3c3a74ad985460ad401781e715b12e2615182b50176140c2e48a3e970f29a41a04b2985460ad40fc81e716512e1614d830913ce2544567413b827611425c1c74f0dc6102a5c0c7f101961cda5bfc06102d12df606e80cb0ed52dee2738500860b0a6c1824307853603bc1834b798db213a43214b778ed21f844bf4b1f8d862d1c58f897e96eb2684494836914012dce154874296e30f9c2014b6f8f4622f44bf4b6d831a03bc09246db867a29d4518447d8db611f239ac7ed019603743a641d38e6a074c16d4b6b88f215dc3064b69938207fc0fd81eb0e36032c3eb4b67878e0f2c2644b6585521cfa5b1c34f0696100a5b0c3c7079a16c25afc4e90a052c9e5128b2712fd1e6e46a88b50f3625fa5aec051024d2d6e15e8a89057d2d66024822e860f0c1c15f43c395fa0f0c2ba86c296af16cc2c785688f1b232c3c64aab8c0217fc3e1801315552d4e5a9890e96ab161c5a84b538b022d4646f801d0026006c00f4b4f8406147a5a6c5ff0c02285a5a5c57f142d2d26140882082e72d1c51d8655095a06340b94b4786220c3c32a4b458196037443b4b438bf218b25a0c04f0332049a555c7c30bfe18045554aa78b722a9c1f18654967f032c06e8742967b20b40fd890296772c8414d885a9673119c2654b37807200dc0924b35878e0f342db43b187620ebc2054b338b06243a598c35706b21772597c3c70796133a596c3db08da1322595c9e704bd2ca6065801e964f0d3c1a584068137066c04d445187ce119c2558450964b05b40b7862c96470f341e5862896430d3c1a887348137013c14183e301350c362fd84ad06192a9e2dc85b307b62a9a185c5fb06162c7e2cb862a87872bf428483670d8500ae01588190786205a581c80916052c5e51a880c87871ffc58b88090c3a18642ff86010ff2021c2c383c2962f18dc40087fb05d62c5a58ec5ff0c352c6e2c7852c9633272c34c8a06962f1f54582c7f903ce2c1415481f90e392c1615a81f916092c5615182eb056a2c4e3fc87d5005e032c588c1e70e392c2e25688c6960f15d436c4b0581961c72581c0130787007400d871c80d70bf4567402b80d60f0c48f891d10e2222c42a8b0b11ea2c1c3e9802b04ee0d1a015c02b0bd6109c2f48535160a244c4ba8b0312321fdc2c98a911583064c23883dd15812c3e56d85b6960b2a44213853516092c1e15187d3160e0a0441b88a3005618ec15a890b03f607e40f3842b12261d1c06587f7032611c4586c3dd14312c1e5838b0b91462c2615182eb056a20dc3fb844f83f2113a583c7d3005618ec485842b160e244c58187f7032611c42a483dd09a21bec38a85b70b2624642a58a96960f1f4c31d890b08561514582c05506c20f741c686cd125226845454957856a075c017895696070a8c15a81ff03d6255e0658746878701ac1e1895710a52c062c985df0c512bfe26785ab0c5d2bf62b684e70a052bee1f3846708092be62db84c50c5d2bde2c8856d0b650c36186862c93cb160c41a4957956e21bc3e888f313ca22844ab883495eb1bf434649578c72242421582a3056a00bc48d87a911c6079c4ab81fb0e821fd448880ad032611c42a28af50bfe1804307878505960b245468219067229a4031c06304912bd615182b5005e079c3a080af016207ec488890911c6186c2b5857f0b0e2a3423184a909961bdc2ee89a109c6140a4f2c9e510692bce042807b052d2bc64b385b295df09cc2d04aad8bfe15ec30d43c387862ab23c6c0130f192ab63e2887d155a18dc31a889511d623c416b819d05fa0a0456fc3370d761a245314aa3868e0d0418d8a30953f226421b8896951710b44594a2780262a8a512c039006e048a378cadf0841191e35b87570c5d137e18083030cad0f0e03584df0c8e0f0c4284475818211c45458a24878711d41e146af93421b3223ac47510da1abc1518a27056a00bc17586f110652a2e335892913fd1abe2f584371516221a323c4df00d62a7c32386af1035191e54f83c395de191c1e149f18d1e08ba1e1c5e90546187430c82b50bfe1804289802f0b1608041e1801903ae039c16589f102c92bbe42c86471175289e2f482a30efe0edc30e8a2705692a7e54f847495db16042bd8a1695d715d42dc4a17908a285a54fc61d0bd2144c29a8a9e95d30b1c165818315cf02b40834a9f8c3217fc30e856b05ae0a0402a822f0d0e2684504882f0b0e2a7a572c19d03221fb255ec861003a004c00d873e94a70b5c52944df80d611d431b863509be221c436889f15170bf4483819d10a20a8c16b82b5017600bc4fc89ef0d7e0bac55e86f18de21fca26fc06b08ea137c42b883b151621fa571c92908152a2e31b88730c6a22040ce82d705022a2c442853f15c3164c5624acb84de) (q (ReplayFast.packedGroup 6 0x25fa605c6c112be0cdc3dc8189032e04c43ee80d31075302644083dd05fe17842db862f0c561c9c3998729095221fc2e385c512661b0449482bf066e03ac260841f07d62492106c887110a164c285887305fe2efc2f68c0711021dfc1bd83dd10fe30241068c0b17ca1ee4254819d0c5e262c2674c098b26178438c87130d461d740e5862f0b8e12a415f80eb0845083643e83dd1812164c17f85e10a6a1df443a8879041a147c10587ff0aa2220c1b08c0f039618bc2e385c50bee12a421180eb057e1a6c34f893312521b4435b8925071a11b44eb8ab2981f1d6c4d0850498130bfc2e184e50396220c3b1875f0aa21a8c37681c90ffd301e5df8881084e21fc6048c07085e10a43dc887d18172efc1f5896d17ca03f425b848518161042604cbbf084e17b4440854b085e10a43dc887d07d6302c20980331811303627b85dc9817036c41d4c098826104424b837081b30364209802902652f3e3dc8bcf10f9301e3bf837a980b109c21784290f7221f407f8bcf0a4e0b32550c3e315410bde17b88869803172428345cd8b9a16fc5ad4bef80660dba5f6c7050f710bde17b88bb91761ffa5f5cbef10f92e1e2a785e892e725cc19b4b4587ba15242db4adb87ba2faa17bc2f710fa2fb440f42f7968a15ac285887305022efc44083dd0a922b6c21485b90fba1ca417b89291342220c5d78465076f0edc40f4b4587f2142c4398b4510ae0b441408bbf11021df443a88790c3a185c5c384650be218043ee84a105fe17840cb83ad066e1adc35f87570dfa18ac31685910b2e2acc1f18beb885213425a2cb450a6a17a25a2cb4517d52ff64948404968b142c43982d7177e22045a2856b17fa2e1c43e89c50fb92d165a28beb8e1e1ee25a2c50b10e62efc44082d7033a0a041ee842f00aa16e4399864f0d1e2ecc41d495f833a257a387c5eb0e0b10ec43f450b8a1621fa287c9c70e1e1472285c6370a1627f43dc450b8c6e1c142f58985084e142c2b5850f1177207c0f6883a8a1f21f4287888306c228a429a8637177e22043ff82d500aa215c45d861d08ca27fc37286d11801143e0858a290c6e143a285c6370e0a261443e810b1452142c5f588830a1f15443ff82d510ae20ec5a2850f0ba6185a5f5c6370bd6109c514853517d5142e31b87050bd6261443e8427145214d4285888317d730142a78887110a2fac3838a0e980b0d845148535177e22043ff80550a121c2c3698c01871a0f74443450b8aa22fcc28587ff0c020fc416a85dd10ae0a8c41d4beb8e562efc44083dd145214d44e34705945214d431b8bbf11021c143ff85510a9e220c4438885130a0f74272887d06c22c343ee8b870ad62ede28087070e56271a5c3c87b0c3a185c244849d18012866060819308e228624d2c291170e29a40d189a5067d0a460d98291068d24be4e08231125e2fe245dc0bb138220ea382c6370e0a215c2f5843310fa22ec3ee883b176e207a17bc2f70c3218743008bf285ef21ec244849d17e60bdc2ff8616968b2fac0f58b4491772efc45d88808e0b18dc5df8881056e20ec4c2887d0e0a1f7445dc9c5110d1c16602821f145214d431b8c07076e22ec30e81890ad6144c4fc88830cd60d843824c07945218dc5df888110f61194244849d05ee17fc30b856b0a262f8c4414c0581760ad415482a710ee07e440f45a78b4e140a601c2c10d32048a5dfc635177d30062ff82f697ff033c071887695b711c41ee8429032e2b6a5f6cbfd076e15fc5f64bfd8c2e18742ff8bec879f18d41e74a7987d629e25f6c87b090a2fb249ac935066d2f7629f82810b262f72570c53f05020b5c0ce8ae097d70ad415482a717d52fee24686350c312fe60f981e310ed2b6e2688adb0b71248e217892297ef1b4437d4bf585ae0a045314bf390f615ec2c082f697e313c42974bef886621fa5f6c49705ed2fae0ff887697d30bb441d4bb985da2ee25f3c7150d792c26584885495b32b644104be58866251a5f1c3610a8e27fc4d5850897af09a45eb4a7b856229ea5f0c2b3028a0b8a5ebc1df048d28560c181048f031e0440c883703da21523c0c91d17ae1e0431d8a1511452f7e01780e697bb177c10582ff066e147c37686bc942b0644060842d142926ee15589ba8f031e045eb4bd9926e26da586c471032610ac0608b0c97af242c23881930856030448e8bd910e22f745eb881897bb24745edc2d513892f66485891d08e2064c21580c117ba20645ed8bd914392f7648e842b17af15445eb4bdb88e2064c06082d710aa228c151891d085601541ee84d10dea1c0437b87570c9e24a408f89ff01d6244c164854b05f20c4c48c8acf11152f66380864f13f12f5e586891297ab05dc0824bd3881e2f4620888a780620dc23c8c7910772229a05fc049017e049a5e7c0ff12d92f3615682af06a52f2e14e829f00152f262f9846f16152e361ee842d00aa15cc5c683610b861404357838c978f18a45e2c9670b612f0e31d88810be62e344418bc1903e07ec41d4bbf946a21fa5dec66d0df12eee38a85b897730bc441d881f0fba07e40f38877168a26225dbc2a3056a079c5a24bb585460ad40f38b7c97670a8c09280eb0596080c1124bb18852102c57d835d12fd09c6297852b04e2086a5d7c3610a8e14042e48402975b0b5c060819113f12eae13d830b1753259c2db498d931a) (ReplayFast.packedGroup 6 0xfac07f8aa10bda107c4ce80d9063612dc2a5839d08a60dc42074ae1808e222c5dc88730c7610bc4404abf8952251a550c427110221ec3bf80ff0dc217b4602837a933b10ec43d877f146e0dec37048bb94620cfa356c3dd099d1886210841d030a02b4082450b8c5e259c5a242f78b562a842fb862a808f011c285887305ee215c16888ba85ef2efc285887305ee011c31086ad10fe1dfc1bd85e510f61b8407f81010f720b5c3ff8bf910751b86211842114a2176c0c38a748d5b20ec2f680470a1621cc34187ff05ae2fb2341c1ed103d188602382f70a1621cc31085e50d062fb441d887b05ae0b4c3ff894f10ad1a0e3bf8379083210ec3dc82d705a61ffc42b883b042a06ea320c4f1073e15ec318cbef0a2d1886023850b10e617b42a787ff05ae0b443dc883b10ae0a8c2da881e8c27036c4e045b583f2079c4ce88768b531bd438087570d8218bc2d48336808f011c44385430a922dea106c33717ce16d205bc4190a5d011e17b820d0bca301c5df850b10e6221c44080b7008e06745f645cf8602165c13e8ba90c5d13ae3708402808f0f7402341cf8bee3042023c4cf0dea1c0437c89330eae1a3c36780470b1e164c44284eb0406073c3ff8281044d13ae3bf852d0a6213c41ba888306f20e1c219836110f9073e101821510ae178417f89d10579011e26786fb0e2a1be436786f50eae24dc31785b705fe09dc14088570ffe207c2758047071a073c5f544eb846a080c10a81f1110a18c444141cf8b6e0a043ff83610c8102de17b820d0bca301c5df850b10e6221c440877d10ea21e4254887f087610cc3dc887d033a0f743568abf039e0d6c1b0888309d6221427885170ad62fcc309860f0b620fc423186210bba015405b81db0ffe07dc43b44eb86c2220c5df8881110e142c4398ae1041f1ffc0f8881e839f21e443a877d177e220417b8887180e083443f843310fa142c439843b0f7206742f286ad157e0f7425584ad160e2b843ff81cf12561c542db827d103e19540f883c31105073e3ff85df07ba06743be887510f21af437d875f165a134432b865508da1a0c3618bb70bee13ac17c82ff10ae073c28f89370e4e304a0e7c66f0406083c16681cf01d6173c1fe8120982716c42b68640979f0e1c28e89370d952c1e43c88750efa2afc1ee84ad160e1af437d84d108da2cb44638ab3070e1b3c39585b70b620a042b68b7b8ffe1906320881e965b0c0413e8336960f1b4438a83870b6e09f44634abf87ba12b42c985970b22231c559846d06ba1344510cbf7070d1ab61ee819d050a014431085b70b26189c442833714421af41b08a9711051886399872b0e62193c36786fd157e049a198c6c70ada2c1a106c50b10e61ab45df8881110e301c2f68535066222142a588830a9e1ffc10688570c420a041ee82f9165a133c380868f14c6089c3dc8203059a03fc43f4b2d8a1621cc19686ac924b011c09a462185020c04181877d10ea21e43108627168a1c9c39987290e561a3c4d086cf124a2c3e029822e924b0f7432a8c0b0d22139c2b6855904772d7c11d43318a1621cc356830105f2083442b8bbf0bda14d46038887110221ec3bf877d10ea21e428c85930bbe0dec19884a910fe2f94211841d10fa03fc08185db0f720b1c57082030ffe1544109888301162d0c2728361011a2acc28f856d0e2226845bd43318efe14641bd85df0b260f7418083030a6a1df443a8879066218a42fb85f9124a25fc5a188830aa21ffc1408b450e621bf443f84cf165a06745e74925833e0a1458784ce86631d843af86fd0e2a133c19885b68d5b2efc28588730bda14d4603888711021dfc3be887510f21ab43ff854f0aa222141bd88830b2613941ee887f124a0a1413e8b43176e1d843af86fd0e2a16c42b68c0f15660d6c1b084c910fa1194604c3eb081d2ede2c981cb0c5e17dc5594b4387ba13942ba835f176d24961ee85930b6e1c9c39987290eae1b0449481cb0c5e0cdc2e284a909822f9449246ad841a215c5df850b10e617b444388810efe0a0435688830a9622141bd859310fe2d1439387330eae1b04317895f095229c43dc46ad8a1621cc4438281041a215c5df85ed0a6a301c440860b0efa21d443c8b431812164c2cb859107ba1ab419b86bb0d7a1afc36787150dfa16e426884cf0aea11242568c13181530462fc897e8d5b21e42858873177e22040c78887180e17b410688570c162d0c60485970efa067c32a86ad032e0bd2605cab3118e0d7c1c34c09850214d4440862f095221fc1ee8b450e661cac36086cf12be0cdc3dc818901fe108c09a8375008e0e2a5a1c2810ec61d7c3608715066e063c0cb819f168a1df443c8c08841b2efc28588730bda14d460388871102182c3be887905fe083428c854b0a9e1ffc1ee828116861d8c3af86c10e2a0cdc2db818f032e067c604c5970caa1ab417a4b43850222041ee888305fe17843be887510f230242cb859118161a7c49987150d6e16e419b8575031e067c5598b4312fd302e2c8828107ba0bfc2f0877d10ea21e4608862d095a12ac60a86c11816257c19b80eb0f72065c15f87dd053220ec60bc0d3056930561ee85e10daa1ccc2dc8575163e304e36c80530d8e0ddc4f54c118b22165c14082ff0bc21df443a88790b8e187c2fc82bf01d6302c3808733099e16e40c7819f0aea)))) (q (q (ReplayFast.packedGroup 6 0x153c19c821504e62e5c2978419808a0de219cc2150a9e2e0c5338378816b0abc1638273059602d45cb85630b41016610a8059052b0abc50d40598a9e17b45e18b87042a016411a89cf042a2e5c297841905960b3415682ab06720d5455081ef00f60a525e1c2150a9e2e0c29684190bb20b2a5bcc3550a5d2c1e1b085430b6e1ca4500c9291342280202cc54f0bda085402c841905960ab4535c02706a9016601f82150a9e29ac5c1852f0ba2176427c82cb058e2cc40c1827300b2022a513c2a505c51f9e3f38a2689d713ac2644a798a9e17b251cc3eb086212345e949dd91c615ec2c08a8c911f05d44ee488b80aa10bc0934889947a1832441c4070b92140243fc3dd09911ffe2738b7882b303fc21a896c82ab05540ac84d0836706cc3ff4875808e22223ffc1a301151f764f3820b0b96147a341c933125228e415f40479076011c34187fe8eff0fac21984108efb15bc559470f8a6e1372357c63b036e0d1a28dc4330a3519161428577111d146e2f6854f06f62f02276c19b050604942dc87150cdd042610482050c8902761ad838d0d5e1422023c87f160e21cc084804711161df451b888109da015404e843310fa11bc44385f317de2c2a04ec109013a221443f8055160e21cc51b888109da011c445877d125e17b44418535110e2e342b985f310fa2c2c1f5846508ee10443ee80e1107513b62178108813b221c04e885702120b54105854100aa13b4342822a89db13b404e8857041615042f18bd889db2f0c04e885702120b54105854110fe015428c877f06f6178c2e585c30a362ff4276822d0d0a24cc3ab8bfe89db027442b81090a321dfc1bd82d5041621fc2e585c31786146c5fe8c05125213b42e485e3050609ec60382c10d3a1d743878a7910f91c3e04e88570b96082c08482d50bc60b0434e875d09da170c02a877d10ea21e42168c030e1e2d1c0e54c078212027442b887510f203ac51d896d10fa10b40618363080d301610585e305aa1a6c3ad8bff858203ac4a9842297fb027442b810905aa082c2a0887f00aa10cc21b887d11022ff4343822a97fb011c445846f0b8624f45f7860c9787027442b820b0a82178c5fe8bc30a452ff604e885702120b54105854100aa1c64347822a8b9b0b542e64bf3833a10ac23784ca97db2f2c32a498b8c5a262c2654bc187d610cc5f2896d0c4206142088af188a612da547c0e112f1281631e85e8903f2bc4315470f817a030c00547058b722a3c1c644e197960b0226ec1cb0b262bc21ebc7570395083e2a78a0482131ee410781090ffd06f628086af070d0426382883b008e222c5dc8873037a042440f88868213011c44585f3021218320dec7510e2a2fca084c04711162ee4439809d10ae17842f984650212220431d81bd09c217bc26e83d70a6a2fb42548bc7110d0426232804711162ee4439809d08de11dc387887d0fba036c5e081af0212058a5fcc5510bd92fce2f585ed17e6153c4424bf38c76221c44083dd0a7a207c4e34bed8a9e22145e1c593110d2f060d780d5026128ce4948402841f1ee4107888110fe10ec023888b0bda1c3c51988830a6a027442b804711161df443a8879177221cc44385f30bc20f742b9860d0e921d3c3a887530eae1c1c38a86fd0b7216c413b828304f616445e08ab306be14225e0ca55099a0be45d4c189067928ce023888b10fe10ec10788810e1e17b429a854b110a221c1ee8bef135717cc306896b138d1c3e237887d07d62ea2107c04711161c3c31d820e925f152c2f6409d910e24bc04e85e91782220c2a98bef17da20ec04e85eb138202ec519887d06c228244d58bc2946720ec151809d0efe26144b28a3317fd2fbe40f883a97db0274387492f907602742f482a3125d22ee0d981a314d222ea4a1c943024d2fae2a885e89787109c023888b081621fc237843711012efe2c78632976f0c04181897e8b2b14fc2ca85b69763165c2c8897e972f13dc2d04b8b87ba14f44e3481f808e222c2b9881f03f6220a5c1c54f0a612a861398320813b0274443420f977221ca04ec09d041e21f24cecb97071925a61ee846f0be618343a787510ea61b8c38a86fd0b622e4426885970b22045c0c68bb090ef15cc1b08543170604645c5409d808e222c43f8b0710e617cc31d88810efe10cc2f6853507ba02742a8854f110622141bd85730b26177c4a389c7095225a204ec87f160e21cc31d8881086617b41ee853507d6011c44585f3013a1ee4550877f0ffe015443b854b110a0dec2c985df128e1bc425484530c52103c3b0835b0da60e3243bc7ff10fe0fac44585f30efe1df444185530ae62c2c2328477081e10443ee80df019a0dc45e68877073a0e7c27c86090bb924965fe86f6841f02743dc8b0710e618ec4408047111617cc4ce8883124a083a4cecaa1008e222c2b98543171220ea492c0471786222a43dc4370bd9027604e863b160e21ca04ec7050bda21fc07f88811542011c445887b0efa2ee443986e1110e17cc4ce854b0a9e149c44187ff013a0b342b98b0b067624923a5c60d0e96132204ec46508ee11bc3ee887d01aa06bc20b813702d200a404e805c9753119423b841101aa1f72516c5370bbe164c5164a838a6e2a0a550cb0715412dee1378320960f011c5dc888a95c312ec31e4aa190e618ec4408ae10f72109c214887d10fe) (q (ReplayFast.packedGroup 6 0xdb45e6894a863717fc2bd861683fb150c1ee842f0be615cc306874b0e9e1d443a984ad0d9e1c5437e85b109a216442cb819b1815079661d897c823713c42958acd073e156c318411994d229d4045409d813a146c3fd8849023214d429e8543109e213410a81e5178504660fe884d023213942ef85930236147c101851b013a1fec42488450eee1dd441f884307ba10bc25d8c5d108e21dc1b08a191686215463087d918c620f40ce806b008e0aac3018213058e312417c808b039618bc04685f7156609f42db8729063626842b58a0e823704642c981fd109a146c04e87fb109221143bb8775107e210c1ee842f09761c5c49b86d30dfa1c9c4e385b70ae615b42ba885518ba211c1b08a19071a1f64028811b18c61ab441e827d1565084e1558213063a0b1a08cc1fd109a146c04e87fb10921dd441f884307ba10bc427854f178625342c7884710ee046437c872b0eba17a42db85b1132209f41978285066a15b42ba8ab315fd0c6e39886fd09a2119430d42938c06186a0f2c4f103ca07dc05a8b7883fb027408bc9970ff5027614988490a360b5c41e809d1452215440d856b022e17cc3bb854900aa0f74217894d108e11bc18d835b0a2e07f4278837a863711bc1ee842f071a1b3436789290df230e20fec7770a2e07740fe84f106b2213c62a85df18b10a4e16b883d013a28a442a8775107e210c2a4842f109225344b48846822f027416b883d145221544268877108e2534424409d8526027408b877d0bd5045e04e829300aa10bc28d854b0bd6213c4c1831b022e0aac0234983850609ec4c1409d8526146c2f28ac1125e213443b884710920fac04e4ac1908a1ddc10f84bb0aa60dec42486e10202206c0f481fd0e75027602a842f125e213443b88470ae617cc3ba854907ba2c2c232809d081d260e2f98775107e210c1ee85df0b2621244c2884708de2f244c6856f0aee2aca08bc29305ae20f42a483dd085e146c18d804706260b1c101877d0a96213c2ef8593168a212439387290e62261449b89290dfa211c28f89830b92045c51f477d909a21dc633431b8a920154217831b109e25d4426857318d50c6e3ba883f1086152402a83dd085e177c2c98b4517562124393872b0e6226143ab86cf0dfa211c623838d06ba2e443be8bc885270b5c41e854900aa087c1ee842f0a36264442a85eb1582213c4ba884d18de17542ff8b4d0c0631a418d82c7043231c42c3833f0682028c1494c71885e31b43ec8a1918cd0c6e422877706320c6c5348c6b0ad6206c518806298d321143bb827718d2206c18c8a690b0e018a637c2d71322146c41e88551582213c4ba884d108a1ddc1ee842f10362a8c30c861711760efc2bf87d9142e2864242884698d70f746358704977715ac5dd4107820e0b22635c36118cf211c5a7c43310912b062a4821f0a32177c2c98553109226144238ac10be2170c2fd8c67008e1c9c18982ab126e2d3c1634ac18b2615241ee842f18d618045a68aed18da1f640c984711582134463486f505f20f5a636c49d0c3931ae2c98549085e319c393875703960be46348ac10fb2186430b848915d931a613b833e98cf15241ee89490b6131962ed841c98c718dc4d24c5d929a0fac21985510a9e0dec601cbe50de20e74229877f114e103a28dc8530216300c28d8a2910aa3174424894d108e21dc490c9971099146e62e854f109e21242a8853507ba10bc0858921108a300c25d8777109a146c423887706c228644c887d90522317c17c89ad008e2b3c630c4e5181d317e19f8341051606ca62ec83905aa1fea43bc42f0be621da1a6c1f30e790cc60608a0282330d841ee85430d9e1b8c383838d070e04641a683c906ee220c57d833098b711c42684c5785de011a621cc0318ae07b44104a43832610bc2388c43148531662c984a91319315e16981ed103931561f981010849314e39d81e11035314629c84e5158d2f0e5e185ec87bf0f7c0cf84d0989f05140b34c4d88661f1a625c5c5131531261658183058d311e2f98628988b1fbc06e8c2898871c1c37183610182220a4cec36107ba26744ff4c2d873e30b2620c3ef187f078c0f98356987b104c20883b906e130ee0208043059530e64c18117081530de013823484230ab41084c35815a0b22619c2150595041e05981069543085429682c70596060c550470f8bbe164c2b985370e1e16cc17c8727058e24dc1018bfc986315cc23785b312d725ac306459b8bbe0c042cd862a8b07160c1234925832e11c4492470f8be615cc3874b73856a078c0f98b72985f088c0f981e30e9930b61d484a098572ed44144c298e5a032c3f74a278c06289a613c7db0446309c15381f30e7d309e3ed8223056a078c5cd4c25913e18dc48e4c23867a09d40d94c218eb624f43064c1f912a18dc47a4c1d8822103c067835298371594135824698330c4c19f4c158ae6301a609c5e1168e1954608c4ad0c59301e27285370a05249649284ca97ff15cc2f98bfe980b177c5414bff8c1a177c5ff4c03924220f25ffc5930e9224dc5fe42c585360c241624bfd89ca14dc28f4bef8f8e23a421588f69243248441c4bd3833a0b5c445410782fa041a50dc2ad042e0b2a4e7c05d0269158e26980258262009409a43798a4e0dea19cc2ad06a9016610a854f00b20ce416382cd0bb201041bc852e8673) (ReplayFast.packedGroup 6 0xbe4491815f03d2029435749b390d60f5e60a85f307ae1c0a357c84d0d5e301c284836111dd1abe381875718f6213a2e0cc8303c21704314c1e70ff50b0e19382c28b83005c008880503c207a4047879112460c9c2b5884105f2079c161cc7d109d0aee2a2836918b10a5e16185c10575023e0478296878b1b044af437380aa10b41168a1302450b762cb82e4852f07a40f3884c811f075c052808e82cb085c0f380a503c207a44268851011e1fea052c1e710a6090c00b814b0d5e248c2f980a5002e057c00882431392052c0f388051246182c0b781690176059415882590ad613e419e82dd0bba0f94423884b08de18343a786e3085228fa13ac3dd0b6105be539849e814b005c00888050486052c0f089c903ce07a40af81d7124606dc0d781b3062a09d453d88410b1e17c41d6885110961fec12c856b014a1d943e587c50f7a15142378c310c1a1d243a787570e0e2bf46408c0b0b7a18a2052c84d1682211a047c15f124607740f381e1014a0a5c2b58c870a8a1dd441f8843107a211c63c88390be6178417f8a09103e1c0c38687070b2e16443ab86c10d1e1d3c52a8337045e18345b5816f0892023c4bf42978ad60ac428d8545107a211c63c8a090e1a1c1c347872b17ea16cc3da858f13d231a2052c15f002e00444028243139207a40f381e103ba248c12c827702960f1442885450be626cc1328297014a211c2b9801106e6282400e87070c0a1cac5ab49b385620b1a1e2c1e714ee21421dcc2431392096400b8011100a0ee44204373908e15cc1b983c5141211944d94a7783ce090c00b89c904b2052c64381e115e609dc0af8011100a077449183b914f621042f9860504ce29dc2964c87907a0b4441c4a778ae60eb429a8775107e20f4423883905fe1784504881f0e061c3438387570d821a3c3a78a55066e08bc306816f0892023c2e64923802e0044402892318ce079c42a492383ce248c42a4a2d926e1d5c5168b0106ea29da642ca5b0c59099e13385a09247090c00b89c904b2052c0f38c83124620f2641c1e710a1248e301861b0486005c4e482590296180c0f082b105c20994173817f05f2079c0ee81d702be004440281e90032125419185dd07ee27a449187cb11da240c529881092471fec3da884710960d844914af98d761cac57c83369393005c008880500ce27244204c8184b215ac281415f83ce057c4294c7f9222246c2b9891e98fb17cc0e584dd0eb60a044d08c15113531ee2f981ca98f3214414087fa98ef154c2f6415f83ce057c4244c75901e0a044834c738f6a214453187fa98e3154c2f4415f87d610cc0af4c6b98d60cda637cc610a862042635c19d0f6931a620c85329393090c00b8011100a019c030801d135a13ec3df860502fe2724191827304ae15a2633c5870afe0072631c8510396213a1dcc26507711e463c88c5d121a14fc4874c5d8a76151448a47919022205429b88128773052c191415f83d21e4412180170022201461e83b9081e12640af87bf00390ee612182b1002e00441b883bb07720ef412c81dd1352059416e85dc8f23090c00b8011100a29ec42082df0c061e4424c806702860354070840f06b60eec1b5825903c228c441e88550ff63174630c5490a8e243a62ec7b510a231743438bf498bb26844268c598ae61422624c43b0831310e30b83bf0c3130e60298a46915f0c2445749bf854a0ad2402c1490c0e20144df4b7581862dd2446c0bd1119302e141827b15652fb62d2859709a213240cd8ab297932f2415a4bdd862a0b7a5e4cb65178b07e440e4bc388de102a5b2c2a716c92ec60cd804f02492226494893d11112eae21385ea8f7f18143df4b8d8932121c55e46d78c0e0524171455f8abe1b5a5bec60116f3122430c4a6d87e629b252cc0c7036229625bbc2ff10d1194e31e85ea8c132cc41d383a50c11068632981a096df088c0f181f30e8d2d860f38b5b83f21d1a4a3ca1114111a664e889e6820b049434c82c2801f0fac4a38621030a30f4007810496ab1c342824b1b84062c6a412c1491049175e2eb851685ef0f1c17b4b1f8bc22c7a276c04f09d92b560fa8ad4933b10a44ce4b4385a22f725a0c5431719248e16b89228b1b153c5e145898b120e7c2c64b1f96462c7a53ecb6114f913b61f184ec958b15245624b3f85aa2d6a4bdc03712f526762a1899c95770f2c55d45cd879a2ec2084c03b02110d3e1a785cc8fbb178c3ee4b1985a62c6242ec6b510b92ace1e58ab2943310b450c4b3391ba2dba585c7e516ed269e10f802a91571db44554841856221022fecc3b134d165613d8594827717f409d4785801e1e12507c539141d0b162f082c49613042c62144518bf21142463c2ed161100f601e88c6959b2a344194ac181c22df2554c0d3167d2a362bf8b5494eb2ccc4194a33904e2aa24f6c8e3151903d606480f486f3010c1bc437b808a0dea4cbc1df0439260e0928a13044925ee027897a92fb0b4c0918b4112f701245f646818d461a024b4ca330d9901fe03f8124929702ec4bd4877848a0b9a3bec57f0c2d1c5e1ee853d070d18c64f681208adb1aec19b455b91e60fac47f452b8afe187222dc18708b612da28dc31305560b1a286cbc50c5d027604e885281bf037c066873a866b15345f8432f97ca0cbc22986f0865f253421983eb17ca1bc4207845d0a1a))) (q (q (ReplayFast.packedGroup 6 0x30f2606c5ff1819323e27c8c8e994b03843334c5f83ce1eca562c10118be0a52311c19d0ff60b5c4288c7914a6188c5624a77803229da651c84904460ad4650c0dd0e71327e06780e31661325e44b82d710190cd60a280b883ef07dc19a49d9892e1c8e009801d192d04be0688057035a04ba1d5c3ab0e450db61b689d8993b17844364c9b8bbe246264cc43b0bdd325e00d8742992b004c00d801d0e59324e2a58bf0992303440628740991f085c29741c580fa0712646c2811689322e2df83610852100a644c5df0bc221aa641c5e110c908ce2f087b6826b110c53c80ff0bda17ac1bd8a0b0846176c26989e9046604d2640c5ed18fb153c1bd4ac78b7a2b1a63dc2fd10e92b1e2a38ac698d327a42938a0a81b303fc06c894c98cf18d451a84a708861f1a62fc5270dc103661f5815901b2149c19c89e8984703fc1bd86e0980f177c47d4bfd8bbe1f320f0c3eb03c12fbe24e829297cf0054006873697bf122424e8abc97b3122424e89ec972f176410a852f186e0ce25abc62108250cd610a833906692be60b1816702ee027c0e34af387e6177219cc2af06712b0e00e801b003d2ae6218836b1811118e1f884629547004c00d801d0e71218624683eb086217744308c0886d70db41b583ab003600741a94a91803600740098736950713d42ee40e5815a039253bc21703c929a60208045084129460208043059922ee45d8a30914f18642bf84890f19185624688a6801f0fac00784208a23144430a41e18936186c4da840f0b0e0dc2044c08903c1023e044808e814b02240524a4b8112319a491c0891245223e044888e9487022462f4119811204624d2c089134922ee04488ba8dc3022437041b3811206ca36dc0890db528c60448aa280270224009401b8112006a043c089010d284e0448a30803b022400e4a11811229a24d4c089135117f604485fc941f022452841a9811206a24a0c089128126e604489b8935b02244d6494f8112253a045c0890115069604481a482a305840b4845902a11c8e04487450e46004c598441786b6105a4e4c4a90c5d26d62078031082126ce242849713d9229e2078411136a229a4d5c92b0a01268e28d887492ab08542c6854f0556084c5cb80b691cf153c2a5881091c729e447d433b86760b2246fc5ff0c0227b246dc9ef0ce520961f88824816f02dc16545038a8a140a46bc909106a18e4469c693092212044f688cf8bfe1df208dc54b0235232e5088bf491272a4448f4861882200c45e648458cda2f4a413c2210249202615582ca8f87153c4b84629941e268c2d845698c6a28d2044c8270ad202222cfc9b3066d15a60f688448a2b18dc30b44a78c6a17aa1ebc3dd0a7a11bc4d543d588762fe2044c08910110f4e21d84228113022447143d184162a0a1d1c0d31381022604488448743036c4b8851503d607fc1ccc3ef06ad022641383d107a60e841eb83a311ce18d446988df0732224c140886105a20bfc2f0808911b614fc105859303f6235c5fe87130eba2be2044c3d70746239c31a88d30732224c10f88df07a202241ea81e7043614cc2ec82b50c5202ec06387870f850e8e1cc895511250e862cf86288733209c1cc886113820f5c31b88e70be618ec46988df07a20f4c0fd862911ae267c0678c550a8a15cc4658bef17110e661eb863b11a618dc473821f11be0f4404483d5056e15a446d84a711ae31842b988270732176415389c88733237c1ee83a107460e6415a8629133e033c06587c31196290c3f345a3854a1a2a2b4c82704160f5c31d88d30c6e239c46f83a107460e642b482b503f618a446b80cf01962ffc46584710fcd15a6154862887af168c46988cf11be0f5c3e188450ad20f441d083a307a60e645f288cb138a1f9c1118a128ad3292c43082d50ad127361b08573080627343064a4b908a0f441e988cf18aa284e31488269393086c29949b397ce16da253c54b094d25561d083a307320bc43f382230c5122be1528c1690832b0c2994805833e19723dfc20b052d1bfe14d88ae8d5f03844e0462983ce07e437f45c197be27022d1ca35119d129e1e883d5094d167e62a88ce8ad31f0c1ebc9fd119d0ee614f80ed05810b0e028838c852318d424a861884eb080c4f441e991ce023c41b41e1852226b462f4171886e10620b2c63d170d057e50485430e0e1cac13a408f83c218a405281e7011e21420a5c1710241050e2b98955180d02960a180a505f20ac40eb82c6814b050c0f080a5073e248c0f4859f02be079c0a588510ae621320a5c7910ff6052c161885082bf0c4c0af414b913a31f444f4143814a0e7c4918017048627240f48143029609642b581e70b3e057c17c816510da26cc4344165909a21444278593180e178c2f98ab90e05057e12180170296075c61141438286078431441439906079c6438243139207a4491814304b215ac0b2828102bd059610f87911136227442c8c0709ca082c2f18bd90e05050e64381e9124609dc0af40a5802e004440282431392007442084fb0c0a029412c856904ca050c2d1415f909a213c41c85731495050e0528243002e0044402801d0f7e050c0b283b8814b005c008880503c2210417c892303d21704641815f1022200405283d71025057e0f381e10b82320c0af81e90f221514052889a82bf170441e8c83002e0044402856b1082) (ReplayFast.packedGroup 6 0x20fc421818e8d2f08844578851108620fc3ba85cf850210a40c7450b85fe164c31787630ebe1a8c37681c8831f0b4417f854912e60f74285818f033e173c2c98591007a19741ee8a8710fe1bd437c87570d9e18b41c3835d039d0ace159814510ee006a110c1c50fb6071411042f78c0609141278bdf0c35088641c80d3179103c645080f1102d01de04c807705ee1a5c14340f186e2244411081c51a0a334468a88f3021610a4479847101e21ae449cc54707fd03c647f88f305fe065c3d388c111c2065419b8279127212a4256865501e2013601e8547197e0d8434d86cd009a0e22078c53b01e232fc34d4939850209e423882ff032e258c4c586f50dee17142fb85f90eae1a64494862f08060d9c1cb437194be214a110c7f511fe205c4298d1505fe33444798221123e17cc2378663127229542548a6d05da21d441a808f06e124e648f875b127a31fc30646639a362ee2110cd1510a6334452f8221095229b4290c835098f079c1b8c1f90e8103c6272853b0416279c3df829f01d603c4211866306ea2f2c290893919e9088648881c51a0a23cc17f84290a8e088434d869d07fe1d74232862d06e217ec43a422186c2151c21482ff098e1d8c3ad87610d820ffc369846506e221d437f89cb044203ac1ba8cbd0ba61082263c2ff0c5a17ec43a84c71069346e66b8cec94bf07ec41a42998532176c52f82be9a1307e439b4d0383d607fc39b4841852e0afc10185c713a218ac254858f1081336604984d099af03146814cd19a1e33424b9c28112e61ab2668ccd119ae3362662c2a50c06331415a4cd999a224220cac27f032a0cda668ccd119b133c60f3873c99a70a9430182b505c2031c06b81d90e79132636f86e30df21d5c499862d0d32274431784c910fe17dc2fc82bd07b233c2668ccd119a534062fd8925008e337605d89be99a334040e28d1b0876342421d842719a2337417f886499bb33744744d1d832e0cdc14088f099bb065c2388cdd0d7e1bf450e88fc99bb065c1758337008e31e415282b5018e035c66e4805831e201268dcd010fea214c1758875106a34664df81e71971345e01c803b052d34560e2886e9a2707e439f4cef83d633ba688c49b0d16175465e4d0f886a110447f43718c0632f2016c02d06e1342616888649a0334246804d0d83f21daa685c2b5054a2ee2655c54b1955342621d8cff9092034c67f4d07902e341645082d110dd340e1598d029a03214c0698d010569340e07c83349a032e4c0fc883499ff088c15a82a7198532b611182b5054e1dac0fc8828898f180c65e8cad17b108861c483870442131c19b4cfd85660cd2666c149199933ee289861699f30a944ac49ab8dca170c4d54cf78afe2072655c4f104e309c40eb852e812b0254655404d809a08845e582bc99eb0da42824cf386c220ba678c209072d2f860a28be10ba602e234cc9330eae1a62677c1ff0e7d215e17f82fd10ad33b60ff81eb0e810cd61f98334998f082c19b86bb0d12089a657cc3d0066104a611c399184630fa1ccc05b007e036c0f181f5073230f261fc0db026607cc02081e3187e0d4c2094c23818e03dc0994ac58c32185c2af8bd8855f01040218081010629444048320838b32bc15781c50ca5166e17887ea838b0abc0e286130b362b1467488968b3732bc15781c50022011c1d18c2319d220ac4e081e70b35308e1bd8ced07ef0bac3f54011854600446638603184600640ee81d907ed339631e893a958b308c44b42cd85021c3a0e2c2af195e33bc2f68849055e03fc5628ced19ca0de401282cd101207140688027026533be611884899db03fc3704ceb83ce1d32674c2a301fe02843708a1b19cf031c06b8354995f32bc157891710a623fc230c2a301fe028450d8cb880230a8c66386030032004427c81d919ca0fde2ee82e708c20fda672c0ff0dc2286c1aa4caf8a320abc61188fe814303fc0998131014217f2655c099099d077e15581de967312ac59c43398bb60ce450542af855e32bc655843b19c707b441541c582f207141904cb385d61f62655ccd5055f214c6578cb3055d11160f181f30ed50abe4298caf088a0dec47f89b119720abc654459b818e035c39c42af855e32aa2ccc62b0b3616645594cdf8b86187c28f4acb92b62b2c0dd4caf995e337c21d82a3056a031c06b812b0e72075c0dd4ce185e20e8c3fa4cdf995e111447f82a301fe06ec56582c899b70a8c15a812b19b5337639c81e71055336e0dd81d7198d3366450843b112d335e21d88f699ab10ec4244ad38556202456982c899a7205c21d880c99a310ec3f5499785560b84163826984d2265a665c32d0995077e66582cf03be0b82667c2eb10753336244816282a305440bf816099970b3c1708269043933260fc874c998f0a8c61d86031382331606380d71661330e39c81f910553306068873a997f11c41ff44df8cae137c13c8336997b18fc30c43ff86c2268449483ff13fd32ee0c784ca996b2fa442a4cb381ee32a2222ccaf196632d415183f9088a03fc0dd821719720ad2096c07b02f204b402ec02700b932e606380d70e8132de3018616996b32c44794cb385460ad421d80c701ae04ac0dd82170e7132c621a88fe8a6314bc29884f704cd32be424843b10a532b62bf863f0c2d32ae1f981010172275462a4ca983c607cc3a04ca783e6)) (q (ReplayFast.packedGroup 6 0x213450e83610dea1bdc3ab892914ca318a22dc04d12ba335453c884f0fb2212442885ed17f214d4426836109ca206c22d8047181e01aa22dc5ed18fa116c07e80410c82182c49181ef06ae0e9456e445b8c06108421185db13aa116c171495d90820132439c4ad197501de19b84d104ba01da0cfc19f066e02642684445933e11121a6c1e3133e0d32420c8530d33078c65c82b5055232a2331c3cd079618ba285c04d038a216468a88390a16191c613464187e603e42f68c7d0841142e15281e3056a07cc063873e809b013444c850b1096242c41682ed11020a9415a80c701ae33aa0d6c2d105fe06b2285c04d11321e64425882d03ce331444082eb08371fb41118cc8835b06b4285412f82c2058c033824d029a127a064c0c9084607e40f3835481931d5c49980eb08362102034c77f06f62f94210818515e101360348897009a01a46688133107901a6064812f00d114ee176804689f314641bd40c981920134668880d02661fea064c0c9009a20ac42484f783ce25940fc873885330b8432082e6831f0eec2c540c9809a33440e28133190e0322099c3eb14d2036c2098965056a00cc15383528193013466889bd00d20fac0e288390fb20bfc0cb818f0d6e1afc499875709ee1bf4427885107ba0a643bf89b501921cec09980470bf632144e5429987d611942428497099a285c2548299181913de499869914b61efa0c7c7d9032e31e419b413389f203c6158895880d323fc034804d19a2247c42982f10fea198c06d83eb195d01a640b804d19a207144de83eb10a61fd406d8411136603c44888069122e13dc67c80f480d312143fa819710de0bfc682853b09ca2d0c41a8a8d198e09dc03480f585d621d2034c9b30bfe0a9412284c703f20b8412c80f500d201f419140f187d6036c20889b30bfe0db45c984f2809b04cc02680f105f2071442c830910e6334c41e40f1826603c4305804d112a33440c7883d12c62574254889714da20844b4c1e703f21cf24b1cc250bd525762388153112e1e0c1f888730bf618b43b086fd085221fa1f8c3f1003233120c7c04d0fbe20f41118c17054e1cf40fc8820809b03c466881c5009a1ff40c787fb12ba0bc440c495d82a62574254880d14da191c15282b507e2035c00b871c92bb202c17f84290d2f11c40cb898b0b8a34021c1c54306c225a41c342218b9a073c3154195850a0cdc35d86cf13a5063e02687d50ff6034c11182b5054e1c740fc87f880bb18bc31685f90b9901360788cd100ba0884329818f095201344748a6d108e20a40f38d0c809b063c25683cb05fe11c41c185ed0a6a1a5c45e87a3122a24bc4878429009a0ffc35c404d88520b440cb8337032a09e402686548d2f065c17f82d108e20a0434b47dd83ce342234bc3370d7e132637e8ada870712a416882ff02a606b442888fd14da0e0c21180450d2d0e0e0a980410d2d063e16882ff032e063c68e86b70d721aec35f87570d32268434486fd0c5a23bc2e188f1050217b4497853511da141411783830d59063e16882ff032e11c40c787dd117a2454497890f06c210a42648c4b08051f7623882d105fe065c14083370d7e1bf421484ca831f0b4417f820b0a16063c4288047054a20cc15a81e70e27031c06b801e8443017411080f08d2f0fc4323c2eb008d0fc630182a5198a07740ec85dd05c20b9c1f8864182fe053a110c1c504420bc44384221844220e2261c1d90e7d08863bd82eb008e20740f38cc483930a042c98647066d0176668805d044212a43f58a6d0fb21f5c0f381f90e5d06b60e481ad0b8e279a110c05d0fd2130c11045cf854a0ad406380d7098b079c39744c38fc21f943b485cf0fe506b62c9853f039607244ae87dc80bb0174099418f8bf61bfc4a8862c826703c4097ccd10ca5017602e884701a632b202ec0f10442334402e84a9025e04cc47e8a6d10a2305c153801f03f220ca099ccff008e0b4414d82ff0bf62a0414084ad09560f2c2548a6d0266063c34f89330d3a1c5435b875d066e18ac0c4819f098a16440d68775107e21344bf854515d506b60698c17026e0a9c5358c64831f0b4425482ff13960a640758c170952108c1ba8c610502213421483dd06c20e1c36a86cd0d820ffc26083368267011c1688b85050212a417f818f0d3e24cc35b8337098613145d38132831f0b4402389cb01d6108c0aec92f06f504be02e84ad079612a4078822105a20bfc66888af10a231e40d6884d0a8a04bc34d89330d6e0cdc21484c107fd04be4578851109a15144248cd718f21ddc41f877505a20bfc14c818f08520d8440d808f0e760084032812f01d60a5c15f829f17960424362819f00a60ddc19b8a1f071104be068836107ba10a42a28423025e0dd40ae838702d21b3423283fe835b212463c885109520b4417f81ad0d3e24cc35b8337098613140e48133909e152c09941c98d3a1d7434f86ed041614fc66f81ca835b180c16882ff0532063c42784f10a96177432083f1142e2bb45f7418f90a20b4417f851913ce07242e387130eba318a0aec603031226e419b815d0d7a2eec30d41338a922a5a02ec0f104420b4417f8cd10d2e011c2fd862d0ec61a8c4e580eb031e21440698963026606b402e418f85a20bfc2fd862d0ec61a8c4e580eb1a2e1b0414083370312258c214818e92c7034c098418f8502) (ReplayFast.packedGroup 6 0x27040178cdd033a10ac11b86f50dee1d5c4948663081628f41a5898b0c5612a4255839904ba2f240da4237938200bc66e819d08562cbc59c84cb09a212a408283990ff2200c0fd8815102212fc11b439985b2182c13c828105ca1ac417a815301ce006405680b110122b4c67c852918aa23f2082c42b09a21ae435d89290cda0b3a01cc039006e00ec08243818ffa0d9e140886c85ef067419b86b90d761afc494866d0dfa10ac26882a5127e0b3a171c6630caa088416142cf8856049c1c0840a858721b41438814821f0824112810f052d0a4e40e82f70fb50a1e5e58b3e8427186430183b68127024c17e82ff05f202cc4378875106a1d143018a27197a11645ec84a10c7e310a049c1670166024c16b8211902e065e0f688348127065c3fa847102ce067448d809309921d82049c91b106a065c3fa847102ce03043d388c1033a10ac05982110d721aec35f89290cda1bf451e8127167221cc26884bf0c56024c2e64211833a0cdc14081ed102d065e31f88350d26233c5ec417d8696141c45a407790e601dc315814f8bf617dc2fc82f50d661b7208bc3af076626f2059c853032e1fec425816710a2045c17c82ff05fa20e402382ab0c060b84164821304220b8c0be80b307ba0a1c3ec814f13be28641d482930b062132143c2871035045e4258167032e1fec428809d033a10ac41f8775022e1f64060847105861bd438086f70eae1b0449483371036102c14281f1109a2b2457d83670b8a2752161c471059d045e4258167032e1fec428809d033a210c41f8775073211b423381170dea1c0437b87570d82268419b8b2d050a088440d89d5095a07c42e185a90c5e169c42642378b5e08da08bc84b02ce065c3fd88530732119c236846510a202740ce842b108620fc3ba83dd0d5a12a42568849022e21342a18361103613b402385fb046e1adc35d87570d9e0b0c4ea4237866e2cb411b828512fe1d6c4d08afc89db180c14981cf04a22d2a1ccc85108560b3c37b881b03e221342a183fe859f06742158a1c846f0cdc1428a5a839f1224412419782ce0b5c10f884b033a0d340e787d908e2065a0e7c85302ce0b5c10f884b0856210c41f877518f221441cc846508da119c0ca82f905fe0bf418183011072011c301828705260aac2b5855f05c60b840a4823717ae2bb4167884d01d615142768aa7039e1ca21ccc34d1096059c0ce821f05ae065e4288c7918e62bd456d419594a621420b3c34d0f6a1f240b3839901761ef43d881950f9e1ebc0cb847115b61bdc4948a0303ea1f2a3dec34d0f9210a41a687b502ce0b443db82a30fa2087c1cc8af10f92182c01786c703861ebc0738697003202b405884a912b60b2c3e3826f084a0874294852719f217742f48611134d1b1e62f8aa887332e4c16889c10f6d059e1a687cf069a1f243da8af1073211c43d781950f6210a40b3419597762dca0b3c34d0f6a1f24578839908e21ebc3b287bd0f82059c05d8aa903d61f2c2a2828108ce11b41ee8361160e165c2c98591150e1b6440286c712e62acc1bb819482cf0d343da87c915e20e6423887af08ce11b42328aff02ce1f2a587c5d90569059e2a28281043e1f243b287bd0c160f743d98167005606244b983370b3e12b435d85cd0d122c3a578c2f905fe1edc151895b058e0ad405681d7005e1d0a1ccc34d0f9210a41cc4aa1835a1f321cccaa1069a1f243da87650f7a1f0457880bb07321ec45dd87af032e1a5c25584ad143a1bd438086f70eae1b044948337165a102c1428bc986ba08825ddc1e315510e6657880bb069a1f243b287bd17761f2c5f1857507312eee1a687b5069a07ec3d94af1869a2bc43da4b9396e61ec21ccc54507fe1ae437b87290eb6067c43983990b9a3232578c7b303ce07e45784b438c06005430b86191886093c2bf814d00352bfe0ff81eb15e326243a14aa1869a1f420fbc4f103ee2a82575c5430a012b76301861893ab18ac4ea862c94df0bc43f643ab8c32310c1d54a6d86ba1732535c4710fe50eae53784a0850f180c128808f05561d141718149075506d60da828694cb0d9c20544bf88da0f6c268405d8b9a088402e827d097e083252dcb2d066e08842568afe93ab12b42e64723893a122439141cf839e25fc2e684e70cbd094624e85870c35059e301861b0b0e15fc3918149199a059c0308251038e05e416f43998bf212ac665862c869b0d34026884b03c607cc4cf874c869b0d34026839913aa296c67288fe94b7036c21a83eb082625940f18a6a93ab0e641a688531092111631e898487330d3402684450882274c42480db073230fc1f78a5a888b0d34026844510a623fc06d83eb082212144ea8a5f14da2992535ca6903e60d4a532c399187d297e0bd84b694b707d465349d581b60e6409b49d399020fac5f2896d17f2061425b839d090a258e5e88c08888b343c1a6c04d088a0d3222dc9bd0e9d1116222804d08b60bc40268963009a11144ea89d308b62ee40f68cd7011e07be0f7873a93a701344e989d58fb2078c0f9899f0e5d274e22d8bb9115e206a4dec7070dc630042014963909225760f181f3133e1ce222dc85503c607cc4cf8746888b116c0268445108d116e22d804d069b0d3441e445b8852013422d899f0a17078c0f981ed0e35116e28582ff12ba013422d819708e2335453c885117f2))))) (q (q (q (ReplayFast.packedGroup 6 0x11c30182a5144e0b840118153137e02bc01c8bc501cd008e152860305c2289c01180af0072207453d8b9a80730abc01781d91661008e4e08292800f024c0b3842b01660d340118465000e023401c805d009602ec02f881503c629ac036c0cb0131017e0ce8aaf04fe19b42b6404b85b2182c171802b038e288c0bd8175009620ca02ec5fb00de01c4036819d08560a1419b86b70d761d5c336862b0b222d74352846708da11c405d80c3017a0ff44e08b3b150e1b64321867b054204fc0e9403988ca011c30182a50c3609b404884650c06186c2b5819d08560a141f18337041a1adc35d86bd0d7e164c33686890e2a1bf42dc84cf0a6a187c5ae84650c06186c152846d08e210ac05d80c3017a270417181b50072204c3ea87f914ce023c0fc8257189e2cc201cc06d009e026c5d8822500be0ae410286511642190a003c34d02ce02cc049802308ce11b4238846502fa0174003803904be0b64305834d0056070c11cc0cb01ba08de419812783ce007a025c61b151a118c47e4039869a059c059809300461194238846d08ce05f402e8007033a10ac4e082e310da205414d8b19007203bc0768a230c3615ac53a804b04f224d4182404b91ba17ec233846d08e22ccc17284e70cf204fc025875b134219841fd8506809717ec315855705b6211435440078bf610ac003804b0d6e1ae435d8757125219b4331830d0c560c2c2c88b268097067419b828104b62c4a004c7e1019603741a440078bf6067421589c105c6012c35b86bb0d4a1d5c3368663061a18ac1858b3704421644003800910b60a6c11e404b8bf606742158337165a0a043b687fd1006201c14d8b1901de03b44ea897f05ca195c3b186790c9e1aac09f812705b608e4025864280bb11940238603054a186c02e80908133037400f405d808e11c402e8a5303a101760ce842b01320cdc35d866d166e1ae44d086b70eae24cc02e4099808e11c404c828103a3096c0e6c7d50ff2023c0cfc0cb01ba1c720bec34d02ce02cc049802308ce11b4238819d085602ec06180bd13820b8c0cf83370d6e1ae435d89330d4a1d5c4d0866d0cc62cdc02e85fb061a2cec31589d5046d017633189c108ce11b42388465033a011c30182a50c3615ac04881b5039a0afc077805d06a205f20e6c5c70b9627540bec82303f605f20dac81d0fb6079c12b81f9189e1cfa0cfc0bb05c627041fe80bd0186119c2368465033a10ac04c819f10da205401c8a2311ba0a6c2fd861b117a29d455287ff0d01067e2fd827d0502201c3b687fd10060a6c4ea87630eb61a8c33089cb057a074451d409985c611c423280470c060a9430d809105021f543fc808f04ae07e4627871c8123180c5358833049e1a545464023833a10ac01180910132275c1d7819e81331aec35f866d0dfa336409340918856067402480bb05c6205413f83370d7e1bf41ef4049850a0f8c338833680470244023819d08560bac011877100721da43bc89c103ce088c06e86b480470244023819d01320cdc21585fb131612b425583cb039a012437a87010dee24cc3ab864f125218ac093812108160974011834b0cae199416182f7036a2a941b342f7869629b2161c2b7111a03ca024c091008e0bac024825f85c6096e0f181ed00ef00bc5ce4049885606742688091039a011c04c83370bf6262c25683cb0c16097c03b80490ffa06d412e825b0c56254437f4049833a026421585fb131612b41e5819d066e09e4172867905d612ac215838105362c64076813f05860124093866912661a943ab8b2a80ef0bac0ce8337085617ec4c584ab07960a0425f87fd100601dc58c87630eb603b4327892905ee049c011840a84bf067404c82eb066e10ac2fd898b095a0f2c15b8b1504f20a0426f82e50cca19e41ca80f3140e19ac494840b06960d8c12f4395938200bc05380e704c32ca4419425f8cca12b425583cb0bf610ac079813f0c86281c15086690cd61a943ab892904be0ec42cc41cd808e067404c82eb066e10ac2fd898b095a12ac1e580bb018602f44e082e3072a1bd449986a50eae18ac12e826105ca0a0433c87fd115604fc14d86ff039a0b6a1cac42b033a134405d89c1017a030c023809905d617ec4c5860b05ee0b0e40a88bd033a0cdc1c082eb095a12ac1e5827905ca195433c813f053612b41e585fb05861a6c34e86a70eba097c1ec859885ef134419b85fb131612b425583cb04fa0a0425f85ab0b5a1974455880300ee1b74277875b0472197a04cc42b0bf6262c25684ab07961adc35c86bb0d7e24cc3528757125219b437e862b166e041405d80c1018602f404c826105c7078c15a81f303da0aa438d4261938208de2fd886d05361bfc1308655058600241ca823c813317ec4c584ab097e2d8c4ea4091833a10ac17b8cdd05c60e6411b80990122250a1d7cbbd024d0e663b881ed0eda0a043d142e3895a21cc4c586f7125228f211bc2f719ba0a9430182d9046e0ad417181e303da00bc38d80af0162289c1738c1b19f10b8e0ce842b07321bd438086f712661d5c3278929024e102c51e834b05c50e660ce842b165e0e6456d881485c7008c4c5862b095609741ae82e28733182c13c828105ca1ac417a839908ea243a1ccc1fb106508de17b82a50c062704157802f046e078c0f68b31015a02bc058880905ce33e42b28bd6846f) (q (ReplayFast.packedGroup 6 0x29e421b8171170614c405a8b9703c905be2a78a7902e2253a0b3c001032a059c3e9416b99f226fc058802f06ad059e31a8a350f8d04f66548816825f0a944ad89c1058e02b4017822501cd001e28587f903f22c42000c0011096074c00080071211048649987570dfe2c6c315410f85d61fb2003c32707f20004003890b0a760c9c1fc800110960a941a687c9027a001c4858a6f02a61e64416808f0e6a270443381f90e9a0514097818902ce05ac05c8465021e048205cc14515f2313c05c80670ba60fd4159416b80020c9c1a6842d0f91048616b81210229059e075833511ed0486090817d0d0619a2087c3f900021e641938007069a1f244858a6f105a212c0a9808f0e6a07e43a68145025e06242168327069a00043e480c305ae04f41fc8007121629bc416808f1096054c39a81f90e9a029c0fd89031382219c2f988b10f2e067c0b383370d6e1ae435d89330eae24f43448a550c56183408789e30ae215cc2bc859d072e1c8438f844d0c862f2c274867c82cf20b4047874d028a029c43382d912160c9c1a687c905ae22c43cb879911a209dc13c827f038624f4306857102ce05ac191807d04d6071c0b7816282cf1e5c468865502ce1a4411f41c38d3605f414380ef0ca9067e193834d00021f2406182d7027a0fe4003890b14de023c42582a502a61cd40fc874d028a07ec48189c110ce17cc45887970f3223445f082df01d60934120816102ee022c046819f066e1adc35c86bb12661d5c49e8689050e1efc315860d021e1c7c2b885730b39067e16b817d125226842a3867e82fb1a6c3358827052d059e458879711a2195408488a5050e2f2c27481d50d3d04f6000884b05fa220415282ff10ce0be44ad89c1058e00bc05681d70e9902ce571866a80bb070c3fb40498bce1fd2004c83503b21fd2000c32707f2001c000805d103202cc0048048822f113c15a405d864e0fe400380010166012402e804705d61fdc3d68837022e088c1538b5a822f0ad4111802f03ce182202ec32707f2001c059804900020a9402e84710fee088c15a802f03d21d1a02ec32707f2001c059804900020d343e9805d033a20dc152842b03f6244c15a8939017619ac4fc40f3854a255a02fc725106d01763e982d7103200260f6883680030c9c1fc80b3000e01241a6819500020c9c1fc80b3000e0124002c2d700070bc468581d11771000619383f9033e0c9c1fc80b300020bf443a830305fe11bc0038049085600141ef842b033a0bf443a82ff05f211bc0018009143a20ca004c2a503da0ad440687fd005e079c16481010e39000e215819d05fa21d415282ff05f2000c40e82c9058e03ac101811680070bf443a82a5056a079c00182f10011000e19582fd10ea0a9415a802f03f6079c02e81670005017617c8b77186a1cb2001c2fd10ea0a940f381fb056a00bc0ce842b165e0c0c18082f900060b2405686b502fa1cb2002c42b08de17cc37a87010dee1d5c3278929127a2c8c5b1888d0c1a0bc468580bb005e2e9c57d8a070816096c07983b50ae21922001c2ff10d9000619383f9033e0bc423785f3064e0fe4059800700920674215898b05da0f2c25688751a1602ec0178ba704b6097400181cd00be000402e870112be193c13c8a250279000e0f681e317390006215846f033a134417885f31a16097401780bb131612b41e5805f047a257c13c817d0002000c00287710ed2079c111885c84bb208c0f3800884b71fbc417808f1851091e1e286e881930fcc064423d8d7619b435c8929033a0b3a112c9c103ae2aa20cfc34d000e1f4c0598049032b0bc43d78bb91a16067c3d9416f829a05ba024c34d0f6a012404e885080932154237834d00920be417f82fd1072011c155863d032a2fac163884d040608544278bff10a106563da82fd008e0bfc41c82ab05f20b1c10182c901d61fec0ce842b022f0cac02a89828093215423785f3069a1ed40ce842b107e1dd44c584ab095a18f40ca822509a22fac426811700922142112c8550be6210c41f87750e021bdc360893d18d618343228850832b1ed40ca87fa841b0fcc080841e83b3023c2f341c381ba1d1a0cfc08f155101262f9898b095601242b98c2113a904f623785f30856195433a817d0dea1bdc494893d111a183409e85790ae211444bf417d88de17cc59c84d1022e25fc2b8836108b6183208bc579022e295a0b3c46f0be615cc2a2860d18621d4c31386fd17e502ce003809981320bc448f40998fea214c04c891f106a023c2f38d0a81332ee448f400782ce02cc003809902fa070c0cf82d703a7074c407419f833e074e0f6882c83870be417f82fd10ce06d602380398546180c513803905c1067e40780c1032231d419b86bb0cda27e20bec007012602ca09fc6850d0e24cc5ba8286822b18c419b4093812620b2086c227045e2cfc104897a820b030c05e8115021a042414b89870449026600389088127079c20d400782ce10ac059834d0126001c16982d701222704017809902a6039c056895b05f21a5c2548647138202b44ad82a3059609bc05880af0032180c1738cf90aca091c0f68ad3192e14a462a409985a60b5c037409196121ff2037c25f0ff21ff43ea81e7033e270201cc9c1015e00e202ec6bf0dfa0674082404b8cc62cfc14385c71825001e04980b3069a001c17c82ff05fa) (ReplayFast.packedGroup 6 0x5c402382eb133e1fdc60b824d054e009c3a34171854a20dc4cf82b501ae0bea02bc05710a2000417682f11066011c3f9806d854a023c036405780ae1fec00082f10faa0bb43fc8047054a073413f800680af015c074800107f20bb4023813502e20684426417185e200040b881a18ae603120b8c2a50fde20bc0478c4503f209fc396412f8e921d5449986c10d1e0cdc5ac818b03320a1c32a40fb938200bc12d80c5928e2fd204bc9c103f2079c614408d82e2046a02bc5f301d2000402b88070f820a04149854503ca235202bc27d01d2001400084bb00ae023417682f1008e025c06881b1115e206c04780c501ee11942a4803a81ef023c0b4816300ca051439d40d18fb2173c3eb40978ae60794159403b8be61834140881f0b2e1d243aa87510eae1b043478715066e16e45928097034200dc01d822c811b0bb417887b50f661ebc02382a5011e2aa40fc827f0e85015e074800105f20bf417f8047011a00d43b2877908860aac16482c701f603dc10c82170d6a022c0d48057026e03441788768811b0bf402382ff01d2001400082f1011a1edc41c88af0fb5023617e804705f20a042f983f9064e0aac09782af05920b1c0f280fb04060864045808d056615cc1618545057211e4235823a858720fc45787e084770c0418186550d220bf41408bb70b9a2bdc27387270e5215644d0823a857315cc30687550e9e1d4434786e30e0e1c5411685b9070a2eba159c84d115e1fba097c12f0f690a8602a822c80db01b40fc801f04ff005413f42939646259c59a40a5814a2f9c5c081f90e6e09fe0a2827f189e058c03380611372181c0a1427f8906124c0a1c2b30c0a006a074c0e90286206448e8919035a21c20a1c27d01d2050c428884f035a20e20a1c14304fd0a1615282b5044607ac08b427f85e21fcc419853b04460a9405281170569050e0a182f10fe220c45dc8d0b014a2e020a1c281035a14fc40e814303f621a2074c0e9103209f600187fa81d303a448c82f1109e09e64e08b8104eb079c41840e981d22474428826185e2097613087f283d31fcc0f5806d1381045e017801e81d303a4463804703d2215408583f9055620dc08b89c1005e079c07380ad15a507a61558281000a1c3c178825d03d214fc2f982ab0502206c0528ad301d610b402a826d18c627c43b1426d85f20cb4163864d024909765b487ef105e02940cfcc45138103a6074819f10a908fe07f88fa833f03a400088c7008e0aac0cf87b508860284424419f918e011c074881b05e21ed43ec808f018903a607489c0832f067c41b40e9800203a40cb80d301ae031c0f5872f05e21d1a0cbc1950fa503a61518c7708861ec43e987cf0f9a0b343e5400581d2001416b817d902e065c4294005800200140be825d10a905f6193800501d2042c16b87fb05a6024400080b5000a03a416b832705a602440be82ab17d105f619380e9000a213c16b87fb10a20b4c048800102fa21345fc8131886e2122002c001000a18d451a8ce300020c9c07480050c6a04c2002c0e9000208fc16b8005086e17b4001878116de1fda002c005120108fe16b81678006206209ac11b02e224ba098ca35192d03a600080e902ce04c409a88530d3208fa126c1b101a604da11fc3271a0d04d600080e902ce04c42218a79026908f6162883a826b00040b380e90262110c2538327047a04d411f82d1133e001a11fc327047a070e40e81f903ce1cfc0638d0a826304c43e8854f152a17b20b3c167047e210411f8167049a2144427832902ce08fc126800108862fe442681c310aa000412ec635146a2122126c95d0002110c10f8641000d08fe0b3832900021f343e88a950f9e129c5fc87d303861f2a0b3c0e9064e04c411e81671a0d08f664387fa82cf000422184a718ee04d4178816701a62e920b3c7db05a21f5209ac81905a221c2098c8c30f6d03a609a816701d200044298443094e215442480ff1436089405081310bb6293426985ea844b03140f4c2f10fb103160628cc081d304d4429800102ce110c2f5837b064e0abc1fc884901fe29c45068a0b09a612d42ed83f3026200944f482c9166203a41378321011e206a0f2c443125d074e31a89f4826b059c09a800103ca0c9c0e988ff064e074c22188e283cb0794000822505460c9c22185ed055e129c48c81e91201079600081e5044a0a8c0008443125e23ec05080d305e21fc20f2c00103ca089648b88ff087211820f2c2a300020c9c22182af0bda154c0f281e993d202846348217039507964e080d30b35074e151843901fe02840e989b119cd074e151843901fe028450582af1362072e06b80c706ad04d628c837b039604d4151816700020c9c48f87a90746074c47f80ff07e229c40dd82c9096a2dea0e9c43911fd072e0b3813519c1070e29b85730be60ccc26e413582ce000422184a70386087c09a80031201070e0008167088617b429a84a70a320a8c19481d3123a20642c9837b0396170c0f2862f0ebe1bb40e1851e83cb000422184a914e224020e5c2810b26000422184a703961d6c3af89290dda1c542db8901014227a450580bb04060f94291837d06fe101a0eac2f10fe5074e0b38001088617b428c855305e22e9a0e8c3a30fd5071e28c84ff0aa5070e13a8900833f267c5b0417d86661c3a0b3c7d102ce1ed205ac2150a9e))) (q (q (ReplayFast.packedGroup 6 0xfe42168055039a2fd434689ef024603ac50d83550236311204bc011014204fc3fb87d703f6025c2b980fa827f0b5c19382f10f02068450240a9885a152402a826c814300142ef8c9b05e209e2008c13f0b7a16fc2ef85e10152028400888531072213c42481d101fe10ec2b4892f0bda1b844258c61109a0dd4293842907ba0d841c181bd13d211942b5899880230284054813f0bc20fe4008886f041e21d4175881d0fb6079c1118d12802302840548327055e0e8c00888ff050e0fc413f4011827e02a405085df00210286054813f0bc2177c05088ff10a6245c43780ff0376085440b81cb02dd0286054813f0bc2177c19380a110aa20e4427884901fe10ec50d82250bb60ce432985eb0ac6107a050c0a9027e178405081c310e10286054813f0bbe0282054c13f0bc21edc3da87d10f8e05940548bfc80230fe40088875064e0abc15183a305d60662107c8af0022320c3bd83f08023336c2538010815316fc10780a910e9083e19382af137e1b1c4df80bb005e0fe43d780e70032040414a80b102d614a42928c5508420f3c2548427124a1f220e8c8530ff6213c107884882df087c19382a3014223fc48b86ef01fe06ec50d8219197204b6096832081430c9c15182af02de066406981d108760282112c2250141072e0e5811d123d072e19382af054a22bc0b781998fd61fc40cbc0ff0876286c2f680a1039606620b7c2f1032d05963e981950f69051e0b78164827f0ae4002802700021f443fa81b1092a20d442980d302d2058c0f38067027e051c12b8b1d13d904fe648813e857303d401387d110a620d40138d18856713c45798cec85270f9c32d42878fea0e8c429427f82a60bac45f8ccf054616d213ec42907fd06b62ef81ac8443198c110425b8b222fb2096c183025907de2a681f6849b180c562423b8a7a18a2113ca510db5084e1878a8083b310cc4e9419f86a21ffa0ccc43b18d105c61568a7681b310ec06c414f8bbe0f42048cb95012104c63018514805b0ef401640c585462d9201dcbcb057d0016013883510a607b4013891f004e246c0138817000a04c4013891118fe0312002c027102e04c40138005000212ec4708853122231fc3e8854505da0bc441a88750fea07641d181b1011e21bc17f803b08ca296409fc16900ca1d02036c2ed106601b44434131804e0dc208ec2f1032a27041d1899f01ae041626287d680af16142be8a16804f009c02b8001020a10dc5fc405780ae000431a8a35020904462ae84fc820b009c6718848816710b41b085431106140405e80c30ffd015e02b885100ae32d402b884d10aa009c00080b3109e04c453c40b38be614640598c630eb6268460a40b385fe0cac41c82ab0e1d015e01381ed00ae054c12f40578fae0bc441b402780ae00040138635162d015e00080270c6a015c059881b02262d344cd40f38c0633ea059c63503f602cc45f849505222ab430e86010b0228ca059c60301e502ae1518a77137e05ac2928ae880af015c00080270c6a02ac059804705d61fbc41784950522044c2958601192902ce30186190c2e310c2408c950afe20ba055c001004e18d41b080b30156011c17587f3106612541488113010e14ac3008ac28167000401386350222011c1758105092a02cc30e4105917e044c08e8619020a185a08ec5ff0c021f9a089c4910b0e1872088c6030c2e02ce2b580c4815710b430180ab0c321fcc23280c101662eb2064c05518c2042c31a80c9121e2134434890d050217a41518a3502e229dc35d8111066e06440cf40c98c6a0324089811d008e0bac3ed881d092a0a44295861d0c02161c55e411d8c06186430b8c43090233dc55e40c98c6a029402380c91035044e31a8a35138202ec0e688fc82230c9c15782a305f20bf416380470a4a05aa086c51918e10236046898e820b15fc24087e681e7185c30c8c430af6120451940e98f9e2a843db40c999661254148861d0b0e2d32052c81b05b2180c65b8213188615fc05240ab892a2b72052c481142d015e0008c67004d013e15287f1014a20c2013c3f9000203a402b8027026a244a013c057000200140748819004e215407981a110e2247414084bb01560cdc35b804f12661d5c02385fb139618b407588370952224c48080c9083d02ae02b891d1032000400280e9004e215407981a110e20a0447288c50f5606440c58199021a1a6c34f86a112522684325854505022d644f7819903160414117822702220474104810912fa19541f4888d0156112c1e1410d8a8a239446287ab021a011c18289cb154a1954089813f16b104362a288e5118a1eac16c810d0d0a1a1c3ab89a1047615d40a782f50c560b74358423b8a8a140c28485cb06d22cfa086cb59021907362a2842d06c22fd45008686809f06a43fb86bd0e2a0a042a28af70d761a240028b590d6e1d5c49988e5118a1eac0e68575106e248c0fc8227045e1d1c102804f014e2cfc084864313a212bc36c405d8fee032c02e41cd8d761a24140854516b21af438a88e5118a16e42a286b913421adc499836107c214042e58b3e83531aec3368bac8343247414083f9026a244c630842d00aa0d844f886e90e1a2b5c4e041718d1208ba079c855123a0a041fc82f905fa0bfc0238871054a256c163813501d6080c0798c6115260dca013c0570fa60004221805710aa) (ReplayFast.packedGroup 6 0x121c0a14029811a0c9c05080b3005223cc43780db0bc20d3421f804d123e03fc4df8ab4809b02cc0468029019223ca014c0b301420c9c05a8029019201341a685e119121f0c3fe404d8882036c0e987ad103231045fc8411009a04dc26c89f4809b016c61e4029816602d422080a1064e087c0688029009a04cc64140298882036c0e98871123a06b448c81e5127600a415a40d1816602d4064c0db1a1500a62ed8411082630f426c8029026d02d604680b301420c9c43185e1069a02d40e988f4816b2ee417888af01a102ce050808d0f8a1f4405987b1032a1f4c0648635014902ce05a87cd189a24bc3e387b307d6079c0598cae81ff038424d80e98822176c15a40b58466146407440a1811a02d405080ff11e6205c6588c2281ff02840468327023a184c47a81d3038903260ec87c6816b0a8c04680a1016a28ac47940b58142047404680b50192074c30988ef11d210ec67440c9811a047405080b511ea246406c8900816b0a8c61d821f064e14642ef834d13ea110c0e988f5074231da050c08d023a1f143e880a10fa502ce07180cf0e8502964c287c681430a8c61d8c4d0f8e0fac65287af05d61ee44df89590c06025e0ee8c9e811b0c9c04685df0bc2025c42987d111fe1ea448b886f01fe0a8c6198a1b03760b2465c821919c2247c1d183f10259025e0028851011a17842ef8005064e21b415782a30f9e23f40cb8914811b009c037c005123500462bc8500800b028403780010022042c193809710a6009c2ef85e11092213c41c8005016a08542a7858d109607dc14a83dd0b1e067442685430b3e09dc61b8c52800b000442980270022029400087fb10a6009c2ef884f0bc2001404b801107f218d404680c8814331ec037c0010142177c2f0884910a620e4427806f12aa29e2037c01101420004002860300de1f644298291014b188c42540a1804e0004429406f80de000442980270bbe178441c8059109d025e000800500220274424884b0ad2214a037c001000a214c01387fb0142212c31a80a4800301bc0008096815f1fd4111813c800300040028011004e16fc2f08c8919061ff42a78c27079e17b40c88867084e02ca037c06f012f0004108406f856e00040028011004e16fc2ef8097015e054c03740fb9026078c5c040af95ca02bc02c880f0faa10b4059c3dd159211c44b740af902607b441840978c6a15a42f4880d0a9e301a035c32705f20bf40da402385f20bfc42b8a27054a180c4df82e1005e02bc261400180d6004404b80010bc2219c529800500d6025c00085e110ce028419382f90046215a050c011085616fc14080c11592249437486250789025e035801105ae001404b85df0bc23224641886f079e152c064409780d6004416b8281000a182c08583f9004e21bc17f80970fea125409a8009137d025e17f801105ae0a04059406b8022025c050806b14a62422035c0a1012e01ac2ef891711fe0044002860b02160fe407d8101092a269c41a88d309b6134c10684c6820301ac0088005012e23fc2ef891701422ad407dc7a905020402050c06b012e177c48b88ff0546001400883f9064e0be417e88750c06045431f824d075501ae07d8001012e004416b8281000a182c08583f900d602843fa8495026b269c0c48ade814303d4035c06b012e1ea407d80010502001400880a10203045418f831d011604043fa8495034a04d2080c2d7016706440d4833680d703ec000809700220b5c14080050c16042c1fc8917016621d4035876305d61b043fa8337092a06244d340b3812e245c3d480fb000200140088603014202cc18f831d0116040409f87f5092a186c4ee84b3039d04fe30182d7032227940e486170c3612a426a820d19d9040600287a9122220d408087f5001212540d28b7e8203040400840b38166001209ac7f5106a00245bf40fb85fa21d407d82f90002025c00880050142045630182a305660a8c30181150fea125436b861b0abe27b41288834822b2444080c0c1039903ee17e8875000a0be405080b3812e180c10f81df02021482050c8ff012f001405085690022009c2ef809710ea0bf41758a530125028600880050546009c2ef809710ea0bf4050810b02e2328c1fb40a1980e15a45298904812f0c9c15782a305ae0a0410f89bf0176025c050856900720be405984f103d605aa059ca53039a240a050c9bf005e0c9c15785bf0546042c05581710e7217a465180ad0c6a1fac4ad88f715920be412340978c06301c4cb856905f224140ce842b022a03ac56981d705950016008810b064e00142ef85e1012e214c41c884f01421fec5c380b50c7902a62b9842d139a11e405940a1812e32d400285e1012e20e415580a100220b5c140821f000a177c04b884f10a621542de83f9085a188c2a48055109604d4426857306c21404382870d0e161c1c1f086c10da61cac19b83890b66062c2cb803c814300142f0809710720be416480eb00220b5c14080a8812f00142f08327012e3224641886f01421ff42a78b8710f618f2050c097000a17844388bb9002200142f0809710e20bc43ed82a5056a088c05d8cef039a21a204bc097123e2ee404b891f05e21fd447f88350012131c0808cfc812f0c9c04b80a1028e059a050c097000a000c64d4097812e231c43a40978142004409f80970446270406e80bb05ae)) (q (ReplayFast.packedGroup 6 0xc07f81d919c6008a013c0b9004607b44148005004e04f42ef80591229008e0018029021600e402d80230122202c21980ab01320322011c05b0072008c0018029021601ac219809701560324082837510a204fc42540c9886603c2055c4330c6a0f3c2468c09011a144204bc03900b6000c03584330052042c652809703f622fa04cc15d0209025e2b483eb01be33e45e084f106f501ae05c8029000600e402d856905ae008c0358875012e23c447582810a920f7409f819d0b3e0dd42c9811b11dd025e002813d05d607a2035c05505ae025c47888eb050215240354097864e0014013813d0bbe24540f582af09e205aa02dc05b0ff6016c00180390ede0244405809710ea10cc65282eb0fa9025e1f584330c060a9404b8cf88123001440a405b805200e4011800300b6026443a80ab10a2024421980f70cce02ec3c3884a815702ac2198ca501920bac3f940c980aa10cc6528ae505ae042c14083370d7619b4344810f085e04fc5d983751781026606480910866026442880f795ca0b5c14083370d7e1bf4425842f027e1ab41ba81328123318404888508193180c15280ab08660fac67c8a69012f025c65740ab98c20244487890711e2067416b8027027a0d842de89c116aa02ec327888a8123015416b8005050223ac035c19d1259016e01c8569000500e60118003005200e40358875101a016c424408d8ba617fc300808c80b723f4048805b0832152407b80e1138232ac055886480d7212430182a50832042c193805b00d632ac43280ab11f900e60118003005200e443a8849101a024416b805518c2032408a892c81ef015416b8ae5125a032614088fc8123016c1fb843d0522174c54740399092180c01c8bfb064e042c152806b012223dc47e8c6f101a067402a8281125902ae40681ad11f501ae4e082af15d2075c64f40399092042c1938147054a180c01c89c1063e0abc574802f15ce075c5988ad3040202ac5a185ed0c6a111a011c02900060bf443a80c9021601ac01180b90866037c2b480f1925e0dec5e040df87d610cc30182ab12b213c41bd80f7091a037a035c06b0005032630180c9004601ac05c843307d603c40ec40ff887a129a064c06b0046180c17f80b908660fac078809907d610cc41c87fb1096047442887d9019231841ee878706ea055409786f881330fac534860309360784066861b01323022078c6350c29026607884fb031d01ae424802380d6008a026c0e3019e1d02001c099009a000c42a81fb106d013e07180cf0e990136027804d01fd0476217884a820b0fac534832e81ff0c9c32940f787d629a4155837b00d225b45f286f1015a114c3038c09136a177427a8352809b013c0828029177210cc085884905e2013206fc3eb13b613cc55c404f820a000c0278bb903ea0bc440d811d0fb102ce2f08120809f2ee4082843d000602cc178804f0ff620e44978851035a213a027c13701fe013c07b80de81ff10f42a584f103f61f5c54783eb083209c207bc43d035a04d41f580fe81bf07ec3fc4091864e0b4c04840b3820a10f400182f116d21ddc40d80b30fb2270c24781a5011e037c07b40b38c0a181c059848b142d04ce2548be4820b000c5dc81050265051e641802711d104f60028c9d004d04ce42381fb1051041600282f110a20a143f940cd819a1042036c3c7079204b2001c06d0006041442a412f885e015433686cf17a6252c1c4410592ca03665b088368007000c426806d020a23e2001c06d064e0bb4178887501b204bc00187fb10361f6408e8444825f000c424411d811e1ddc21e811d07de07ba06cc2ed10ea0bc40368029064e036409e843307d629a40998433064e04bc3294143936a307209fc2811536287c4af412f87d610cc16b85f3026e2a3c63080ff05fe17843b487e10fae1f942b98281103e165c097860d08ca1dfc4da80cf098904f642482f1021604f4026c2a5064e20ac3f5808f01c20134661413d85e210f409a4137854a1a2c3ed413590561fac0478a8f07de330a06cc2ed10ea0bc4036832701b210cc1f58a69020a04ce40d87d9011e0474329410587d610cc1788327088a342c547896501c6041206cc2f101b201b2096c4cf17ee0e2a08ec48f12f2033620789b5019a0d4a08ac19d11ed04064278a790ff503fe4288a8f0fe5036642486af0fd50346219800e819310cc1f58c0280db01b405cc847000a2142036c06d064e02e42ef85e1019223bc0a3886281930014064891c81730344036c06d005202e447a88ed101623c447583dd18de15cc140893117e901b603680d10bbe016c21b8a7911de001448a40d1804e211c0f688288193087c001406d80da00a205cc005004e214448e85e104c221b2036c4bb017216f40648851123a01b40ea40c9800a23d4476880b0ae6232c28140b9804e211c46488a911ea23b440588f118de17cc2b98bf50d0a1a1c3ab89a1127a2bf462c860d06be0bc4414847d0fd211245da8a5505fe218a02dc8e9000a23f2014c02900b6214a019c03306a501be03788f28167174c3028607011b0dac207405b8052016c059808c816b02ec20b40b3864e02d41a680b310aa0c9c05a834d109218d44c240b58bbe1784424884f01b220e2059c81b17d20bc43ec81b101aa123c07b40a1909e0364424408d80520234423405b80521ed2026c0b90932) (ReplayFast.packedGroup 6 0x77e497800083bb146456a41db952e00020ecc5190f09075610c800083a7085c00041d18a32154a0e7c54b000107362a780008397146410e41c98a6600020e2c52d0001070e29780008377149400041a589e2000209ec975000100e601c87a9027a10dc3ca413d802e003400a813900721ea431d85ea807300e41dd83bf0f52020c0408079034a04f44c941a98f5201140218c92834b1e9401c8017001a00543a681a5035206ec3d685870ee506ee3ce860b168216243b781ed0eed06a601c85850ee506963d48767035206920dcc361085211bc4e689ab080506961ce8081008a010425b81ba827b04f43ca4039802e003400a81390f2a1ea40d2876f002e003400a81b10f4a0e7c1ce808301020114021803f0082168425b8a0f17062f9421d80010ed600e42c981b90bca08d414687728373005c006801503621d343d283dd034a1dbc3d48beb0f3a286411d872f0ae631b43d641b18f521e540118a370f05069600b800d002a04e43d2839f073a020c2d087a90362069451b8794834b1e8404084b7034a1e520d8c1b103721d9a0ddc4230f2906c63d4815b002e003400a82d503621e743ca81bb086610dc3b5874d138a2e9c3bb41bb8f521e540408045008228dc50741b98f520204022803f008226bc25b83d30f2906c60ad820b180a1c444d087190d461ea4041808100f21bfc52e8131182a1eb20d6c535008a010c2a085470f422fc43ce41a988761e520d2c04500860104522415b82b61dda0b2c017002a003409c415b8ef600340628c3a8273008c39e40b5816a0e32034c3eb00d103d63a9870b01e9044e0cd818d0b9904461838aaf060a00f454d40fb868e0d0414789ac817f180c31b86188003000442740a783660594120815b04b1025e1f584350821000600081a480d717ec4c04001800224340fd8830800320c40d688ef122e025c000891903522e8448283310dc61be45c789148003245c0d481ad11de04e404b815303ce13fc085800101f621ac46c879f0c6e044c482819311f617a429a836106621b7c37486e50c9e24ac0888603036207b43ee8885075a204c053813b00d60b5405f41118c6e186430b8c430942044422984550bba03c41548a148227044c0d886190c2e12042bf8a90836318042ff8a90835b25943ee41a98f9a06a441841a18ad62f8a000c001121a06843e6899f1a05068648b8ba3000206840dd890d11de245407d886b03ea2f6c4094001906207b441880010f9a06a64cf87dc8003245c4188001012d04e62158ba2812f06a43f84001902603ec43582d5021620c40dd88ef012e1e840a981ad037623bc04b807d010a0a240e08001067d025e1a0809704ea25943d0873701c60ad468180330bb6243420a841308ca1354482891711b222e43cf89150c6e110448c81fd0f99025e04b81391219068648687f10446340a09cc1a11061025e4778341067a06c448c81b9122e09dc07d886b00022454482809710260a3441840978ae611ec2f9860d0ea21c543a787070e921d5c3a988d911721e7c62e82bb16be30c457b85b90b2e0f8c1ed8c131566002c3618139012d06e63f88223037106f62388a2e836318dc48b41ad928211d448240fb922e06940dd88ef035a000407d8904835b06ec15182b5005e17a42f581ad0362054c07380ad059608c456541b18bd20a8c15a87a10fe22e044d281eb0aa503ee0dd88ef05460ad431b8915123217cc0d887f101f62e041d1821f03d61f344868791085615cc5c441b1837a267c0d8823f159506f60a98637123206ec15182b5005e039c05689bb05de22120ddc96503731f7441840018c7622740008914836b1c1c0cf41b183e6078c39b41ad85460ad44cf802f02561cdc0f18aca8353088c3ee41a5804622720d0c1fb109d067e2b98aea833b09ec14182e481f30fcc07c842083330d1c19f81b91359009601289ce825304a40568bd4832f11ec306875301821b9c205412580a2066c09240f78a8e2dd44d08929127222cc05e80f6832b030c52441918a820a820a8c17902a1052e0a582b4831f1c24306418b850609ec4bf41719042267c4b4416f874224ea0b6cac10fd1059e24289d882cb06cc1208bdc804f0a8c0138ae882bb187430c86011495052e41e8147805e033c39e81e7104104fe1ce83a90b1504f62198c08826f24dc49985930a7e082c4a2413580461e2441a413383ae076c163412f84a2229c30b400f886625345fc8c7d001d04862b988ec823b23ac08ac43311ed043e2448a1681ff03745ce40f788da119c200806a81eb18342e1850281e30dec21240df88da2992013c027043901fe03f838881930f9c20240b982da052a055c8cd115a1e4c4bf4099985e203a04bc5f508d60a4a048cb230be62392037c6010035016602c806b833e141202dc60510ed01662358b7080730054006874280532594263402785462ba4042826f15ce256a011c02310a6000e0148023004e000c19380391a221fd201cc3270006008c0138029106a03d430182a5197a12144d9849b048a259414c4029804601ba013c003004e008c3d480290216246c00288f30ab612342188143081e00e4556808d09ea0dac43084b309621d6201cc023004e000c48d80050ab623cc2188a8f0fea12342078a390776186c30180f4804f23fc011c0030046009c01c856903b100e642480270046)))) (q (q (ReplayFast.packedGroup 6 0xe2a036c8e110860e4c1c8838f00ea01cc03880330f82177c055843303de201c02a829504be238442180330f8210bc1c98391071e01d4039807107960a8c2f6868b0a6a2c2c0c9806c852b178442f425f84be070e47082430385097e0af88e084830fac4b1415f847e17aa001c1c30006233411888e1025b09042f5411d84a21872001c11d0f82210c0018023112223341e388e10c6e2fac4c288d51192286412f411d9086000c0f1899f03e61bca001c807025a047446683c911c2237401188910c6e27f43e08a9b0d961d5c00183cb160104b62a08002823b238400185c30b7604743888929119a17142f88843004617ec44888790c6e18644df89850bd6119405d88c9084e1012001c00307960f241e388e10046224431b81e10bd628a440384270a6a2374149815f119224ec3e08055173204b413b8189068d057e1e683c9078e0d840af83870ad627cc366846512710a4e12088cc80070e4c0388075071e0e44039879b0006224447082918c6e04f2001c003108500562f0801481eb15cc07a41e583ca0732082c42f020904962178124812705e4049406b8bc201aa0e0c4bb03810a2e25d84a4850f12ec25042858976127a140c4bb088d09fe25d84b684f312ec25c41bf8976128a010c1bf004106ae0d5802084eb120c010427189020082136c47f004109a626b802084c710c401042618916008212bc493004109462488020849b123c0104247891a0082122c4430041090e31d8020848310dc010423f887a00820dbc1b7004108d631a8020846318e4010422587960f34112409196ce1bd43ab809082bb057446a42258d961d5c62341e5879a0f241e385350aa2237446a857309ca143a0e1c0231121067e31b8bea82bb0f341e483c709ca14e41b08bce823b0f241e6851c822b1bf44fd40b981723042059c309016503c600081a302ca048418a833e81330d8420485c9033d024e0bb8a848043212c010890880d30834027c1df1892046a010c0210f92267c027874d03ce20b2027c1f9105900ce4cf80db08820ad42ed82a70066104a010cb3d009e23ac011889901260084483404f905a079c08a8069009e32bc1f588f680d30fe408e88f703be13e403440938126008c44c40939212242c31b815d1212242c31b85eb01261fb43e481c311d60304213809908ca242448586370bd214d40788551039a240c272836108161b94495850481e31f240e18909121618dc22385e9101e079402a853501261fb447580c1084e0264232802f01ce02b405880f112060d8420589070dbe1b943ab86d112560e341c48ac70a0a28242d283750b86254c21240f18c6e04f4078845314be12dc0c3834083cb02640498c2d109624244858637056a175415382a90c2e310c3a6851303f2162a0e1c11512110266484890b0c6e0262049c84b02a6024a0d8c60318320c4c4f08341051606c20dcc3e10079026630c85ff013220b20aec9fd11ed02660ae808713e618643a6858700dd00860dc842d0be615cc1b0819710961c2c36987ed085a0d842a1809900aa0e341f087ed044602643818933116223440e189c1056a219c15282a70bc20b54023801500422a920e1c73503ce2e7a0dcc5731411066641e8a37109505be4fd8bf7153504160288a4680d310cc1f5810500d205bc31040a38682098c0bb80a3006903ee0008199034e0482047c0190486023c14c4001800203ea0d9c0011175029e00080a682df00040b74033800200ca0ccc0010331033600080cc828700040a1416b800205aa044c001011106c6000888e835b0004521418f8002307208cc0010231059600081b282b700045e6414d800228c2090c0011425022e0008358810700041d2408180020e9a03cc00106ad0116000814c808700041cd40418002284201fc001135100e600089ac806b00040454017824223c200ac0010bf60c2414d835706b20d5449987570dfe272c4f3820301d6072439c84250b1e12a4319400d88de150c1b08573037217142e4818e800300fc00087a9002e0054006804100461cf40d8874d0f4a00e41ee85510e5a00d40ad82b70106020403c80450bca164c39c8bc1132608ec2b585730e8e1c6c65b8325149d010600b800d002a1ea40d6803f802e003400a81b1010201140208a0f0e7100e600b8015001a05940008043007e08d4146871a806b00043d48083008a010c0e681e5038615842d040018002003400b80150e721ea40228041086625b2000c00d002e005438e80390106020403c8993006a0dbc09c81b10f5202040228017001a010400a80010e861ce421d8a0e8003005c00680150f5218dc3a385f303621d34237815b0bc2007c1ee8429010201140208b410e5a000439c8593131a283c25485e5084a175c2b5821992d62e2a01ac017001a005401a82190e8508764fe873884331ea40d685eb0f5106b621d8738806b003400b80150e76003400b80150e3a00d40fd871a806b005c00a800d00f2020c04089930e5a007c0068015002e06c43a6836100aa06b4215878b006a06a61ee838d01ee1b32000c79d03520002013c519004d03c628c80f0816702cc00040698a3201a208dc11b0001085e6558000842b286c0004211981a0002107cc8f000108363e180008403239c00041f78a3209a20f7ca79000102de05b800083d3146463141e5970600020f0cb870001) (q (ReplayFast.packedGroup 6 0xcc40d40cf826a20da034c069106a033c2a8882f18fa14d4011882101ca090c0ce40f1930a20aa072c8330b26177c1ee882b087601e441b8573001a17cc4148abf178d033e41a80cf026a03c2067c83501ca20dc06780ed1052253441540f1993220aa067c82f106a0f544154069906a033c034882e819f20d41068829039a0394067883701db003441940e5906a09142f780db848601c2067c13503c220d2055c26311fd026e4da80e5082101e631b85ea806300c40ad403b87de01e2005cbcb00760af40768205001501ae0e781a50389012e0bc81c08073271c4b38ace8027004c41440178b160ea4143401391e6004c01c88f503f6005a01cc023112a079c04d8ac10fd2024c3e280bb11e2004c2b5803910fa187430b85ff0c0211942ea878d0bd609440fc819301f61dac43180ad029a018c14785fc8027012c046801303da202a009c8f303ce024c3e2809b015600e410f82d510c60a8c2f4814d03f21dac05880ad12b60b2c2fe803f063204740dd809f002609642b38248809723cc01c887d0f1e22a42fd8023112a079c47880930f8a03c413b8289051a0484405804b029a0d0443182f90536178410985e90a6a207c2c8809b017623a4096806b0ce605b2035c6690cde1d5c38a806b157616e204dc1e701b60ad2025c27711e217ec3c788a9031200fc0b281ab02ee1fa44ad8863053617841098309170a04f42f588ed18c2109c02a83dd0b721c1439387330e620d9449987570c9e1bf402580cf13f6055c04d40f18046225447981e701261f1447880ab007221f41a3818903f21dac1548223056a1fa405d82ef11ea187430b846508ae17fc2f5878d04d2018c07d886280c70e7c19f831900c6010206dc1f905521daa055c0ab11ea036c07885870afe1e34300861908aa09c4097803903ce07e43b582a903da0ad412a80ad004622541a3833f02f2070403e86590596177408e81ba81f7109c18489fb0dea1c043ab864f159e033c0f0880a81e317a447940db83ce024a055c1e701563432067c2d513ed02ae01c887d04460bbc3f4409383f2267c3b5403991e2008c44a80fb0f8a07ec07887e9004622540678317024202ac4768023112a024c43182a503da0ad4405803901760b5423b88db01e9033e011889500020cfc125812102ea0b7a049c31300020cfc049812081570a9447a80ab0c0232dc54c8459049e0b9a05bc1ab004200d2055c8f50c0623d430b8c430afe1e32046c023112900e6000833f004200e200dc45f04fd004e15185dc800b182c011800503ea036a002c3710046001404686010bfe174c2ea829903fe07ac0fd801310022c0c31b82b50bd604f427c801a80270a640fd83710046001404685d50ba202ac067889f02e22d242a487bb00aa10b400981cf0236145c1ba841906b60e2436a868f14c608a45ca8203016e17b2009c37100460a6406781710f76227c2a481fb1692180c023801310b2077444b40cf853207ac0fd81ff06e2001404686010bfe174c2ea8637056a04f42f584f91466006e021801b133e02b4140842504fe061c067817b067902ae14c81eb03fe180c1b880470046001404686010bfe182c3c68c1f0ed631b44cf813d0f8a02ac478886305430b545c24299811a211c011883d06e200144f98637169a1fec4288c6d04a21f6442489fd0f6a02744e242958f9e27f447e42938f6606764fe882a8007000c0ce418b8006062a07bc00301ed0166001805884bf000c49340a9800602a20fec00303f904260018108844b000c1a74173800605ca0f2c003168d076600186c28387000c36e41a9800619720ccc003151105760018a40823b075c0e5401b84620472009c29b0612082c16a8ab0800b17fc30084ff16a6144c2c0801b00260074046878d000a1cf45768a2919d9036e4c88beb10a5034e4fe884880a70664424403d86160c341ee8387071a014c01e40cf810a22da046c5ff0c020dac2e980d302ba125c20a808d10a607ac0678042811b057424b808d01b6144c2f2861c82bb17fc300836b01a6036c28985d500360074011873d142e057430e89b3056a10342f5415d8c6e237a06dc5ff0c020dac2e885170c1e17a44ee40d38c0217fc2e9802f0026125c20a40ab938207642e04091800620bc2a2877119e601540d4407581a61ecc215815300e62da44178637106e08e42b98545171101ce06580dd00e2008c678407180462082036c1f51329000e470806d1192000c472807100e6070c2378429012101ce5d5807101b614d403688c9000623941e483c70156201c039846f16ce1be436788cd071627f402a87c080e301c40e18073852617aa038c5bf01b6210c00188e500da23241c98391071e01d4039807107960f1c237842916ce13ac37b836112521e6c51f81cf0176178c4e0885e81b7210c00188e500da23241c98391071e01d4039807107960f1c2f481c308de10a45b386f71252036c2dd85bf19161d2c2758a3f0f3615ac1ad80bb161e145a06dc5e9000623942f9806d1192000c47283cb079a0f1c0e1846f08522632055c06d119207845f5815c80db2334470884304be01b421780330f8101b6470843307d6210c12f83c9078e01b406d8971012e104c29a846506b628845b3406d91c210cc036800311ca1f04055880703ca17b2055c8e1086601b402a8961000623941e483c7044a) (ReplayFast.packedGroup 6 0x77c5fc810306f207dc5f2801b05d209fa035c84900d61b2c219803103be2fe409b87fa80d710bc08582b7012a2a6c3fd80b3109213e438b835b00d5025608582b706ea02543fd884908662fe406840b3969e07ba04ac3dd085e042c15b80550a920e341ad884900d710cc1f58b5680170adc011883f0eea014c005899110a20034426806b0ff602cc334866f026e1b4454e821680d707c4007400b80a621d4011883d00161fec5f58089109a1f6458688508017014c216883f0eea0154059866f0da2002c1b08547071a0f74428400b8eea20fc02980b30cda1be433786d10c9619a449b842d109a002c035854910a101ae10f82b7020a0dd410b87bf041625140c886270129002e4268775107e014c059866b125219a43ab8875085a01ac0058363032a2f0c2328add10a9002e3ba883f00a602cc3348757109a01ac33786d10cd624a43368055085a1784005830f062202d40d483b90d92082c1bb89eb10a1002e2f082bf052e0894005829f053a08240b98ac915f6190c33b814080d7178406180bd016a0afc14b87bf0b8e080c084806b095a2efa05ac5e10622079408484e08167015421685e1024a048c5b680c3017a042414b80b3058102861b085f30ae6273430685c9036a1d3a03fc0550a8610b453f81b90719014e0118052806302e442680d510a215cc2a180970f6a20fc3ba800d108e17cc06481fd08e611a401888390bc20404232809d07ba20fc3ba805500fe02840898bc68063213406a80970f6a20fc3ba88510ae617cc0068847019207f423484770fb211cc232809d07ba150c0f787fb00aa01fc050818d03361734424850d07d61dfc60482f9019a00c40e982c68143015421783dd0d5a1c0437c864f0d9e02d4445407f88ca10bc254884909820fac5f2841f18120dd4075835b00fd025e42680970bd6035442880b9001a211c2b985f30192028204bc0d3012e02e612180b8812f213406980d510a2003442385730c16033c57085f3019207bc3fd80db109217cc41c85e1001a211c1ee85730a86025c1f5841f01fa037c232860d0ea21d4c38a86fd0b62298431382771752133206fc3eb082204a400781210679036e03d827904fe0e74229824080f701ec0d381850049033e06780d301ab008c4c840cf85f220e44268023107a034c12188510bc217cc2b9800d108e03240f787fb1092025e00688470ae617cc41f8775019e1d6c49e860d08ca11dc04b80d50fb1033e1ee85730a8617cc3158a550b2e12a425584ad17ca0dd40678a7d06be11cc306874f0e0e1422067ca55095a12ac2f9862b0b2e1ca4395893d0d9e183423984bd18720882064c8511716212439383eb145902e6011883c81672f2c0f2403586820d1c32c818304ca00d2051c1ed001d024610f81b10c6e05f203bc42f0fa101d62fd80b28037060400d405989ea0ac42ee401180220162038c0050c3101b6051833e80d305dc01a402f855a2a0a007c835103600bc40e8833012220dc06d8069021601c416a87f900da20a4007882a80db00340364071903620d404880db106e01c43eb807508ca11bc41480e10efe20aa03ac091106e20cc40d80db00e201d441785730fae00bc40e85e10be601a441187710c1a1d243aa874f0ea61d5c32786e30e0e1bf403b8b9d054e078c34582b50ff220a405d85450856037c0648b9115fa02e458f4077812220dc40d80db00e201d441785f3106615cc3068749126e00bc40e806910461dc40f987f9029e07f203ac7d710362e940f580fe80e301c403480db0326024441b8477106604543a9407181b6024441b8477103617cc419806905de183443a8573054a20bc15a81eb00da047407687f8805f206c048883700ee20d406788290be6036c4e0802f00ea088c003402f80d2042c0678071138200bc04888370fae039c072c2ef015a26ec43a40cf812220dc40d82a313821a2c08e87d703ae0bc417789a3104101de4198091106e036c41a8077105e00340724077906a01dc5f587f880ef20d440d80f1019e33cc09e835d06c603ec2a4806901b60f742178ba503d604d40de8076826b036c048883708de01a441187710dea1bdc49b89291112223457d84050ade05742df825f040e26da07dc0f11036033c05d8ba519e503c640d854900d2015406d83dd085e024441b838d0d9a24a4067800d178620bc05d8ba481cb03c441440cf905203c441a40918c16033c41a80db00d20394417881b01221f5c07d87f903c2078c171811d10520cc4372892b18a104764b280e30e3503ee03480db01221f5c41a80e5105e182c0678055106617ac08e80fa80970cfc1a386590095047623880c11339024640d80e501b601a408e87f9085e04d40708829012220ca09ac06901b6206c08e87f9085e039430580cf056a17544bb861716f220a40488acc823b054c0f181f3173903ee41484331055039641a860b019e03942f440ed938a20a2072c00519f5036e41a8b9f00e101a641a80fb01b603ec41980cf01ca20a43d980690ff220d401180ed105e013c2f9846f10461dc42ef8593023a15dc2b7882b09f210a41ee843b131a12a42558c0b0846107453881c3168a03ac1f2881d0d661c9c3948731041604be49989290dfa0b1451f815505e504762f9821881db03ec06780e501da20a200bc0bf02620efc00b40fb852620d2072c7b3106a))) (q (q (ReplayFast.packedGroup 6 0x1e003800e8127024c007409b8366003a047c08f001d0006000800e805300a4007405b80b6003a04bca4f001d0256113800e810f021c007406180c2003a048c255001d02262bf800e80cb01940074085851a003a03ec249001d019e033800e80f7161c007407791e224740228059009e01dc436807d00f621d203ec313137626fc09980ad022d01ee177825c80ef003c03b82b503f20aa411b4077921e00e440a800f047201dc3f987cf00f30b5423a40459236011402c406d8626146c03689ba80ef267c0fc812680c7075405b404b89c61baa022c243025a23f2018c03116fa2b3201cc0a310a100c663686170bfe18045a84005800a186401887230efa1eca018c5e9000a00c401e803901e6005a01cc0630f6e1ee418480310f9e17a429a80050c2e15ac1ee8039052204fc031800516f2185c0188255009500f630c8c43050d005e00b8131017e07e42c3824f008a0a1a002c00f1556161c3e780050f620a3401e89f30fa100f655585870c0617fc01886110e460f04539824900fa021413581c10685001655585870bfe00c4002842900ee1f140b389f2800b1f1c00280790fa100160028aab0b0e180c3dc8063046600f451487d0807b1f2c2a28031043e07442aa89f3086611943e2893906c21b343ad803c80c700c43e8808b011201ec03c8291084e1f3c3e580950baa180c55580970f8a0a04048800f0ad6018c144828f0231025e04580a4812b1f44045808900f61f3c03c82910f96109c4a48091014a1f12048c03107ba022c504870b001e1bf40d9814d0f5e062462d408b8c6e01ea044c0890f9600d601a800e81131f442f481c70fa21f3c01880230f7618dc03c819f012207843e5859307ba1f1c21987c5047615ac4a4800f15560a34031403180621f4203dc0230f7500c611a803080e3079c007406b8046226a02cc023113d011e31b82d502160adc02b85e90bd602ec29a88fd0832015402c85d10bfe180c023806b1906109c16a86850d0e1a344998929134227bc3698111151608fc474406b845608bc101827703922bbc19f40598c32310c30b840d050209c4551857f1055015e15a82a70552330a029c1f9001d013e0fd800e806b00144cd4033801a1f2a012c1710f7500564b28138800f11940f38025048600d4019896503f207ec0038b610086020400f872d01061d0c2b985f30516183435785a3171a1d2402382d5002900d60f38035037d0096012804f00a606fc13485ea80a7079c0db8035844607e401a4025804a013e4c284f6804b0d041a3812102fe079c01281bf0446014c06e80358086020c1424025829a00940f38347051a0a2410d8341024205fc0008047025a219401a8b0504460b54027805301ba022c0408355170a099c0e4405384a60582027c1f9003d00d63f58c57120100961a08347000200d40df8024806b04840f382231552094c0a84025800200d41a28347051a0094018c12d0f8d00961228024805f214c001c00310a1006e0a6800e8007014c00187b5109210ec04b8bf900061ed401788490876025c27c80f9003617cc011883d0ff600c44238be507d605644b684a900f60db441c80eb160209fc39d820b0ec611743518059047900c600187b5005e212421d85930bbe13e400d85f307ba008c41f8775085211bc4c684a9095629c4211841d107203ac1f2820b07ae15dc2b78c0b03862d1435987270e5204bc398402f8036000c3da802f00d61104423804f001a2132017c01b00061ed409e893b109a0034423401b8046000c3da899101a5000e1ee8023107a00bc3ec800300ae1fec00d8855132207840d6853d05f200e42b5861718da2d3200dc01b108e015c01887fa80af000c2fd801b108e027421783dd107e1dd402a854900ae11bc006884d00e20dd408d85df0b262634044838d06ba0d8c04a86f70e522e445c585950135025623783dd085e177c2c9898d095612b4494893d111a18342b7818b04be081c04a408988de17ec36586cd0d9e1d5c49e86f906162dac3068b91013501c6237842f153605bc36686cf031a24f437c872b16d6183443f856f04b612ac0c58b4480af00bc3ec802310aa264402b884d063600140388c43021d015e2a480550036211c21783dd0eea0d841c680f70d99000e01787d9004620f443a800310aa264405f8603093a122450b800b8efa003a001c8750036211c04e8057107202243fd8549085e0f7441f877508de00344268003012a082c0e781db0d3e1bec372800b172206540cc40038036211c43a809d00ae20e404487fb005e10bc011883f0eea0a0c13d80a7001603bc00186b105e5029e23785f30d361a8449e86fd16d6183443f809b8ade2aca02bc0890ff6008c41e802f0fb2006c423809d107e1dd44dd83130a361f8c101806d13220034426809504ee0cf40078057014d025623785f30a920154217822d0d0e1a34344893d0dfa1cac5b5860d04b62d12044c023107a00bc3ec80891322006c4238031801a2482017c01b108e02741ee89c5143224843fd401b909210bc08583dd08660fac04a801b107617ec4c28031016620e40ef84f90bbe164c5f2896d095206144c6827f08ca117404d802f019902ce2fd809d13960c2434e875d03d2077a04ac43301d625b427c85eb00d7077c018401b88660274011883d130a01ac0188839062626ec28d82ab129a) (ReplayFast.packedGroup 6 0x4621683610a8a004200cc01f015d0006011802d003e004c0008018804300940078037007600cc01a89ed00621d0200cc875008a0a6c00c801d0be6084c5c2801b0a8a087c2f087a711821f442aa8361085a0284235802100720c1c34d80119252268400880a880432e1400d8545053617842f986cb0d9a1b4c03a801100950066011802d003e004c00c8816802f008c0168313055611ec00d806d00ba146c10188ff17fe005a00fc003003a1f4400f80c108f617cc00d80450c1a1d3c37187070131007e3058c7e803b008c0168005805e001446b891e802f0254010801e801b011c02d802f002e010c002800d00a602ac61e802b009a09b4130803100390176121891a80b7000c02d40318c0a00c2015c0e901c601c401540178026005a02dc91f0462057c1238ab6800f001c0174057800a001c3e84047804600b602b88a08023268449485c907d233d4008401b909a001448840178036005c023802d00490166019805a80af001441e400f82c6003a028c257001d00fe13a800e807b0184007403b80ca003a01bc067001d00d60a4800e8067051400740318562023a014c005005100260028008805700ec0c7400d854a0032013c0050a4100960b4800e800f014c4cf8071000d007e16382c903aa01a200dc0e1001d00660428346802f09340074015812a041a009c1b7001f000c3fa400d87da015a005c40118b1000e0028002800f1d04002c017000e01c400280d7018e0872002c019001e005400580070026006c3e78005001a1f4a00ac00f00e2005c02780530f96031c396400f802a002c003801306c217a429a810b00e2005c05d801b00a6028c00f89ff04fa1b9437b875b1256141428484e30b7a0d44273800f007e00c2007c42b02d6003c43a899d10fe0c2c2ba803700a22aca00fc01b0216002c00380190bd60a042f480710026005c232846f006202fc01386190056026c11181a316fa174c094835504fe109200ac01b002e0064038804f188a064c0058007002611c405d890f002a21d4051806d102200f443440158016001c009804f0036005c00c8071188a11c421580bb121e064c4fd86f71252102c1ae87010c9e1bd43ab8153116a042c2f582810bd204ec00f8201002a01540b782d5023e0dd41bb886901d61b1415185c10592076462a82f90b22272200fc1d1159e0be404b40198046006c00c88a30016001c00f804f1135007e44f800d0025006600580070026008c00d889f004a00d444d801700e6007a003c00b003600640118033000e017c046889f15b21f7c0278b0d00d5001e019800b0046006400d863700ee001c4318c1f1856028c3f4804f1016064c23b88ed022a03d2003c637001601dc00c800710e2006c027800d10d1001e31b800b00ee01c4003805d002e006c15180a3009e014c02c8747015a26ec19d802a80b3003439680e5188900ce02e800b00361f1404580590fa6013c019405f8046216202ec10b00be18dc02e405f802e031c06c801701ae031c005801b009e01dc038806301250066005801b0032013c03880530046009431b807700be267c049874700c70034396405f8f8a00cc3e9405d8046009202cc08b00ed007e58687de80330064029801e80870bbc43a4019802e02ec005801b019600643f48193011a0c9c4788c1f014611dc405803d85aa005200cc03d0032010c31b805e8087013c03540198016182c03b801b007a005c00c804f00b22f6c622403d8046005c065801b007a30941ee8a190fbe18dc3fb403d8036002c305800d00ed007e08580170016006c0738071158201cc215801f0c6e1d1c237804f01421cb200bc00b003601c45d282b500a60aa43b5872d00ba005c15a82a900a601c40318743008602041aa8083018a0b8c38e85d50bb226fc43a800b003618dc01e861716a202441a3833f02ca09bc13982a10391018e00b807100a62e9415a82a90e5a020c2ea800b0036018c31b803d0c2e06bc048834680c71dac02ec747001a007a02cc04f0146204200bc02300e2014c00b4047808e105200ac9fb177a222a005c00b00e2014c00a400b80b218dc005898500ba121424b8aa280bb016431b807112ca2614043873880b3014c038804700ba001c4b2805880bb011c0278023112e051c2198cae80b3050c219873880af174c029808f0075011e0388053007500fe2b9807680631f4c3c0805c803700c42f58031048a006c02c812d007e13fc2f480570146018c3e3880d1202074402340638be600c411f8013048a109c038812d007e01142b987c706c2065c3f582231941006e018812d0bd609144328059006204b44e080a3003501660188023153e17aa01fc031025a013c47c400b8bfe002a013c08713e61864073807b011201ba00dc07100620a8c00d802700c62ba2018c243006221d41528023007e052c44a403f846a090c01188a30be600c443a80a31002009402c804f137e01ac05d80730ae61f7c23d80f50c1a1b9c3a78707151500c601182350486228c01882ef00e61f7a01cc36100fd00c6011805300e2090c00bc9890e79003e00780310fe5003e1fc891b00b200e440a815308e200d44878017001e21b415189c1017601e42e08ad1015a02c400d82cb059200fc2fe826f013e072c10881a100f901e64e085eb007204ac389810d0429003e48d8035121e0a5401c80791029)) (q (ReplayFast.packedGroup 3 0xb4004800b001d00060038003004600b400f801902fa0074000800f8fa217cc305801b18fe18343a786e30e0e10b45d74001800221bc0be801d003e00bc005c7d10c16006c48d8c7f0a8a003c36f870300160d842168882801f21d43e88757085a006c011802d12360a8c2358465043e1e9c46087d10be6004c2aa805500221b3453f8375001e2b3c47f82f90129003e151820f00920094007803d00820052000c01f004600b40008019805e002600982a500120084028803f13da01640134001805e21d400e8023005a000402e87a711821f4400c829b0be6084c5c285e1003610b4050846b00221a6c36683070071) (ReplayFast.packedGroup 2 0xbc0278001005200ba000c0050006246c003800100122c3400d4009805e01c402482b50552009a003c057005d00060068001000b000c47940018006008c016800502fa001c3e8800105aa21bc00480170085002600080070fa20b5443788530046))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2299438 : (runProg 6 (evenMask 217) (s2299438,get4 s2299438 0) p2299438).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h22 h26 h30 h36 h43 h58 h60 h63 h64 h82 h92 h100 h120 h122 h123
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2299438 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3984,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u82 Z913 82),Z2135,(R u121 Z3137 121)⟩,⟨⟨(R u71 Z327 71),Z4058,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1200,Z2358,Z3483⟩,⟨⟨Z535,(R Z4145 u43 43),Z535,Z535⟩,(R u63 Z1562 63),(R Z2562 u58 58),Z3764⟩,⟨(R u71 Z746 71),(R u36 Z1831 36),Z2796,Z3909⟩⟩,⟨⟨⟨Z35,(R Z4002 u22 22),Z35,Z35⟩,Z976,(R Z2220 u123 123),(R u63 Z3227 63)⟩,⟨⟨(R u71 Z365 71),(R Z4076 u60 60),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u57 Z1253 57),Z2377,Z3578⟩,⟨Z569,(R Z1603 u127 127),Z2618,Z3821⟩,⟨Z780,(R u101 Z1895 101),(R (R Z2856 u120 120) u127 127),Z3930⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4021 u26 26),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1051,Z2265,Z3319⟩,⟨⟨Z453,(R Z4097 u60 60),Z453,Z453⟩,Z1365,Z2439,Z3619⟩,⟨(R Z624 u5 5),(R (R Z1655 u92 92) u94 94),(R u36 Z2657 36),Z3854⟩,⟨Z806,(R u101 Z1940 101),(R u57 Z2922 57),Z3949⟩⟩,⟨⟨⟨Z287,Z4040,Z287,Z287⟩,(R u7 Z1148 7),(R u101 Z2320 101),Z3408⟩,⟨⟨Z485,(R Z4126 u60 60),Z485,Z485⟩,(R Z1495 u94 94),Z2487,Z3708⟩,⟨(R Z699 u94 94),(R u36 Z1726 36),(R u101 Z2738 101),Z3885⟩,⟨(R u82 Z891 82),(R u36 Z2030 36),(R u63 (R u57 Z3012 57) 63),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3989,(R u1 Z17 1),(R u1 Z17 1)⟩,Z922,(R Z2142 u58 58),(R Z3155 u127 127)⟩,⟨⟨(R u71 Z332 71),(R Z4062 u60 60),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1210,Z2365,Z3510⟩,⟨⟨Z545,(R Z4150 u60 60),Z545,Z545⟩,(R u63 Z1566 63),(R (R Z2567 u18 18) u58 58),Z3780⟩,⟨Z758,(R u36 Z1842 36),(R Z2801 u120 120),Z3914⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4008 u22 22),(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z993 u18 18),(R u36 Z2234 36),(R (R u63 Z3232 63) u64 64)⟩,⟨⟨(R u1 Z392 1),Z4085,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u121 Z1271 121),Z2382,Z3593⟩,⟨Z573,(R u30 Z1607 30),Z2636,Z3827⟩,⟨Z791,(R u101 Z1901 101),Z2866,(R Z3934 u60 60)⟩⟩,⟨⟨⟨Z155,(R (R Z4026 u26 26) u43 43),Z155,Z155⟩,(R Z1075 u69 69),(R u37 Z2278 37),Z3328⟩,⟨⟨Z470,Z4114,Z470,Z470⟩,(R (R Z1390 u92 92) u123 123),(R Z2456 u64 64),Z3651⟩,⟨Z635,Z1659,(R u36 Z2666 36),Z3873⟩,⟨Z810,(R u37 (R u7 Z1971 7) 37),(R u57 Z2926 57),Z3953⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4044,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1167 71),Z2332,Z3432⟩,⟨⟨Z491,(R Z4132 u43 43),Z491,Z491⟩,Z1499,(R u57 Z2497 57),Z3715⟩,⟨(R Z704 u94 94),Z1732,Z2748,Z3897⟩,⟨(R u82 Z897 82),(R u57 Z2074 57),(R (R (R Z3100 u92 92) u122 122) u123 123),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3993,(R u65 Z22 65),(R u65 Z22 65)⟩,Z945,(R Z2166 u122 122),Z3187⟩,⟨⟨(R u7 Z340 7),Z4068,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1225,Z2369,Z3519⟩,⟨⟨Z551,(R Z4155 u60 60),Z551,Z551⟩,(R u63 Z1572 63),Z2579,Z3786⟩,⟨Z770,(R u37 Z1879 37),(R u63 Z2808 63),Z3922⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4012 u22 22),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u82 Z1000 82),Z2250,(R (R u63 Z3236 63) u64 64)⟩,⟨⟨(R u65 Z422 65),Z4089,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u121 Z1279 121),(R Z2404 u43 43),Z3602⟩,⟨(R Z595 u92 92),Z1614,(R Z2645 u123 123),Z3831⟩,⟨Z797,(R u37 Z1907 37),(R Z2880 u64 64),Z3940⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R Z4030 u26 26) u120 120),(R u36 Z159 36),(R u36 Z159 36)⟩,Z1112,Z2299,Z3375⟩,⟨⟨Z477,Z4118,Z477,Z477⟩,Z1399,(R Z2461 u64 64),Z3656⟩,⟨(R Z651 u69 69),(R u37 (R u1 Z1678 1) 37),Z2688,Z3877⟩,⟨(R u1 Z827 1),(R u101 (R u71 Z1997 71) 101),(R u121 Z2939 121),(R Z3957 u60 60)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4048,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1174 71),Z2342,Z3437⟩,⟨⟨(R Z515 u43 43),(R Z4136 u120 120),(R Z515 u43 43),(R Z515 u43 43)⟩,(R u30 Z1516 30),(R u121 Z2516 121),Z3754⟩,⟨(R u7 Z722 7),(R Z1761 u100 100),Z2758,(R Z3901 u22 22)⟩,⟨(R u82 Z903 82),(R u121 Z2102 121),Z3105,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3997,(R u65 Z31 65),(R u65 Z31 65)⟩,Z961,Z2205,(R (R Z3207 u94 94) u122 122)⟩,⟨⟨(R u7 Z344 7),Z4072,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1235,Z2373,Z3572⟩,⟨⟨Z560,Z4160,Z560,Z560⟩,Z1584,Z2594,Z3792⟩,⟨Z775,(R u101 Z1889 101),(R u63 Z2817 63),Z3926⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4017 u26 26),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1041,Z2256,Z3306⟩,⟨⟨Z436,Z4093,Z436,Z436⟩,Z1355,(R Z2433 u127 127),Z3615⟩,⟨Z606,Z1641,(R u36 Z2650 36),Z3837⟩,⟨Z801,(R u101 Z1936 101),(R Z2885 u64 64),Z3944⟩⟩,⟨⟨⟨Z179,Z4035,Z179,Z179⟩,(R Z1126 u94 94),(R u101 Z2311 101),Z3386⟩,⟨⟨Z481,Z4122,Z481,Z481⟩,Z1447,Z2477,Z3665⟩,⟨(R u30 Z671 30),(R u101 (R u65 Z1704 65) 101),Z2722,Z3881⟩,⟨(R u82 (R u65 Z843 65) 82),(R u36 Z2022 36),(R u121 Z2943 121),(R Z3962 u26 26)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4054,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1187,Z2346,Z3446⟩,⟨⟨Z523,(R Z4141 u43 43),Z523,Z523⟩,Z1553,(R u121 Z2529 121),Z3760⟩,⟨(R u71 Z739 71),(R Z1813 u100 100),Z2770,Z3905⟩,⟨(R u82 Z907 82),Z2117,(R u63 (R u57 Z3117 57) 63),(R Z3980 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3985,(R u1 Z9 1),(R u1 Z9 1)⟩,Z917,(R Z2138 u58 58),(R u121 Z3138 121)⟩,⟨⟨(R u71 Z328 71),Z4059,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1201,Z2359,Z3501⟩,⟨⟨Z538,Z4147,Z538,Z538⟩,(R u63 Z1563 63),(R (R Z2563 u18 18) u58 58),Z3775⟩,⟨(R u71 Z748 71),(R u36 Z1833 36),Z2797,Z3910⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4003 u22 22),(R u1 Z39 1),(R u1 Z39 1)⟩,Z977,(R Z2221 u123 123),(R u63 Z3229 63)⟩,⟨⟨(R u71 Z368 71),Z4077,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u121 Z1265 121),Z2378,Z3579⟩,⟨Z570,(R Z1604 u127 127),Z2619,Z3823⟩,⟨Z787,(R u101 Z1896 101),(R (R Z2857 u120 120) u127 127),(R Z3931 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4023 u26 26),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1054,Z2268,Z3321⟩,⟨⟨Z455,(R Z4098 u60 60),Z455,Z455⟩,Z1366,Z2442,Z3620⟩,⟨Z628,(R Z1656 u94 94),(R u36 Z2659 36),Z3861⟩,⟨Z807,(R u101 Z1941 101),(R u57 Z2923 57),Z3950⟩⟩,⟨⟨⟨Z289,Z4041,Z289,Z289⟩,(R u71 Z1161 71),Z2325,Z3424⟩,⟨⟨Z486,(R Z4127 u60 60),Z486,Z486⟩,(R Z1496 u94 94),Z2488,Z3710⟩,⟨(R Z701 u94 94),(R u36 Z1727 36),(R u101 Z2740 101),Z3886⟩,⟨(R u82 Z892 82),Z2031,(R u57 Z3014 57),Z3967⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3990,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z926,(R Z2143 u58 58),Z3158⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4063,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1213,Z2366,Z3512⟩,⟨⟨Z546,Z4151,Z546,Z546⟩,(R u63 Z1568 63),Z2568,Z3782⟩,⟨Z764,(R u36 Z1843 36),(R Z2802 u120 120),Z3919⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z4009 u22 22) u43 43),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,(R Z994 u18 18),Z2236,(R (R u63 Z3233 63) u64 64)⟩,⟨⟨Z410,Z4086,Z410,Z410⟩,(R u121 Z1274 121),(R u63 Z2385 63),Z3596⟩,⟨Z576,(R u30 Z1608 30),(R Z2641 u123 123),Z3828⟩,⟨Z794,(R u101 (R Z1904 u69 69) 101),Z2869,Z3935⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z4027 u26 26),(R u36 Z156 36),(R u36 Z156 36)⟩,(R u82 Z1103 82),(R u37 Z2285 37),Z3335⟩,⟨⟨Z472,Z4115,Z472,Z472⟩,(R (R Z1391 u92 92) u123 123),(R Z2458 u64 64),Z3652⟩,⟨Z637,(R u37 (R u1 Z1666 1) 37),Z2675,Z3874⟩,⟨Z811,(R u37 (R u7 Z1973 7) 37),(R u57 Z2927 57),Z3954⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4045,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1169 71),Z2335,Z3433⟩,⟨⟨Z493,Z4133,Z493,Z493⟩,(R u30 Z1503 30),(R u57 Z2499 57),Z3733⟩,⟨Z705,Z1755,Z2753,Z3898⟩,⟨(R u82 Z899 82),(R u121 Z2093 121),(R (R (R Z3101 u92 92) u122 122) u123 123),(R Z3972 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3994,(R u65 Z23 65),(R u65 Z23 65)⟩,Z948,(R Z2167 u122 122),Z3198⟩,⟨⟨(R u7 Z341 7),Z4069,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1231 u120 120),Z2370,Z3524⟩,⟨⟨Z553,Z4156,Z553,Z553⟩,Z1580,(R u82 Z2580 82),Z3787⟩,⟨Z771,(R u37 Z1880 37),(R u63 Z2811 63),(R Z3923 u43 43)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z4013 u22 22) u120 120),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,Z1006,Z2252,(R u63 Z3237 63)⟩,⟨⟨(R u65 Z424 65),Z4090,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u121 Z1280 121),Z2409,Z3604⟩,⟨(R Z596 u92 92),(R u30 Z1617 30),(R Z2646 u123 123),Z3832⟩,⟨Z798,(R u37 Z1908 37),(R Z2881 u64 64),(R Z3941 u22 22)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z4031 u26 26) u60 60),(R u36 Z160 36),(R u36 Z160 36)⟩,(R u82 Z1114 82),(R u101 Z2304 101),Z3382⟩,⟨⟨Z478,Z4119,Z478,Z478⟩,Z1400,Z2471,Z3658⟩,⟨Z652,(R u101 (R u65 Z1692 65) 101),(R (R Z2696 u100 100) u120 120),Z3878⟩,⟨(R u1 Z830 1),(R u101 (R u71 Z1999 71) 101),(R u121 Z2940 121),Z3958⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4050,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1175 71),Z2343,Z3439⟩,⟨⟨(R Z519 u43 43),(R Z4137 u60 60),(R Z519 u43 43),(R Z519 u43 43)⟩,(R u30 (R (R Z1521 u22 22) u26 26) 30),(R u121 Z2519 121),Z3756⟩,⟨Z728,(R Z1762 u100 100),Z2764,(R Z3902 u22 22)⟩,⟨(R u82 Z904 82),(R u121 Z2106 121),(R u63 (R u57 Z3106 57) 63),(R Z3976 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3999 u22 22) u26 26),(R u65 Z32 65),(R u65 Z32 65)⟩,Z964,Z2211,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z360,Z4073,Z360,Z360⟩,(R u57 Z1248 57),Z2374,Z3574⟩,⟨⟨Z563,(R (R Z4162 u60 60) u120 120),Z563,Z563⟩,Z1585,Z2606,Z3801⟩,⟨Z776,(R u101 Z1890 101),(R u63 Z2824 63),Z3927⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4018 u26 26),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1044 u5 5) u22 22),Z2259,Z3309⟩,⟨⟨Z440,Z4094,Z440,Z440⟩,Z1362,Z2435,Z3616⟩,⟨Z609,Z1642,Z2651,Z3839⟩,⟨Z802,(R u101 Z1937 101),(R u57 Z2919 57),Z3945⟩⟩,⟨⟨⟨Z181,Z4036,Z181,Z181⟩,(R u7 Z1135 7),(R u101 Z2313 101),Z3388⟩,⟨⟨Z482,Z4123,Z482,Z482⟩,Z1473,Z2480,Z3666⟩,⟨Z680,Z1712,(R u101 Z2729 101),Z3882⟩,⟨(R u82 (R u65 Z845 65) 82),Z2025,(R u121 Z2944 121),Z3963⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4055,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1189,Z2348,Z3449⟩,⟨⟨Z525,(R Z4142 u43 43),Z525,Z525⟩,Z1554,(R u121 Z2532 121),Z3761⟩,⟨(R u71 Z740 71),(R Z1814 u100 100),Z2784,Z3906⟩,⟨(R u82 Z908 82),Z2122,(R u63 (R u57 Z3118 57) 63),(R Z3981 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3986,(R u1 Z10 1),(R u1 Z10 1)⟩,Z919,(R Z2140 u58 58),(R u121 Z3149 121)⟩,⟨⟨(R u71 Z330 71),Z4060,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1202,Z2361,Z3508⟩,⟨⟨Z540,Z4148,Z540,Z540⟩,Z1564,(R (R Z2565 u18 18) u58 58),Z3776⟩,⟨(R u71 Z749 71),(R u36 Z1836 36),Z2798,Z3912⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4004 u22 22),(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z991 u18 18),(R Z2222 u123 123),(R u63 Z3230 63)⟩,⟨⟨(R u71 Z370 71),Z4083,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u121 Z1268 121),Z2379,Z3589⟩,⟨Z571,(R Z1605 u127 127),Z2624,Z3824⟩,⟨Z788,(R u101 Z1898 101),Z2862,(R Z3932 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4024 u26 26),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1058,(R Z2270 u100 100),Z3322⟩,⟨⟨Z467,Z4099,Z467,Z467⟩,Z1367,Z2444,Z3644⟩,⟨Z631,(R Z1657 u92 92),Z2660,Z3866⟩,⟨Z808,Z1957,(R u57 Z2924 57),Z3951⟩⟩,⟨⟨⟨Z290,(R Z4042 u43 43),Z290,Z290⟩,(R u71 Z1163 71),Z2329,Z3425⟩,⟨⟨Z487,Z4128,Z487,Z487⟩,(R Z1497 u94 94),(R u57 Z2490 57),Z3712⟩,⟨(R Z702 u94 94),(R u36 Z1728 36),(R u101 Z2745 101),Z3895⟩,⟨(R u82 Z894 82),Z2064,Z3095,Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3991 u43 43),(R u65 Z19 65),(R u65 Z19 65)⟩,Z935,Z2156,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z334,Z4065,Z334,Z334⟩,Z1219,Z2367,Z3514⟩,⟨⟨Z547,Z4153,Z547,Z547⟩,(R u63 Z1569 63),Z2570,Z3783⟩,⟨Z765,(R u36 Z1844 36),(R Z2805 u120 120),Z3920⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4010 u22 22),(R u65 Z68 65),(R u65 Z68 65)⟩,Z995,(R u36 Z2238 36),(R (R u63 Z3234 63) u64 64)⟩,⟨⟨(R u65 Z415 65),(R Z4087 u43 43),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u121 Z1276 121),(R u63 Z2392 63),Z3599⟩,⟨(R Z593 u92 92),(R u30 Z1609 30),(R Z2642 u123 123),Z3829⟩,⟨Z795,Z1905,Z2875,Z3936⟩⟩,⟨⟨⟨(R u36 Z157 36),(R Z4028 u26 26),(R u36 Z157 36),(R u36 Z157 36)⟩,(R u82 Z1108 82),(R u37 Z2287 37),Z3337⟩,⟨⟨Z473,(R Z4116 u43 43),Z473,Z473⟩,(R (R Z1392 u92 92) u123 123),(R Z2459 u64 64),Z3653⟩,⟨Z644,(R u37 (R u1 Z1672 1) 37),Z2677,Z3875⟩,⟨(R u1 Z823 1),(R u37 (R u7 Z1974 7) 37),(R u57 Z2928 57),Z3955⟩⟩,⟨⟨⟨(R u7 Z303 7),(R Z4046 u120 120),(R u7 Z303 7),(R u7 Z303 7)⟩,(R u71 Z1171 71),Z2340,Z3434⟩,⟨⟨Z496,Z4134,Z496,Z496⟩,(R u30 Z1504 30),(R u57 Z2503 57),Z3739⟩,⟨(R u7 Z713 7),Z1758,Z2754,Z3899⟩,⟨(R u82 Z901 82),(R u121 Z2096 121),(R (R (R Z3102 u92 92) u122 122) u123 123),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3995 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,Z952,(R Z2168 u122 122),(R Z3205 u122 122)⟩,⟨⟨(R u7 Z342 7),Z4070,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1232 u120 120),Z2371,Z3545⟩,⟨⟨Z557,(R Z4158 u120 120),Z557,Z557⟩,Z1581,(R u82 Z2583 82),Z3789⟩,⟨Z772,(R u37 Z1883 37),Z2813,(R Z3924 u43 43)⟩⟩,⟨⟨⟨Z88,(R (R Z4014 u22 22) u60 60),Z88,Z88⟩,(R Z1021 u92 92),Z2253,Z3302⟩,⟨⟨(R u65 Z428 65),Z4091,(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2415,Z3613⟩,⟨(R Z597 u92 92),Z1623,Z2647,Z3833⟩,⟨Z799,(R u37 Z1911 37),(R Z2883 u64 64),(R Z3942 u26 26)⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4032 u26 26),(R u36 Z161 36),(R u36 Z161 36)⟩,(R u82 Z1115 82),(R u101 Z2307 101),Z3384⟩,⟨⟨Z479,Z4120,Z479,Z479⟩,Z1402,Z2473,Z3660⟩,⟨(R u30 Z664 30),(R u101 (R u65 Z1698 65) 101),(R (R Z2699 u100 100) u120 120),Z3879⟩,⟨(R Z833 u18 18),(R u101 (R u71 Z2000 71) 101),(R u121 Z2941 121),Z3960⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4051,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1177,Z2344,Z3443⟩,⟨⟨Z520,Z4138,Z520,Z520⟩,(R u30 (R (R Z1525 u22 22) u26 26) 30),(R u121 Z2523 121),Z3758⟩,⟨(R u71 Z733 71),Z1765,Z2765,(R Z3903 u26 26)⟩,⟨(R u82 Z905 82),(R u121 Z2109 121),(R u57 Z3111 57),(R Z3977 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4000 u22 22),(R u65 Z33 65),(R u65 Z33 65)⟩,Z966,(R Z2217 u123 123),(R (R Z3210 u94 94) u122 122)⟩,⟨⟨(R u71 Z361 71),Z4074,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u57 Z1250 57),Z2375,Z3575⟩,⟨⟨Z564,(R Z4163 u120 120),Z564,Z564⟩,Z1590,Z2615,Z3803⟩,⟨Z777,(R u101 Z1891 101),Z2829,Z3928⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4019 u26 26),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1046 u5 5) u22 22),Z2261,(R (R Z3314 u120 120) u127 127)⟩,⟨⟨Z444,(R Z4095 u120 120),Z444,Z444⟩,Z1363,Z2436,Z3617⟩,⟨(R Z620 u5 5),(R (R Z1653 u92 92) u94 94),(R u36 Z2653 36),Z3840⟩,⟨Z803,(R u101 Z1938 101),(R u57 Z2920 57),Z3946⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4037,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u7 Z1139 7),(R u101 Z2316 101),Z3390⟩,⟨⟨Z483,(R Z4124 u120 120),Z483,Z483⟩,Z1489,Z2484,Z3670⟩,⟨Z682,(R u36 Z1723 36),(R u101 Z2732 101),Z3883⟩,⟨(R u82 (R u65 Z847 65) 82),(R u36 Z2028 36),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3964⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4056,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1191,Z2351,Z3463⟩,⟨⟨Z526,(R (R Z4143 u43 43) u120 120),Z526,Z526⟩,(R u63 Z1557 63),Z2537,Z3762⟩,⟨(R u71 Z742 71),(R u36 Z1819 36),Z2786,Z3907⟩,⟨(R u82 Z909 82),Z2124,(R u57 Z3124 57),Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3988,(R u1 Z16 1),(R u1 Z16 1)⟩,Z921,(R Z2141 u58 58),(R u121 Z3150 121)⟩,⟨⟨(R u71 Z331 71),(R Z4061 u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1205 u22 22),Z2362,Z3509⟩,⟨⟨Z541,(R Z4149 u120 120),Z541,Z541⟩,Z1565,(R (R Z2566 u18 18) u58 58),Z3778⟩,⟨(R u71 Z751 71),(R u36 Z1839 36),Z2799,Z3913⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z4007 u22 22),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,(R Z992 u18 18),Z2223,(R u63 Z3231 63)⟩,⟨⟨Z387,Z4084,Z387,Z387⟩,(R u121 Z1270 121),Z2381,Z3591⟩,⟨Z572,Z1606,Z2630,Z3826⟩,⟨Z790,(R u101 Z1899 101),Z2863,(R Z3933 u60 60)⟩⟩,⟨⟨⟨Z141,(R Z4025 u26 26),Z141,Z141⟩,(R Z1072 u69 69),(R Z2271 u100 100),Z3324⟩,⟨⟨Z469,Z4100,Z469,Z469⟩,(R (R Z1389 u92 92) u123 123),Z2450,Z3645⟩,⟨Z632,(R (R Z1658 u92 92) u94 94),(R u36 Z2663 36),Z3868⟩,⟨Z809,(R u37 (R u7 Z1962 7) 37),(R u57 Z2925 57),(R Z3952 u43 43)⟩⟩,⟨⟨⟨Z293,Z4043,Z293,Z293⟩,(R u71 Z1165 71),Z2330,Z3430⟩,⟨⟨Z488,Z4129,Z488,Z488⟩,(R Z1498 u94 94),(R u57 Z2493 57),Z3713⟩,⟨(R Z703 u94 94),Z1729,(R u101 Z2746 101),Z3896⟩,⟨(R u82 Z895 82),(R u57 Z2070 57),(R (R Z3099 u122 122) u123 123),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3992,(R u65 Z21 65),(R u65 Z21 65)⟩,Z938,(R Z2164 u122 122),Z3186⟩,⟨⟨(R u7 Z339 7),Z4066,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1222,Z2368,Z3515⟩,⟨⟨Z548,(R Z4154 u120 120),Z548,Z548⟩,(R u63 Z1571 63),(R u82 Z2571 82),Z3784⟩,⟨Z768,(R u37 Z1873 37),Z2806,Z3921⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4011 u22 22),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,(R Z996 u18 18),(R u36 Z2241 36),(R (R u63 Z3235 63) u64 64)⟩,⟨⟨(R u65 Z418 65),(R Z4088 u43 43),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u121 Z1277 121),(R u63 Z2398 63),Z3601⟩,⟨Z594,Z1611,(R Z2644 u123 123),Z3830⟩,⟨Z796,(R u37 Z1906 37),Z2878,Z3939⟩⟩,⟨⟨⟨Z158,(R Z4029 u26 26),Z158,Z158⟩,(R u82 Z1109 82),(R u37 Z2291 37),Z3339⟩,⟨⟨Z476,(R Z4117 u43 43),Z476,Z476⟩,(R Z1393 u123 123),(R Z2460 u64 64),Z3654⟩,⟨(R Z647 u69 69),(R u37 (R u1 Z1677 1) 37),Z2682,Z3876⟩,⟨(R u1 Z825 1),(R u101 (R u71 Z1988 71) 101),(R (R u57 Z2929 57) u58 58),(R Z3956 u120 120)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4047 u60 60),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1172 71),Z2341,Z3436⟩,⟨⟨Z499,Z4135,Z499,Z499⟩,(R u30 Z1510 30),(R u57 Z2506 57),Z3746⟩,⟨(R u7 Z714 7),(R Z1760 u100 100),Z2755,Z3900⟩,⟨(R u82 Z902 82),(R u121 Z2100 121),(R (R Z3104 u92 92) u122 122),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3996 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,Z958,(R Z2169 u122 122),(R (R Z3206 u94 94) u122 122)⟩,⟨⟨(R u7 Z343 7),(R Z4071 u43 43),(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1233 u120 120),Z2372,Z3550⟩,⟨⟨Z558,(R Z4159 u60 60),Z558,Z558⟩,Z1582,(R Z2588 u122 122),Z3791⟩,⟨Z774,(R u37 (R Z1888 u5 5) 37),(R u63 Z2815 63),Z3925⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4015 u22 22),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1023,Z2255,Z3303⟩,⟨⟨(R u65 Z430 65),Z4092,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1341,(R Z2432 u127 127),Z3614⟩,⟨(R Z598 u92 92),(R Z1631 u64 64),Z2648,Z3835⟩,⟨Z800,(R u101 Z1934 101),(R Z2884 u64 64),Z3943⟩⟩,⟨⟨⟨Z178,Z4034,Z178,Z178⟩,(R u82 Z1121 82),(R u101 Z2310 101),Z3385⟩,⟨⟨Z480,Z4121,Z480,Z480⟩,Z1411,Z2474,Z3663⟩,⟨Z670,(R u101 (R u65 Z1703 65) 101),(R u37 Z2716 37),Z3880⟩,⟨(R u82 (R u65 Z840 65) 82),Z2011,(R u121 Z2942 121),(R Z3961 u22 22)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4052,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1182,Z2345,Z3445⟩,⟨⟨Z522,(R Z4140 u43 43),Z522,Z522⟩,(R u30 (R (R Z1526 u22 22) u26 26) 30),(R u121 Z2525 121),Z3759⟩,⟨(R u71 Z736 71),(R Z1791 u43 43),Z2767,(R Z3904 u26 26)⟩,⟨(R u82 Z906 82),Z2112,(R u63 (R u57 Z3116 57) 63),Z3978⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4001 u22 22),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z970,(R Z2219 u123 123),(R u63 Z3225 63)⟩,⟨⟨(R u71 Z362 71),(R Z4075 u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u57 Z1251 57),Z2376,Z3577⟩,⟨⟨Z568,(R Z4165 u60 60),Z568,Z568⟩,Z1591,Z2616,Z3820⟩,⟨Z778,(R u101 Z1892 101),(R (R Z2853 u120 120) u127 127),Z3929⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4020 u26 26),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z1047 u5 5) u22 22),Z2262,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨Z451,(R Z4096 u120 120),Z451,Z451⟩,Z1364,Z2437,Z3618⟩,⟨(R Z621 u5 5),(R (R Z1654 u92 92) u94 94),Z2654,Z3841⟩,⟨Z804,(R u101 Z1939 101),(R u57 Z2921 57),Z3947⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u22 22),Z4039,(R (R Z272 u5 5) u22 22),(R (R Z272 u5 5) u22 22)⟩,(R u7 Z1145 7),(R u101 Z2317 101),Z3397⟩,⟨⟨Z484,(R Z4125 u120 120),Z484,Z484⟩,(R Z1494 u94 94),Z2485,Z3707⟩,⟨Z685,(R u36 Z1724 36),(R u101 Z2736 101),Z3884⟩,⟨(R u65 Z849 65),(R u36 Z2029 36),(R u63 (R u57 Z3010 57) 63),Z3965⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z4057 u43 43),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1199,Z2356,Z3469⟩,⟨⟨Z529,(R (R Z4144 u43 43) u60 60),Z529,Z529⟩,(R u63 Z1560 63),Z2541,Z3763⟩,⟨(R u71 Z745 71),(R u36 Z1823 36),Z2788,Z3908⟩,⟨(R u82 Z910 82),Z2126,(R u121 Z3136 121),Z3983⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2299438 ok2299438)
