import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1736788) (lf 286739) (lf 286739)) (lf 125905692565667) (lf 1794253) (lf 8255266875)) (node (lf 11879456909) (lf 130304007577771) (lf 15101272217) (lf 3375385)) (node (lf 819742003801809042) (lf 169328347856932) (lf 12986944728738600517664) (lf 3473749)) (node (lf 12819095703) (lf 4362592315) (lf 16846266603) (lf 138548666662936))) (node (node (lf 11074084997) (lf 30239724216359) (lf 1712209) (lf 139105067180221)) (node (lf 29138736029715) (lf 11879702695) (lf 9224371956933029675162) (lf 3408169)) (node (lf 972861642219094152) (lf 11437512784544503480342) (lf 15772475619) (lf 3424613)) (node (lf 87046200935750735069642768) (lf 105015911309487) (lf 139104127393965) (lf 102265856147496))) (node (node (lf 92918464454789) (lf 10920688686960707141640) (lf 51132995624981) (lf 17249050817)) (node (lf 86321931657363) (lf 11215841098488869093392) (lf 123709890978005) (lf 3359031)) (node (lf 981886983952621714) (lf 94905178124557991190806554) (lf 1062977070778040516) (lf 3359091)) (node (lf 8265006124671624773784) (lf 141300197744817) (lf 974931) (lf 138550008840236))) (node (node (lf 253969) (lf 32438747504683) (lf 14564352151) (lf 3514795)) (node (lf 7822122132367603810436) (lf 3959873587) (lf 9298167940976811344028) (lf 3227975)) (node (lf 2214846491) (lf 139100906021021) (lf 1908841) (lf 3383707)) (node (lf 29139809902627) (lf 125908377182341) (lf 974951) (lf 1490998)))) (node (node (node (node (lf 1335443) (lf 1835104) (lf 1335443) (lf 1335443)) (lf 99517145063557) (lf 1679437) (lf 16980598971)) (node (lf 14027202705) (lf 130303739076749) (lf 15101272217) (lf 3490073)) (node (lf 10330320810210796666888) (lf 169328347742228) (lf 141302345474209) (lf 3277149)) (node (lf 35736342749213) (lf 34638576148527) (lf 68726792478821) (lf 100066027552796))) (node (node (lf 11074183301) (lf 100617059377319) (lf 1728595) (lf 1153060609606779068)) (node (lf 46732801122323) (lf 12819226791) (lf 53332555816989) (lf 3260715)) (node (lf 32437673631771) (lf 105015642742935) (lf 59930162520133) (lf 3359079)) (node (lf 123705863954585) (lf 864796144299262110) (lf 1135037413930401964) (lf 125355600674856))) (node (node (lf 92368641532036) (lf 10920940892388331913224) (lf 12544200349672429731860) (lf 3162371)) (node (lf 117110136283283) (lf 106114751766697) (lf 139103053766813) (lf 3506487)) (node (lf 10478164982626875768844) (lf 9224227824150620029082) (lf 1062977070777794724) (lf 3252619)) (node (lf 1335331) (lf 1153027620231151776) (lf 1007667) (lf 116560312827956))) (node (node (lf 1433745) (lf 10994736874783114616866) (lf 118761350283414) (lf 3195149)) (node (lf 1237015) (lf 3959840787) (lf 6510338139) (lf 3457353)) (node (lf 2080595991) (lf 106115557073053) (lf 7047258153) (lf 85772107743256)) (node (lf 24741763391493) (lf 125358554259588) (lf 17181769944) (lf 125356808634426)))) (node (node (node (node (lf 1409359877) (lf 138553766936676) (lf 1409359877) (lf 1409359877)) (lf 125906229502117) (lf 7315628109) (lf 2072701)) (node (lf 5570256915) (lf 8707709976289488486540) (lf 8255135771) (lf 3277083)) (node (lf 10330573015638421454856) (lf 99517749035156) (lf 7181475939) (lf 3408225)) (node (lf 53328528777241) (lf 4228341791) (lf 68726792429613) (lf 123155772080156))) (node (node (lf 1122313) (lf 1035923583082487970) (lf 1745107) (lf 7986733119)) (node (lf 29138736029701) (lf 1450033) (lf 68725987057749) (lf 3522861)) (node (lf 10404369013426501148690) (lf 104465886920854) (lf 13134550210374361710628) (lf 3342701)) (node (lf 123705863938201) (lf 1441187619047604256) (lf 7449960495) (lf 100067101294636))) (node (node (lf 24740957888517) (lf 128104447402121) (lf 117112149942421) (lf 3252619)) (node (lf 99516071190661) (lf 797232803100295312) (lf 139103322218701) (lf 3440955)) (node (lf 103914654638229) (lf 106115557187757) (lf 108203214755541699262988326) (lf 3375485)) (node (lf 11208532131) (lf 5704884293) (lf 13651140118577370775602) (lf 1474612))) (node (node (lf 1140957193) (lf 129205167038635) (lf 6510288981) (lf 3260687)) (node (lf 1252030385236402194) (lf 12148170899) (lf 15101321375) (lf 3244363)) (node (lf 6375858207) (lf 139100905971885) (lf 128108541542568) (lf 100065759117336)) (node (lf 55528088969221) (lf 5436399685) (lf 17181769944) (lf 123158187999296)))) (node (node (node (lf 4630683653) (lf 8412490009117514285188) (lf 13758931085) (lf 1711436586065690716)) (node (lf 10403111059) (lf 7449485359) (lf 16846135515) (lf 3522845)) (node (lf 119307280507017) (lf 11437260579116744491030) (lf 13060772241828668530722) (lf 3539297)) (node (lf 35736342700049) (lf 106115691405487) (lf 139104127639725) (lf 138548935098396))) (node (node (lf 22541666230281) (lf 57727112241189) (lf 1728659) (lf 1720442135784439870)) (node (lf 46731190509573) (lf 35737416605737) (lf 68725718556749) (lf 3424565)) (node (lf 120409073885339) (lf 11585104751532957909034) (lf 128108474425509) (lf 3285391)) (node (lf 106113677861009) (lf 1441187619047604256) (lf 16040935598) (lf 123156845821996))) (node (node (lf 95118293082253) (lf 1044928033423917192) (lf 972894631594852500) (lf 3326211)) (node (lf 117108525670533) (lf 3691421747) (lf 121510330736797) (lf 3440961)) (node (lf 8117414157133615939732) (lf 103916399665309) (lf 1071984270166999206) (lf 3473789)) (node (lf 15235113123) (lf 6778560517) (lf 1859795) (lf 116560447045686))) (node (node (lf 5435957257) (lf 11068532859376786292772) (lf 15101272277) (lf 3211543)) (node (lf 10671562903) (lf 12550824099) (lf 53332690051105) (lf 3277139)) (node (lf 14966595743) (lf 1564735) (lf 7449960547) (lf 123155503644696)) (node (lf 95119098552483) (lf 12101532535097922191368) (lf 8389615675) (lf 138551351017536))))) (node (node (node (node (node (lf 141839281831940) (lf 138552693194836) (lf 141839281831940) (lf 141839281831940)) (lf 125906229436579) (lf 1925325) (lf 8255135803)) (node (lf 10805715081) (lf 130303739125925) (lf 1777817) (lf 3408153)) (node (lf 1253401) (lf 169328347856916) (lf 12986944727638820388896) (lf 3490133)) (node (lf 14966579351) (lf 4362592311) (lf 15906726059) (lf 92369446043676))) (node (node (lf 13221568645) (lf 56628540153895) (lf 6510223437) (lf 141304224522429)) (node (lf 46730922074131) (lf 12819243183) (lf 1810525) (lf 3424553)) (node (lf 972865490711134344) (lf 93696104730988573316399126) (lf 15504007331) (lf 3457381)) (node (lf 106113677910173) (lf 105015911309471) (lf 1135037413930598604) (lf 105564391079976))) (node (node (lf 92919001325701) (lf 10920940892388331929636) (lf 46734814781461) (lf 141304224555201)) (node (lf 99516071190675) (lf 97318524526761) (lf 123709890977949) (lf 3408183)) (node (lf 1286173) (lf 138001528610971) (lf 1062977070778040484) (lf 3391859)) (node (lf 8265006124671624773776) (lf 141300197728417) (lf 974899) (lf 100067638165556))) (node (node (lf 385041) (lf 32438613270563) (lf 14564253847) (lf 3547567)) (node (lf 7822230220957885309074) (lf 3691405347) (lf 9298167940976811278492) (lf 3342663)) (node (lf 2214846487) (lf 106115557138605) (lf 7047274597) (lf 3408255)) (node (lf 55528088969251) (lf 125358554316997) (lf 974903) (lf 138550679928886)))) (node (node (node (node (lf 10872832132) (lf 138553498501216) (lf 10872832132) (lf 10872832132)) (lf 125906229469349) (lf 5436448837) (lf 16846250171)) (node (lf 7674638256168252833928) (lf 6936768500368374268044) (lf 6376104027) (lf 3522841)) (node (lf 84628054144109948558278664) (lf 103915996881045) (lf 9445746397716005191888) (lf 3277151)) (node (lf 35736342749209) (lf 34638576148511) (lf 59930565189677) (lf 102265050841116))) (node (node (lf 13221666949) (lf 127005875314855) (lf 6107603027) (lf 1139548160517701820)) (node (lf 15944596496389) (lf 16040452263) (lf 68725718605909) (lf 3309867)) (node (lf 32437539397651) (lf 104465887019174) (lf 59930162520101) (lf 3408231)) (node (lf 123708011454623) (lf 864796144030826654) (lf 1135037413527748780) (lf 1376296))) (node (node (lf 1155085) (lf 92919941079177) (lf 12544182333624451366932) (lf 3187075)) (node (lf 86321931657349) (lf 97318390276241) (lf 123709890928845) (lf 3522871)) (node (lf 88521223397525) (lf 9224227824150619963546) (lf 1892455) (lf 3449251)) (node (lf 2617548835) (lf 1153027620231053472) (lf 811091) (lf 123157382692916))) (node (node (lf 1433759) (lf 102816082665643) (lf 122060287819926) (lf 3162383)) (node (lf 30238247673875) (lf 12282405043) (lf 6510338079) (lf 3490121)) (node (lf 4228112411) (lf 139101174472877) (lf 15638257893) (lf 92369177608216)) (node (lf 55528357437477) (lf 1630279) (lf 2097384) (lf 1523770)))) (node (node (node (node (lf 2483101701) (lf 1884262) (lf 2483101701) (lf 2483101701)) (lf 125905692565637) (lf 14027432133) (lf 1711436586065690716)) (node (lf 10134659219) (lf 8707709974640019669132) (lf 104576584825608357357961242) (lf 3326235)) (node (lf 10330573015638421438472) (lf 846776247694688404) (lf 6778806307) (lf 3440993)) (node (lf 35736342732817) (lf 4228309039) (lf 13429720636300764741676) (lf 125354795368476))) (node (node (lf 22541666164741) (lf 1035927981531660455) (lf 14698586323) (lf 7449862207)) (node (lf 46730922074117) (lf 26941189365801) (lf 53332555767837) (lf 3309873)) (node (lf 87421711769747) (lf 855784546461073558) (lf 13134568224772871192612) (lf 3211631)) (node (lf 106113677893777) (lf 175926223028272) (lf 7449927727) (lf 102266124582956))) (node (node (lf 9887797112474236461060) (lf 128104447385737) (lf 121510330671253) (lf 3260675)) (node (lf 117108257235077) (lf 864788446912544912) (lf 123709890863261) (lf 3350935)) (node (lf 121506840682645) (lf 106115557187741) (lf 128108608643271) (lf 3391869)) (node (lf 11476967587) (lf 6778626117) (lf 2056419) (lf 138550545711156))) (node (node (lf 2214731789) (lf 1053937981860438178) (lf 53332287332377) (lf 3293455)) (node (lf 100615582834835) (lf 12550856883) (lf 123160269373598) (lf 3260747)) (node (lf 10805829787) (lf 139100905971869) (lf 1925227) (lf 102264782405656)) (node (lf 55528894341157) (lf 7047094341) (lf 2056315) (lf 125357211287616)))) (node (node (node (lf 4630814725) (lf 1368103) (lf 15906611405) (lf 208915598770268)) (node (lf 7748434236364146507923) (lf 7449468971) (lf 14832853147) (lf 3178785)) (node (lf 720660063086346376) (lf 11437512784544503578662) (lf 15504023779) (lf 3228003)) (node (lf 53328528744465) (lf 106115691405471) (lf 139104127590605) (lf 94569274638376))) (node (node (lf 1677860873) (lf 26940786663433) (lf 1744981) (lf 1720442135247568958)) (node (lf 46732801187861) (lf 26941055115281) (lf 51132995575837) (lf 3473717)) (node (lf 120409073901723) (lf 11585104751532957909018) (lf 130307766132933) (lf 3309935)) (node (lf 123705863905425) (lf 175926222913568) (lf 16040902830) (lf 125355869110316))) (node (node (lf 95118293049477) (lf 1044931881915957384) (lf 990909030104334484) (lf 3350935)) (node (lf 117110136348821) (lf 3959857203) (lf 139103053717661) (lf 3506497)) (node (lf 8117414157133615939724) (lf 139100906021045) (lf 1044962122311188646) (lf 3506557)) (node (lf 8338730055520019054755) (lf 55531042021381) (lf 1859763) (lf 123157516910646))) (node (node (lf 3288604689) (lf 11068532857727317475340) (lf 1777877) (lf 3227927)) (node (lf 12282175639) (lf 12550824083) (lf 53332690018337) (lf 3375445)) (node (lf 10671579287) (lf 35738356244535) (lf 7449960491) (lf 125354526933016)) (node (lf 99517145063587) (lf 12101532535098593296392) (lf 1007723) (lf 123159530176596))))) (node (node (node (node (node (lf 1204357) (lf 125359358771296) (lf 1204357) (lf 1204357)) (lf 99517413531813) (lf 1925339) (lf 16980599019)) (node (lf 11879456905) (lf 130303739125901) (lf 15101272277) (lf 3424537)) (node (lf 13745439023113) (lf 1387137825643986964) (lf 141302345490653) (lf 3539285)) (node (lf 14966841503) (lf 4362592303) (lf 9224444023324234498218) (lf 94568469331996))) (node (node (lf 10000375941) (lf 100616656707747) (lf 53331750395921) (lf 1153060609606910172)) (node (lf 29139004465171) (lf 16040468655) (lf 53332555817045) (lf 3457321)) (node (lf 972865490711117960) (lf 105015642841255) (lf 15772442787) (lf 3506533)) (node (lf 123705863954589) (lf 864796144299327662) (lf 1135037413930598572) (lf 116559507521576))) (node (node (lf 92919001391241) (lf 10920940888539839889416) (lf 51132995510293) (lf 17248821441)) (node (lf 99516339626131) (lf 106114751783085) (lf 139103053766869) (lf 3424567)) (node (lf 51129505521691) (lf 7010609527555859234970) (lf 1044961022799544484) (lf 3506547)) (node (lf 8265006124671624741008) (lf 869299194305052832) (lf 1007715) (lf 102266661453876))) (node (node (lf 148437157003280) (lf 58826892337187) (lf 122060287918278) (lf 3383707)) (node (lf 7822230218758660702340) (lf 3691405331) (lf 9298167940976408625308) (lf 3408201)) (node (lf 4228128799) (lf 106115557138589) (lf 57731273498665) (lf 3441023)) (node (lf 55528894275619) (lf 116561924366468) (lf 7986798647) (lf 105565599039546)))) (node (node (node (node (lf 1089541) (lf 126459138850916) (lf 1089541) (lf 1089541)) (lf 125905424130181) (lf 7315529805) (lf 16846119099)) (node (lf 1543675923) (lf 8707709976289488486564) (lf 6241869907) (lf 3195163)) (node (lf 10330573015638421454868) (lf 103366241173668) (lf 9445746396616225063072) (lf 3318163)) (node (lf 53330676293663) (lf 4228341815) (lf 68726792478765) (lf 105563585773596))) (node (node (lf 13221798021) (lf 127005875298467) (lf 5704933395) (lf 1153060608667254972)) (node (lf 29139004497941) (lf 16040583343) (lf 68725718605853) (lf 3391789)) (node (lf 50031738724379) (lf 104465887019158) (lf 13134568226422340206660) (lf 3457383)) (node (lf 88521223381137) (lf 860289795624386718) (lf 1957999) (lf 138549740404776))) (node (node (lf 24740152582149) (lf 97318121824393) (lf 12544200348022960848916) (lf 3195139)) (node (lf 99516339658901) (lf 106114751766673) (lf 139103322218709) (lf 3359035)) (node (lf 88521223397517) (lf 9224218816401005428890) (lf 61029808365607) (lf 3187075)) (node (lf 2886000675) (lf 1153027620096835744) (lf 811059) (lf 125356405981236))) (node (node (lf 11678236816) (lf 102815948431523) (lf 122059885166742) (lf 3211535)) (node (lf 30238650343447) (lf 12550840499) (lf 1576312652513886238) (lf 3162443)) (node (lf 6375596059) (lf 139101174472861) (lf 15638257833) (lf 94568200896536)) (node (lf 29139809902597) (lf 21878325319) (lf 2097368) (lf 138550948364346)))) (node (node (node (node (lf 4630618117) (lf 138553901154406) (lf 4630618117) (lf 4630618117)) (lf 125906229436549) (lf 14832738501) (lf 208915598884972)) (node (lf 10403094675) (lf 8707709976289488437388) (lf 14967087323) (lf 3391773)) (node (lf 119307280507029) (lf 103366241058964) (lf 7181492323) (lf 3490145)) (node (lf 53328528777233) (lf 4228309023) (lf 139104127639781) (lf 126454307012636))) (node (node (lf 1677795333) (lf 1384489) (lf 14295916691) (lf 1720442135784570974)) (node (lf 46732801155093) (lf 35737416622125) (lf 68725987057741) (lf 3375413)) (node (lf 102815008792731) (lf 1531963) (lf 13134568226422339960868) (lf 3244399)) (node (lf 123705863938193) (lf 175926223028256) (lf 1648378493627318318) (lf 105564659515436))) (node (node (lf 9887797121270329483268) (lf 792726454291169416) (lf 990910679573217476) (lf 3285391)) (node (lf 117110136316053) (lf 864788446912512144) (lf 139103322218653) (lf 3375425)) (node (lf 103914386137229) (lf 139101174472891) (lf 128108608413863) (lf 3416479)) (node (lf 12013838499) (lf 6778691653) (lf 2056403) (lf 102266795671606))) (node (node (lf 2214731785) (lf 1417261) (lf 5973385241) (lf 3326223)) (node (lf 10268893331) (lf 12282388643) (lf 1843297) (lf 3293515)) (node (lf 10805829783) (lf 139100905906333) (lf 7449976939) (lf 105563317338136)) (node (lf 55528894275589) (lf 5436383241) (lf 1024123) (lf 126456722931776)))) (node (node (node (lf 9463472261) (lf 30239321546787) (lf 14832738445) (lf 141304224768189)) (node (lf 1220629) (lf 7449468967) (lf 16846151899) (lf 3359011)) (node (lf 7969714099905612644488) (lf 11437512784544503578646) (lf 15772459235) (lf 3375461)) (node (lf 53330676293657) (lf 106115691372719) (lf 139104127590573) (lf 98967321215016))) (node (node (lf 2751668233) (lf 57727649128487) (lf 48933972369429) (lf 1720439936224313406)) (node (lf 46732801122309) (lf 35737416605713) (lf 68725718556701) (lf 3506485)) (node (lf 120409073868947) (lf 11585104751532957843482) (lf 130307766132901) (lf 3342703)) (node (lf 123708011454609) (lf 106115691421873) (lf 1007735) (lf 126455380754476))) (node (node (lf 112711552966797) (lf 1044931881915941000) (lf 990910679573102740) (lf 3449251)) (node (lf 117110136283269) (lf 3557187619) (lf 139103053652125) (lf 3522881)) (node (lf 8117414155484147122316) (lf 103916399599773) (lf 1071984270166769830) (lf 3539325)) (node (lf 1351717) (lf 125908377247941) (lf 1728691) (lf 125356540198966))) (node (node (lf 5436219409) (lf 11068532859376786243596) (lf 14564368537) (lf 3277079)) (node (lf 12282159251) (lf 1482805) (lf 53332689952801) (lf 3391829)) (node (lf 12819095707) (lf 35738356244527) (lf 16040960235) (lf 126454038577176)) (node (lf 125905424130211) (lf 12101532535098593280008) (lf 1007707) (lf 125358553464916))))) (node (node (node (node (node (lf 1335429) (lf 126458870415456) (lf 1335429) (lf 1335429)) (lf 95119098552453) (lf 15705260236) (lf 16980599003)) (node (lf 11879587985) (lf 97318390243469) (lf 14564368537) (lf 3473689)) (node (lf 48930482233365) (lf 1387137825643986964) (lf 141302345490593) (lf 3359067)) (node (lf 1318945) (lf 4362592287) (lf 1941613) (lf 98966515908636))) (node (node (lf 13221601413) (lf 127004935774371) (lf 6510223377) (lf 1153060609606910140)) (node (lf 46731190509587) (lf 12819226795) (lf 68725987057755) (lf 3522857)) (node (lf 1269787) (lf 100617327796375) (lf 1876069) (lf 3539301)) (node (lf 106113677910169) (lf 864796144299327646) (lf 1067481769849749676) (lf 123156577386536))) (node (node (lf 83572548509828) (lf 10920940892388331929608) (lf 12544200349672429731908) (lf 141304157438144)) (node (lf 117108525670547) (lf 106114751783081) (lf 121510733455517) (lf 3473719)) (node (lf 10478164982626875818004) (lf 9224227824150620029098) (lf 1062975421309026468) (lf 3539315)) (node (lf 8265006124671490523280) (lf 1153027620231151792) (lf 1007699) (lf 105565196386356))) (node (node (lf 1302673) (lf 58827831877675) (lf 122060287918230) (lf 3178765)) (node (lf 7822230220957885309060) (lf 3959840803) (lf 1826911) (lf 3424585)) (node (lf 6375612447) (lf 139101174472885) (lf 7047274537) (lf 3539327)) (node (lf 29140078370853) (lf 125358017388676) (lf 17248887001) (lf 123157785346106)))) (node (node (node (node (lf 872488965) (lf 1867876) (lf 872488965) (lf 872488965)) (lf 99517413499013) (lf 5167947789) (lf 1135045110511911098)) (node (lf 1812127763) (lf 8707655931444491223180) (lf 6376087579) (lf 3244315)) (node (lf 10330573011789929414664) (lf 103366241173652) (lf 6913040483) (lf 3375457)) (node (lf 35736342732825) (lf 4228341807) (lf 68726792429645) (lf 116558702215196))) (node (node (lf 7231862348606289805445) (lf 127005875364007) (lf 1522266157712302098) (lf 8255299679)) (node (lf 46731190542357) (lf 8781505959783715651750) (lf 53332555767885) (lf 3457325)) (node (lf 10404368998033204142098) (lf 100617260679318) (lf 13134568226422340206628) (lf 3309933)) (node (lf 106113677893785) (lf 1581121) (lf 7449960551) (lf 98967589650476))) (node (node (lf 24740957921293) (lf 128104984289447) (lf 12544200349672429617172) (lf 3227907)) (node (lf 117108525703317) (lf 106114751733905) (lf 123709890928797) (lf 3391803)) (node (lf 121506572230805) (lf 106115557187765) (lf 108203214782563847118798886) (lf 3219847)) (node (lf 87650737709102135901454371) (lf 1613893) (lf 679987) (lf 126455917625396))) (node (node (lf 1187857) (lf 129204227498147) (lf 1777753) (lf 3244303)) (node (lf 1252017190694215698) (lf 12148170915) (lf 15101321435) (lf 3195211)) (node (lf 6375596055) (lf 103915996946589) (lf 15638241449) (lf 98966247473176)) (node (lf 55528894308389) (lf 1884359) (lf 1900760) (lf 116561118134336)))) (node (node (node (node (lf 2483200005) (lf 2064508) (lf 2483200005) (lf 2483200005)) (lf 6641602578041397330052) (lf 15906480325) (lf 208915598884956)) (node (lf 14161191059) (lf 4228259887) (lf 14832853203) (lf 3440925)) (node (lf 88520954929289) (lf 1499191) (lf 6913024035) (lf 3514795)) (node (lf 53330676293661) (lf 106115691405495) (lf 130307900350637) (lf 1277980))) (node (node (lf 2751537157) (lf 26940786663461) (lf 1794259) (lf 1720442135784570942)) (node (lf 29139004465157) (lf 35737416622121) (lf 68725987057693) (lf 3391797)) (node (lf 102814874558611) (lf 11584834533905444192282) (lf 128108474425541) (lf 3260783)) (node (lf 123708011454621) (lf 1441187619047604256) (lf 16040935654) (lf 116559775957036))) (node (node (lf 86321394720901) (lf 1044931881915957412) (lf 990910679573217428) (lf 3293443)) (node (lf 99516339626117) (lf 1466419) (lf 139103053717709) (lf 3408193)) (node (lf 6936696433977169445004) (lf 103916399665325) (lf 127008828350631) (lf 3441021)) (node (lf 15235063971) (lf 5704818693) (lf 2056371) (lf 105565330604086))) (node (node (lf 3288473609) (lf 26941055082509) (lf 6510288921) (lf 3195157)) (node (lf 100615985504407) (lf 12282388627) (lf 53332690051153) (lf 3342667)) (node (lf 12819112095) (lf 9298023808194401632412) (lf 7315742763) (lf 116558433779736)) (node (lf 88255274378863047984037892) (lf 12101532535098593296452) (lf 8389615707) (lf 1572928)))) (node (node (node (lf 10000343173) (lf 56627600613411) (lf 15906480269) (lf 139105067180253)) (node (lf 15944596496403) (lf 7449600047) (lf 14967070875) (lf 3178789)) (node (lf 972865490711134356) (lf 11437512780695877238806) (lf 15369789603) (lf 3391845)) (node (lf 53330676293649) (lf 106115691372703) (lf 130307497500845) (lf 100066832859176))) (node (node (lf 84122371432581) (lf 26940786647049) (lf 51132995625029) (lf 17249050849)) (node (lf 83417800140907063963435012) (lf 35737416572945) (lf 105180088500219139439820828) (lf 3522869)) (node (lf 981871590655615122) (lf 11585104749883086422042) (lf 128108474179749) (lf 3482023)) (node (lf 7084274890716363292816) (lf 141300197744829) (lf 974947) (lf 1409068))) (node (node (lf 918828891648401540) (lf 1400875) (lf 14564352199) (lf 3482023)) (node (lf 6641530511650192507012) (lf 3557187603) (lf 8265136760400524181660) (lf 3547567)) (node (lf 8117414157133615890572) (lf 139100906021037) (lf 1071983720075411622) (lf 3359103)) (node (lf 24741763391523) (lf 117111747289221) (lf 137454121795762) (lf 126456051843126))) (node (node (lf 10805715085) (lf 97318390292621) (lf 1843417) (lf 3326231)) (node (lf 12282224791) (lf 1387137825643986964) (lf 12986944728738600517712) (lf 3424597)) (node (lf 14966579355) (lf 35738356244511) (lf 15906726115) (lf 1245208)) (node (lf 99517413499043) (lf 181426532859980) (lf 1007675) (lf 126458065109076))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe7c1ce806c936b07cc0f387a893670b3c45249b18b8e111a272c591101d1386272840109c126be2e185c1132d26b60e383028d7303a423341c78d72071c30b49ab81d2139c23349a983f209b414549a784da076a4d2c2db060d268e3ab8612934317d431c46498e9a1924001499f88d211ac4cec43709e5266e16483c6933311ec23349978606265642d8448932717e425b8616932302b44c346f78dee0ffa4c7c3030d6e04224c6c473016a261a4c5c2ed06ae0c4a4c4c111124e0eea4c3c1130d6e0c0a4c2c5870c550c7e16c831e91530cbc19682a911511c0e4bc87030c2d260e305891693031774189497f8622177422c497d86ca0c524bdc5c90b9a1864391852e8a2f145428b882092f312c422449778b8e11224bac2d9060125ce07680eb105923760f788dc92a30f544a848a78b9e1122352c8a70d4925c6381844892df11fc2f64941859a0b1403648b98322140a391c8b90e4522b61b1830c8d1711dc4a04689915a1a22342c74b0d09198e331868a8cdb19b4032496d8d6e044a4b5c5d50a1a104c22a49698db21b1448f496780ba0a4a32fc65f0d492596115832a92c719042f548318bae00240498831065e0aa419649618bae0c324afc82f04911a8e3a586a292bb02bc4a0495b84920ee4417c82f0d452566251844e92af03f419746f18de20ffa4aac18f0769254e03483a890bb1a9439f86868dfb217437e49518a1e14b24a7c0fb08d1253610d8242925b11cc0ce810c81330264496494b817625262598944928f14c42e5844a928b11c41ea844e9287120c2f64941832224f249fc475127b00f4089493b891217b249cc36b0c8218b249bc0fb065924d605a844a822f045c12a4933844a0caa384c1e904911bce384865587fe1954379493180ba0a52497c22107120c6a496c17b028124ae38b8688925304341d8c3b1124f20bc342465d8d721aec32e865f0eae1c8c30c85c50a5d24961af82710525248e16d88508377242410682590a86151420b802307c906a60d481ba924303ec197491f8bca088c18d491d8bf20dec30a883d0765246e29785c50c2921ee0ce887b0c29246605a8308922f0bcc1cb8348922b0254489c49b027d24460dc82cf0795243e1a78890921b021c036490b86ce18a2484c20d07c21512277c4ef086e1192483c3830765241642488fc8ebf1d7c3b086b4920720cc3a846ed81a61162325c64b0dda0ffa480c2db060123fe3a7864c91fb17d430a41c78e961d5a0e0c1c100ce071a03bc07700ea0ee224fc17f093e13ca31ec0b508ea0c0c2e7844a8c7718f42de863a91f717fc19c48bd8b86172431c46618b8a172429882ab90560c02152c2ab054a096a226c661060e17242e78617089a1c0e3ab86ff8e961bfa330c6b90d7a197433087570e0622f247cc5e3071a0c7247bc5c90c2d23d6478806d026a0e8c1a448f184d623c2479c6ef07fd23c61d0834691df0bac18748ed84da0d32475c0cf11d3136c473c43108ad22c61cc88b091cb05cc471c349069a23460bb88d091c30b0c03648df86c218a246ec2d9060d236e437875091b30e5c19648d7845201b246ac85b0895234e136828c91a30a9c03648cf91260eea466c2110b3a150a465c1ff11891a563aa869491930eec285c893061106fe285850d02f206fa463c417082a1892462c3710619230e2fa85910c29230625e88bf8bf2185a45ec44d1177171c30b46af84fa1abc30a48b98e7e1d6245bc22505ea0cba45ac305116720ac29848b1873601b2457c229073a0cc2456c7170eb522ae15188a982ee01b2453c65f0d751a6633186988d5f1d6439f86ae914b0b1c036471f8eaa1c7a451c1fb06192286177830c913f0d9c186489d897a1862346c6790e9e1a32356c7550d59226e1b3830e91330bc4061830e912f1efc16487f6912b16743134893836a1b5a448c2ed06191c863a587208d531a4439c86a88fa71f1c32087d28a9b153431b488f8ad617a2446c56f0be11c3e437870e911711ec2f646c18d821d84340488980ca0ffc336874f0ddd138e20284e28ccb19943604887879e1162332c665110b1b541da4883899e115a440c60909b618a243fc4cd08ad21f62b585ea90f720f41dd47158e2e1c5229fc5e70a7e116243cc4870bdd21de28087538ea61d543884875886211a2439c2f101920c3a438c3e108b51b2e33186ca90df1d843af486d85d60cb2435c6090bbd1ca6394854e90d31d94362c74b0d89219e175822b0656156c2ae8521055a16e2432c47b0bdd218e21985de90c306741dc46bf8cc61afa42fc43108c91ade35b885d8eaa1a0a42dc8470d79216625e8616837706ec03648578cca10a43a0c7410ba121560ee85428ceb1b8c32dc0650cb619d2429c05900d921460f38300909f07cc180484d813a0c3a425c1ef0601212640f8756908f1984381484585b60c0a420c19d1081210e41e83b490830ed441fc617107b1b5c41dc7550ea520e624385ec906f1d8439448358daa20ce3b086c09063002c1188093065d20be3a586d880a305240a38051025604a4416c00300ca19343a7866c8ca3000c327c6510c9d20ae35d88298e7e1c8a413c2d906051b7633186dc904b1d5437e4823813a0c4a410c00307fe193c3a486f0903f197435c481d8bf2185240dc139069906d63aa86b6834b06d40d2806c9033088c2a785cd0635) (ReplayFast.packedGroup 6 0x1dcc31f89f310011aa609786a904d127ce1bd82d9016a0c0c0da86d7076a067440441e983d2205a030c8f901d627cc0308972940717fc31b8341053615ec39dc0650e7616d2500c2ef13ff07fc18649ed85de002a3d0c4f50c8d07a60f487a106ea27ac02d815f01ae1f424f5c3750fa2232c4f1c00b0eab0bc4062830e866f15a44f1406386f60b843c789550bc617fc36a88330d9a21bc47c8973063623ec31b80eb00c60874001c57b00061aac13441e9866e1fac0a182e106f61d543b6876f13d20dcc36a883310de07a431f89fe83d30dec4f486d510de1b3441982e1028618a431685f30b0e27ac47c89ed011e05a40f489f293f30dcc3e8475586f627dc36a88330d9a21bc3df837b0eaa0b8448f85e30bfe23e431b863901d603b44fc49ff8ef2178c2ff88f90c7227ac0b784e913fb023c4fdc12f0d1a03ba4fcc5ff028627ac47d848f04ce04bc34886f50b6927de4f487be93db0ae44f583b3024e1b5c0ad86ad009609f24f5c2b907660cec36786d69047077441149e985720eca19bc317066d25ce1c685e305c223e41d6831a90170dc43b947a190021dfc3f58797015e063c1bd89550db21a1449f4775815e044c086803300720eb43b047738c5218b41c4c6050c0e1684203433790020cdc1c4879d0f421e7c3c187ad0ee625ac3d147738ed602bc237837b031e255436b86d90db620943428715022611fc3d384b30a061a1e1fa844e87130cdc40083890f821ebc3b687b10d0e25ac3da46878f0a11bc4f64389866e20041c487c30fc61dc43c4868712d61f5a343c0af08de0ae40c789ea87130cdc40083890f021dcc3b787690d0e25ac3ba468786f60b8415c83b30daa20cc48f86cd0eaa1b6c38a886f08de1a1c23f87788d0f0dec25981970a06140421182e10bc617fc47d863709d2099c3774389900227a41c443ad844225ca1c4c68708de0e241d6864113ee27ec3c643898d0e0e243cc43ad8d0e0e243c383ad0f191a1e3f287ed12d61f121c4c3890ceb27bc40b438993f217ac2b0838908fe202a1c4c03d015e12cc0c8868b0d021a0c34388330d9a1a5432f81490cea013c1c449f988de11fc4fc89fb832212cc057803d0d161a0434186870d0a20cc3668695104a197c3898149089e140c02783f30cea0e2602883890ea927e63f887cb075b0d9c1d649e9857211bc4f6878b06f600f41d986d50db21b34437868508fe1e440ce89e90222028c05980ed13e70b842f185ff11f60cec31c8263091e0e9a347c68f025d0cde19b89f293ef190431f87f0905b09844164973843a25ca4fac3d7089d27ce40b89f18bda27be32087f6927b043c340883311f119d610e81df048912ee33a83ec866f200419b87b10f3e1dc43c484750572063c1dd86d90d0a02bc49e4337866e11d43bf43378f2e27bc3cd87a10ed60b841bd8955015e063c36a86d70db21b344128685021a044c01a803b066e124613188fa866f03ac05782e10cb225cc1308337067212442e38601089212ec37b49ef8efe27b6057818f13d327a41bd87b3057227ae01e83bb124e044a4f4c3b50db21a1449e496b86ce19041d6c3c9079a0a8c1d688f580ce0b42479c6410bd91d862f1831a8eab0b841108261063616f419c474f896e065c0a3474d8baa115a3a5c2c907891d261f0802d0b460a523a3c2f306591d161368733080d1d0e16c869f060606d4361473f8c1a128228ec51d0bbd1ce617d82f900151cde16e82df0ca11cb620d841708b50e8e09a83a30689022e020808a858b0d4416282cd0e3722c4036813506891c5e17c834c8e1b175422c47078bba116a37cc78303de1e4a34fc2d90639192616c831a827b04f400541f78c92194434f86f10b1e07da369c35d11e9196636986588d271b4c349467f8da619fa1ffc70d07fd0196386806480071c3400146538e72194a37ac7390e6d14663a485188cf71d2433d46e18e921b8236fc74f11e519363a7864c8cef1d3c33b46698e9e19a2335c74d0cd51a9e36f86a68d631b7c35846e78e961b9a337c7550cdd1b3e3aa86ce8dd71c5c37546e98e7e1cb234ec73f0dd1124e3b08492839f1d840e745d18e8a1742339c7470ba119be3a185d08a331c6c28c44938e0e124a217c6f9085d0ffe37a83fe839f1a740e740658ce60192335c66b00c9195e33780648007195c00146538ca6000a32cc659000523d617988f492bb11c44ae44cb899625aa492c599124923c617988f091f30b8447c48cb85de232a48ac14f1229279e4bb861686970d2c03249e581de23fe00188ff0cf126b625e89ac8c9b193400149e387aa0fe24f0c0e908d1277e137828c93bb16b415746cd8ec21b32455c0871155276e07e832c8e831d843a049d984da0d1a399c60b068d193e05e83a7825e000c327868e874b0e9c03583a48ddf0ffc2da86ef0e9e1cca4ebc0ff0659229e453830293ab106c20e829093a72124184497192e2185a4e8c0fb08d52736179835d1399273e17989cd8c1609c41a349cb83de203a4e4c443088d1a6e032866b0e9a1a6a4e3c06900ce0eb24d6c0bb135919c62fa861686971ce433843458696175c1a249c583de1eea4e1c2d9123d126624c849b06911ca63b08728938300c409044438b96110c29849bf81ea119a46bc32d065603dc46b49bd84520caa0e3c5f5038d26ee2d686369373125c24a8464936f)) (q (ReplayFast.packedGroup 6 0x7741204a7584220dbc5084a2b88e2113c3dd83d11111110e23884b10c2e1d5c39086ff0ea20f542b4894514ea20c4223858f0b12173c2e0842d08861bdc51581f10cb129ee3f38a79909222fa50fc591143d29de1b2830e8dfb1bf40874a7587aa15a4539c52d0b96111a538c33b011e29be19c833b0aee04bc34986f694db02bc0c7893e906310ac2558a5f0c2d14e6175856b142223bc10a853901c220c42ef49e393c61e12535ca390f1129a61b780c50625299e175831094cb26dc1e44a6385d628443f4c30f041e07fc3f44a6188e625e2420c4b11081124e41d8616825b04b42494a5f8eae1bfc2234a5d885a112a1bfc16302de14020b0c37f02c20ed252dc2e9085a19ba121c29d0532090a0b0c1610675296614c86ee925f0b84497438b85c203b41c54a578de2144c3284a55856e0e141d94a538a4608b42ac48ad842222b24a3c71f104a0f6c0f8894694a303c40884a4f871a18da397c59307fe1cba526c2bf03320eea525c79706de1efa379c3c513ae250225fc6f3097d05a60b4833a948300f41fd47098a2629020efc1df0ca200cc38441df83be087412143ad86360eb418e4a49806607c4124438b87160c72523c0a31041291627386388b3706741da4395872a203a15dc2bb04910e562cd840687270e541c9866c94871cdc3784a4183c614ba51fc2dd05be07b4328896a941718145054a3d832e0ed2498c1ff1262101a009c2430026091a51dc0c51473035c0054a37894a140251ac59d101d190e3218808946724ac0894a3183160dfc1da437d856e0df41d94a2f8b3a18aa249c42b094a13a42494a2d885a23fe47f80f082cb05940b386388f2717fc27587929457078c28984430e81018603087aa945316b42ac46c191f21b044964a2781ae083c18a4a258bfe1d02030c061102d2876187885583a200a43f4c0c500151f9e16d8a088f7710ac25284488f270e4431c477580d6019c16a406180c2200237cc89306010e261c089e881330e044aa406180c21dfc04c8a1d07121be42f587f70eea079c3df47758eea1faa392c5310e4e1c9435f8847060a173c49a477585b6282435a86cd0d7a24ac35d865f0eea20a442380b50f26203a3bac2db0ac202d42b587e10f7e204c01e8475127e0924122810f00f60ac4159821b043e03a40b183cd07960cbc336836d06f20bdc17a8797001617fc006833b02561932325c27d04f2014c133864b0ccd1be605a87750df20dac3f087b3879a0f241cf89408eeb167449c87f68df31f943f982db03de282435e86bb108e20a43c94389943a1dd41c486f88f2711d437a46f9816a15843f587bf108a0ae40f3803d0d490e2605a87b30fd2158405a818f071218b41ba87930df2246435e86bb08ea0f544238829128d1ece05a859d0fd618b416d803d08ea0dd44c3818f0f2d1dd650e80b50fce1dd415c88550f66233c3dd88450d7a1aec2f48847105211bc37a48558fce02d442a87e9940a1fa40f78a2392321af4495893e940b02d44fbc845036a1b5c4e2c381076921560c7838910aa18b21c4c85507111dd650e87e70eea1fa40f789190d7600f42b4865f0491233e0f389c490ab0dd43cb47e78fce0ae43df859d0c4a174c2a181dd123206d436b87eb0b3a18b41ba838114091f9e05a8855033a1dd417f87e68d4b1a941244775816a1dd242ac8cf13ee167431288c90ba62152467c8cf1089287605a86410c7e1fac3fb8809070221140ce88930769286650c846893ef1ecc4f5c1e7119125ae1c283870cad1dd63ba8844813301844fb80990fa1202e28785650a5d107e05784b313d6257204cc41f12d602641b387f68133202c04c441f8efe107c3f049eb8d0620944a246a7807a287220fc5ed08fe27ac3f542198d4e198c50e40998bd60bac316862914220c3c30286070a7a00a42d38219083e00240e880e1065e02640ad496b8f861f5c405896a944306741dd45958b3616542034a1f83d614ba50ec2eb0492091c0ee821b06220cbc04e80e9021d286e0ce818f0f2127de030877f0c8218fc3f587e10fee27ae1c08809033a1f444f58373076a1e5c36c868512b927ae404819d0fa20bac508830f013a00a449f892b0db625544fb89eb0f2d286607f84f308c9285e23980af0966112250ac2a90461284e28d856b0a852846175830c941f02a405e8820941b0f5429849ef8cb21f4e25284af0ded1dd60da86d707020eca385c427084607a2030c061102d1bd62b483d5128d018603087ea89db01941a586ab0d2209a4097834083d313a42758888833700e40cd811280c301843bf87d3071a27bc0f487f6809f0aec027827c83d320042ff85e305c207a450486b50d7a20cc366886f125618e431b87bf0bc6192411088f901da03ac170891f0bfe23ec19d82670b6a1bd4247870b0d2213b4097847303221dd2503c42d08911f4e3e987f7062e25ac3e847d3940e1f1c3e981e887130e243144a0b8c0e101a503c9ef10151dce2d08599080d07a61b5877280c307a4030881685ff11fc2f4406180c21faa031c1b50dae241a030c2d906f6018c5038a0b14121edc4f481e70daa0bfc41986cd10de02b4058806094170dec0da86d713ed281e3b689f393d21b5c0da885080c70b6413a877f13e6281c504878f015a0bfc0f68062941302d41814a0786f606d436b8a0592aa1e5a4f9c77f06ea) (ReplayFast.packedGroup 6 0x252259ac4850bdd2cce1ad88a2966310e407e846c965f158c2878a0c841b08342f74b2d884e067c2814b2b86ba04dc0ae4ae3958e2b8a1fec42707f92ca62e3870e964f0f4c1ec882083030cbc0c0832a94e718643ab86ff0e4229ca592c1f3060d2c8e26384069643116422b841507cd2c7e17880c506211d4e0c884b70ea6140a58ec09d03ba0c4258dc20704b924ce17a8932961b024c1964acb8b0e15024c1c22b065d1c6e0c08aca859f0bcc1cb8353065a0cac1148225161a0b24167806d0e3605ec4c18272963317841c285b30c6d1e1e0cb84b30f0d2c5e3aa8b110016228e17788a29623035c5884b1586b20c3a589c60905da0d6c1a44b0f8f120dcc3aa8b0f05de002c5358b1184120c52587c7890eaa0c3418781fb14d52c361a9813307892a36320881692c319143fb42af878a0abc09949578fde1904401490388ae0324005487f8eae230a433c397078d0e4e2f183930cda13ac31c478792c21402344c36f0629042e344810a86470b841c683228c030d2c3488889025e180419d4779833a2c1a3bbc47910fd1576170891f0ab7240c30b446385ea08b419742d38092048a00fc11f003e048a152c55507dd096e35e881f108e1d5c4f3416b88ea15a40b54259896e21da018c22b0062095e17b8956806315b42f7820d155e08ac018825904b60a9411585210ab6118c197833105ea0bcc1e0800b1596081c03382d2841b08ac2b6855d0ab2118c2ed832e83fb08340fe800a806315b42f7847f090611ec433822b00622c34231832f0662176c16b82f505e60de42ac800b0fd616b40dd80210082095c4db82b10ef21ddc3b4878d0f1e26343c347778bfe1dda3bcc7790fe21fec3e58a1b15191dde3fb8197076e1b5436b886f036a209431b85c1161e1dbc3bb894b0ef52c3e50b87c9015a0c0a586c22b0ada15742ad85db0a460cbc195800b03020ab4020806c90cf15b42f7822b05d60cbc2318866961715b42f74b09886211e42668a84921b05cc4864b07807a11dc0894b05854e0aa40ed48a1840622824bbc9770c2514b622585cb0a5912a625484e90a01295e2888a5696070b3c16389b700da2b9607b833088fb03ec23e8874895b12b457248b381ee048a0bac12502ea048214bc45708aa02741e788b3061105c614b85030a0201f40b88656814b02941814b0186021734298441d83de14d2099c1b3034601b202fc13302b2055c20e805e95ff06bc1e64afd886211ec22b4a61896211cc4ca48bb9076209425888bb14c12bee1f78af495bb0c0c56e861695f30bc40054af7833a11cc25885008e1f18e4387850095eb10c423d8a8b10ea26ec0c1845715e712542794af181b6220a577c0a301661932576c4ab111126061b780db1302220a575c09d02112ba611183830bc617d416c864915c21b0c3ae8767036a185430b86371342299442884110b5e122c3974ae185b21b7435f86cb15c20eca573c56f0bdd2b962fb861695c7185c30a8411094e1bc2570c31b046e0c0256fc56b0bdd25b6056818f12da0c2256ec09d0946115a56dc309060202c6058873695b319b432b864d0e6e02841814ad78ade17aa4cac0b5132a1d743ab86bf0dfe229a4cac0b511ee185c50485c7132905ae1ea816a95ab128c33847598e421d5c47e466183de14d4330875895a702741844a7785d629da568c385070e2222381c4b10e0521de43b86168b7321bc4d045218a4216e2567c3b5124e0442566c01f005209622aec56d0ab92b2e15683a89593044c08880a301e12b1e2c488fc950f2a1c3ad460f8802100c291860f0bbd25864b087108ea71d4c30d4ac5907623f2561c0d5042225fa083c7510eba21bc36e86bf149a295456281ed03c2041c18185c30e6e195c4b581650769041e05081070ca22b0a562c309060202c40838737158725ac1da4ac1896e19c255fc8fd0706210a555c50f143d26ee23484650306024c080499f90de26ea462caab0b3519ae2358469133e17740c289d68ccf081446243e587ca1502029c66b0cce014a55ec4630ab52ae62fd8ab8957710c422a4ab98bfa222255bc0cd061d2ad6069845900460482559c5cb0a65288e05a8a22956302b4345480b83de202a507c4a5095e283a1f2c02d07c92abe2b685ea955b065c05d83bb1557224c181406380c6299616c884a92c3209422446b786121adc34540e792c2189a071c0e3000a039a452caa914ca26dc0d188a5078d2aa60d982cf07992a9e314862d154b181c2ca4aa3912628224a6c65f129905ae05a816a95431d0435a496f8c7e25ba54fc4850bd92a7631f82fe9537095c12c8085008d2a6641a83b8952f082454ac1fb00152a46175830f0c4617b2123c82f048d25fe188897f05e20bbc548495f92be0eea549c5dd08ad2a461f0800a951f06341da485b90b60c0a4c6c19d13192a361da88930fcd2a2e23d885e93b30be44ec4a8985b20e0c18e48d9840a0bb41ab830c91ab06d4412863c8e4b00a4070466985e623620b5c1ef0e4a17342e588d5060901560a3814902d60154334866c8e4b07bc3924a8792561c5408689ab0a0108c61758a6710da0cbc0e8839d04612a1622a84570e9b00ac1f3470d8e1a10543a64a8385ea0bdc0054a8185c60b94326478b86ca1e2a53fc6850e25287e50f85910eb320a43ac861494fb0bac088811301d202741978a670436))) (q (q (ReplayFast.packedGroup 6 0x1f4441f858909561bc41d986d7036a0c0418480bd0e6d0a863d5880f10261c343e84233872e08ca0fcc32108060d0c1ae800711da09b41448b8303f20b144d48291051627542c381dd03fe16dc1198379116206cc0af809d0fc21eac429880f0fa2237435a86bb106620a44e18758846709b41ae8289058a0a2c0e882ae83f30c841ae826d051208cc150844d115616ec0fc82cb052604d45c745bb84661eaa2c2c893104d11364d487aa854308cc1ae826d05120d1409a82cb0f5508ce1d5826d06ba0be411a844d04660a844ec85d303b607fc5c3444d846a0eac1a1835d000e23b4136828917060a44145858703ba07fc429880f0c361f42150c26d046a1dd43524233854208ca190c35d000e23b41368289080e1d14292860b06420a442c282a30b760c84136835d000e23b42038717026a11345c847598a6a0f543ff4321800e23b4203835d051209b438b813505961eac1d58b83101e161c19087d100c6204c386c75910150c861ae828904da001c47684070e2e04d43a2852503fe180c3864319901a07bc3e742d58642170c18c42278516076c15082d480c70d7400388ed04da0a245c1880f0756113411380630b0e1f844828a648c37186c33087a914ca0c2422287d88f531aec40f88290eae246a031c28904da0d7414981d100c5089e11387aa889b09b41ae8343000e23b41448b83089a061c17c822d12422004113826d05f2148c11681db03ba2e2c3d589a714461dea226c2f9044e08b41a18921171611343d487a5016a1daa3d4c28906ba001c476826d17060d0c17c822d0f522e2e13682f90a4608b40ed81ff0fa11136113835d000e23b4136828917062e5c17c8523045a076c1a183ab0946077422687a9901e2e2c400444d8f521e941ea844c972f0d74003826d05f2148c11681db03fe0a241a1800902be24840724b938ec618da031c34303fe2e4c0314b958eae1734390852e97270be44008b8b0fa1018e136828906ba0a4416282b103fe018a5c8c26d05120d74148800711da1a943a240638fa21fdc03187e0933f267c35a43ab800e23b41d58773102d2e3e20d815a87570eac40b4b8d906621bc51488e1935618e21d5c26d05120d7414882c5052607e417c8609068e0a8c1a6817d03fe07441a188e110021f443d583ab171724844d3c16b0efd23861ae800711da09b41448b83101d20fe2fa883f07650a2600388ed06ba01741448744844f089c4d342cb93520b2c4704b898f56272c3e84b878fa22ba43fb4b858fa22ba64098ae90fc12e0e10085970525186e30d875d0d7e0c0416c897b0fb92c162b885ee92cf0e0c3f0434388620d0a369c4d9080d165e2cb8966868711ec1a142ad8862177a144c26d000e23b41ae82f900ba016420388b10a4a1c5c305817d0da60eac58282ad051216124b3c59f080d1a9615186a490a71eac407856510251c36136835d05f22c1414586a5858a0eaa0a7c455029e11621a1c26d000e23b41ae82f90d4a0d0c100851f160a1c341ee84070b2e1c5c149817d10a51c3628f820108aa151c26c8597080d0d0e352826d000e23b41ae8b210686115426c814f0e2e101a1a1c26d06ba0be400383e7082e105420c89670522075c455815b0686177a352c26d000e23b41ae89d90e8a1c3426c805d013a033c06d8455082e0f744b3829103ba07e415887ab0d4a2e062b4880e8d4b1dfc3e8803d0d4a0c225bfc0ad031e23225bec3b3112629925bdc627083618a25bcc38d0ec123de0da883b11ee0c0a5bbc2ed061d138e20184e289af131426b8406816f02dc39b46b7815a1ada476c35d0272183439c88ec96eb02d422449478166251a503c0a3140d0e661cc834496e70c5418682ef14d529ee2588a7a90ff207c43f4b718962113a14fc639053e18d2539c59107aa29ca38bc60b0e2d2dbe17d800a96db183409c83488e67160c3994b6b8366015c0af4b69899218a24dfc439137d2d9e1a5867d01e12d961c187dc96c7166c2dc86d496c3191c2f64adb8d7e2b6a5afc5f5158e23f430b858f094e22225aec1b510760c2418080b115c52d060c0832b03b60a9c1d44b15819a2c52544c645153d1a6e0f681e10ca1068634d81a094c722f448f49a785f2148c0fc89a690bf10c442f89bb03062c8400281009453178c54448238e0a1c9c22588230a61206610d8a288eef04e40ae474982721cfa1efc3df0e9108362b6820c8b5710c43bb45a58b4a100c2d545398ade14e23a4c0270e9117962f2881892630dbc49845d98bb22d02418c23500c11d1617c87448c070dbc53145f78bee20c2096c6030259277e2cb89de92a3158c4a843238bc60c8a534c2f114d12d6e3b987be91cb019c4724b5992c2202251aca350f7d277e10089de96af067c32b485d822221741204b558d9619ca38ec7410e392d4e06882090621221e04e88868ccb09c41a645998b32189a2aec6650c910dee2fc837b0ab92d46424861a87b30f640fa8530969f143c2b1852e933b06144ce4b4d87320d340e98272969702d41ea844a96930e5c179832a968f2a2c5a3849514312d1e432847b08622a2c50c8455093a14dc1f08b459506218a12cc19104b12d0e4db89d700d90e86179822907420caa5a0c45508ae00ac049800a967f0db426e862c967b1774232499b86d6266a59dc401092a2a1259cc3c707920b1c0994b37815e) (ReplayFast.packedGroup 6 0x164c18045bb88ea2d2a12cc4cd04b115de2bb872e8b5710c442f84688b2726d4467879a8a7714ec3124573958e22222a9c37509b618ac1f484550b420f9a290c6e307d913c64e7840689972b1c0f281f688970d8444043e988aa00ac22b425988aa115c463874c81bf037c0fec5e30fc1037e2f0881304b211fc22580b501be08ac2b6825908de040c55783e904ae1fac0fe84cb16b219d442284b104b5112e12c81bf88f6200206fc1bf04b211bc06f85c10b7a1e9c3d6847b0f4a02d438141bf84b21844225856d0bd611ec40088090cea0fa40ce81be899702d42e085c30702211446286bd100a211c5a543e9845608342b682f3074214841f441fd8a3607f40dd8a9a8897037c3d542598bc2204c06f816b96161eaa06fc25902d608d406f82fd10ca203c2b08b890896128c2e181c7838e0c02225c47b086216fc2e18afd08aa02741e788b481bf05ac06f86751115104e1f5887484b305ac06f85e104b2112c3fa425982d610ec2f085bd0826132c544844b100e10c423d886507de11dc5458a1909ce127424a8259107e11543ca80d90a6e2d12265c5e10bc605ac22587de8827104c225c56b10c9104e40a83198c82222a0b5c0df0fee178440985e10bc60c643f0880108262b7c0b5880e8827205c23f8809096229ec01e86f90fd603a433443e9957a0cba18cc8130c8221f43fe4107811e04bc34680f081bf037c2dd85e30bc2170c01e84130876112c3ef880707de11fc21884ef10ea03a407e83190a4e041c1f4883f15760c0c4c7802b07ba002c40f819903162a0c28f84070db21d5c2ef85730c16295447e86710fd6196c20883890e62164a083c5e10b76112c4038413007a037c2de85c30946133c30b8795020e063c4c843198bc210c417e85bf0b860c6440683010ad2207c14b875715a9112e2dd844b0ad6132c404444b88262cd422544cb882612142e184cb103e272c18044cb9702104c06f87570ce2128c40785bf03de10c414b444b875e037c308841308f6191c2f444138f7a203c20980df0a3615ac40085c10b8602d450484750d7a207c4238757089623f41e78aca8827178440940df902e1bf42f080df10250fa604e80b5107d037e2dd880901be16ec17f8abb0c7e202a17fc47f1011037e2dd85c10b860f3c06f846f08fe11ec3fd89350e0a1afc50440df8b76178c06f896f0fb5037e2dd80df101210ec31f888f07c6104c463850d0c12061c0dfca050fd5037e2dd810305fa06fc404863f111e20042d58b090056105c46384cb01be054431641bf8b760ebc0818809087203f4234846705ee001431f84f105fe223c2aa855307d20f9c19985df0b56104c30480c712a606fa37ec6fd08de128c2dd85c10b8611fc23d87fb016a265a37ec6fd102e128c26685e10c7e1d64405c88f0ffb203c3dec16b10011d663ff80b508ea26ba37ec5bb10111be62e080b508ea1bf45ba45bb88ee16ea329cafd018e036400545bb833a178408185bd0b861be40ee81ef0ca61ff4405875910f60eec2c386d7036a0c0c04e85bb142620fa3acc7fd0ca61be40f381ef033a178445588150f7a20fc04e89f70fd60d7c3ac48ab8df208d417e8b8903ce07bc0ee8a13146a205a405c6f90ca61ff411f880b013a2bf4400483f95fa1ffa2ddc09d15fa16ea405c19d0b86261a3fec6f90b861ff411f898c8ffb170c5518a208ca7128c37c819d0b86194c4c38303047e1ff2329c6f903da07840ce85e30142194c2cd83bb070e18c411f85010e32198c47f81108ca707840f685e30db21b6c34287150a02194c275867d01e200f408847618d2204ba37cc19d0ec21be23fec6bd103e1c5436c85010c620ee237cc5c30df20eea3b0c2bf033a178c2e183010d7a207c49586d90b360e1c4b5867b160e00f40508a508eb3182451a862a8e970bcc19747458ada21e2392c64106aa189a38bc63f0bd9157e1b9855e8dc71964371470d835e1d2a204c20908111a962418ae6808f011c12a461b969a0d222dbc4a3130902de05b83088abf0334477453f81aa121c43c897f0a7e080c10a844d886a002a204c0d10629100e2af857087470dcc55b434383ce0c22190c2ed16290b2e1ad830e855f08444c542a1833e196a144c22305a909261708b788467284439288ee844f0b641c1876083f3241c41e88fc839313742648406822b0d4c55488b1167103963238aae817b0ecc41e88c280eb004403187d106ba0be44ff401186ba07e415083ab06ba09b40fc828906420e8c20185b70466113405e837913b217cc00388ed17060b2c204834305f201d4008841b055e0a4a03ac26d06ba001c4768289170607e41d182cb064211341a184030b6e08cc05e837913b2174c17c800903ba0a4c113841b010e057c0728747022a2c12008c2b110a61eac3fb81c9101e20043e88385070e186c03a88c90776257c04e801101521b5c0af8651107606c4571880880eb061c0af809d06121aec40f87a90cbe1d5c2c482490c2e01d4576461b800e0024072861b030e057a30dc7f70fa223241dd86d7036a1c7c41d83010c2e17342dd8531088a20022ddc7fd016a1dea226c35d04da0a240fc80bd06f20be414582af83a20caa05ec35d051209b40fc83a305960c84204840307560d0c00388ed170616dc11980bd054307fc50840bd86ba2e24150858705220ac43fb880f1002)) (q (ReplayFast.packedGroup 6 0x17ec40781ef08e20f542b4823b0d861c7c4c385b70a6908ee2b483d508e20e0c2a784eb14521924110898d0dae1b94388876304760dfa2a7c2d909ce152c11189c307de1b0c36384650dd210a42b2850f0a9e19ba2fdc9250f7d04864d88383090617ec3f585ff0c721d9c36e86cb071223e40748ae10cca1f44066863b062a04840d689848ccb0dcc1ba87ae8c77033408f45fb936217ec27cc4f90fa10bee17d81370cca101a2fdc47107ee21441c18b81101e0f544c686d70d861b943888763138628a432486390c7608842fd85fd112a0dfa428c851124b01d4005860906c228bc26484dd00b6084c492840690a30e0c42887be9363095c3f049978c120d841388283039218aa469c42d132d1ace41d86708583088c124406580ca1acc16040a783fe234a01bc569014e0f5436186e5006e0fe22c2c0bb0b0a0ed227cc0cd09f90fee16b85dd0d720c7211dc4f909ee0ee415f823b07f5225625786ee80f301e428143f781820fda41ac2ed13220b2a3f7c83504911e1e15f8193077113fe37d86ff0e2621bc41986390f4622f431d84ff0bf617f418d84230fdd0a862ff87870fd6027427e418d831a0a82421c8430ce120fe108830c906f26c431b4805857e2d7a3f9c3dd08b51fc601383e6817b0ae405e455f8eba1b744f443f785f60fda27ec2ed05950fde07a855e86ff2cb41bf84bb07f20fdc11d842307722ae427e86388bcb0bec2af453d8a7a189a2d9c2ed10d5004e41b88330706088c48f87a30512179417182e502de16cc07786790cfa004c326459d8b3a20fa01bc03704762a0418d47ef84421bba3d1c83310de298a3a6c2150406002a398c38307021f52009c34b057e004a2afc439112907ee590802d08b105de17581770abe1aba0bbc04301aa0c440fd820b02ed1abe06a831116a62a522afc0c301e6048212bc80504ad068648086b5103e1b3436c837c80e717d415c88c30b221abc05e875d070e0e1436e83bb00e6068222ec4bd016e1d7433843a985b6272212bc73104ae1fc20c0c20f03fe05de2268b2080d3157c17580d515220b2c188845d08ae00b421a800b03a2060419583a902ee01a402481248e631cc43a6864710711d3612b87310f46120c3f7874d15be1fcc3fc85f508851cc612b848313e11a6e1da86d50dae21bc0da88bd06010ad639b8ae2854b191c4a1425789061cc42f7848301f6095c335869b054a007c198832f0e960de42ee87eb08ce17fc27386390ece1b7415a466b81f619aa4ffc1ff001527ae35f8ad308b1275617589cb81f6118e04184631321263e05b875c9153079c28589e88d3703ec231800a816f1afc36e869b014b02dc16f80a48d37295434d83b5131e0eea449c35b0619020e07d8121023e020c45444fb89f60ed2317c4e9146d0ad60c383790769070e44989c482ef05dc0e183a880f70ed41d9807b056a06822e2c09d062107a631b8b190b5e07a22a7c5c50c5e153a1bbc37701e626ba28ac5150b5e19bc5c948ed897a23b24e4caa1120126be179874b142a0cb241fc609107d229e0da8825114d214615c885093530ecc1da82bf03410df62ff82db138a0df40b081a1070201ec1d949a7841e002a4c8c0c301a2002a4c7c2bf12d51a6e0c481930cad02de34d80b681730e1c54740b7816e0c02053c4b3104a25244c380a70172078c328498d87aa1c7c41281ef0a62261c37a85110a26283a4c3c3d50e3e20944e489448a030634280498580420122391c6090c4d18d6391853484871bbc52a882f04850a7e14f86ef0c6925fe3b387630d7e1c7c580489391262402428c3b30daa1b5c43781b5117a21423a4c4330e91254e0f38569143e16442e6868c92370ae44f548ed817617d44d685cf12e123a60f3890111260e2246ec5ff05b60e0419d86d10d9a1b3c40f86d50ec60c0452a83b50f261a6c5ab416982d229c2467c31104122c82318c19d0b7a11cc25888410c6221da2aac0db11d1095e07e855504ad232600e87d0918f0324455c0dd0015225609b809a90f7168414a480b86d62252376c3e10dd90fee25d83fa82bb06e40d3806c803b00740ae470390f617b206fc5e30fc5007600e80df0c8a202c381874d0fad202e06f887b003a202c06f86410c8a16f43bf88171012203c2f187e1161618943d5844310012206092845900462c8243dc4830efd217e08f812501f20114036483f86be189a0e1c06903851f7e065803f807e049200ec01d03f91f5e2f085e30fbd1ef62f187d6803b007441f87bd0a0f122458580fb0bde17b41f7894f08d61774283892104a2048a41fc7bd100b120c07d866b0eb317bc2e1c56d07dd00762f088130f5600743de848915be18942df85c317021d640f7830110021aec4148a0c8eb300743de848915be203a312c0fb107e21922aac5550cd5007600e815d900a17b200ec64701be1d6400e870309062c1200ec7590c221ef424180fb0bde19ac2aa892106621d2c2ee8a830fd6119c24f8185075213cc0348495003e070c33a85c30196047c0908187003a27140ae86d706ea06d4312483f886211f455a8555150624823acc0df0eb2202e56f880589061ef606f877e8eb31c0c3a6c4830e6303ec1f7866a8e0717843be45538862154a37ec18b15b11be61b0834888f311e41ee8aba894310dc25043dd87ba101a371c51f0bbd1a363d483008c4b) (q (ReplayFast.packedGroup 6 0x1b5c36c88250d0a19e623986870225199e176884c881f1f8402987aa820b0884120810505a909f63d889970f11014e54083ac801f003c029407185d6199a026c27d04f20134038826704c6291c089440d8e321b742cd440b8ad2261a0bac40b081a05d202ac4b3015e06741da86d70db21b6c41286850e2a0fd200aca6d015e1a0c3428695104a1b640a4844f07760ed452a8a4d002a103c15c80548cef006c3e842cb8fd60bac436832b06b60b2c1868673812607442fec02900150fd6239844f0a060fd4089401b80361fda128c12f0af609422e8c60911bd006e400801b101104e62fa86d50dae21bc41d88f70c6e23f425584b90b5e1cbc0fa81388b8f12f442145b18bea1ad440f886f0db21d5c31b83b514aa293447e8671031619b4208857509561b7a00dc01b0b421616530881682e316c437840338066044a09cc1b511ee0c0c2558a428037200440485a1016a11cc0ce8a050fd6006c1c1838702720d840b8413980360e1c1c183790b42067450287eb08e602d409c817189e2229c36b86830e220eec0b8892c89e312cc3cb413988e602d427881390d0624b407487470fc104e630480b5036a229c504891909460b5c0f9862b0df21ccc09c839489e31f843df86090b0a0bcc37c813909e1006e2d0819d08e602d41da88c50daa1b5c36c85c90b9e0b6416e82df10de06d441286850c7224d448c892d09d6006c47f45a181de1dfa2c2c4dd0b4218aa0b8c1710cf603c41f1c2df07c5122e24586388a9b1f4c33f80f08a2f17f427486388a2b25ac2ba863689f7033434444c5909e16445a844478baa183430587f282cb176c188407b8bea0b644d683830a2a059435a86d50ea225d4413807b11fa19c400b80a9095612e40fb8517039619cc365822682cb0b641c1883310de1d042a6822680f70e0c1da807b02c605944348a2881df03bc40442a190fe213a077c2a101de0e96323888a863b0354357843506370c4410588ce854303bc01b848704bf1d642188a8b10ea2b9c0c184f3080213145424257825e094634987d2835b0e0c1fb801881df03bc152418782ea1d5a05fc7510eba21bc36e84fb1341006625886710eb61c5420487570dfe0e0c2fa875110de18dc3ae86dd1066241c0cf8299017e19b42e78a8112f2006422341758e421bfc55984468243226400540ef90021fdc2388121136200dc0ba848316160e0c0cb8585035a1f4457383ef05420d6c27387eb08ca2cf42148a970622027417085ff1026203c28780ef129105d601b89b10242120c12b817513f21e5a0bac5ef02ea0d843cb417585b20e0c0818186824300dc09089b1070605d40cb85850fa105d624187d113620b641c1803704ae040c2f78175030f0e943f585ff0b8e1ad436a8845138a0ecc04e81870562049408f825101d2217c34f86c30d8a1b3c3b283390c6e097c4ee4175806e26c43cb85ef0b862b9c1c1831b01d21a7c36181b502ea1efc4ba81f3101d05d60d686110756002c103817486371824234846b0bba127c4ce86f8817f0c6c05f831c8b8f17fc16c838310661b344378a2906761e4c31c808f091e27ea280c2d910ae0472204c4eb0a010f8e05488d2833f067c1dc807d0a05048645188990812002a077c8470ba102fe05f84490b8e048431b867d053a0d2a05fc08d01de19e433e8677069602fc14e8019106d0b0e0548a5c835b10e407a85ef0b8611a20bac37515ce010c065805b02ea049401781ad00da0b0c43d83e28d530bb41ab830f061a030c06889fe806f00dc404469b934e0c52332cafd07de2a2c234818315e500de01b87f68bf720cc43788e10d3d16de3a88616806f00dc15245a78a960fba1bfc34706fe0d32024c4170b4d00de01b84830092157621880d50bda2bf422c8623062a21cc187802d13d9012602487d08a9f20cc3d189ab051104761c18b8c8093095c24180370fc223ac3cb83830862065c1da86d50dae20cc0da8a29104e03a404e846715fa116424a84f300ce05e408e80230091146629184f889ff1b8c00544f985f221aa212c5b50dde1cf4212865a87f720cc437831d135626821fbc19707ed00de01b87f6854312cc0cb870f0b8e0a8201bc0370f55048621680ee806f120c09089b1006e2d821fbc3b50dae20ec5604037900213e427584e70706065c259858507ee1f442f7856110262b7c4078471006e1b5436b8833104a261c1fd8b1d128900de238819707721e1c15b86570cda12ec01b43f789ce0e0c0a182230fa226fc1fb87eb0fde28f227cc8010706065c25984f90a32204c56f880f07aa11c427f8b29088d14661c182230f46063436a87d10fd627a417687bf0596232c4c844f98706065c16c8aad0d3608dc2ae43f78c120bb41ad8835061a075c0e985df068e0d3421b837f82fa04fa0f0c1d3001504863cb8121054906362ff824910d218e2090c8011362120c09084e7031a07843f58383137e0dfc41986d5071219943e880cd156e0c54177800b0747083c3df437f87f60e8c3e8423b95be0fba0f0c4f9031b048427584e913620e0c08182d904761fac2ff8ae10ece18dc0f088f9049224bc48f821d031a19cc21689fb11b906362bc85b50e6a1cf428c818d03de070a0f0c5ff07060b644f986c3106606d436786d5108a25d419d833914aa02a40f0857b0d5108ee241860906c20e0c16c89f307ee) (ReplayFast.packedGroup 6 0xcac49980e901e207043cc80af125a1a0c34286950db21c4c0a483bb0a06275c07e804b05621084036808b001501361d780ef0876018400d87d1001e1e0409387eb020e1e6408284a5095e066c3f580b908e606744f482b9009a1b643f186850d4601da082c3af0876018400780ef0f02006c3e881270fd6041c3cc80b9007a04140cdc7c106de05c43aa82ef02eb289c005410588e606744f482b90db21b6c34286a30e2a29f408287e282e30dbc3f4830c824f0ebc21d806100361f4400780ef0f0202e4239819d05da049c25984a5095e1e641ac80f10eaa0c341878029013a002c06283ab0f820ae4430892902e203a43a587e2824f0ebc21d801b00c21f4400780ef0f0202e420683af0876006c03087d105da003c0778781017211cc0ce8503024e1f0402a82b90f3221841ac884d02e9049e176847300320d5c408830f08160274341893e81730de41c083830fda1f8c176832b01e21e6425980b881e30bb41ac8a1d061902e61c087ed05da0de41c187e30656086c19680e908e6067401e811110ba1a0c15c840b0f82204400cc357107d003e1d780ef0efe0ebc21d8019096217d400d87d1033a11cc05f8503001e01f405c400f95ee11cc258819d0a060e1c1c283830bea049c30b875d0eae198c35886ff140e25ac336867b01e224b408880af15de108c385800f0b1a099413d412787021fac1c18379024e1efc176835711b20c34187879f005207fc19680fd0015049e239819d07021fac176838306f212c42fa81270f620cb4074803d0222124c341412787021fac1768357061e0c34014821103fe066c0ce8473070e0e14093419b86f22d94586800a817f12c435987108173185c41e8a20803312c42fa83af0876006c3e880ef0226006430b87510eba1d5c3ad80bf10de1b7437f8715035a268431b819f076602e43b884e70b5a0a64175820d07de1df459885af152e17145154187871621a43c9417188e61b5436c81710d0a00ca026c2e10bfe0ae44f486d50dae1b6441986cd0d5a1a1447c8169006601343254071857e0adc0384033816600ca0b8c86f10660eb403885c905ca0b8c31b865102e10416239819d0a060ee436a86d9106621bc351817501660414596807082eb1b6434286d7104a067433c4019803601843e880ef0f021dac258801906f20e0c1c087710fd60bac436832b0ce21d7407e86dd02ea1da40cb83bb05721db41ab823282eb0d6447788551421006607780610f0212c400d87d107ee1da40c383f70ed212c40ba87710ce202fc00c41878f020dbc338855f0ed905d6175830d11de28ec0ff82030eda02f43bd414b887203f42334127896217d43178503024e22242c4812f87aa061c30941278b1e05d44d141138bea2102030c8090cee1684030835b0fd6043606b8107896602bc1c0810681af0dcc3cb4077807a29f2030c5a1033a19dc03080d706f20e0c1c087eb1626049c03b80af0966051c34b86950d0a1bfc38883f480ef0bb43048347162613f404a807714d6074c18640d780aa035a083c0791479035e0ce847301ae1fac2ff83b50daa1b5c36c86db0d9a21bc41286850e2a1e4c3178113062e23bc04e810d020e0cec19e85cf05d2099c2a684488227067423983b50db61c5431786d90d0a17fc36a886f0c6e1e4c36688330fc20b8447c824906760a740a580eb025e044c348803b0695052e0ce83b50daa1b343f082e111f620cc12481cd0bfe21bc19d84730db61c5431787930166028c1d340d785da13f404e80d702961eaa06bc30d0052035a0a5c19d05720ee436c8685160d035e4518689001501e636d8715033a19fa038c3ad00a617241c940618cee03bc030837907060e043f5860905da2c4c1a38071028613f404a807701c21ec4107830c80e30bb43048347162601c404a80770f6227645354077942200a40f0407185da23bc13e831280c31684239867701de01dc251807100de01e4030809d018a1eac4518a3b09e103160ce819b057e0ec2030c3350c22082403081c50d0e05e40b9843f0f7d01c62d0867700ee129425784b30946103c03c85ff068203140388b0f05c21b0407680eb0b361b5441986cd10de092431b8639053a07a41a58761140503162ff83350c2203bc03081c10296031406b859b0daa21bc25080870eea0712250c63909ce1efc21f86070c0a1dcc498800a887f18ac25087728683168433b80770946103c03c819d11de08243f087ab05c21b0407680eb0d0e18ac2c38a3506820adc54c892e868317fc25284af096622241a585110d2204bc1a087630e3e19bc21f8532868317fc31b857b06821b44342877880f3128c3f5860905da18ac27887bf00f201d41898a691471103e2d0867700ee027410488ef0882028c05984a5095e128c20787e10f56199c343c5d7061d199e17085ff0c5628d44b98a5716a9103e25187eb0c120bb4315831300f3182427887bf0506206c3b94077833a11cc207866700f201dc343819e80f31b6436d86850e2a01e4089466788e6067404e82090f560afc1dc86db0e2a2cb2038c20911462844038802913c5103e0ce8667081d1a260628796881f1fac2cd84730bfe1c3c27586d50db620cc43787150c6e19fc04e80b3081e08264518315061e082457c440f91de1f84124829d081e19b2343ca7f0225199e2068667033a166c33fc4730a06))))) (q (q (q (ReplayFast.packedGroup 6 0x1fac124837b05c21b0c41984b909561b3c41d86d513d217d419c857711f905861768359061a0c3c3aa88a10bf900461c1881301c205243cb82230bea203c093850f0f7e292c00887eb04920dec170804b0d8620cc25c84ab0d9e296c36a85f511fa058453740118eaa0bb4008830d0bfa0c3a070c223070617d400784f50efe03843f5818d04920dec41984bd02a31b5406640e186421aa43cb87bf0abe2162066ca55076a059c4d440138daa1b64351801280330bb400c40718f56204c038881701c21f440a885270ace03343f587e7070216c2066c475132a12ac25c803d08ba1e5c05a85f505e603343df8011135e03a408786810d061a1443781b51076235436c830311fa0f5c526872f0e6e14520a8c7d1016a17d4429880f17120c2440f87a90b621b643ab85890b1e0e141c38a4d15da185a070c5f501c21fac1c081490f2e180c3df82b913d21b6434286a308ea159c3534149831e171a070c103087603843df82b9024e11d42b3803d04321d7442c879702730d64098ca11114223bc3aa85fc824f214c555880e81c3180c1ab8a1111de00a40ff80e1012626ba038c7ab102e204c038800f0efe1f44244845d0bde1e5c2b081b1024e03ec08f412788ba1e5c3bf800f09ea027406580c100160bd406687bf00ee01d43f5884507021ad409c86cd06f9033615c88a903ce0de4184832b129a1aea03bc7970efe027406580c10612002c35a881f00ea1b3436c837d0fd501c60388a67019a0854108820311de003c1d7877f001601dc1bb40cd824e003a038c77f102e0fbc06687970bea003c42c875100e20de407d886c824f2c14089c4890efd04465668a9a821b11fc56f4107836203340924105918616443ab872112a1035e0228124818b122456f40b98c7e24ea03cc00f00f202e400782eb09121c5c4e58814817302e42fa82eb001e122456f83ef0106274406684e70f2a268446d8858817f230c2c881eb0c6902e6175800f091217bc4e58570812f203c3cb83d5097a297c42c407985d6120407d8083116e264203bc4890362033431d8a6701e61d32038c48910de268427389d080c311fc58540558b66022c27e80970bf90136419886f0492206431b404b8ea2012c419821d0491012e17085f50ea21d7441986cd10de1b7447c892f071623ec19d89a10c6e2934047857b091e13b2007c00f101100ce508886d11de19cc195400f801e0ebc21d8676801f003c0ee8033061a0c5417882ef14720ebc07780550fd61dfc08387968067003c0ee804b00c201543f58033075e03bc3bf810d020e17fc3d6804d0fc60b840c3859b00ee1b5425288330d9a21bc47c88fb067618dc0758250809b1e6458f8a67013a02fc2cd88b70db203a4342892c806701543f580610096003c05c819d08e6041c03c804d0b361b6436d86850e2a00cc31780d70b361b5443787930db21a8c36688330bfe1e643f1807106de0b8447c82490f820cec075823903be1a3a026c055017201e43f5810700c2003c0ee830d062a0bc41778b7314720674239809d018a012c00783af01de10ec0e080e1106200342518973009a03c651986c8817f28e43cc407980c2012c00781dd075e03bc21d8a1114ce02742cd8079094620c40a881c081730ebc2d0405580c2012c00781dd075e03bc176808b061a1e041ac80550f3101861d780ef001e012c030408b85da224a030c38307020de43f582ed03ba0c44186809d06b60d5c1ac87810fc61f0450d879910da12cc074892d0d061a1434a86d9029209dc1dd404b80c20ebc077843b0036012c089876e80c30ebc21d801b00960e043e283830f860bcc1bc832b001e03bc3b780610f3a08ac3e7821b08e6067404587cd0a1e12c42fa867110ee1d4431985630e51022e30883af00fb191c56b406187060e1c1c28473033a12c4338875d0eae1b7433186ff149a2884503823f16ce0442026c23f00f22182025c5f5001e0774025884108e6067425885f507020e0c1c283870fd60bb405f83110a06027445d89710dae1a0c2168a21125a01f45b3404b8962003c0ee83af0876006c07786710ea21d5c3ad886f0dfe1c542388b2d035a1dc4533809d0f76012c3f58381134212c4338875110de17d41c0863709d211c43ad8715165a1d5c37f86cd12f2113c2e783d111f607a414d857b0ddd012e25886710eb61c5420487570dfe1d7434c86dd03ba0cd41768311061a02741ab835912f21db43b4842d032e1d3c09881490d2209dc1a58385076d003e1d7843b00c2003c077878100361f4402687ad00960b5c17882ed05de0bac3f5800b0e621f8c2ff8107001a1e64588836f0b361f0403b86d510661b3447c833901d6099c13189ee80970ebc21d8061001e01343d680ef00361f443c08473033a012c3f585ff020e0e043cc81710f82166c36a86d90db620cc366886f0d0a1c543c9862f00ee12bc04582e111f20ce419d80eb04ce095a045c6370b5a18e4239819d0fc6083440a85af03d2195401d867d159101de1c085ff0b361b5443786370b5a067423986db0e2a18bc31c87930d9a20cc0838503165a108c03c81e90146205410687e305c2092414e860080970ebc21d8061001e01343d680ef00361f443c080770f320154259804a80ef0d6458b404b801e0ebc21d8061009a1eb400d87d101de1e04239819d06f20e0c3f183a1065a) (ReplayFast.packedGroup 6 0x204c3f08073102d02e600883e7082e0a3a052c5f5003a02dc3ae876711fa185c2568637082215d437880a5103e1b644f4872e80e300b4005403f8bfe059a009c03f0172004c3bf80c5075e1f4400e80ef034a1f442418071102d03163e8801d075e03bc0628106823b152c083c3ef08f9037e2fa80de81e7115429b85de817b1754305860d00c70f7422a403f807e004c3bf87d1003a0ebc05e80ee807f004c3bf80b90fa200fc241806300e300dc3f04063803a0ebc28380ee807f004c3bf80b90fa2120c01f8063101a043401b87dc80c7120c2a58b04807f004c3bf80b9020e1eac3e8801d075e03bc241881300e21f845c0803f01e61e5c267806281e707bc2fa801d016e1d743b388fd095a18dc2c78ac70485018e27a87970362018a01fc37907021fac179832d065603dc079822d045e002c0d4806d01a600fa083c0130efe02e4287854b0fa217d400e83af01de120c42987ab171210c414b80df8946133c30b898f0f2d02e6034817680e317d41c1801d14ca05bc35a875d0ece20cc5638071020d01a600e804b801e200201bc5f5086200dc08e84a30b6d00de2fa801d08622bf404e804a80271dfc03483af0332004c06f803701de178c3eb87450f3d00de24380d5017200dc3d640df890e0ebc3088b61090e03543d5803795ce20e418e85dd08ae00dc2848124806f010c59040138efe06642438069075e08d400980bd006e157406f40bd8172205a009c77f0332121c1d7861116c21dfc0cc861100d20ebc27a8013017a062440940bd890e03544b3880f107202f43df81450bba115c22c8b210a12049a0a2c1810621049e011812480271dfc0cc80d5090e01a44b380130fc2049c56187be824f088c15c819707661fac36a86d905da20cc35183110512077407489c10481004e2a585f5046a1dfc0348853024e1f840cd801304461fac1da824906f60b840a886c3028a1b3c19d419985fa05de0cc880080d30bf40cc877f00d2200424381770f5501a63bf81a1046a0bf40cc83af0376070405c81c5090e01a20e2c7ff090627520e0c2fd033206843bf81bb1006043440a41bb846a0ebc2a585e101de24ec24480b9100614fc58241ad83ae231a0d2c4850e2d06863bf8611075e0a943bf82fd03322004175848901aa020a0cfc41114dd066e35487be83331f4400785e30bc21f84175877f102603ec2418462832f0b844b4838882a30b84111891f02ca20cc0a8419386f20e04165418d86f21cc458982ed0c120d6c04584fd068e00a404a81e0831706940af418990fa031432340e580c203920c0c2110301061e238898682cb178c0b2411d803a04720b8c2f5168105be00e8ae082cf00741d44165871a0632089c47b04bd044600e874280670bac019410d89061892053c357014d041e00e869e820b007432440e186ce228a029c6090e49004620c87f0801f0044029800f00f711fc57340798ade082c54d811102ca06ea029c00f12de014a025c3830096209a029c011001e01e440b880f0fa201ec05f850f002208d408284750ac60f542fb80530c7a0b0c35d881f10521d5c4a883d9099614c203dc80f0022003c3bf84891616204c287807b0a0e1f8203dc00f0efe12242fa8011046a13d403d85010d6a1d4441384410ce1033616c8a0880f300440078079102e203c07087eb07020524066879714962c5a070c80f0022003c46c87bf019b041405fc061102501e60088235001e01e43f585ff0702205c407877f09122c2c40981050f7e081427d8797118212f43a8875d108621bc36e819303122c6403283b280f323640898b0b102e203c40981050f7d01de5368927013101c653286b51066089c110838316fa18e431b82bf02de1cea008c01112de003a02cc4d50ba1014e38286ff0d7e1d5c504891911fa230c56382dd05be07d40fb404b8bf61ad2010c5f5038e185c2e687570e4214c200ac4750029004640b8011001e1eac010804b0fa2014c2d88a0912320b740ee8b8903da284c2c388fd0eba1b7407040538fa21eac1c2838700e212e4255810d0fa21eac4078b891232207c36c8757149a15ca025c54b001e01cc3f0810d070605243cb85f5001e203c02984e50b1e16243df80590fd6012c0b886170daa12ac52a8a4d1462222202cc2ed06b201d402c4053870617d430a8abf03f21d443ab818b03320adc419886f0e42196c33680530c6e1cf41ed81f10b6a15e42994073821a203c5c0847507aa02fc3df86030f2e00560c784bd002900863d585f5001e13d43bf848900421f4422e8797036201e4066861709460314031c7970fa21eac4078b8900e61efc03b81a10fd60d74031815902be04dc02d800a819b1d443ae886f0dba03344d0407986f20e041c187eb0fc20bcc195832d045e08b407b80f300da1f7c0054021801e12242fa854b018a17bc407856107aa02fc3df86a90fd60e0403c87e102ce163c2c481710ea221643cb8a4b020e13ec44c802113fd05c617085f510661b34437892f067618dc4d0848f0ddd059e2fa8615123a1d443ab88330e42092411b853481c30ed452a8a4d0df901c605a85f50c2e23dc3ae86d70d7e29345048a3f1231016651d898b041e002c09b80e11656056402e805911c6183403840e18986134c038c2fb0c16101a008c8170f5601c45c288130fc20e0c11180e102921e5c008852702c2)) (q (ReplayFast.packedGroup 6 0x641d7801516c1012e1c087db0f4e1ee402686d5071100fe2188b46806b10c417983ef0cca21d45458a190126125430683e909fd005623d8014803300d400a848515ce006400a8485006a004c01f87eb009601941c0801d090a17d4030856b0f561e5c06f843115fa032404e8a53133e2112032c18f015a27da030c4850702149c1f787ab11d21efc06f80a50f2e01841d982b1086213bc57e80c908f208042cb826f13be0554147406185b60e0400e85f50daa1b5c366886f036a20ec19d89a1108a23f445f816d091e02840cf403f803200542428035007e012e56f8ae90f5500fe2428adf090a0bcc1f787ab01be02f401bc43109de147423c4019802a00d400c856f10c9006600a8485006a004c00c87eb007e012c3ce8adf006e1f3a025c7ab070212142fa804b0ad6146c3f0804d0daa27a404c87bf0f2e08444c0404d8bc60132025c813006f0fbc3f08223006e059201fc019002a12143e887ab006a2b7c1f787eb002a012c3df8a750f2e204c1c0801312aa00fc36a404b87de0e041c486d5102600fe43785e1134200de2738a8a8033005401a801300321f4401b87ab090a15ac28d803f0bea1f843df83830bc60ae41d986d5106621bc4d0863709ce16b42ac821b08621ae416a403f85da0844157854508a2114c05e85de806f1eac24288130fc20e0c21881450a9e063c4424019802a00d43e88013090a0bcc2f780190ac21eac01f821b0e960cac0748379006e1efc01e818f13d20ae44ad86d903ba1a145758a66807f004c01e8019006e1efc0c782b9048e0eea00ac3af007e0054019c01d0035005601f8035075e01f401f8035002600543f58381100217d44208808802b005401987c90ff61e9401e8477033a0bb42cd8acf0db203a43428779013a0fdc3c783590bca1d3418940338bea003c2f1803310821f6a019c5f5029221043e581390f2100561bc8383002a1f243fd87a50fb200f4436819d08ee006407487b70572262200ac383001e03141bc800f0c621f2c3d3801500660d643c8403f806a004c034807b007e200400787d10f5617840398812807f200401dc1fd001d00de3e881610f2d00d640b880f009611ec03080370fc2012c23d84310bea0184009803f0076019407283ef16161e9c2cd80970dae00d40da883b056a2b72032c04b00c200fc218847b016e012c030803b007e10c423d85f5003a004c032863909ce2a2c1f78b0b0b2605bc0cc878280cb07cc2fa80130ece1d8c36e86bf10760ed456e818f05b6066c3f5403b807e004c23d843106f20e041c383850fd60bcc01d80e507de152c58581a1033a11dc05f878300ca164c4e6807506ba194c5b686d280cb11ec218819d08ee02fc3c185f516ba1b5c3888a2102121e6c0328075165a128c329410991860af43ae8adb0cad02fe05684b7150e2b0201dc47b086202dc0f9819b031602b40c7847b086202dc0f98385070e152c1f7887501d202fc36b86830776042401d8064817f07940fa81f3032d02de0c5850f0ac60a5c25180210ce20f3c4f5875c807f02dc01f801308f610c401e8809012f00740bb403f88f6004c0f78569012e13d40b885f5003a10ec0c080bf0fd60b6c01f81c70d1a144429484bf12fe122a05bc47b002602dc07283eb070a0e1c23d843103de15a401e8809033a05ac4af8757100902de1c087eb002615a404b81ef030202b418487a90b1202da0c0c5f512a606020d0c7a712ca201a0cdc485030106660f281f503e6063c05683b50dae065e0da883b060623f456384ad05be07da0c5c485020e1eaa0c4c8fd172a1a320c0c7bf0f2e133c0c040b796fe02dc15f875d095a2b420c0c35d00ea02e42ea843511e2002c06c805b031505c60c780ad0a160ed205cc0b908ad0186030881682d711dc01e86850dce1de444383f882cf21bc41985ff11c223e2030c061101d049e1f489028193133c44180b987d2029e063800a80c3012c00980c900c2040c0a883ef08f605aa030c0c90096004c1d780a7074a204c03087aa814f10c423d854b0bc20fbc07287d1014e063c0a240a787de2a2c273847b10ea03f40728431075e0bac4458b050a0a2a5c18d8abb07d2231c1f38933044a105c1bc89a10ece1d8c36e883b076e230c15887bf014e02e40ec81708193049c009804b075e15a4064847b02ce2d820bbc477033a2d8c4d58ace82cf11ec2188167028b05143e841678bea063c3f083830bc62afc1da858f0b121b5436b86d910de0fec41d86a30c6e0b8c17284ad14b21bdc52486588193004c02580c902ce1f420b7c431099e220c55d83e9018e002c1f38a8300ea183a0b3c04b086211ec1d783a5028b2bc43cb40c98ad200f40c787d108f608d41d7816703ba07ac53380c90289059e1d7847b046a257c0b382b901fa05161758b050f7e051406e800b03fe148c11681db04da05c20b3c2eb10da0cbc1bc821b076a20bc122415188f616aa093c04b0a9608d423d8b0481cb11ec2188a8b16762862025c069009502fe2e7868d038e162424684be812f15a41e9858f0cc1012e04b80bf00260ebc02585e1024e03943ff4127902e18c44044097817e025c00940c58c621f6a04bc801001e203c40487ab102e16f42df85c10bc611dc5c08a1f0fc2025c3df86030fa102fe062804b0bc202fa083cb0b10250316009804b0bc2178c40087d10f56) (ReplayFast.packedGroup 6 0xbc3fb81bb00ae0d140308025005201a4200813b038216a2034c02f0fee06ec02b834500c20364002813f02f619a440b8587038501861a2806100d21774383872d0936101a034c3470baa06d202bc0070fa20de4458839702261e5c06c805716d601a420d8406800f001c00282ed118e0c4c3a6820f0b49044e3f088170876161c01080ad02250086010877e83832504145402f8fee160c01781bb89ae0552017c5830fee06ec01781c108362c8a0e0c0d90b060184218845a8377160c03082f3072e06b404b406187c2105c2d1402f902e160c00380050b0e1fdc3f0802f07c206ec03085a904e6100403582a7027e07040e1c1c301ba1f420e1c1610fc107062238707069106ee1f087e10b06161c141859f1122101c3e8843311fa1d7435f81bb08f61162017c8170b06161c40785a50b4609ac1418281050a0f7c44887d1120a106c53287ab03761c1c01741bb813a209a017c72d005e1754458806d11ca0f120dac72d080e168c24c887083631cb420341ad88361264203401f950603ec00f418d831a064c2a2410d821a204a0d4caaf1025069656f88128343152c118419f911e204a0cec22d1025066e2918812833308ac40941978a9615c20c9c56b1025063e2b68812831b146c409418b90fa204a0c0c4bd114d05de1cb82f3068d05c61b5859882df096c413416d896222fa0b5c3cd07920b3445841658906253a0b0c09d0225055630483550c8218a206fc0df060102c6058830882970d54433408b85b60cfa00cc2ed09fa022c1cd89150032186a0a4c3cd07920e7c4d9405183d60142009c391002502961ae80a502b5051625d822316cd050600e82db144904e621c80f508d102362ff833b11f604a4095882c804302340104035803e0b4a010c0211001008e3df8363006a0c52010c3191116205c24383af16b204e456f8431021a1f840a08797096e008406a87d117120b640e340218f562e0440781fb08b22c841e78023024a0f0c18a87d1171200820a0c0cf035e220209cc3af12c20fbc2438865086221d433585710cca14fc07487e1013a04443e8408d875e2004243888b12c21a9443284310b8621d423280f9002f2cec27940038142005c1c688f9049223ec31b808d0396000a098c5ff149d00fe2b489470e3e209420586f5014600fa097c0b313e9044e48288268213209c06fc81f01bd03be439800a81870d643c640838186042407787bd09060bac04140c38186034400582ef021203bc2f087bd0fea08b44904109891225842f640ff8dfe037e3ab8ac08193209441d89e6818b0e4419d816d0c7102fe1aa8722817b164409740b985b6213a05bc8b10e6502961ae813304d60e62019c63f006502861c78339053618da04cc6090c51025e23d8aba80a3064425b85910bf218643ae86990d62013c028807d84c20acc13c407b8c160dfa03bc6090c0e0502039c1d103aa0caa034c4c70eed019617b89da80c722fc424884480c3106c2d440418b2207cc5a7403f895e1294222803e805f0104103802e80b30b6416d87d4809b1654407404b83ce288a024cb7b0c4e15f4203403f94ae14c201dc2e7092100663058018806f0f942a14035841e2264018c00b003707fc3df4015958202b44e940138bfe04a427588bd0675003e00a8013001e25bc089400f802a01940098015003620041d7800f007617841758813041a259438d898280372ccc27e8801001e00ec51d85e10062204a00cc5830699004e3d5801b003200540098103009211ec218803f009600dc01a87eb0bfe00f44648809033a11dc4e28acf0daa03a44378a4508cd00de23d8036809711ec31f8a9d099a2aec02c853a807f006c00a804900260064081896f00c21fac2ff803f15ea0fbc2b5851b119a012c2cd86d5009a1f8201fc47b047600fa030c96f086200d42d98af50a360fba024c0491002232400740498026005400d80490fd6200401d80770f2e0dcc0984055914228ea024c80106b6003c2f088131142146c02a401b8f56004c00c801500c601243f5801b1702018423d8555143610c401e88090f2e11dc51e8acf0db203a4209816a80c3200401d807705d61e5c1b98068809301cc030847b009200f403d87d080e7040c1ad82ed00d211ec21885b300e606b40fd407388620bb41ad8a1106262bd4463851907dd01a65c0880f101220040ce800f08ea00ec1ea85bf0b8223bc411809d0cc62c1a031c96f002901863fe87d080b31754302860700c5006e3e88809171206740e14019802a004c08183810fd6018400d856f0032019454e8431006a2bd41f7851b0a3224245b7886a8037004c00a83810fd601840818019003611ec01a896f006f2b7c57d4035886211ec30482f310d6146c1f78035099a00da00dc8c9001e0ebc3d287c9003618fc02c859d0f1e1edc0c780ad1235018630480610032019423d843100d2044a032c3af0fa200744b7801a80c300641c1837900c211ec02487d100ca01ca024c4310c12136c2a9804880e7182423d843100d201cc01e807b90122e243cb847712d901ce304847b086201a43cf879b05e603941af89d910d60d241f78557093e0ccc0a580ff12261762034c63f04b1019623d84310c1209d403284db00930d8405c862b157613e4292804880cb26d43d582b916fe1e5a030c7d1003a003c3fe87a48033064c0c64015902e))) (q (q (ReplayFast.packedGroup 6 0x4141e640f7921e1faa073c5a702a1034e0c1813e817f088c090406f86ce2cdc3808829165e25440ee858701cd01a600483670a7a066a02bc1090bd901160f988b4808706440858ac080771af435d8847105214b2017c0431635007e01d801f04a600bc08c85ee807703ec24188af00ad00c6037803a805f007c1258045136e0cc200fc01f005e046c2418122803f00c4114801f00d100c600f802f029200c44d983bd15c901a607b8329122201b2017c0bf01f1007e069802f0452007c0ae80fb00d20402017c02f04aa046e02289b7003e235a069c0d3136e0f0402285e704b9034e49b801f803e034c12a825d01f20c9c19283cb0bce048a015c02b1505034e4d981a7003e03dc08d809d11662c0c12785db1506034c065802b0a8a0bac3e882d7075e225c4008797101e07cc18386bd108e252408b401f803e0934581401f81f2120c00f403184aa03e40228030814b1e5c3df80a50fd5030e099834f018504ce3c587e4817f0b1c0ae409986aa026405f8499009904be2fa85ff0f021fb4097834f113104be3d687f9152e243c3f640e38c860524071813313660f1a094c591025104ae0cc8b48812f044c04b412983e60622090c01d063d04064db89bd1685038e4db81350291027e1e6807f852a0a3403f88d081370bfc2f4409786a205ac1e38135116101c6095809f028d01861b28754806f0d9c18a4009801215bc0804009801e1fdc0d580090406084410a8aa50c0e18142ea85d70c82226c1b3818b0c5a169c20383670016059c049846d027e06140bd817900c1002604b8801010e1eac0048aa51272025c2e980710a82105401b40718fa218243f582db00122a9449c86410356084c10081dd012e181c30285f30baa175c2b081930b4e01c40908943001607240718769013604a43b841218242282a038c6090fd60b6c25180b5060a1ad435e86bb106624ac423865f058201c204dc0fd1662026c0bf813e80e300f423a893f021e0914224812f02c6087c51640098fa2181430381ab080e002455285d3036e01c42a080870ac2025c01986090fd62a940d581dd0bae2cfc3d58703016a0b6c18286bb0cbe1af449586b5106600f4122821b036206e20dbc7ab0356074404b800f006618243f582db0c0a181c2038aa503ba175c0db87b5167e1e1405d83070d6a1af4419892b03731e1405d89430eda00f423a868b021e03a419787b105820bfc0cf41b78c0a181c2038087154a025c0198b3f0c121fac0d8c9230d7a24ac4a187970efe2ac40b94129871a11c448080bb09661ad435e811107c620cc366892b108e092419d8ab1089e087409483d713c900260028009042d059e32181668357181c3028527072a025c0d580330362181c30285d30a8e18b420a84068067190401941b1812e20040d585d30c42151c30e86090fd6003c0d887f7036b0db43cb41b1879e0b6c05d85ed10b611bc05d844f09660bfa0d6c64115ad06ae3e885d7113e021a0cdc367142105ee03588f4814f029c3cb40978c0e18141ee84d7012d05de2188a8482e70bfc2f64167824218b20b0c6410315056e2f18166814317fc05040c58bfe0312098c5e30261053e2638748829713d426f413f89ea13ca09ec4f509c104ee2868808826b06f4404413383562022090c4d11011045e2448808822719144044109890a2022082c1b7101104064b18087801e1fda03bc07700da021c0ad40d192f6034207cc15d0452045c457406385920d8c1e34047879a04cc154804680070b6c2fc801d117e018c0e3875110661b34437800281cb20ec41284bd12ed035e0dc80d681ab143c38e8b4e814b0b144a0827f026a0292068c65d060d02de44c80d5090e0c3c18a85dd05de01c422c409589060692046c19b10c6009203dc60906aa052c1cb891707920b1c486403b80760232034c045024501861e286230795015e0ae8122806326dc1e5402f87822b944d94017802e21942e1847b15ce222c072800f12c1005e23d843110ca222c0178ae70b8616ac54580f9001e258400b402f88f621942e18874805b003c33a8a6116b100a6237847316b217b2013c0d10241001e3f58029000d0096004826d00ea0dfa003c7f7000e205c01287390b0e00b43e88027001600bc20385a30b52183428f820104da27640bb81db06f21f8410d8105158a1b0a013c739005a1f440128009086a009c21a8817087600c41bc839700421f8401784070b5218341a6828500ae131c2608797101202b40844057803a1cfc05284e70f2e02b441385b90d6900be20d802e806306b41a4860d080e00be20b8096805b0c34439874d006209d42d240298fd61fdc00380250375009e005813d012a06c2012c73900c1001e3fb802f004a10142c08177000e0d341a285dd07360de4002843b0fee00840818101004e20245ac8a9e804f13d42798998800f1fdc0178025080a00140038611004e00a409f817302fa1fdc33a83c88053136c06c8056804f10140038b5b009a00142c383cf004e19042254027880a01ec16b82ed0fa207cc15585350ac22192003c58102ee1f842c380070fa20b6401483cf07c200b4013880f0b4a0a2c16487ab17122e04180882b0a6900a62c3858102ee1f8440b80070fa20584002802900c2177423d814e80c315fc2c082ac80af1c1c5b580b68053101403d85dd0e0e116424284e2804b) (ReplayFast.packedGroup 6 0x143d5809d16e225c41e783d70852173c2e0842d018a0284018836506161e5c0c685a7008a05943bf4045807a0414021842716cd00c617588ad0f7e2844450874d147601943cb8379006226da020c039101d00ee1cb8669069e243c5bb8073012617f201cc5f5000a110c3d54037901e001405e87aa805f00140cb40278052021a011c0390575007e25982e10ea21d6c366886f025a1c5409080a1018a04c42bd85b5084a1cf428181950cb5005e1b6804716b6055a002c087075e005c017877f000a1e5c08587d10046205c1b380e11132009c00f4023804600a60898172804700dc3088017005e1dfc1d780050f2e042c3e88235025e11c40118028806f00bc3bf8483020d008e1ea84bd075e042c3e88563006e113c04e8a73004500de38086ff10521d5c59788c103ba03da017c017020600bc3e880e50f2e01e401b8ad7101d00de01787d1002e040c072879700f205cc01b88170a4e00bc3e88017020603943cb807903520ebc59b870110522cbc4a881dd0b0e13943df889700c60d8c04f4037805e1f4400b810301ca1e5c03c81a900de05ca017c017006e00ec407802f0082205c03d8b36808300ec407802f002e00dc05a8949006e00ec40780ff005d00ee00b8103006e01e456b402f805e1fac00b803708ea02d41ea803b102e12f422787050e021bfc35f88290eae033404b87e10f7e0104095403b816a01ec4ac8154805f005c081803700f211d405a802f0f7e2b5c40783d50076205c03d836b133606a42dd80e306f2169c21487e102220bfc4f0403b8bf212f422787050dfe1afc3ab807f134900be01b82db002e040c03c803b102e0bfc017403b802e040c01b8079016a012c0d4803b101d00de00b8797006e044c08a87eb05b6011417f88f3005e205a022c3af0f7e225c1b480f88077143c1ea8563008900de01b87eb075e00ec40b867506da055c023804d16b602e40f986bf02a5011e3038b68807700dc3f58a7b002d00de00b8473016a0ebc08a867509620b3c0b787e0803f2a5c01b40058efe007c3f0800506a61fac01d838d004100ee00283530fd60db440b877f003e1f8407287d10286011c01d8112808f00141a987eb06da205c07287d106d21efc3bf801f0fc20b640a1802f0076045a017c5f9003a22342f8880f09ca15840c781f307aa143c06a8045087a110453940058efe0ebc05d80050cea250a002c5f501ca1f4400b80050efe007c3f082d9035e050c258803b0fd600bc30b875d09061a9435f880f164a027403580d7136622c41e2402f822a0ebc3df889700ea1c3400588b1019600bc2f380d6807712c42fa82d90efe00741c6816d0ea21d5c41986cd10de1bfc352833b0242031428b880f13fa0c8c0e689450152193a014c6a5101d005e00b8800800b001407a8aa900521dfc57f81af01820b2402f89b2805303d445280b50206045402c87eb16722aa400283af15ae203c08788170bd615840c781570052143c2c383d5008a00ec44b830503ba011a087c8a5022a01641d782a114c2225c07c40f5875e19d408980f514c21dfa07ac1af0182120c07a811e81cb0d9458b4079801e19d43fb8113021e1f4407f877f015e003c3fb811308e619d42588a17089e17042e583cf1292203c2b7820b00f215240c6821b0b0e03943a9872b07e60fc42a8410f8efe02bc00787f7022619d456087570dfe00b44a4880e82171fdc05d894302161d5c37f802d1296203a03fc07f0a562272085cac10ce902ee0898942805b003c3fb810f001e02ec3bf810b005a2b5a085c00f021502ee25e80bb12861fdc08986710eba120c35f81a5104e169c23887e1089210a44a7410b8f561fdc085810f902e19d40258702821702ec25e810b0efe00b423a803d08920604214868312ba043c17f80e9033e169c234410b8fee250c089847111d9025e1648ac1012d01fe37f87570df607940fa801d0bf20b6c44e87410b12163c085407b801e1fdc025880f087600cc38088290e0a1afc05680cd0fc2057403d81a90fd626944a881dd03e6161c3df889706d6266c03f87b282bb0bf45c483088097190408487bf02ba06440d6804b0f5505763208172821300244054053810e003c0f985870b22205c33a80530fd6055c3cb81090d7e269405d80ad100220e43bf415786da2cfc50586268213021c2c88817001e19d40f981530f5623cc23781571002121c08486b70efd055e393870501761bd20a9c727102e06a44798b2f037d01ae03581a710bd054613587be8297242c5bd814a82930dc43df404585b601120a2c8cb0f7d04f61b38135913222843a680270629030e3f580c316ed000e06f89010006129c09a40df85b2037a09ac81f0eae1ad4366883305b217d41c688bf103a23e425a8168826729e4480412386c628040918113026621cc4d3887311560c52099c363140204f403081748247048c4458133027a05ca099c363140201840a9869a8247222c1b183c9079a25040be8a0102e604f40308a39062a0a1c0ab412185c20e3447d40b387aa178c2b486c30dca0924497833707fa0512051c03d11f224f436186c70166028c01f869d03c6148419b411b86a21efa033c035027e100424a8176806b019c0d38183006902f62fa8471096207ac05e41198226015a07cc11301f1042e216842b1041041625b88b88203147c17c85de81f3)) (q (ReplayFast.packedGroup 6 0x212a001c01b102e00d4001803d0206039a001c00f005600bc01a800f00820ebc40781ef0fc200c400187eb000e0094010808500f2002c0e3805d00c2128c306860b014a012c203402180420042012c0410112020c03788b100da054403580548023003c008807700710086007806308f610c422c81fb00410046007808b008a019c02d80110016009422d40018002024401f403d800a1dfa01dc43b006b003c00687d1000a0132011c0230076181c5ad8073080d00be002800f005e003402687d0805f046404340258baa10cc012402b801a1f42010c01100b10066549802b1575005e4dc8013811a1192007c027002e203c00787f7000a1dfc00d81eb003206440108591096e004c56087eb0eba1d5c3ad834f16ee1a643908715012a027401e8477006a1c2429a8147008612a40478b268043003c00b800900a5006600b800f0fee203c03d802f0c22164400f802111de030c18787e1103a17743a8847b003100be3fb807b102e002433a880100be00842eb889a8027203c461875d0d6216440f5804f0eae1c8434c875110de1b3425b8191008e004c03880510156193403e866c802f203c00787f70fa207cc00b802f0b2217d400d80050efe012440f80150eae044c44e8057100100be00b87d1001e01fc00d867510020014017805680ff005c3e8800f0876026402640178fa2006c00b880f0c222e0404b4017801e005c029c6751116200201bc085014d005e21d80170fc2003c3fb8817036a203c3e881f30cea0134407808107920f3401b89b6802f006c40787d105b2005c5c080530126200200bc00f0fee205c0da807f0cea017c31685d508f6005a026c04d0efd01ae0358344807300e4203402f805e1dfa04cc10b1001025e094881680bf01fc314403b80be189c314803b16b5005e00b8a8481270f5404940959702006a025c04b00a901de03b804b008901ce0da80730c59024e0f782ab083902360698468811705643cb405f80be1e5a044c1a30f2d016e02d8796810b03643cb408383661e5a040c1af0f2d01fe26d879680f70d943cb4079818e1e5a025c04b0f2d01de26c879680e713743cb406b829a1e5a033c1370f2d017617c807e809b1ff400d402585f20092024c0ad0685011e0f5851304c60b9c38481cf047a09e2022c15f0f2d00ce089809a805b149c019879700f600b201dc4c90f2d00e62638796806b14442c5852e8043036c3cb4005804200144a1800f16b21fdc01a8039102d00de00787f702161e5c01a8817090617c42b081af0a4e0114042808900a600dc092813b013a128c068400589060012019c64102ae0db4023804c800b003c0028b59128500160198611000a1e842f64005800a025440740058b4e008401984b10bea184421d801b000a007c01d87d101d203ec3f0855b017d00ce40b8033006b19044a14033902e008421d800f01061f1c01985ec804300d404383190042205a01ac021001e255c4a1402189060084007880116b220e2010c943100218443d08103006a00841bc85270c221e84002806700e61f841c687eb00921f441a780b68093006c02e81ef05b2131406f811b0f2e06bc024814f09b20f14203806300d501ce293800510f2065c08640358c221e8400284310206008440781a50dda04742d387e1151604e41c6803500161fac09f860d020101762518049096e1e5a024c0cf11cd01060208796807f09a4045403b88d211ac21b8035027d00c616c87e0805f079c35b401b800a1eaa006c00d0efe00bc4a1400d803600bc4008027001a007a017c00f0cea006c308801e8037006c0a4814501de03741d18314803700c400d802f010e023401f40318076021c04680310bba00fe23d81268077003c17787f7006300c4186402f8746006c22640238c0a01e200cc38d02b5005e20b841b08a9002640b8005001e021c33a836700121e5c00b8019001a1dfc0d7832107920f344e382a300b9003600287ab010e003c004879700321f8400b803b101e07ac1b387550bd615840178a3b0016226c061800d0bae18a425181870d861a840118972805f17ac04388f300121e5c00c87e1000a1eac00b803b101e07ac1b3804705de0c340e881d7005e175422f8049080500be043836705de0c340eb80050f5611cc40785b30fd600bc01e803f014603ac07680b280330d9c3aa815705d629dc2f68a11147601cc0e881d7136e0e741cf832f036611841e685df0102187c03b40098012203c3818005083e1eaa004c1430876021c1b380050f5604f40c58aa700121dfc0a580af08e6064424b80190fd6258c29c87e1007a03c4160401986ce00243138aa70126149c17680190131024e08487be811b048c3df407f811a1efa012c0250f7d006613a801880f305c43df40758de61efa037c9410f7d01ae16287be80cb273c3df406384e21efa02dc05b0f7d018613687be80bf0dd43df405d84ea0b4202cc2930f7d015614887be809701743df4045859a1efa020c3690f7d00c61b187be803f200400287ab102e009c2588087008200c43f0803b0f2e007c3f5834f16ee04d404e877f08e60324341895c80770d9402a803a803f264c3a888330bc600143d584710582007a01dc0610e9a25f2018c041000a00ec3f5803111de299c3a6806501fa0efc0d0818a806311c425886710eb61c543ab86ff0ea221bc36683170bea) (q (ReplayFast.packedGroup 4 0x2e00780008013001c00280010b4e00a4004800b100100160148005000e000430885a70016007a000c005005200443e888010efe00042c24011800e169c0088003951610c423d88650026005c24e80190005004600385a7001710c423d80171376115a003c0870016021c0038011003d001e00a8817000e00cc002877f14c21f4200ac8010023001c4324001805a0002007c13500010036034800080170584000400783260002001c0f3000300ec4008003000a1dfc407800f001a1f4400d81ef000200bc00a881680070c640434001810e000400786410045000640b8003001e203c00d800d00021f440f781330fd60ebc01a800f0082001c1cb82f30082009403a4001901e006c007800d0fa207bc00885650312003c001800d0fa200bc25a84a70946203c00d80110bc2143c2fa803d0082161c2c480010fd602941cb80250789000640786f100161ad443786cd07fe1aac32a803b001e0b6c0508141000210ba008c03b1002007400d880f0006003c00687d103de04cc3f5800f00820ebc003800f00820e5c0328025169200440ce8036803b00bc01e8477101e006c007800d0fa207bc01e8095031200bc25a84a7101e162400e86f1001613dc37086bd07da1bac520401d803a00bc25a84a70bea203c2c486f1053e1d7c005c1ef0162) (ReplayFast.packedGroup 1 0x21c0138001000a000c00385eb001a205a003ca8d0007001c00280090b4e000a004c611003e0002002c005000200240058367102d))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h30 h43 h56 h58 h60 h63 h64 h92 h100 h120 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u36 := (R (R (R Z4110 u56 56) u100 100) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u107 := (R (R (R Z4143 u43 43) u56 56) u120 120)
  have u124 := (R (R (R Z4162 u56 56) u60 60) u120 120)
  have u123 := (R u124 (R u121 (R u107 Z3028 107) 121) 124)
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4136 u56 56) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,Z897,(R u101 Z1891 101),(R u57 Z3123 57)⟩,⟨(R u71 Z363 71),Z1106,(R u107 Z2256 107),Z3432⟩,⟨(R Z540 u67 67),(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z2458 u64 64),Z3712⟩,⟨(R u71 Z748 71),(R u63 Z1557 63),(R u101 Z2734 101),Z3958⟩⟩,⟨⟨(R u65 Z64 65),Z922,Z2011,Z3193⟩,⟨Z443,(R u71 Z1161 71),Z2325,Z3509⟩,⟨(R Z596 u92 92),(R Z1366 u28 28),(R u121 Z2525 121),Z3778⟩,⟨Z780,Z1590,Z2799,Z3983⟩⟩,⟨⟨Z179,(R Z991 u28 28),Z2124,(R u124 Z3303 124)⟩,⟨Z467,(R Z1205 u56 56),Z2356,Z3572⟩,⟨(R Z651 u69 69),Z1473,(R Z2588 u122 122),Z3833⟩,⟨Z807,Z1641,(R u57 Z2921 57),Z4015⟩⟩,⟨⟨(R u7 Z304 7),Z1025,(R u107 Z2200 107),Z3337⟩,⟨Z488,(R u57 Z1248 57),Z2378,Z3645⟩,⟨(R u7 Z707 7),Z1536,Z2647,Z3881⟩,⟨Z866,Z1758,(R u63 (R u57 Z3010 57) 63),(R (R Z4046 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4149 u56 56) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,Z904,Z1905,(R u121 Z3138 121)⟩,⟨(R u71 Z370 71),Z1121,(R u124 Z2268 124),Z3437⟩,⟨(R Z567 u28 28),(R (R (R Z1314 u28 28) u30 30) u58 58),Z2477,Z3746⟩,⟨Z761,Z1564,Z2758,Z3963⟩⟩,⟨⟨(R u65 Z69 65),Z948,Z2064,(R Z3207 u122 122)⟩,⟨Z450,(R u71 Z1172 71),Z2333,Z3522⟩,⟨Z602,Z1384,Z2547,Z3784⟩,⟨Z791,(R Z1603 u127 127),(R Z2803 u120 120),Z3993⟩⟩,⟨⟨(R (R Z190 u67 67) u100 100),(R Z996 u28 28),(R Z2140 u58 58),Z3317⟩,⟨Z476,Z1219,Z2365,Z3578⟩,⟨(R Z678 u30 30),Z1496,(R Z2593 u122 122),Z3854⟩,⟨Z811,(R Z1655 u92 92),(R u57 Z2925 57),Z4025⟩⟩,⟨⟨(R u71 Z321 71),(R Z1046 u5 5),(R (R u107 Z2220 107) u123 123),Z3373⟩,⟨Z493,(R u57 Z1254 57),(R u63 Z2385 63),Z3656⟩,⟨(R u7 Z716 7),Z1540,(R u36 Z2663 36),Z3939⟩,⟨Z876,(R (R Z1762 u97 97) u100 100),(R u124 (R (R Z3099 u122 122) u123 123) 124),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4156,(R u1 Z37 1),(R u1 Z37 1)⟩,Z908,(R u37 Z1913 37),Z3158⟩,⟨(R u1 Z405 1),Z1126,(R u37 Z2296 37),Z3446⟩,⟨(R Z571 u28 28),(R (R Z1338 u92 92) u122 122),(R u57 Z2493 57),Z3759⟩,⟨Z771,(R u63 Z1569 63),Z2771,Z3973⟩⟩,⟨⟨Z141,(R Z966 u67 67),(R u121 (R u107 Z2093 107) 121),(R u63 Z3230 63)⟩,⟨Z454,Z1182,Z2341,Z3534⟩,⟨(R Z625 u5 5),(R (R Z1392 u92 92) u123 123),(R Z2565 u58 58),Z3817⟩,⟨Z797,(R (R Z1627 u28 28) u30 30),(R u63 Z2821 63),Z4000⟩⟩,⟨⟨Z264,Z1006,Z2152,Z3322⟩,⟨Z480,(R Z1231 u120 120),Z2369,Z3593⟩,⟨Z690,Z1528,Z2618,Z3873⟩,⟨(R u65 Z840 65),(R u36 Z1723 36),(R (R u57 Z2929 57) u58 58),(R (R Z4030 u56 56) u120 120)⟩⟩,⟨⟨(R u7 Z335 7),Z1058,(R u36 Z2234 36),Z3386⟩,⟨(R (R Z519 u3 3) u43 43),(R u121 Z1271 121),(R u107 Z2415 107),Z3665⟩,⟨(R u7 Z725 7),Z1544,(R (R Z2696 u100 100) u120 120),Z3943⟩,⟨Z880,(R u36 Z1819 36),(R u124 (R (R Z3104 u92 92) u122 122) 124),Z4072⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z913,(R u101 Z1938 101),(R (R Z3183 u30 30) u58 58)⟩,⟨(R u65 Z424 65),(R u7 Z1139 7),(R u101 Z2310 101),Z3458⟩,⟨Z581,(R Z1362 u28 28),(R Z2511 u33 33),Z3764⟩,⟨Z775,Z1581,Z2788,Z3978⟩⟩,⟨⟨Z158,Z974,(R u121 (R u107 Z2106 107) 121),(R (R u63 Z3234 63) u64 64)⟩,⟨Z458,Z1193,Z2346,Z3566⟩,⟨Z635,(R Z1469 u30 30),Z2571,Z3823⟩,⟨Z801,(R (R Z1631 u28 28) u64 64),(R (R (R Z2856 u103 103) u120 120) u127 127),Z4010⟩⟩,⟨⟨Z287,(R Z1020 u92 92),(R Z2167 u122 122),Z3327⟩,⟨Z484,(R u57 Z1239 57),Z2373,Z3616⟩,⟨Z701,Z1532,(R Z2642 u123 123),Z3877⟩,⟨(R u65 Z856 65),(R u36 Z1728 36),(R u121 Z2942 121),Z4041⟩⟩,⟨⟨(R u7 Z341 7),(R Z1098 u30 30),(R u107 Z2250 107),Z3424⟩,⟨(R u107 Z526 107),(R u121 Z1279 121),Z2439,Z3703⟩,⟨(R u71 Z740 71),Z1553,(R u37 Z2712 37),Z3953⟩,⟨Z891,(R u36 Z1842 36),(R u57 Z3112 57),Z4077⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4138,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z899,(R u101 Z1892 101),(R u57 Z3124 57)⟩,⟨(R u71 Z365 71),Z1109,(R u124 (R u107 Z2259 107) 124),Z3433⟩,⟨Z546,(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z2461 u64 64),Z3713⟩,⟨(R u71 Z749 71),(R u63 Z1560 63),(R u101 Z2736 101),Z3960⟩⟩,⟨⟨(R u65 Z65 65),Z926,(R u36 Z2022 36),Z3200⟩,⟨Z444,(R u71 Z1163 71),Z2329,Z3510⟩,⟨(R Z597 u92 92),Z1367,(R u121 Z2529 121),Z3780⟩,⟨Z787,Z1591,(R Z2800 u120 120),Z3984⟩⟩,⟨⟨Z181,(R Z992 u28 28),Z2126,Z3306⟩,⟨Z469,Z1209,Z2359,Z3574⟩,⟨Z652,Z1489,(R Z2589 u122 122),Z3835⟩,⟨Z808,Z1648,(R u57 Z2922 57),Z4017⟩⟩,⟨⟨(R u7 Z305 7),Z1028,(R u107 Z2205 107),Z3339⟩,⟨Z489,(R u57 Z1250 57),Z2379,Z3651⟩,⟨(R u7 Z710 7),Z1537,(R u36 Z2650 36),Z3882⟩,⟨Z868,(R (R Z1759 u97 97) u100 100),(R u63 (R u57 Z3012 57) 63),Z4048⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4151,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z905,(R u37 Z1906 37),(R u121 Z3149 121)⟩,⟨Z386,Z1123,(R u37 Z2278 37),Z3439⟩,⟨Z568,Z1331,Z2482,Z3754⟩,⟨Z764,Z1565,Z2760,Z3964⟩⟩,⟨⟨(R u65 Z70 65),Z952,(R u57 Z2070 57),(R Z3209 u122 122)⟩,⟨Z451,(R u71 Z1174 71),Z2335,Z3524⟩,⟨Z605,(R (R Z1389 u92 92) u123 123),Z2548,Z3786⟩,⟨Z794,(R Z1604 u127 127),(R Z2805 u120 120),(R (R Z3995 u56 56) u120 120)⟩⟩,⟨⟨Z247,Z999,(R Z2141 u58 58),Z3318⟩,⟨Z477,Z1220,Z2366,Z3579⟩,⟨Z679,Z1497,Z2594,Z3861⟩,⟨(R u1 Z814 1),(R Z1657 u92 92),(R u57 Z2926 57),Z4027⟩⟩,⟨⟨(R u71 Z330 71),Z1051,(R (R u107 Z2221 107) u123 123),Z3382⟩,⟨Z496,(R u121 Z1265 121),(R u63 Z2392 63),Z3658⟩,⟨(R u7 Z719 7),Z1541,(R u124 Z2675 124),Z3940⟩,⟨Z877,Z1765,(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124),(R (R Z4061 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4158 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,Z909,(R u101 Z1932 101),(R (R Z3179 u58 58) u64 64)⟩,⟨(R u65 Z415 65),Z1127,Z2299,Z3449⟩,⟨(R Z572 u28 28),(R Z1339 u122 122),(R u57 Z2497 57),Z3760⟩,⟨Z772,(R u63 Z1571 63),(R Z2776 u56 56),Z3974⟩⟩,⟨⟨Z155,(R Z968 u67 67),(R u121 Z2096 121),(R u63 Z3231 63)⟩,⟨Z455,Z1183,Z2342,Z3550⟩,⟨Z626,(R Z1393 u123 123),(R Z2566 u58 58),Z3820⟩,⟨Z798,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u63 Z2824 63),Z4001⟩⟩,⟨⟨(R Z269 u5 5),Z1012,Z2161,Z3323⟩,⟨Z481,(R Z1232 u120 120),Z2370,Z3613⟩,⟨Z691,Z1529,Z2623,Z3874⟩,⟨(R u65 Z843 65),(R u36 Z1724 36),(R u121 Z2939 121),Z4032⟩⟩,⟨⟨(R u7 Z336 7),(R Z1072 u69 69),Z2236,Z3388⟩,⟨Z522,(R u121 Z1274 121),(R (R Z2432 u103 103) u127 127),Z3666⟩,⟨(R u71 Z733 71),Z1545,Z2700,Z3944⟩,⟨Z882,(R u36 Z1830 36),Z3105,Z4073⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z917,(R u101 Z1939 101),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨Z436,(R u7 Z1145 7),(R u101 Z2311 101),Z3469⟩,⟨(R Z593 u92 92),(R Z1363 u28 28),(R u121 Z2516 121),Z3769⟩,⟨Z776,Z1582,Z2796,Z3980⟩⟩,⟨⟨(R u36 Z159 36),Z976,Z2117,(R (R u63 Z3235 63) u64 64)⟩,⟨Z459,Z1194,Z2347,Z3568⟩,⟨Z641,(R Z1470 u30 30),Z2579,Z3824⟩,⟨Z802,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z2857 u103 103) u120 120) u127 127),Z4011⟩⟩,⟨⟨Z290,(R Z1021 u92 92),(R Z2168 u122 122),Z3328⟩,⟨Z485,(R u57 Z1242 57),Z2374,Z3618⟩,⟨Z702,Z1533,(R Z2644 u123 123),Z3878⟩,⟨Z859,Z1732,(R u121 Z2943 121),Z4043⟩⟩,⟨⟨(R u7 Z342 7),(R Z1101 u30 30),(R u124 (R u107 Z2252 107) 124),Z3425⟩,⟨(R u107 Z529 107),(R u121 Z1280 121),Z2442,Z3707⟩,⟨(R u71 Z742 71),Z1554,(R u37 Z2716 37),Z3954⟩,⟨Z892,(R u36 Z1843 36),(R u63 (R u57 Z3116 57) 63),Z4133⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4147,(R u65 Z21 65),(R u65 Z21 65)⟩,Z901,(R u101 Z1901 101),(R u121 Z3136 121)⟩,⟨(R u71 Z366 71),Z1112,(R u124 Z2261 124),Z3434⟩,⟨Z548,(R (R Z1312 u28 28) u58 58),Z2464,Z3715⟩,⟨(R u71 Z751 71),(R u63 Z1562 63),Z2748,Z3961⟩⟩,⟨⟨(R u65 Z66 65),Z945,Z2026,(R Z3205 u122 122)⟩,⟨Z446,(R u71 Z1165 71),Z2330,Z3512⟩,⟨(R Z598 u92 92),Z1378,(R u121 Z2532 121),Z3782⟩,⟨Z788,(R Z1601 u127 127),(R Z2801 u120 120),Z3990⟩⟩,⟨⟨Z184,(R Z994 u28 28),Z2135,(R u124 Z3309 124)⟩,⟨Z472,Z1210,Z2361,Z3575⟩,⟨Z656,Z1494,(R Z2591 u122 122),Z3840⟩,⟨Z809,(R Z1653 u92 92),(R u57 Z2923 57),Z4018⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1030,(R (R u107 Z2217 107) u123 123),Z3341⟩,⟨Z490,(R u57 Z1251 57),Z2381,Z3653⟩,⟨(R u7 Z713 7),Z1538,Z2651,Z3883⟩,⟨Z873,(R (R Z1760 u97 97) u100 100),(R u57 Z3014 57),Z4050⟩⟩⟩,⟨⟨⟨⟨Z35,Z4153,Z35,Z35⟩,Z906,(R u37 Z1908 37),(R u121 Z3150 121)⟩,⟨(R u1 Z389 1),Z1124,(R u37 Z2281 37),Z3443⟩,⟨(R Z569 u28 28),(R (R Z1336 u92 92) u122 122),Z2487,Z3756⟩,⟨Z768,(R u63 Z1566 63),Z2762,Z3965⟩⟩,⟨⟨(R u65 Z71 65),Z958,(R u57 Z2074 57),(R Z3210 u122 122)⟩,⟨Z452,(R u71 Z1175 71),Z2339,Z3528⟩,⟨Z609,(R (R Z1390 u92 92) u123 123),(R Z2562 u58 58),Z3789⟩,⟨Z795,(R Z1605 u127 127),Z2806,Z3997⟩⟩,⟨⟨Z259,Z1002,(R Z2142 u58 58),Z3319⟩,⟨Z478,Z1222,Z2367,Z3589⟩,⟨Z680,Z1498,Z2607,Z3866⟩,⟨(R u1 Z823 1),(R Z1658 u92 92),(R u57 Z2927 57),Z4028⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1054,(R (R u107 Z2222 107) u123 123),Z3384⟩,⟨Z499,(R u121 Z1268 121),(R (R Z2404 u39 39) u43 43),Z3661⟩,⟨(R u7 Z720 7),Z1542,(R u124 Z2682 124),Z3941⟩,⟨Z878,(R (R (R (R Z1791 u3 3) u33 33) u39 39) u43 43),(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4160,(R u1 Z42 1),(R u1 Z42 1)⟩,Z910,(R u101 Z1936 101),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨(R u65 Z418 65),Z1128,(R u101 Z2304 101),Z3452⟩,⟨Z576,(R (R Z1340 u92 92) u122 122),(R u57 Z2499 57),Z3762⟩,⟨Z773,(R u63 Z1572 63),Z2784,Z3975⟩⟩,⟨⟨(R u36 Z156 36),Z970,(R u121 Z2100 121),(R (R u63 Z3232 63) u64 64)⟩,⟨Z456,Z1184,Z2343,Z3563⟩,⟨Z628,Z1447,(R Z2567 u58 58),Z3821⟩,⟨Z799,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z2829 u39 39) u56 56),Z4002⟩⟩,⟨⟨(R Z270 u5 5),(R Z1017 u92 92),(R Z2164 u122 122),Z3324⟩,⟨Z482,(R Z1233 u120 120),Z2371,Z3614⟩,⟨Z695,Z1530,Z2630,Z3875⟩,⟨(R u65 Z845 65),(R u36 Z1726 36),(R u121 Z2940 121),Z4034⟩⟩,⟨⟨(R u7 Z339 7),Z1076,(R u36 Z2238 36),Z3390⟩,⟨(R u107 Z523 107),(R u121 Z1276 121),Z2435,Z3668⟩,⟨(R u71 Z736 71),Z1546,(R u37 Z2703 37),Z3945⟩,⟨Z884,(R u36 Z1831 36),(R u63 (R u57 Z3106 57) 63),Z4074⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z919,(R u101 Z1940 101),Z3188⟩,⟨Z440,(R u7 Z1148 7),(R u101 Z2316 101),Z3477⟩,⟨Z594,(R Z1364 u28 28),(R u121 Z2519 121),Z3775⟩,⟨Z777,Z1584,Z2797,Z3981⟩⟩,⟨⟨(R u36 Z161 36),Z977,Z2121,(R (R u63 Z3236 63) u64 64)⟩,⟨Z460,Z1196,Z2348,Z3569⟩,⟨Z644,(R Z1471 u30 30),Z2580,Z3825⟩,⟨Z804,Z1634,(R u57 Z2919 57),Z4012⟩⟩,⟨⟨Z293,(R Z1022 u92 92),(R Z2169 u122 122),Z3333⟩,⟨Z486,(R u57 Z1244 57),Z2375,Z3619⟩,⟨Z703,Z1534,(R Z2645 u123 123),Z3879⟩,⟨Z864,Z1755,(R u121 Z2944 121),Z4044⟩⟩,⟨⟨(R u7 Z344 7),(R Z1102 u30 30),(R u107 Z2253 107),Z3427⟩,⟨(R u107 Z535 107),Z1288,Z2444,Z3708⟩,⟨(R u71 Z745 71),Z1555,(R u101 Z2729 101),Z3955⟩,⟨Z894,(R u36 Z1844 36),(R u63 (R u57 Z3117 57) 63),Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4148,(R u65 Z22 65),(R u65 Z22 65)⟩,Z902,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u121 Z3137 121)⟩,⟨(R u71 Z368 71),Z1114,(R u124 Z2265 124),Z3436⟩,⟨Z559,(R (R Z1313 u30 30) u58 58),Z2471,Z3733⟩,⟨Z758,(R u63 Z1563 63),Z2753,Z3962⟩⟩,⟨⟨(R u65 Z68 65),Z947,(R u36 Z2029 36),(R Z3206 u122 122)⟩,⟨Z447,(R u71 Z1169 71),Z2332,Z3515⟩,⟨Z599,Z1381,Z2541,Z3783⟩,⟨Z790,(R Z1602 u127 127),(R Z2802 u120 120),Z3992⟩⟩,⟨⟨(R (R Z189 u67 67) u100 100),(R Z995 u28 28),(R Z2138 u58 58),(R (R Z3314 u120 120) u127 127)⟩,⟨Z473,Z1213,Z2362,Z3577⟩,⟨(R Z675 u30 30),Z1495,(R Z2592 u122 122),Z3841⟩,⟨Z810,(R Z1654 u92 92),(R u57 Z2924 57),Z4019⟩⟩,⟨⟨(R u71 Z320 71),Z1032,(R (R u107 Z2219 107) u123 123),Z3372⟩,⟨Z492,(R u57 Z1253 57),Z2382,Z3654⟩,⟨(R u7 Z714 7),Z1539,(R u36 Z2657 36),Z3886⟩,⟨Z875,(R (R Z1761 u97 97) u100 100),(R u124 Z3095 124),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4154 u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,Z907,(R u37 Z1912 37),(R Z3155 u127 127)⟩,⟨(R u1 Z398 1),Z1125,(R u37 Z2291 37),Z3445⟩,⟨(R Z570 u28 28),(R (R Z1337 u92 92) u122 122),(R u57 Z2490 57),Z3758⟩,⟨Z770,(R u63 Z1568 63),Z2770,Z3971⟩⟩,⟨⟨Z87,Z961,(R (R Z2086 u33 33) u43 43),(R u63 Z3225 63)⟩,⟨Z453,Z1177,Z2340,Z3531⟩,⟨(R Z621 u5 5),(R (R Z1391 u92 92) u123 123),(R Z2563 u58 58),Z3816⟩,⟨Z796,Z1606,(R u63 Z2817 63),Z3999⟩⟩,⟨⟨Z261,Z1003,(R Z2143 u58 58),Z3321⟩,⟨Z479,Z1225,Z2368,Z3591⟩,⟨Z685,Z1527,Z2616,Z3868⟩,⟨Z833,Z1712,(R u57 Z2928 57),Z4029⟩⟩,⟨⟨Z334,Z1056,Z2223,Z3385⟩,⟨(R (R Z515 u3 3) u43 43),(R u121 Z1270 121),(R u107 Z2409 107),Z3663⟩,⟨(R u7 Z723 7),Z1543,(R u124 Z2688 124),Z3942⟩,⟨Z879,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z4163 u56 56) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,Z911,(R u101 Z1937 101),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨(R u65 Z422 65),(R u7 Z1137 7),(R u101 Z2307 101),Z3454⟩,⟨Z577,Z1341,(R u57 Z2503 57),Z3763⟩,⟨Z774,Z1580,Z2786,(R (R Z3976 u56 56) u120 120)⟩⟩,⟨⟨(R u36 Z157 36),Z971,(R u121 (R u107 Z2102 107) 121),(R (R u63 Z3233 63) u64 64)⟩,⟨Z457,Z1187,Z2345,Z3564⟩,⟨Z631,(R Z1468 u30 30),Z2570,Z3822⟩,⟨Z800,(R (R Z1630 u30 30) u64 64),(R (R (R Z2853 u103 103) u120 120) u127 127),Z4008⟩⟩,⟨⟨Z284,(R Z1018 u92 92),(R Z2166 u122 122),Z3325⟩,⟨Z483,Z1235,Z2372,Z3615⟩,⟨Z699,Z1531,Z2636,Z3876⟩,⟨(R u65 Z847 65),(R u36 Z1727 36),(R u121 Z2941 121),Z4035⟩⟩,⟨⟨(R u7 Z340 7),Z1088,(R u36 Z2241 36),Z3413⟩,⟨Z525,(R u121 Z1277 121),Z2437,Z3670⟩,⟨(R u71 Z739 71),Z1550,(R u37 Z2710 37),Z3951⟩,⟨Z887,(R u36 Z1839 36),(R u57 Z3111 57),(R (R Z4075 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z921,(R u101 Z1941 101),Z3192⟩,⟨Z441,(R u7 Z1149 7),(R u101 Z2317 101),Z3488⟩,⟨(R Z595 u92 92),(R Z1365 u28 28),(R u121 Z2523 121),Z3776⟩,⟨Z778,Z1585,Z2798,Z3982⟩⟩,⟨⟨Z178,Z982,Z2122,(R u124 Z3302 124)⟩,⟨Z461,Z1199,Z2351,Z3570⟩,⟨(R Z647 u69 69),(R Z1472 u30 30),Z2583,Z3830⟩,⟨Z805,Z1636,(R u57 Z2920 57),(R (R Z4013 u56 56) u120 120)⟩⟩,⟨⟨(R Z296 u69 69),Z1023,(R u107 Z2198 107),Z3335⟩,⟨Z487,(R u57 Z1245 57),Z2377,Z3620⟩,⟨Z704,Z1535,(R Z2646 u123 123),Z3880⟩,⟨Z865,Z1756,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4045⟩⟩,⟨⟨(R u71 Z362 71),Z1105,(R u124 (R u107 Z2255 107) 124),Z3430⟩,⟨(R u107 Z538 107),(R (R Z1309 u28 28) u30 30),(R Z2456 u64 64),Z3710⟩,⟨(R u71 Z746 71),Z1556,(R u101 Z2732 101),(R (R Z3956 u56 56) u120 120)⟩,⟨Z895,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u63 (R u57 Z3118 57) 63),Z4135⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
