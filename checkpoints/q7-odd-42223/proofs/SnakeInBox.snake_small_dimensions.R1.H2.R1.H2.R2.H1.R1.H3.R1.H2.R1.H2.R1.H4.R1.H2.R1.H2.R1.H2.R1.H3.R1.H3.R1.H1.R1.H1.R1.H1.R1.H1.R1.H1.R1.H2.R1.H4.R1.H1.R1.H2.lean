import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2470950 : Store4 := (node (node (node (node (node (lf 1327236) (lf 106115691372703) (lf 2080894) (lf 1327236)) (node (lf 7969822190145161576584) (lf 794713) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 15369412773) (lf 15638012073) (lf 15369412773) (lf 15369412773)) (node (lf 1450129) (lf 3162383) (lf 1450129) (lf 1450129))) (node (node (lf 900812294115631236) (lf 106115691389089) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 4228112407) (lf 15101304989) (lf 4228112407) (lf 4228112407)) (node (lf 26940786663461) (lf 16040943847) (lf 26940786663461) (lf 26940786663461)) (node (lf 12349513876) (lf 3342703) (lf 12349513876) (lf 12349513876))) (node (node (lf 14026940553) (lf 57180510879817) (lf 14026940553) (lf 14026940553)) (node (lf 53330676293649) (lf 9445746397716005191840) (lf 53330676293649) (lf 53330676293649)) (node (lf 1053944579064422562) (lf 8523849851) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 101717107974297) (lf 98967321215016) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 3691192343) (lf 14027432137) (lf 3691192343) (lf 3691192343)) (node (lf 123708011454609) (lf 60480119693350) (lf 123708011454609) (lf 123708011454609)) (node (lf 12819226791) (lf 140203773386943) (lf 12819226791) (lf 12819226791)) (node (lf 12550750362) (lf 1490998) (lf 12550750362) (lf 12550750362)))) (node (node (node (lf 13221601413) (lf 105015911309487) (lf 13221601413) (lf 13221601413)) (node (lf 102815008792731) (lf 729113) (lf 102815008792731) (lf 102815008792731)) (node (lf 30239724216359) (lf 130857723322538) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953460881) (lf 3326223) (lf 12953460881) (lf 12953460881))) (node (node (lf 10537246853) (lf 1153027620231119024) (lf 10537246853) (lf 10537246853)) (node (lf 14966595743) (lf 8523620447) (lf 14966595743) (lf 14966595743)) (node (lf 101716168335497) (lf 17114718383) (lf 101716168335497) (lf 101716168335497)) (node (lf 34638307581975) (lf 92369177608216) (lf 34638307581975) (lf 34638307581975))) (node (node (lf 1220629) (lf 8560262142083443753096) (lf 1220629) (lf 1220629)) (node (lf 106113677910169) (lf 1876069) (lf 106113677910169) (lf 106113677910169)) (node (lf 96768433094796) (lf 68727732019293) (lf 96768433094796) (lf 96768433094796)) (node (lf 106115288703145) (lf 1376296) (lf 106115288703145) (lf 106115288703145))) (node (node (lf 12215107735) (lf 14027399313) (lf 12215107735) (lf 12215107735)) (node (lf 1351717) (lf 1908841) (lf 1351717) (lf 1351717)) (node (lf 1450033) (lf 1153061708313116862) (lf 1450033) (lf 1450033)) (node (lf 35738356211759) (lf 1523770) (lf 35738356211759) (lf 35738356211759)))) (node (node (node (lf 22541666230281) (lf 140200551866527) (lf 22541666230281) (lf 22541666230281)) (node (lf 3394345040695296950284) (lf 5973286937) (lf 3394345040695296950284) (lf 3394345040695296950284)) (node (lf 100616656707747) (lf 15906726117) (lf 100616656707747) (lf 100616656707747)) (node (lf 29140480991253) (lf 3309873) (lf 29140480991253) (lf 29140480991253))) (node (node (lf 1433745) (lf 1153027619828400288) (lf 1433745) (lf 1433745)) (node (lf 1318945) (lf 1843297) (lf 1318945) (lf 1318945)) (node (lf 8560118009301034123400) (lf 17248886993) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 105015642742935) (lf 105563317338136) (lf 105015642742935) (lf 105015642742935))) (node (node (lf 10268876933) (lf 13758931085) (lf 10268876933) (lf 10268876933)) (node (lf 106113677893785) (lf 6980149284) (lf 106113677893785) (lf 106113677893785)) (node (lf 3288719399) (lf 17181941996) (lf 3288719399) (lf 3288719399)) (node (lf 864792845495992488) (lf 102266661453876) (lf 864792845495992488) (lf 864792845495992488))) (node (node (lf 396334361072549908) (lf 1810581) (lf 396334361072549908) (lf 396334361072549908)) (node (lf 12148056227) (lf 7047258185) (lf 12148056227) (lf 12148056227)) (node (lf 1450159) (lf 141304358772929) (lf 1450159) (lf 1450159)) (node (lf 34638576148511) (lf 1572928) (lf 34638576148511) (lf 34638576148511)))) (node (node (node (lf 92919001325701) (lf 1581121) (lf 92919001325701) (lf 92919001325701)) (node (lf 990879889489084564) (lf 1810525) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 100617059360931) (lf 1941709) (lf 100617059360931) (lf 100617059360931)) (node (lf 3557064724) (lf 3293521) (lf 3557064724) (lf 3557064724))) (node (node (lf 5435957257) (lf 15369609413) (lf 5435957257) (lf 5435957257)) (node (lf 35736342732817) (lf 123710025179345) (lf 35736342732817) (lf 35736342732817)) (node (lf 12550791339) (lf 1153052362061512880) (lf 12550791339) (lf 12550791339)) (node (lf 101167352037526) (lf 92369446043676) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 12147925125) (lf 1712209) (lf 12147925125) (lf 12147925125)) (node (lf 123708011454621) (lf 129757741613220) (lf 123708011454621) (lf 123708011454621)) (node (lf 7449600047) (lf 69826438225983) (lf 7449600047) (lf 7449600047)) (node (lf 549473243359494170) (lf 138550545711156) (lf 549473243359494170) (lf 549473243359494170))) (node (node (lf 6789122479188201341064) (lf 6308954134) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 15369314469) (lf 15638257865) (lf 15369314469) (lf 15369314469)) (node (lf 12953460905) (lf 3350935) (lf 12953460905) (lf 12953460905)) (node (lf 106115691405487) (lf 1835104) (lf 106115691405487) (lf 106115691405487))))) (node (node (node (node (lf 10000343173) (lf 140200686117047) (lf 125357748158536) (lf 10000343173)) (node (lf 7969822190145161560200) (lf 6510288921) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 15369281669) (lf 1049465172316979368) (lf 15369281669) (lf 15369281669)) (node (lf 106114751733905) (lf 3244303) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 17985306637) (lf 141300197744817) (lf 17985306637) (lf 17985306637)) (node (lf 6375596055) (lf 14832738461) (lf 6375596055) (lf 6375596055)) (node (lf 22542605918217) (lf 17114718443) (lf 22542605918217) (lf 22542605918217)) (node (lf 101167217803412) (lf 3252619) (lf 101167217803412) (lf 101167217803412))) (node (node (lf 11879587985) (lf 48383880929288) (lf 11879587985) (lf 11879587985)) (node (lf 88521357631641) (lf 9445746397716005126304) (lf 88521357631641) (lf 88521357631641)) (node (lf 11879669925) (lf 8389615675) (lf 11879669925) (lf 11879669925)) (node (lf 106115288719529) (lf 100066832859176) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 3691241495) (lf 15101206733) (lf 3691241495) (lf 3691241495)) (node (lf 11208532131) (lf 6980165670) (lf 11208532131) (lf 11208532131)) (node (lf 16040452263) (lf 140754603065566) (lf 16040452263) (lf 16040452263)) (node (lf 1564735) (lf 109963377180726) (lf 1564735) (lf 1564735)))) (node (node (node (lf 11074183301) (lf 105015911309471) (lf 11074183301) (lf 11074183301)) (node (lf 10604478619) (lf 6510288969) (lf 10604478619) (lf 10604478619)) (node (lf 56628003282983) (lf 1941613) (lf 56628003282983) (lf 56628003282983)) (node (lf 3691421747) (lf 3195163) (lf 3691421747) (lf 3691421747))) (node (node (lf 13758603405) (lf 1153027620231119008) (lf 13758603405) (lf 13758603405)) (node (lf 12819095707) (lf 6510338079) (lf 12819095707) (lf 12819095707)) (node (lf 128104984289445) (lf 1144045712696983726) (lf 128104984289445) (lf 128104984289445)) (node (lf 34088551858214) (lf 98966247473176) (lf 34088551858214) (lf 34088551858214))) (node (node (lf 29139004497941) (lf 1917132) (lf 29139004497941) (lf 29139004497941)) (node (lf 123705863954585) (lf 59930430971941) (lf 123705863954585) (lf 123705863954585)) (node (lf 129754184630436) (lf 8389607532) (lf 129754184630436) (lf 129754184630436)) (node (lf 106115288703129) (lf 109962437656616) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 1253401) (lf 15101206673) (lf 1253401) (lf 1253401)) (node (lf 55528894308389) (lf 7047274597) (lf 55528894308389) (lf 55528894308389)) (node (lf 35737416572945) (lf 17249067261) (lf 35737416572945) (lf 35737416572945)) (node (lf 35738356211743) (lf 109963645616186) (lf 35738356211743) (lf 35738356211743)))) (node (node (node (lf 40134926016521) (lf 140200551833775) (lf 40134926016521) (lf 40134926016521)) (node (lf 121506840682651) (lf 15101272265) (lf 121506840682651) (lf 121506840682651)) (node (lf 127004935774371) (lf 15906676941) (lf 127004935774371) (lf 127004935774371)) (node (lf 3557179428) (lf 3277119) (lf 3557179428) (lf 3557179428))) (node (node (lf 11678236816) (lf 13758963909) (lf 11678236816) (lf 11678236816)) (node (lf 53330676293663) (lf 436900847076180000) (lf 53330676293663) (lf 53330676293663)) (node (lf 8560118009301034107016) (lf 1153052362330144944) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 855785096552431766) (lf 1245208) (lf 855785096552431766) (lf 855785096552431766))) (node (node (lf 12147957909) (lf 15906611405) (lf 12147957909) (lf 12147957909)) (node (lf 123705863938201) (lf 129757943210180) (lf 123705863938201) (lf 123705863938201)) (node (lf 4228259887) (lf 17181941980) (lf 4228259887) (lf 4228259887)) (node (lf 833265998702641304) (lf 105565196386356) (lf 833265998702641304) (lf 833265998702641304))) (node (node (lf 396334361072533512) (lf 1613973) (lf 396334361072533512) (lf 396334361072533512)) (node (lf 15369281699) (lf 7047258153) (lf 15369281699) (lf 15369281699)) (node (lf 106114751783081) (lf 17249050849) (lf 106114751783081) (lf 106114751783081)) (node (lf 69823216705591) (lf 109964048269376) (lf 69823216705591) (lf 69823216705591)))) (node (node (node (lf 92919001391241) (lf 4362584112) (lf 92919001391241) (lf 92919001391241)) (node (lf 990879889489035404) (lf 68725987057693) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 127005875298467) (lf 15906676941) (lf 127005875298467) (lf 127005875298467)) (node (lf 101716973625493) (lf 3318163) (lf 101716973625493) (lf 101716973625493))) (node (node (lf 3288604689) (lf 15369543813) (lf 3288604689) (lf 3288604689)) (node (lf 53330676293661) (lf 123710025113761) (lf 53330676293661) (lf 53330676293661)) (node (lf 12550758563) (lf 1153051262549885104) (lf 12550758563) (lf 12550758563)) (node (lf 855785096552431766) (lf 102265050841116) (lf 855785096552431766) (lf 855785096552431766))) (node (node (lf 1237015) (lf 53331750363153) (lf 1237015) (lf 1237015)) (node (lf 106113677861009) (lf 1062977070777794724) (lf 106113677861009) (lf 106113677861009)) (node (lf 11879702695) (lf 69827176546398) (lf 11879702695) (lf 11879702695)) (node (lf 105015911211163) (lf 139650057355316) (lf 105015911211163) (lf 105015911211163))) (node (node (lf 7969714099905612644488) (lf 720918) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 99517145063557) (lf 15638257833) (lf 99517145063557) (lf 99517145063557)) (node (lf 1450153) (lf 3227913) (lf 1450153) (lf 1450153)) (node (lf 106115691405471) (lf 1867876) (lf 106115691405471) (lf 106115691405471))))) (node (node (node (node (lf 11074084997) (lf 140200686117039) (lf 138551887888456) (lf 11074084997)) (node (lf 1269787) (lf 729161) (lf 1269787) (lf 1269787)) (node (lf 125906229436549) (lf 16040960235) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953460905) (lf 3260687) (lf 12953460905) (lf 12953460905))) (node (node (lf 9731940485) (lf 106115288670369) (lf 9731940485) (lf 9731940485)) (node (lf 6375858207) (lf 16980353181) (lf 6375858207) (lf 6375858207)) (node (lf 468400752277356552) (lf 17114718439) (lf 468400752277356552) (lf 468400752277356552)) (node (lf 12148048020) (lf 3187075) (lf 12148048020) (lf 12148048020))) (node (node (lf 14027202705) (lf 57180510822408) (lf 14027202705) (lf 14027202705)) (node (lf 106113677910173) (lf 9445746397715736690848) (lf 106113677910173) (lf 106113677910173)) (node (lf 15906201765) (lf 8523833403) (lf 15906201765) (lf 15906201765)) (node (lf 106115288719513) (lf 102265856147496) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 100615985504407) (lf 14027432081) (lf 100615985504407) (lf 100615985504407)) (node (lf 11476983971) (lf 130857454854342) (lf 11476983971) (lf 11476983971)) (node (lf 16040583343) (lf 140754603065534) (lf 16040583343) (lf 16040583343)) (node (lf 35738356244535) (lf 138550679928886) (lf 35738356244535) (lf 35738356244535)))) (node (node (node (lf 13221798021) (lf 140200551866551) (lf 13221798021) (lf 13221798021)) (node (lf 12483543195) (lf 53332287234073) (lf 12483543195) (lf 12483543195)) (node (lf 56628540153895) (lf 15906726117) (lf 56628540153895) (lf 56628540153895)) (node (lf 3959857203) (lf 3309863) (lf 3959857203) (lf 3959857203))) (node (node (lf 148437157003280) (lf 1153027620231053472) (lf 148437157003280) (lf 148437157003280)) (node (lf 12819095703) (lf 140202833862815) (lf 12819095703) (lf 12819095703)) (node (lf 6789194545579406164104) (lf 17248936169) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 34088551858198) (lf 100065759117336) (lf 34088551858198) (lf 34088551858198))) (node (node (lf 99516339658901) (lf 14832771277) (lf 99516339658901) (lf 99516339658901)) (node (lf 123708011454623) (lf 7248609381) (lf 123708011454623) (lf 123708011454623)) (node (lf 129754184630412) (lf 8389607516) (lf 129754184630412) (lf 129754184630412)) (node (lf 101716973658265) (lf 138549740404776) (lf 101716973658265) (lf 101716973658265))) (node (node (lf 18143619768341) (lf 1008921229187940496) (lf 18143619768341) (lf 18143619768341)) (node (lf 11342749859) (lf 7047274569) (lf 11342749859) (lf 11342749859)) (node (lf 1369121227842846736) (lf 17249067233) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 69823350956087) (lf 138550948364346) (lf 69823350956087) (lf 69823350956087)))) (node (node (node (lf 40134926082057) (lf 140200551833759) (lf 40134926082057) (lf 40134926082057)) (node (lf 121506840682637) (lf 15101272217) (lf 121506840682637) (lf 121506840682637)) (node (lf 100617059377319) (lf 1941733) (lf 100617059377319) (lf 100617059377319)) (node (lf 3557179412) (lf 3178833) (lf 3557179412) (lf 3557179412))) (node (node (lf 1187857) (lf 125907840344261) (lf 1187857) (lf 1187857)) (node (lf 35736342732825) (lf 436900846807679008) (lf 35736342732825) (lf 35736342732825)) (node (lf 1400875) (lf 1071986469257216176) (lf 1400875) (lf 1400875)) (node (lf 104465954168998) (lf 109961363914776) (lf 104465954168998) (lf 104465954168998))) (node (node (lf 99516339626117) (lf 14832738445) (lf 99516339626117) (lf 99516339626117)) (node (lf 106113677893777) (lf 129757943210148) (lf 106113677893777) (lf 106113677893777)) (node (lf 7449485359) (lf 16980476124) (lf 7449485359) (lf 7449485359)) (node (lf 864792845495894168) (lf 1474612) (lf 864792845495894168) (lf 864792845495894168))) (node (node (lf 88520954929289) (lf 120960776175764) (lf 88520954929289) (lf 88520954929289)) (node (lf 12148088997) (lf 7047028777) (lf 12148088997) (lf 12148088997)) (node (lf 11879702697) (lf 17249050817) (lf 11879702697) (lf 11879702697)) (node (lf 96114251522628260181950494) (lf 138551351017536) (lf 96114251522628260181950494) (lf 96114251522628260181950494)))) (node (node (node (lf 110512261243017) (lf 4362584096) (lf 110512261243017) (lf 110512261243017)) (node (lf 2214846487) (lf 15101305037) (lf 2214846487) (lf 2214846487)) (node (lf 1035927981531652258) (lf 1957999) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 101167217803412) (lf 3285391) (lf 101167217803412) (lf 101167217803412))) (node (node (lf 5436219409) (lf 1026932878649892996) (lf 5436219409) (lf 5436219409)) (node (lf 53328528744465) (lf 9445746397716005191888) (lf 53328528744465) (lf 53328528744465)) (node (lf 15771984035) (lf 1007667) (lf 15771984035) (lf 15771984035)) (node (lf 106115288719541) (lf 1277980) (lf 106115288719541) (lf 106115288719541))) (node (node (lf 30238650343447) (lf 184723389874192) (lf 30238650343447) (lf 30238650343447)) (node (lf 123705863905425) (lf 1892455) (lf 123705863905425) (lf 123705863905425)) (node (lf 11745452199) (lf 69827176546366) (lf 11745452199) (lf 11745452199)) (node (lf 12752216234) (lf 102266795671606) (lf 12752216234) (lf 12752216234))) (node (node (lf 7969822190145161576596) (lf 6308954134) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 125906229469349) (lf 15638241481) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953460881) (lf 3293449) (lf 12953460881) (lf 12953460881)) (node (lf 140200686117051) (lf 1884262) (lf 140200686117051) (lf 140200686117051))))) (node (node (node (node (lf 10000375941) (lf 140200686117023) (lf 139651399532616) (lf 10000375941)) (node (lf 155035032076315) (lf 5973286937) (lf 155035032076315) (lf 155035032076315)) (node (lf 1368103) (lf 15906726059) (lf 1368103) (lf 1368103)) (node (lf 11879653521) (lf 3293455) (lf 11879653521) (lf 11879653521))) (node (node (lf 10537279629) (lf 869299194036617376) (lf 10537279629) (lf 10537279629)) (node (lf 10805829783) (lf 1826911) (lf 10805829783) (lf 10805829783)) (node (lf 128104447402149) (lf 16040911023) (lf 128104447402149) (lf 128104447402149)) (node (lf 1499191) (lf 3219847) (lf 1499191) (lf 1499191))) (node (node (lf 7674638256168252833928) (lf 468422745127460872) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 123705863954589) (lf 9445746396616225063072) (lf 123705863954589) (lf 123705863954589)) (node (lf 15906152589) (lf 2072701) (lf 15906152589) (lf 15906152589)) (node (lf 101717107875993) (lf 105564391079976) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 10604445847) (lf 15101206729) (lf 10604445847) (lf 10604445847)) (node (lf 93469629776035) (lf 127558852591782) (lf 93469629776035) (lf 93469629776035)) (node (lf 8781505959783715651750) (lf 140754602934462) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 69823350956091) (lf 105565599039546) (lf 69823350956091) (lf 69823350956091)))) (node (node (node (lf 1122313) (lf 140200551866543) (lf 1122313) (lf 1122313)) (node (lf 1286173) (lf 6510288921) (lf 1286173) (lf 1286173)) (node (lf 1324087980348211239) (lf 1941739) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 3959873587) (lf 3178801) (lf 3959873587) (lf 3959873587))) (node (node (lf 1302673) (lf 9445602264933327044768) (lf 1302673) (lf 1302673)) (node (lf 14966841503) (lf 17047478430) (lf 14966841503) (lf 14966841503)) (node (lf 8560081976655523119240) (lf 16040927441) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 30239925518358) (lf 102264782405656) (lf 30239925518358) (lf 30239925518358))) (node (node (lf 10537345173) (lf 15906513101) (lf 10537345173) (lf 10537345173)) (node (lf 88521223381137) (lf 59380608049188) (lf 88521223381137) (lf 88521223381137)) (node (lf 129754184581260) (lf 8389492828) (lf 129754184581260) (lf 129754184581260)) (node (lf 106115288604825) (lf 100067638165556) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 13745439023113) (lf 1810629) (lf 13745439023113) (lf 13745439023113)) (node (lf 99517145063587) (lf 7047274537) (lf 99517145063587) (lf 99517145063587)) (node (lf 1369129474381430800) (lf 17249067201) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 34638576148527) (lf 139650460008506) (lf 34638576148527) (lf 34638576148527)))) (node (node (node (lf 1188972293469110281) (lf 9371810785588483047582) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 720662262378037388) (lf 14564270233) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 127005875314855) (lf 2072813) (lf 127005875314855) (lf 127005875314855)) (node (lf 29140413874196) (lf 3211601) (lf 29140413874196) (lf 29140413874196))) (node (node (lf 3288473609) (lf 15369576645) (lf 3288473609) (lf 3288473609)) (node (lf 53328528777241) (lf 436899747296051232) (lf 53328528777241) (lf 53328528777241)) (node (lf 11745452195) (lf 1153052362329948336) (lf 11745452195) (lf 11745452195)) (node (lf 104465954168982) (lf 138548666662936) (lf 104465954168982) (lf 104465954168982))) (node (node (lf 12147990677) (lf 8707854109071898083468) (lf 12147990677) (lf 12147990677)) (node (lf 123705863938193) (lf 127558718357668) (lf 123705863938193) (lf 123705863938193)) (node (lf 7449468967) (lf 2089087) (lf 7449468967) (lf 7449468967)) (node (lf 549473243359494186) (lf 109963242962996) (lf 549473243359494186) (lf 549473243359494186))) (node (node (lf 119307817394327) (lf 770136) (lf 119307817394327) (lf 119307817394327)) (node (lf 11342749829) (lf 15638257893) (lf 11342749829) (lf 11342749829)) (node (lf 12953460911) (lf 17248821441) (lf 12953460911) (lf 12953460911)) (node (lf 106115691405495) (lf 1638472) (lf 106115691405495) (lf 106115691405495)))) (node (node (node (lf 900803498022609028) (lf 4362469408) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 4228128799) (lf 16980386013) (lf 4228128799) (lf 4228128799)) (node (lf 1384489) (lf 201219084509230) (lf 1384489) (lf 1384489)) (node (lf 12349513892) (lf 3309935) (lf 12349513892) (lf 12349513892))) (node (node (lf 10805715081) (lf 1638599) (lf 10805715081) (lf 10805715081)) (node (lf 53330676293657) (lf 8302034753247350751392) (lf 53330676293657) (lf 53330676293657)) (node (lf 15772115115) (lf 999474) (lf 15772115115) (lf 15772115115)) (node (lf 101717107974313) (lf 109961632350236) (lf 101717107974313) (lf 101717107974313))) (node (node (lf 2080579607) (lf 184724396580880) (lf 2080579607) (lf 2080579607)) (node (lf 123708011454617) (lf 7382827111) (lf 123708011454617) (lf 123708011454617)) (node (lf 12819226795) (lf 69827176415294) (lf 12819226795) (lf 12819226795)) (node (lf 12752216218) (lf 105565330604086) (lf 12752216218) (lf 12752216218))) (node (node (lf 7969822186296669536392) (lf 6510288969) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12148056197) (lf 15638241449) (lf 12148056197) (lf 12148056197)) (node (lf 1581233) (lf 3195149) (lf 1581233) (lf 1581233)) (node (lf 106115691372719) (lf 2064508) (lf 106115691372719) (lf 106115691372719))))))
set_option maxRecDepth 65536 in
private def p2470950 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa0e030828304f5 0xb82204c0fb0001 0x45c09842e1821a 0x3bc204440b85f6) (w 0x76e0ed814c8813 0x5b41c083a5071d 0xd0c1a5416d805a 0x10360c58194871f)) (q (w 0xcea207c18d0325 0xbfc0c381330082 0x87207ec0fd0823 0x3ac0c94413817e) (w 0x105e18a82d4882b 0xca20cc10d0355 0x39408e441b81aa 0x107614d82b281cb))) (q (q (w 0xde601683790711 0x6921c4c027029d 0xc2c1a5441f80ae 0x9be13782d88843) (w 0xb62211c0530341 0x2b4033427384e6 0xce2033c1b50372 0x7341e341b9830a)) (q (w 0xbfc20144258396 0x8dc16944038796 0x3e607c82d6884f 0xd4216bc3a70715) (w 0xe2e1ba8351862e 0x77a214c30f0495 0x5cc019442b83fa 0x4540ff81b2885b)))) (q (q (q (w 0x10be0fd80328367 0x4ca218c2eb05a1 0x3d40cf443382f6 0x10de1a1834c886b) (w 0x68a0bac1750065 0x10260e680530812 0x52a219c0f50865 0x45401944398276)) (q (w 0x4c407181328877 0x8141038032887b 0x41c09a80e6887f 0xd7a220c1ab03ae) (w 0x7e421744438552 0x83c108803283f3 0x4e410481dc885f 0x22410581de8413))) (q (q (w 0xd32104c2090066 0x7cc0d6420b867a 0x75e1a281d6888b 0xe612280390481) (w 0xd2a091c123021d 0x9a401944478682 0x6240bb803284d3 0x1126032803282ef)) (q (w 0xe4a021c0430065 0xb40fa8385073a 0x60c0e7822e83eb 0x81c20d438581b6) (w 0x53a1c9c2290462 0x4440da439d8056 0x1d603a812c8837 0x2dc225c01500e5))))) (q (q (q (q (w 0x113e05a821c889b 0x87a228c2f705a9 0x45c0da44538176 0xa36146844c822f) (w 0xada226c31d066d 0x1840d64455816e 0x19e088806688af 0x6d222cc18b0325)) (q (w 0x96c123445b822a 0x117e18a82da88bb 0xd32182c3050671 0x118e1a184618536) (w 0xb920d9c1c30365 0xe8c1bd4465864a 0xe8e02d827a86f7 0x652233c34106bd))) (q (q (w 0x4ec07344698416 0x11b61a0834c88d7 0x11a237c2fd05a5 0x85401944718036) (w 0x60c21642138426 0x8040ff8032842b 0x6d4032843a885b 0x62c20a443b836e)) (q (w 0x11ce0e78230882b 0x11d617c83250671 0x106223bc319066d 0x6a413d44798316) (w 0x94c12a814c8353 0x11ee09d81dc84ab 0x5c60c081710065 0x39223ec061035d)))) (q (q (q (w 0x63c22240e582ba 0x10ee0e3843a82bb 0xb21c1c3830059 0xe1c01643818702) (w 0xe061d28380805b 0xdf21bfc3a706fd 0xe6c1cc437d8736 0xb61cd802c870f)) (q (w 0xed21ccc18b0355 0xed21cdc28f0516 0x89a1d2c2850512 0x6da1d3c179039e) (w 0x714113817700ca 0x4a403e444583ee 0x41c0d7805b00f6 0x63c08481aa80b7))) (q (q (w 0x2f4039407b83de 0xd1422140118022 0x4260f3844e817b 0xe32094c23508dd) (w 0x3c400041af870e 0x5da11ac0ff03df 0x79c1af43878402 0xcfc0c783e086bf)) (q (w 0x11be05d821c8887 0x1c20ecc18d03b1 0x7c40d6447f8142 0x8c41c3822a83e3) (w 0x5ba240c1bd070f 0x1740f8416f8722 0x28c159405d831e 0x5f41c4409d813a)))))) (q (q (q (q (q (w 0x15602a800083e3 0x8c2080c10108bd 0x5fc116439182fe 0x604132847688bf) (w 0x11de025819484cb 0x95a0bac18702e9 0x2cc10e418784c2 0x6fc03340b383d6)) (q (w 0x184143827a80cf 0x120e05f821e84c3 0x1072242c04b0519 0xc1c0a04487816e) (w 0x4840c941418292 0x4860c5821b0356 0xd92183c17b0665 0x2be1928363015e))) (q (q (w 0x9a2232c2f708c9 0xca134c475015e 0x5ec1ce4475818a 0x11d606a8474873b) (w 0x122604180a700fd 0x122e0e380650101 0xa6c246c20b0325 0x3ac17982d0891f)) (q (w 0x11a2249c3c50923 0x6ea234c29b0096 0x10b401981bb80ca 0x39a0c1c18302e6) (w 0x20afc15f02c2 0xd042304161801a 0x1f4001808088c3 0x20601080808007)))) (q (q (q (w 0xd9224ac01d0265 0x4ca24bc2050652 0x164000449981ee 0x8a410284748937) (w 0xaa413b449d8462 0x96c06082b6893f 0x7de0fb81b48183 0x11c12b80930115)) (q (w 0x140a1814503be 0x82002c025001a 0x1224034400d807e 0xfe09c81dc804b) (w 0x125a023c3130251 0x63423b412986de 0x51618c839c8287 0xc2212bc1c90869))) (q (q (w 0x96e09f830f0642 0x11aa189c3190851 0x8d40d2439d81da 0xb5223bc05708d7) (w 0xa642364489861a 0xe7e016839e892f 0x532250c029029d 0x93c199414d8626)) (q (w 0x7f40ee44a38672 0x4e009845c894b 0x107a22ec31b0495 0x51c184441f81e2) (w 0x82410b815f02ca 0x7e421781e10156 0x4ec01580270496 0x51c09d814c828f))))) (q (q (q (q (w 0x536188845c828f 0x5c20afc13b03c1 0x11ec0a3815f0156 0x44e089839c828f) (w 0x9ea0afc29b069d 0x6fc21a421780c2 0x10be07b84a0873b 0x108a0e0c1c10345)) (q (w 0x79c10e44358396 0xc5e18b835488bb 0x11602080450261 0x52412a800b0135) (w 0x23404b41498056 0xd5611c824a84ab 0xb6a250c0e905b1 0x10da11cc2390636))) (q (q (w 0x84c21d431b8532 0x46e08d82e68427 0xca173c2fb060d 0xb62183c0db0192) (w 0x5a253c23b0206 0xdec00bc2450072 0x84e1c2821286f7 0x9e2152c2a5062d)) (q (w 0x2ac04b40a18142 0x4dc073425584aa 0xc540b8814e81cf 0x9e61a2835e826f) (w 0xad21afc281093d 0xbf42134385807a 0x9fe13f849e884f 0x92a254c35f07f1)))) (q (q (q (w 0x11e2138047061a 0x1002186c0510001 0x79c1ee44278952 0xec1c244a983da) (w 0x43417782e28077 0x26004823c821b 0x6920d5c1570355 0x3c421c40ff81fe)) (q (w 0x22e055808a847b 0xa6415482810565 0xa941de80bb062e 0xa96029846a8157) (w 0x22e0ee808b03c1 0xffc0eec341067d 0xaa617582de83c3 0xd04159c18b067d))) (q (q (w 0x8240c08388870b 0xee40a380548303 0x5417a812480ab 0xe2618a833a824b) (w 0xf32081c103026d 0x20a09bc3e5037e 0x8d40cf43b98036 0x1a60178068833f)) (q (w 0x2205cc0b9043d 0xbc002400984a2 0xfa41a28442800b 0x10e6028827484a3) (w 0x10e205cc16b0171 0xe5412f416b8476 0x3ac20743818702 0x75607a81d4872b))))))) (q (q (q (q (q (q (w 0x734180801d0865 0x27e04f847e8867 0x6820f2c1e507c9 0xf720d0c1a503aa) (w 0x10320eac18b031a 0x53413944398096 0x9ce1cf831e829b 0xb8a0dac1bd0369)) (q (w 0x9403f439f85da 0xf414181f4804b 0x118c24382b7014a 0xa6c236848302a6) (w 0xe22236c0bf051e 0xd0c19f438985fe 0x8cc125447f831a 0x11060c784408907))) (q (q (w 0xd6a167c2f1059d 0x1a4010435b854e 0xe00180808043 0x8c411480db03f1) (w 0x8ec08282d880d3 0x41600a82448103 0xc8419942d98522 0x5040f842f985f2)) (q (w 0x5060bb8033004e 0x8520f8c46d08dd 0xc86118822b0402 0x84a23dc47b0935) (w 0x6240fc421386de 0x6ca0c4c22b0462 0xd9a03bc30700ee 0x5e40e944ab86de)))) (q (q (q (w 0xcea256c22d0456 0xff2257c18505fe 0x102c1fe42f785ee 0xcae16e832a8817) (w 0xff2192c32507f9 0xb7408e42e585ca 0x39616e80e4823b 0xff216ec2dd0605)) (q (w 0xc9c1fe42fb85f6 0xc9e23283fc8607 0xff2057c0af07f9 0x9a41fe445188a2) (w 0x44e08983fc84d3 0xff212dc25b07f9 0xb9c1fe411b8236 0x45e08b83fc85cf))) (q (q (w 0xca17cc2f907f9 0x53c0ed8139000a 0x22404981770292 0x1612682530052) (w 0x22e09d81470115 0x1a4049c0c902ed 0x29c02140698312 0x572021c22b02b6)) (q (w 0x71c08b40a780c2 0x88c0dd82148193 0x7141c34117839e 0x56e10182128293) (w 0x52411481ff060d 0x3dc076800082bb 0x6c216843a81db 0x76e19283628377))))) (q (q (q (q (w 0xa049c09302b9 0xc941b2400380ca 0x5761a0835c80cb 0x4a4057817704d1) (w 0x36e06d83b8815f 0x68a094c49b0345 0x78c22741bf837e 0x1252094c1290836)) (q (w 0x1d40d941ff8602 0x3fa03ac307022a 0x3cc0b040ff80b2 0xc5417b845105a6) (w 0x88e0f984408427 0x51c187842f0001 0xa1413b4147877a 0xa4400a8246849b))) (q (q (w 0xdcc213424785ea 0xa4c1fc426986d6 0x36606c83f884ef 0xfe2149c37107f1) (w 0xa7c1fc42d386e6 0xa5614a83f8853f 0xfe217bc37707f1 0x34c1fc40d781ae)) (q (w 0xa8615083f881a7 0xfe218ac36d07f1 0x98c1fc429d853a 0xab615683f884c7) (w 0xfe2133c26707f1 0x9ac1fc42bb8576 0xae615c83f884d7 0xfe206fc0df07f1)))) (q (q (q (w 0x32c1fc40cd819a 0x31e06383f88197 0xfe2070c0e107f1 0xb1c1fc40dd81ba) (w 0xaf615e83f8858f 0xfe2160c2c107f1 0xafc1fc42c38586 0xb1616283f8857f)) (q (w 0x3e2136c2b104d9 0x70c19040f985fe 0x36e0e780da8563 0x1d2049c1c50125) (w 0xa7c1a94075839e 0xd8e133833a8643 0xb1a190c3750641 0x24c0a4436d853a))) (q (q (w 0x526070842c8127 0xa1b8c29d0495 0x3840fc4003805e 0xd8a017c1890452) (w 0x9ac16241898602 0x334070803286c7 0x5c60b8833686e7 0xdd621680e10561)) (q (w 0x9221bbc2ed05bd 0xe42124c30104ce 0x19c000438785ee 0xdd202cc1bf00b2) (w 0xbdc114406785ee 0x19e0e1818500ce 0x8ba0dfc26906a1 0x692134c2f701be)))))) (q (q (q (q (q (w 0x7241d4437581ea 0xc1a1c8c4250762 0x62c0f0417382e6 0xa7c169835283c3) (w 0x9dc13382c6853f 0x5460a8816c85a7 0x32e06e80cb0065 0x1e423880070001)) (q (w 0x4cc08881b10662 0xe9c216801b025a 0x1e03b81c7030a 0x71c08b81bb0259) (w 0x36c224807c80ef 0xc3206ec307038e 0x45400380dd0222 0x5cc03a400780ee))) (q (q (w 0x1e2003c0070562 0x1d60e381b3060e 0xa5203bc0f7000d 0x1240cb4079817a) (w 0x78c216807901b6 0x63403b80010836 0x3a40e381f707d6 0x56c2038007024e)) (q (w 0x1c077807787ae 0x407d807680f3 0x20a03bc00700f2 0xc7a03cc0df052a) (w 0xa2c1d1408382ae 0x71c005807500f2 0x10b2005c077000e 0x37c13482f706c6)))) (q (q (q (w 0x37c14a848b055e 0x1c09581c704fe 0x7da03ac07706ae 0x1de0038127038e) (w 0xf6c03b840f07dd 0x1c07480ef02b6 0xc0400580750002 0x38c0c1843c8017)) (q (w 0x203ac007038e 0x2c03a800701ee 0x6424c40078376 0xd140f381d88017) (w 0x1d60bd81fe8033 0x69203bc271062d 0x55c08740798936 0x86a05ec2df05c6))) (q (q (w 0x103a06dc15902aa 0xbdc0c440dd8942 0x3be06f82d281c7 0x8a2066c0cd02ed) (w 0x33411440438086 0xb82066c2f70456 0xa9c15f40f785de 0x43e181816681f7)) (q (w 0x3761a1842101b9 0x6b2088c03d0701 0x7a40d5411583d6 0x49e14d8454822f) (w 0xd92032c36f00c9 0xd14111412b83fa 0x1f4006807e825b 0x5c1be838c801b))))) (q (q (q (q (w 0x7cc0eb4017817a 0x2c407d407f831e 0xa140d4839e817b 0x28615580a081f7) (w 0x10408ec43d0239 0x128c13680450062 0xdbc05740318672 0x11614f83d88083)) (q (w 0xe1a016c02d02dd 0x110a057c0df0396 0x5560d381338686 0x9ca0abc2890755) (w 0x3dc20c811703d6 0x3fc0458000822f 0x56e132824a82b3 0x101203cc23500f1))) (q (q (w 0x11aa0b3c3b704c2 0xbfc244407780ee 0x4f609e830882df 0xdb208ec11d0261) (w 0xc64125413184c6 0x18e031811482e7 0x11aa08ac1390295 0x107c0e941838092)) (q (w 0x5fc08f83930282 0x506192836f0256 0xa3c24382a703b5 0x8140a083bd032f) (w 0x1ac0748065040e 0xb20d4c36f034e 0xeec092805d00f6 0x65e01a8197077e)))) (q (q (q (w 0x17403d803b0059 0x121c1df83bb024a 0x65c21f8369054e 0xdbc0958219051e) (w 0x952016c041064a 0x88401381410336 0x194103843f040a 0x6a4016849d03a6)) (q (w 0x5fc08683250256 0x47c200806b06de 0xac04d402d834e 0x10617b80ee8077) (w 0x111202ec17b0311 0x44c24d406581be 0x20c1bb407b86ea 0x67a041c327073e))) (q (q (w 0xdcc22f40ef837a 0x10941e0411385ee 0xfa2095c219039e 0x3641de4141872a) (w 0x65e23b83bc81b3 0x39a02bc0570779 0xa841de40e78232 0x58e0b1812e8233)) (q (w 0x9d4027c04f0779 0xef20cdc2990536 0x7c40cb40d381a6 0x1401d41a98752) (w 0x11d402a824b0002 0x4ec09f842b011e 0x12aa002c4a50272 0x141de8487054e)))))))) (q (q (q (q (q (q (q (w 0x161d4828f03fa 0xf14235846300ad 0xf340d483c7000a 0x141af8400800b) (w 0xee06f8472800b 0x15609c83730959 0x61a047c06b0749 0x1142015c2a30056)) (q (w 0x72c0d141398842 0xc44253413b80a6 0xae119802a827f 0xbdc24081490199) (w 0x26c1de40cd837a 0x61417b803a8137 0x51c0a2824a8077 0xef41e483e902f6))) (q (q (w 0x12c07480eb0686 0x5160ca8193067e 0x96c125802b07ed 0xef4168843105e2) (w 0x6341f4804b0322 0x12e0c083bc8057 0x27c0a9803702d9 0x2d4227821f00e6)) (q (w 0x66407480eb0096 0xf841f4830b0056 0xcf40c5818d0696 0xde2015c289028a) (w 0xc9c1d082ed0072 0x10041fb823f0106 0x7d401a8208806f 0xdc11b80dd07d2)))) (q (q (q (w 0x127c050828307c2 0x11b41de802b07f6 0x104c05f821f02a6 0x6bc12f4035851e) (w 0x91412080db0246 0xbb401c82df05c6 0x103419e80e90272 0xfdc14481950332)) (q (w 0xac1fd8035008e 0x90c0a98110806f 0x1b4037821f043a 0xfdc01b827b00be) (w 0xfec01a8289008e 0xc54200402b8056 0x5ec17d800a806b 0x6d402181b68017))) (q (q (w 0x6fc1ff4037837a 0x5ec1c4402b8056 0x12e0c280e28087 0x112a02fc0f301cd) (w 0x3cc20b406d8522 0x1ce1b5840080df 0x1002041c36f0801 0xd84200409f841a)) (q (w 0x2fe19284008143 0x100206dc3230801 0x80c20040dd8652 0x39e0fe840081c7) (w 0x1002088c2050801 0x8442004123840e 0x51610784008273 0x10020a3c2930801))))) (q (q (q (q (w 0xda42004149855a 0x61e1b284008303 0xaba0c6c3670801 0xd5c195419186ae) (w 0x22604483bc8333 0xef2026c04d0779 0x33c1de40d181a2 0x35606a83bc819f)) (q (w 0xef2014c0290779 0x9c1de4095812a 0x31606283bc804f 0xef2061c0c30779) (w 0x31c1de40d781ae 0x26604c83bc818f 0x2fa04bc0970779 0xc1424141a385ba))) (q (q (w 0xc0415e80a902ea 0x2fa0bac26705a6 0xcea0d4c31d0552 0x9dc15c83370346) (w 0x6ae06e81868347 0x3220d6c30f02e1 0x46413a40c9813e 0x27c0c341af809e)) (q (w 0x6c61438244813f 0xfd20d9c289042d 0x23404b41b5853e 0x8b418381d2811b) (w 0x46c00040978452 0x6de07181868237 0xb120ddc0e30319 0x10b4100826b0322)))) (q (q (q (w 0x64617b80df01c6 0xc0413382f70371 0x48c08880328373 0x66408e801b0223) (w 0x3dc1f2401b82ca 0x3dc1d6411d879a 0x94c21441658722 0xbdc06f8230837b)) (q (w 0x6541ec41bf82ee 0x1f4057818f0092 0x6fc0fd80ad07da 0xbdc0e78185045e) (w 0xa7c00383e501be 0x2404d407d852a 0x15c05a806c8013 0x11ec1ba40498092))) (q (q (w 0x2b624983d080db 0x6ba055c0ab053d 0x2ac1ff40098012 0x38c0a3822e8157) (w 0x65605f8186831f 0x4020d7c1e507d9 0x672080c2fd046e 0x5240c6404d809a)) (q (w 0xf3c05383d0833b 0x9ac1d5842d03f2 0xa9c16082c3052a 0xca0e5c1e308ce) (w 0x54410d41d7804e 0x77a090c1210732 0x1cc1a840898112 0xfe0a2803e80e7)))))) (q (q (q (q (q (w 0x1b2044c1390111 0x354019413983c6 0xde071803682a3 0x61c18e80f7017d) (w 0x6f419b40f78106 0x20c04941d98586 0x76e073818c8127 0x26c04580290001)) (q (w 0xa5402780088053 0x48c0bb40098232 0xfc019408b8456 0x79606a80c503bf) (w 0x30e06780c303bd 0x922067c1c504d1 0x17400e81bd02ea 0x5d60de82bc80bb))) (q (q (w 0x38c0e1845b06e5 0x8540a481ba83cf 0x70c0a381e7031e 0x5160a281aa831f) (w 0x65c1e941ab8066 0xfc0eb809a8377 0xb4c004403f8112 0x26e08c80d3006a)) (q (w 0x5c20ebc2cf07e5 0x79e06e81ad02e6 0x99c06380d70066 0x7ae08c803505a6) (w 0xb0413581490355 0x91a0d5c035058e 0x6ac0d182c304b2 0x35c0ef41a3806a)))) (q (q (q (w 0xf9c0b481a3018e 0x75c185840f024a 0x3ac08c81eb07e6 0x6ec04d83b107f6) (w 0xf5401583b2818f 0x26c063819701af 0xac0cb83c0818f 0x31c1e3809b0752)) (q (w 0x31e0d6815a8137 0xf52092c41507a9 0xdc40d5415b8282 0x27c0a280cb01b6) (w 0x56c14a812507c2 0x496152803507f6 0x61c18e82df017d 0xecc05a821d03c6))) (q (q (w 0x4941fd809b05e6 0x26e1e4803507e2 0xb92092c0bf05cd 0x734026415b85f6) (w 0x2240ef404d81ea 0x99c0ba81888113 0x2fc17d833882eb 0x15e02b81a08313)) (q (w 0xa1407d80390241 0x62c175806307ee 0xe405f815a8073 0xa5402e4039847e) (w 0x26c1fd803900bb 0xe601a83d507e2 0x5a031c4090135 0x3ee17583f7050a))))) (q (q (q (q (w 0x4940c4824f0851 0xd40bd811f01f6 0x26c1fd803500ba 0xe61d980630072) (w 0x1760d38139035d 0xf5402bc39d00ad 0xac035809b00c7 0x61a04dc3f10072)) (q (w 0x113c0f180350352 0x26c01c83fb07e2 0x26e0a083d08073 0x33a092c0e307c1) (w 0x36c1b8413982fe 0x4e609c83ce82b7 0x6da06cc0d90459 0x284063418981ba))) (q (q (w 0x56c16140a184d6 0x38413580a103b2 0x51c091811102ee 0x6b40b940a18072) (w 0xdcc15d81e6818f 0x51c0a48177045a 0xe40a380a1031a 0xfec24883d48073)) (q (w 0xf241d980a1854a 0x52601583d481c3 0x56e07083f1032e 0xfc40ad81f10071) (w 0xfa070c3ff01c2 0x1cc070403f8186 0xfe027803e8187 0x66c070c43d02c1)))) (q (q (q (w 0xa5c00e830103fe 0x7a41bd838282b7 0x48614580b30242 0x5860a780270111) (w 0xf841f480170191 0x30408f84370242 0xd2415940c98516 0x71c007840a8243)) (q (w 0x4841f08245002e 0x5ec08f83d50192 0x5b2007c2cd0516 0x10740608153014a) (w 0xa6c05d845308de 0x13400740178516 0x3e1d9811f002e 0xfc097809500b5))) (q (q (w 0xa5c00e8301029e 0x13c0bd83f707d2 0x82c0c980e9086e 0xb34185804d07aa) (w 0x16e0e38074802f 0x5c0b083dd07d6 0x10dc105819301d2 0xc2c02683d502f6)) (q (w 0x71c0ad4017859a 0xd2415983f707c2 0x5ec02683d5002e 0xa0415b4017859a) (w 0x2cc0b6803d012b 0x11bc0a9811f007b 0x29614d80bb043e 0x2941fb805b07c1))))))) (q (q (q (q (q (q (w 0xa6c105819301d2 0x54c14d803c80b7 0xf605d821f08de 0x14c21981c107c5) (w 0x16c01e83d501ea 0xecc007811f002e 0xa6401f83e8801f 0xf7200bc38f069e)) (q (w 0x56c1fb403d807e 0x82c14c803d038e 0xb2c22c8193081e 0xf54178817b002e) (w 0x96404a4017809a 0x5ec0af830b066a 0x5c05d829b017e 0x3c1d982eb05d2))) (q (q (w 0xfc4061803907f6 0x7c4031400f87fe 0xe4015806b0186 0x113a00bc3f1001e) (w 0xf601583d900ba 0xf41f281370251 0x5c1ec80f500ae 0xfc4007806b0056)) (q (w 0x3e03980c3023e 0x5e1d6802b079d 0x8b40c680a902a1 0xf604180e7028a) (w 0x3a01fc0d50221 0xfc118404d8716 0x1094211403f8452 0xdc1f040538432)))) (q (q (q (w 0x444013808c80b7 0x17600780e70246 0x18e11681e308f1 0x22a026c04d07fd) (w 0xea2039c03f01a2 0x20c039803f02f2 0x2260be80888117 0xecc00781cf0791)) (q (w 0x39c0f28226811b 0x3c046808a812b 0x29606e83328117 0x20c034846307d1) (w 0x13401c800f0153 0x22e045808d0766 0x20c116804f00b9 0x17600780d102fe))) (q (q (w 0xfa4046c0e701ed 0x71402e83e108c6 0x22c01c804d001e 0x20c039405d8766) (w 0x20c0bf803e80e7 0xebc0448094807f 0x123c075840f00e6 0x2a401f407381d6)) (q (w 0x22c02e80730756 0x134007803907f6 0x3540c4803280bb 0x5fc039c22d018a) (w 0xfa2044c0e30106 0x5fc041822d01ce 0x20c06383368117 0x31401980dd02fe))))) (q (q (q (q (w 0xa9c15a825901aa 0x88401980dd0302 0x22c05880c501aa 0x3c147808308fe) (w 0xfc01c804d00ba 0x11a401c408b801e 0x22e02e808b009a 0xf3c01e815507a1)) (q (w 0xfc0bf83c10386 0x74c0928072807b 0xfc01e811f005a 0x3c035808302fe) (w 0xe4026808b00ba 0xf4415381da807b 0x55c21b8073890e 0xa6c045805d00d6))) (q (q (w 0x20c0268039007a 0x1760cb803d801e 0x61c114831d02c9 0x20c0bf8195006e) (w 0x10dc1d780e70432 0xe402e829b086a 0xde007803d009a 0x160cf81c90009)) (q (w 0xf402683470072 0x3e01b806b001e 0xb5c01180870121 0x27412e839706fe) (w 0x10dc146801100e2 0xa3c09380b70536 0xdc007805d0306 0x3e01c804d007a)))) (q (q (q (w 0xf92008c41507c9 0xc2c11e40238716 0xe6189804a806f 0xddc22b835904f9) (w 0x1014047818b00c2 0xf641db83e5001e 0x154087403d853e 0x78c08383ed0226)) (q (w 0xf422b847d014e 0x19c1f2818b0072 0xbdc0bf800f076e 0x1f414f825707b2) (w 0x3c05581b5079a 0xa7c0f04039853e 0x19c1f0403d801e 0x23c10b403d807a))) (q (q (w 0xeac0338257079e 0xd6a01ec03d04ae 0x9dc0dc8175063a 0x3c01c8341007a) (w 0x72a01ec2f702f6 0xbdc1a0834d0532 0x37c0e7817b045e 0x12e00780af05ee)) (q (w 0x12c0ea81dd001d 0xbdc0e78069000e 0xf42003c039007a 0xfc201ec3d308ba) (w 0xecc1ce83d50056 0x29c1f3404b800e 0x12a4227404d87be 0xf7a026c04d00ab)))))) (q (q (q (q (q (w 0x202ec08f042e 0x13407f8447006e 0x17401583d500ae 0x5ec025800f0766) (w 0x9e201bc0070072 0xf61e8803d017a 0xc7419a830b0599 0xbac00b81ed02ba)) (q (w 0x872026c00f07f6 0x65c05a81590952 0x5a026c00f009a 0x65a00bc3b30366) (w 0x13400b807b00aa 0x99c180804b07e2 0x1c0bd83b3006e 0xfea003c039001e))) (q (q (w 0x5e0d3806b01f6 0x5c17d800b0235 0x2e00381c7047e 0x7403a80e10491) (w 0x5ec0e3800b0602 0x22005c007052a 0xe141f0400981a6 0xe4204800f07aa)) (q (w 0x1e1e4800b000e 0xf62005c19104d1 0x12441fd40178642 0x5641d7401d800e) (w 0xbc053809a806f 0x74c1e7817f05ee 0xfec007801d023e 0x564128402f800e)))) (q (q (q (w 0xda017c02f001e 0x1e4078800f025a 0xbc00e83ab075a 0xbc06683d4805f) (w 0x10d400b401d803a 0x5c00883fa802f 0x4614f8007003a 0x440e28003037d)) (q (w 0x37c14a8007023e 0x7140054003803a 0xcdc17c831d023a 0x10413381bd0496) (w 0x5fc17b81310006 0xa54003811f053e 0x117a001c01d01be 0x10d406f800f0396))) (q (q (w 0x105424b82f7003a 0xc00383fb07c2 0x64409c4003801e 0xfec0d384450282) (w 0xa5421a80df000e 0x117a001c003003a 0x2ac0da400b83f2 0xfc2008c003001e)) (q (w 0x8f41f440178006 0x111c10f830b02d2 0x1e400b8109016a 0xecc1fd849107aa) (w 0x2840038011001e 0x35c00b4011800e 0xf200ec011032e 0x99c04280ad0032))))) (q (q (q (q (w 0x47c00480990052 0x1c00783fb002e 0xa9402780d3052a 0xc0088119003a) (w 0x1e18e81708007 0xe007835f0005 0xa004c47f07d1 0x11c001400f8592)) (q (w 0x5e10980028023 0xa00cc4110005 0xb6c001401d85fe 0xbe16a80028053) (w 0x100a01bc23b0005 0xd54001400f801e 0xf613780028073 0xa020c1030005))) (q (q (w 0x3e4001404782d6 0x13607e80028097 0xa021c0430005 0x534001404f8102) (w 0x15e079800280ab 0xa02ec06f0005 0x17c00140618472 0x19e0b7800280bf)) (q (w 0xa035c4af0005 0x404001406f827e 0x1c602b80008007 0xfdc04782f50209) (w 0x94010800c80eb 0x294019400d808e 0x89408a402182ee 0x7c097402586e6)))) (q (q (q (w 0xdc0a5802701ca 0xc4c02580ed029e 0xce00b81850022 0x3b40174079803a) (w 0x96403583c0805f 0xf2c007803280d7 0xed41f18469005a 0x3e00883d7080a)) (q (w 0xce01f807903a5 0xc4c035403f86be 0xf3c0938083005a 0xba016c3d90756) (w 0xea2017c313003a 0xeba035c3cd08d2 0xedc1d68463011a 0xb4017806b090a))) (q (q (w 0xe6c1af800f007e 0xd7c044800f8022 0x20c2318072805b 0x9b201fc3d90756) (w 0x3b4021801900c2 0xc4c00881c3003a 0x101423483b48033 0x1ac24283b280c3)) (q (w 0xfc03080830032 0xb41af839b001e 0x36c00d400f8022 0x740c2822f0062) (w 0x5c0418011039e 0x53c02080708033 0x8b40918111004e 0x344041831302fe))))))))) (q (q (q (q (q (w 0x23409580688037 0xc1a013c083079e 0x61400c803101ba 0x20c00881cf003a) (w 0x9c1e84019802e 0x9e00d83d908c6 0x240738115012d 0xa6c105819301d2)) (q (w 0xc4c0bf83ff06be 0x9c00d80830032 0x3c049835f001e 0x662007c38b06be) (w 0xdc033801f02c6 0xccc1358019802e 0x74025804301da 0xc4c00782f70022))) (q (q (w 0xf2200dc3c902fe 0x6e007801b0076 0x1a00fc0750765 0x804216835d04d6) (w 0x1e18982f703c6 0x9e008801f0035 0x78c135844d02b9 0x5fc17b845f0016)) (q (w 0xc2c06f80090017 0x9c00783d5088e 0xb603180168013 0x33c1f68345000d) (w 0x37c01683e500ca 0x1140bf82f70642 0x3c00d80270012 0x63c10b83ce800f)))) (q (q (q (w 0x1c0ab83ab0782 0x6740104009801e 0x74021826b0222 0xf0a00dc313028e) (w 0xea400480330872 0x8600780070036 0x50c1e281450225 0xea401080e301b2)) (q (w 0x1c0a3817f0036 0x7a004c009001e 0x2004c0090022 0x92c06d806f027a) (w 0x51c18982950262 0x3c004800701be 0x1a004c197000f 0x14c003400f833e))) (q (q (w 0x2623080088043 0x1c11a80250015 0x1fc1e2400b8626 0x7240a581350016) (w 0x8d4007831302fe 0xa2005c009000e 0xc2c02683330032 0x72400e81850696)) (q (w 0x4400583c301ea 0x2417b8341000e 0x26008801f0042 0xc2c09d804f03dd) (w 0x2400383410696 0x441c581668013 0x2401180090017 0x3e21a80068013))))) (q (q (q (q (w 0x1400340098012 0x85c1d44005868e 0x4400283a50036 0x1600b810d0012) (w 0x24003808300b5 0x8c0058005800a 0x1c077800f000a 0xf5c01583f2800b)) (q (w 0x141f84007800a 0xbb416c83c68013 0x1400b8011000e 0x1e1d9802f0292) (w 0x5c00a82ed0361 0xecc00883f30017 0x3e002802f078e 0xfa200ac197000d))) (q (q (w 0x8d402c806d0266 0x54003844f03c6 0x1240d24015801e 0x3c00a83f70792) (w 0x3e0038003046a 0x8d402c826107c9 0x1dc001800f080a 0x2c1e64015800e)) (q (w 0x1dc0078405002a 0xe1d980070006 0xfda003c02f0791 0x28c139400b8022) (w 0xb8c13d824d0216 0xbbc009849f05be 0xa0400b80070016 0x3e02b80548017)))) (q (q (q (w 0xc00582950019 0xb1a002c00503a2 0x4f4065832d065e 0x2c14a805f00ba) (w 0xe40028003061e 0xa5402382750002 0x2c0088007023e 0x27c1e740058006)) (q (w 0xc6c105811707a2 0x125c01a80db0172 0x1c00480450496 0x2c14e81190532) (w 0x3a401e4007802e 0x1c0de8299091a 0x2c14f800507fe 0x1440078000800b))) (w 0xc1528003000a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2470950 : (runProg 5 (evenMask 217) (s2470950,get4 s2470950 0) p2470950).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  intro h3 h22 h28 h30 h33 h56 h58 h59 h60 h64 h73 h94 h105 h107 h109 h120 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u17 := (R u33 (R u1 Z17 1) 33)
  have u7 := Z300
  have u71 := Z301
  have u97 := (R u33 Z1659 33)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u37 (R u33 Z1874 33) 37)
  have u45 := (R u37 (R u33 Z1882 33) 37)
  have u53 := (R u37 (R u33 Z1883 33) 37)
  have u41 := (R u105 Z2064 105)
  have u106 := (R (R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107) u109 109)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u33 Z3913 33)
  have u86 := (R u33 (R Z4003 u22 22) 33)
  have u39 := (R u33 Z4081 33)
  have u103 := (R u33 Z4082 33)
  have u43 := (R (R u33 Z4087 33) u107 107)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u49 := (R u37 (R u33 (R u1 Z1678 1) 33) 37)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2470950 := ⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),Z1585,(R u33 Z4101 33),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97)⟩,⟨Z597,(R u60 (R u43 Z2229 43) 60),Z597,Z597⟩,⟨(R u86 Z908 86),(R u120 Z2692 120),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u120 (R u86 Z1224 86) 120),Z3382,(R u120 (R u86 Z1224 86) 120),(R u120 (R u86 Z1224 86) 120)⟩⟩,⟨⟨(R Z190 u67 67),Z1638,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u7 Z722 7),(R u106 Z2368 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z971,(R u120 Z2833 120),Z971,Z971⟩,⟨(R (R (R Z1337 u89 89) u94 94) u122 122),Z3825,(R (R (R Z1337 u89 89) u94 94) u122 122),(R (R (R Z1337 u89 89) u94 94) u122 122)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z1839 u34 34) u35 35) u164 164),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z778,Z2484,Z778,Z778⟩,⟨(R Z1075 u69 69),(R u57 Z3106 57),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1423,Z3981,Z1423,Z1423⟩⟩,⟨⟨(R u43 Z503 43),(R u120 Z2049 120),(R u43 Z503 43),(R u43 Z503 43)⟩,⟨Z804,(R (R (R Z2616 u49 49) u59 59) u179 179),Z804,Z804⟩,⟨(R u71 Z1172 71),Z3257,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),(R u33 Z4036 33),(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1590,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z628,(R u60 (R u43 Z2233 43) 60),Z628,Z628⟩,⟨Z922,(R (R Z2748 u113 113) u125 125),Z922,Z922⟩,⟨(R u120 Z1228 120),Z3390,(R u120 Z1228 120),(R u120 Z1228 120)⟩⟩,⟨⟨(R u86 Z290 86),(R Z1654 u94 94),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u71 Z740 71),(R u43 Z2388 43),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1004,(R u120 Z2841 120),Z1004,Z1004⟩,⟨Z1358,Z3940,Z1358,Z1358⟩⟩,⟨⟨Z440,Z1870,Z440,Z440⟩,⟨Z790,Z2541,Z790,Z790⟩,⟨(R (R u86 Z1123 86) u94 94),Z3166,(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,⟨Z1431,(R u33 Z3985 33),Z1431,Z1431⟩⟩,⟨⟨(R (R (R Z545 u67 67) u73 73) u107 107),(R u120 Z2056 120),(R (R (R Z545 u67 67) u73 73) u107 107),(R (R (R Z545 u67 67) u73 73) u107 107)⟩,⟨Z864,Z2647,Z864,Z864⟩,⟨Z1182,(R Z3262 u123 123),Z1182,Z1182⟩,⟨Z1558,(R u33 Z4051 33),Z1558,Z1558⟩⟩⟩,⟨⟨⟨Z158,Z1595,Z158,Z158⟩,⟨(R Z674 u142 142),(R u60 Z2243 60),(R Z674 u142 142),(R Z674 u142 142)⟩,⟨Z945,(R u86 Z2786 86),Z945,Z945⟩,⟨Z1296,Z3550,Z1296,Z1296⟩⟩,⟨⟨(R u71 Z321 71),(R Z1658 u94 94),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z758,Z2435,Z758,Z758⟩,⟨Z1021,(R u120 Z2902 120),Z1021,Z1021⟩,⟨Z1384,Z3945,Z1384,Z1384⟩⟩,⟨⟨(R u106 Z481 106),(R u101 Z1938 101),(R u106 Z481 106),(R u106 Z481 106)⟩,⟨Z796,(R (R (R (R Z2565 u34 34) u49 49) u58 58) u178 178),Z796,Z796⟩,⟨(R u7 Z1135 7),(R (R (R Z3206 u94 94) u122 122) u125 125),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1442 u124 124),Z4018,(R Z1442 u124 124),(R Z1442 u124 124)⟩⟩,⟨⟨(R (R Z569 u28 28) u140 140),(R u106 (R u105 Z2150 105) 106),(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,⟨(R u86 Z895 86),(R u60 Z2661 60),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u120 (R u86 Z1212 86) 120),Z3300,(R u120 (R u86 Z1212 86) 120),(R u120 (R u86 Z1212 86) 120)⟩,⟨Z1565,(R u33 Z4065 33),Z1565,Z1565⟩⟩⟩,⟨⟨⟨Z181,Z1606,Z181,Z181⟩,⟨(R Z701 u94 94),Z2329,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z954,(R u120 (R u86 Z2795 86) 120),Z954,Z954⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z3694,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R u7 Z341 7),(R u106 Z1755 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z772,Z2466,Z772,Z772⟩,⟨(R u86 Z1051 86),(R u120 Z2910 120),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R (R Z1391 u89 89) u123 123),Z3960,(R (R Z1391 u89 89) u123 123),(R (R Z1391 u89 89) u123 123)⟩⟩,⟨⟨(R u106 Z486 106),Z2011,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨Z800,(R (R Z2592 u113 113) u122 122),Z800,Z800⟩,⟨(R u7 Z1149 7),Z3231,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z1470 u30 30) u157 157),Z4032,(R (R Z1470 u30 30) u157 157),(R (R Z1470 u30 30) u157 157)⟩⟩,⟨⟨Z593,(R (R (R u43 (R Z2193 u41 41) 43) u59 59) u171 171),Z593,Z593⟩,⟨(R u86 Z903 86),(R u120 Z2679 120),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u86 Z1219 86),Z3328,(R u86 Z1219 86),(R u86 Z1219 86)⟩,⟨Z1581,(R u33 Z4089 33),Z1581,Z1581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z1586,Z4108,(R u65 Z63 65)⟩,⟨Z598,(R u43 Z2230 43),Z598,Z598⟩,⟨(R u86 Z909 86),(R Z2697 u124 124),(R u86 Z909 86),(R u86 Z909 86)⟩,⟨Z1225,Z3385,Z1225,Z1225⟩⟩,⟨⟨(R (R (R (R Z270 u2 2) u5 5) u22 22) u38 38),Z1641,(R (R (R (R Z270 u2 2) u5 5) u22 22) u38 38),(R (R (R (R Z270 u2 2) u5 5) u22 22) u38 38)⟩,⟨(R u7 Z723 7),(R u106 Z2373 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z973,(R u120 Z2834 120),Z973,Z973⟩,⟨(R (R Z1338 u89 89) u122 122),Z3854,(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z1840 u34 34) u35 35) u164 164),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z785,Z2485,Z785,Z785⟩,⟨(R u86 Z1103 86),(R u57 Z3112 57),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1425,Z3982,Z1425,Z1425⟩⟩,⟨⟨(R u43 Z512 43),(R u120 Z2051 120),(R u43 Z512 43),(R u43 Z512 43)⟩,⟨(R u65 Z840 65),(R (R (R (R Z2618 u35 35) u49 49) u59 59) u179 179),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z1174 71),(R (R Z3258 u123 123) u125 125),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1553,Z4038,Z1553,Z1553⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1591,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z647 u69 69) u73 73) u109 109),(R u60 Z2240 60),(R (R (R Z647 u69 69) u73 73) u109 109),(R (R (R Z647 u69 69) u73 73) u109 109)⟩,⟨Z924,Z2753,Z924,Z924⟩,⟨(R u57 Z1239 57),Z3443,(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩,⟨⟨(R u86 Z293 86),(R Z1655 u94 94),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R u71 Z745 71),(R u43 Z2389 43),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1009,(R Z2858 u103 103),Z1009,Z1009⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z3942,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z452,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u109 109),Z452,Z452⟩,⟨Z791,Z2554,Z791,Z791⟩,⟨(R (R u86 Z1124 86) u94 94),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨Z1432,Z3987,Z1432,Z1432⟩⟩,⟨⟨Z546,(R u120 Z2057 120),Z546,Z546⟩,⟨Z879,(R u60 Z2649 60),Z879,Z879⟩,⟨Z1199,(R u120 Z3292 120),Z1199,Z1199⟩,⟨Z1559,Z4053,Z1559,Z1559⟩⟩⟩,⟨⟨⟨Z160,Z1597,Z160,Z160⟩,⟨Z682,(R u106 Z2260 106),Z682,Z682⟩,⟨Z947,(R u120 Z2791 120),Z947,Z947⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z3610,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u106 Z1749 106),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z768,(R (R Z2458 u64 64) u176 176),Z768,Z768⟩,⟨Z1022,(R u120 Z2907 120),Z1022,Z1022⟩,⟨(R Z1388 u89 89),(R u33 Z3946 33),(R Z1388 u89 89),(R Z1388 u89 89)⟩⟩,⟨⟨(R u106 Z482 106),(R u101 Z1939 101),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z797,(R (R Z2588 u113 113) u122 122),Z797,Z797⟩,⟨(R u7 Z1137 7),(R (R (R Z3207 u94 94) u122 122) u125 125),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1444 u124 124),Z4019,(R Z1444 u124 124),(R Z1444 u124 124)⟩⟩,⟨⟨(R (R Z572 u28 28) u140 140),(R u106 (R u105 Z2152 105) 106),(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,⟨(R u86 Z897 86),(R u60 Z2662 60),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1213,(R u120 Z3304 120),Z1213,Z1213⟩,⟨Z1566,Z4067,Z1566,Z1566⟩⟩⟩,⟨⟨⟨Z184,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z184,Z184⟩,⟨(R Z704 u94 94),Z2345,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z958,(R u86 Z2798 86),Z958,Z958⟩,⟨Z1328,Z3756,Z1328,Z1328⟩⟩,⟨⟨(R u7 Z342 7),(R u106 Z1758 106),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z774,Z2470,Z774,Z774⟩,⟨(R u86 Z1054 86),(R u120 Z2911 120),(R u86 Z1054 86),(R u86 Z1054 86)⟩,⟨(R Z1392 u123 123),Z3964,(R Z1392 u123 123),(R Z1392 u123 123)⟩⟩,⟨⟨Z493,Z2029,Z493,Z493⟩,⟨Z801,(R Z2593 u122 122),Z801,Z801⟩,⟨(R u71 Z1161 71),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1487,Z4033,Z1487,Z1487⟩⟩,⟨⟨Z594,(R (R (R u43 (R (R Z2194 u35 35) u41 41) 43) u59 59) u171 171),Z594,Z594⟩,⟨Z904,(R u120 Z2680 120),Z904,Z904⟩,⟨(R u120 (R u86 Z1221 86) 120),Z3353,(R u120 (R u86 Z1221 86) 120),(R u120 (R u86 Z1221 86) 120)⟩,⟨Z1582,(R u33 Z4091 33),Z1582,Z1582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z1588,Z4112,(R u65 Z64 65)⟩,⟨Z599,(R u60 (R u43 Z2231 43) 60),Z599,Z599⟩,⟨Z910,(R u101 Z2729 101),Z910,Z910⟩,⟨(R u120 Z1226 120),Z3386,(R u120 Z1226 120),(R u120 Z1226 120)⟩⟩,⟨⟨(R u86 Z285 86),Z1649,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u7 Z725 7),(R u106 Z2374 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z996 u28 28) u148 148),(R u120 Z2837 120),(R (R Z996 u28 28) u148 148),(R (R Z996 u28 28) u148 148)⟩,⟨(R (R (R Z1339 u89 89) u94 94) u122 122),Z3866,(R (R (R Z1339 u89 89) u94 94) u122 122),(R (R (R Z1339 u89 89) u94 94) u122 122)⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z1842 u34 34) u35 35) u164 164),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z787,Z2486,Z787,Z787⟩,⟨(R u86 Z1109 86),(R u57 Z3118 57),(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨Z1426,Z3983,Z1426,Z1426⟩⟩,⟨⟨Z525,(R u120 Z2053 120),Z525,Z525⟩,⟨(R u65 Z849 65),(R (R Z2641 u113 113) u123 123),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z1175 71),(R (R Z3259 u123 123) u125 125),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1554,Z4048,Z1554,Z1554⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1592,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z651 u69 69) u73 73) u109 109),Z2241,(R (R (R Z651 u69 69) u73 73) u109 109),(R (R (R Z651 u69 69) u73 73) u109 109)⟩,⟨Z926,(R u120 Z2780 120),Z926,Z926⟩,⟨(R u57 Z1242 57),Z3505,(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R Z1656 u94 94),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u71 Z748 71),Z2418,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1017,(R u120 Z2890 120),Z1017,Z1017⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z3943,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z478,(R u101 Z1933 101),Z478,Z478⟩,⟨Z794,(R (R (R (R Z2562 u34 34) u49 49) u58 58) u178 178),Z794,Z794⟩,⟨(R (R u86 Z1126 86) u94 94),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨Z1434,Z3997,Z1434,Z1434⟩⟩,⟨⟨Z547,(R Z2059 u103 103),Z547,Z547⟩,⟨(R u86 Z891 86),(R u60 Z2655 60),(R u86 Z891 86),(R u86 Z891 86)⟩,⟨(R (R Z1205 u22 22) u56 56),(R u120 Z3298 120),(R (R Z1205 u22 22) u56 56),(R (R Z1205 u22 22) u56 56)⟩,⟨Z1560,Z4063,Z1560,Z1560⟩⟩⟩,⟨⟨⟨Z161,Z1598,Z161,Z161⟩,⟨Z693,(R u106 Z2262 106),Z693,Z693⟩,⟨Z948,(R u120 (R u86 Z2792 86) 120),Z948,Z948⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z3689,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨Z334,Z1750,Z334,Z334⟩,⟨Z770,(R (R Z2460 u64 64) u176 176),Z770,Z770⟩,⟨Z1023,(R u120 Z2908 120),Z1023,Z1023⟩,⟨(R (R Z1389 u89 89) u123 123),Z3948,(R (R Z1389 u89 89) u123 123),(R (R Z1389 u89 89) u123 123)⟩⟩,⟨⟨Z483,(R u101 Z1940 101),Z483,Z483⟩,⟨Z798,(R (R Z2589 u113 113) u122 122),Z798,Z798⟩,⟨(R u7 Z1139 7),(R (R (R Z3209 u94 94) u122 122) u125 125),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1445 u124 124),(R u33 Z4020 33),(R Z1445 u124 124),(R Z1445 u124 124)⟩⟩,⟨⟨Z577,(R (R u106 Z2169 106) u122 122),Z577,Z577⟩,⟨(R u86 Z901 86),(R u60 Z2667 60),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u120 Z1215 120),(R u120 Z3305 120),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z1579,Z4077,Z1579,Z1579⟩⟩⟩,⟨⟨⟨Z187,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z187,Z187⟩,⟨(R u7 Z710 7),(R u106 Z2366 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z969 u67 67),Z2806,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R (R Z1335 u89 89) u94 94),Z3823,(R (R Z1335 u89 89) u94 94),(R (R Z1335 u89 89) u94 94)⟩⟩,⟨⟨(R u7 Z344 7),(R Z1761 u97 97),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z776,Z2482,Z776,Z776⟩,⟨(R u86 Z1056 86),(R u57 Z2925 57),(R u86 Z1056 86),(R u86 Z1056 86)⟩,⟨Z1421,(R u33 Z3966 33),Z1421,Z1421⟩⟩,⟨⟨Z499,(R (R (R Z2034 u38 38) u39 39) u56 56),Z499,Z499⟩,⟨Z802,Z2594,Z802,Z802⟩,⟨(R u71 Z1167 71),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z4034,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩⟩,⟨⟨Z595,(R (R (R u43 (R Z2195 u35 35) 43) u59 59) u171 171),Z595,Z595⟩,⟨Z905,(R u120 Z2685 120),Z905,Z905⟩,⟨(R u86 Z1222 86),Z3357,(R u86 Z1222 86),(R u86 Z1222 86)⟩,⟨Z1583,(R u33 Z4093 33),Z1583,Z1583⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z1589,Z4113,(R u65 Z66 65)⟩,⟨(R (R (R Z625 u5 5) u9 9) u45 45),(R u43 Z2232 43),(R (R (R Z625 u5 5) u9 9) u45 45),(R (R (R Z625 u5 5) u9 9) u45 45)⟩,⟨Z917,(R u101 Z2736 101),Z917,Z917⟩,⟨(R u120 Z1227 120),Z3388,(R u120 Z1227 120),(R u120 Z1227 120)⟩⟩,⟨⟨(R u86 Z287 86),(R Z1653 u94 94),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u71 Z736 71),Z2382,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1000,(R u120 Z2839 120),Z1000,Z1000⟩,⟨Z1341,Z3868,Z1341,Z1341⟩⟩,⟨⟨Z386,(R (R Z1843 u35 35) u164 164),Z386,Z386⟩,⟨Z788,Z2487,Z788,Z788⟩,⟨(R u86 Z1121 86),Z3158,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z1428,Z3984,Z1428,Z1428⟩⟩,⟨⟨(R (R (R Z541 u67 67) u73 73) u107 107),(R u120 Z2054 120),(R (R (R Z541 u67 67) u73 73) u107 107),(R (R (R Z541 u67 67) u73 73) u107 107)⟩,⟨(R (R Z859 u89 89) u113 113),(R (R Z2644 u113 113) u123 123),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨Z1177,(R (R Z3260 u123 123) u125 125),Z1177,Z1177⟩,⟨Z1557,Z4050,Z1557,Z1557⟩⟩⟩,⟨⟨⟨Z141,Z1594,Z141,Z141⟩,⟨Z652,(R u60 Z2242 60),Z652,Z652⟩,⟨(R (R Z938 u3 3) u17 17),(R u120 (R u86 Z2783 86) 120),(R (R Z938 u3 3) u17 17),(R (R Z938 u3 3) u17 17)⟩,⟨(R u57 Z1248 57),Z3545,(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩,⟨⟨(R u71 Z320 71),Z1657,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z751 71),(R (R (R Z2434 u103 103) u107 107) u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1019,(R u120 Z2891 120),Z1019,Z1019⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),Z3944,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u106 Z479 106),(R u101 Z1934 101),(R u106 Z479 106),(R u106 Z479 106)⟩,⟨Z795,(R (R (R Z2563 u49 49) u58 58) u178 178),Z795,Z795⟩,⟨(R (R u86 Z1128 86) u94 94),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨Z1437,Z4017,Z1437,Z1437⟩⟩,⟨⟨Z548,(R u106 (R u105 Z2148 105) 106),Z548,Z548⟩,⟨Z892,(R u60 Z2656 60),Z892,Z892⟩,⟨(R (R Z1206 u22 22) u56 56),(R u120 Z3299 120),(R (R Z1206 u22 22) u56 56),(R (R Z1206 u22 22) u56 56)⟩,⟨Z1564,Z4064,Z1564,Z1564⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z1604,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R Z699 u94 94),(R u106 Z2264 106),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z952,(R u120 (R u86 Z2794 86) 120),Z952,Z952⟩,⟨(R (R (R Z1313 u30 30) u58 58) u154 154),Z3690,(R (R (R Z1313 u30 30) u58 58) u154 154),(R (R (R Z1313 u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R u7 Z340 7),(R u106 Z1752 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z771,(R (R Z2461 u64 64) u176 176),Z771,Z771⟩,⟨(R u86 Z1050 86),(R u120 Z2909 120),(R u86 Z1050 86),(R u86 Z1050 86)⟩,⟨(R (R Z1390 u89 89) u123 123),Z3958,(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩⟩,⟨⟨(R u106 Z485 106),Z1957,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨Z799,(R (R Z2591 u113 113) u122 122),Z799,Z799⟩,⟨(R u7 Z1148 7),Z3211,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z1469 u30 30) u157 157),Z4022,(R (R Z1469 u30 30) u157 157),(R (R Z1469 u30 30) u157 157)⟩⟩,⟨⟨Z579,(R (R (R u43 (R (R Z2191 u35 35) u41 41) 43) u59 59) u171 171),Z579,Z579⟩,⟨(R u86 Z902 86),(R u120 Z2674 120),(R u86 Z902 86),(R u86 Z902 86)⟩,⟨(R u120 Z1217 120),(R u120 Z3310 120),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z1580,(R u33 Z4079 33),Z1580,Z1580⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u7 Z713 7),(R u106 Z2367 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z970,(R (R (R Z2830 u39 39) u53 53) u56 56),Z970,Z970⟩,⟨(R (R (R Z1336 u89 89) u94 94) u122 122),Z3824,(R (R (R Z1336 u89 89) u94 94) u122 122),(R (R (R Z1336 u89 89) u94 94) u122 122)⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R (R Z1813 u67 67) u97 97) u103 103) u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z777,Z2483,Z777,Z777⟩,⟨(R u86 Z1058 86),(R (R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u59 59) u185 185),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z1422,Z3968,Z1422,Z1422⟩⟩,⟨⟨(R u43 Z500 43),(R (R (R Z2035 u38 38) u39 39) u56 56),(R u43 Z500 43),(R u43 Z500 43)⟩,⟨Z803,(R (R (R (R Z2615 u35 35) u49 49) u59 59) u179 179),Z803,Z803⟩,⟨(R u71 Z1169 71),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z4035,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩⟩,⟨⟨Z596,(R u43 Z2228 43),Z596,Z596⟩,⟨(R u86 Z907 86),(R u120 Z2686 120),(R u86 Z907 86),(R u86 Z907 86)⟩,⟨(R u120 (R u86 Z1223 86) 120),Z3373,(R u120 (R u86 Z1223 86) 120),(R u120 (R u86 Z1223 86) 120)⟩,⟨Z1584,(R u33 Z4099 33),Z1584,Z1584⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2470950 ok2470950)
