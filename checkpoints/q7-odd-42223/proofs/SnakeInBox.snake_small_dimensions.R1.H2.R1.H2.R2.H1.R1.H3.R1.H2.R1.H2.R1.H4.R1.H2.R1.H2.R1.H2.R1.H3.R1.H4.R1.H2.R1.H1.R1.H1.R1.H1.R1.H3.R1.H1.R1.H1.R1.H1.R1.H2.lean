import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s2480832 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 125356808634426) (lf 155653) (lf 155653)) (lf 99517413499043) (lf 125907571875973) (lf 7047258185)) (node (lf 1140957193) (lf 1053937981860438178) (lf 14027399313) (lf 1007715)) (node (lf 18143619768341) (lf 106114751733905) (lf 8255152219) (lf 3350935)) (node (lf 6375596055) (lf 11658617006051033448476) (lf 1843297) (lf 3342675))) (node (node (node (lf 13221798021) (lf 123159530176596) (lf 13221798021) (lf 13221798021)) (lf 2751782947) (lf 44535120453641) (lf 7181459499)) (node (lf 1812127763) (lf 130303739125925) (lf 1744981) (lf 1859795)) (node (lf 972865490711134344) (lf 3557179412) (lf 9224371956933029675162) (lf 3277077)) (node (lf 53330676293663) (lf 69823350956091) (lf 123709890896033) (lf 3162479))) (node (node (lf 110511187370117) (lf 57177826205734) (lf 181426532859980) (lf 15906726061)) (node (lf 46732801155093) (lf 7449468967) (lf 1098999269854716100) (lf 17114816699)) (node (lf 981871590655615122) (lf 12282282134) (lf 123709890863261) (lf 3178801)) (node (lf 106113677910169) (lf 35738356260913) (lf 7181459491) (lf 98966515908636))) (node (node (lf 95118293082253) (lf 32438747504683) (lf 14832771277) (lf 139654017663150)) (node (lf 47832447049751) (lf 35737416605713) (lf 119311441764505) (lf 1153061709118554334)) (node (lf 121506572230797) (lf 137451571470490) (lf 69825364418591) (lf 3227975)) (node (lf 8265006124671624773776) (lf 1153027620096835744) (lf 9003074083391570215076) (lf 117659287601196)))) (node (node (node (node (lf 1335443) (lf 116561118134336) (lf 1335443) (lf 1335443)) (lf 95119098552453) (lf 125908377182341) (lf 15638241481)) (node (lf 3288604689) (lf 59926672416811) (lf 5839167571) (lf 811059)) (node (lf 144128933447761928) (lf 3691421747) (lf 6376087579) (lf 3326217)) (node (lf 10805829783) (lf 103916399665325) (lf 436900847076114464) (lf 3277149))) (node (node (node (lf 40133852209157) (lf 123159664394326) (lf 40133852209157) (lf 40133852209157)) (lf 3691307043) (lf 468418346611163144) (lf 16040943843)) (node (lf 115459056910483) (lf 8707709976289488486564) (lf 51132995510293) (lf 16443416757)) (node (lf 32437539397651) (lf 16376103093) (lf 51133398294557) (lf 3277079)) (node (lf 35736342732817) (lf 69823350956079) (lf 9445746397716005191888) (lf 3309935))) (node (node (lf 110512261177481) (lf 97318121824421) (lf 15705260236) (lf 15906480301)) (node (lf 46732801122309) (lf 11879702695) (lf 51682885648454) (lf 2089087)) (node (lf 18143888236557) (lf 135252212498582) (lf 1008927827197264028) (lf 3326257)) (node (lf 106113677893785) (lf 292768064666468384) (lf 128658163130530) (lf 117658213859356))) (node (node (lf 112710479093893) (lf 10994736874783114616866) (lf 15906611405) (lf 16040927441)) (node (lf 87421443301523) (lf 97318524526761) (lf 123709622493385) (lf 17249067201)) (node (lf 990879889489084556) (lf 35738222026805) (lf 123710025195735) (lf 3195211)) (node (lf 2886000675) (lf 55531042054213) (lf 7449665575) (lf 109963242962996)))) (node (node (node (node (lf 1409359877) (lf 1572928) (lf 1409359877) (lf 1409359877)) (lf 125905424130181) (lf 1630279) (lf 128108407095464)) (node (lf 10805715081) (lf 270242368941539340) (lf 5839151123) (lf 2056437)) (node (lf 17593863929864) (lf 3959873587) (lf 14832853203) (lf 3162383)) (node (lf 14966579351) (lf 106115557138589) (lf 123710025212113) (lf 3277151))) (node (node (node (lf 40134926016521) (lf 1867876) (lf 40134926016521) (lf 40134926016521)) (lf 100616656707747) (lf 8560262142083443769540) (lf 16846250155)) (node (lf 29139004465171) (lf 8707709976289488437388) (lf 414377900465750036) (lf 2056315)) (node (lf 87421711769747) (lf 34638307680279) (lf 51132995575837) (lf 3178785)) (node (lf 53328528744465) (lf 69823216705591) (lf 9445746397715736690848) (lf 92369177608216))) (node (node (lf 900812294115631236) (lf 97318121808009) (lf 7315529805) (lf 8523735147)) (node (lf 1237015) (lf 16040452263) (lf 9076798002144061571270) (lf 69827176546398)) (node (lf 51131384602653) (lf 67624193466427) (lf 53332690034775) (lf 3277117)) (node (lf 123708011454621) (lf 35738289045536) (lf 57181383442500) (lf 109962437656616))) (node (node (lf 253969) (lf 102816082665643) (lf 53331750395977) (lf 16040730801)) (node (lf 118208171548823) (lf 11879702697) (lf 1008925627905638600) (lf 3162371)) (node (lf 990895282853224588) (lf 33539064504349) (lf 140202833862815) (lf 3342667)) (node (lf 11208532131) (lf 55531042021381) (lf 60480119423014) (lf 102266795671606)))) (node (node (node (node (lf 306255770582843397) (lf 125357748158536) (lf 306255770582843397) (lf 306255770582843397)) (lf 125906229436549) (lf 1753287) (lf 7315742763)) (node (lf 7674638256168252833928) (lf 486421748326440972) (lf 14295916691) (lf 2023651)) (node (lf 87971199107208) (lf 3959840787) (lf 16846151899) (lf 3293455)) (node (lf 35736342749213) (lf 851282596235411612) (lf 123710025179297) (lf 3195245))) (node (node (lf 9740205152083120300036) (lf 100067236438178) (lf 8560262142083443769480) (lf 59930162339885)) (node (lf 29139004497941) (lf 7449485359) (lf 990910679573217476) (lf 8255266875)) (node (lf 120409073885339) (lf 34088551858198) (lf 123709890977949) (lf 3326247)) (node (lf 87046200935750735069642768) (lf 69823216672799) (lf 7181475939) (lf 117657945423896))) (node (node (lf 9887797112474236461060) (lf 1044928033423917192) (lf 7315628109) (lf 17114718443)) (node (lf 30238650343447) (lf 35737416622125) (lf 9076798002144061472918) (lf 572024230268092478)) (node (lf 3394471143134332092428) (lf 4501275802401721630746) (lf 53332690001951) (lf 3350935)) (node (lf 123708011454609) (lf 140750441906352) (lf 9003074085041039229124) (lf 139649252048936))) (node (node (lf 1433745) (lf 129205167038635) (lf 14027432137) (lf 1071986469257216176)) (node (lf 118209782210711) (lf 11879686313) (lf 1008925627771322520) (lf 3252619)) (node (lf 2080595991) (lf 35738221912093) (lf 1144037465621479638) (lf 3260753)) (node (lf 15235113123) (lf 117111747322053) (lf 7047258153) (lf 105565599039546))))) (node (node (node (node (node (lf 286739) (lf 1523770) (lf 286739) (lf 286739)) (lf 125905692565667) (lf 125908377247941) (lf 7047258153)) (node (lf 2214731785) (lf 1053944579064422562) (lf 15101206673) (lf 1007699)) (node (lf 13745439023113) (lf 12953460905) (lf 6241869851) (lf 3178761)) (node (lf 6375858207) (lf 106115557187765) (lf 53332690051153) (lf 3178845))) (node (node (node (lf 882795696314450053) (lf 125358553464916) (lf 882795696314450053) (lf 882795696314450053)) (lf 30239724216359) (lf 44535120437257) (lf 4501501009324950700074)) (node (lf 3422740499) (lf 130304812884133) (lf 51132995625029) (lf 1126035163149254866)) (node (lf 118757994471560) (lf 4026966036) (lf 1810525) (lf 3326229)) (node (lf 18143888220177) (lf 35738356211759) (lf 141302345474209) (lf 3211631))) (node (node (lf 110512261111941) (lf 57177356419080) (lf 1794253) (lf 130307900350637)) (node (lf 29139004465157) (lf 7449600047) (lf 1761367) (lf 16846250171)) (node (lf 981886983952629915) (lf 16510279846) (lf 121510330736797) (lf 3211569)) (node (lf 123705863954585) (lf 35738356260897) (lf 15772459235) (lf 102265050841116))) (node (node (lf 112710479126669) (lf 32438613270563) (lf 14832738501) (lf 17248936173)) (node (lf 10256632915856673923090) (lf 35737416572945) (lf 123709622509769) (lf 1153061708850118878)) (node (lf 121508719730843) (lf 1126003273486385306) (lf 12913153249393756520478) (lf 3260743)) (node (lf 8265006124671624741008) (lf 1613893) (lf 9003074085041038983332) (lf 1409068)))) (node (node (node (node (lf 10872832132) (lf 117660629778496) (lf 10872832132) (lf 10872832132)) (lf 125905692598437) (lf 954875284611965060) (lf 15638241449)) (node (lf 5436088337) (lf 59927477723179) (lf 6107603027) (lf 679987)) (node (lf 17593863946260) (lf 3959857203) (lf 6107586587) (lf 3178765)) (node (lf 14966595743) (lf 103916399665309) (lf 53332622934048) (lf 3162463))) (node (node (node (lf 40134925950981) (lf 125358687682646) (lf 40134925950981) (lf 40134925950981)) (lf 3691372583) (lf 468418346611146760) (lf 16846282987)) (node (lf 15944596496403) (lf 8707655931444491223180) (lf 50583239802948) (lf 17114783959)) (node (lf 50031738724379) (lf 16376045732) (lf 53332555767885) (lf 3326231)) (node (lf 53328528777233) (lf 69823350956063) (lf 8302034753247350751392) (lf 3252619))) (node (node (lf 110512261243017) (lf 92919941079177) (lf 1679437) (lf 130307497500845)) (node (lf 83417800140907063963435012) (lf 16040468655) (lf 51682885648406) (lf 69827243663455)) (node (lf 51129237069837) (lf 1531963) (lf 995415378645057692) (lf 3178813)) (node (lf 123705863938201) (lf 35738289143856) (lf 1876069) (lf 1277980))) (node (node (lf 112711552966797) (lf 10994736881380318609451) (lf 14832738445) (lf 16040927409)) (node (lf 100615582834835) (lf 106114751783085) (lf 123709622493337) (lf 141304358772929)) (node (lf 990895282853224602) (lf 35738222026797) (lf 140202833862875) (lf 3244363)) (node (lf 3422871587) (lf 46734143692805) (lf 60480119652422) (lf 116560312827956)))) (node (node (node (node (lf 4630585349) (lf 116561655005256) (lf 4630585349) (lf 4630585349)) (lf 99517413499013) (lf 5839069255) (lf 1925227)) (node (lf 14026940553) (lf 486421748326441002) (lf 12470404365078758055954) (lf 2007267)) (node (lf 88520954929289) (lf 3691405347) (lf 16846135515) (lf 3211535)) (node (lf 999887088878043286) (lf 106115557073053) (lf 141302345490653) (lf 3318163))) (node (node (node (lf 40134926082057) (lf 139653278580836) (lf 40134926082057) (lf 40134926082057)) (lf 100617059377319) (lf 7969930299079227113608) (lf 9224444023324234498218)) (node (lf 46731190509587) (lf 1433647) (lf 50583239688212) (lf 8523833451)) (node (lf 102815008792731) (lf 30239992635415) (lf 12839366271999406604316) (lf 3211559)) (node (lf 53330676293657) (lf 69823216705583) (lf 9445746396616225063072) (lf 98966247473176))) (node (node (lf 24740957921293) (lf 792726454291169416) (lf 5436448781) (lf 69826438324271)) (node (lf 17044108140563) (lf 1071953480082866342) (lf 8191327264458147414166) (lf 69827176546366)) (node (lf 51131384569877) (lf 67624059232299) (lf 69825498701915) (lf 3326269)) (node (lf 106113677861009) (lf 35738154827808) (lf 59380608049220) (lf 116559507521576))) (node (node (lf 385055) (lf 129204361732267) (lf 53331750363153) (lf 17248919785)) (node (lf 118209782161559) (lf 12953460911) (lf 1008925627905638552) (lf 3187075)) (node (lf 2214846487) (lf 33539064438813) (lf 140202699612375) (lf 3178833)) (node (lf 11476967587) (lf 11953868503918762827780) (lf 1908841) (lf 116560447045686)))) (node (node (node (node (lf 11074084997) (lf 1638472) (lf 11074084997) (lf 11074084997)) (lf 6641602578041397330052) (lf 1646665) (lf 7449960547)) (node (lf 1204243) (lf 97318390292645) (lf 14698602707) (lf 2023635)) (node (lf 972865490711134344) (lf 1482805) (lf 14967070875) (lf 3326223)) (node (lf 53328528793629) (lf 35738356244535) (lf 123710025113761) (lf 3244397))) (node (node (lf 84122371432581) (lf 1384489) (lf 8560262142083443753096) (lf 1639370194860933196)) (node (lf 46731190542357) (lf 4228243499) (lf 1098999269854716114) (lf 8255135803)) (node (lf 102815008776339) (lf 30239925518358) (lf 121510733455517) (lf 3195179)) (node (lf 88521357631641) (lf 96114251527134608856825886) (lf 6778806307) (lf 1245208))) (node (node (lf 9887797121270329483268) (lf 1044931881915957384) (lf 7315496973) (lf 16040943791)) (node (lf 47830836387863) (lf 35737416622121) (lf 9076798001593970114710) (lf 9445881521099734106334)) (node (lf 88521223397517) (lf 4501284809600976371738) (lf 69825498701855) (lf 3178821)) (node (lf 7084274890716363292816) (lf 140750441906336) (lf 9003074085041039229092) (lf 98967589650476))) (node (node (lf 1433759) (lf 102816082649251) (lf 15101206733) (lf 1153052362329948336)) (node (lf 963857191877664914) (lf 106114751766673) (lf 1794139) (lf 3260675)) (node (lf 4228112411) (lf 33538661785629) (lf 1008928926708973726) (lf 3342673)) (node (lf 1017906985415508131) (lf 125907840344261) (lf 860233) (lf 109963645616186))))) (node (node (node (node (node (lf 141839281831940) (lf 139650460008506) (lf 141839281831940) (lf 141839281831940)) (lf 125906229436579) (lf 117111747289221) (lf 57731139051561)) (node (lf 3288473609) (lf 1417261) (lf 1008921229187940496) (lf 1007667)) (node (lf 18143619768329) (lf 11879653521) (lf 6376087635) (lf 3211529)) (node (lf 3468267126628559306774) (lf 106115557187757) (lf 53332690051105) (lf 3195229))) (node (node (node (lf 1122313) (lf 1736788) (lf 1122313) (lf 1122313)) (lf 3154452519) (lf 57729796874249) (lf 16040960235)) (node (lf 3025491222364862709779) (lf 130303739076749) (lf 51132995624981) (lf 16443547861)) (node (lf 1269787) (lf 12617949348) (lf 53332555817045) (lf 3211543)) (node (lf 35736342732825) (lf 35738356211743) (lf 123709622460577) (lf 3244399))) (node (node (lf 92919001391241) (lf 468400752277372936) (lf 1925325) (lf 15906676941)) (node (lf 46731190509573) (lf 4058562945784431853606) (lf 47834326425623) (lf 16846119099)) (node (lf 981886983952621714) (lf 16510279830) (lf 1008927827197329612) (lf 3244337)) (node (lf 123708011454623) (lf 35738356162593) (lf 15369789603) (lf 105563585773596))) (node (node (lf 112711552868493) (lf 58827831877675) (lf 15906480325) (lf 16040960177)) (node (lf 10256777031044749778962) (lf 11215841098488869093392) (lf 123709622509721) (lf 1148555360443678942)) (node (lf 121508719763613) (lf 137451504222362) (lf 12913288357932669026334) (lf 3342663)) (node (lf 8265006124671490523280) (lf 46734412161093) (lf 7449944135) (lf 100067638165556)))) (node (node (node (node (lf 1089541) (lf 123158187999296) (lf 1089541) (lf 1089541)) (lf 99517145063557) (lf 1026932878649892996) (lf 128108474212521)) (node (lf 5436219409) (lf 33538393350157) (lf 5704933395) (lf 67076786634802)) (node (lf 13745371906056) (lf 3557187619) (lf 4501428942933745877018) (lf 3195149)) (node (lf 10671579287) (lf 103916399599773) (lf 53332622835744) (lf 3211615))) (node (node (node (lf 22541666230281) (lf 1753174) (lf 22541666230281) (lf 22541666230281)) (lf 10846928735012546469922) (lf 114912455598217) (lf 16040943787)) (node (lf 29138736029715) (lf 8707709976289488486540) (lf 50583239802900) (lf 17114783927)) (node (lf 10404368998033204142098) (lf 134153036538020) (lf 53332555767837) (lf 3195163)) (node (lf 53330676293661) (lf 34638576148527) (lf 9445746397716005191840) (lf 3187075))) (node (node (lf 756688309946753156) (lf 128104447402149) (lf 5436448837) (lf 1067481769849749676)) (node (lf 83418980732527781374738436) (lf 11745452199) (lf 47834259308566) (lf 69827243663423)) (node (lf 33537319477269) (lf 34638710399027) (lf 1008927826794610844) (lf 3195197)) (node (lf 106113677893777) (lf 35738289143840) (lf 486445941139456068) (lf 98967321215016))) (node (node (lf 918820095555379332) (lf 10994736881380318601250) (lf 8707854109071898083468) (lf 17248936145)) (node (lf 118207768879251) (lf 11879702701) (lf 119311307448473) (lf 17248821441)) (node (lf 8117414157133615939724) (lf 35738222026781) (lf 140202833862871) (lf 3260747)) (node (lf 3422904355) (lf 55530236715013) (lf 60480119652390) (lf 117659824472116)))) (node (node (node (node (lf 4630618117) (lf 117661166649416) (lf 4630618117) (lf 4630618117)) (lf 125906229502117) (lf 179226167279687) (lf 7449976939)) (node (lf 11879587985) (lf 486415151055323148) (lf 14430150867) (lf 2007251)) (node (lf 119307817394327) (lf 3691405331) (lf 14832853147) (lf 3244303)) (node (lf 1318945) (lf 103915996946589) (lf 123710025212065) (lf 3342687))) (node (node (node (lf 9740061028098951421956) (lf 2080894) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 100617059360931) (lf 8560226109437932765320) (lf 1941613)) (node (lf 46732801122323) (lf 3288719399) (lf 119311307530437) (lf 8523833435)) (node (lf 102814874558611) (lf 34638307581975) (lf 12839352759550854397980) (lf 3227943)) (node (lf 53330676293649) (lf 69823216705567) (lf 1859683) (lf 100065759117336))) (node (node (lf 24740957888517) (lf 1044931881915957412) (lf 6241755205) (lf 8523735087)) (node (lf 30238247673875) (lf 1450033) (lf 9076798002144061571222) (lf 69827176415294)) (node (lf 2213753419977885646860) (lf 4501284810151336230954) (lf 53332690034719) (lf 3211583)) (node (lf 123705863905425) (lf 141300197728433) (lf 128108474179749) (lf 117659019165736))) (node (node (lf 148437157003280) (lf 102815948431523) (lf 1513254010118275088) (lf 1153052362330144976)) (node (lf 100615985488019) (lf 106114751766697) (lf 977398781112287384) (lf 3195139)) (node (lf 4228128799) (lf 35738221977645) (lf 140202699612319) (lf 3211601)) (node (lf 11476983971) (lf 11953940561512800755716) (lf 860261) (lf 117659958689846)))) (node (node (node (node (lf 13221568645) (lf 139651399532616) (lf 13221568645) (lf 13221568645)) (lf 1368103) (lf 44535120453701) (lf 8255299691)) (node (lf 1543675923) (lf 103915460059301) (lf 14430134419) (lf 2056419)) (node (lf 118757994471574) (lf 4026966066) (lf 14698569883) (lf 3178773)) (node (lf 35736342749209) (lf 35738356244527) (lf 123709890961569) (lf 3309933))) (node (node (lf 92918464454789) (lf 26940786663433) (lf 876621) (lf 1639370194860736556)) (node (lf 29138736029701) (lf 7449468971) (lf 1098997070630109380) (lf 17114816747)) (node (lf 120407194820755) (lf 34088551759894) (lf 123709890928845) (lf 3244331)) (node (lf 106113677910173) (lf 96114251522628260181950494) (lf 876643) (lf 139648178307096))) (node (node (lf 86321394720901) (lf 1044931881915941000) (lf 3984911095072614285324) (lf 17114718383)) (node (lf 47832447000599) (lf 35737416605737) (lf 123709622509781) (lf 1153061709118619886)) (node (lf 103914654638235) (lf 103366643761306) (lf 69825364451415) (lf 3227973)) (node (lf 8264866511433774596240) (lf 1153027620096835744) (lf 8707908163813707907236) (lf 102266124582956))) (node (node (lf 11678236816) (lf 129205167055019) (lf 14027432081) (lf 1153052362061512880)) (node (lf 963870386419851410) (lf 12953460909) (lf 6376104027) (lf 3285391)) (node (lf 6375596059) (lf 11658630518499585720348) (lf 1144037465621479582) (lf 3227987)) (node (lf 99517145063587) (lf 125908377215173) (lf 860201) (lf 117660227125306))))) (node (node (node (node (node (lf 1204357) (lf 109964048269376) (lf 1204357) (lf 1204357)) (lf 99517413531813) (lf 125907840311429) (lf 7047028777)) (node (lf 5435957257) (lf 33538393350187) (lf 1728595) (lf 811091)) (node (lf 18143619751945) (lf 12953460881) (lf 8255168603) (lf 3227913)) (node (lf 10805829787) (lf 106115557187741) (lf 53332622934096) (lf 3244381))) (node (node (node (lf 22541666164741) (lf 139652204838996) (lf 22541666164741) (lf 22541666164741)) (lf 3691323431) (lf 468414498119122952) (lf 15906726059)) (node (lf 10403111059) (lf 6936768500368374268044) (lf 46734814781461) (lf 16443547829)) (node (lf 32437673631771) (lf 134153036538020) (lf 53332555816989) (lf 3227927)) (node (lf 53328528777241) (lf 69823350956087) (lf 141302345441441) (lf 3285391))) (node (node (lf 110511187435657) (lf 57177826205704) (lf 1925339) (lf 15906676909)) (node (lf 46732801187861) (lf 11879702699) (lf 52232641372183) (lf 1144052309766652090)) (node (lf 1286173) (lf 135252212498582) (lf 1008927827197329564) (lf 3309873)) (node (lf 88521223381137) (lf 35738221944865) (lf 15772442787) (lf 109961632350236))) (node (node (lf 95118293049477) (lf 58827831861283) (lf 13758931085) (lf 17248936169)) (node (lf 10256777044239291965458) (lf 11215908654132681342992) (lf 119311441666201) (lf 17249067233)) (node (lf 846764701413228684) (lf 1548349) (lf 12913288357382577635358) (lf 3162443)) (node (lf 1335331) (lf 55530505183301) (lf 7449894983) (lf 102266661453876)))) (node (node (node (node (lf 872488965) (lf 125357211287616) (lf 872488965) (lf 872488965)) (lf 125906229469349) (lf 1026937276964839556) (lf 15638012073)) (node (lf 10805715085) (lf 59927477755949) (lf 6107619411) (lf 2023669)) (node (lf 17593863946248) (lf 3557187603) (lf 14967087323) (lf 3244301)) (node (lf 14966579355) (lf 106115557138605) (lf 53332488618016) (lf 3244383))) (node (node (node (lf 40133852274697) (lf 1835104) (lf 40133852274697) (lf 40133852274697)) (lf 96218610196643) (lf 119311039013001) (lf 15772442795)) (node (lf 46730922074131) (lf 8707709974640019669132) (lf 46734747664404) (lf 16577650871)) (node (lf 10404369013426501148690) (lf 1499191) (lf 53332555702301) (lf 3277083)) (node (lf 35736342700049) (lf 34638576148511) (lf 9445746397716005126304) (lf 3219847))) (node (node (lf 900803498022609028) (lf 97318121824393) (lf 6241787981) (lf 1957999)) (node (lf 83418980840614172431630340) (lf 16040452267) (lf 51682885550102) (lf 69826438225983)) (node (lf 51129505521685) (lf 34638710399019) (lf 1826911) (lf 3244349)) (node (lf 123705863938193) (lf 292768064666468384) (lf 59380608049250) (lf 100066832859176))) (node (node (lf 918828892453707908) (lf 96218878664867) (lf 1712209) (lf 17248936113)) (node (lf 100615985504407) (lf 106114751783081) (lf 123709622395033) (lf 141304291655872)) (node (lf 990895282651873420) (lf 33539064504365) (lf 123710025162911) (lf 3293515)) (node (lf 441380254091886627) (lf 55531042086981) (lf 57181181886502) (lf 1474612)))) (node (node (node (node (lf 4630683653) (lf 123158724870216) (lf 4630683653) (lf 4630683653)) (lf 125905692565637) (lf 1638599) (lf 7315742819)) (node (lf 14027071633) (lf 486421748125089804) (lf 14698586323) (lf 2056439)) (node (lf 119307280507017) (lf 3959840803) (lf 14967070931) (lf 3260687)) (node (lf 18144022470681) (lf 864795044787617948) (lf 123710025179345) (lf 3178861))) (node (node (lf 9740205143287027277828) (lf 95668787273890) (lf 8560262138234951729288) (lf 59930565189677)) (node (lf 15944596496389) (lf 4228259887) (lf 9003002018649834406084) (lf 8523833403)) (node (lf 120407060603027) (lf 34088551858214) (lf 123709890978005) (lf 3260711)) (node (lf 87045020344130017658339344) (lf 69823216672815) (lf 827491) (lf 116558433779736))) (node (node (lf 42334217805837) (lf 8560081976655523119240) (lf 7315497029) (lf 1648386740300103726)) (node (lf 47830433718291) (lf 26941189365801) (lf 9076770979996205891734) (lf 69826371108926)) (node (lf 3394471143134332141588) (lf 4501284810151336230938) (lf 69825498701911) (lf 3277119)) (node (lf 123708011454617) (lf 106115489988768) (lf 130307497435301) (lf 1376296))) (node (node (lf 1302673) (lf 129204227498147) (lf 1513262256791060496) (lf 1153052362330144944)) (node (lf 118209782145171) (lf 97318390276241) (lf 1008925627905540248) (lf 3227907)) (node (lf 6375612447) (lf 35738221977629) (lf 140202699579551) (lf 3244369)) (node (lf 15235080355) (lf 11953940565911115702276) (lf 7047258185) (lf 1490998)))) (node (node (node (node (lf 13221601413) (lf 117661971955796) (lf 13221601413) (lf 13221601413)) (lf 30239321546787) (lf 40136939708425) (lf 7449960491)) (node (lf 5570207763) (lf 95119232770189) (lf 981902380739747986) (lf 2056403)) (node (lf 118757524684936) (lf 32988906012692) (lf 16846119067) (lf 3195157)) (node (lf 53328528793625) (lf 35738356244511) (lf 141302345474257) (lf 3342701))) (node (node (lf 92919001325701) (lf 26391030841352) (lf 876635) (lf 15906726117)) (node (lf 46730922074117) (lf 4228243495) (lf 1098999269653364932) (lf 17114816731)) (node (lf 120409073868947) (lf 135801968320663) (lf 123709890928797) (lf 3309867)) (node (lf 123705863954589) (lf 1581121) (lf 811043) (lf 94568469331996))) (node (node (lf 95117487743109) (lf 1400875) (lf 14027432133) (lf 140203773485231)) (node (lf 47832446984211) (lf 26941055115281) (lf 119311441764553) (lf 1153061709118619870)) (node (lf 121506840682651) (lf 137451571470506) (lf 52232909938719) (lf 3211591)) (node (lf 8265006124671624773784) (lf 140750441808032) (lf 9003056068993060733092) (lf 109962706092076))) (node (node (lf 1187857) (lf 129205167022243) (lf 15101206729) (lf 1153051262549885104)) (node (lf 1253401) (lf 11879686289) (lf 6241869907) (lf 3326211)) (node (lf 4228112407) (lf 11658630518499585654812) (lf 1144036915530088606) (lf 3277139)) (node (lf 125905424130211) (lf 117111478853765) (lf 7047028777) (lf 123157785346106))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x162a41bc3fd096d 0x133241cc5270aa2 0x1a2419b483b81ba 0x20fe11385ed107b) (w 0x7f4420c20d0015 0x73c0df807c9087 0x1c443d68740908b 0x1bfa3a0c07505ca)) (q (w 0x1daa37fc0050e02 0x1422086f70f56 0x21260688338908f 0xc72425c309063d) (w 0x1be437b484d8616 0x1ebc38946f7800a 0x1be600280750dea 0x55c02a8129024e))) (q (q (w 0x24c33f484f82b2 0x2146305830504ba 0xf32429c5b70b9d 0x120c2d74855835a) (w 0x21660d983cc90af 0xac415681f30505 0x2176185831e90b7 0x217e32382150bb5)) (q (w 0x8e2430c227066d 0x1c0438d486383ea 0x1c6e3b2870180ea 0xcea432c0610561) (w 0xd82433c5ed0d12 0x1eb438148698266 0x21ae03a80390e22 0x902436c025021d)))) (q (q (q (w 0x75403e486f85aa 0x21ce24c84ba90e3 0x17b243ac49509a1 0x125426a4877844e) (w 0x21ee0d283d290f3 0x162a43ec5570b15 0x135a43fc52d035a 0x12d42ef4881892a)) (q (w 0xf8c25e44b58d42 0x1c4c3d787689107 0x502442c0750882 0x1e9c39b4887831e) (w 0x2226181867c8e6f 0x47a445c6a91049 0x1264054488d89da 0x16dc2fa85d0911f))) (q (q (w 0x224e23f84389123 0x12ca39dc7af0e75 0x183412b48958a5a 0x1ebc39648978416) (w 0x226624484ae8e5b 0x103a44dc6a10979 0x117e21c843708be 0x200a44ec4970975)) (q (w 0x7f4193489f86e6 0x228e177807c9143 0x2296177823304b5 0xd02453c2310681) (w 0xc2419b48a98466 0x22b618483209157 0x177a117c22f04ad 0x22c635288af87fa))))) (q (q (q (q (w 0xd14459c69706c1 0x1d8e3d38762916b 0x97245bc6ad0689 0xcb245cc20705f2) (w 0x7fc12c48bb8402 0xbe4105825c917b 0x23061ba87e2917f 0x972461c23300f9)) (q (w 0x12ea462c25b03e2 0x186413648c78d42 0x1f2136c2910532 0x61c1b048c985d2) (w 0x23362ab86d49197 0x46a467c6c11069 0x233c1b048d18396 0x9d41b148d3874e))) (q (q (w 0x235e34f84d491ab 0x23662b686ab0dbd 0x64a46dc62106b5 0xe241b048dd8266) (w 0x1da63b4844091bf 0x223a470c5c50bb5 0x1abc1a248e3826a 0x239e1fe85d891cb)) (q (w 0xd7a474c523097d 0x21a403e48eb84e2 0x13bc46848ed91d6 0x23be1d8833891a3) (w 0x23c6348806111d9 0xd52479c6850da9 0x1a2c25748f58d6e 0x132a47cc31f11ef)))) (q (q (q (w 0x146c2be48fb8912 0x20c1e848fd831e 0x1dc0f248ff810a 0x1ebc37a41df83be) (w 0xc2c1b4831c83cb 0x1bcc3b384409203 0x254165807c8de7 0xc1c179807c8ecf)) (q (w 0x24161fc84b69207 0x241e02083ff086d 0x18fc484c5c30bb1 0x2436178807c9217) (w 0x12da487c0ef00f9 0x1eb438e49118806 0x33600280cd0de2 0x1d5a04ac09500f9))) (q (q (w 0xef43abc7170f4e 0xe0c19343bd80ea 0x74c18083de9227 0x245e0608322922b) (w 0x246611385ff0485 0x246e2fc82270481 0x2132438c1c310e1 0x1a042e7491d86de)) (q (w 0x2486019810c923f 0x248e16681f50505 0x17ba492c06b0561 0x1bf43b64927843a) (w 0x1db63c486fd8882 0xd0a494c36b0795 0x183c33f492b8462 0x24be0898252925b)))))) (q (q (q (q (q (w 0x12ba498c41709b5 0x1ac0b849338182 0x24de0798344926b 0x69c49cc0330221) (w 0x24f61f484b29277 0x12ba49fc54f0b11 0x24f24a0c5d10d0e 0x6cc08549438a5a)) (q (w 0x251e0128246928b 0x17324a4c21d0481 0x1224255494b8b6e 0x253e0d283cc929b) (w 0x253a3b5c76b0881 0x3dc1a3494f86da 0x254e068834492a3 0xc9a4aac0bb1275))) (q (q (w 0x12242564957841e 0x256e0d683d292b3 0x1d43b987ad0e21 0x63c0a2495d88ea) (w 0x258616e83d292bf 0x1d24b1c5b70bd5 0xe3c19347138e26 0x259e327867a92cb)) (q (w 0x1f24b4c1a70b1d 0x17ba17dc2fb05d6 0x37419c496b8826 0x25be10e824492db) (w 0x12b24b8c2210bdd 0x25d619089738d16 0x1be24a5c3e91295 0x255a4bbc0d901aa)))) (q (q (q (w 0x1a0c25649578d4e 0x16f42df884692f3 0x12241f484ae92f7 0x25fe34b834292fb) (w 0x13024c0c0d10215 0xc9225cc4b90d2a 0x1aa419544c18722 0x261636183609307)) (q (w 0xd14125868f0655 0x11cc21449878682 0x125426f84ba9313 0x2636184833a9317) (w 0x263e1858369063d 0xcb24c8c21d0691 0x1dc422049938712 0x25ce4b9831e8ee3))) (q (q (w 0x11ac0364995818e 0x136424d857c80db 0x1eac383499789ae 0x2666025825a8e0f) (w 0x123aec7ab0eb9 0x5c2378c7ad0de2 0x23b4478899b838e 0x1844cd48f18d22)) (q (w 0x123c2a884c89337 0x267e09a816a933b 0x1a8a4d0c62d0501 0x153c26a49a38d5e) (w 0xc0c1ef49a581a2 0x15342218546934f 0x153630485d88a8f 0x90a4d4c025047d))))) (q (q (q (q (w 0x122426649ab804a 0x178c34985dc935b 0x178e34184aa8bbb 0x1b824d7c38706c1) (w 0x1332370c6e30d2e 0x228a371c4890826 0x31c4ac48a38602 0x26ce184831c9363)) (q (w 0x1f462fd85fd0fa1 0x10c24dac3e30861 0x13424dbc46308c2 0x11224dcc5110a1e) (w 0xd0a4ddc4690c4a 0x3ac08c49bd8466 0xd0c07788c2937f 0x129c2e849c1868a))) (q (q (w 0x235c36f49c38d0e 0x235e355856d09c6 0x271632c86410cf5 0x19ea2a5c1470a95) (w 0x155c3fe49c78c92 0x21823ffc7ff100a 0x131c2f748058612 0x1c5e3d387169393)) (q (w 0x1d5e1dd875700e9 0x3444e5c0250235 0x134c34d84d8939b 0x191c10585dc89a7) (w 0x1c443d6873089b3 0x6de03a81b70e63 0x12aa398c73100e9 0x157444249cf9386)))) (q (q (q (w 0x191c2ee49d18ac2 0x2756060897493a7 0x275e361827906bd 0x1a7c31949d9871a) (w 0x12c09149db8d42 0x251e4a3812293bb 0xab24efc0f309a5 0xd12235c46908d6)) (q (w 0x16aa4f0c6af01f2 0x279627789e388fe 0xd7a4f3c6c306bd 0xbb403e49e984ea) (w 0x1a2419049eb85fe 0x27be34485ce93db 0xc7a4f8c5c503f5 0x9dc15449f38182))) (q (q (w 0x1bd637a800493eb 0x1b924fbc0dd0675 0x1c924fcc6ad0d82 0x3940f2c00503ca) (w 0x1c5e38b807493f7 0x27f624480dd0995 0x27fe375856d0b59 0x2682500c5b70bd9)) (q (w 0xb3443149a1859e 0x280e354832890c7 0x22fa42fc6a710bd 0xc4447748bf8c16) (w 0x28162fa885291df 0x214a483c4ed120d 0xe3447848538bf2 0x213e1b9884e91e3))))))) (q (q (q (q (q (q (w 0x1d2002c6fb0009 0x1c4403a46fb8e2a 0x1d638c80748e23 0x124a220c76f0881) (w 0x1e0424947158efe 0x124e3be84928e33 0x1e823b7c7ad0f15 0x1eb4388477d8f5a)) (q (w 0x1c363d7870c8e23 0x1d3238fc7af0e3d 0x1ebc3c2474d8f5e 0x1e063d787988eff) (w 0x1da237ac7af0de9 0x1eac3b047698f5e 0x1c9e3d587268ec3 0x124a39ac7ab0e69))) (q (q (w 0x1e9c3bc44938f56 0x163d380048ef3 0x110203ac79300e9 0x1d6438444418f26) (w 0x1c8e3ac87228e13 0x1ce2395c7590e55 0x1d643a447398eb2 0x1d4e3ac87528e93)) (q (w 0x11223acc38d11d9 0x4fc00547858c82 0x1e4e18483388f17 0x1e66348869f0979) (w 0x1264074813b0151 0x1e9e35285e08f43 0x12fa3d5c5bb0d19 0x1bda3d6c46908ca)))) (q (q (q (w 0x26ba3d7c30d061e 0x20da476c1390d8a 0x120404c48378d4a 0x170c35149af808e) (w 0x105c2694a078d4a 0x4fc2b485209413 0x1b142904a0b8d8a 0x283e4eb8448941b)) (q (w 0x284613a89e70891 0x1a5c1af8275046d 0xf5a509c341068a 0x3bc5094a1585ea) (w 0x28541eb82eb05f6 0x11403e42eb870a 0x1e8408c88a91427 0xbdc4644a1781d6))) (q (q (w 0x231e34988c685ef 0x2192464c7010f29 0x1b9c2d94865871a 0x1a7c25d4a198906) (w 0x88c19b4a1b8d22 0x11942054a1d8622 0x90a50fc5df0bb6 0x87c4bb4a21843e)) (q (w 0x28761d68a1c9447 0x62511c2231445 0x31402a83eb0056 0x289e5118336944b) (w 0x28a61d8831111de 0x4b2494c2dd1251 0x123425645098a12 0x123406a80a49457))))) (q (q (q (q (w 0x28b60138242814b 0x28be13185bf03dd 0x444085802d12ed 0x28ce0d881109463) (w 0x156c4424a35805a 0x2ec3e54a378aa6 0x1f2c1c883289473 0x28f61f489409477)) (q (w 0x8741214a3f8c0a 0x290e2db85ee9483 0x28da522c2270bf2 0x1dc2523c47308e2) (w 0x1742524c5250a56 0xf8c2e84a4b87d2 0x293e35b88cc949b 0x294605d852d0959))) (q (q (w 0x2332529c3e90855 0x1dea52ac6b70742 0x1bcc3b94a578dfe 0x1bea52dc47514b3) (w 0x39a52ec3a90756 0x12245284a5f8ab6 0x874068834894c3 0x2996094835894c7)) (q (w 0x442533c3a1129d 0xfec2a64a69804a 0xed61da86d48a9b 0x29ae24585250959) (w 0x1632536c5c50015 0xe8436a4a6f88ea 0x16ec4e1868c94e3 0x1adc2ad83b494e7)))) (q (q (q (w 0x29ce18b8a7294eb 0x29de0ba81770da9 0x12b4257845507e9 0x1c4c3ad86f5091a) (w 0x6041da4a798e22 0x79407343b58d6e 0x29ee244848d03cb 0x263a53ec55701cd)) (q (w 0x16dc346498f8182 0xc642468a7914ff 0x1c5c39480e70006 0x4441e8802705b6) (w 0x6cc52a89451272 0x12b2540c3a10d6e 0x42a541c48b09fa 0xf42542c19d0302))) (q (q (w 0x42a543c2e3035e 0x2a2635b8a77076a 0x2a2e16d839d0795 0x2a360ce839f0799) (w 0x14a429886210ed1 0x4a4256868d06b2 0x17043b44621891a 0x1706256868d0a62)) (q (w 0x4ac2948a830a19 0xc6437a4a8f8916 0x16e43b44a91862e 0x29e4257868d07de) (w 0x2a4e3898003091a 0x132434685e70da1 0x2a4c07384890aae 0x2a4438b872914d6)))))) (q (q (q (q (q (w 0x28a2548c6b70e26 0x2a040888a93804e 0xe845438a890366 0x12b422a85329503) (w 0x1e442b184891132 0x2a0c38887170f06 0x1bf43c485328ac7 0x12b422a84ae8a67)) (q (w 0x2a5601382468f07 0x1a3406b83170ded 0xfd42c685b90ace 0x12bc3c1876908ea) (w 0xe6c5134a9794d6 0x1a2c244848d01ce 0x2a5c35c8768944f 0x1e443948a270f06))) (q (q (w 0x1c5c37d875b0ee6 0x6cc53587110e26 0x2a661ce83d0952f 0x1eae18b87ab07e9) (w 0x1dc437986ff0eb6 0x236e46d868c9537 0xc5c35c826706b5 0x1dd437b8769153b)) (q (w 0x12ca54fc4750eee 0x163a550c44f089a 0x16fc2f74aa388ea 0x2a9e292858a954b) (w 0x24a2554c0330485 0x41c1e84aab8742 0x1e0c2994aad848e 0x2abe54184ad0a67)))) (q (q (q (w 0xf4417182db0e25 0x1e0c30d85850ed2 0xc64246868d095a 0x2ace1b688549563) (w 0x2ad601681af0221 0x42a55bc9910481 0x1c4a55cc19f02fe 0x27ca55dc3b9076e)) (q (w 0xb041204abd8616 0xb5c560c6d3157f 0x442561c6b70766 0x16ba562c02d0346) (w 0xb7c1234ac788f6 0x21ee1b6887a9593 0x42a565c3190ded 0xd12069c0af01a6))) (q (q (w 0x36441687f70d56 0xce2566c0d101b6 0x19c0054acf875e 0x298e531824495a3) (w 0x11b2569c0331242 0x1ba44084ad580d6 0x2b660138a9695af 0xf4449c8111073a)) (q (w 0x28d40d98a81128a 0x1f8c17e83d695b7 0x1dc42dc85cf0c6e 0x2b76380894107de) (w 0x2b74560c3b31581 0x204437488350d6e 0x2b6e5358a3515b6 0x1b543698abf0ac5))))) (q (q (q (q (w 0x21ec55a86b70742 0x1bb43738811106a 0x1dc255fcadb105e 0x174435c86bb07de) (w 0x1bec37b85bb14e6 0x6cc54c4adb8e02 0x20d435b8ac09533 0x2b6c54c88110dd2)) (q (w 0x91a560c0bf015e 0x2b063dd8ac1005a 0x41c56ec2c10489 0x2a1c1e886d315b6) (w 0x204441a86b70742 0x2b0441786ed0dce 0x1eec55f80af017e 0x2b060d3810a957f))) (q (q (w 0xc9256fc6a70651 0x2b8e3f18ae1842a 0xf4c10a836b0fc5 0x2b963dd81b3064a) (w 0x2afc573cadf1061 0x24e456c8110957f 0x6cc4a282db1502 0xf5c4084a81946a)) (q (w 0x2ba616a8a8115b3 0xe84575c5630da9 0x2ad416d86b714ce 0x1bb43738811106a) (w 0x2ba65748aed905e 0x2b6a577c3ef0c79 0x2b64578c2e305b6 0x8543f14ad985aa)))) (q (q (q (w 0x2bd616e8ae295e7 0x2bc05f8ad915cd 0x2afe3dd8abf15d2 0x2b66060830b0641) (w 0x2afe3dd8abf0fde 0x2ba61cf819d07a1 0x1634013844f153d 0x24e408881790b16)) (q (w 0x2ae44a28a8501a6 0x20bc408819f14d6 0x2a2441a86e70dd2 0x129c2e64a9f80e2) (w 0x9a430c85b911b6 0x12a455144a786b6 0x174446dc3ef07d2 0x1cf43bb84a70d12))) (q (q (w 0x2fc0578a730dee 0x236c29584aa894f 0x7ba39ec7770ed6 0xd4c39e86f70442) (w 0x1a0434186b90d76 0x1b9c41784a70d0a 0xd4e09280bf015e 0x20b440d84e313c5)) (q (w 0x43c2a785610066 0x1bbc35b83b50daa 0xf344188353106a 0x6745748af51252) (w 0x1c403983bf073e 0x1f2c0b580c10fde 0x1eec55f8a9f0176 0x20bc53a883486a7)))))))) (q (q (q (q (q (q (q (w 0xd4c40886ed0dd2 0xd4e4128803157e 0x20d239ec6a71061 0xe844f1c82f0dce) (w 0x2a7e1e983cb0366 0xe5451c8a8115d9 0x1fbc54f82dd0fc6 0x2a4251cc367157a)) (q (w 0x4440138a291586 0x2ec56289550216 0x20d43e587e3034e 0x1ba41c8838f105e) (w 0x1fbc51c88110dda 0x20d251cc367157a 0x65c544810b159a 0x1fbc1c887cb0176))) (q (q (w 0x20420cbc367157a 0xd9c51c8197151a 0x1eec412880306a6 0x1e0c3b843538bfa) (w 0x28e634186b90d76 0x9c54b82db1531 0x6cc4a289390222 0xc5c3464a81956a)) (q (w 0x35c37b8a918b6e 0x15b4416848911f6 0x206c23f85af0a9e 0x1c0437d8a39147e) (w 0x1f40308170947f 0xcc5294a978ae2 0x294e237847f1036 0xd9c3e58a970fc5)))) (q (q (q (w 0xe74545887b1252 0xfc451f82b305b6 0x16bc2b6882d1132 0x20bc41a8ab514a6) (w 0x20c2159c8031502 0x16251fc7ef15c2 0xa4e149829108b6 0x2b4c53c445b84c6)) (q (w 0x1fdc22dc6ad08b6 0x1f8c1b589290736 0x1c2c4c7887b147e 0x2bd43dd8ab50e22) (w 0x1eec418898f0fde 0x2bd454a4a3f904a 0x263c3f78831147e 0x1f8a51fc8250f76))) (q (q (w 0xe6c1ca87f708b6 0x1fbc43d83cb0f96 0x2ad4388870b131e 0xc5c2e0445b86ce) (w 0x24e40858a79144e 0xe543e581a5151e 0x1fbc22d82dd0fc6 0x1c5c3948713131e)) (q (w 0x116e55a87011472 0x21ee3f183950f95 0x2a5408882dd034a 0x1fbc51f845b004e) (w 0x116e41287bb131e 0x2b8a2f0c5c50bc1 0xe74545892906ce 0x20d4159883108b6))))) (q (q (q (q (w 0x200c1a9898f0fde 0x39a159c8250f76 0x295455881111526 0x158c39481b3128a) (w 0x1b4c5338ab50e2e 0x1adc1d086d51506 0x16bc23f881a88b7 0x9144178033144f)) (q (w 0x116c16d82c11532 0xe8436a86d30a9e 0x1eec40182b30d6e 0x17ba159c82506a6) (w 0x1d842db845b882a 0x16ba51fc4750eee 0x16344178a530ada 0x24e44a083ef147e))) (q (q (w 0x2bd44184a3f905a 0x8f41b38a3f14f3 0x4441e6883501b6 0x6745748a890216) (w 0x2ad41598a85073e 0x1eec401898f0fde 0x43a159c82506a6 0x2b6c0168a3f94c6)) (q (w 0x1fdc57286ad1062 0xf441e9839b06ce 0x2fc05781b31532 0x1ab44c84a638f76) (w 0x34408187f7048a 0x15b441688fb13fa 0x6bc37d4a818a9e 0x206c01982469527)))) (q (q (q (w 0x20bc54085af08fe 0x2bd2531c7bb14c6 0x2bc43f18831072a 0x263c3f78a6305ba) (w 0x2ec3e580bf015e 0x2ab43dd4a638f76 0x2a045788a789503 0x2aac1d087e3072a)) (q (w 0x263c3f78a63106a 0x2ec3e580bf015e 0x296446d4a638f76 0x1ae435d85d107de) (w 0x1122253c4a70d02 0x294c2d789c50ad6 0x49416a84a7105e 0x1f2c0b8806b02d6))) (q (q (w 0x16ba253c7e30176 0x1b54417854f14a6 0x129c41a86b714ea 0xf341b38af51062) (w 0xe7c0ce8ae91252 0xacc531807300e2 0xd4c401898f0fde 0xce2159c7bb104a)) (q (w 0x2042253c3371446 0x1de43c848db87b6 0x162c550856708ea 0x69c4aa84890b1e) (w 0x2b145358a510a5a 0x6444908a268ef3 0xf7c1a2890301a2 0x28844bb498f8d5a)))))) (q (q (q (q (q (w 0x206c0198921144a 0x27f441689ff09c6 0x1e4451c8a8f0aca 0x1fdc50e87170e02) (w 0x2b143bc882f131e 0xe441c787cb0fc6 0x1de641a881111b6 0x2ec3e5839107b5)) (q (w 0x1de6408877911b7 0x1f8c1b382fd07c1 0x263e3f7891d157a 0x65c1ed49ff8f76) (w 0x20443dd89ff0ef2 0xc441d88860832f 0x524073810a8ef3 0x170414883590912))) (q (q (w 0x2a3c31086f704c6 0x2b1437d87270e26 0x52418b8aca8293 0x2a545618ac50df6) (w 0x1f2c3f183df05aa 0xf6c1b38391071e 0x20420a4c6b70ef2 0x2a240a445c191b6)) (q (w 0x65c4c788110b82 0x209440182b31022 0x1b820a4c3530f76 0x17f40a441978a9e) (w 0xace35686de8293 0x1f5a1a9c49b0d45 0x16ec2e745c18292 0x236e08182428c43)))) (q (q (q (w 0xf4a4c7c0330851 0x1b4a4ffc2e3035e 0x11043ce46538ca6 0x1d1e3a382e68883) (w 0x2182510c3b10da5 0x39c0874a278622 0x29661f8894094a7 0x2596353821512c9)) (q (w 0xf2a531c73b0e25 0x91253cc2db0752 0xc5c1ac4a81866a 0x1dac2dd86f69513) (w 0x2a6634385ee952f 0x2a7e49081731271 0x2a8e18880d9159d 0x2ac616082b90481))) (q (q (w 0x2ae618c848d0d19 0x2af60b981810b15 0x173a55fc65b0cf5 0x1a542ec4ac38b72) (w 0xebc1d686fa9597 0x2b361d88a4e875b 0x2a567c61b0d19 0x1a1c2554ad38432)) (q (w 0x8544e94adb8b9a 0xbf41c783e095cb 0x2bb62ab86d095d3 0x2bc617e839307b9) (w 0x91257ac3a70da9 0xe443e14af7844e 0x1a4e349889a95f3 0x226e35283fd0bbe))))) (q (q (q (q (w 0x271e17f847d138d 0x1bd257dc0dd0679 0x1be257ec313062a 0x1bea06bc0db01ae) (w 0x7ea57fc76b0abe 0x12444234b0184fe 0x18dc5614b03891e 0x2c1634286d29587)) (q (w 0x2e4583c371063d 0x9c05b81109613 0x1e642318a1a9617 0x2c3623f843a8f33) (w 0x162a38dc71b0829 0x1c6a4d2c10b134a 0x1c6e2f685eb044a 0x1054587c7610ed5))) (q (q (w 0x2c4e10e83429623 0x5ec02d870d0e25 0x17420acc15702b2 0xf8c219417b93da) (w 0x2c56103899293db 0x2c5e18483a70671 0x243258cc6b71005 0x7d4140490d860a)) (q (w 0x2c7609a83609637 0x2c7e58e89e90015 0x11b258dc2cd1635 0x1ca40724b2188f2) (w 0xcec19b800502fe 0x2c960d083cc9647 0x13b425e4b27874a 0x2cae23185dc9653)))) (q (q (q (w 0xf420bdc0c102f5 0x155c2c34b2d8366 0x2cc620985ea965f 0x24ea599c68b094d) (w 0xb2c3304b358172 0x1b42165c67f0cea 0x1a1c2f54b378d6a 0x134e06884d29673)) (q (w 0x27b62e8802513d9 0x12da59dc6b51109 0x272c1224b3d892a 0x2d0624484c8967f) (w 0x16259dc6b31675 0x265a5a1c7110e16 0x153c2c6499793c2 0x2d1e1bb83cc968b))) (q (q (w 0xcaa5a4c0170199 0x2740714b4b842a 0x2d3e1f184be969b 0xea45a8c3ab1109) (w 0x2d561f4817a96a7 0xc7a5abc9ef0639 0x1bec37a87af015a 0x2e41914b598e26)) (q (w 0x15642a8888496b7 0x2d7e0da83d296bb 0x6d44424b6185c6 0xf2c1e98b270746) (w 0x2d960ca83d696c7 0xcea5b3c3a71155 0x2ac37b4b6995fa 0x2a06540810e96d7))))))) (q (q (q (q (q (q (w 0x2db605780bf0de9 0x135a371c0dd0dc5 0xcec2f780d10822 0x2d3e2918b4e96df) (w 0x88e111821f0df1 0x133a2b2c78d0ac9 0x67c0874b718826 0x2dd605d895896e7)) (q (w 0x16325bbca990991 0x239a5bcc0870106 0x1b9c36d48e78d4a 0x3a408c4b7b8ada) (w 0x2df617c892481d3 0x17425bfc30304a9 0xc725c0c31d0d12 0xad42f64b838d12))) (q (q (w 0xfa447c4b858572 0x2340c186fa970f 0x2e2615b858f0b16 0x2e2e0918189023d) (w 0x26525c6c0ef0241 0x2e461bb8b8f8a5a 0x2e4e378875b07e5 0x2e560a681530b1d)) (q (w 0x3cc35784e11101 0x2a5e2dc8a96972f 0x1c545ccc6b30d19 0x154c2c54b9b8ed6) (w 0xdec18e4b9d8a4e 0x17325d0c309173f 0xc825d1c4af0d0e 0x27d25d2c30f015a)))) (q (q (q (w 0xdcc1ab4ba78c82 0x1afc35583529753 0x2eae362844886a7 0x155c2f586810da1) (w 0xddc4084bad8826 0x2d563028b54975f 0x1b7a5d8c01d081d 0x3ea5d9c56b0d7e)) (q (w 0x6cc49c4bb5831a 0x2ee6024825c976f 0xd125ddc04b04b9 0xc925dec07d01ea) (w 0xfc44354bbf872a 0x2f0e3a487709783 0xca25e2c77308e9 0x83c4574bc78716))) (q (q (w 0x2f26296858a915f 0x10c5e5c21104b9 0xea432a86d2979b 0x2ed60538bb4979f) (w 0x2f463f7836f0fc5 0x10d25e9c06102d9 0x1332021c0430802 0x126425f4a999532)) (q (w 0x12ec231840c97ab 0x14ec2244bd7897a 0x210c1954bd98a86 0x1a8a5eec49917b7) (w 0x1b0436e449f893e 0x233434184c897bf 0x11cc2154be18aae 0x17dc2db896a97c7))))) (q (q (q (q (w 0xe3409a816e92d7 0x2f9e239858c97cb 0x2fa623981b50b1d 0x136e24e80f709b5) (w 0x290a5f5c2650c45 0x2ec4a14a438bee 0x27864f0807c9287 0x2fb603c804f1149)) (q (w 0xbbc5f6801b04a9 0x24225f6c8a50466 0x2c42484c3fd0c1a 0x2ed2588c5570aa6) (w 0xc045dc4bef8d5e 0x1a6434785da97e3 0x2ce659c84cc97e7 0x264236815f0281))) (q (q (w 0xa7414d82a106c2 0x17c00380210036 0x16dc2fb85ce853b 0x2fd61f685d08543) (w 0x2b02513c39b144d 0xff425e4bf781ba 0xd8e13c836297f3 0x3f2048c09100a1)) (q (w 0x8341954bfb9716 0x1a3c34c8a1e97fb 0x16dc2fb8a4a943f 0x2ffe3808a489497) (w 0x2c32600c1f5046d 0x6d437d4b0d89de 0xd6c12f82ac9807 0x27d20b0c12502c2)))) (q (q (q (w 0x1b0c5d549f58406 0x136e35784da9757 0x282a4a8c6af12a1 0x19142a64a0b893a) (w 0x2dee3558b7a8a9b 0x2f32602c6ad1379 0x18340214bcd8c1a 0x252e2fb894a8087)) (q (w 0x27d2484c6a51211 0xc5405249f58c86 0x28be18b8a2e814b 0x2df2584c30b1611) (w 0x18344574b7d8c92 0x1e163248784915f 0x2c7a603c6a50655 0xddc5ad4b1f871a))) (q (q (w 0x302e3548b4a9813 0x2a3a606c6a90975 0x171c5804a8f8d76 0x29605780a49603) (w 0x462457c6a7115d 0x13b43494c0f808a 0x1762608c8e707fa 0x2b2a609c6a50d26)) (q (w 0x4e45064acb8d42 0x1b0c3138364941b 0x305e0198918982b 0xcea3ccc7991755) (w 0x91a60cc309044e 0x23cc4304c1b8c0a 0x804109800a983b 0x6e639881b8983f)))))) (q (q (q (q (q (w 0x1cc601b87090ec9 0x1914610c63f0891 0x3096019810e9847 0x309e38b872901cd) (w 0x267e1c581cb133d 0xd82313c62713cd 0x30a636289e78272 0x176a615c271054d)) (q (w 0x9f41af4c2d8c7e 0x1ea603a87a884fb 0x6c4617c02d021d 0x1b5416186d09863) (w 0x30d603382b09867 0xab25d1c3e91745 0x2c442f54c378f0a 0x28ae0578a2a9623))) (q (q (w 0x12b261cc0bf14b1 0x27bc1904c3b8182 0x4e436288d4987b 0x30c3d748d5871a) (w 0xc741718a5d187f 0xddc1e983cd0646 0x310e1d883369883 0x11224c4c0311311)) (q (w 0x30da622c6430c96 0x18d42e74c4793d6 0x9d461b4c49855a 0xe3446a8a1100d6) (w 0xe341ae813313d6 0x180c41148d584ea 0xb544a448238fa6 0x27ac32482ac9293)))) (q (q (q (w 0x312e4de807c9423 0xcea621c3111885 0x1c4a626c31501aa 0x313e3b482d905c2) (w 0x2dfe305820f16fd 0x1932628c09d0675 0x2d942c54c53850a 0x13142f74b658aae)) (q (w 0x31561038324898b 0xcf261ac2091869 0xa7c0b34c57844e 0x316e0da870098b3) (w 0x317635382151325 0x2d7a62fc7af0639 0x1bea5afca5d05c2 0x2212630c0370e0e))) (q (q (w 0xddc42a4c63811a 0x31961cd8ab290ab 0x912633c6af126d 0x1abc1a14c69844a) (w 0x31b6075834698d7 0x7ba637c0d1099d 0x12640054c718b76 0x31d6102821918e7)) (q (w 0x23ea61fcc3f0645 0x7241eb4c778aae 0xd0c5f7834098f3 0x2c1e1858b0697df) (w 0x54e0a9814d0b15 0xca263dc2230675 0x104c2644c7d872a 0x874068834098ff))))) (q (q (q (q (w 0x320e3a9837e9903 0x1032642c37b1095 0xe6c1e54c878042 0x24ca645c36b1913) (w 0x3041904c8d87d2 0x2f665ec87ca991f 0x113c2c64c91904a 0xff425c444f8b16)) (q (w 0x325632387e29927 0x283264bc4471921 0x137c41b449b8936 0x146628c86a2941b) (w 0x1f2a64cc01d0819 0x101c2ee4c9b975e 0x2042203c64b042e 0x14540a24c9d9182))) (q (q (w 0x283264fc16702e2 0x18c40fd4a0d892a 0x163c27e856683f7 0x1e563ca85668c63) (w 0xd02650c6bd0891 0x5fc0874ca3843a 0x20c45aa8824994b 0x329e32e807c96ab)) (q (w 0x32a636f86dd0aee 0xcc1a280d1021d 0x32b624a84bc9957 0x192e201864b0bb9) (w 0x1122657c5c50d45 0x11d42c34cb18806 0x32d646c882c9967 0x177a4b7c2d512dd)))) (q (q (q (w 0x14b42c445df9962 0x20441b48802996f 0x32e6023807c86d3 0x1f245ec2311179) (w 0x3c45094cbb838e 0x126a509c11d0246 0x70403e449b8ae6 0x85c3d34cbd83a6)) (q (w 0x118c2a24cbf8812 0x330e3608b1c9983 0x331635f85730dc9 0x46a663c0ef116d) (w 0x19e2664c03b038e 0x148c2c540938126 0x333603181709997 0x1f2a49bc9371059))) (q (q (w 0x2a21c9c7e30726 0x8345eb4ccf826a 0xc8a668c6a90656 0x3ac4714cd386ee) (w 0x3356075834491c7 0x1f2a66bc1150689 0x1bc438e4cd990fe 0x336e1b487ee8e3b)) (q (w 0x24f266ec1a10b15 0x1fba49ec3e9139e 0x101422448c19182 0x1b0c36284bf0016) (w 0x266c47887590d3e 0x332c478c8e311aa 0x200a4e7c8c10786 0x902665c82d14aa))))))))) (q (q (q (q (q (q (q (q (w 0xb6c1e84cdf85ba 0x2582670c6fb14ba 0x30fc18e4ce3835a 0x33965c887ca987f) (w 0x1f2c620c1ad1881 0x33a618780e299cf 0xc7a675c5571681 0x33b65a680e30146)) (q (w 0x23ea592c3ab1649 0x18542e74cef92a6 0xb8c4ae4cf18b72 0x113c292876899e7) (w 0x6a437d4cf58b16 0xb8c52e4cf78332 0x33e667b83d3079a 0xc7267dc68b0639))) (q (q (w 0x6ac5f34cfd8d0a 0x33f461986fa8357 0x298c1344be7987e 0xd5c1ac85b9073a) (w 0x2f1c6654a638d1a 0x33fe2ab882c99fb 0x1f2a680c0d111f5 0xc92681c3cd035a)) (q (w 0x31dc4124d0586ce 0x338c3f14d07905a 0x34261b383890f96 0x8da569c20515a5) (w 0x342e1a4835f059a 0x34361ba82dd0795 0x343e1a481f506bd 0x6d4688c72714b9)))) (q (q (q (w 0x256447d858b169a 0x296a689c3ab0aae 0xf44227858d05c6 0x19540da87169a2b) (w 0x345e59286d7079a 0x345a68cc2e107a5 0x33b4394872716be 0x2d325afc375164a)) (q (w 0x2cec38b87830e52 0x346e0d081b51a2f 0x338a68ac4131a29 0x346c68a4ce386f2) (w 0x1b5c35986b50caa 0x34562448557119a 0x1f225f3c1ab17cd 0x1f1a620c7ed1882))) (q (q (w 0x343c6854d1b8826 0x20e04181b89a17 0x29e41d58d0f848e 0xdd416e8d0d12c2) (w 0x347e0dd81669a3b 0x38a690c52d1361 0xb7455b4d238e52 0x349659d868c956f)) (q (w 0x266c3ac86970689 0x1f8c689838d0a46 0x33ac0688b5f1a2a 0x20b46658d070aae) (w 0x20d4250832f01fe 0x22141e1844e9a4f 0x194432a83ab19f6 0x2f844ce84c91312))))) (q (q (q (q (w 0x206c2ab8413175a 0x2de41234d29905a 0x20942768d289a57 0x209427687d11a4e) (w 0x349e41a8c671a4e 0x1f5a694c72719d9 0x206a693c7ef1a4e 0x2c942ab87cb17ce)) (q (w 0x209427684e11882 0x326c41a87d719ca 0x6e25f3cd270fde 0x31061e583cd05c6) (w 0x6da5f3cbe7105d 0x2f9c4084d278116 0xb361668c0097cf 0xac2600c35f0686))) (q (q (w 0x34be3238d2d93d6 0x24dc698c6af1059 0x344c29687ca926f 0xd143478ccb178e) (w 0x33ac47d80d11a2a 0x155c261832f01fe 0x2092699cbe7126e 0x34d6699882d09c2)) (q (w 0xd9c69bca031049 0x29541c588029a73 0x1f8c1c48cca9a77 0x34ec3e581ad12c2) (w 0x34e441286a90652 0x2f9c6998d350986 0x20d4408882f0fae 0x46401f800a97cf)))) (q (q (q (w 0x29c635b8a709a67 0x1b4c5e78651146d 0x19545e182e49a6b 0x113c5af86b30d6a) (w 0x132c36a86d707a2 0xd025afc5570f82 0xe8440148c39186 0x34e664d8d029787)) (q (w 0x34ee2508c6709e1 0x46465dc1bb1975 0x2f9c69ec04b1152 0x1f2c5c887ee9a7f) (w 0x155c6808d3e9a83 0x34ec2738d41105a 0x1140e381189a03 0x1ff42098be09a77))) (q (q (w 0x34fe36a86b70ff6 0x350601f88a70015 0x1dc41ba874905c9 0x163422783cd011a) (w 0x350408c819507a2 0x1b5c35986b50caa 0x2d42172c23b0daa 0x2f844ce81ab089e)) (q (w 0x6b45d686510caa 0x1f043f684130bf6 0x2d7c3e447498fd2 0x1b541e6868306ee) (w 0x1b44328877096a3 0x1f2459d8701173a 0x38c5b84b5f889e 0x29743bd872708ea)))))) (q (q (q (q (q (w 0xeac1d48b5f0e02 0x1fc2c6844f16a2 0x285c3d0819500fa 0x8ec19780ff0136) (w 0x1adc26587fc81c7 0x2dc43fe4b518d06 0x2d4436a83a10ff6 0x155c48087ec96a3)) (q (w 0x2d7a3ffcb510ffe 0x6ac59283cd0752 0x20543e481ad06ee 0x16342278c628357) (w 0xddc1d5865107a6 0x1b543688bcf035a 0x133c341848f1a36 0x6ae3a481ab0996))) (q (q (w 0x229c46181bb1a65 0x2972471c8e31a76 0x6542c683d3011a 0x229c005803f0232) (w 0x104c40d42e585ca 0x33b439382e496a3 0x1d240718c9b164a 0x6ac454832f01fe)) (q (w 0x33fc071cccb11c6 0x2f9c63384f105cb 0x238e27688248e93 0x2d7e4168b51099d) (w 0x3440798c6399fe 0x1d2668088e30e92 0x1f2471c65115d9 0x1d244084ced8376)))) (q (q (q (w 0x1a1c65185ee8e93 0x23ec4054d018992 0x11143d682ca9a83 0x162c29184bf081a) (w 0x1e840ca81e1012e 0x2c126869b142e 0x7f43778341068a 0xcac1078cfd041a)) (q (w 0x23945f384f10d52 0x8744b5424d8e92 0x1ff43fd88010597 0x93469f83a10682) (w 0x13c4354832b041e 0x9363a48be711ca 0x148c39180cf02ad 0xfb431b84bf0ee2))) (q (q (w 0x224415083e307ce 0x126444781ad024a 0x2c41587c90136 0x154c2ab88150fc2) (w 0x8341078cfd049a 0xcac1b381fd040e 0x13c425086a90652 0x239418d8be701fe)) (q (w 0x1a3c1a2424d8e92 0x2092391cbc70ddf 0x13b4665872319b2 0x1d2412688e519fe) (w 0x1f863548bda849b 0x210c192838b1995 0x210c445832a8ffb 0x3cc075882d18ee))))) (q (q (q (q (w 0x1d245f3824d01a2 0x2006353832a849b 0x328c5214cfd841e 0x1aa4195820f101e) (w 0x202c40384f10826 0x34f45e487c4901f 0x12c2ab8119032a 0x202c40784ed1012)) (q (w 0x9343a48be711ca 0x35043f08808901f 0x3cc075880b0aae 0x1d24126880f01a2) (w 0x1ccc116424d97ce 0x34ec67647338dea 0x22416c81b88e93 0x20ba404c3cd0796))) (q (q (w 0x195a126c835049a 0xdd44b0480f8f46 0x2f9e4b087d69793 0xd82651c9011005) (w 0x154c5534ced9756 0xf046948a5c99ff 0x91a694c3ab05c6 0x238c4424d3d8bfa)) (q (w 0x149469e8b791a2e 0xea46898d290a56 0x23ec2448d150756 0x238e3eb8ceb0aae) (w 0x272a689c2e30df5 0xb745e48247032a 0x23c24e5c5fd0fc6 0xe340a388251922)))) (q (q (q (w 0x23c612689cb13b2 0x16324e5c6a517f1 0xde44b04bf9811a 0x345e22b8b929a2b) (w 0x20b2608c6091821 0x1c8a471c82511c6 0x23ec391ccd901a2 0x1fbc633882d0aae)) (q (w 0x3fc63388e3104a 0x319c66548e3865e 0xc8a471c8e319b3 0xd9c4e74d2986ea) (w 0x132c3418cfb119a 0x155c25088f101a2 0x23c63f78c67105a 0x23c64788ce70fdd))) (q (q (w 0x1aa41948bc71a11 0x238e47187d711e2 0x23c61fe86090861 0x238e40888e319b1) (w 0x20e622788391109 0x30fc4e7ca7919f1 0x238c4174cd986ee 0x339e0998d1e91c7)) (q (w 0x1aa467ccbc70f95 0x1f8a684c82519f7 0x5fc2654d1f8712 0x265e07989969a7f) (w 0x102a680cc6f1a01 0x22fc5be89d3007e 0x47a6a0c20b0c16 0x33540054d4381d6))))))) (q (q (q (q (q (q (w 0x22f421b84011a8b 0x34026a3c04b0c1a 0x35262fd84130aae 0x1f1c68d85fb1a01) (w 0xff430684369a37 0x104c6804d4b8096 0x33944124d4d8bf6 0x341a6a7c7ef19cb)) (q (w 0x71c6254d5181a2 0x354e1a280ef0246 0x3bc6a980451895 0x312e471824d068a) (w 0x319c6a8824d023d 0x1f40dd811c9aa3 0x12c63180d11152 0x238c1268d51008a))) (q (q (w 0x22cc6654c6398ce 0x12ec091816502be 0x2c020afc69b0d1e 0xcfc3ff800b03fe) (w 0x32c417280d101d6 0x57c01f804b17ae 0x318c25d84bd0a76 0x934625868f0d36)) (q (w 0x25720afcc6711c6 0x7842c6844f00fe 0x6ac20d8123032a 0xeac08f80d101de) (w 0x1fbc64d8d030752 0x2d7a0d5c82d0aae 0x6ac02580e301a2 0x57c6a7882d0aae)))) (q (q (q (w 0x2044471824d18ce 0x352440c40e3905e 0x350c3fe415f9056 0x87442182528357) (w 0x47c48680eb12d6 0x21fc40942e59716 0x155c0d582e50f8e 0x57e305815f105a)) (q (w 0xd120d5c0d1023d 0xcfe48682e581de 0x57c19f884304b9 0x105c4cb80e31a86) (w 0x26b20afc24d11c6 0x205c41484130356 0x9344cb815f1042 0x2f1c68d415f882e))) (q (q (w 0x204c52a887f0ff6 0x1a3c6988d490aae 0x57e071815f105e 0xcfc22f820d04b9) (w 0x10640d5cd470c1e 0x93447180e318ce 0x1004005433f82be 0x350c21b845f117a)) (q (w 0x1abc20c8bfd0c1e 0x38c0af833f0d1e 0x350c3f0824d11c6 0x57e07188e3049a) (w 0x238c0af80451381 0x10de3478bda867f 0xca40c3815d03c1 0x10dc07580a9023a))))) (q (q (q (q (w 0x93419f868f0d36 0x238c0af804501c6 0x83c6398bd682bb 0xfc354832b03fa) (w 0x6ac403415f8096 0x106440585571a9a 0x38c0ae880d18ce 0x350c21b824d11c6)) (q (w 0x6ae07188e3049a 0x352440586af132d 0x6ac0258807082e 0x57440688e3049a) (w 0x57c6a187e082bb 0x238c071815d0357 0x20ca071c835049a 0xc3c5a4415d9496))) (q (q (w 0x93618e8323061a 0xcfe186830f0199 0x12f221bc6f71711 0x333a3e3cbd70042) (w 0x89c66f47fb893a 0x1c5c17182408ffb 0x156c3ffc0e50e52 0x20fc18a88f30caa)) (q (w 0x202e113886118ae 0x202a406cad30659 0x1b5a405c5fd074e 0x1a7c05448178bd2) (w 0x17b2410c135163a 0x3302414c68d0d9a 0x5c40b380230a2a 0x2354005483380ce)))) (q (q (q (w 0x265e1f885d091c7 0x1f8c5a4c36b1005 0x2fe60448bf896bf 0xc540c086550ffd) (w 0x218460e8c57107e 0x27223ffc3a7044e 0x17f460e8c57107a 0x11642e949c9844e)) (q (w 0x312e1f7894d183b 0x32a631c44d0955 0x206a390c0050e42 0x3b43fd4cc18c0e) (w 0x162c69385868ff7 0x333e00f840c9997 0x20b266fccb1097d 0x178c3694d0389c2))) (q (q (w 0x316e0d08c5a8bc7 0xf2a68dc0c712e9 0xf42693c2dd06f2 0x25aa6a1c2e30352) (w 0x110431e4d47844e 0x281444883ef0883 0x3546006800a9a9f 0xcb26a9c72501c9)) (q (w 0x2c6457a4d558426 0x1acc3658b109633 0x6d417083d09623 0x1b4c69a86511a9e) (w 0x22441f483ef1622 0x2c462db85f50aa6 0xcda6abc08d0e81 0x2c1615a82b9160a)))))) (q (q (q (q (q (w 0x346a6acc2271401 0x10442694d1b8a5a 0x89c2fe85f110ce 0x4d41b1844889a7) (w 0x122424680e49ab7 0xe9c4e4880a9abb 0x38c3eb80ff0fee 0x357e22884409017)) (q (w 0x1a0c19b88170991 0xe9c57a88178d0a 0x202c4084af58aae 0x17fc2098b769017) (w 0x17f44e487fe96ef 0x307c19647ff874e 0x202e405882e9393 0x317a6b0c3750639))) (q (q (w 0x1b524b9c9730192 0x25cc29585851676 0xf3416c82e10df6 0x25ce1ba8b250796) (w 0x358e0d683790799 0x4543a482e91855 0x47c0258a0885d3 0x5c2f1474981da)) (q (w 0x1c7c38b80cb0582 0x27407287250e52 0x1ca416087168197 0x12b43418d5d0da6) (w 0x17a419b40cb8196 0x155c67586d711e6 0x2342c745e3874e 0x355a38fc1b507a2)))) (q (q (q (w 0xae46ab4d65856a 0x33726abc3d10b1e 0xfc43904cdd8ab6 0x1a2c18984ad0956) (w 0xcdc06583388e43 0xf446b2858e8197 0x337419b80cb035a 0x32c6b183a70e3e)) (q (w 0xe9c57a8cdd0e3e 0x3596300893c8197 0x30aa4b1c5f512c5 0x6ec1e8807d05aa) (w 0x82441941bb832a 0x238e3fd88e29857 0x25ce1d389730fc5 0x25cc6518c2b11c5))) (q (q (w 0x178c4164c2b8f96 0x8241748c2a8bc7 0x328c471803f00ce 0xba63e589730bc6) (w 0x206c615ca4b1061 0xc943f7820f1acf 0x31543f74d698fde 0x178c2738d689ad7)) (q (w 0xba640887f705d2 0xe9c1e683790fc5 0x2d1c6b545e3835a 0x20442f183a7035a) (w 0x2a174c2e90fee 0x47c0fe820d01da 0x1fbc02583250bc7 0x20ca5a3c9731ad2))))) (q (q (q (q (w 0x19c1048cc90376 0x2c5c47180d1007e 0x35ac1d38d391946 0x20b20ddc7f7168e) (w 0x1fdc0dd883395ea 0x202c071881105d2 0x25cc1c68ca28377 0x32a174c7f719ca)) (q (w 0x200c58c83110b0a 0xf340d687cb0716 0xd9c3fb87ef074e 0x204407f823b05d2) (w 0x20940dd880b01c6 0x57e0af81228197 0x6ee195820f19a1 0x6ea174c18b0af9))) (q (q (w 0x1fda471c7e10932 0x25ce27088339066 0x23f41748c9702dd 0x2c5c068811b1412) (w 0x824033802307fe 0x23543fd800b007e 0xddc64d8c9d06d2 0x1fdc4d984a106ce)) (q (w 0x32c07189731016 0x8e07188330fde 0x152428787490fc1 0x57c2318a0302ca) (w 0x138424a84bd0976 0x1aa45ee411b8d52 0x5961b38a0282bf 0x38c011811b1065)))) (q (q (q (w 0x1c62011c0cb1016 0x8c40840cb8dfe 0xae453b81b88047 0x20ba071c3cd0112) (w 0x30fc68940238046 0x31d425e411b87a6 0x1c8442480a88413 0x337a174c09b026a)) (q (w 0x118e34f86c50d86 0x2d8a011c0231069 0x1eda38ccb27189e 0x5c54b8ba5016a) (w 0x180c61e85d30b9e 0x202e22a8c1c8e43 0x20ce35a85530da9 0x212636986150ed5))) (q (q (w 0xe40388a7d16f1 0xfc437a87050e4a 0xc341878c8d1266 0x33ac52f40718d16) (w 0xfd4211841f0b1a 0x1bd437887250eb6 0xc3418789330026 0x297442448fd8d16)) (q (w 0x1c8401680270f5e 0x14ac34288fd00e2 0x251445689d50642 0x30453581b30222) (w 0x209401187bb105e 0x1c861f784b280e3 0x552424c52312e9 0x1234096405380a6)))))))) (q (q (q (q (q (q (q (w 0x9c08848fd8916 0x1d6417f886492e7 0x124c34648658d3a 0xfc43d74a5f8f5e) (w 0xdfe3a7837e94fb 0x11d401c87090ef5 0x4440438aa10846 0x17b2384c4b30b1e)) (q (w 0x1dec659474f857e 0x204257ac701146e 0x26d4255407180e2 0x1b5c30a8d5e936b) (w 0x2814588828f0b1a 0x1c22588c3cd19fe 0x1c2644a81110026 0x90c07380bf1445))) (q (q (w 0x2c5e55c8111021e 0x12ac5b6868712e1 0x10aa58cc5fd0966 0xcc3038bb70952) (w 0x2d1e16e8c1a964f 0x1da438886b30ca5 0x2d8e23a87750ee6 0x1dc2302c6051279)) (q (w 0x1acc35a83810ea6 0x29a412b47538d6e 0x1a0c631875294d3 0x113420a8b1896f3) (w 0x2c5a58cc71316c6 0x181c52383810c36 0x1c9c3a68b190066 0xae467087130ec2)))) (q (q (q (w 0xf345bc86d31aae 0x337438f8cff07a2 0x6cc2c585570b1e 0x4442118b62962f) (w 0x1c7c05d88951542 0x33fc58b8cdd0b1e 0xcc23a4aa18366 0x2c5e380877b0e82)) (q (w 0x12ac345868703dd 0x8f421e844d04d6 0xf4c5b68741162e 0x39c1c08945021e) (w 0x1c4c39387510e7e 0xe9c52e871700ea 0x28ac1d483ab0742 0x6cc2c585570b1e))) (q (q (w 0xe043a6872484d7 0x23408783d301ce 0xe841d3826b010e 0x155c2c78a2b0756) (w 0x3442135c1b30b16 0x42c08880e7010e 0x163c2ab826b0176 0xe9c0d98a2b0b16)) (q (w 0x7ac346426b8756 0x90c4428b6d0c36 0x11d458b86d10c0e 0x1c4c292852b0b06) (w 0x10f625287010ef6 0x2d0a252c0a30d19 0x14cc4bc400f801e 0x1ad469e81070a67))))) (q (q (q (q (w 0x160e36a86830d66 0x186e550852b0ea5 0x34d2392c4510b1d 0x186c36a8aa10a56) (w 0x186e42c8b2d05c6 0x1f5c30d852d1541 0x1f5c16e8b2c8c37 0x1c43dd861b0e7f)) (q (w 0x2d8459d461b8046 0x1a5c4c847538ea6 0x30c43ac823f01a2 0x1d4438b807f005a) (w 0x11d211fc3c10702 0x10f6295843d1272 0x854304886510bd 0x8563f18831192a))) (q (q (w 0x251434680a301cd 0x16e42e884a90946 0x206c2ab82150c06 0x1dec21e8b270b1a) (w 0x297444287010e4e 0x1d4c11f8b6107a6 0x1fdc401852b0a4a 0xe9c3f187cb04d6)) (q (w 0x6cc1d483ab0742 0x39c6128474842b 0x297438087270ef6 0x8fe1d483ab074e) (w 0x1f5c10a852d04d5 0xa5412f835e842b 0x112c22884531756 0x163c2c58557047e)))) (q (q (q (w 0x8fe16e81b31456 0x9ae0198607048d 0x81400580f71041 0x1fdc41883250432) (w 0xa543018ac2852b 0x11d42c68557105a 0x1dec11f852b1492 0x6cc1d483ab0e02)) (q (w 0x8fe1d383a11006 0x9ac11f802d1a79 0xf4c1b383790f96 0x8543eb82dd0366) (w 0x1c43f7861b0f76 0x81c68242158046 0x255c5888830847f 0x6cc1e6836707a2))) (q (q (w 0xe2c19242958f76 0x2ec106843d8f96 0x34407b89450016 0x114e35783451256) (w 0x20b468385570e45 0x1eec3fb880308a6 0x85414a83a70742 0x1c601180710fde)) (q (w 0x85624e80f709a9 0x34ba14ac6470cfd 0x2fc4b9461b842e 0xefc25080708e47) (w 0x7c20540718d92 0x1dee38180388ea7 0x1c4a42fc20511c1 0xae43a04865835e)))))) (q (q (q (q (q (w 0x1c6038882e91c3 0x255e07586ef0651 0x4ba4b9cd1f1005 0x48a4c8c50b091a) (w 0x2a864e0804503aa 0x22a412588710231 0x206a588c0eb0682 0x20c410e84ef12d6)) (q (w 0x1a3c35383431542 0x1f5c633882d0656 0x834588800a9543 0x17c2588c7d703fa) (w 0x35342fd84130d9e 0x2c663678b38962f 0x2c9e6a685fb0826 0x2efa596c48918fd))) (q (q (w 0x10444934b63840e 0x1abc07989df068e 0x224e3078892868f 0xb841e749278832) (w 0x1b2e36585ea96f3 0x206c277804b1125 0x6a45bc48938832 0xfbc2554b7986f2)) (q (w 0x18d45024bbf8a62 0x26b42b08ce897bb 0x12241978d010d1a 0x1a043658d00983b) (w 0x1ca439b822c8d97 0x30745218bcf061a 0x104c244832f0d1a 0x8cc43847378b6e)))) (q (q (q (w 0x1140914bcf8242 0x313e0788120983b 0x974164890d10e2 0x183c02584ef04b2) (w 0x21c60e5812284b3 0x1f2631c23104a9 0x2ee6307890d1772 0x31d607a81310151)) (q (w 0x24345dc823304a9 0xa400c4bb98c1e 0x15040b8401980aa 0xf340bb8c4080ab) (w 0x1b0c2244c8d94f2 0x14e42a08cb39ab6 0x2eac4f384489993 0x3346019824493cf))) (q (q (w 0x337e09a8cc902d5 0x2a4a0b6c84502d9 0x5dc0dc4a93833a 0x3386109899282ef) (w 0x246a01dc03b0131 0x18645774ce585ba 0x6744324aef8ba2 0x33a664686d490cb)) (q (w 0x24d64f385411269 0x33ae3e5838b13ae 0x1f8c4ec838d1269 0x1eec68e89358396) (w 0xc82680c7cb0b02 0xf0c52e87230f5e 0x34040608917156a 0x1a0c2994d0799b2))))) (q (q (q (q (w 0x21c2299c6b30d6a 0x2a0c44248718096 0x320458b4a83950a 0x347c1924b27964e) (w 0x34463f182071903 0x42a438c4ef10e1 0x2cea689c1a50176 0x2bf419c4d1d8f06)) (q (w 0x34763418d1c9a5f 0x1f269ac1a907a5 0x107c01b4d3981f2 0x2d344a689ad048e) (w 0x1c9c38380c5029e 0xc7e187831e829f 0x1a1c2584b4d816a 0x333e2338cce8963))) (q (q (w 0x325a69ec38f18a9 0x1aac6624c978942 0x336e1df8cda998b 0x85242fc6a710bd) (w 0x74c60742158d5e 0x12d635284b4981f 0x3322659c38d1965 0x17e46ac4cc9871a)) (q (w 0x337e1c68cde9aaf 0x3a654c6ad1951 0x36c5b9400f8102 0x6ee35481ba8103) (w 0x58200cc3ed0031 0x1dc14e416182c6 0x46e1bb811a82c7 0x238a14ec6ad1381)))) (q (q (q (w 0x2dc00c48e38d52 0x2de22181628033 0xf341e5808902ed 0x5e4479833882c7) (w 0x1a1419c417782fa 0x17220bec17314ee 0x309a0fcc62f03f2 0x1eea0bcc1790142)) (q (w 0xda317c82d01e6 0x345452582470352 0x17f42db899705ba 0xc944ab8c1e96e7) (w 0x27964f2881a92af 0x255a6acca4b1035 0x353a4abc7e31a3e 0x1bdc3288a910916))) (q (q (w 0x200c1d08ab90da6 0x1c1c4cb8b7312ae 0x17f441889cf0b6e 0x1c1c5b98d4e9ab7) (w 0x1acc35a8831139e 0xe2c3e54b739ab6 0x1a3c3488c009ab7 0x356c6b4c7cb178e)) (q (w 0x33a26b5cb730476 0x1c42c08d6b1786 0x1a3c6004d6b96e6 0x200c5e3838b1adb) (w 0x35ac35886b70f96 0x27925b9c23b16e6 0x1b442f5854f0826 0x14a444285bd0ca2))))))) (q (q (q (q (q (q (w 0x53c3c189590a46 0x6a4633882d0912 0x349c68a83ab032a 0x27962fe807105ba) (w 0x273c4f28b4b0fc5 0x27965b986a714f2 0x20b4298814f12b1 0xeac0d48c671676)) (q (w 0x1f8c16e8d271a2a 0x1adc40189cf18ba 0x2dcc53c85fd13ca 0x273e3538cf8829f) (w 0x1f7416e8d0f12c1 0xeac1d087c318fa 0x16044e78ce914f2 0x200a3e1c6a700e2))) (q (q (w 0x1adc3e587dd978e 0x2dcc353814f0f86 0x255c401414f8bfa 0xd1a3e1c36d06f2) (w 0xd9c6b4434789ca 0x27961b38ade939f 0x353c1a3855d1059 0x1b4c36a86510a9e)) (q (w 0x20c41d08aab0b6e 0x8ec03889cf1006 0xd1e2fe87c313ca 0x1f2c4018d6d178d) (w 0x1f0c1a386b10d6e 0x53e11d814f06ce 0xd1e0388b111541 0x1f0e2fd85f51031)))) (q (q (q (w 0x53e3dd814f068d 0xb741a3cb130481 0x2a8610c832a939f 0x2c46025803f17ad) (w 0x14ee2a1853b1965 0x1b2e20986cb0e6d 0x348a39bc6cf0bd5 0x3bc46e4b4b800a)) (q (w 0x1042008b0c91bb 0x319c49340418c12 0x2a493c4ef0096 0xb8c69a40218042) (w 0x2dce20484b8961b 0xaaa5e3c1c31719 0x33a6667840d08ca 0x2b52616c5c31859))) (q (q (w 0x12e256ac47b0c92 0x307c3f14cf9999e 0x348e24c8bd69a1f 0x30a44f387851249) (w 0x353e3628cb09a6b 0x11da6b4c6450bb1 0x5b26b5c7110ee6 0x281a0b6c27100d6)) (q (w 0x19142ee4a078d86 0x35be188896c9adb 0xe261c583890f7d 0xe243e0838d0fb5) (w 0x113c5e2858c8713 0xfe61fc84488fb7 0x10544b844b7896e 0x1834107889a92e3))))) (q (q (q (q (w 0x16342278474978b 0x8ac11489769ae3 0x53a6b9c3370672 0xe9c41287f7074e) (w 0x319c365882c9aeb 0x17d440d87ef1a0e 0x35d41d087bb1006 0x104c39b8d4c9aef)) (q (w 0x17d4633881f0b6e 0x1fdc6bb87b71026 0x337c5684737874e 0x326c0e588d502e2) (w 0x1cde39b883095a3 0x341a6bbc04b1171 0x249c6bcc7d70c06 0x1fdc1d087ef1006))) (q (q (w 0x249c4114d7b874e 0x33641268b809047 0x208c49387d3049b 0xe9c6bd87f30fd6) (w 0x1cde6ba87370f76 0x336c3f78ad11181 0x1eec6ba873706ce 0x1eda39bc831077e)) (q (w 0x1b241df802300e2 0xfa44a689368fd7 0x1fac39b85231036 0x35e43f747378f76) (w 0x1fac39b89271aea 0x20c41d088030f76 0x1cde41283a70fee 0x1fce3f7832f029d)))) (q (q (q (w 0x206c66c89270fad 0x1fcc0638377170e 0x208e3dd87eb1062 0x24d668689350f95) (w 0x249c41686cb1035 0x24d42fa87d718ce 0x1eec39b87eb0fe6 0x38c36946cb9046)) (q (w 0xda41e588030d6e 0x16041df86cb0fe6 0x20c441187370fd6 0x1b2e307867c81c7) (w 0x1fda411c0c719a5 0x5f462049358ffe 0x1fda53cca79079a 0x23144204ad181c6))) (q (q (w 0x183c02582590e92 0x292c40d889309de 0x96636a854f05aa 0x2cec1f786390b99) (w 0x66412c87498d02 0xf2c1e687ef05b2 0x9661bc8b791366 0x6a40cc8b050e81)) (q (w 0x1fba0d4c3cb079a 0xd9c62a884186ee 0x1f5c12c87e30352 0x2d8c3f141a98bea) (w 0x26cc3f7817d1012 0x16043eb83cd0f96 0x21c445c87be84b3 0xba23dfc04b0c1e)))))) (q (q (q (q (q (w 0x7f4005899f0a46 0xca41928695041a 0xdd41b588c11006 0xba63e58367050a) (w 0x23421b5ccdf0015 0x12c3f7879301a2 0xba46ac87cb0f7e 0x1fac0d482590fae)) (q (w 0x1cdc07189350f76 0x38e412883115a2 0xa820d4c60f1aed 0xfec6b642598512) (w 0xba606483228513 0x249c4168b271035 0x350234ac7f718ce 0xe9c34a4737871a))) (q (q (w 0x2f3a34ac7bb0fd6 0x2434005825b01d6 0x1040258bc7117a 0x24da020c60b09de) (w 0x6e40b1817311f6 0x1fca0b1c3cd0b02 0xb640b18cf7187e 0x1fac1e583cd05c2)) (q (w 0x1fba0b1c6950f76 0x58c3fb89b319fa 0x8745b3416381c6 0x6a444b87f70fde) (w 0x10617c804b0082 0x23e406387370f95 0x182c10589d307c6 0x5cc62e87ee82e7)))) (q (q (q (w 0x1b4c53b88e082e7 0x2240b988030d6e 0x1f8c02083cb079a 0x1fac11d869502c6) (w 0x3402020c7bb01c6 0x200c6ba87ef0bfa 0xb743f58aab0796 0x349a0b1c0410fae)) (q (w 0x58c66c87ef1aea 0xdaa0b1c0410fae 0x34044f385f3080e 0x1fbc4ec838d11aa) (w 0x38c1d08d751006 0x1fac3dd87cb0396 0x53c18e87ee82e7 0x29e464687f711e6))) (q (q (w 0x1f5c3f5858102e6 0x58e0b187e30082 0x53e3ff814f0fed 0x53c3f78cd902c5) (w 0x1d4a020c0410fae 0xac44e9814f88ce 0x182c323820b05f2 0x58e1b387d71182)) (q (w 0x5ce5af836715c1 0x6e634e854d1755 0x2f4a1b5cb150fc5 0x2b545d58759039e) (w 0x1a2c09a893307c6 0x25d4190800b0a46 0x30446a8367042e 0x20b42918a0a880f))))) (q (q (q (q (w 0x2264259800b1966 0x274c1f1840107f6 0x158a233c8d50c12 0xf1c36986d515ba) (w 0xcc49c8d07033a 0x101c233881b0c0e 0x1fbc0608ab50a66 0x336c03885810f96)) (q (w 0x32ca203c9e51182 0x10041fd800b1852 0x1f0446a860913a6 0x3042338c9a8d2b) (w 0x58c3eb820b0d2a 0x336c4608841080e 0x1c425083bf13ca 0x1854557440786ce))) (q (q (w 0x30f436986d50946 0x341c0bd853312ea 0x20c43f786030182 0x336c20380710b02) (w 0xd740b68a0e88cf 0x2c09a8cc91852 0x5b646a82f9186a 0x326c0b68c290f09)) (q (w 0xefc46087d70fde 0x336c233836700e2 0x84c696416d9082 0x1ac659446780ce) (w 0x1ac67644a397ca 0x119c005469582de 0x235434a8133026a 0x316239bc16d06ce)))) (q (q (q (w 0x1a44138832d108a 0xaba3a9c8df06ba 0x307c005827900ce 0x150466488d50892) (w 0xd9c03887370a72 0x4e434a42af82da 0x190432484490a72 0xabe1b38071055e)) (q (w 0x23821b1c6c306c5 0xabc3e54737950a 0xd843488328855f 0x12923acc36702da) (w 0x1bdc08585b7091a 0xea43898a5d16da 0x122c44244a58756 0x18840f586390d1a))) (q (q (w 0xf0c3a484a50b76 0x2b0c61c83ab0752 0x180c123802d0482 0x2ac42b1474985ba) (w 0x14cc0ce85830da6 0xb43a48aad07a2 0x160430182dd048e 0x9f4224458380e2)) (q (w 0x1a4402e806900fa 0x1f5c4218d0484fb 0x4d441887e30b06 0xabc0b684070eb2) (w 0x85420c42af8f96 0x11fc33d85a70866 0x10ce0248098842b 0x2a6a2c1c7850cf5)))))))))) (q (q (q (q (w 0x312c4a6855d07d2 0x1fdc07b882d0912 0x276c05480d111de 0xa9414f84490c26) (w 0x59c29185390a82 0x200c35b84a10b82 0x169e04d87d70c06 0x43c26383b5184d)) (q (w 0xed61f48033084e 0xa94035840f0429 0x14e42d18582842b 0x206c23f821502de) (w 0xb8c51487f7076a 0x6fc1e8804d13d6 0x26c2d38195039e 0xc9460f82131562))) (q (q (w 0xd9c03884a101fe 0x1b4c3278b5f02da 0x1adc1d086d50a9e 0x180c61c82af1006) (w 0x315420388310fae 0xabc5af836702da 0x5be682816c809b 0x1bfc1f7879f0c79)) (q (w 0xc5c4f786130ba2 0x15040b084490d12 0x58609b809b050a 0x1a2423d8a4d08d9) (w 0x97c139835b0892 0x5240ad8845055a 0x27ac3018c3902c2 0x4dc09887d70f0a)))) (q (q (w 0x4940b78c1f040e 0x200c1d086b7009a 0x128407f8b5f1062 0x5b4203836700e2) (w 0x2a0a026c7cb055e 0x2ad436986d519e2 0x4c6301894107de 0x1acc35a84410b9d)) (w 0x25041f781310d02 0x6941bc83d105b6 0x13441886030176 0x131880e))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220454363217924),(7,2804112281281264459785),(12,3726571090403085459461),(16,108312969625746),(17,139653010686105),(29,62870636594534725597626501),(32,7821991491139132686360),(33,8449545644995675234437),(38,4685855836428774375449),(41,18135547645317204219691025),(42,8301958174457740894348),(54,995381289220677764),(56,123153825833025),(58,222654191878160),(64,436896994691325960),(65,29015916919841163728584713),(72,900812295256481924),(73,8781713156152967176329),(74,97318457319582),(82,382836206641291283),(91,5071117445933608440931238286598277),(101,27204004159657835187290116),(102,25388696716618210033680388),(105,382823562593116179),(107,26295833830209098598187012),(113,1026937271796375576),(116,720663361822548104),(141,19647000130797662296588317),(152,38386531012025071654215705),(164,8117522257818525302825),(167,116561655931021),(169,436900844995321877),(172,125236539970805682994354307221482377445380),(174,1144039658134085705),(175,117112149811369),(177,69218825493243658984988712),(178,14295670845),(182,6641399870421721391129),(185,1031426581396463677),(187,571991241227755547),(188,3173083200348500451344),(189,3837377677627759173657),(190,571991241227771935),(203,140754603065439),(212,905323042515001497),(213,7969952807180618244249),(219,19344510362924130330935312),(220,1130537662258159803),(221,7969952822025300385961),(239,1008911880453062808),(242,25993897523213369436422148),(252,15302680747),(253,9261323995170582331555),(260,73752924578172769286922405),(273,16624242828372074685399044),(279,70124191579785292424700040),(287,99517413531709),(294,2576123541720409793979214482186264),(300,454903697827536939),(309,40135395975193),(310,737830399441419373901708017676),(318,606656512643823363707657887877),(324,1044961021390299300),(329,663553996715348162934523166724),(330,9445777926760881848493),(334,1148518521636069520),(336,7248584777),(345,1153061709118423223),(357,91815999627337),(358,11476992167),(370,135252212441241),(372,46733271146501),(373,7121285486199130292377),(379,97318390276254),(381,106114751766686),(399,32988905766931),(415,25389397796478001650769924),(419,1107986120626798633),(425,1148552060566462679),(433,1058449279075852442),(436,105565599014965),(437,1098981125563686956),(447,14610109570293113913372),(452,851283137400242204),(457,106115556016156),(470,1783460091014864912),(478,38083487868852574695440400),(508,1053962173867958469),(515,8449180789645257449497),(537,62871559003804802212831372),(539,240188175239725358164438302724),(542,102816485244956),(544,490950639540076588),(551,53332622811168),(553,4361181109674836603257107943792665),(557,12027745564301715898406),(559,574473094970082794893887996036),(561,9261364529220120387771),(563,71333560148281487013421189),(565,8154384221869138354346),(585,14647120165776485146642),(589,9408830389920846012573),(591,619044377583625478490983923858),(593,8117549279966917795987),(594,172883715171506298829322322729405444653060),(595,18740379571077383293370372),(600,445906946349367316),(602,8560320693827207323812),(603,604185469449262325870014120137),(604,120960776315076),(608,106115020128413),(610,3837364167929395200023),(617,8191327264451435356201),(620,1044961020786090153),(621,999917328065290387),(644,10404391516031340994578),(652,9076897086833958805714),(665,4686026990258655297556),(669,8154420250116200046739),(675,123160135106716),(677,995415378645057565),(678,1099004218328064201),(689,237713202667162534831567568912),(690,14462814860124271362078),(736,8117522257819062239384),(750,1062977070777794724),(751,604185469892033728732838142116),(752,9003074083389556687011),(753,65289927174386122902151304),(770,454914145604149289),(781,8449455557607280443525),(784,59380608049187),(787,130307900014779),(791,100615448084504),(792,866596112242180292797012377630),(805,8560320691627646886052),(809,572024230066503727),(841,124809067012292),(842,8117414171978096681114),(869,9445804936813304217769),(880,140754603065566),(881,391859901724811289),(887,16443170966),(888,213857293451268),(889,213862125879372),(890,216056316706820),(891,218255339962372),(892,1697253593662491852804),(893,217706389553168),(894,220459195646028),(895,224852409729028),(896,224853215133712),(899,3252489),(900,240188176051341563911299342356),(902,3219725),(904,213858098855952),(905,215507366297616),(906,14757800630218742456338),(907,220455168622608),(908,262472608100382515613655293997),(909,272378244330042828436545978384),(910,152284642295812),(911,436899745752399889),(912,454914145604182036),(913,382828510462550021),(914,490945691871977504),(915,3252503),(917,3350807),(918,3219739),(920,12064494896574430781444),(921,16322195845417702990692356),(922,3252519),(923,2251582694259652187147698866126864),(924,3350823),(925,3219755),(926,16443154532),(927,6198542893668553302041),(928,1807988108998335512592),(931,14905257468874591666192),(934,3219773),(935,495453140192583727),(937,68009014171367253600346266),(939,38083524784860919274651664),(942,3252549),(944,3252551),(945,3285319),(947,131403519107230),(948,216061149134924),(949,217710416576588),(950,191871893323852),(951,3187039),(952,224307486343244),(956,69822948237353),(957,14314997682363089100804),(958,3187055),(959,3219805),(960,3219821),(961,46734747738132),(962,15906586797),(965,986391133604241540),(970,15053110669932885622814),(972,138003206545595),(976,959369535638675603),(979,8707894651364685938852),(980,201763470950416),(981,6571802793738510381642197017845764),(982,1099008615502201037),(983,218256615301124),(993,15302459497),(995,73752887684684622807498917),(1000,13423149161),(1005,14315110302044345597968),(1006,134152566579258),(1008,117110136447122),(1021,968376734759198867),(1022,468410099065790505),(1024,15369412772),(1026,34088551882793),(1029,57181383401549),(1030,1099004215777730706),(1031,1765480330611736622),(1035,4686026989159278166071),(1040,846779544820170899),(1041,46733606690845),(1044,38387232136929655570972710),(1049,69825498669118),(1051,8449599696438547857609),(1052,2150175606767665130307527192584208),(1053,391858252256043033),(1054,54429986775078),(1055,495453137776599081),(1056,98960409075741),(1057,99517145063570),(1058,123706736386205),(1059,3911115109376611991556),(1060,121501739556884),(1061,32989040254996),(1062,4027015221),(1063,1866127774364896639550436046700560),(1064,9445795941156773986449),(1065,7248584745),(1066,436884902144024605),(1067,9445746397716004733073),(1068,436884902144081945),(1069,584378427639960483573290868876),(1070,32989308690452),(1071,1062977070777671843),(1072,34088551858217),(1073,12215214247),(1074,1765446791144415257),(1075,495453137306697750),(1076,1126003273486295197),(1077,21762362033678585266511876),(1078,75318694191126),(1079,97313758715942),(1081,1098999269854716051),(1082,9076798002144061595846),(1083,495453140192518185),(1084,9076798002144061595798),(1085,103915995889692),(1086,572010485164728352),(1087,436900846606229533),(1088,9076770979996407218326),(1089,1098997070630109253),(1090,3911115109377417396240),(1091,1004422574141300882),(1092,9445804950007913652393),(1093,16443154516),(1094,959377231817392264),(1095,117108324352147),(1096,827460),(1098,436895897662758932),(1100,47834460618772),(1101,8560320693277451428004),(1102,1098999270056067285),(1103,102258675392541),(1104,1098981675319500963),(1105,106114751733918),(1106,8560158545546373832840),(1107,100616656674966),(1108,100617059377302),(1109,34088551882790),(1110,3691421716),(1111,8449626716386239094953),(1112,8560320698775009566884),(1113,135802304028826),(1114,846779546565034134),(1115,17114259606),(1117,1098981675319533731),(1119,125905692598408),(1120,98967589756989),(1121,824251651145777296),(1122,1044931881915932808),(1123,124809335472341),(1124,192967377928208),(1125,1126003273486311583),(1126,572024229395619902),(1127,16845856894),(1129,6936818029511867621431),(1130,102815948365981),(1131,9445881507353758081174),(1132,1153061709118447831),(1133,3837107435808707764245),(1134,67102282895142189979115673),(1135,1126002723327942810),(1137,972894630923641001),(1138,14429905046),(1139,8707908163813708046537),(1140,1098995421161226333),(1141,1126003273486426285),(1142,120409476784285),(1143,69822948237334),(1144,8449581680390435315910),(1145,69825297104947),(1146,4685752250888431747114),(1147,46733808001044),(1149,51682885672982),(1150,10404346509172259651611),(1151,35738288791561),(1152,4362559541),(1153,12953460894),(1154,73752592536779443454714057),(1155,8560248627436069265541),(1156,8707921674611717644457),(1157,1099007517265797316),(1158,11879653534),(1159,824254399589310608),(1160,73752924596188818204934349),(1161,1098984424501321892),(1162,1153027618821578897),(1163,46733271146521),(1164,40135865737224),(1165,55529028583465),(1166,3959857197),(1167,67627213717605),(1168,328785314464317460),(1169,128655344099495),(1170,71334187369106840803901597),(1172,292768064599334953),(1173,135252212523171),(1174,9445795929614049476777),(1175,53198971810228306418278551),(1176,9076798001593970131094),(1179,12282175574),(1180,328785314934104084),(1181,3578997135614385790996),(1182,468429892758446153),(1183,1004356049392238624),(1184,468429892288544788),(1185,3726679198787327729689),(1186,436884899660742676),(1187,7969714099902524817449),(1188,97317987090473),(1189,59380406591561),(1190,50583374045252),(1191,292768064599203865),(1192,118209782268051),(1193,16510279703),(1194,3579051196402905620505),(1195,842273747780182060),(1196,50583374045204),(1197,436884902009765917),(1198,2988714853098133372944),(1199,1004422576154566802),(1200,292766964148150304),(1201,7382802502),(1202,125907034874029),(1203,1153051260939010159),(1204,436899746758762521),(1205,55531176271910),(1206,391847256133091353),(1207,797228950245154824),(1208,98531291662759656639766563),(1209,103915996004396),(1210,50583239565332),(1211,16624427273292065200537604),(1212,67626139820052),(1213,445905846233350148),(1214,454911396825079828),(1215,16845824166),(1216,83015275585556),(1217,14295670948),(1218,129205234262170),(1219,824258248953741449),(1220,3837359656632314044433),(1221,1098999269787607241),(1222,30240126844950),(1223,3837283095438648746009),(1224,10404346509174138716187),(1225,1098981125563719844),(1226,414377898989232157),(1227,468429893161099269),(1228,8560194570494699421849),(1229,8117414164280441512081),(1230,53332421566534),(1232,131403183644834),(1233,9224471039423098273975),(1234,4990007617582793082266799927664660),(1235,140750441750688),(1236,75319768064038),(1237,75323526160422),(1238,47834460635158),(1239,7416383839136856023180),(1240,414379000178581533),(1241,4026982453),(1242,574469467897426504574728577106),(1243,8560284664479895593158),(1244,9076793500193768792262),(1245,131407546130650),(1246,135252212572329),(1247,824246703007883400),(1248,1107986124989735056),(1249,468429892288667669),(1250,9445881512850846253229),(1251,1153052360249286801),(1252,1098981675319533714),(1253,1031443076219551945),(1254,972865490710093833),(1255,9076622300175875285033),(1256,38387305910397901178519568),(1257,1044961020786090148),(1258,50583239565337),(1259,129205234262189),(1260,129205167038621),(1262,972888031773327513),(1263,8191327264457341984921),(1264,118209782333584),(1265,17248010336),(1267,1053954475608727709),(1268,1126003273486409891),(1269,11879686302),(1270,534852968530387127012348936201),(1271,59380608049203),(1272,1031417784297619619),(1273,382838957232504857),(1274,8671001142324062691491),(1275,391843407506751513),(1276,1148548761762881719),(1277,25993159635432724009992196),(1278,423386199433338905),(1279,292766963879583761),(1280,60480119676966),(1281,14295728309),(1282,884837),(1283,9076856556085908750523),(1284,999917878962094230),(1286,1031445275377049801),(1287,981896881570799789),(1288,7564011842070027419788),(1289,7969961809431265280153),(1290,869298093786734752),(1291,64382199801014222205427859),(1292,9408852908468805566609),(1293,138003475005653),(1294,32439284391977),(1295,74659729681894429093560452),(1296,572024230267805751),(1297,16624242828369326241873924),(1298,3136275280045185146885),(1299,35738087776297),(1301,50583239335955),(1302,468396903785242629),(1303,32438613229603),(1304,136187308481103552499790544900),(1305,436862909092601864),(1306,436871705521192977),(1307,38387305919409498479771664),(1308,1837536273637007380),(1309,134153372082204),(1310,468429892288585748),(1311,609121811521793427190948503560),(1312,91816200577032),(1313,55530236723238),(1314,55530035273769),(1315,38387305919409498815537198),(1316,1837526928593756245),(1317,6778691657),(1319,572010484828979259),(1320,436895898602283033),(1321,688320655740185639014228967432),(1322,572010484829003835),(1323,185269991129092),(1324,468429892288151557),(1325,3911115112128210075664),(1326,1783495275789672464),(1327,8052418699641302172941567645597700),(1328,436896998315237401),(1329,1360482944812509532763181288772064641921794064),(1330,36874451373274903599095827),(1331,571992890763616281),(1332,574457377200226675850953826324),(1333,53332421550100),(1334,125909316288644),(1335,101553347939359301575114768),(1336,69825297129531),(1337,36876074875923816983584789),(1338,69825498406943),(1339,69827175915551),(1341,25692736069540179337207812),(1342,14647169704821623529523),(1343,67076987961394),(1344,257510570782376071020819980296),(1346,427877700808679444),(1347,292768063391211537),(1348,4501275802401184702490),(1349,292766965087723561),(1350,292766965087592473),(1351,409874299294556180),(1352,549494685379813411),(1353,1783461189653897241),(1354,468400752277266437),(1355,3726688208735562776580),(1356,468422194700271638),(1357,20272877093991946993747941771968659460),(1358,481919248948813850),(1359,328785314866995220),(1360,134155788001413),(1361,32439284260889),(1362,57179302576163),(1363,436900847009046560),(1364,468414496172720153),(1365,571992890763747369),(1368,61029875048489),(1369,436884902144073757),(1370,292756517445337105),(1371,74355690090227795012984873),(1372,549493036313698323),(1373,1765480877145907216),(1374,53332488216599),(1375,9445795944457926213807),(1376,436865108451442708),(1377,58830852235309),(1378,184663529318678545),(1379,9445746397716005101728),(1380,468399103009759240),(1381,1062977070777917636),(1382,572010484828954679),(1383,549500184615862322),(1385,125906229436562),(1387,17249067072),(1388,46733204037657),(1389,3984965149814021595204),(1391,15369470133),(1392,125906699329709),(1393,125906699329580),(1394,1044961020786155693),(1395,12617949284),(1396,1153027619627049120),(1397,21103969124767364490202929514598793232),(1398,572024230268117079),(1399,901253295665719023547298709547),(1400,1153027619090071709),(1401,125906229436460),(1402,2576128492271936313337056757792784),(1403,468404601037856776),(1404,7121294495048188510236),(1405,391847256132993049),(1406,216057726263300),(1407,119687567279481713177509904),(1408,1058448727910678691),(1409,3911101602428839280644),(1410,571991241227903023),(1411,32439150026772),(1412,32439150026777),(1413,184665178854596613),(1414,292766963879616529),(1415,179777265418316),(1416,604183655912936430036950655113),(1417,16510279719),(1418,1098981125563719849),(1419,6752080335964027215910),(1420,38387232123421605937799190),(1421,128654404575399),(1422,1126003273486278803),(1423,1126002722790940804),(1424,8707854107422362206348),(1425,212942311331950671283905249284),(1426,572010483352567839),(1428,9002970490153102508185),(1429,8707908163813372436644),(1430,51682885673033),(1431,572010485164728400),(1432,495453140192780361),(1433,25087498400989216531152900),(1434,3578997142212260896793),(1435,69826371108955),(1436,495453139454443542),(1438,9003002018649968648388),(1439,534838459649448147600464486438),(1440,51682885673030),(1441,22971287808256118655918084),(1442,122602056712224),(1443,3726571101399275610120),(1444,102258943959085),(1445,16321753078515690612342788),(1446,46733271146515),(1447,1098995421160382533),(1448,13422485575),(1449,38387305887873854989656080),(1450,8412670100868289601561),(1451,486445941139144757),(1452,148568824678609120487421378564),(1453,32988905840665),(1454,32040113316027771239383056),(1455,102266124640317),(1456,436884902009708561),(1458,58337607564880932386865239),(1460,1769944892676685828),(1461,14646867932857311076356),(1462,1769961385082691605),(1463,4990007617582793113795297397850150),(1464,51682885574678),(1465,1031445275444158597),(1466,414379000178384921),(1467,423386198627917862),(1469,1148555359906701527),(1470,7564011842069960360093),(1471,1031430429688012966),(1472,468429891147628597),(1473,6644269109),(1474,57181181714479),(1476,14610258206123582955552),(1477,118757927362696),(1478,7969817686545936883848),(1479,436895897126084637),(1480,436895897461628957),(1481,25390246441303525124358148),(1482,436893148413927445),(1483,968391031162069145),(1484,572015983125479474),(1485,66469431937915231688546673384946548754),(1486,572010485097168925),(1487,29140413947933),(1488,30240126902301),(1489,3984965149813551734804),(1490,3556974611),(1491,8670816488142069334179),(1492,36874525160251198638628890),(1493,16845996219),(1494,4685968447862351781961),(1495,105557210341405),(1496,1026937276964839561),(1497,1153061708850012379),(1498,117658147291287),(1499,3578997148809330630676),(1500,905324141758152862),(1501,8560194570494699405465),(1502,1107986125325230224),(1503,454910297112158237),(1504,2048733841538707838398477398835209),(1505,102263104741439),(1506,8449581680389965389993),(1508,292763115857453088),(1509,8560320671284265549957),(1510,1031434827398979717),(1512,98967589724219),(1514,1098999269653250195),(1515,73752887684684622807498884),(1516,128657693253660),(1517,134152566677650),(1518,1941605),(1519,1153061708850118843),(1520,572010484829044798),(1521,3837359656632179630088),(1523,756640475553046560),(1524,436899746289295377),(1525,36876296268389996135145517),(1526,70125077104573321095487640),(1527,100616455282840),(1528,8560194579840548241553),(1529,1112518865903722660),(1530,468429893161000965),(1531,3579060193705750372372),(1532,53332622581777),(1533,65289890285392778077814920),(1534,134152566677637),(1535,32040113307019470459617296),(1536,9224480025729752817832),(1537,14610258191279034998814),(1538,140200014897321),(1539,125908377051300),(1540,35737684910105),(1541,125908377051309),(1542,990910679573217461),(1543,869287647083937937),(1544,1062975420436652185),(1545,8707908163813036957892),(1546,130307900006554),(1547,40135865737241),(1548,30240126869526),(1549,454903697760395272),(1550,972870438983245969),(1551,99517413499026),(1552,130307497607372),(1553,15906676954),(1554,328785314934104086),(1555,25993897577256564964868112),(1556,120409141239965),(1557,15301517385),(1558,1099007517265797284),(1559,184665178586136593),(1560,436871705521209361),(1561,69827176415279),(1563,8043627189635944628364),(1564,468429892288192517),(1565,414377900465627161),(1566,486445941139087380),(1569,69822948237350),(1570,130307497607341),(1571,8043627187986475761804),(1572,465518653890705165458709717090),(1573,468429892422901837),(1574,30239120105491),(1575,7969961801734012739720),(1576,247725469846380563),(1577,1067481769849749549),(1578,103366241132713),(1579,34088551784470),(1581,1842025578270933025),(1582,125906632220845),(1583,218257085079556),(1584,21762361988639290457923588),(1585,8560113505701406736547),(1586,436884901942714397),(1587,14429905049),(1588,468400752680050696),(1589,14429905062),(1590,1107986124788408467),(1591,83019436843078),(1592,454891052973998115),(1593,117112149655684),(1594,945856537733341331),(1595,572010484829167638),(1596,869298093987963033),(1597,136188517406905147232427835396),(1598,134152566710429),(1599,51682885648457),(1600,102816485244972),(1601,15089724916209562255388),(1602,247727119583649812),(1603,1026932878649893029),(1604,292766965087789104),(1605,292766415063482413),(1607,46732801359897),(1608,128657692196892),(1609,1031445275444158665),(1610,15906676780),(1611,121510733455388),(1612,1026932878649893001),(1613,105563585749045),(1614,105564659490869),(1615,56826376431345803499552908),(1616,140204578652364),(1617,12482781237),(1618,283744370790965256),(1619,140203772854416),(1620,9445881521097653280912),(1621,9076622283131834335257),(1622,1098997070764351684),(1623,9224480056518897189027),(1624,1053968221517553861),(1625,8043699253277296402579),(1626,1153061709118447702),(1627,3579091735399238991901),(1628,905319193217540233),(1629,95668317429913),(1630,106114550341785),(1631,8707894651364685750405),(1632,13422633001),(1633,1148521271623131283),(1634,140203706245335),(1635,140200014766233),(1637,240188780772613882345525837848),(1638,8117490733720645378193),(1639,125357748953229),(1640,3837251556495415623705),(1642,135252212392083),(1643,1108004817626996889),(1644,571992890361061405),(1645,102266661511229),(1646,572010485164548127),(1648,1098981125563719813),(1649,436884901003075613),(1650,454899300183679017),(1651,6936818032266821443724),(1652,564561111473924030507882152068),(1653,8301877105817029967900),(1655,1107986119956029525),(1657,200569258611428190019054280734),(1658,14499618276828831719456),(1660,8412706208291128672397),(1661,117110539198492),(1662,15369412777),(1663,572010485097603104),(1665,119311307055190),(1666,12148047933),(1668,102816484589596),(1669,75566940370778135083679894),(1670,292768064196681769),(1671,99516876472364),(1672,102816485285932),(1673,382841704400756758),(1674,292758717542432797),(1675,32946327961800136819097604),(1676,292766964148076561),(1677,53332018634781),(1678,38387933054637867953979408),(1679,103916399665196),(1680,436896998315434013),(1681,73752887684684622135976068),(1682,314466391686675477390082424848),(1683,292768063659778077),(1684,35737685041172),(1685,3837359668175709741073),(1687,1769948742108233732),(1688,16577388630),(1689,6235729168024661573778),(1690,70729097265497420464423069),(1691,12617949268),(1692,968374536876777616),(1693,761194658957279377),(1694,106115020202153),(1695,423386199232077855),(1697,292768063391244305),(1698,1107986124519972996),(1699,454911396019626025),(1700,824228557307437129),(1701,69218973125754597615673497),(1702,100611622887497),(1703,9261319493223376789691),(1704,10872832005),(1705,14462634679850527547410),(1706,1098981675319533701),(1707,60479917973545),(1708,13422600277),(1709,103916399665180),(1710,10256772556582583205911),(1711,490950639540117548),(1712,35737685082157),(1713,436884902143959069),(1714,55531511914569),(1715,15302459477),(1716,9003056068993060806852),(1717,3542139695506580029456),(1719,391847256401567769),(1720,12396648918378552229904),(1721,2287643990608958324740)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2480832,get4 s2480832 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2480832 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe9c3fb86ef1629 0x1b4c39b86d4826f 0xfa41f8877a82c3 0x1ad425787830de6) (w 0x23fc0b086830d66 0x5b411d813707a2 0x34405d81a50222 0x20c41b688031a26)) (q (w 0x1341bc87e3080e 0x347411084a4826f 0xeac1d483c10482 0x1c8c55a86030262) (w 0x101c41881370fae 0x13602680bb034a 0x2f02098c53315d5 0x346209bc0851496))) (q (q (w 0x23d20b0ca5d1526 0x4ba0b6c31704c6 0x16c29481550142 0x1c2c38b872f02b2) (w 0x26440ab405b8e22 0x16a050c5310f06 0x28468989610e46 0x44404287170e5e)) (q (w 0xf341d583a907a6 0x16e02681a50176 0x2c5c009813707e9 0xd04416821d1132) (w 0x1cbc050805b11ca 0x1fdc52e87170eba 0xe9c1d583a9010a 0xf341e9811101a2)))) (q (q (q (w 0x1340d280bb1a26 0x28660f8d3480b7 0x1f2c3f1882113b2 0x282097c31b0712) (w 0x4bc4ec8753014e 0xc6c1c487cb0fc6 0x4be54b85d08143 0x16c1e982d50141)) (q (w 0x286038804d0696 0x65409bcceb0fc5 0xd2c02d80710142 0x5560268be68143) (w 0xa4412081e904d9 0xa6430a863b0c06 0x43444c8c2682b3 0x1640078001002a))) (q (q (w 0x25c437a400f82b2 0x17f46138a951242 0x1e0c343848d0912 0x14cc2b186d1001e) (w 0x3e39d87810e1a 0x41c123860315cd 0x21941c58761001e 0x16043e587d71526)) (q (w 0xd2c02d804d00e2 0x6bc1d483ab074e 0x3e0508155078a 0xc943488b1d1085) (w 0x1f2c00ac38b0652 0xd2c007805b00b3 0x13448b87ee801f 0x162007c00f00b7))))) (q (q (q (q (w 0x13400783cd034a 0x1f5c16e813680b3 0x6541e5807100b2 0x13400783cd034a) (w 0x1665e1800f80b6 0x1cb418b850906ad 0x219405780bf0dee 0x1b5415c81311526)) (q (w 0x160440186b70da6 0xf2c044800f00e2 0x1641e6819d034a 0x1b9c46c400f809a) (w 0x1662a789fc809b 0x2c6a02dcc7112ed 0x192423340718c5a 0x4c64c088b68143))) (q (q (w 0x1f409bc5411999 0x9ec13f8449108a 0x56628d888682ab 0x10ca0b7c0f711c9) (w 0x15c46534215921a 0xa6637386df0dba 0x1a5c34f88d71261 0x197442242a58ada)) (q (w 0x2a22157c6e10b5e 0xe265b6812d04ce 0xabe23d8541055d 0x200a1dac6e70ada) (w 0x1b9c65a44078d82 0x260426b440f880e 0x1a841fd84f9082e 0x182c61185db0bba)))) (q (q (q (w 0x110c07f86a7041e 0x29a2219c6ab1062 0xb5432e85c50472 0x11241e98cc506a6) (w 0x1a9c107860b185a 0x6cc25084331062 0x10945d14353905e 0x18dc2b3858d08ea)) (q (w 0x22143a087910ee6 0x29ac04287170e22 0x6cc00783d30222 0x10942958720884b) (w 0xe941d1882f06a6 0x16a1a9c7ef0476 0x97c41883350662 0xd7c62e89450e46))) (q (q (w 0x2d8416e8d1f0fc6 0x6cc1d187d707a6 0x1fdc1a987ef105e 0x16e20784071006) (w 0x2bf41a9c22918e1 0xb8437d87130dee 0x2df435387e31062 0x109612f8843065a)) (q (w 0x1f5c19282dd1a1d 0xb8467a87128867 0x9e437287e30a9e 0x109422486130cb2) (w 0x330c1e9835f0866 0x10963e5838b1852 0xe8c355882f0366 0x2bc05f87ef074a)))))) (q (q (q (q (q (w 0x101c3fb805b0176 0x16e401882d081e 0x6cc219c98111c9 0x119c58f44a5905e) (w 0xf4c16e87e30f0a 0x30a443480150fae 0x20bc0d987cb0716 0x101c25280bb0fde)) (q (w 0x103c02d882d1006 0x278402e8c9e802b 0x301407c80f70016 0x1f2c35588e51256) (w 0x1296026882e80b7 0x182c61544af905a 0xf45dc825d1036 0x34e4005890d1086))) (q (q (w 0x24ac60280f901ee 0x216a01ec6ab11ca 0xb5416e87e30f0a 0x1964224806307a6) (w 0x1b7c36e80790ae6 0x248a27cc6ab1952 0xa9e15882a70c82 0x112415486631989)) (q (w 0x1ac0058ba703ea 0x119a0fac2a700ce 0x79c310800b0c6a 0x34407c810b16da) (w 0x20c430181f50692 0x1aac60f89c90d4e 0x2bbc0f740f98fae 0x7d618b86210b76)))) (q (q (q (w 0x874301810b16da 0x309c57083491062 0x1e7407c809b01ee 0xb7403a87130fc6) (w 0xe741a582d505c6 0x1fdc41686ab073e 0x170207cc7d70736 0x13e20efc1df0a8e)) (q (w 0x1f8c0ef839501f2 0xf43eb83d305ba 0x20b425083bf01fe 0x12bc0d985810fee) (w 0x1fbc00a834b0736 0x2ec4c082a481f3 0x11241da86e70f96 0xd22152c6bf0d7a))) (q (q (w 0x3dc63a8a111246 0x77c1ca89c900d6 0xf4c16e87e3054a 0x1aac25083bf01fe) (w 0x1af4224869f0d22 0x20ba0efc7d70d7e 0x1704152c7cb0a82 0x77c0ca81a50366)) (q (w 0x112425080ff007a 0xe6c3fb86bf0d7a 0x1fbc41680f90696 0x8845174015802a) (w 0x3e624584ac807b 0x1f7202cc0590dbd 0x1f2a0efc7f70736 0x3740ef82a79a26))))) (q (q (q (q (w 0x29421241df8fee 0x51c1c58361024a 0x200c20383a50746 0xa9c0d987f70736) (w 0x20bc0d9810b017e 0x101c06e80590dce 0x77c34787f70736 0x7dc004849e83bf)) (q (w 0x23ec0688349046e 0x18c50c84f5042a 0x153c32c84490a82 0x120c36f86dd1766) (w 0x1b9c03c8077039e 0x1ab426184a10532 0xa9e21c8b5083ef 0x1b7c37286670cda))) (q (q (w 0x43c2a78411004a 0x6cc4a988fb135a 0x3fc0fb882f09e6 0x77c35684c30942) (w 0x153c4a984ca884b 0x1ab437384678dbe 0x127c528882e893f 0x77c24484250f96)) (q (w 0xabc2a78cee884b 0x1afc22486ad0dce 0x1cb41c442af8d7a 0x2bc04288850e26) (w 0x23ec085810f0aa2 0x20bc0d983d312a6 0x77c3568147055e 0x101c1cf839d0d62)))) (q (q (q (w 0x1af435f84490896 0x254c6894389884a 0x77c35683890f96 0x10963278a008713) (w 0x127e0ef86ad12a5 0x12be36f854f11f5 0x19b42088025054d 0x1b944d6810f0cce)) (q (w 0x20bc279854f0366 0x127c25786e711f6 0x128407f83890d22 0x1fbc0ef86ad0986) (w 0xe6c3fb4015802a 0xa9e1b3832883bf 0x1fdc2fa8b130849 0x184c69a82808713))) (q (q (w 0x78c03f8079110a 0x30a4005827d02e2 0x22120f1c90d1086 0x1f8c03e807f1586) (w 0x90213ec27504f6 0x2a04016849f8446 0x2c0f1800d0fae 0x148c29285f504fa)) (q (w 0x15b4417844f0b16 0x1aac07f86e50a9e 0x330c1af86a71062 0xd8409280a50266) (w 0xfc444841e38fee 0x26840f386f504fb 0x1c4c3a58381050a 0xb3c03e807f0e22))))))) (q (q (q (q (q (q (w 0x49409980a503c6 0xe94401835f06c2 0xefc3fb839b0746 0x51c1e183c106ce) (w 0x20b415386a71062 0xe02052c7ef002a 0x1dd43a68cf51586 0x28fc019802d08ea)) (q (w 0xf041a584530fae 0xf0c2c6844f0fde 0x34e404782b083c7 0x239402d8207180a) (w 0xb44ae405b8fae 0x16c51f80330703 0xe741cf878513d6 0x16340f1880316be))) (q (q (w 0x15b42bb882f089e 0x1b9466285f50a9e 0x1aac1e183c106ce 0xa9c3538831028e) (w 0x2943f78015105a 0x1a9c1c4883080b7 0x29402d81e3865e 0x1aac3f78015054e)) (q (w 0x21c464405b905a 0x29ac43f858f0ace 0x1f2c1b6840e814b 0x4421c4c01500b6) (w 0x3c1d183a5014a 0x1fda052c52d0176 0xe2441780a50866 0xf0c02d87cb0176)))) (q (q (q (w 0x20c202dc82d002a 0x1f2a052c60302e6 0x2d7c0b9c36d18fa 0xe2634886c1080e) (w 0x16e3f7801500b6 0x21144f3806900a9 0x554167862d0016 0x330c61486e50266)) (q (w 0x200c2a7835f06c2 0xd1202ac39b13fa 0x5563fb8361176a 0x200c1a8834d14fd) (w 0x20c402a8155069b 0x3fc153868f0d4e 0x15624484c306ce 0x34406e88b70fed))) (q (q (w 0x15602a87cb1a26 0x19b421c86e31035 0x9436f86e50cce 0x20ec087854f0822) (w 0x13cc24480dd13fa 0xd4626184a101fe 0x21a42bd81e30dc9 0x1fdc1a6868f1852)) (q (w 0x1a3c353883106a2 0x20bc52887cb054e 0x541e1836700aa 0x16c24484c30fde) (w 0x5600a87ef0712 0x1562b3878314dd 0x5402dc0c11159 0x254c08541e38fee))))) (q (q (q (q (w 0x521a6c6ad0786 0x54060834d122e 0x2dc492401583c6 0x30a43c289eb08fa) (w 0x4cc1af827100fa 0xb7443540b786c2 0x28d461341e3810a 0x5441a434d8216)) (q (w 0x15045634015801e 0x1b6c32c844906a3 0x103e00a88588713 0x20ba219c6e7105d) (w 0x541e6445390b2 0x23f428184ac895f 0x1cb451c8357025a 0xad40d788650e02))) (q (q (w 0xf341e580d50202 0x5419c83371546 0xed465044f38622 0xed635588d91766) (w 0x7da193c207064d 0x271422442af855e 0x4dc0a484830a72 0xe2429c8856826f)) (q (w 0xe2c27988028293 0x32821c4c7cb0fee 0x215c1a881490a72 0x114c422856d0dce) (w 0x301441689e10d5a 0x6cc157882e8293 0x543e58149079a 0xca41c487d701fe)))) (q (q (q (w 0xe5440187e31252 0x5419487cb0716 0x30442587f68293 0xed441642af8fde) (w 0x1b9c185840703ee 0x126024843483ef 0xabc07f81f713e5 0x187c0f741f78fde)) (q (w 0x114a157c97b0bda 0x540a487cb03ee 0x7de13082c48293 0xd46184830b0fe1) (w 0x12ba1c4c6c111b1 0x206a0a4c149034a 0x101e41883959296 0x24b214cc6ad0531))) (q (q (w 0x1a4402644538902 0x136207882f0292 0x1b7a257c40f105d 0x1fba279c68f0dce) (w 0x1643fb44f58e7a 0x20b4348868f0dce 0x166257804d0292 0x119a026c04d1059)) (q (w 0x1b9c02684890d1e 0x20bc0a4869100b2 0x295c23a404d881e 0x526007883480b3) (w 0x1fbc153804d809a 0x15b44fe882c881f 0x103c3fb84f30a9e 0x13cc2b6815488cf)))))) (q (q (q (q (q (w 0xd9c07f8467065e 0x556207868f009a 0xd9c58e88430649 0x1cfc3f1440f809a) (w 0x103e00a882f081e 0x276458f80a113cd 0xd9c0aa8869081e 0x1122050c7ef009a)) (q (w 0x27646148b1f016e 0x2841df8c9d06ce 0x2a1c25340a1809a 0x1b9c1da4155802a) (w 0xc4400a896d105a 0xed605088030fee 0x7a409686b906b5 0x1e3437b872d0ed2))) (q (q (w 0x4442b380bf0f1e 0x23fc5fc852b0a4a 0x541e8800f0e3e 0x8ec3a040bf8366) (w 0xcdc15a8aa3050a 0x552096c8030622 0x2fc09687d70e46 0xcdc19c83d101aa)) (q (w 0x20bc0d98aa312da 0x200c3fb8311076a 0x2845af8147002a 0x2af461340bf809a) (w 0x336c11f8b5e825b 0x4da0aac04d0142 0x1b9c14c81cf05fe 0x128407f81550fae)))) (q (q (q (w 0x13405f8b5f06ce 0x1dcc02a41378142 0x1c5c388848d0f22 0x1565358939069a) (w 0x1dd437b8a9d19e9 0x14ac2c684750eee 0x1540698abd150a 0x1c8c543800f02f2)) (q (w 0x24e400a83d105b6 0x1eaa007c1b30216 0x1c44380875b1472 0x226406d80d70f06) (w 0x24e4085800f0912 0xf4416d8723150e 0x4ba007c1b3002a 0x15629585250952))) (q (q (w 0x7d437a40d3825a 0x4b638887130f2e 0x1bdc133831703dd 0x11d42e787771abe) (w 0x12ac2aa844d152e 0x4b402a858b0b1e 0x2bc11e80331386 0x1e5c625863c825b)) (q (w 0x2a4438886210d72 0x34c244808101ae 0x2b84418812d021e 0x1c8c16d800f015e) (w 0x1f5c05283d1150e 0x4dc41781b318aa 0x2d7c1428367002a 0x13466d80bf065e))))) (q (q (q (q (w 0x20b2007c0a11006 0x344c37380dd0712 0x20600787f70f96 0x20bc050c52d0e11) (w 0x2ec0d2823b0102 0x20ba040c00f0f96 0x2944212882d16f6 0x344c5998a2301ba)) (q (w 0x20c43018c39158a 0x1fdc04087d718ba 0x1f8c05d87ef002a 0xefc64d87cb06f2) (w 0x2ec098800f009a 0x5600787cb034a 0x54401836d0f95 0x132007c04d001e))) (q (q (w 0x336c5af880302e6 0x13400786910d82 0x5616c81e2801f 0x612007c00f0291) (w 0x952026c559024e 0x32c46b4408183fe 0x3442a784ce814b 0x34e05c884a817f)) (q (w 0x183c10583fd13a5 0x4b606e882c824f 0x195a098c00f1049 0x11542e641378f52) (w 0x5560ba8ca48293 0x5ce20985fb0bdd 0x8e0ea8cbd0045 0x2a0bcc3c3036d)))) (q (q (q (w 0x62407d41e398ea 0x8f65fd811e83eb 0x2d406480551279 0x8fe1f486011282) (w 0xa663568c6f0691 0x193214ac60b0529 0x133a1a6c443088e 0xaf4369435b9632)) (q (w 0x268215ec3b306aa 0x9fc1af435584fe 0xe2605d8bf684ff 0xed60d6837907a5) (w 0x2a207c69111d5 0x12ec25c849907fe 0x10963618d4e87ff 0x33421c5c38b0f89))) (q (q (w 0x2a8c63d44558bfe 0x345c2e844678622 0x13ce2a78b70895f 0xc7227cc6b71441) (w 0x5fc072435186a2 0x2a82072c33b066e 0xac21445038d52 0x221438984710dea)) (q (w 0x3b426b402b9312 0x1adc346449d893a 0x146c4af45098616 0x1384079811e8a63) (w 0x2b418f45338096 0x118e3528462863f 0xcec16180df0055 0x1a242df85bd107a)))))))) (q (q (q (q (q (q (q (w 0x5cc4ce85f10ab2 0x181c113841316ee 0x163c04682468057 0x9aa2a0c1b1005a) (w 0x191c1cc4563851e 0x5d415f80828b07 0x20e1e58241048e 0x169e0d6837707a5)) (q (w 0xa0614d82c70501 0x7ba14dc52d12d1 0x98e2dd821f04c6 0x1bcc2b383b70ca5) (w 0xfd43ad876f0e22 0x21c06c8013089a 0x25e42c5829b0846 0x444085889514d6))) (q (q (w 0x30ba14dc52d0176 0x60c26541a38346 0x26600d8098858f 0xc8a1fac60911cd) (w 0x138425d45bb817a 0x8c404045c1892a 0x173601f8bca8103 0x17fe37489150539)) (q (w 0x22a231dc4ed1a95 0x10208accbd022a 0x2f41904041801e 0x1b7c33686e48c8f) (w 0x90404282428c9b 0x19b632e86e08ca7 0xa62358c54f0db1 0x12040244197832e)))) (q (q (q (w 0x17f43fe40498c1e 0x1b6605c8ac08533 0x1b8e2ad8a770b15 0x2a92373c37b0645) (w 0x70417d46f3882a 0x3182384c3db07b2 0x246c12182b7010a 0xc2419d880502fe)) (q (w 0x62404a4085844e 0xf4a04ac3db0592 0xd02041c3750106 0x1c36451870b81de) (w 0x6661cf81990799 0xc721cfc6ad17bd 0x2e5a38fc30b06e2 0x482299c533082e))) (q (q (w 0xe9c1e64121997a 0xf640e089028e43 0x126456984b48e47 0x1cbe077811c8e5b) (w 0xff444d84b5097d 0x32b420c44b58d4a 0x18ee1fe86a50c76 0x8239bc2c30cad)) (q (w 0x30b42ec849903fe 0x182c31f85c3140e 0x261c08c473d8d4a 0xf7a39fc8a9197a) (w 0x19b63368cbd10de 0x13420e9c1d31839 0x18244584749882e 0x1d3649182aa8e97))))) (q (q (q (q (w 0x22da3a9c60f1775 0x61c45a475981d6 0xe3c1ec475b8312 0x24bc454476f85ea) (w 0x33823bdccbd0466 0xe3c19447938d52 0x29123cec6a90f2f 0x22443d4c919083e)) (q (w 0x1d1454982e68f57 0xe1438447458112 0xc8c05e8c5e8e13 0x1b3c2c547bf86ea) (w 0x150c20284be8f83 0x582202c69f1756 0xf4c42c82b70f7e 0x2345ae41618366))) (q (q (w 0x2662046c58f0b16 0x181c4c747bf8606 0x1f7618183dc8f8b 0x20ba3f5c4691655) (w 0x74441744e989d2 0x1bae375882e83a3 0x20ba275c4eb105d 0x73c41746ed8dda)) (q (w 0x72e0e5882e839f 0x20ba29fc53f105d 0x11ec417453d8a7a 0x164e2c9882e88f7) (w 0x20ba2b6c56d105d 0x15c4417456b8ad6 0x15be2b7882e8ae3 0x20ba2c8c591105d)))) (q (q (q (w 0x11fc41745958b2a 0x166e2cd882e88ff 0x20ba241c483105d 0x168441745a58b4a) (w 0x165e2cb882e8b43 0x20ba2cfc59f105d 0x138c41744ef89de 0x1396272882e89c7)) (q (w 0x20ba26ec4dd105d 0x75c41745998b32 0x16762ce882e83af 0x20ba29bc537105d) (w 0x14e441745a38b46 0x15a62b4882e8a73 0x20ba0e2c1c5105d 0x6fc41741c38386))) (q (q (w 0x7660ec882e837f 0x20ba0eac1d5105d 0x16a441745b38b66 0x16b62d6882e8b53) (w 0x20ba2d7c5af105d 0x16c441745ab8b56 0x151e2c085468b63 0x15ea2bcc5810af1)) (q (w 0x16042be457b8b02 0x12162c084848afb 0x151227bc58109ed 0x16042a445458b02) (w 0x7862c081e08a93 0x13c20eec58103b9 0x182c26c44f18b02 0x8e03c802289b3)))))) (q (q (q (q (q (w 0x1efa2c0c3751365 0x1dc10a47bf8c1e 0x6661b68198842b 0x29231dc4ed0c75) (w 0x5d40be40a58886 0x5d60ba817882fb 0xa6a0bcc6b70579 0xc157429b834e)) (q (w 0x13bc0eb85b2855f 0x1fc623f867e857b 0x25e2d680970b51 0x1fce23d853d0b51) (w 0x1a8a3fec1d70239 0x146228ec51d0a3e 0xccc0b945198a2e 0x1c8c1ed43338d12))) (q (q (w 0x1ffe23d85b28e47 0x27ea0f8c1f1046d 0x310c4778acd043e 0x20be29b84489013) (w 0x1d743b5483b8a7a 0x1e42422c3f3107b 0x114431e48578ec6 0x4a4055815690b7)) (q (w 0x2196441889082af 0x21a624b8537106d 0x177e3528c2d0bbd 0x1aa4435c7c71305) (w 0x220e1c283d890e3 0xf7a3f8c60f0fe1 0x1db429a48878b4a 0x7140ec807c8edb)))) (q (q (q (w 0x225e4f5867a9127 0x89c2fe80dd10cd 0x22d627185a89137 0x211a45cc46f1689) (w 0xa02095c1290256 0x1b0c1ae89131142 0x228c46581870d22 0x91a140c3d907b6)) (q (w 0x15bc2d848a193da 0x296c2c7456f838a 0x3a602880e8917b 0x240c0f880f50681) (w 0x1d6c48148c985e6 0x23461c183db07b2 0x2e0246bc5fb1661 0x5c19148d986ea))) (q (q (w 0x34ec63a807c91c3 0x1a9c55048e581d6 0x23e61cd833691cf 0x12ce25589c30965) (w 0x2ba247ec19507a5 0x83c61648ff8dda 0x221e37688869227 0x246635789bd13c1)) (q (w 0x16ca491c60d1161 0x249623f81cb09de 0xc2412189cd0675 0x24a61118242924f) (w 0x3141f884b1132d 0x35410f86f48963 0x24b657e8d2f066e 0x1bec4bb87610de5))))) (q (q (q (q (w 0x22b2379c0dd01b2 0x11ec2054761817a 0xc0c37683d8925f 0x24ce1718af69263) (w 0x24d601882e3048d 0xf7a49ec55717f1 0x252e376894583ae 0x2332045c08b0b0d)) (q (w 0x48a40bc557102e 0x2bb24a9c04b09da 0x20a22f3c6810bce 0x179c26444c5898a) (w 0xcea264c5570d0e 0xcc426544c5898a 0x24f469543318d16 0x54c18e48298aae))) (q (q (w 0x22c2c54153915a 0x20de27688368117 0x17f426483310989 0x24f640b8557044e) (w 0x1fe2177c2ef1979 0xe0c1c547f995f2 0xc0c1eb438b8ff2 0x257620e85868ff3)) (q (w 0x161c2f3844d1a49 0x14b45a084ab0116 0xcc41db83b90912 0x13122f3c557102e) (w 0xcc426485e50bd2 0xe0c19444c58aae 0x179c40888031116 0x1fbc40b83b1074e)))) (q (q (q (w 0x179668488028993 0x155c06e84c5099d 0x205c1d885e4898b 0x1f5a2f2c4c90fde) (w 0x210c08c82d51352 0x208426081c918f2 0x204440187cb0f76 0xe2c47d80d1066a)) (q (w 0xec43f783a70992 0x155c2f289fd102e 0x1a0c2628aec8717 0x155c3dd80dd0996) (w 0x1fe43eb44c1902e 0xe9c408893d098b 0x54c3e544c9902e 0xe2c18485570392))) (q (q (w 0x205c1d388110982 0x13241b3831c8983 0xe2e1c583090982 0x37e24880df0995) (w 0x1f72248c4ef13b9 0x320c3b844c18dda 0x13a423f85b28993 0x1b041c68b1c8bcb)) (q (w 0xb8416c86fa8bcf 0x7540e1807c8d07 0x75630684b48387 0x1332360c77b07bd) (w 0x1f7620981730d0e 0x205e068862f1036 0x2c0f187a10b05 0x1cfc34d8a1f17e6))))))) (q (q (q (q (q (q (w 0x11408b807d1382 0x20412e85cd0466 0x78e1ea860b04aa 0x2394054813d0a91) (w 0x103425f800b0b07 0xfc022807d0f5a 0x252c33984f104ba 0x22a40f18c6707aa)) (q (w 0xd1434d868f114e 0x1b4222874c8ce7 0x1b6472807d0b06 0x103467484450505) (w 0x23941cc806d097e 0xfc005807d0f42 0x45439f8119181e 0x1a3c45388a907aa))) (q (q (w 0x13ac1a083450d36 0x1b4278894a80db 0x78c63383d50ce6 0x94c10e881680db) (w 0xf5407f806d022e 0x1fe2036c3d50ea6 0x1bb2036c06d022a 0x18bc08ac81b1a92)) (q (w 0x11414e8341106a 0x3fc38682530096 0x74c487811c83c7 0x246440a4253997a) (w 0x94a141c04b008a 0x1b40f182538466 0x78e177877a80db 0xbbe077891500f9)))) (q (q (q (w 0xf56036870d0d81 0xf54119806d05dd 0x1b412783de85df 0xbbc08c83d503c6) (w 0x92c1a0406d83c6 0x462127c06d03c7 0x482177c8a9197a 0x293c27541219152)) (q (w 0x160e07582ee87ab 0x19ce0eb84eb0245 0x20d407f8d490c5d 0x206c17786730bfe) (w 0x2312339c60f104a 0x241c5c6800b1146 0x160c4528cbd09da 0x20722c1c5330832))) (q (q (w 0x20b43ee86c1822a 0x96c10e89150bfe 0x34407788a300fa 0x2294299858305de) (w 0x160e02484f08a67 0x14ce33985331049 0x252a339cd211059 0x1f420c82530b06)) (q (w 0x3ac07780f30042 0x8cc118824905de 0x92629984a100da 0x12844a5860f09e1) (w 0x1c2c451825b0a66 0x228c4a542538492 0x359a278c2490e16 0x31dc40e458383fe))))) (q (q (q (q (w 0x1c346a4815c8e1b 0x1fb433987c882bb 0x160c299415d82ba 0x228c12d860f00da) (w 0x5722c1c2490e16 0x1efc2ff800b041a 0x3ac068824900da 0x160c29984f10242)) (q (w 0x57612981230392 0x1b40ae82110015 0x160c129812101d6 0x48407982ee8243) (w 0x3ac00d800a8243 0x6e0368121049e 0x45640f8115104d 0x57659c84130d81))) (q (q (w 0x5741418a4b1055 0x4540f982d30c9e 0x1a6c08b868f0f8e 0x1c2c03e8c051256) (w 0xf7c00d81ff0496 0x1b41288113008a 0x12c12780d101e6 0x6c0ff87c30242)) (q (w 0x6e03681210096 0x8c4040870b1219 0x206020881280db 0x230c34c813d0bbd) (w 0x3ac022888f068a 0x44c0b180808227 0x33f400d88070476 0x1b4005829d103a)))) (q (q (q (w 0x3ac0f18045007e 0x44e036803f0016 0x8cc03e87590045 0x4640c3890d04b6) (w 0x3ac2f98113111e 0x8e2fd85f51032 0x8c04088b71039 0x33f407587e906ea)) (q (w 0x22fc3ef801b100e 0x17d440c85f30226 0x23f408c40238bf6 0x24343f480ef06ea) (w 0x2c2e688e705aa 0x44c45f87df0046 0x17d4403881900da 0x8e00d85f30bf6))) (q (q (w 0x1d32040c6a917f9 0x44e222846500ca 0x2a08ac4690891 0x1da42b241178b9a) (w 0x1ec11b83408243 0x10441240098012 0x57623f85aa827b 0xd020b1ccc71069)) (q (w 0x1a9c071418783e2 0x61c19541e38d52 0x1ec07f816303c6 0x634290416381de) (w 0x171c0fd86a2830f 0x7ee5f788b2831b 0x2202124c3850686 0x7d41a2424b89ba)))))) (q (q (q (q (q (w 0x7d634d8499092a 0xf7a10ac4810429 0x1062127c6ed1126 0x972128c43b09be) (w 0xf8c44842538c1a 0x6da141c4b904bb 0x33fc619808b0dc6 0x11220dbc5530d6a)) (q (w 0x1714491429d8a7a 0xc3c4708d1685a7 0xc745c08b57061a 0x119664a85dc85df) (w 0x1ccc240c30d0639 0x1cf465844f1863e 0x182c34d84971596 0x17bc160822c8a43))) (q (q (w 0xae41e545338bd6 0x137459e45658586 0x15962b286568b07 0xe7a2e6c21d1401) (w 0x224c2d7439f8cb2 0x19ce37687f08bff 0xf62360c1c51205 0x31c5834095812a)) (q (w 0x13bc02381228e1b 0xf6c36083d8808f 0x181c55446c18dda 0x1cfe48183dc8e67) (w 0x16c23a6cabb094d 0x21da3bdc47f09de 0xb5412247c38bfa 0xc5618a8c508f8f)))) (q (q (q (w 0x31fa3e4c0110485 0x321c19647dd8a9e 0x38a3d6c4bf0f5a 0x1c0a240e3801e) (w 0x94e0258252828b 0xfcc00b80130221 0x5dc2ad818487e7 0x187456747df81b2)) (q (w 0x1fa627488688c3b 0x1fc624a84dd0975 0x15ea3a6c6f50e99 0x28c2403c51b031e) (w 0x194c37948139616 0x24b457e82c30676 0x355c52284150ebe 0x2c2c40ac603044e))) (q (q (w 0xcc419d4817834e 0x125407e433195f6 0x75c09140fd8932 0xee43ef481989de) (w 0x1b0c13f47df833e 0x207624a84f684ff 0x2172413ca6b108d 0x1abc657482b86de)) (q (w 0x12fc40e84b890bb 0x21de1b789b290d3 0x47a169c1ff05a5 0x24ba048c11d0122) (w 0x14a425548a788fe 0x15543b448b78916 0x28dc32b81370f46 0x16dc52185eb0582))))) (q (q (q (q (w 0x238615f822c9187 0x200a3a7c2c30e9d 0x18042e848e59912 0x2fa45a948fd8b6e) (w 0x195c29a83cf120f 0x1dc43d1878918b6 0x28121e7c7690dfa 0x1f045f04915851e)) (q (w 0x1e2462d86570a6a 0x1da437e87710f46 0x24b631b8a048f83 0x26744b582c10f82) (w 0xfa41f384130bd6 0x1f0630085b711fa 0x195c29a8cdd1109 0xf3c3d1878905c2))) (q (q (w 0xfa449687690dfa 0x1c4a1e7c8fd07ce 0x14ca497c1a1036a 0x60c1d2858d083a) (w 0xf4429a8906927b 0x1e8c49787890cae 0x245449687690dfa 0x23f41f383e9079e)) (q (w 0x13f627e858c879f 0x195a483cbe908e6 0x290a4afc7a514ba 0x13fc20e868d03d6) (w 0x24f42c5858d0a02 0x155630085b70aaa 0x1a3452181eb0a65 0x162c2c684ff083a)))) (q (q (q (w 0x4dc36786cd074e 0x16dc4af87350aaa 0x14ce3008907087e 0x14cc1e889150799) (w 0x13fc4ae455591fa 0x7b40f4868d1486 0xe842db826d0522 0x1ad436a83c3078a)) (q (w 0x4dc5a1873b0aa6 0x15540d081b5125e 0xf9c1f683cf087e 0xf0c13641e991fa) (w 0x1cec55586b50daa 0x24bc09b88851686 0x108c461858d0342 0x306c2f482210062))) (q (q (w 0x7a456182dd0482 0x23f41f683e70c02 0x7b62a98b3683d3 0x9b628385010b0d) (w 0x7ae0f58afd0459 0x8b628284ff0b0d 0x161c0d08c5b0f29 0x1da435985350b1e)) (q (w 0x1da2136c77f04da 0x7ac346822d125a 0x107c5a385ed07da 0x7a42f5841d04da) (w 0x23f41f483e70f82 0x163a0f5c6010b6e 0x684601422d89fa 0x1ce44968771045a))))))))) (q (q (q (q (q (q (q (q (w 0x10741f381eb0e6a 0x23f42db81e90bd6 0x24b437e41eb8c02 0x163c11685350f12) (w 0x17ac20e81eb125e 0xfa42db860103d2 0x354a0f4c8fd07ce 0xcf419b80a315fa)) (q (w 0x1eec49b87f70456 0xf440d9807307da 0x7a416c85b70e9e 0x1ce30088fd0f82) (w 0x1ca051c41d0bd5 0x24b444241e9876a 0x7a416c82e107ce 0x14cc05141eb91fa))) (q (q (w 0x28e30085b7045a 0x18dc3b487a30e6d 0x163420e85eb140a 0x28c0f58b250306) (w 0x345447e83e70b6e 0x1cc1bc81ad0c02 0x1cc6b181e905b2 0x28e3008bf480e7)) (q (w 0x7a631b86390ed1 0x7ae3db84dd0f71 0x1f543d88b970fa5 0x1ecc62f8a5c84db) (w 0x21d42b681bb0f7a 0x1ee40f586af092a 0x9b613689370f6e 0x1ef4355856d0e91)))) (q (q (q (w 0x1ee40f583a7092a 0x20d20f5c7b50f6e 0xcf63fb8291874e 0x15b4268869f0949) (w 0x1fb21dac4e50d56 0x1fd4275858111c6 0x7ac19e83b5103e 0x1f6219ec41704da)) (q (w 0x1f543e783b5074e 0x105c13681eb067a 0x1aa446c87ee83d7 0x9b625c84bb07c6) (w 0x30541b283550cf5 0x164429f844902b2 0x15a407b826d0a7a 0x1fdc35788751102))) (q (q (w 0x56624a84dd050a 0x1abc43a859304d9 0x1e6424a81590fee 0x2094401841709ba) (w 0x1cc300841b0742 0x56616a8291106a 0x4c4136c4dd10e9 0x105c0ac86ab0ada)) (q (w 0x7ac41680730836 0x28c1e983cd05c2 0x1cc2db841b12c2 0x1b3c6a641599496) (w 0x1fdc0cb883503d7 0x1fda0cbc64f0826 0x65c219883503d6 0x16dc20985eb00e6))))) (q (q (q (q (w 0xf340ac896b043a 0xeac36a41598c02 0x7a432b855f0d6a 0x17ac5028d6b0c6e) (w 0xb6420985b70c02 0x11dc3b9877d0eea 0x31fa0cbc07307ce 0x1c1c0f48aff091e)) (q (w 0x7ae31b83e70e0a 0x133c24780db1109 0x7a219ec41318fe 0x159409b87a30abe) (w 0x7ac01a833d13a2 0x281448a84290c6e 0x104c2db86010bd6 0xfb41f382d905ba))) (q (q (w 0x31fa01ac891032e 0x65e247868d0a0e 0x200a0f5c83d07ed 0x2e43734355870a) (w 0xf0e5848802876b 0xf3e0458c3315e9 0x1f8a207c385081d 0xbf43f1441d870a)) (q (w 0x8843b1845a88ef 0x39c0f287290b7e 0x30cc045871281cf 0xc441d888f483cb) (w 0x123e0e185b088b7 0xf7a252c5591a7d 0x112227ec1d70dd6 0x231411c4501854a)))) (q (q (q (w 0x82e10587e28473 0x272c64984970229 0x80e10187e2822b 0x140215ec47f0579) (w 0x14163e585018a72 0xf72283c00f1021 0x61217ec2fd070a 0xee455e817702fa)) (q (w 0x11fc24741778ab6 0xb7464a867e830b 0x271c3f1438585aa 0x1cc1ba82ee891f) (w 0xc4434645338bea 0x157e0648a588aab 0x1f2418a871d019d 0x1c043e48a34819f))) (q (q (w 0x15963af87650dea 0xa722c3cd571061 0xff43f48a0d1216 0x1a9440d882d0c12) (w 0x1e0c29488848b27 0x17a605d8ac5095a 0x17a43e581d107bd 0x36412082d5056e)) (q (w 0x1a1c2de883f10ce 0x3c40887c30dda 0x17f411387bb104a 0x164c60b87ba8bd3) (w 0x1d1a2c9c5870bd2 0x305c20a407580ea 0x16fc12082b70aca 0x1f0c2f8883f01b2)))))) (q (q (q (q (q (w 0x89c2fe8c4d10ce 0x3663dd889b0b26 0x1aac44089cb082d 0x31e22b2c4e1092a) (w 0x1fba2c9c39110de 0x355c2f4c4f50652 0x1bd432987128d9b 0x32da36ac0b30f92)) (q (w 0x182433e882508de 0x32f440d865d106e 0x20b41ef802b032a 0x15d428785731206) (w 0x17f4336854f0a2e 0x36461186e9044e 0x1b5425645178b0e 0xfd440d45758a5a))) (q (q (w 0x20942b2882d0056 0x287441a85170aea 0xe0c3e588030ef2 0x3643f788110722) (w 0x89c433817f01a2 0x1a1c2da85fd107e 0x1b342c387c30b7e 0x145e3e18689063a)) (q (w 0x90432982b700e9 0x89c433817f0acb 0x1f1a2bac5fd107e 0x161e08c83d7004a) (w 0x5fc3ab891d0d99 0x145c2ba836710ce 0x89c12082b70ca6 0xdf22dac5fd107e)))) (q (q (q (w 0x107c456845d0a5e 0x10543b8809d148e 0x7b43bc86d101ca 0x1d443b285b50716) (w 0xa3438b87010e52 0x90432982b7051e 0x3fc28b85750486 0x219c0bf85f101b2)) (q (w 0x1a242fe883f044e 0x7b63e185bd0d02 0x1052146c6310b19 0x21c018828d10ae) (w 0x108412140319266 0x1e443b2828d082a 0x89c01887170e02 0xc41e282408063))) (q (q (w 0x17c41d183a7044e 0x7b4113886702fe 0x1f6a018c5fd107e 0x90417183c50e22) (w 0xe8c018802b098e 0x17c441f817f03da 0xae11385fd10ce 0x20d2018c5fd107d)) (q (w 0x1f2404241ed8d56 0xa3620985f0810b 0xac21982910061 0x182429189b48063) (w 0x206c277847f057a 0xa463768489051a 0x204412280310709 0x209421c8291004a))))) (q (q (q (q (w 0x355c41888f10c12 0xa3440d84ef08fe 0x36411385fd105a 0x19fa018c4190056) (w 0x1f8a146c47f0c12 0x20d2148c1d711fe 0x1a042a7856d0da2 0xc427287c309a6)) (q (w 0x20d2018c0d90056 0xb7c09b40d99886 0xdf63758810826f 0x209427587fd1021) (w 0x13bc16a8b3e870b 0x20b4596881b09fa 0xe142a785fd03ae 0x1b842b6833b01a2))) (q (q (w 0x193c513822706fa 0x289c40883110062 0xe161138c43106a 0x1b842b6812d0f75) (w 0x193c1c2883506fa 0xcec6218a270062 0x362096c311044e 0x2fe454040d9844e)) (q (w 0x289c56b437d805a 0x1dcc5548474870b 0x1634227837d0e22 0x90a1bec227075e) (w 0x1b842a7837d020a 0x2874018864f070a 0x4b418888610676 0x20d43dd85fd044e)))) (q (q (q (w 0x10da082c2271886 0x161c0ca8241145e 0x34443087c9062a 0x89c09683110676) (w 0x22a1bec1050bfa 0x1c9c38b878f0ace 0x29ac2568d5d0e52 0x52c427438592b2)) (q (w 0x4641ac8297032a 0x33c35c861f0c2a 0x28bc09b82df004a 0x310c50e82410486) (w 0xcec0688861075e 0xdcc07f82270622 0x204444587970fc6 0x17f451380310fde))) (q (q (w 0x1592067c1050e3e 0x14b41c28a2706fa 0xebc09680ff019e 0x310c188833b10c2) (w 0x4142fe8a1d044e 0xeb451786f68297 0x1ba4370854f0116 0x193c0a5838f0fc6)) (q (w 0xc543e480d90062 0x3fc067852d070a 0x21841d7812d020a 0x287462183110676) (w 0x1c343f782270bfa 0x33e5138811019e 0x2bc2096ca271021 0x1fbc48e87e30dd2))))))) (q (q (q (q (q (q (w 0x4b43e581c90b26 0x17f408280d9019e 0x21445640cf844e 0xb0c4554085844e) (w 0x9c43f140d98582 0x1ec0e08a12820b 0x52e1078c06825b 0xeea138c15f10e1)) (q (w 0x10544fe86cf0306 0x3c34483110bde 0x2bf416187550ebe 0x9c3798c570676) (w 0x305c12186531562 0xa5e11385fd0062 0xb5c112874f03ed 0xb456441f79562))) (q (q (w 0xcee65c84348587 0x1f8a1acc38f0fc5 0x81c3f1437d871a 0xbe617c87e2840f) (w 0x1f8a10bc2170fc5 0x8043f142138426 0xa8e15187e28403 0x1f8a1c2c6490fc5)) (q (w 0xa141cc438d8c82 0xe5e1428396871f 0x1f8a158c2b10fc5 0x1943f142a98552) (w 0x1ae03587e280cb 0x1f8a156c2ad0fc5 0xa1410d42ab8556 0xbd617a87e28437)))) (q (q (q (w 0x1f8a13ac2750fc5 0x190c3f1406780ce 0x9de13b87e28733 0x1ba13cc2790fc5) (w 0xbb43f1406f850a 0xbfe17f87e285db 0x1f8a137c26f0fc5 0x9cc3f1429f853e)) (q (w 0x17e02f87e284e7 0x1f8a030c0610fc5 0x23ac3f143bb917e 0x10de4c987e28843) (w 0x1f8a263c99b0fc5 0x275c3f144d393b2 0x145e4f587e289fb 0x1f8a2b2c2851341))) (q (q (w 0x11ac3f142eb85d6 0xbee17d87e288d7 0x1f8a2baca150fc5 0x25943f14587941e) (w 0x16d657287e28b27 0x1f8a2decc0b0fc5 0x27a43f145f191be 0x190662487e28c63)) (q (w 0x1f8a321c9f50fc5 0x31143f14649986e 0x1aae3c287e28cdb 0x1f8a366cd3d0fc5) (w 0x192c3f146d591aa 0x1c1e1428c9c8c97 0x2302386ccb30fc5 0x186c3f14717850a))))) (q (q (q (q (w 0x6a60d487e28c37 0x1f8a038c28500e1 0x1a543f1436386c6 0x49e09387e28d2b) (w 0x1f8a26cc4d90fc5 0x14ec3f14327864e 0x2de05b87e28a77 0x1f8a38ec8bb0fc5)) (q (w 0xa141a64295852a 0x103e20787e2869b 0x1f8a394c76f0fc5 0x1e4c3f142f785ee) (w 0x1d1e6aa87e28e73 0x1f8a3a4c79d0fc5 0x128c3f147098e12 0x1d4665f87e28947))) (q (q (w 0x1f8a3aac8830fc5 0x225c3f145e78bce 0xa161428bd08ec7 0x1f8a089c1130fc5) (w 0xd543f142498492 0x1da662387e286ab 0x1f8a17ec2fd0fc5 0x804010476f8f2e)) (q (w 0x19b633685da8ee3 0x31ca251cc290945 0x1df638e832d0426 0x347c39c863118e5) (w 0x804639477f8d3e 0x69c43e42018426 0x1e163be84be8427 0x123624680b30959)))) (q (q (q (w 0x30b23c4cabd01cd 0x9dc319478f8c16 0x27c38a42778b8e 0x8e611c825a813f) (w 0x17ac11086151605 0x16dc2fc841312d6 0x4c609887ba84b7 0x1c8a23ec47d0a89)) (q (w 0x325460945c78706 0x1e4618487f68e2b 0xc0c3058bed049d 0x1e56055810a8f27) (w 0x180c40a82271459 0x1bcc5b487428f2f 0x194c120802705ce 0x17f41138ab10486))) (q (q (w 0x1bce5fc807485cf 0x115c51782af0881 0xc5c110848b1282 0x265c5488a730c42) (w 0xecc16242af8b6e 0xb5c1308655044a 0xb162b7890284c3 0x1f215ec6ed0579)) (q (w 0xb6c6344047808e 0xf340c18d708767 0xdc1d9892f0e26 0x1bc437a87770e06) (w 0x17f45b084810dee 0x15445534037801e 0x122e23d87628767 0xdaa3a1c6310f15)))))) (q (q (q (q (q (w 0x41c06647778d52 0x2f241238011061e 0xb742408d291ac2 0x19415840cd86ea) (w 0x4ec03e858705ee 0xd7c1b08105027e 0x41e103898280cb 0x211209dc4ed0355)) (q (w 0x163c2c5844d0aa2 0x13b4104832a827f 0xd7a104c3fd0d4a 0x1a942f08275084a) (w 0x224c17e42f7883a 0x1c7c40144258dda 0x20b46b788028bc3 0x7443e547998f76))) (q (q (w 0x14403b80fc83a3 0x19c673861a80a3 0x8d413789f080ef 0x474022890e84df) (w 0x1f2a022c1c30246 0x7fc117461b8a7e 0x22b446d898c845f 0x8a45ac479d843e)) (q (w 0x1ece63984ba8f63 0xd7a0e5c1cb0f95 0x1b9a3dac7cb070e 0x6c3fb46e7818e) (w 0x1ee6481894a8f6f 0x1ef624a84df1395 0x2a623e0c0eb0121 0x14ec25147c38826)))) (q (q (q (w 0x14ee1c5882c8947 0x1f1e1be81050ed1 0x1b5a3e7c9b30fed 0x30cc32a86810e9e) (w 0x91c3eb46819996 0x1f4e37688108daf 0x2012280c1470a01 0x5dc01586810d9e)) (q (w 0x14ee29d87f68057 0x1fda340c38b0fed 0x24942808ca3073e 0x10cc4d988230f96) (w 0xe7e2508041106a 0xfa45c047d586ea 0x1f6e05d8a8e8fb3 0xfa41f783f11535))) (q (q (w 0x1fb60eb83e08fc7 0x168644985a1157d 0x14323fac21d1355 0x12c43f1812b0aba) (w 0x122435b84ab177e 0xc5c00c86f68a1b 0x15a445a455d8632 0x9ce13986328ffb)) (q (w 0x1fc2319c1311021 0x207e05c88158c36 0x20de352853d1221 0x12f241ec3830d81) (w 0x1f2a100c7710402 0x2564416477191da 0x213e48e8802907f 0x3dc24a851d0151))))) (q (q (q (q (w 0xe661cc87508a3b 0x215e2e282051161 0x16c2128c2510869 0x2faa433c4e30ad2) (w 0x5c43e5486f8c6e 0x13ac29b84ba90e3 0x1df425d4875892e 0x1aa43be48818d52)) (q (w 0x240c18380e89107 0x99418c8a6481d3 0x99637d88850dee 0xa8641882a11035) (w 0x1d5a18cc3671365 0x1bb43f647578ca6 0x15b441a47ed8606 0x29435088368adb))) (q (q (w 0xff4304890b0892 0x29635287e909d2 0xe061358381048d 0xc723f4c2cb12fd) (w 0x90219fc323067e 0xb7404148378c0e 0x225e1be87ca8107 0xea44dc8630555)) (q (w 0x1f428b813908fa 0x32ec0338ce702ce 0xf8c208833a8077 0x1cc46c89631036) (w 0x1d64005433b8bea 0x26bc3eb805d00da 0x2e443e5881b006e 0x45a01bc00f0f76)))) (q (q (q (w 0x20da02ec06d0eb2 0xb740c183bd057e 0xdc02e87d71a1a 0x1f403f833b1062) (w 0x199c3378cbb11ba 0x1b7c326864f0cba 0x1f2c19786ad13f2 0x3c3dd854f1722)) (q (w 0x20d41ba8b4d05d2 0x1043e78803119e 0xde480882506ea 0x32ec033803b02e1) (w 0x233c2f384210016 0xee36a837d106a 0x20b43fd80770015 0x1b5401d80e30aae))) (q (q (w 0x2e443e5803706fa 0x200c412800f0f76 0x1da01bc7ef1202 0x3ac410405d86fa) (w 0x1fec416868106fa 0xec071805d0016 0x1eec5c887cb0daa 0x328c01dc825001e)) (q (w 0x33bc49b405d8fde 0x20d42c087f70d5a 0x1eec02e83750082 0xdc41287ef001e) (w 0x24bc15d8292806f 0x1a0c1e983cb036a 0xc343d786f50e1e 0x1daa020c375063a)))))))) (q (q (q (q (q (q (q (w 0x29ac190894114fa 0x228c0e08c4e80bb 0xd0c04a834480ef 0x30c0588846812b) (w 0x2dc26989e6822f 0x2dc3488404816f 0x2de36a84a30016 0xefc1b483670262)) (q (w 0x5c61ba83770f96 0x4cc00580670ed1 0x111c13c83630e1a 0xdd436a8367088a) (w 0xefc1b483770f96 0x1ac3e3807c8383 0x131c34a84490266 0xec28042939852))) (q (q (w 0xdd41b3829317b2 0xefc1b483770f96 0x2da01dc1c102e2 0x3c412880306fa) (w 0x2de60489010f96 0x1634300842311b1 0x5540c187030072 0xb8460480410de2)) (q (w 0xc7c1e683d305ba 0xc3469480bd0366 0xec05b8831063a 0x1a0c06b82c68083) (w 0xaca06bc2e105b2 0x20d4467854f0866 0x6bc0808a5d0996 0x16043fb80d707a6)))) (q (q (q (w 0xc34345891d1006 0x10401d831d0f5e 0x35e05b8d29017a 0xf2c1e6819d0d05) (w 0xec18e87af01ae 0x2f605b8d29017a 0x2f441684dd0505 0x1f2c00788250a7e)) (q (w 0x10641880411812 0x16ea05ec56b1069 0x30243e540d78076 0x12e4128881c8203) (w 0x126c27b4171897e 0x5c41fe8cb1113a 0x942c68c9108de 0x1ab40aa81830e7a))) (q (q (w 0x182c2c087f7077a 0xb6440187d7079a 0x247441a82dd05c2 0xec0d9816107a6) (w 0x209402086a501fe 0x2dc0808147001e 0x25b41d287b082c3 0x1334160868b09e2)) (q (w 0x17ec01d87c31672 0x584052881b01ae 0x35e00788250082 0xec06b81030645) (w 0x584052881b005e 0x35e00788250082 0x40e29f86a50fe1 0x104c213803301ad))))) (q (q (q (q (w 0x4042fd8103105a 0x1040b080a51036 0x35e1f1800f104a 0x17643eb85f30199) (w 0x1a8424b8c230a42 0x1a9448e8803097e 0x14fc05b81470082 0x404007882502c2)) (q (w 0xe741e4404181ae 0x13ac25c40b785b6 0x35e06e8330819b 0x1a3c2c885970975) (w 0x38c41241018d36 0x40e304828881c7 0x2fb20b0c5c30731 0x31cc60641718036))) (q (q (w 0x6be01d89b2833b 0x114a0dcc6910371 0xbe414a41c1860a 0xa4e354871c8513) (w 0xa0214ac60b1225 0xc0c33942818706 0x94e10782528567 0x1f42036c60b00d9)) (q (w 0x80c13740238046 0xaee3538cae84df 0x98a0ddc4990375 0x80c3364263862e) (w 0x6162778184857f 0xbda160c6a90f09 0x1ae443742c78406 0xba618888f885b3)))) (q (q (q (w 0xd2004c0f50011 0xae409b403585c2 0xb8600d8792826f 0x2c1217bc0070f81) (w 0x1040414305876e 0xc7e35487ac8107 0x7920a9c30902a5 0x70c02341e58dc6)) (q (w 0xcc63568834808f 0x20d219dc6bd1069 0x1ba441a43638d7e 0xdd632c883486d3) (w 0x20d21bbc65d1069 0x15cc41a437d8aee 0xe7632f88348733 0x20d21dbc6eb1069))) (q (q (w 0x1b8441a43c98ae2 0x10ce36e8834880b 0x20d2229c6df1069 0x1b9441a447d8db6) (w 0x128e364857e8937 0x15e2263c6c90cc1 0x1b242be44cd8d92 0x140636486c689a7)) (q (w 0x1f2a09ac1350f95 0x4cc3e5415b82b6 0x4e609c87ca8267 0x1f2a290c5430f95) (w 0x1ac3e5406980d2 0x18e03187ca80d7 0x1f2a1c8c3910f95 0x7243e54387870e)))))) (q (q (q (q (q (w 0x71e0e387ca8393 0x1f2a0e6c1cd0f95 0x1843e5406780ce 0x6f60de87ca80c3) (w 0x1f2a29cc5390f95 0x6fc3e541cf839e 0x5ae0b587ca837f 0x1f2a0b4c1690f95)) (q (w 0x51c0a1416782ce 0x5060a381408287 0x151a037c14700dd 0x51c1c7453f828e) (w 0x76e0a381da871f 0x7822a1c1470a91 0x51c0ee41e1828e 0x51e0a3839683bb))) (q (q (w 0x235a1cbc37700f9 0x19fa2a3c64f0b6e 0x152627485970c22 0x1d8a2b5c3770865) (w 0x24343654571871a 0x15de09981928ae7 0x1f2165c2cb0685 0x64426945798792)) (q (w 0x5c51944d789ae 0xa60f588850052 0x22720f5c61b0971 0x104c213457d992e) (w 0x15fe25082ee884f 0x10622cbc8f70641 0x15b443c45bb89ce 0xf822ecc4dd03da)))) (q (q (q (w 0x11721f0c3030392 0x18e4297805707ce 0x10c45d8843880af 0x113c3598a5a8863) (w 0x304415445d8b1a 0x61e0c881868bcf 0x17ce1b1833b0891 0xf62326c39107b9)) (q (w 0x2dd441646598722 0xe44360465d8f76 0x198619884528cbf 0xd3447382bb1a89) (w 0xaee19885130a22 0x3bc0eb81930f71 0x197c2a585150f72 0x1cbc3dc451188d2))) (q (q (w 0x19be198847c8cdb 0x1654339c3770809 0x1a0637683df049e 0x2222337c9e30cdd) (w 0x1a56307847f0dda 0x1ab61c882710a95 0xe4435684eb0a95 0x74432646ad8fda)) (q (w 0x83c62982068c9b 0x6460c8811c8d73 0x1fda35ec0e31021 0x18ca35fc7d70062) (w 0x189423484490a6e 0x143c0c283948d8f 0x38c1bb88310d56 0x1b1c3318635104a))))) (q (q (q (q (w 0xcaa1cac811192a 0xe543548a030546 0xe561ac86c08547 0x1ae440042a38546) (w 0x1afa35cc6250cc7 0x4f2363c32f0c9e 0x128440886c986f2 0x1b2c15d87f68d97)) (q (w 0x314c35c854b0d8e 0x128423486250546 0x19944a586250a0a 0xaec41788248577) (w 0x20ba15dc62508d2 0x1a0235cc62508d2 0xd0435f46c78cca 0x193c26382d116fe))) (q (q (w 0xa8c4008c528d97 0x1afa36ac4690c4a 0x1eec05d883f01ee 0x1b6e312864f0d96) (w 0x83c36d8377049d 0xa8c62985230daa 0x1ae42248539104a 0x11a431286650576)) (q (w 0x1b1c31284c68ccb 0x1fdc63580fa8dab 0x2dfc3eb80310d96 0x1b1c36a807b05a2) (w 0xa8c629864f0cca 0xa8e15d862508d2 0x18ca283c5070f75 0xa8e15d86b90546)))) (q (q (q (w 0x38c09e83791929 0x199631a84068577 0x91a35cc5fb1035 0x2b140868c27170a) (w 0x1f5c0198c17153e 0x2ec4ac84ad0d0e 0x308c40d85391456 0x1ae467e85230f76)) (q (w 0x281441844ad8cca 0x1ae631a8c230ccb 0x12b4363c8250a6e 0x111c331834c895b) (w 0x1ab431f882e8cc7 0xc0c32686630a96 0x198e14886ed08d2 0x308c356c8531061))) (q (q (w 0x12b433187d70c6a 0x200c3bc87f68d97 0x1b2c28785370a22 0x12b42e386630fae) (w 0x1ab43eb44ad8dda 0x29415186950c6a 0x14e44ca88248a23 0x224a331c5230a6e)) (q (w 0x1b2e37685950ce6 0x20c236ac3310865 0x7b423e46db97ba 0xfa456d447d8ada) (w 0x206c41888250c02 0x14e41bd86628dbb 0x32541518c230fde 0x187409046638db6))))))) (q (q (q (q (q (w 0x26b446b81810666 0x2cc63f83e512f6 0x12244a68413002e 0x206c3fb882d12b2) (w 0x144c29c866f08fa 0x278c29184fb0a1e 0x11a422486c70cc6 0x3082090c6db0c7e)) (q (w 0xf24202433388d2 0x11fc4f187d70ae6 0xccc31a86ad0242 0x278c28784048667) (w 0xf964dd83338666 0x1fbc3dd84891875 0x219c4128523105a 0xa8c23f88110d96))) (q (q (w 0xf9428781850a6e 0x278c19983770242 0x143c29b81850262 0x484199837707ca) (w 0x219c41f412193c6 0x2ec23f83339126 0x200a1f2c5230a72 0xf941678b0906ca)) (q (w 0x145428982a30fde 0x182433242a38a72 0x19f4179833287cb 0x148c05d82a307ca) (w 0x1eec23f85390c6a 0xa8e29b88250a0e 0x3254199c37b1329 0x141c25686dd0fde)))) (q (q (q (w 0x18d429182a3104a 0xa8e29c85370242 0x148c25683330fdd 0x1b244088c950242) (w 0x18d429186dd192a 0xcce29c85370242 0x204419981d70ef5 0x14e415d850f104a)) (q (w 0x1f4c15181210a6e 0x48429b85390576 0x16043fb42a38d72 0x167c33c42bb8fde) (w 0x1ee2199c2a30cee 0x26cc3f743e58e16 0x19ea289c7f709f7 0x143469842c5858a))) (q (q (w 0x234411083431006 0x131c35f85ed05a2 0x20442db85f50c9e 0x1f5c2e584a101c6) (w 0x1f6c401450d891a 0x1c2c46888470f76 0x9043fb821d0442 0x19ec16a89031236)) (q (w 0x1b9c24687ef0a1a 0x224431b863907e2 0x38c40885f510a6 0xacc3eb85cb0942) (w 0x148c07188110dda 0x128423f85cb0546 0x1044450450d8a0a 0x195c3dd896309de))))) (q (q (q (q (w 0x1bd407c87a30176 0x18e41108225108e 0x214c2588ac30482 0x19ec30782d50fae) (w 0x278c23f85b70cea 0x143428285f5091a 0x10c207cc5230546 0x138c32e4431936e)) (q (w 0x1a04408453989de 0x19ac3eb88a105ba 0x104429c84310c1e 0x143407c864f12c6) (w 0x17d42e585230a0a 0x3e6250847f0b6e 0x1fbc48e87b51005 0xdd407188110cbe))) (q (q (w 0x10462e5862b0c5a 0x63c40183871309 0x16c43f78903123a 0x1bb40e8865f0cf6) (w 0x11fc16e88a08a0b 0x128420885048a1b 0x17d428688110823 0x183c3eb847f0b6e)) (q (w 0x278c2b685b08a0b 0x204431980e30396 0x1414208c4190822 0x1416250847f0b96) (w 0xa8c28284110861 0x111c2a5847f0b96 0x104625080f9088a 0x122461d865f0fdd)))) (q (q (w 0x138c31987bb105a 0x111c2a5841109de 0x148c25080f9088a 0xb542d083de81f3) (w 0x17d415188a10823 0x1124274847f0b6e 0x3e4412853d0a6e 0x10c620c86ed0fae)) (w 0xed43dd45059036 0x2d5407c881a8a1b 0x172c286861b104a 0x29cc7bb0fae)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,220454363217924),(4,100616589533331),(7,5704785945),(10,21763063050494030152540164),(12,3726571090403085459461),(13,106115154387097),(16,108312969625746),(17,109963444953193),(20,144296340892041806108411976518814000201753),(21,21103604043872494532717905951670370328),(24,7382425641),(26,3726634156193447551021),(27,116560312934465),(29,4362575925),(30,32438613254179),(32,4362510361),(33,8449545644995675234437),(34,7969817694243189366880),(35,905319193217540192),(36,905332389907341457),(38,240186664045602386627245875222),(40,527426234952074045781106040964),(41,18135547645317204219691025),(42,257522057127391598361331253252),(43,30528955973949992600969245),(44,24483552076573310716084228),(45,46732935602201),(46,262474724126489797424685948948),(47,79724056453164),(48,79724055724060),(49,112709673787420),(50,619041353202865438335719071788),(51,77524495597596),(52,112709405286428),(53,112709404557340),(54,1031424931324518553),(55,918811848412078109),(56,131403116503085),(57,454916893577846829),(58,2361403943108284235792),(59,65289927228433716745543816),(64,117110136447109),(65,31435613377605626633723932),(66,31435797876572661169332248),(69,53332622934033),(70,262472608174219037550970257440),(72,7969894252137246015620),(73,8781713156152967176329),(74,1153056757490614455),(75,9445732885817342435424),(76,62870636617056572025176197),(79,14757800630218742456341),(80,29319587252308867337625620),(81,55531914469381),(82,125908377215072),(91,2398346977998631411744),(94,122610244370528),(95,122605680648262),(101,27204004159657835187290116),(102,990909029164458080),(103,3959873577),(105,270246217769000985),(107,423386197419933721),(108,61026586763311),(111,51682885427219),(113,125358553686081),(114,84023517550922875531362322),(115,2109583546229187995585161499656196),(116,495234352915852610619107860612),(124,8154366159636503633965),(126,959382731321753751),(128,1112511717802909792),(129,125907840344228),(130,102816082649132),(131,117110136447020),(137,507614962566603453970093580332),(138,8744810659159710802121),(139,32039854976023651869237269),(141,19647000130797662296588317),(144,130306959982688),(147,1031441426146467884),(149,32039338390617948640468996),(150,7969961819876625735833),(151,31435797957649000340537348),(152,14228324417),(153,102815008776220),(154,102814740275228),(155,38085258972453684080091166),(156,120409073868828),(157,7859218299542832488601),(158,116556755902524),(159,2150175606163202391658991295135748),(160,981871590588432413),(161,981886983952621597),(162,981886983952621701),(163,864795044786577437),(164,3984965149814424313933),(165,125908377051305),(167,116561655931021),(169,436900844592865309),(170,34636696854536),(171,27807507726155288311701523),(172,30528070462671113008029728),(173,88521089064988),(174,8191345279405808418912),(175,117112149811369),(176,1058471820808724524),(177,6752323574879898247233),(178,14295670845),(179,846764701211787292),(180,990879889287643164),(181,990895282853199900),(182,4685752250888431706147),(183,14429905043),(184,8560190076241860485289),(185,53881908830246),(186,19042832368891128747065360),(187,572010485164466207),(188,571990141984718895),(189,3837377677627759173657),(190,69822679621663),(194,9445732875369163464800),(195,9224362949183414722711),(198,74357940975869036800016547),(200,1004421474898141337),(203,441402797100441650),(204,35738087579677),(206,8117540287061851127940),(209,184663529318694929),(212,905323042246434860),(213,7969952807180618244249),(215,4362526773),(219,314466089824223028444051767320),(220,138004078862523),(221,7969952816526467080339),(222,106113677910044),(223,88521357131804),(224,1153051260469190801),(225,95668317397088),(226,106113677910112),(227,88520954880028),(228,106113677860892),(229,88520954478620),(230,106113677795356),(231,88520417607708),(232,106113677393948),(233,972883633726759057),(234,8449599694788474773668),(235,106113677860960),(236,106113677795424),(237,7084274890716094791709),(238,5940563244048148340765),(239,100059920719931),(240,7084274890715557535773),(241,1103481423031443480),(242,14462819378017684144220),(244,1769974583719051309),(245,972894630654509084),(246,16577650814),(248,95668787273893),(250,959382731388887192),(251,3837364152533816549417),(252,15302680747),(253,9113538351959083630744),(256,73752444949298459689762860),(257,125905155678252),(259,99517145063468),(260,1031441426146566297),(261,125905424130092),(265,4685909894469454635033),(266,905316444572622988),(267,125905155432492),(269,6641584561993418833965),(273,16624242828372074685399044),(278,53332421509152),(279,70126146939164004134969480),(284,8560109002102114951304),(286,7969957310228610564232),(287,454916894383218741),(292,7121285486198660464684),(293,9076766475296261193824),(294,2576123541720409793979214482186264),(295,106114684665952),(296,8560248631284561641608),(297,8449514108801690968217),(300,454903697827536939),(301,269901457151265478695545282564),(302,1613925),(304,571989591423557673),(305,3726508045506934284323),(306,1360467971391342600104274465262375585578090500),(309,40135395975193),(310,9076798001594171441248),(311,1031424931727171628),(312,8412688192242479177897),(313,75566645439072129009442860),(314,102815814148140),(315,9224444023324233981996),(316,129205167022124),(318,6778691589),(319,129205234262179),(320,1153027620029767849),(321,120960776314981),(322,98960140623917),(324,1153047412648255532),(326,9445795941158921568352),(328,869294244153262124),(329,959370086870966316),(330,1099007517064077481),(331,46732935503897),(332,35737819258921),(333,30226724546072329909936153),(334,1053963823471042656),(335,94019318292524),(336,15302459500),(337,15906611296),(338,121509792972828),(339,16376045629),(340,8707709976289287110700),(341,8707655929794820931628),(342,8707709976289286914092),(343,36876074875923816983633955),(344,8707709976288884260908),(345,1062960025931423840),(349,100067638255661),(350,990902431893364832),(351,73753035317191155001876524),(352,8117526766917590097964),(353,468399103009824785),(354,633897239908217869706127220832),(355,71335072925421716334993452),(357,1107986120425791561),(358,11476992167),(361,1031441426146468003),(364,4058765636908144353325),(368,8449509611799603126368),(370,135252212441241),(371,33550348113713189448130585),(372,35738087776294),(373,7121285486198257819692),(374,11879702572),(375,3837377677078271852597),(378,106114751733804),(379,7969894260384589881491),(380,11879653420),(381,106114751643692),(382,1153027620029595692),(383,11879456812),(386,69822679752751),(394,30239120072723),(396,12684025909),(399,586852495510515058780119990453),(403,1098981675319500844),(408,16577388670),(409,1071984269495500896),(413,16846250110),(414,262471701295337344596623695888),(415,3099323249499784282116),(419,1107986120626798633),(422,130307430506541),(424,102266795687989),(425,454893802289971235),(426,106115556130860),(428,106115557138476),(429,4685941416916926586902),(433,16846119038),(436,17248559230),(437,1098981125563686956),(442,16040943742),(443,16040452222),(446,122609976205438),(447,14610109570293113913372),(448,257516011723327590697290416153),(450,15906480172),(451,106115557187612),(452,3579060210200169652249),(453,69825498636343),(454,15906725932),(455,851282596234371101),(456,106115557138460),(457,106115556016156),(458,106115019571244),(459,131402243899518),(460,122610245099646),(462,131407411535998),(463,60754167571713968986095669),(470,1783460091014864912),(473,436899197473169440),(474,29140078272537),(475,141300197212256),(477,125905423892524),(478,38083487868852574695440400),(481,102258138390553),(484,122606217838688),(487,2576168109073461088155296690929694),(490,65592084716189600811827259),(496,9445602263832808595484),(498,869295344537772128),(505,97926090784102505085403161),(506,1062975421309165769),(508,1053962173867958469),(511,9003002018649834332322),(514,140753462083710),(515,125357748224085),(519,1103488024128643116),(520,77379960377006479509291057),(526,106115557187628),(528,1126003273486426156),(530,869297544097431596),(531,468422194901843976),(536,547234182311947868891337457709),(537,1153058960071049342),(539,1098981125563645996),(542,102816485244956),(544,490950639540076588),(551,53332622811168),(553,1153058960070918270),(554,328789163828887577),(557,571990141984759850),(558,314473948026531477818980958224),(559,574473094970082794893887996036),(561,1130529415317070011),(562,1044961020786016300),(563,146093548878440189719952359428),(565,8154384221869138329644),(571,12953460780),(573,14027432032),(574,9445858996502446194784),(575,14027399264),(576,4026966051),(577,14026940512),(578,941364485729419361),(581,77380034168477575533035564),(582,50583239368723),(583,1153052360249057324),(584,905316444572688480),(585,14647120165776485146642),(589,1126035162746568830),(590,9076770979995400216723),(591,257508152672450893484891701252),(593,1004422578033639551),(594,436896998114189343),(595,18740379571077383293370372),(598,71637009173873398717079648),(599,2211040168855196320757216541032452),(600,3837377681477190524933),(601,468429892758446148),(602,8560320695476474683556),(603,604185469449262325870014120137),(604,120960776315076),(608,869298093518225504),(610,106115489857576),(611,131407344418943),(612,262470491963635310554046103580),(614,1004422578033385569),(617,1004422574275289185),(619,4990024949650259334720143267717217),(620,125907236102188),(621,999917328065290387),(622,119311441764448),(625,119311441666144),(626,119311441272928),(628,119311307448416),(629,119311307055200),(631,119310501748832),(632,148569127168372489870674960388),(633,122601385566230),(634,16442490932),(635,977398780306587745),(636,69826370822199),(637,12080087095),(638,129205234262060),(640,1130532163961700479),(641,125908377051269),(642,547234182016687336887325098029),(643,12886147157),(644,572011034249224245),(646,83566440849437),(648,71637009232424592725155936),(649,12215287868),(651,11879563308),(652,1108019663920160987),(654,609140252142318315476933337235),(656,121510330736668),(664,122608030015634),(665,3726679198237035241517),(667,121510733455456),(668,66799350324319703452262445),(669,117659959025761),(670,121510330736736),(671,121510262743069),(672,3837359667075728220177),(673,995415378107310109),(674,995415378645057633),(675,131398418227273),(676,5192881235150370271309215074418784),(677,995415378645057565),(678,1099004218328064201),(682,549493036112371767),(686,982954919263027582836742004761),(687,468429892288421893),(689,4021719004379605180441),(690,131403116462125),(692,122610245099616),(693,1153058960070533246),(694,122609975935072),(695,77379222417164391754752096),(696,9445804951657180807212),(697,9445804936813304160414),(698,869298093518225452),(699,8191196629828960960540),(700,1004398384079945824),(701,1004422578033639521),(702,1098998720098902044),(703,7858781405291685052469),(705,9003002018100078477408),(707,981896881570799660),(712,122610379268192),(713,125907034873900),(714,122610378874976),(715,46733808017428),(716,122610110439520),(717,122609573568608),(718,121510598811744),(720,633896635408437080145481965664),(721,141302076547168),(722,119311038685280),(723,436884901540003869),(724,9445732885817342951520),(725,8191345279406278180960),(726,9445732885817342558304),(727,9445732885816805687392),(728,9445732883617782431840),(729,9445723876418527690848),(730,1044961020786155564),(733,119310502125721),(734,125908377051180),(736,1098999269787607193),(739,1153027620029767833),(742,91816603746405),(748,968391027940376672),(750,1062977070777794724),(751,8560320698775345209508),(752,12482682909),(753,65289927174386122902151304),(754,9445723874768790487136),(755,382838407476650009),(756,12617285684),(760,1126002723327787052),(761,16845996158),(767,77379443800611274406346848),(770,454914145604149289),(781,121510329843740),(782,61030076661810),(784,59380608049187),(787,130307900014779),(791,100615448084504),(792,1126003273486327852),(793,14228652184),(797,1031441426146467993),(800,465518653779889573236220641324),(801,8671001142324062609452),(803,29140413784069),(804,8043627189635743055916),(805,8560320691627646812204),(806,9445602259984987193372),(809,57177356419089),(812,1153027619627073564),(815,106115019571228),(816,1153058958459986046),(818,1867884),(822,7969862735186661417056),(823,9224444015624162623584),(825,140752387956862),(833,1783461189855322142),(841,124809067012292),(842,1071967225186164832),(853,15906586668),(854,15301705769),(856,1004372544080166974),(860,1941722),(862,125358554218623),(863,12215189614),(864,12953550944),(870,106115020169260),(874,1153058959533727870),(875,92365956448264),(876,436878302859436054),(881,572024229395660831),(886,17248559200),(887,16443170966),(889,29319919401797932156289054),(890,216056316706820),(891,218255339962372),(892,1697253593662491852804),(893,217706389553168),(894,220459195646028),(895,224852409729028),(896,224853215133712),(899,105557210341421),(900,1153027620029538348),(901,100616455315609),(904,213858098855952),(905,215507366297616),(906,8560320693277451386924),(907,98960409075757),(908,262472608100382515613655293997),(909,272378244330042828436545978384),(911,3959857181),(912,571992890830938144),(913,140750441906329),(914,490945691871977504),(915,3252503),(916,1153027619627016236),(917,3350807),(918,8560320693827207323829),(920,12064494896574430781444),(921,40134926188569),(922,3252519),(923,1648386740300103743),(924,959369537114906668),(925,3219755),(927,1153027620096704670),(928,1807988108998335512592),(929,75565944246598152888549420),(930,14610042008051426533401),(931,1098981675319205932),(932,117110941851692),(933,1031448573777617060),(934,2576002208181169067004581118083076),(935,57181181829167),(936,8707894651364685422636),(937,905320293467455641),(938,1153027620029726764),(939,2555841120933419497335956785381406),(941,846779546565091487),(942,3252549),(944,30240126738437),(945,9445804952206936621100),(947,131403519107230),(949,217710416576588),(950,3911128627875431415836),(951,134153372082220),(952,120409476784156),(955,959369537115201580),(956,69822948237353),(958,9002970490701985783852),(959,959382731657486380),(960,3219821),(961,46734747738132),(964,17281931566742422349986663311299723268),(965,986391133604241540),(967,1099007517063979172),(968,12214247475),(970,144131132672360467),(971,3726629652043393212441),(972,963872585039724599),(974,3837170494450901999641),(976,959369535638675603),(979,8707894651364685938852),(980,454903699169796137),(981,55530236600361),(983,218256615301124),(985,9003002018649834012804),(987,106114214731830),(988,106113476534368),(990,125908511531209),(991,905329639316308121),(993,468422194901598230),(994,360328107062009881),(996,468396903785209861),(999,12214304821),(1000,13423149161),(1002,60754167571713968986038317),(1004,3837377677628094775349),(1005,409874299294556185),(1006,122601385640009),(1007,572010482681241625),(1008,117110136447122),(1009,2474716445462530034393550586077202),(1012,1130504118562644041),(1013,1044961022464073892),(1014,869298093518168160),(1016,1098999269787607136),(1017,9445732883618118344800),(1018,91818415685673),(1020,106115489931424),(1022,77379370009135229238321248),(1023,9445723876418326364256),(1026,34088551882793),(1027,122609909063777),(1028,2576106197865068673442598728384516),(1029,57181383401549),(1030,1099004215777730706),(1031,1765480330611736622),(1033,136187308481103552500059021332),(1034,1098996520873361436),(1035,250093207559936740377644736537),(1036,905329638242320480),(1039,73752408055763575509295125),(1041,46733606690845),(1043,262472607915915057831444889604),(1044,4685941422415625396241),(1045,32439150157844),(1047,1053963823135424608),(1049,69825498669118),(1052,2150175606767665130307527192584208),(1053,128657693253728),(1054,106115422920800),(1056,98960409075741),(1057,99517145063570),(1058,32039855012065095822385156),(1059,3911115109376611991556),(1060,121501739556884),(1061,32989040254996),(1062,4027015221),(1063,12482682925),(1064,9445795941156773986449),(1065,7248584745),(1066,436884902144024605),(1067,8560320691627378516131),(1068,436884902144081945),(1069,1639370194860777516),(1070,75566866768464819942514851),(1071,1062977070777671843),(1072,34088551858217),(1073,12215214247),(1074,1098997070630109285),(1076,73752592523261496807063649),(1077,73752887684684622807498933),(1078,75318694191126),(1080,990895282853085212),(1081,1098999269854716051),(1082,1098998719897084000),(1083,32439284441133),(1085,103915995889692),(1086,572010485164728352),(1087,436900846606229533),(1088,8117540287062321045548),(1089,959382731724595244),(1090,3911115109377417396240),(1091,977396031057952864),(1093,16443154516),(1094,959377231817392264),(1095,117108324352147),(1096,827460),(1097,106114550341728),(1098,436895897662758932),(1099,103916398542876),(1100,47834460618772),(1101,71333338764831306229579820),(1103,102258675392541),(1104,4381515518200931344485162485678121),(1105,106114751733918),(1106,8560158545546373832840),(1107,954878033189175392),(1108,100617059377302),(1110,3691421716),(1111,8449626716386239094953),(1112,8560320698775009566884),(1113,135802304028826),(1115,50033483874333),(1116,122609573044256),(1118,262472608174232548351395758096),(1123,124809335472341),(1124,7121267468501750423699),(1125,1126003273486311583),(1126,572024229395619902),(1127,16845856894),(1128,1153027620029784245),(1129,6936818029511867621431),(1131,60479716909129),(1136,10846969271807239315490),(1137,972894630923641001),(1138,837705268845797424),(1139,15369412741),(1140,1098995421161226333),(1143,69822948237334),(1144,8449581680390435315910),(1145,69825297104947),(1149,51682885672982),(1153,12953460894),(1154,73752592536779443454714057),(1156,8707921674611717644457),(1157,1099007517265797316),(1158,11879653534),(1162,55529431244845),(1163,46733271146521),(1164,118209782292624),(1165,55529028583465),(1166,3959857197),(1167,67627213717605),(1168,328785314464317460),(1169,8449626716386238996644),(1171,534838459649240955079906107430),(1172,257508152414146930259852853252),(1173,135252212523171),(1176,106115489931360),(1178,468414497783357457),(1179,12282175574),(1180,328785314934104084),(1181,3578997135614385790996),(1183,1004356049392238624),(1184,468429892288544788),(1185,3726679198787327729689),(1186,1153027619291340896),(1187,7969714099902524817449),(1188,97317987090473),(1189,106114684493920),(1190,50583374045252),(1191,292768064599203865),(1192,118209782268051),(1193,959377232891216025),(1194,3579051196402905620505),(1195,842273747780182060),(1196,50583374045204),(1197,436884902009765917),(1200,292766964148150304),(1201,7382802502),(1203,1153051260939010159),(1205,55531176271910),(1206,391847256133091353),(1207,797228950245154824),(1209,103915996004396),(1210,50583239565332),(1211,16624427273292065200537604),(1214,454911396825079828),(1215,16845824166),(1217,14295670948),(1221,1098999269787607241),(1222,30240126844950),(1230,53332421566534),(1233,9224471039423098273975),(1234,4990007617582793082266799927664660),(1235,140750441750688),(1238,47834460635158),(1240,414379000178581533),(1241,4026982453),(1243,8560284664479895593158),(1244,9076793500193768792262),(1246,135252212572329),(1247,824246703007883400),(1249,468429892288667669),(1253,1031443076219551945),(1255,9076622300175875285033),(1258,50583239565337),(1263,8191327264457341984921),(1265,17248010336),(1271,59380608049203),(1275,391843407506751513),(1279,292766963879583761),(1281,14295728309),(1282,884837),(1283,9076856556085908750523),(1284,999917878962094230),(1286,1031445275377049801),(1291,64382199801014222205427859),(1293,138003475005653),(1294,32439284391977),(1298,3136275280045185146885),(1299,35738087776297),(1303,32438613229603),(1306,436871705521192977),(1307,38387305919409498479771664),(1309,134153372082204),(1310,468429892288585748),(1312,91816200577032),(1314,55530035273769),(1316,1837526928593756245),(1317,6778691657),(1321,688320655740185639014228967432),(1322,572010484829003835),(1324,468429892288151557),(1325,3911115112128210075664),(1326,1783495275789672464),(1327,8052418699641302172941567645597700),(1328,436896998315237401),(1329,1360482944812509532763181288772064641921794064),(1331,571992890763616281),(1333,53332421550100),(1334,125909316288644),(1336,69825297129531),(1338,69825498406943),(1341,25692736069540179337207812),(1347,292768063391211537),(1349,292766965087723561),(1350,292766965087592473),(1353,1783461189653897241),(1354,468400752277266437),(1359,328785314866995220),(1361,32439284260889),(1369,436884902144073757),(1370,292756517445337105),(1371,74355690090227795012984873),(1372,549493036313698323),(1373,1765480877145907216),(1377,58830852235309),(1378,184663529318678545),(1385,125906229436562),(1388,46733204037657),(1389,3984965149814021595204),(1391,15369470133),(1393,125906699329580),(1398,572024230268117079),(1401,125906229436460),(1406,216057726263300),(1408,1058448727910678691),(1412,32439150026777),(1413,184665178854596613),(1414,292766963879616529),(1415,179777265418316),(1416,604183655912936430036950655113),(1424,8707854107422362206348),(1425,212942311331950671283905249284),(1428,9002970490153102508185),(1431,572010485164728400),(1434,3578997142212260896793),(1443,3726571101399275610120),(1444,102258943959085),(1445,16321753078515690612342788),(1446,46733271146515),(1447,1098995421160382533),(1451,486445941139144757),(1452,148568824678609120487421378564),(1453,32988905840665),(1456,436884902009708561),(1458,58337607564880932386865239),(1461,14646867932857311076356),(1463,4990007617582793113795297397850150),(1465,1031445275444158597),(1471,1031430429688012966),(1472,468429891147628597),(1473,6644269109),(1474,57181181714479),(1476,14610258206123582955552),(1477,118757927362696),(1479,436895897126084637),(1481,25390246441303525124358148),(1482,436893148413927445),(1483,968391031162069145),(1484,572015983125479474),(1485,66469431937915231688546673384946548754),(1486,572010485097168925),(1487,29140413947933),(1488,30240126902301),(1490,3556974611),(1492,36874525160251198638628890),(1493,16845996219),(1494,4685968447862351781961),(1495,105557210341405),(1498,117658147291287),(1499,3578997148809330630676),(1500,905324141758152862),(1502,1107986125325230224),(1503,454910297112158237),(1506,8449581680389965389993),(1510,1031434827398979717),(1514,1098999269653250195),(1515,73752887684684622807498884),(1516,128657693253660),(1517,134152566677650),(1518,1941605),(1521,3837359656632179630088),(1523,756640475553046560),(1528,8560194579840548241553),(1529,1112518865903722660),(1530,468429893161000965),(1532,53332622581777),(1535,32040113307019470459617296),(1536,9224480025729752817832),(1539,125908377051300),(1542,990910679573217461),(1544,1062975420436652185),(1547,40135865737241),(1548,30240126869526),(1554,328785314934104086),(1555,25993897577256564964868112),(1560,436871705521209361),(1561,69827176415279),(1564,468429892288192517),(1566,486445941139087380),(1569,69822948237350),(1573,468429892422901837),(1585,8560113505701406736547),(1586,436884901942714397),(1587,14429905049),(1590,1107986124788408467),(1592,454891052973998115),(1593,117112149655684),(1595,572010484829167638),(1599,51682885648457),(1600,102816485244972),(1602,247727119583649812),(1605,292766415063482413),(1607,46732801359897),(1608,128657692196892),(1609,1031445275444158665),(1610,15906676780),(1611,121510733455388),(1612,1026932878649893001),(1621,9076622283131834335257),(1624,1053968221517553861),(1630,106114550341785),(1632,13422633001),(1639,125357748953229),(1642,135252212392083),(1643,1108004817626996889),(1644,571992890361061405),(1649,436884901003075613),(1650,454899300183679017),(1657,200569258611428190019054280734),(1658,14499618276828831719456),(1660,8412706208291128672397),(1661,117110539198492),(1662,15369412777),(1665,119311307055190),(1666,12148047933),(1669,75566940370778135083679894),(1671,99516876472364),(1672,102816485285932),(1674,292758717542432797),(1677,53332018634781),(1679,103916399665196),(1680,436896998315434013),(1681,73752887684684622135976068),(1683,292768063659778077),(1689,6235729168024661573778),(1691,12617949268),(1692,968374536876777616),(1697,292768063391244305),(1699,454911396019626025),(1700,824228557307437129),(1702,100611622887497),(1704,10872832005),(1708,13422600277),(1709,103916399665180),(1711,490950639540117548),(1714,55531511914569),(1715,15302459477),(1720,12396648918378552229904),(1721,2287643990608958324740)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2480832 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11fc21884e90589 0x206a162c6ed0546 0x1afc32782c5182e 0x16063dd87d70fee) (w 0x14dc2248411048d 0x292c01988250a7a 0x180c37682a31036 0x268a123c7bb0fae)) (q (w 0x18a429c87ef1116 0x160416284490c56 0x209424a853d0a6e 0x91e12380f90862) (w 0x319c48189670d7d 0x11fc27785050ade 0x91c37682a30836 0x240c0788a08858b))) (q (q (w 0x20b433a86770b22 0x1fdc35f8d470c9e 0x206c3eb86ed0546 0x19b427585cb0c22) (w 0x206c525882509d6 0x91e12381d7058a 0x269a162c97d1059 0x10c60eb84118dda)) (q (w 0x172c1b3803b0bd1 0x349a282c0e3027a 0x2c17b87f7074e 0x140c2de87d7040a) (w 0x13ac30d814b180e 0x1c69142f78a0a 0xf4c0ca89468a73 0xd9c687860305ba)))) (q (q (q (w 0x1f84501832b0fae 0x3fc0f184eb1062 0x126443245818a0a 0x3fc0f185cb0b02) (w 0x6720f1c50509d6 0x301c28182f7040a 0x13ac0f18831014a 0x336404141e38a0a)) (q (w 0x7fc10187d71982 0x6944a987ba8107 0x17d441842f7832a 0x13a430d815c8a0b) (w 0xf3442c854f032a 0x33ec40183a114e2 0x654390415d8f76 0x13b40d589530fee))) (q (q (w 0x7f4631415d82ba 0x281431c83f28b23 0x4ec3dd859f9122 0x200c1b586830eba) (w 0xeac1d383a10fee 0x57417b83cd07a6 0x59420d86a90942 0xf320aec83101c6)) (q (w 0xd443d42f782ca 0x12fc4168ccf10e2 0x69430d815f0fe2 0x206c35487bb10b2) (w 0x57417b83c7032a 0x200a2dec0e31062 0x24dc42183d5142e 0x9a20d5c9830356))))) (q (q (q (q (w 0x13e4114861f04b2 0x13aa12ccc4308b6 0xca44718d5b035a 0x1c4c39d82591006) (w 0x6ac3fb830502fa 0x6541e380890b7a 0x20c407186a905ee 0xc9a0bec15d1036)) (q (w 0xe841e2815912e6 0x1aa40be83c1074e 0x57440d883101c6 0x1eec0d28cfa82b3) (w 0x200c1b5807303c6 0x5941e983cb0742 0x333c438417d8d52 0x206c0ac817c8357))) (q (q (w 0x56641880e302ba 0x200c4b98ce31ab5 0xca4633882d14aa 0x1254435415d8d52) (w 0x1fdc1c5882d09c2 0x5643eb86a902ba 0x14e42c0417d81c6 0x38c354817d09d6)) (q (w 0x97425f417d8836 0x21ec30d877d04b3 0x38c35483a1129e 0x5f43dd8033168e) (w 0x9a60ac87d71062 0x9a417bc9731405 0x38c4188033168e 0x5643eb817d0f76)))) (q (q (q (w 0x130c1718c2684d3 0x1dfc5eb84f704d6 0xe9c1d088030e72 0x2d1c35483a90756) (w 0x2edc04e80e31062 0xcc13481b3021e 0x5f43dd81590fae 0x59442c43278836)) (q (w 0x5f43dd8269064e 0x137c432417d81c6 0x155c22e88cc84d3 0x125413443279066) (w 0x1aa45438327105a 0x35c2134c1b31036 0x1c4438d87730d9e 0x39a193c3ab0752))) (q (q (w 0x30c4171809d152a 0x6cc2db8327156a 0xe0204ec3a70756 0x155c2c6844f19e6) (w 0x9a41d483ab013a 0x185c31e409d8366 0x9a61f985d30ba2 0x2eac22487430be1)) (q (w 0x1d743c082690896 0x1ce427e8a5d0e26 0x128416e82e312e6 0xe8440183ab0752) (w 0x16dc20c88a085c7 0x2eac29e8904864f 0xc9a1b5c4e90d3e 0xf1417143818986)))))) (q (q (q (q (q (w 0x27423f84e90702 0xb8e40d87d70f76 0xe0643d861b1101 0xb741c0894f05ed) (w 0xe8627487bb0fae 0x16ac0b5818f0945 0x6540d2861b0afa 0xe841e583d106ce)) (q (w 0x13a4354847f05c6 0x130c40d87d7013a 0x186c4c542e38f76 0x345417b43a18d52) (w 0x20b41d081a514ce 0x38c3dd809d05c6 0x14140ac87d71062 0x2ca204ec17d1036))) (q (q (w 0xb8e354849504ba 0xbde354887b0651 0xb8e1c582e31059 0x78c171815d0fed) (w 0x1f5c0be881b013a 0x276071883102b2 0x2fd20acc1ab03d5 0xec126417d8d12)) (q (w 0x15843a0424d8082 0x206a01ac0351a9a 0x16dc5c2803512a6 0xf341e581950112) (w 0x128412687d7126e 0xec2fa89b30fee 0xd63f780410f76 0x15fc6a686cf11ad)))) (q (q (q (w 0x1fdc49b80350b6e 0x1043dd85f51366 0x27441887ef0076 0x1954278403581c6) (w 0x2262db896b11ae 0x1b640e6838707ad 0x26f418080d1049e 0x6c3dd8919068a)) (q (w 0x2134401409d8d5e 0x224416809d049b 0x2044197801b0f76 0x16dc5fa823b006a) (w 0xf9c5cd40899062 0xc064198be305c7 0xc04125868f103d 0x35cc19c802f01a2))) (q (q (w 0x16dc5fa841b082e 0x21c2125c4c30612 0x186c26e81d119f2 0x2f8c11682e28603) (w 0xbc18081b108e6 0x106c261824b1576 0xbe05c83090b6e 0xd82044c0890f9d)) (q (w 0x8b600581b1826a 0x19e1c980670c62 0x245c18487b70f75 0x2044044831d05de) (w 0x1efa044c831006a 0x47c068898d043a 0x20641c5882d09ce 0x92e00d87f70096))))) (q (q (q (q (w 0x74c25e840f00f9 0x1384096849507c6 0x2e744168471025e 0x6c3fb838b172a) (w 0x200c41287ed029a 0x2c45cf80c3018e 0x22b418483670e3e 0x92c40d801b0fee)) (q (w 0x2c40e487f88163 0x7ec4de40b186ce 0x170c5ec412d8466 0xf7a0a6c1d51246) (w 0x343c19241d3876e 0xda41ef41fb86b2 0xac2183c30705c7 0x17c23484610132))) (q (q (w 0x200c1cd881080bf 0x77c40140998f32 0xce663287f683bf 0x114a1cdc1df0799) (w 0x2dac1d643a18ada 0x98c1618813094e 0x1aec5d44263943a 0x15a095c8470256)) (q (w 0x89c121405788e2 0x233c318402d805a 0xea63fb81df074e 0xeae30483fd0b69) (w 0xf0637b82210485 0x34441e2c1af0fdd 0x24dc1e3c7f703be 0x347c60043d18fae)))) (q (q (q (w 0x20b412d84a487ab 0xdc1508b9717ea 0x6840c1844f07aa 0x1fdc1988935077a) (w 0x105c01a834b0f56 0x17dc2db874f00e6 0x96e11d88311036 0xcc463382cb1059)) (q (w 0x20c401a825b03be 0x29041a4425b9036 0x43c19882a181a2 0x6cc60b80330fee) (w 0xb2e41885f7006a 0x77c63387e91059 0xb2c3dd825b119e 0x96e40d8831006a))) (q (q (w 0x25fc1a080bf0935 0x258c32783c70662 0xf444b58413043a 0x1cc2e580350fae) (w 0xb2e08387ee817f 0x2fc3dd81310082 0x12205fc7d700e6 0x106403e889107c6)) (q (w 0x33f407b80f51062 0xd1449582330016 0xd2024c0810686 0x12434c8331115e) (w 0x4400a83d28093 0x42c196810f06ce 0x1043f786a90366 0x5c474813e8023))))))) (q (q (q (q (q (q (w 0x2244085863707c6 0x441078831140a 0x1a6c0f6882d01ba 0x1fbc35481b3001e) (w 0x150c6ad40118082 0xd7c2228447097e 0x22440fc85c907c6 0x83c24c88310d46)) (q (w 0x56354884303fa 0x3c341875d0b3d 0xf4c1b3832c81eb 0x3d635481b301ea) (w 0x143c1b285650935 0x1fac0a685430a2a 0x20c4169860d096a 0x1ddc008801501ea))) (q (q (w 0x77c1d383a5119e 0x1043f780490fee 0x4640d87bb0262 0x62441880fd10c9) (w 0x18ec44684ed0d52 0x56025813b12a6 0x3b4416855111f5 0xecc416404981a2)) (q (w 0x46408f819509ce 0xc4c1a940498092 0x12438c88470516 0x2b0c04d863907e2) (w 0x210c1038a051122 0x5441285f50096 0x3d616a87528093 0x20c403983d31036)))) (q (q (q (w 0x3f668281ad19fa 0x182c40d80731061 0x87416a82550ea6 0x33c3eb82e91916) (w 0x4640778bb8827f 0x12c07a83d3032a 0x4644e787d68233 0x13d42fa80731036)) (q (w 0x4fc3fb832b0d1e 0x3f45f341198636 0x4644018d5b035a 0x24dc3fb40fd864a) (w 0x4fe18182528233 0x3920a6c6e3079d 0x1d7c3b28afd0e56 0x1a242df8b2281cb))) (q (q (w 0x1f2407284150bde 0x3962fe8227062a 0x77e0eb86ed0b61 0xd82077c0ef0aed) (w 0xba644b81fd8266 0xba2189c8cf0841 0x1c41a14315919e 0xc6e66b89be80e3)) (q (w 0x1f2196c3310689 0xbec1ec434b839a 0x2521a9c3db037a 0x4cc03e40958662) (w 0x87c42343a586c2 0x14840358870843f 0x10cc0f68806874f 0x6aa1d9c8cf080a))))) (q (q (q (q (w 0xe0430d82c109d2 0x4cc0e8873e8357 0xb0632780308267 0x91403ac30500e9) (w 0xf243dc42458446 0xf6a182c369080a 0xef61b483910392 0x28ba1e3c0bd0cc1)) (q (w 0x11dc1ee43cf8452 0x186c275815887a3 0x17c13a800a82b3 0x4e409a854508d6) (w 0x17e030887102ce 0x7441db838707b5 0xf562b689de84eb 0xd0c068821d0f85))) (q (q (w 0x17621f3c331065a 0xf240c240f381e6 0xbb6176851707e7 0x224a225c2e50f71) (w 0x224a227c331137a 0x6c20e8575025a 0x1176467856a88b7 0x21ec189831500f9)) (q (w 0x118646786d4862b 0x1d8a234c48f0891 0xa94151844906ea 0x16c42d983c9017a) (w 0x5140b442a588fe 0x10341e480bd112e 0x1ffc2d68159199e 0x186c0e589e30bca)))) (q (q (q (w 0x1f620a2c4eb03d6 0xe7c40d446b8c06 0xec0a2882508d6 0x1fba0a2c8311022) (w 0xa921c0c4eb0702 0x20944f18d6709de 0x1f5c0e581450702 0x11fc07c85b2828b)) (q (w 0xa964f18d5909de 0x1f4003845d0a61 0xf24080840d02d2 0x16b43ff8ccf0906) (w 0x13ac0f585e50b66 0x278c15288250c36 0x5160a281cb1062 0x73c18f83970ec5))) (q (q (w 0x220c27485a5037e 0x186c43d88810356 0x1043dd416993c6 0x20940b481ab8fde) (w 0x5a60a288110a0e 0x9ac40d84e90505 0x1eec00788250c36 0x20c40b4881105ba)) (q (w 0xfca0a2c7d7028a 0x1a7c23e416980f6 0x73e1c28448837f 0x2f428b86ab0a91) (w 0x15c423441eb8792 0xcec1ba847c854b 0x16b404b81da863f 0x11241b18537030e)))))) (q (q (q (q (q (w 0x125426e87f3063e 0x11b204bc56d0bb2 0xdd422483f9070a 0x76c05e808f054a) (w 0x23e2f2847f0316 0xd920c3c6a90401 0xcc4467846100e2 0x1fbc411882480e3)) (q (w 0x4ba100c811028a 0x25f445b80b3018a 0x180c2448bbf07d2 0x1aac05e85a8854b) (w 0xddc02341218242 0x4860908762808f 0x11c09082dd064d 0x206c277847f02d2))) (q (q (w 0x20c4301882d054a 0x7b44678452808f 0x3c424541218ada 0xd8c26a86ab0892) (w 0x15b40f6847d0d3e 0x105a078c31f09ca 0xddc35f89df030a 0x616272856d0c9e)) (q (w 0x3c434881470651 0x11c090818508fa 0x8044128811028a 0x209400787bb13c6) (w 0x50403840479022 0x280c1a280eb028e 0x61a038c1630662 0xd14038832b01d6)))) (q (q (q (w 0x932038c6a90662 0x1792090c9e308c2 0x151c0e1881b1076 0x4844f1837506ee) (w 0x13ec3fb80f3105a 0x11c0a287ef1082 0x1842079c8311022 0x278c33d867708fe)) (q (w 0x5a46a3881a8243 0x3c441681210a2e 0x1aa443a88310d56 0x20c2078c2c113c6) (w 0x11c07980f119ca 0x278c03840f19022 0x1aa443a84eb0fee 0x51407980f100e3))) (q (q (w 0x280a078c0471022 0x193c23040f39a3e 0x2f414e808e8243 0x1fcc41785a8811f) (w 0x23e274847f011e 0x14f43ff848f03b5 0x10142f983c903d6 0x3c402381450866)) (q (w 0x280c1b3839a8283 0x3ce3dd81a501e6 0x3cc0b1c2990fed 0x204407880470356) (w 0xcc40a040f3828a 0x23c40d40f381e6 0x20b407983750a8e 0x3c40238145012e))))) (q (q (q (q (w 0xc9a047c9e31062 0x9ac40d84e908fe 0x20c430187bb012e 0x3c404789e305ba) (w 0x1f5c0a28811008e 0x23e19889bc808f 0x15ca078c87b0649 0x70c4f1847f06ee)) (q (w 0x13bc02584911716 0x11c525881b01e7 0x3c3dd88251062 0x211a0a0c811104a) (w 0xf1440841458452 0x16541ce840482d3 0x48c41d81c30b46 0x1aa40af8b110976))) (q (q (w 0x6160a084eb008e 0x1fdc275808f0089 0x11c0c281690282 0x33ec04c41698f76) (w 0x1fbc30d86a90fe2 0x5040b480ff0082 0x13cc20240999022 0x3744f1881b0a8e)) (q (w 0x21b421c4185905a 0x13a4307847f0832 0x25c41680dd030a 0x11c04c81a513c6) (w 0x5a407f88310282 0x186c12c40979022 0x2660af86a91062 0x7e400580a706c9)))) (q (q (q (w 0x233c19686a31256 0x280c04c8107028e 0x1aa4198808102be 0x10404b87ef0fee) (w 0x504408804702d2 0x25e44983dc808f 0x1ffa04cc3590129 0x31c45640a78a7a)) (q (w 0x1eec16083048283 0xf720a3c0470fae 0xbea0b4c1d10726 0x75c19883df05ca) (w 0x11c1db87bb0fee 0x19c42d74147828e 0x91c3dc83050792 0x51c3dd81d707be))) (q (q (w 0x51e02383b71062 0x1d5204bc421012d 0x2c2c2334185876e 0x6140d181951006) (w 0x37406f816907be 0xf242b682fb105a 0x1fdc3eb83b70a9e 0x616160840481bf)) (q (w 0x11c1db87f701be 0x25a06fc1470fae 0x2c241e18355119e 0x51c1e482fb02d2) (w 0xedc06f80990fde 0x7441d34097808e 0x209418e836706e2 0x200c224830b191e)))))))) (q (q (q (q (q (q (q (w 0x198446783630676 0x37c04c87ef012e 0x25e0a38047076e 0x2c8206bc22701ad) (w 0xed4031863507c6 0x1ab444884491036 0xdd42a387ef00fa 0xedc23088d108ba)) (q (w 0x1fdc19880bd0792 0x15b4416824701ae 0x25c0a387d70a9e 0x2092031c0471062) (w 0x166447d8007033a 0xf7c11a80d101f6 0x1fbc1a18345049e 0x240c0318803123a))) (q (q (w 0x35c3fb8331048e 0x153c1e4856d105a 0x20c407f8047076e 0x18e04b81470fae) (w 0x1f5c1db81850fed 0xddc23d85fe81af 0xd8c19d8449048e 0x18c06b8661080a)) (q (w 0x11c1db8831012e 0x25e1bb869480c7 0x35e0e8838707b9 0xedc0e8831907b9) (w 0xe8206fc7ef0606 0xf0c3dd414783da 0x20c451e881a830b 0x61e3dd88250176)))) (q (q (q (w 0xf7c3f781d70309 0xbd439481690eaa 0x6160238063076e 0x7441ed839101bd) (w 0x269a06fc7f7076e 0x12ea0cec3b703ae 0x132c412888b090e 0xf7c2ca859911f6)) (q (w 0xedc2a783c91146 0x6ae1db89a68347 0x10140d583771125 0x1fbc06e81a303b7) (w 0x76a0d1c3b71742 0x1eec0d1882d0ada 0x1fdc0c280df033a 0x37e0238063076e))) (q (q (w 0x37c0c2c44f0355 0x2042023c04700c6 0x37e0238063806e 0x21ec18a82ff00bd) (w 0x18841f78058833b 0x2bf4430405995b6 0x16422884750eea 0x12c42468d430c0a)) (q (w 0xa7c59040598a5a 0x1aac2c3843707c6 0x20b412d878b129a 0x126c34781ed0e8e) (w 0x1641d488d306be 0x6b443f858f0a9e 0x347c0ce853f0a5a 0x11c3fb82c1119e))))) (q (q (q (q (w 0x200a0cec8310c06 0x1fdc0ce81a3944e 0x20c441287f719ca 0x37e06f88110fae) (w 0x343c4df87f518d9 0x312c30c808c833b 0x874310831718e2 0x319c1a186f5105a)) (q (w 0x2dc1e98b610e26 0x3204401836d0332 0x14b40d684b1091a 0x180c198819d01e2) (w 0xdc3018633139e 0xcc441280471062 0x2363eb80df1022 0x347c18a88cb03c1))) (q (q (w 0x31c437a40b7919e 0x1c4c111825f15fa 0x1640c183a306be 0x123443f84b10b1e) (w 0x2dc03f81c70a5a 0x180c0ca88cf1a3e 0x1fdc01b86330346 0x20443fb8ce5104a)) (q (w 0x1660468831008e 0x343a05bc037008d 0xcc407880df99aa 0x31c4133885a8307) (w 0x1e0410e8621062e 0x2e2438983430dee 0x6642c7895b1516 0x2acc24684b1161a)))) (q (q (q (w 0x200c0c1852d06da 0x18cc198819512ae 0x30020c1c603104a 0x25841b38b49119e) (w 0x11c41880b70306 0x2044198808d032a 0x2a02cc7d700b2 0x23668f82930e72)) (q (w 0x148c2528d030971 0x215416d8b890236 0x1ebc1f181ad0b4e 0xc745c0833f0d16) (w 0x180c5c182ef17ea 0x11c41887ef0076 0xbda05bc7bb0942 0x46e41887f719ca))) (q (q (w 0xfb42ac84231251 0x148c2c5858f105a 0x2ca425f84e11036 0x174403f83e3097a) (w 0x16dc04d87a100fa 0x25cc3bf808d0626 0x6b46328d151006 0x11c35487f70236)) (q (w 0x37a046c8310c06 0xcc4195834705ba 0x2dc3548603011a 0x204402c88310f76) (w 0x4a453140598fae 0xbdc319408d8d0e 0x204402087ef01fe 0xb7415383d2816f)))))) (q (q (q (q (q (w 0x222c02381b3016e 0x204402087ef001e 0x31944b940b780b2 0x204431987f71406) (w 0x1a8c31885c881bf 0xcc4467877f09fa 0x173c04686f48237 0x1c4c48f89ef0c42)) (q (w 0x180c1b68a8b0332 0x9a42978724811b 0x1e7c046c08d1956 0x2a2c37d87010eba) (w 0x200c1b6819913fe 0x2c2c007888b0236 0x11c41886030366 0x46e19880410fde))) (q (q (w 0x6cc585800f0119 0x1c043ae879f0c06 0x27fc5468a8b0df6 0xcc408d836712e6) (w 0x3fc319883101be 0x204402087ef008e 0x2dc67180b700b2 0x1663eb80471022)) (q (w 0x2b145358ac31179 0xfbc2968955034e 0x23630180bb1282 0x25344b989370671) (w 0x6a440d83e9064a 0xdc10380f10a5a 0x20440238831104a 0xb2a05bc0590f76)))) (q (q (q (w 0x6843a040df835e 0xf341e582b9036a 0xbbc2db80bf11ae 0x41c3f7803b0bea) (w 0x128406f87f7126e 0x11c41887bb016e 0x2de40880590476 0x10400782cb1049)) (q (w 0x3e02c8811016e 0xcda05bc3ef15b5 0xc2411481ef069e 0x335442140bf8b6e) (w 0x14ca06fc331064a 0x3c601b87ef0942 0x1cc40d80491a09 0x3d46ad88e48237))) (q (q (w 0x206c08d8049064a 0xc6c22f404980e6 0x3f420c820d1086 0xd9c40d804b0c1e) (w 0x24dc06f84c31496 0x209402487f70662 0x11c007881101e2 0x206a024c0591062)) (q (w 0x11c00780df80e6 0x5406f40f59062 0x3c41880f10092 0x56023881100b2) (w 0x594008c0110799 0x1040d987ef00e6 0x204400a87bb0262 0x3c02c80471062))))) (q (q (q (q (w 0x11c0788830802b 0x16ec21a4049801e 0x8a40f740738876 0x11bc1f1807281bf) (w 0x14b42fa858f0966 0x78403c823880e7 0x4ec2768b8b121a 0x3c6025860f12a6)) (q (w 0x12c07880731049 0x54024860f035a 0x126418804700b2 0xde40d6841b0021) (w 0x5400780590092 0xbba007c0f5008e 0x3c4084011971e 0x159c0438588801f))) (q (q (w 0x56382878d0072 0x19da01cc30305c5 0x183c11c837717ba 0x12c00d830306d2) (w 0x240a024c831001e 0x1fda02cc3df05ca 0xc7414787d71236 0x12545b74073940a)) (q (w 0x1fbc3c88072810f 0xcc402c40739062 0x1240e4836900e6 0xb9403e4059801e) (w 0x1ce1988cbd060e 0x1c8c039845d071d 0x12602487d681e3 0x17d4023837b0021)))) (q (q (q (w 0x4620d87ef1062 0x3c207ac37700e5 0x162078c33106d2 0xef400740118022) (w 0xebc070804c80b3 0x13612081370336 0xcec33d84790891 0xe641be84331206)) (q (w 0x1014026882d03da 0x214c31a86371006 0x17d401882270582 0xd8c2bd404d86d2) (w 0x3d4219840500f6 0x3861988c6700e6 0xda42e3804d0fee 0x11c41880590092))) (q (q (w 0xf7a008c011001e 0x14b46b2404985e6 0x1661b387ce809b 0x1fda07ac01b07c2) (w 0xda407a80fd9742 0x3d63eb87ef0036 0xda407883870e45 0x1ea448e87f71006)) (q (w 0x1fbc07a881b1122 0x3d6008800f1062 0x203a08dc4e104e1 0x5cc4b181e90456) (w 0x18dc20985b7032e 0x46c41686650277 0x200c0268311104a 0xef42e3881b0fee))))))) (q (q (q (q (q (q (w 0x3d4008804706d2 0x1f5c007801b1062 0x3861b480e08237 0x20940f684e1010d) (w 0x351c0268311105a 0x200c07087f7044e 0x206c1b483bd0b8e 0x4407a811b0bf2)) (q (w 0x20c42db800f008e 0x21e05c8c848023 0xf74229818b0695 0xda4467838708ba) (w 0xf640c5876681eb 0xe1c219845307b6 0x7a400a411b919e 0x22543ed811107e2))) (q (q (w 0x14b44a183890176 0x12344134015834e 0x15920b2c52d0176 0xd7c1d983a504f6) (w 0x3d41ee88b3039a 0x3d61b488cf070e 0xe1c07a81fd1205 0x247440188cf076a)) (q (w 0xc0c07a41838f76 0x11c0c187ee8317 0x12f20c1c011001e 0xddc11c842f085a) (w 0x65e30786770cfe 0x4ac20f8335021d 0x16dc16c85ed0bd6 0x35ca095c5f70622)))) (q (q (q (w 0x10120ccc311075a 0x6f41ed419b927e 0x1f5c1c886591146 0x2a8c00a8a04833b) (w 0x664239819a802b 0x55c09586f70c9e 0x210a095c373034e 0x55e19581970932)) (q (w 0x6444883cf0255 0x148c12c412b8c72 0x4ec41684950256 0x281431a81571036) (w 0xc4400a888b104a 0x1eec3eb8303065e 0x13da00ac369033a 0x20400581bb02de))) (q (q (w 0x4ae40d8943104a 0x1f40958bdd0381 0xd1404783df0312 0xc0c1b483311256) (w 0x541408802811f 0x1eec3eb808f0fee 0x3c0238369033a 0x5641881830022)) (q (w 0x4dc07a8aa31005 0x214c120863705aa 0x89c01885f50f76 0xe441b480950fee) (w 0x2561888262811f 0x32ac06887951725 0x2543fb8331068a 0x22442fa803d02ca))))) (q (q (q (q (w 0x2c2c42986370c72 0xb041d94095834e 0x23441c183610fee 0x1eec04a8803119e) (w 0x60c00a8369011e 0x3c02388310022 0x560de834a8023 0xf62047c39306a5)) (q (w 0xdfa04ac7d705ea 0xfc407ac30b0f5e 0x4ae0bd8917191e 0x3c047c369011d) (w 0xc3425741378022 0xc845858b350d12 0x209209dcba5187a 0x4dc3f781579a36))) (q (q (w 0xd9c1ec4165808e 0x305c173417b9096 0x60e197823b0d7e 0xda40c4c7090bc1) (w 0x1fbc00781370022 0xda404a41978f76 0x3c0cb83c3083a 0x25609b87ef0022)) (q (w 0xda43dd81890fdd 0x69c05c813a8313 0x4dc04a86030312 0x20c40b284a10fde) (w 0x11e008800f008e 0x3c3eb83690e51 0x1c8a04ac011008e 0x11c1b487bb06b2)))) (q (q (q (w 0x60a09bc00f0022 0xda404c4165877e 0x25409b81650fee 0x3e008800f008e) (w 0x4630187ab0109 0x10741b4847707b1 0x2160ad835c808f 0x114a04ac3690e45)) (q (w 0x2660f683630732 0x204206bc2d501ad 0x211a09bc00f006a 0x12a414581b701be) (w 0xc2445689b3016a 0x16dc50286370c72 0x20c4007889104fa 0x59600d87d682b7))) (q (q (w 0x3c3eb80b10639 0x5943c888310bea 0x206a0c1c1370163 0x3c418823f0496) (w 0xc24647815a8313 0x1437b802e82b7 0x2b406f8b930dea 0x56c3dd882d104a)) (q (w 0x5c18e83670516 0x281445688910c72 0x16dc01a83090716 0x1600788310bea) (w 0x18dc3dd80c100b9 0xbe2fa8a050c72 0x17609680150ff1 0x2241b382851006)))))) (q (q (q (q (q (w 0x4dc00287f70fae 0x20c42fa8183001e 0x24c41c3884e800b 0xd400288110fae) (w 0x8743854005801e 0xf5c16a89030482 0x2b60e48803070e 0x3fc00881370fee)) (q (w 0x37e418891d0c06 0x90454a82211725 0x18e430182ef122a 0x23ca0adcba510a6) (w 0xc7451b8b5902aa 0x158c05182d70442 0x56c13587330066 0x2b0c01787bb0586))) (q (q (w 0x214c31c86030b6e 0x37c418800f1122 0xfbc10f8926805f 0x206c0db84ab09ce) (w 0x157c05a89c300aa 0x20c43018035047e 0x3c1c5882d01fe 0x1e743b0874c8147)) (q (w 0x4cc0b540b58612 0x245c18583671006 0x1bb43dd81d1191e 0x200c1c386c081bf) (w 0xbc4088133923a 0x160078035000a 0xbe2a985250299 0x2de2958639016d)))) (q (q (q (w 0x188a002c0050fdd 0x4b400a415b8ca2 0x154c29381e4825b 0x18e406181170dea) (w 0x2d5c342830d061e 0x141418e83231586 0x141bd800f1062 0x45e5ad87ba8187)) (q (w 0x105416f80130e61 0x194416c40138486 0x2214094805282d7 0x1a340bc8493013e) (w 0x20c43b586fd0aba 0x5ac1b9800f0d6e 0x1fba029cd4900ae 0x112c07e40578186))) (q (q (w 0x13ac2d985ad0202 0xaf440d846b104a 0x20c437682470fae 0x1421881d706f6) (w 0x15c00780351022 0x15c286800480af 0x29ac58740058fde 0x292c52280e5082a)) (q (w 0xe440e484c480af 0x15e1c58056813f 0x28ec4458ac3016e 0x1409b809f0c06) (w 0x18ba04fc831001e 0xd14061c0d118ee 0x1a3c445809f0fee 0x1409b800f1476))))) (q (q (q (q (w 0x20cc0a2409f8f76 0x1adc1d88ab91886 0x7dc55c86f881cb 0xb0c35b803d14ea) (w 0x40660087d71006 0xca442186910361 0x3943eb8803064a 0x20b2072c391052e)) (q (w 0x28bc244821d12a2 0xbc04d88470fc6 0x2b0c52580b70d6e 0x3c41885f51122) (w 0xbc0d88802805f 0x402017c0050722 0x1a3c348802f1086 0x3943fb8329064a))) (q (q (w 0x4dc1c88c391586 0x16dc04f80b7000a 0x34dc41885f5001e 0xbe00281370722) (w 0x27e05d81a70141 0x28600784a10d79 0x12c3a984e70bc5 0x1341c5881b105a)) (q (w 0xc0c00788310fee 0x15c41840e58036 0x1ad452d4057801e 0x155c597814d0116) (w 0x15c3fb8c67105a 0x13430180b71586 0x20c400280e50fae 0x284017852d001e)))) (q (q (q (w 0x8ec04f404d8f76 0x15c04687d680af 0x136418802f009a 0x2c4408f80ed0fc1) (w 0x57c1c5882d09c2 0x3c3dd801b0fee 0x1344458825026e 0x33c4014057800a)) (q (w 0x246a045c3830fae 0x22443d58a450026 0xe2c3eb85f5044e 0xa0a009c00f1062) (w 0x18e4276814d0a46 0x1b44502881b0ca2 0x319c41685571a92 0x20943fb88030d6e))) (q (q (w 0x20c4026800f0706 0x140268d37000a 0x15c09b87bb0026 0x15e35b85548027) (w 0x2f6a046c3831405 0xd5c0688125111e 0x1adc18883b111de 0x2094046889f1006)) (q (w 0x21f2050c88b001e 0x5bc4168891169e 0xc0c30785910016 0x57c040800f1062) (w 0x2dc029881a816f 0x1fdc046880314ea 0x20c42db8b9d104a 0x2840d3888b001e))))))))) (q (q (q (q (q (q (q (q (w 0x14026802f026e 0x8845b540538026 0x1dac42287331276 0x2b0c42988910c72) (w 0x3c5ce8b0b0c06 0x14c3eb8831034e 0x4e026802f0026 0x3140598529025d)) (q (w 0x101c4a08d650c72 0x206c1f487d70c06 0x91c32f82bd1062 0x143dd88310862) (w 0x3c00980351022 0x1360af8b10805f 0x91c15e8c990199 0x13ac0538123009a))) (q (q (w 0x75c017888b104a 0x1bb400288310f76 0x4c00780351022 0x193c35885a8805f) (w 0x11fc34a80f909c6 0xec44b6882d030e 0x1adc07f86ed0622 0x20c42fa84a1001e)) (q (w 0x3440128108809b 0xf7c45488a5032a 0x193405d860f049e 0x93a029c6ed0606) (w 0x2464162408d80f2 0x1fdc029881b011a 0x20f44018831009a 0xc0c326802f0176)))) (q (q (q (w 0xd440880050dda 0x2502026c013001e 0x206c1f486010176 0x160c25140539062) (w 0x17942d483f9038a 0x1444274834d0c4a 0x3c23f86950566 0x23600986ed000a)) (q (w 0x142c050c0d50195 0x15c477816d1752 0x1adc18883b112da 0x8c40c68448816f) (w 0x764421800b014e 0x9b448c81bb0ad2 0x20437684dd0d5e 0x4c208408182be))) (q (q (w 0x167412e8bd4814f 0x224c45480fb0376 0x1fdc04080a7038a 0x16dc20b8019016e) (w 0x227c40180ff1062 0x20f437683030c9a 0x2094046881b005e 0x2044002804d1116)) (q (w 0x66009800f006a 0xabc3ed8ab9108d 0x234432f88030d6e 0xa5c50287f70c72) (w 0x204437680050b6e 0x3c5618c39006a 0x1f5c4188603005e 0x19ea026c0130032))))) (q (q (q (q (w 0x20c4018864f17ba 0x1fdc0fa8c0c8103 0x17940e289030102 0x91c376847f09d2) (w 0x3fc00c87d71062 0x20440268825005e 0x14009800f006a 0x193c46b882c8103)) (q (w 0xf8c16a86770b06 0x2814448826b0c6a 0x16dc040881b0c22 0x1f5c01782470dda) (w 0x209444588310032 0x3c01a8811009a 0x1792002c0050026 0x4e37681d10c36))) (q (q (w 0x246200cc2cf098d 0x1af4007402f97e2 0x1eea040c189009b 0x2060408309191e) (w 0x2361c981c907ad 0x1322053c7b71021 0x1400786b30d6e 0x22407a8320816f)) (q (w 0x30404f827d0bea 0x38c41880a70f76 0x1f5c0408005001e 0x204436687ee8103) (w 0x38c04087d7000a 0x135c2684081801e 0x204412409f9372 0x116c1e183928103)))) (q (q (q (w 0x143a487ef1262 0x4c05c817a814f 0x1d243f786ed08ee 0x32e05387f7000a) (w 0xc04066c0b91159 0xd9c069839281cb 0x25b436784ce81a7 0x20b406e841311ae)) (q (w 0x34c18485b701ca 0x1eec3fb800f1036 0x32c00288310fde 0x143a487bb014e) (w 0x1f5c23b86ed128a 0x1400780351022 0xe4c0e58158814f 0x2eac03340cb800a))) (q (q (w 0x34e43883a700cf 0x1a4434f86c5096d 0xad43d7874481cb 0x9ac399893917ea) (w 0x20c43018689000a 0x1bb40b440f58642 0x9ac16a80f50172 0x1eec05380051036)) (q (w 0x103c1b58420814f 0x142f0841d084a 0x4e0538013014e 0x1fba053c0050e91) (w 0x1400980f58e92 0x248406a82448027 0x1403a8a950066 0x3564188603001e)))))) (q (q (q (q (q (w 0x1bb400981d705f9 0x1407a85e1000a 0x186c15e80ca81f3 0x4e09b80f90026) (w 0x132065c6c301c9 0x31452c404d8026 0xd9c2ba87d6818b 0x1fdc06381d71096)) (q (w 0x1fbc002804d02ca 0x28f415e881a81cb 0x20c4301804d018e 0x26c40a08118818f) (w 0x3943f780c70a46 0x31e02680050522 0x14e06380530f75 0xd52072c9310099))) (q (q (w 0x1fbc3eb80e51612 0x1402680c70f76 0x3e634b834881cb 0x19ec212842105a2) (w 0x34423b86ed08fe 0xd540a8810b0fee 0x2c241e189170c6a 0x14c3f78c3d115a)) (q (w 0x180c05d804d000a 0x31c3dd80e51062 0x14c4ba87ee80a7 0x14e06387bb0176) (w 0x14c02680050729 0x1340098824809b 0x11dc0e883dc809b 0x134029c3930dda)))) (q (q (q (w 0x4c0718811000a 0x1ac0334013801e 0x59c09a81fa809b 0x19e1c987ef009a) (w 0x20c430180050255 0x1d603a849e80d7 0x2e62063cd1b0025 0x22b44e180a30b72)) (q (w 0x4c04086030f22 0x3c25087f71062 0x1de440140a38392 0x1eec0e480a300ce) (w 0x20400787f7000a 0x1d2033c0130942 0x38c00280550a82 0x20c43ef86031872))) (q (q (w 0x4c2508081001e 0x3543cb4055815e 0x1f7c1c58055146a 0x38c00980811062) (w 0x1fdc033800f0942 0x103c65e83d680ab 0x1eec404876f1006 0x5dc23b80c5091a)) (q (w 0x1fbc1ac800f0a5a 0x12840408603018e 0x19e00288310026 0xe2c0338955102d) (w 0x20402a800f0fee 0x15625088310026 0x14033c4770119 0x16dc166864080eb))))) (q (q (q (q (w 0x180c11d804d0492 0x20c400984a10102 0x23600284770726 0x154002816f03f5) (w 0x194452440a3905a 0x3c0098aed16ca 0xabc55c86ff0146 0x23440186b70b6e)) (q (w 0x1eec61c806b0fde 0x180c071847700ea 0x20c400984a10102 0x141c98055001e) (w 0x30c377876e80d7 0x31c3f7800f000a 0x23602a801300d6 0x162c085855b01cd))) (q (q (w 0x25540d380bb0426 0x123402a832f011a 0x180c03580c50a5a 0x3c00984a10102) (w 0x128407188111062 0x1ae4128055801e 0xab203ac0750f75 0xbec03e8105010a)) (q (w 0x2061c981bd039a 0x34a042c5230195 0x1343208105002a 0x1417a83931062) (w 0x2fc41980a0811b 0x3c1d888ef00ae 0x20c42db80550026 0x190413c8bd880af)))) (q (q (q (w 0x15c401804d011a 0xbd42db85f50112 0xe2c00283930fae 0x3c00983090c8e) (w 0x1ac3fb80a70fde 0x2d202bc0751062 0x15c3018ba5005a 0x1ac3fb80a70fde)) (q (w 0xb603a800f1062 0x15e1c9812d0ae9 0x162c044c1950ae9 0x4c002800f0aa6) (w 0x2860be8646811b 0x6000802714a5 0x9c54a81550de5 0x20c40098603000a))) (q (q (w 0x28e22c8148804f 0x2bb4470800314bd 0x194439a85ed0da6 0x28c29a876d0f0e) (w 0x16dc2fa850909fe 0xc2c32386b7065e 0x3fc3eb80571006 0x1d243f7800f0026)) (q (w 0x140168055104a 0x163a001c0751062 0x4c1c98d5f0112 0xc0468a05000a) (w 0x20c43eb80050726 0x19442e6834280af 0x20b435785f500ae 0x1f5c17a800316ca))))))) (q (q (q (q (q (q (w 0x1401683931062 0x297a001c00f0026 0x2bb42ad85850002 0x1c9c2e786150da2) (w 0x1db43c385b90d66 0x202c5d280550a6a 0x20c400780130c06 0x1a343d7879a8003)) (q (w 0x16dc429863d004e 0x154c41984ff1866 0x202c000843f0d6a 0x4c03a832f077e) (w 0x1fbc0018603001e 0xb402a88250e92 0xc72000c831000a 0x1bda013c685016e))) (q (q (w 0x88438d86fb0142 0x19442f68aed044a 0x3c01386e30882 0x16dc5d28013000a) (w 0x792013c83110a6 0x1ad42a9863d0f02 0x224422b8027087e 0x180c000854110a6)) (q (w 0x20943a487ef0006 0x4c002800f1062 0x603a83bf00aa 0xe009887d001d) (w 0x2042000c001026d 0x154002882501ea 0xb600280f4804f 0x1eec3fb80cd0001)))) (q (q (q (w 0x2ebc08b4057804e 0x194432a883880eb 0x17342ab80db00fe 0x20b42fa875b03ba) (w 0x1404e85750492 0x20c436c8367034e 0x45c1b888030f76 0x1fe000800f0026)) (q (w 0x1fc3eb86030275 0x1543dd81a70172 0x1d400988310002 0x9e013800100ae) (w 0x9a02ac02d026d 0x4202bc0550162 0x15c418802701fe 0x4640887f700aa))) (q (q (w 0x32f400180850841 0x13b420e82eb032a 0x20b46a4881b0bc2 0x4c0078001000a) (w 0x44013802d18ce 0x3a000c06b026e 0x172c000c001006a 0x1657180008007)) (q (w 0x2007c14b0001 0x1a94434401195be 0xd8c1e340138002 0x63c2694027876e) (w 0xd63528000805b 0x202ac8510001 0xff400040578c1a 0x1d61fd800080d7))))) (q (q (q (q (w 0x203fc6a70001 0x182c0004085841e 0x23664a80008113 0x204ec5c30001) (w 0x177400040a18b8a 0x29e2ed80008147 0x2057c4090001 0x175c00040b18baa)) (q (w 0x2de2018000816b 0xfda05fc6450001 0x100400040c38006 0x31e3048000818b) (w 0x2065c2050001 0x84400040cd8432 0x3560ff800081a7 0x206dc63f0001))) (q (q (w 0x1e9c00040e38776 0x39e232800081cb 0x207ac54d0001 0x10c00040fb979a) (w 0x40645880008087 0x2082cbf30001 0x242400041098c86 0x47e5bf80008233)) (q (w 0x2091ca0d0001 0x304400041259962 0x4ae47880008253 0x2096c85f0001) (w 0x2dcc000412f95a6 0x4ee0dc8000826f 0x20a0ca070001 0x49c0004145978a)))) (q (q (q (w 0x52626c8000824f 0x20a5c2890001 0x140c000415199fa 0x57e231800082b3) (w 0xa6a0b2cc930001 0x1d2c00041678006 0x5ae1fa800082d3 0x20b6c8e70001)) (q (w 0x18ec000416f9216 0x5e6396800082ef 0x20bdc1d50001 0x177c000417d852a) (w 0x61e12980008307 0x20c4c2d30001 0x1b4000418d901a 0x63e4e5800080db))) (q (q (w 0x20cbc5930001 0x80c0004115822a 0x66e15f80008333 0x20cec64b0001) (w 0xa3400041a18ea2 0x6a657980008347 0x20d5c20b0001 0x9bc00041b5842e)) (q (w 0x6e61178000836f 0x20ddc2e10001 0x1ef400041bd8412 0x71638a80008383) (w 0x20e3c78f0001 0x215c00041cb858e 0x75642e8000839b 0x2052c0a50001)))))) (q (q (q (q (q (w 0x40c000416182c2 0xe00180288207 0x2014c3ab0001 0x4fc00041d994da) (w 0x60418000827f 0x181c0d382a1021d 0xd9c36040838066 0x148c2e0410f8f9e)) (q (w 0x106020881083b7 0x78601a851d0015 0x2a20f2c0af0025 0x78407b84db005a) (w 0x6a4195402d892a 0x14404841e1806a 0x4dc01a84bb047a 0x1f5c4aa881a80a3))) (q (q (w 0xac20f4c8250f76 0x1fda073c0e7029e 0x45c1c9405b80b6 0x27543dd41eb86ce) (w 0x7d61bd8b8e83df 0x28a0fbc8771005 0xe1c260407580ea 0xec09e41f983a2)) (q (w 0x11dc046867e83f7 0x21c20fec6ed08fe 0xf420ffc04d0726 0x32444c42018dda) (w 0x43c3f740c987d6 0x39e04680e6821f 0x200a101c07f1475 0x1fbc3dd820595b2)))) (q (q (q (w 0x14b40f787ee840f 0x6d405141ef904a 0x7d441240a3818a 0x1bb423b83de818b) (w 0x4f440841b583ae 0xe9417d805e8413 0x17e20e842105d2 0x5ec25f80d318e5)) (q (w 0x5ee0c4806b006a 0x2c11986991779 0x3ec12a810117e2 0x62402b82f50356) (w 0x325c35c811881f7 0x73a080c17b17b2 0x125c63981a102c2 0x46601a84bf0d42))) (q (q (w 0x1f9a0b0c09d0891 0x5ee3f287cd019e 0x89c4fb81c11059 0x1fbc3fb87d70612) (w 0x342a0c4c1010f76 0x1a6c1c38361176a 0x73e01a84bf02be 0x2f6404e838d02d5)) (q (w 0x5a208cc06b0232 0x46608c80a10332 0x2f6404e862702d5 0xe1c03581c1039e) (w 0x1fbc08c891d1006 0x632080c1010312 0x5aa08cc0350932 0x325c5ec809d0d72))))) (q (q (q (q (w 0x1ac1c88119097e 0x1d2080c101006a 0x1d60d58057070a 0x17a080c1011049) (w 0x1dc435580810276 0x1fba040c1010942 0x1f5a02dc7bb00b6 0x40208cc7f7052e)) (q (w 0xe1c02e416980b6 0x1a7434880f480bb 0x4d46a8884681eb 0x11241b0861304fe) (w 0x5ae3b883871756 0xd7c03481f30435 0x1ae409d81031642 0x29ac29183e302d6))) (q (q (w 0xc3c4ba85970f06 0x304647868b061a 0x1dc402e87bb0fde 0x2041c3810102d2) (w 0x2062f3880280d3 0x80c03482070201 0x4a40b7811480d3 0x40601a806b09da)) (q (w 0x13341eb80ef1205 0x2540e48c670ee2 0x406063810081df 0x19c0344103904a) (w 0x2561c3809480cf 0x12603983690091 0x8741c38c431005 0x7243df87f90072)))) (q (q (q (w 0x2aea039c0690fee 0x1b3c0ba865119ea 0xb7c4018861012a 0x26cc120836f05ae) (w 0x1f5c35f85fd044e 0x3fc3fb830900e6 0x1a408180670fde 0x17f448e80ac80e7)) (q (w 0x1fbc039801b0fae 0x19e101806900ce 0x37a034c0c703f9 0x29441280c11092) (w 0x1ce03387ef0f76 0x2b6274861b02c9 0x1ca06fc2970fed 0x240a039c0670cbe))) (q (q (w 0x77c15181a30322 0x74415e847f0dda 0x19e033807309de 0xbe02b8085005d) (w 0x209202bc8ad0fed 0x2e402b407382ce 0x21603387bb0fde 0x48c26f85231349)) (q (w 0x1fbc05c81a7092a 0x21435780670f76 0x512042c06703de 0xbc3fb807309be) (w 0x2092017c4c300ce 0xcbc3c440738232 0x42c585848d00e6 0x704412852d0176)))))))) (q (q (q (q (q (q (w 0x21401787d70bfa 0x106c26187bb034e 0xdec093402f80ce 0x3ea039c0b91096) (w 0x19c03987f7076a 0x348441240738fde 0x1fbc0338073010b 0x11bc063825080e7)) (q (w 0x3ee03585570b1a 0x3ec19888cf1a15 0x200c20e80d1004a 0x2c241da86d90222) (w 0x1cc02b8d21104a 0x20b43f781a70172 0x15e01780670f76 0xeca039c07f0655))) (q (q (w 0x233c1af83610aca 0x31c1b481cd0706 0x7741ef40fb8052 0x8dc03c807b0592) (w 0x1e60638369039a 0x27da03dc15100ad 0x89c07d88030622 0x298441287f70a76)) (q (w 0x3ee3eb882d00ce 0x4ac081c179097d 0x148c2c6846f018e 0x69c03f85570426) (w 0x42e530882500d6 0x42c19880790685 0x1ec530882501f6 0x106402b87bb105a)))) (q (q (q (w 0x61a017c067005e 0x15e273804b00ee 0x55a03bc0c70389 0x1e63f780670382) (w 0x15c633808b0fed 0x15e01780790022 0x1de276806b00ed 0x4aa03cc4ed02c9)) (q (w 0x1d5a03dcb2f08de 0x3640bf851306e2 0x1afc1138c19100a 0x5dc3eb85fd0fee) (w 0x3c403b40d98fde 0x148c03d80d900ce 0x19c1df84ed00f2 0x15c4168419005e))) (q (q (w 0x20b403387ef010a 0x4fc3eb407780ae 0x1cda03cc02f00ee 0x187443086f70f4a) (w 0x256400b80b3007a 0x14ec35f8311129a 0x20b4244852d0fee 0x5e11d83831006)) (q (w 0x5344a6844d165d 0x155c35b86d10ca2 0x200c03c801701c2 0x4441283830a5a) (w 0x1dc03f81bd0ede 0x106c0178057105a 0x4bc195401780ce 0xbe01a818f0932))))) (q (q (q (q (w 0x51c19d80f50891 0x15e00b83b70132 0x1bc2d782150af1 0xacc0218893017e) (w 0x1a41db8067012e 0x131a021c01708fe 0x5f408f869505a2 0xa8c021406f80fe)) (q (w 0x8da021c0170566 0x31c0d1812d05e6 0x77c287854a80ef 0xaf423f80c7136e) (w 0x1e600b84ef00ce 0x245a03dc0170149 0x5c033806906f6 0x1ec41287bb0fde))) (q (q (w 0x1a400b806e80d3 0xa8c3fe86b880df 0x138c2b789030cfe 0x21606386ed08fe) (w 0x6541a0896f07bd 0x94086811101a2 0x20b444c83e3086a 0x1bb406380850832)) (q (w 0x19c05d801708fe 0x1bc3eb85fd01be 0x19e3dd807b104a 0x5c03484e9005d) (w 0xd0c35c8076805f 0x1f5c06f8331004e 0x1eec02b84190086 0x5c03383b700d2)))) (q (q (q (w 0x1062017c02f104a 0xbc00b8079010a 0x13c12b401780f6 0x2bc154806110c6) (w 0x2340a481ab0562 0xbe18180170726 0x2c22480d51601 0xd8443181350272)) (q (w 0x4c0af80b706be 0x82021c01703ca 0x5bc361827f0362 0x200c0218c91038e) (w 0x224017803510ee 0xe1c0fb40438fee 0x22401780430fee 0x194401402f8fde))) (q (q (w 0xd9c1b8869d03b2 0x6ac08b80a7015e 0xd4286808d0292 0xbe3f78089005e) (w 0x41407680d50041 0x12f404f811d0d72 0x125427085c10afa 0x105c04480350a76)) (q (w 0x952010c1c9002e 0x2340d582a910c6 0x86010802e8087 0x22418180fd0085) (w 0x1fbc02c80210fde 0x6ac04480e68043 0x84412402f85ea 0x1b3c5fc84548043)))))) (q (q (q (w 0x201460c822712ee 0x1f5c3ce87610caa 0x206c3fb87bb0d7e 0x10e00b87d10fde) (w 0x15e3dd8b350fad 0x1963f780599036 0xaa021c0210085 0x1fdc29d87d703b6)) (q (w 0x1f4407f83bf006a 0x843f78825002e 0x1b3c0a940438086 0x1fdc35f87d7100a) (w 0x8601080430fde 0x2bc02784c70125 0x524071808d038e 0x2132021c0350356))) (q (q (w 0x10c02e8803050a 0x1fbc044830302e2 0x143401080170036 0xc0c0b880430fde) (w 0x5c010801b0112 0x146c0544043904a 0xb407b84db02c2 0x794009800b016e)) (w 0x4e3578495082e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,60452379140432347580080181),(1,17614238560736286845820823039488802841),(2,12617949228),(4,100616589533331),(7,14295670953),(8,1540277),(9,4462662491402939623142891732328545),(10,106114550341660),(11,1646785),(12,131407344394367),(13,106115154387097),(16,7121262966548638474324),(17,109963444953193),(19,986394433548173408),(20,117111478722604),(21,21103604043872494532717905951670370328),(22,334875404102329859011795168327163335139425),(23,7822320313293813915692),(24,7382425641),(26,2007253),(27,116560312934465),(28,106114214789246),(29,4362575925),(30,32438613254179),(32,12885336089),(33,7121253953302069780564),(34,7969817694243189366880),(35,106115422470188),(36,869295344135118974),(38,869297541882413084),(40,4462664967585729340725205128126610),(41,106109314891804),(42,1153051258321666193),(43,6198790609240982986781),(44,7379454317790612594717),(45,100067638968405),(46,7121285486198861791260),(47,619034099832415186345466888220),(48,79724055724060),(49,116561118920801),(50,7379508369785925410845),(53,14295834821),(54,100616656674969),(56,35394590058602360987787927680123846685),(57,1482916),(58,112713432113196),(63,2007221),(64,837716263492231193),(65,74355689851519970721374233),(67,247727119583649817),(68,1908905),(69,869298644079411255),(70,1941548),(71,106111328157724),(72,7969894252137246015620),(74,869297542688391196),(78,1925347),(80,1859747),(81,1062977068898230316),(82,14295834720),(86,117111478026268),(88,15637979301),(90,15906414757),(94,122610244370528),(95,1941709),(97,1459212463857246212),(98,954816450873630749),(99,1908937),(100,391859901724794885),(101,12148056227),(102,12148056197),(103,3959873577),(105,11342749829),(106,11342749859),(107,9445602263278152982556),(109,1941739),(112,869295343665135713),(113,11342512172),(114,1062973771169169572),(116,495234352915852610619107860612),(119,58337607614451318371655708),(121,905316444102705248),(124,138000991568022),(126,100059115266077),(128,14295834777),(129,73753035276653810217943221),(131,117110136447020),(132,1058449278337572908),(135,106115087368288),(137,507614962566603453970093580332),(141,9445840957363046039580),(144,1153024321225998447),(146,128657491927237),(152,14228324417),(153,869247508197777436),(155,120960776315013),(158,116556755902524),(160,1108014715245314235),(161,981886983952621597),(164,13154721836),(165,140751448383532),(167,116561655931021),(168,1482921),(170,34636696854536),(172,14295670917),(173,4686022493257574662186),(174,527417771770229841643113553961),(175,138003474981051),(176,15235498188),(177,100059920572457),(182,1482885),(183,134156191072452),(185,53881908830246),(189,837769598330011700),(193,1044959372995371172),(194,869295344738877536),(197,58337570639867037819969564),(203,12953493548),(204,11074297900),(205,9003056067343256150060),(206,1044952225296973868),(208,1062973771168653356),(209,1153051260469248096),(212,12148056108),(213,11342749740),(215,4362526773),(218,106113140523052),(219,100617059328044),(220,8560081979954259320968),(221,900826040628486240),(223,9445804940662265593952),(225,95668317397088),(227,134156190556324),(228,106113677860892),(229,8707822575626961051692),(230,1044952225028677795),(233,869291495844200544),(234,9224471033375448555683),(235,106113677860960),(240,14295670828),(241,815235653717196865),(242,8117526769114197041249),(244,7822320299547502059549),(245,869298642132312108),(246,16577650814),(248,95668787273893),(250,436895896656257053),(251,102258272804909),(252,869297543761887260),(253,116556755902517),(255,8117436689975360192540),(256,869298092913721388),(257,12953493532),(258,102260286070809),(260,116561118486588),(278,9224218816399931375644),(304,571989591423557673),(306,1360467971391342600104274465262375585578090500),(313,75566645439072129009442860),(314,869297540876206108),(315,9224444023324233981996),(332,35737819258921),(339,16376045629),(341,8707655929794820931628),(344,8707709976288884260908),(349,100067638255661),(358,11476992167),(374,77378668843675153561550892),(379,117110135423004),(380,11879653420),(408,16577388670),(409,1071984269495500896),(413,16846250110),(414,262471701295337344596623695888),(419,1107986120626798633),(424,102266795687989),(426,106115556130860),(429,4685941416916926586902),(436,17248559230),(442,16040943742),(443,16040452222),(451,106115557187612),(457,106115556016156),(474,29140078272537),(475,141300197212256),(480,14647183191427826909188),(484,122606217838688),(488,1153027620096704556),(490,65289927250955012343316576),(498,869295344537772128),(499,824228008021385289),(511,9003002018649834332322),(514,140753462083710),(526,106115557187628),(531,468422194901843976),(536,106114214731872),(542,102816485244956),(571,12953460780),(573,14027432032),(576,4026966051),(577,14026940512),(578,941364485729419361),(590,9076770979995400216723),(598,71637009173873398717079648),(604,120960776315076),(611,131407344418943),(626,119311441272928),(629,119311307055200),(635,977398780306587745),(640,1130532163961700479),(646,83566440849437),(652,1108019663920160987),(656,121510330736668),(667,121510733455456),(670,121510330736736),(689,4021719004379605180441),(694,122609975935072),(717,122609573568608),(720,633896635408437080145481965664),(727,9445732885816805687392),(729,9445723876418527690848),(739,1153027620029767833),(761,16845996158),(781,121510329843740),(804,8043627189635743055916),(809,57177356419089),(815,106115019571228),(823,9224444015624162623584),(825,140752387956862),(841,124809067012292),(863,12215189614),(864,12953550944),(874,1153058959533727870),(875,92365956448264),(886,17248559200),(893,217706389553168),(899,105557210341421),(907,98960409075757),(942,3252549),(945,9445804952206936621100),(952,120409476784156),(961,46734747738132),(985,9003002018649834012804),(994,360328107062009881),(999,12214304821),(1000,13423149161),(1002,60754167571713968986038317),(1005,409874299294556185),(1006,122601385640009),(1016,1098999269787607136),(1020,106115489931424),(1026,34088551882793),(1034,1098996520873361436),(1044,4685941422415625396241),(1045,32439150157844),(1054,106115422920800),(1063,12482682925),(1081,1098999269854716051),(1082,1098998719897084000),(1083,32439284441133),(1086,572010485164728352),(1090,3911115109377417396240),(1091,977396031057952864),(1101,71333338764831306229579820),(1107,954878033189175392),(1116,122609573044256),(1123,124809335472341),(1124,7121267468501750423699),(1163,46733271146521),(1166,3959857197),(1168,328785314464317460),(1179,12282175574),(1180,328785314934104084),(1188,97317987090473),(1189,106114684493920),(1197,436884902009765917),(1200,292766964148150304),(1206,391847256133091353),(1230,53332421566534),(1238,47834460635158),(1241,4026982453),(1258,50583239565337),(1265,17248010336),(1279,292766963879583761),(1293,138003475005653),(1298,3136275280045185146885),(1306,436871705521192977),(1333,53332421550100),(1341,25692736069540179337207812),(1349,292766965087723561),(1353,1783461189653897241),(1354,468400752277266437),(1359,328785314866995220),(1371,74355690090227795012984873),(1378,184663529318678545),(1408,1058448727910678691),(1412,32439150026777),(1413,184665178854596613),(1431,572010485164728400),(1444,102258943959085),(1445,16321753078515690612342788),(1446,46733271146515),(1483,968391031162069145),(1494,4685968447862351781961),(1499,3578997148809330630676),(1516,128657693253660),(1523,756640475553046560),(1535,32040113307019470459617296),(1547,40135865737241),(1554,328785314934104086),(1587,14429905049),(1593,117112149655684),(1599,51682885648457),(1602,247727119583649812),(1607,46732801359897),(1608,128657692196892),(1611,121510733455388),(1642,135252212392083),(1644,571992890361061405),(1649,436884901003075613),(1674,292758717542432797),(1677,53332018634781),(1689,6235729168024661573778),(1692,968374536876777616),(1700,824228557307437129),(1709,103916399665180)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2480832 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x146403e8d390325 0x140400a80610a3e 0x75408481b70562 0x5c00940618332) (w 0x2840e5806080cf 0x12540468477006a 0xb400540618d5e 0x148464b81610342)) (q (w 0x105c357806100ce 0xb60f58017011a 0x109a030c0350f65 0x5c40d882d0066) (w 0x66407283e30f76 0x2340f280610142 0xa033c01709ee 0x267432a819f08e2))) (q (q (w 0x2eb443e8b2f0c26 0x32440198413084e 0x148c00b881b105a 0x1f5c01680670f76) (w 0x10c3f780170fa2 0x1fbc00b80590042 0x57c40140038086 0xd400981d5123a)) (q (w 0x4e0108495002e 0x112448e81411005 0x1abc0098521192e 0xcf2009c021092a) (w 0x1f1432a865108e2 0x104c2ab8bad1052 0x4c3dd87d7105a 0x10c00b87d11036)))) (q (q (q (w 0xe3f780030a1a 0x206c009cd491059 0xb600b8417172e 0x206a021c38701dd) (w 0xb40014059802e 0xba001c8250042 0x16c0014021802e 0x13c089840a805b)) (q (w 0x38c12a801d083a 0xc0c0d581490042 0x17a00ec0170112 0x13432482cd01f2) (w 0x81423b83930ee2 0x24e4490819501a2 0x1643dd87d70182 0x128400b801d03d2))) (q (q (w 0x863f7802d0006 0x143402e80810f75 0x14ac0ad8884805f 0x158c14386850d12) (w 0x245c64789d505ae 0xcc54f8a350dae 0x3040178a6b0fae 0x8440d85fb0f76)) (q (w 0xb400180170fde 0x9540a7889a8043 0xc0c0d58149011a 0x7fa016c0170112) (w 0xefc0e4802b0a46 0x1fdc067880301fe 0xb43e887d71a36 0xb63f784a1002e))))) (q (q (q (q (w 0xb440d8d49126d 0xb60018021002e 0xac32983b917fd 0x19543288227100a) (w 0xe1c3fc86bf0fae 0x7d40e488771006 0x17ec07f83bf0fee 0xae00b87ef1036)) (q (w 0xac0628043109d 0xc25087ef005a 0x8604780038042 0xddc33d88b90809) (w 0x11dc1ee8195002a 0x561c98369011a 0x52c02a819d0909 0x23400b80890356))) (q (q (w 0x206c412836900ae 0x5c01080030fde 0x7403280148043 0x5c00180210942) (w 0x760c581f6802b 0x1fdc00e8c170fad 0x5440d80030f76 0x1fda00ec7ef002e)) (q (w 0x1fbc010c7bb010e 0x46a00ec015003a 0x1fbc42783690662 0x76001801d002a) (w 0x5400e850d0fdd 0xe404a817a802b 0xda41e8401d8392 0x213a015c3930392)))) (q (q (q (w 0x7600e802b012a 0x11c40183711365 0x543f7801d0fee 0x743f780fd0006) (w 0x5407080150006 0xd440a40038006 0x10ac01280e2802b 0x5240a583e308de)) (q (w 0x1642fd87d70dda 0x200a012c003003b 0x2094060882b03f2 0x1fbc3eb80150f76) (w 0x6ea00ac0250006 0xc010802b802e 0x943f780150fae 0x10c43eb4015905a))) (q (q (w 0x5600180150043 0x104c184835b12d9 0x206c3fb80dd0bf6 0x5c01587ef0f76) (w 0x8400a87d70006 0x65410040158006 0x2e4584893906aa 0x206c02987ef0f76)) (q (w 0x4cc3f74021802e 0x1fba012c0030042 0x1eec0108025076a 0x9600a80218006) (w 0x26cc120837b01ad 0xf92015c5fd044e 0xac3fb894b1292 0x6d437685fd109e)))))) (q (q (q (q (q (w 0xc00a80250fde 0x9605f867a802b 0xd42015c00304e9 0xac401808f06de) (w 0x1fda015c7ef002a 0x8405c801d190a 0xac00187bb0fde 0x840c287d6803b)) (q (w 0x7600e80150006 0x5cc34387dd0809 0x112404e82728043 0x120c23d807d0be6) (w 0x2f41e4808d0ec6 0xae018864f080a 0x7b427281bf09a1 0x193c010882d0ada))) (q (q (w 0x82016c2270062 0x1f5c416864f044e 0x43a010c81b0d7e 0x75c024402f8006) (w 0xc00a801d005e 0x560a887d68007 0x44001401d8006 0xc11d808a8023)) (q (w 0x463fb801d0022 0xa017c1510005 0x20c00a40318406 0x16400180110d5e) (w 0x4402c87bb0026 0x4c0088c670062 0x72009c01100b2 0x1eec40d81a7184a)))) (q (q (q (w 0xcc41a280d1002e 0x7600980310022 0x4400e801301c1 0x2c405a867e8027) (w 0x4c25d84bf110e 0x76001807f0656 0x112201cc1590005 0x101419d859b004a)) (q (w 0xbcc1bb81d30daa 0x440098027076e 0x940f8832a804b 0xcc41a1807f005e) (w 0x16ba012c0030022 0x221c0a1851b0a2a 0x1a6c00480910152 0x2666a80eb01d2))) (q (q (w 0x14f429b85a10891 0x5c00e83df095a 0x7600986ed0006 0x31cc00e88c90021) (w 0x1fc19580cb0016 0x7601c802f0006 0x29ec3c1826104c9 0x2a7c0868ac50fb6)) (q (w 0x1adc019803d144a 0xd9c40187d70176 0x20f4017882500b2 0x65c197865f0d82) (w 0x4c3dd80030022 0x2a00ec025003a 0x5c19580cb0012 0x4400d816d00fe))))) (q (q (q (q (w 0xc2e381d70062 0xe00e80130dda 0x1eec00180410fdd 0x4600188108013) (w 0x8b2009c1510011 0x57c6ad80cb019a 0xcec3374017887a 0xbdc004401b86ea)) (q (w 0x2f6408183fe803b 0x1ac063816f039a 0x258400a402580fe 0x1fc15380090022) (w 0x440d980278012 0x22017c7bb003a 0xf0437d40298052 0x27fc58581550156))) (q (q (w 0xadc3eb8033176e 0x17ec0d683cd12b6 0xa440d81070022 0x12014c009005e) (w 0x16004802906ce 0x1467180130fad 0x163dd8011005e 0x109c214844d0185)) (q (w 0x2a2c549875d152a 0xb7420985fb004e 0x5443eb80330022 0x2d2440d8803105a) (w 0x7405680170fe2 0x1284004807f0c36 0x22002c011000a 0x3c004401383c2)))) (q (q (q (w 0x4c1bc81a517ce 0x163dd8011000a 0x1600281310021 0x40440d400981fe) (w 0x35241f3400f800a 0x1fbc0d787f7126e 0x1400780110bf6 0xa64009c2f7001f)) (q (w 0x5741988346802f 0x1fda00ec005001e 0x5416e801d002e 0x3c012881b0bf6) (w 0x3a009c0110026 0x20440d68d1503c2 0x3c00a80030026 0x60c0928692801f))) (q (q (w 0xd443a84eb038e 0x4e0448005001e 0xd443987f100a1 0x5e002800f09d6) (w 0xcca00ec1af0021 0x1fdc02282f10cb6 0x12ec25e8125003a 0x35406987ef18e6)) (q (w 0x21d427580890026 0x1f5c002800f006a 0x199c33485b28027 0x6dc0cd82770386) (w 0x36c00784eb006a 0x2c04401401d800a 0x6c185821d0002 0x31fc2a7831d0482))))))) (q (q (q (q (q (w 0x7416e881b105a 0x121c3f7803b002e 0x12ec463800b024a 0x4dc50d87f10972) (w 0x21d400884eb10e6 0x4c2fe823b006a 0x6002800f014a 0xdd401686d50fed)) (q (w 0x336422489e30676 0x186c29e87ef1036 0x4405284170002 0x4c007803510ea) (w 0x4e00a8001800a 0x44000800f03c5 0x32c0304015800a 0x1c40b6832b0c36))) (q (q (w 0x278c20b881b005a 0xd40088015014a 0x8ec000800f09d6 0x600180050026) (w 0x4031400f904a 0x226c12b40138006 0x140d5803f003e 0x131c02581b8802b)) (q (w 0x1422184470816 0x111400c40178002 0x40a7840b0556 0x4241b382088033) (w 0x5c00c80750892 0x229c0a5867913c6 0x52400980150016 0x23404481ab05f2)))) (q (q (q (w 0x1fba00ac0030002 0x4008801783f6 0x23406380a28033 0x1fdc4f1802a8037) (w 0x5400980190fae 0x5e0008016802b 0x6600284e507a9 0x2d3400ec1811695)) (q (w 0x104c2408c7f135a 0xec40d882d0912 0x105c00b80190fde 0xcbc005800d0036) (w 0x2400880150026 0xbb40d1400d801e 0x6e00289e3011a 0x2d3400ec0c90039))) (q (q (w 0x12242098c7f135a 0x105c00c881b105a 0x5c3f7803b0036 0x4c008800d03ce) (w 0x3c0048015065e 0x4e38387ce801b 0x1fba00ac0f30009 0xe001800d0026)) (q (w 0x26b40e180d11a65 0x31fc209854f0ce6 0x1b400a84891036 0x1c5c09e89e3126e) (w 0x40078005006e 0x17ac09088028027 0xc7420986890616 0x105c40d8019105a))))) (q (q (q (w 0x1fbc3eb85fd0faa 0x1c5c09e89e30026 0x340018011006e 0xe0008005001e) (w 0x5401183e71035 0x52a006c005126e 0x4e0008149114e 0x1427281ed0939)) (q (w 0x5401087f6802b 0x278c00d84170026 0xdc0018007002e 0x4415d80010022) (w 0x120400e89ac800f 0x20b4244841318fe 0x1fbc00c803b1036 0x26c00b801b082e))) (q (q (w 0xcbc00880370006 0x40078009000e 0x1f5c2fe8ab68013 0x1c5c09e8331001a) (w 0xdc00380eb0012 0x400280030022 0x6000813c8007 0xa002ccd50009)) (q (w 0x6a4039400782a2 0x58c3eb40098006 0x1e00880070012 0x419880050015) (w 0xcac19480cb06ce 0x1fc008800702da 0x6 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h18 h28 h44 h51 h56 h58 h60 h62 h64 h74 h89 h92 h95 h126 h188
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u51 Z3001 51) 57) 60)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3935 u62 62) u126 126)
  have u67 := (R (R Z3936 u62 62) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u39 := (R (R Z4128 u62 62) u126 126)
  have u103 := (R (R Z4129 u62 62) u126 126)
  have u120 := (R (R (R Z4163 u56 56) u62 62) u126 126)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480832 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4059,(R u1 Z5 1),(R u1 Z5 1)⟩,Z895,Z1754,(R u60 Z2661 60)⟩,⟨(R u7 Z335 7),(R Z1072 u69 69),(R u120 Z2056 120),(R u57 Z2923 57)⟩,⟨Z547,Z1225,(R u37 Z2284 37),Z3328⟩,⟨(R u7 Z723 7),(R Z1525 u62 62),Z2435,Z3706⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4133,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u51 Z921 51),Z1825,(R u37 Z2719 37)⟩,⟨(R u1 Z398 1),Z1109,Z2117,(R u121 Z2942 121)⟩,⟨(R Z597 u92 92),(R (R (R (R Z1312 u18 18) u28 28) u58 58) u154 154),Z2325,Z3417⟩,⟨Z768,Z1557,Z2476,Z3818⟩⟩,⟨⟨Z182,(R (R (R Z992 u18 18) u28 28) u148 148),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u120 Z2783 120)⟩,⟨Z456,(R u7 Z1148 7),(R Z2169 u74 74),(R u121 Z3144 121)⟩,⟨(R Z647 u69 69),(R (R (R Z1388 u89 89) u92 92) u95 95),Z2370,Z3545⟩,⟨Z790,Z1608,(R u57 Z2506 57),Z3962⟩⟩,⟨⟨Z287,Z1025,(R u101 Z1933 101),(R (R Z2858 u103 103) u115 115)⟩,⟨Z512,Z1196,Z2253,(R Z3261 u95 95)⟩,⟨Z687,(R (R Z1496 u89 89) u95 95),Z2401,Z3645⟩,⟨Z808,(R Z1658 u92 92),Z2592,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4070,(R u65 Z31 65),(R u65 Z31 65)⟩,Z902,Z1758,(R u120 Z2685 120)⟩,⟨(R u7 Z342 7),Z1080,(R u57 Z2067 57),(R u57 Z2927 57)⟩,⟨(R (R Z568 u44 44) u140 140),(R u57 Z1239 57),(R u37 Z2291 37),Z3359⟩,⟨(R u71 Z736 71),Z1531,(R (R Z2457 u44 44) u176 176),Z3746⟩⟩,⟨⟨⟨Z156,Z4140,Z156,Z156⟩,(R u51 Z932 51),(R (R Z1843 u44 44) u164 164),(R u101 Z2738 101)⟩,⟨(R (R Z436 u74 74) u89 89),Z1124,Z2135,(R u121 Z2982 121)⟩,⟨Z605,(R (R (R Z1337 u74 74) u89 89) u92 92),Z2336,Z3427⟩,⟨Z772,Z1562,Z2482,Z3824⟩⟩,⟨⟨Z186,Z997,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u120 Z2795 120)⟩,⟨Z460,(R u71 Z1161 71),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3211⟩,⟨Z654,(R (R Z1393 u89 89) u95 95),(R Z2379 u126 126),Z3551⟩,⟨Z796,(R (R Z1627 u28 28) u160 160),(R (R Z2537 u97 97) u115 115),Z3972⟩⟩,⟨⟨Z291,(R Z1046 u5 5),(R u101 Z1939 101),(R u120 Z2891 120)⟩,⟨Z520,Z1209,Z2260,(R u120 Z3299 120)⟩,⟨(R Z700 u74 74),Z1501,Z2409,Z3663⟩,⟨(R u1 Z823 1),Z1726,(R u51 Z2613 51),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4077 u62 62) u126 126),(R u1 Z37 1),(R u1 Z37 1)⟩,Z906,Z1765,(R (R Z2697 u115 115) u124 124)⟩,⟨(R u71 Z365 71),(R (R Z1097 u18 18) u150 150),(R u57 Z2080 57),(R u121 Z2931 121)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u57 Z1248 57),(R u101 Z2307 101),Z3382⟩,⟨(R u71 Z749 71),Z1538,Z2463,Z3754⟩⟩,⟨⟨⟨Z160,(R (R Z4156 u62 62) u126 126),Z160,Z160⟩,Z945,Z1865,(R u101 Z2746 101)⟩,⟨Z446,Z1128,(R (R Z2142 u58 58) u170 170),Z3105⟩,⟨Z626,Z1353,Z2347,Z3469⟩,⟨Z776,Z1566,Z2486,Z3940⟩⟩,⟨⟨(R Z190 u67 67),Z1008,(R u37 Z1908 37),(R u51 Z2817 51)⟩,⟨Z493,(R u71 Z1174 71),Z2217,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z668,Z1451,Z2383,Z3602⟩,⟨Z800,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2565 u18 18) u58 58) u178 178),Z3987⟩⟩,⟨⟨(R u7 Z304 7),Z1051,Z2022,(R u120 Z2895 120)⟩,⟨Z526,(R u120 Z1215 120),(R Z2270 u124 124),Z3317⟩,⟨(R Z704 u74 74),Z1506,Z2418,Z3670⟩,⟨(R u65 Z840 65),Z1732,(R (R (R u51 Z2619 51) u59 59) u179 179),Z4034⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u18 18) u130 130),Z4108,(R (R Z61 u18 18) u130 130),(R (R Z61 u18 18) u130 130)⟩,Z910,(R (R (R (R Z1817 u67 67) u97 97) u103 103) u115 115),(R u37 Z2710 37)⟩,⟨Z386,(R (R Z1102 u18 18) u150 150),(R u121 Z2100 121),(R u121 Z2936 121)⟩,⟨(R (R Z593 u74 74) u92 92),(R u57 Z1254 57),(R u101 Z2316 101),Z3388⟩,⟨Z761,(R Z1551 u126 126),Z2468,Z3811⟩⟩,⟨⟨(R Z164 u3 3),(R (R Z969 u67 67) u115 115),Z1869,Z2772⟩,⟨Z452,(R u7 Z1139 7),(R Z2165 u74 74),(R u57 Z3123 57)⟩,⟨Z635,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2359,Z3506⟩,⟨Z780,Z1572,(R u57 Z2493 57),Z3952⟩⟩,⟨⟨(R Z269 u5 5),(R Z1020 u92 92),(R u37 Z1913 37),(R u120 Z2834 120)⟩,⟨Z499,Z1184,Z2221,(R (R Z3237 u59 59) u191 191)⟩,⟨(R Z678 u142 142),(R Z1472 u157 157),Z2389,Z3613⟩,⟨Z804,(R (R Z1654 u92 92) u95 95),Z2588,Z3998⟩⟩,⟨⟨(R u71 Z321 71),Z1058,(R u120 Z2049 120),(R u120 Z2908 120)⟩,⟨Z538,(R u120 Z1221 120),(R Z2275 u124 124),Z3322⟩,⟨(R u7 Z716 7),Z1514,(R Z2429 u103 103),Z3692⟩,⟨(R u65 Z856 65),Z1749,(R u51 Z2651 51),Z4050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4063 u62 62) u126 126),(R u1 Z15 1),(R u1 Z15 1)⟩,Z897,Z1755,(R u60 Z2662 60)⟩,⟨(R u7 Z339 7),(R Z1075 u69 69),(R u120 Z2057 120),(R u57 Z2924 57)⟩,⟨Z548,(R u120 Z1226 120),(R u37 Z2285 37),Z3351⟩,⟨(R u7 Z725 7),Z1527,Z2437,Z3742⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4134,(R Z87 u74 74),(R Z87 u74 74)⟩,Z922,Z1831,(R Z2722 u181 181)⟩,⟨(R u1 Z401 1),Z1120,Z2122,(R u121 (R Z2945 u89 89) 121)⟩,⟨(R (R Z598 u74 74) u92 92),(R (R (R (R Z1314 u18 18) u28 28) u58 58) u154 154),Z2329,Z3420⟩,⟨Z769,Z1558,Z2477,Z3820⟩⟩,⟨⟨Z183,(R (R (R Z994 u18 18) u28 28) u148 148),(R u101 Z1891 101),Z2786⟩,⟨Z457,(R u7 Z1149 7),Z2170,(R u121 Z3149 121)⟩,⟨(R Z649 u69 69),(R (R (R Z1389 u89 89) u92 92) u95 95),Z2373,Z3546⟩,⟨Z791,Z1609,(R u121 Z2519 121),Z3964⟩⟩,⟨⟨Z288,Z1028,(R u101 Z1936 101),(R u120 Z2887 120)⟩,⟨(R Z514 u3 3),Z1199,Z2254,(R Z3262 u95 95)⟩,⟨Z688,(R Z1498 u89 89),(R Z2404 u39 39),Z3647⟩,⟨Z809,Z1712,Z2593,(R (R Z4015 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4071,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z903,(R Z1760 u97 97),(R u120 Z2686 120)⟩,⟨(R u7 Z343 7),Z1085,(R u57 Z2070 57),(R u57 Z2928 57)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u57 Z1242 57),(R u37 Z2294 37),Z3372⟩,⟨(R u71 Z740 71),Z1532,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3750⟩⟩,⟨⟨⟨Z157,Z4141,Z157,Z157⟩,(R u51 Z935 51),(R (R Z1844 u44 44) u164 164),(R u101 Z2740 101)⟩,⟨Z441,Z1125,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3037 121)⟩,⟨Z609,(R (R (R Z1338 u74 74) u89 89) u92 92),Z2340,Z3430⟩,⟨Z773,Z1563,Z2483,Z3854⟩⟩,⟨⟨Z187,Z999,Z1905,Z2798⟩,⟨Z461,(R u71 Z1165 71),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3225⟩,⟨Z661,Z1447,(R Z2380 u126 126),Z3598⟩,⟨Z797,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2541,(R (R Z3978 u62 62) u126 126)⟩⟩,⟨⟨Z293,(R Z1047 u5 5),(R u101 Z1940 101),(R u120 Z2892 120)⟩,⟨Z522,Z1210,Z2262,Z3300⟩,⟨(R Z701 u74 74),Z1502,Z2411,Z3665⟩,⟨(R u1 Z825 1),Z1727,(R (R (R u51 Z2615 51) u59 59) u179 179),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4105,(R u1 Z39 1),(R u1 Z39 1)⟩,Z907,(R u51 Z1773 51),Z2700⟩,⟨(R u71 Z367 71),(R (R Z1098 u18 18) u150 150),(R Z2086 u33 33),(R u121 Z2932 121)⟩,⟨Z577,(R u57 Z1250 57),(R u101 Z2310 101),Z3384⟩,⟨(R Z754 u95 95),Z1540,Z2464,Z3756⟩⟩,⟨⟨⟨Z161,Z4157,Z161,Z161⟩,Z948,Z1866,Z2748⟩,⟨Z447,Z1129,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z3116 57)⟩,⟨Z628,Z1355,(R Z2353 u62 62),Z3500⟩,⟨Z777,Z1568,Z2487,Z3942⟩⟩,⟨⟨Z261,(R Z1017 u92 92),(R u37 Z1909 37),Z2821⟩,⟨Z494,(R Z1177 u95 95),Z2218,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z671,Z1456,Z2385,Z3604⟩,⟨Z801,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z2567 u18 18) u58 58) u178 178),Z3990⟩⟩,⟨⟨(R u7 Z314 7),Z1053,Z2029,(R u120 Z2896 120)⟩,⟨Z529,(R u120 Z1217 120),(R Z2272 u124 124),Z3318⟩,⟨(R u7 Z710 7),Z1508,Z2420,Z3689⟩,⟨(R u65 Z843 65),(R Z1734 u33 33),Z2647,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R Z4112 u62 62) u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,Z911,Z1818,(R u37 Z2712 37)⟩,⟨Z387,Z1103,(R u121 Z2102 121),(R u121 Z2937 121)⟩,⟨(R Z594 u74 74),Z1288,(R u101 Z2317 101),Z3390⟩,⟨Z762,Z1554,Z2470,Z3813⟩⟩,⟨⟨Z178,Z970,Z1870,(R (R Z2774 u56 56) u62 62)⟩,⟨Z453,(R u7 Z1143 7),(R Z2166 u74 74),(R u57 Z3124 57)⟩,⟨Z637,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2362,Z3519⟩,⟨Z785,Z1577,(R u57 Z2497 57),(R (R Z3958 u62 62) u126 126)⟩⟩,⟨⟨(R Z270 u5 5),(R Z1021 u92 92),(R u37 Z1915 37),(R u120 Z2836 120)⟩,⟨Z500,Z1187,Z2222,Z3258⟩,⟨Z680,(R Z1473 u157 157),Z2392,Z3632⟩,⟨Z805,(R (R Z1655 u92 92) u95 95),Z2589,Z3999⟩⟩,⟨⟨(R u71 Z330 71),Z1060,(R u120 Z2051 120),(R u120 Z2909 120)⟩,⟨(R Z541 u67 67),Z1222,Z2276,Z3323⟩,⟨(R u7 Z719 7),Z1517,(R Z2430 u103 103),Z3696⟩,⟨(R Z859 u89 89),Z1750,(R u60 (R u51 Z2655 51) 60),Z4053⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4064,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z899,Z1756,Z2663⟩,⟨(R u7 Z340 7),Z1076,(R Z2059 u103 103),(R u57 Z2925 57)⟩,⟨Z551,(R u120 Z1227 120),(R u37 Z2287 37),Z3352⟩,⟨(R Z728 u143 143),Z1528,Z2439,Z3743⟩⟩,⟨⟨⟨Z141,(R (R Z4138 u62 62) u126 126),Z141,Z141⟩,(R u51 Z924 51),Z1837,(R u101 Z2729 101)⟩,⟨(R Z410 u137 137),Z1121,Z2124,(R u121 Z2980 121)⟩,⟨Z599,(R (R (R Z1335 u74 74) u89 89) u92 92),Z2330,Z3424⟩,⟨Z770,Z1559,Z2479,Z3821⟩⟩,⟨⟨Z184,(R (R Z995 u28 28) u148 148),(R u101 Z1892 101),(R u120 Z2791 120)⟩,⟨Z458,(R Z1151 u151 151),Z2185,(R u121 Z3150 121)⟩,⟨(R Z651 u69 69),(R (R (R Z1390 u89 89) u92 92) u95 95),(R Z2376 u126 126),Z3547⟩,⟨Z794,Z1614,(R u121 Z2523 121),Z3965⟩⟩,⟨⟨Z289,Z1032,(R u101 Z1937 101),(R u120 Z2889 120)⟩,⟨(R Z515 u3 3),(R Z1205 u56 56),Z2256,(R Z3263 u95 95)⟩,⟨Z694,(R (R Z1499 u89 89) u95 95),(R Z2406 u39 39),Z3651⟩,⟨Z810,Z1723,(R u51 Z2600 51),Z4017⟩⟩⟩,⟨⟨⟨⟨Z35,Z4072,Z35,Z35⟩,Z904,(R Z1761 u97 97),Z2689⟩,⟨(R u7 Z344 7),Z1090,(R u57 Z2074 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u57 Z1244 57),(R Z2299 u173 173),Z3373⟩,⟨(R u71 Z742 71),Z1534,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3752⟩⟩,⟨⟨⟨Z158,(R (R Z4145 u62 62) u126 126),Z158,Z158⟩,(R Z938 u3 3),Z1857,(R u101 Z2742 101)⟩,⟨Z443,Z1126,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3038 121)⟩,⟨(R Z621 u5 5),(R (R Z1339 u74 74) u89 89),Z2342,Z3443⟩,⟨Z774,Z1564,Z2484,Z3866⟩⟩,⟨⟨(R Z188 u67 67),Z1000,(R u37 Z1906 37),(R Z2804 u126 126)⟩,⟨Z462,(R u71 Z1167 71),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3226⟩,⟨Z664,Z1448,(R Z2381 u126 126),Z3599⟩,⟨Z798,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z2562 u58 58) u178 178),Z3981⟩⟩,⟨⟨(R Z295 u69 69),(R Z1049 u5 5),Z1957,(R u120 Z2893 120)⟩,⟨Z523,(R u120 Z1212 120),Z2264,(R u120 Z3310 120)⟩,⟨Z702,Z1503,Z2414,Z3666⟩,⟨(R u1 Z828 1),Z1728,(R (R (R u51 Z2616 51) u59 59) u179 179),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4106,(R u1 Z42 1),(R u1 Z42 1)⟩,Z908,(R (R (R Z1787 u3 3) u33 33) u39 39),(R u37 Z2703 37)⟩,⟨(R u71 Z368 71),(R (R Z1099 u18 18) u150 150),(R u121 Z2093 121),(R u121 Z2933 121)⟩,⟨Z579,(R u57 Z1251 57),(R u101 Z2311 101),Z3385⟩,⟨Z758,Z1543,Z2465,Z3757⟩⟩,⟨⟨⟨(R Z162 u3 3),(R (R Z4167 u62 62) u126 126),(R Z162 u3 3),(R Z162 u3 3)⟩,Z954,Z1867,Z2753⟩,⟨Z450,(R u7 Z1135 7),Z2145,(R u57 Z3117 57)⟩,⟨Z631,Z1358,(R Z2354 u62 62),Z3501⟩,⟨Z778,Z1569,Z2488,Z3943⟩⟩,⟨⟨Z264,(R Z1018 u92 92),(R u37 Z1910 37),(R u51 Z2824 51)⟩,⟨Z496,Z1182,Z2219,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R Z673 u142 142),(R Z1469 u157 157),Z2386,Z3608⟩,⟨Z802,Z1647,Z2583,Z3991⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1054,(R (R Z2034 u39 39) u56 56),(R u120 Z2906 120)⟩,⟨Z531,Z1219,(R Z2273 u124 124),Z3319⟩,⟨(R u7 Z713 7),Z1511,Z2424,Z3690⟩,⟨(R u65 Z849 65),(R Z1735 u33 33),(R u60 (R u51 Z2649 51) 60),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4113,(R u65 Z65 65),(R u65 Z65 65)⟩,Z917,Z1819,(R u37 Z2714 37)⟩,⟨(R u1 Z389 1),Z1107,(R u121 Z2106 121),(R u121 Z2939 121)⟩,⟨(R (R Z595 u74 74) u92 92),(R (R (R (R Z1310 u18 18) u28 28) u58 58) u154 154),(R u101 Z2320 101),Z3412⟩,⟨Z764,Z1555,Z2474,Z3816⟩⟩,⟨⟨Z179,Z976,(R u37 Z1876 37),(R (R Z2777 u56 56) u62 62)⟩,⟨Z454,(R u7 Z1145 7),(R Z2167 u74 74),(R u121 Z3142 121)⟩,⟨Z638,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2366,Z3521⟩,⟨Z787,Z1579,(R u57 (R u51 Z2499 51) 57),Z3959⟩⟩,⟨⟨Z284,(R Z1022 u92 92),(R Z1931 u166 166),(R u120 Z2841 120)⟩,⟨Z503,Z1193,Z2250,(R Z3259 u95 95)⟩,⟨Z681,(R (R Z1494 u89 89) u95 95),Z2394,Z3635⟩,⟨Z806,(R Z1656 u95 95),Z2590,Z4001⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1064,(R u120 Z2053 120),(R u120 Z2910 120)⟩,⟨(R Z545 u67 67),(R u120 Z1223 120),(R u37 Z2278 37),Z3324⟩,⟨(R u7 Z720 7),(R Z1523 u62 62),(R Z2432 u103 103),Z3701⟩,⟨Z892,Z1752,(R u60 (R u51 Z2656 51) 60),Z4057⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4067,(R u65 Z21 65),(R u65 Z21 65)⟩,Z901,Z1757,(R u60 Z2667 60)⟩,⟨(R u7 Z341 7),Z1078,Z2064,(R u57 Z2926 57)⟩,⟨Z557,(R u120 Z1228 120),(R u37 Z2290 37),Z3353⟩,⟨(R u71 Z733 71),Z1529,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3745⟩⟩,⟨⟨⟨Z155,Z4139,Z155,Z155⟩,(R u51 Z926 51),(R (R Z1842 u44 44) u164 164),(R u101 Z2736 101)⟩,⟨(R u65 Z424 65),Z1123,Z2126,(R u121 Z2981 121)⟩,⟨Z602,(R (R Z1336 u89 89) u92 92),Z2333,Z3425⟩,⟨Z771,Z1560,Z2480,Z3823⟩⟩,⟨⟨Z185,(R (R (R Z996 u18 18) u28 28) u148 148),(R u101 Z1901 101),(R u120 Z2792 120)⟩,⟨Z459,(R u71 Z1158 71),Z2188,(R Z3155 u126 126)⟩,⟨Z652,(R (R Z1391 u89 89) u92 92),(R Z2378 u126 126),Z3550⟩,⟨Z795,Z1620,(R u121 Z2532 121),Z3968⟩⟩,⟨⟨Z290,Z1041,(R u101 Z1938 101),(R u120 Z2890 120)⟩,⟨(R Z519 u3 3),(R Z1206 u56 56),Z2258,(R u120 Z3298 120)⟩,⟨(R Z699 u74 74),Z1500,(R Z2408 u39 39),Z3661⟩,⟨Z811,Z1724,(R u51 Z2606 51),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4073,(R u1 Z36 1),(R u1 Z36 1)⟩,Z905,(R Z1763 u97 97),(R u120 Z2692 120)⟩,⟨(R u71 Z362 71),Z1091,(R u57 Z2076 57),(R u121 Z2930 121)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u57 Z1245 57),(R u101 Z2304 101),Z3375⟩,⟨(R u71 Z746 71),Z1537,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3753⟩⟩,⟨⟨⟨Z159,(R (R Z4151 u62 62) u126 126),Z159,Z159⟩,Z944,Z1862,(R u101 Z2745 101)⟩,⟨Z444,Z1127,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3041 121)⟩,⟨(R Z625 u5 5),Z1341,Z2344,Z3446⟩,⟨Z775,Z1565,Z2485,Z3868⟩⟩,⟨⟨(R Z189 u67 67),Z1002,(R u37 Z1907 37),Z2806⟩,⟨Z464,(R u71 Z1171 71),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3231⟩,⟨Z665,Z1449,Z2382,Z3601⟩,⟨Z799,(R (R Z1630 u64 64) u160 160),(R (R (R Z2563 u18 18) u58 58) u178 178),Z3982⟩⟩,⟨⟨(R Z298 u69 69),Z1050,Z2011,(R u120 Z2894 120)⟩,⟨Z525,Z1213,Z2267,(R (R Z3313 u124 124) u126 126)⟩,⟨(R Z703 u74 74),Z1505,Z2415,Z3668⟩,⟨(R (R Z833 u18 18) u145 145),Z1729,(R (R (R u51 Z2618 51) u59 59) u179 179),(R (R Z4032 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4107,(R u1 Z44 1),(R u1 Z44 1)⟩,Z909,(R (R (R (R Z1814 u67 67) u97 97) u103 103) u115 115),(R u37 Z2706 37)⟩,⟨(R u71 Z369 71),(R (R Z1101 u18 18) u150 150),(R u121 Z2096 121),(R u121 Z2935 121)⟩,⟨Z581,(R u57 Z1253 57),(R u101 Z2313 101),Z3386⟩,⟨Z759,(R Z1550 u126 126),Z2466,Z3810⟩⟩,⟨⟨(R Z163 u3 3),(R (R Z966 u67 67) u115 115),Z1868,Z2760⟩,⟨Z451,(R u7 Z1137 7),Z2164,(R u57 Z3118 57)⟩,⟨Z632,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2356,Z3503⟩,⟨Z779,Z1571,(R u57 (R u51 Z2490 51) 57),Z3951⟩⟩,⟨⟨Z267,Z1019,(R u37 Z1911 37),(R (R Z2830 u39 39) u56 56)⟩,⟨Z497,Z1183,Z2220,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z675 u142 142),(R Z1470 u157 157),Z2388,Z3610⟩,⟨Z803,(R (R Z1653 u92 92) u95 95),Z2586,(R (R Z3997 u62 62) u126 126)⟩⟩,⟨⟨(R u71 Z320 71),Z1056,(R (R Z2035 u39 39) u56 56),(R u120 Z2907 120)⟩,⟨Z535,Z1220,(R Z2274 u124 124),Z3321⟩,⟨(R u7 Z714 7),Z1512,Z2427,Z3691⟩,⟨(R u65 Z853 65),(R Z1737 u33 33),(R u51 Z2650 51),(R (R Z4048 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4132,(R u65 Z68 65),(R u65 Z68 65)⟩,Z919,Z1822,(R u37 Z2716 37)⟩,⟨(R u1 Z396 1),Z1108,(R Z2112 u97 97),(R u121 Z2940 121)⟩,⟨(R (R Z596 u74 74) u92 92),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 Z2322 101),Z3413⟩,⟨Z765,Z1556,Z2475,Z3817⟩⟩,⟨⟨Z181,(R (R (R Z991 u18 18) u28 28) u148 148),(R u37 Z1885 37),(R u120 Z2780 120)⟩,⟨Z455,(R u7 Z1146 7),(R Z2168 u74 74),(R u121 Z3143 121)⟩,⟨Z644,Z1387,Z2368,Z3524⟩,⟨Z788,Z1606,(R u57 (R u51 Z2503 51) 57),Z3961⟩⟩,⟨⟨Z285,Z1023,(R u101 Z1932 101),Z2847⟩,⟨Z509,Z1194,Z2251,(R Z3260 u95 95)⟩,⟨Z682,(R (R Z1495 u89 89) u95 95),Z2395,Z3644⟩,⟨Z807,(R (R Z1657 u92 92) u95 95),Z2591,Z4005⟩⟩,⟨⟨Z334,Z1067,(R u120 Z2054 120),(R u120 Z2911 120)⟩,⟨Z546,(R u120 Z1224 120),(R u37 Z2281 37),Z3327⟩,⟨(R u7 Z722 7),(R Z1524 u62 62),(R Z2434 u103 103),Z3703⟩,⟨Z894,Z1753,(R u51 Z2657 51),Z4058⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
