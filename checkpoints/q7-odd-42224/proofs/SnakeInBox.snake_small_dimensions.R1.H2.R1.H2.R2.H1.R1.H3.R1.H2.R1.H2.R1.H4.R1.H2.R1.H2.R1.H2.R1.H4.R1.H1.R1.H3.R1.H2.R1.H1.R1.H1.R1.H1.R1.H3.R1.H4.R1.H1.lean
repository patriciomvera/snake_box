import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 109962706092076) (lf 286725) (lf 286725)) (lf 11745452199) (lf 8265118743802991411352) (lf 141303956119745)) (node (node (lf 11879456909) (lf 126457259802696) (lf 11879456909) (lf 11879456909)) (lf 12550750362) (lf 123709622460577) (lf 3424567)) (node (lf 88521223348365) (lf 125358017413317) (lf 1941613) (lf 3359079)) (node (lf 99517413499043) (lf 62128917192781) (lf 1666398940255895602) (lf 16107044871))) (node (node (node (lf 319495) (lf 12080242740) (lf 319495) (lf 319495)) (lf 91882494582086001678942224) (lf 123709890978005) (lf 3547567)) (node (node (lf 46731190542357) (lf 117661971955796) (lf 46731190542357) (lf 46731190542357)) (lf 8389140509) (lf 1892455) (lf 3473729)) (node (lf 14966595743) (lf 12101532526851584983048) (lf 139104127590605) (lf 3482023)) (node (lf 783718705347707014) (lf 8855378520966094717072) (lf 17249018073) (lf 116558433779736))) (node (node (node (lf 79791760605864921497911300) (lf 15302344762) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 417811) (lf 8265136760400524181660) (lf 3277079)) (node (node (lf 5838675991) (lf 126458870415456) (lf 5838675991) (lf 5838675991)) (lf 8523341883) (lf 66527500755017) (lf 3260747)) (node (lf 53330676293657) (lf 12175328519692063703106) (lf 140203907735787) (lf 3359103)) (node (lf 10994520702001000833058) (lf 120960776315028) (lf 69827243663455) (lf 10469629980))) (node (node (node (lf 1302673) (lf 136352327729216) (lf 1302673) (lf 1302673)) (lf 16711590057) (lf 140202699612375) (lf 3408169)) (node (node (lf 14563942553) (lf 139654083887216) (lf 14563942553) (lf 14563942553)) (lf 4362592289) (lf 132506789388489) (lf 3490135)) (node (lf 2617548835) (lf 15906480325) (lf 13577312604388730732592) (lf 12080701492)) (node (lf 130303739125901) (lf 136903762043093) (lf 141304359002353) (lf 109962437656616)))) (node (node (node (node (lf 9518817198302440767492) (lf 117659287601196) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8781505959783715651750) (lf 14832853147) (lf 3219847)) (node (node (lf 14026940553) (lf 139651399532616) (lf 14026940553) (lf 14026940553)) (lf 8389140539) (lf 9445746397716005126304) (lf 3359035)) (node (lf 990879889489084556) (lf 98530627489893313900199942) (lf 132507057873125) (lf 3539303)) (node (lf 125905692598437) (lf 62128917192721) (lf 991351) (lf 16912449543))) (node (node (node (lf 1368199) (lf 123157382692916) (lf 1368199) (lf 1368199)) (lf 132504104607919) (lf 121510733455517) (lf 3326217)) (node (node (lf 46732801187861) (lf 131955623329876) (lf 46732801187861) (lf 46732801187861)) (lf 11658900736126495326236) (lf 13208400242012188368934) (lf 3178821)) (node (lf 12819095703) (lf 8560262142083443769540) (lf 9298240007368016167116) (lf 3391859)) (node (lf 26940786663433) (lf 5704933395) (lf 8389615675) (lf 126454038577176))) (node (node (node (lf 15944059559941) (lf 138550948364346) (lf 15944059559941) (lf 15944059559941)) (lf 3557072917) (lf 53332690034775) (lf 3473689)) (node (node (lf 86871620378758) (lf 139653010145376) (lf 86871620378758) (lf 86871620378758)) (lf 8523341855) (lf 66528037642281) (lf 3211601)) (node (lf 106113677910173) (lf 128657491869900) (lf 140203773452463) (lf 3473791)) (node (lf 129204227498147) (lf 12618104422856248672326) (lf 14093884496544902398014) (lf 123155772080156))) (node (node (node (lf 1433759) (lf 14227767363) (lf 1433759) (lf 1433759)) (lf 16711688345) (lf 9371954918371161129118) (lf 3522857)) (node (lf 10404369013426501148690) (lf 565315) (lf 136905372803241) (lf 3211615)) (node (lf 11476967587) (lf 15906480269) (lf 9445818464107210014928) (lf 1105987)) (node (lf 8707655931444491223180) (lf 136903762043081) (lf 141304358969569) (lf 117659019165736)))) (node (node (node (node (lf 2483101701) (lf 131952938975276) (lf 2483101701) (lf 2483101701)) (lf 62126769446959) (lf 53332555817045) (lf 3293443)) (node (node (lf 7674638256168252833928) (lf 1867983) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3959791645) (lf 1925349) (lf 3244349)) (node (lf 2080595991) (lf 963883583378350214) (lf 130307900350637) (lf 3391851)) (node (lf 2751782947) (lf 132506252353741) (lf 7986798679) (lf 92369177608216))) (node (node (node (lf 22541129293829) (lf 136351522422836) (lf 22541129293829) (lf 22541129293829)) (lf 132504104607917) (lf 123709890928797) (lf 3244303)) (node (node (lf 117110136348821) (lf 123159664394326) (lf 117110136348821) (lf 117110136348821)) (lf 4362592315) (lf 16040927463) (lf 3375433)) (node (lf 35736342749209) (lf 8560262142083443769480) (lf 69826572574827) (lf 3449251)) (node (lf 10920688686960707141640) (lf 1531274456545771588) (lf 2072701) (lf 139648178307096))) (node (node (node (lf 112161729937549) (lf 12885549120) (lf 112161729937549) (lf 112161729937549)) (lf 3422871575) (lf 69825498701855) (lf 3277083)) (node (node (lf 18143619768329) (lf 16913301628) (lf 18143619768329) (lf 18143619768329)) (lf 140200686117039) (lf 13282196222757367775272) (lf 3424597)) (node (lf 123705863938193) (lf 7315529805) (lf 9372022478413690945710) (lf 10201653272)) (node (lf 1053944579064422562) (lf 122610110881991) (lf 141304358887615) (lf 136349911810076))) (node (node (node (lf 1187857) (lf 15435874371) (lf 1187857) (lf 1187857)) (lf 136352328122520) (lf 53332690051153) (lf 3309873)) (node (lf 119857371906203) (lf 46734412161093) (lf 7315742763) (lf 3342687)) (node (lf 29139809902627) (lf 909391) (lf 9445818464106941382832) (lf 14228185172)) (node (lf 1433647) (lf 136904298930389) (lf 141304224751857) (lf 131952670539816)))) (node (node (node (node (lf 78582687194285503361908741) (lf 102266661453876) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 35737416572945) (lf 53332555702301) (lf 3449251)) (node (node (lf 1220629) (lf 16644694136) (lf 1220629) (lf 1220629)) (lf 4362510365) (lf 1925283) (lf 3350935)) (node (lf 86441664369572614550798358) (lf 44535120453701) (lf 132507057823917) (lf 3309935)) (node (lf 6912598055) (lf 132505178546321) (lf 8121139304) (lf 105563317338136))) (node (node (node (lf 22541666230281) (lf 109963645616186) (lf 22541666230281) (lf 22541666230281)) (lf 8855301943827497287824) (lf 139103053717709) (lf 3457297)) (node (node (lf 116560313417877) (lf 136353804124246) (lf 116560313417877) (lf 116560313417877)) (lf 8523358271) (lf 1908841) (lf 3490121)) (node (lf 53328528777241) (lf 745549) (lf 69826438324327) (lf 3391869)) (node (lf 10920940892388331913224) (lf 1531274456545656852) (lf 17181941980) (lf 102265050841116))) (node (node (node (lf 647199) (lf 123158187999296) (lf 647199) (lf 647199)) (lf 1396180759026647062) (lf 123710025195735) (lf 3178789)) (node (node (lf 1261025489527685128) (lf 138553901154406) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 864796144299262110) (lf 136904835915977) (lf 3359063)) (node (lf 8265006124671624773776) (lf 14832771277) (lf 13577312605488510992464) (lf 11275395112)) (node (lf 97318390292621) (lf 118761685827734) (lf 140754602934462) (lf 98967321215016))) (node (node (node (lf 5436088337) (lf 116561655005256) (lf 5436088337) (lf 5436088337)) (lf 104466155389082) (lf 1585320401457348640) (lf 3506485)) (node (lf 85837127537679366701088780) (lf 125907840344261) (lf 1941739) (lf 3473761)) (node (lf 10773096719422698307588) (lf 1958095) (lf 974899) (lf 15033491552)) (node (lf 4228243495) (lf 136903762026649) (lf 141304224686273) (lf 98967589650476))))) (node (node (node (node (node (lf 548869) (lf 11543371820) (lf 548869) (lf 548869)) (lf 16040452267) (lf 6376104027) (lf 9482770504547611443392)) (node (node (lf 14026940557) (lf 131954818023496) (lf 14026940557) (lf 14026940557)) (lf 4362559541) (lf 9445746397716005191888) (lf 3473719)) (node (lf 121506572181645) (lf 125358554316997) (lf 68727060930667) (lf 3424615)) (node (lf 125905692565667) (lf 62128917192777) (lf 8523817079) (lf 16107233392))) (node (node (node (lf 581639) (lf 13893009460) (lf 581639) (lf 581639)) (lf 97318524526761) (lf 139103322218715) (lf 3178761)) (node (node (lf 46730922074117) (lf 123159530176596) (lf 46730922074117) (lf 46730922074117)) (lf 3557138461) (lf 57731273252903) (lf 3506497)) (node (lf 10671579287) (lf 12101532530700077023240) (lf 139104127590573) (lf 3506545)) (node (lf 1384489) (lf 8855446076609906966672) (lf 16712016089) (lf 117657945423896))) (node (node (node (lf 110512261243017) (lf 126456320278586) (lf 110512261243017) (lf 110512261243017)) (lf 3959840803) (lf 9298167940976811278492) (lf 3375385)) (node (node (lf 5838659603) (lf 131956428636256) (lf 5838659603) (lf 5838659603)) (lf 69823216705583) (lf 66527500754985) (lf 3293515)) (node (lf 53330676293649) (lf 1794253) (lf 140203907735783) (lf 3383707)) (node (lf 10994736874783114616866) (lf 118761551593620) (lf 69826438225983) (lf 13892812828))) (node (node (node (lf 1433745) (lf 138551351017536) (lf 1433745) (lf 1433745)) (lf 16711590041) (lf 140202699612319) (lf 3424553)) (node (node (lf 7969714099905612644488) (lf 138555109113976) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1441187619047604256) (lf 136904835899593) (lf 3539287)) (node (lf 2885984291) (lf 13758931085) (lf 132507192107241) (lf 12483354682)) (node (lf 130303739076749) (lf 119311441764505) (lf 141304359002337) (lf 11274936360)))) (node (node (node (node (lf 1335431) (lf 123156845821996) (lf 1335431) (lf 1335431)) (lf 1450033) (lf 14967070875) (lf 3227907)) (node (node (lf 11879587985) (lf 14228774996) (lf 11879587985) (lf 11879587985)) (lf 3959857197) (lf 9445746397715736690848) (lf 3391803)) (node (lf 990879889489035404) (lf 98531217785703672605851654) (lf 139104396091627) (lf 3211625)) (node (lf 125906229502117) (lf 101553901283135817486237712) (lf 8523800679) (lf 16912539772))) (node (node (node (lf 1630343) (lf 15302295604) (lf 1630343) (lf 1630343)) (lf 97318390276241) (lf 139103053766813) (lf 3244301)) (node (node (lf 99516339658901) (lf 136353669906516) (lf 99516339658901) (lf 99516339658901)) (lf 11658900732827557789724) (lf 13208400238713586106406) (lf 3211591)) (node (lf 14966579351) (lf 7969930299079227113608) (lf 8855504637150434525356) (lf 3424627)) (node (lf 57727649128487) (lf 1744981) (lf 8523833451) (lf 131951596797976))) (node (node (node (lf 9887797121271134789636) (lf 139650460008506) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1387137825643986964) (lf 69825498701915) (lf 3490073)) (node (node (lf 1253401) (lf 15436906598) (lf 1253401) (lf 1253401)) (lf 106115691405487) (lf 62129453998121) (lf 3342673)) (node (lf 123708011454623) (lf 1679437) (lf 9372026984762366017742) (lf 3506559)) (node (lf 129205167038635) (lf 12618104422856248672278) (lf 14093884496544365527102) (lf 15302098972))) (node (node (node (lf 1695903) (lf 14362001475) (lf 1695903) (lf 1695903)) (lf 16711491737) (lf 9371954918370892693662) (lf 3195179)) (node (lf 102815008792731) (lf 581699) (lf 136904835670185) (lf 3244383)) (node (lf 1351843) (lf 663631) (lf 9445818464107210014896) (lf 13422878792)) (node (lf 1062946280693907596) (lf 119311441666201) (lf 141304358969537) (lf 123156577386536)))) (node (node (node (node (lf 4630585349) (lf 136350985551916) (lf 4630585349) (lf 4630585349)) (lf 35737416605737) (lf 53332555767885) (lf 3326211)) (node (node (lf 1812111379) (lf 16107044943) (lf 1812111379) (lf 1812111379)) (lf 8389091373) (lf 1876131) (lf 3277117)) (node (lf 6375596059) (lf 1035941177416278150) (lf 139104127639725) (lf 3309933)) (node (lf 3154452519) (lf 132505178579089) (lf 974951) (lf 94568200896536))) (node (node (node (lf 22541666164741) (lf 138550545711156) (lf 22541666164741) (lf 22541666164741)) (lf 132503030833297) (lf 139103322218701) (lf 3260687)) (node (node (lf 98966516727957) (lf 15302574166) (lf 98966516727957) (lf 98966516727957)) (lf 69823350956091) (lf 131407277777095) (lf 3408201)) (node (lf 53328528793625) (lf 8560262142083443753096) (lf 69826572574823) (lf 3187075)) (node (lf 10920940892388331929636) (lf 1531274456545771540) (lf 1711436586065690716) (lf 92369446043676))) (node (node (node (lf 139271) (lf 13893107776) (lf 139271) (lf 139271)) (lf 1396149972701069334) (lf 105784551419033653416149022) (lf 3522845)) (node (node (lf 18143619751945) (lf 17047519358) (lf 18143619751945) (lf 18143619751945)) (lf 140200686117023) (lf 132506789404901) (lf 3473749)) (node (lf 123708011454609) (lf 5436448781) (lf 1974385) (lf 10469212167)) (node (lf 1417261) (lf 122060287959238) (lf 141304358756543) (lf 138548935098396))) (node (node (node (lf 2214731785) (lf 16107044931) (lf 2214731785) (lf 2214731785)) (lf 1531963) (lf 53332690051105) (lf 3375413)) (node (lf 119859250970779) (lf 46734143692805) (lf 7449960491) (lf 3375457)) (node (lf 29140078370853) (lf 1712335) (lf 9445818463007429755056) (lf 14362001415)) (node (lf 3288719399) (lf 123709622493337) (lf 141304224751841) (lf 136350717116456)))) (node (node (node (node (lf 1105927) (lf 105565196386356) (lf 1105927) (lf 1105927)) (lf 62126769446953) (lf 68725987057693) (lf 3482023)) (node (node (lf 46730922074131) (lf 16912449615) (lf 46730922074131) (lf 46730922074131)) (lf 8389140533) (lf 128658297356450) (lf 3375425)) (node (lf 10805829787) (lf 44535120437257) (lf 139104396091597) (lf 3375473)) (node (lf 88859811084653856798556166) (lf 132506252353681) (lf 991350) (lf 10201096216))) (node (node (node (lf 40133852274697) (lf 116560715481146) (lf 40133852274697) (lf 40133852274697)) (lf 434227) (lf 121510330736797) (lf 3490065)) (node (node (lf 1237015) (lf 138552827412566) (lf 1237015) (lf 1237015)) (lf 69823350956079) (lf 66528037642343) (lf 3539273)) (node (lf 53330676293661) (lf 745551) (lf 69826438324271) (lf 3416479)) (node (lf 8560081976655523119240) (lf 121510599237829) (lf 140754468831452) (lf 105563585773596))) (node (node (node (lf 647215) (lf 15302393920) (lf 647215) (lf 647215)) (lf 1396180759831953430) (lf 140202833862875) (lf 3211559)) (node (node (lf 1261025489527668744) (lf 139653412798566) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1144019871287591070) (lf 136904835915945) (lf 3408215)) (node (lf 8265006124671624741008) (lf 15906513101) (lf 13577312605488510992432) (lf 11543085063)) (node (lf 130304007577771) (lf 999917878962077846) (lf 1153061708313116862) (lf 102265856147496))) (node (node (node (lf 5436219409) (lf 117661166649416) (lf 5436219409) (lf 5436219409)) (lf 12752216234) (lf 12986944728738600452128) (lf 3522869)) (node (lf 88521223397525) (lf 125908377215173) (lf 15906726059) (lf 3490145)) (node (lf 95119098552483) (lf 1712209) (lf 1007699) (lf 1867783)) (node (lf 7449468967) (lf 136904298930377) (lf 141304224555201) (lf 102266124582956))))) (node (node (node (node (node (lf 548883) (lf 13892943916) (lf 548883) (lf 548883)) (lf 12819226791) (lf 6376087579) (lf 3162371)) (node (node (lf 10805715081) (lf 136352864600136) (lf 10805715081) (lf 10805715081)) (lf 4362559533) (lf 8302034753247350751392) (lf 3506487)) (node (lf 720662262378037388) (lf 1630279) (lf 68727060930605) (lf 3457383)) (node (lf 125906229436579) (lf 53331750363153) (lf 8121147495) (lf 16643981319))) (node (node (node (lf 1122439) (lf 116560312827956) (lf 1122439) (lf 1122439)) (lf 106114751783085) (lf 123709890977949) (lf 3211529)) (node (node (lf 46732801155093) (lf 15302557780) (lf 46732801155093) (lf 46732801155093)) (lf 8389042221) (lf 61029808136231) (lf 3522881)) (node (lf 12819095707) (lf 12101532530700077006856) (lf 130307497500845) (lf 3539313)) (node (lf 26940786663461) (lf 5839167571) (lf 140754200363224) (lf 123155503644696))) (node (node (node (lf 756688309946753158) (lf 131953878499386) (lf 756688309946753158) (lf 756688309946753158)) (lf 1482805) (lf 9298154428528259072156) (lf 3408153)) (node (node (lf 5838725143) (lf 136354475212896) (lf 5838725143) (lf 5838725143)) (lf 69823216705567) (lf 57731273269289) (lf 3342667)) (node (lf 87045020344130017658339344) (lf 1925325) (lf 140203907735727) (lf 3408255)) (node (lf 102816082665643) (lf 120960574849172) (lf 14093884496544902529118) (lf 116558702215196))) (node (node (node (lf 1302663) (lf 139650862661696) (lf 1302663) (lf 1302663)) (lf 12953395353) (lf 140202699579551) (lf 3457321)) (node (node (lf 1269787) (lf 139654620758136) (lf 1269787) (lf 1269787)) (lf 12953575601) (lf 136904835899561) (lf 3277149)) (node (lf 2886000675) (lf 15906611405) (lf 132507192074417) (lf 12885426183)) (node (lf 792728653582860428) (lf 123709622509769) (lf 141304359002305) (lf 13892911144)))) (node (node (node (node (lf 1327238) (lf 15302230060) (lf 1327238) (lf 1327238)) (lf 35737416622121) (lf 122060556427418) (lf 3252619)) (node (node (lf 14027071633) (lf 15033172047) (lf 14027071633) (lf 14027071633)) (lf 3959857181) (lf 9445746396616225063072) (lf 3522875)) (node (lf 4228128799) (lf 98531217821735768159698950) (lf 132507057873069) (lf 3228009)) (node (lf 1026919682362613922) (lf 123709085556937) (lf 8523800663) (lf 17046757502))) (node (node (node (lf 1122313) (lf 126455917625396) (lf 1122313) (lf 1122313)) (lf 132503030833321) (lf 123709890928845) (lf 3162383)) (node (node (lf 117108525703317) (lf 138552693194836) (lf 117108525703317) (lf 117108525703317)) (lf 11658900736126092673052) (lf 108203214782563847118569510) (lf 3227975)) (node (lf 14966841503) (lf 8560226109437932765320) (lf 1957999) (lf 3539315)) (node (lf 26940786647049) (lf 51132995624981) (lf 8523833435) (lf 136349643374616))) (node (node (node (lf 95118293082253) (lf 12885450816) (lf 95118293082253) (lf 95118293082253)) (lf 12148056213) (lf 69825498701911) (lf 3522841)) (node (node (lf 18143619768341) (lf 16107995248) (lf 18143619768341) (lf 18143619768341)) (lf 106115691405471) (lf 66527500509225) (lf 3375445)) (node (lf 123705863938201) (lf 5436448837) (lf 8855513644349823500462) (lf 3539327)) (node (lf 102816082649251) (lf 12618104419007622332438) (lf 14093884494345342271550) (lf 126454307012636))) (node (node (node (lf 1695919) (lf 15033172035) (lf 1695919) (lf 1695919)) (lf 105565197238424) (lf 9371950412022486253726) (lf 3309867)) (node (lf 120409073885339) (lf 680003) (lf 8855486620552901755048) (lf 3277151)) (node (lf 1400995) (lf 647239) (lf 8892402629997261095088) (lf 1105999)) (node (lf 1062944631225090188) (lf 136903762043033) (lf 141304358904001) (lf 15302197288)))) (node (node (node (node (lf 2483200005) (lf 138550008840236) (lf 2483200005) (lf 2483200005)) (lf 62125695672361) (lf 68725987057749) (lf 3350935)) (node (node (lf 1812127763) (lf 16107823216) (lf 1812127763) (lf 1812127763)) (lf 8389091357) (lf 1925351) (lf 3309885)) (node (lf 4228112407) (lf 1035945575865442438) (lf 139104396091621) (lf 3211631)) (node (lf 6912548903) (lf 132506252353737) (lf 974935) (lf 98966247473176))) (node (node (node (lf 40133852209157) (lf 139650057355316) (lf 40133852209157) (lf 40133852209157)) (lf 132503030800529) (lf 123709890863261) (lf 3293455)) (node (node (lf 116558702772373) (lf 126458199326806) (lf 116558702772373) (lf 116558702772373)) (lf 4362592303) (lf 16040911047) (lf 3424585)) (node (lf 53330676293663) (lf 647245) (lf 62129856897071) (lf 3219847)) (node (lf 10920940888539839889416) (lf 1531270608053633044) (lf 140754468831452) (lf 94568469331996))) (node (node (node (lf 385041) (lf 116561118134336) (lf 385041) (lf 385041)) (lf 1396180759832051750) (lf 105785658228184424664121374) (lf 3522847)) (node (node (lf 1261025489527685140) (lf 131956831289446) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 140200551866543) (lf 136904835916005) (lf 3490133)) (node (lf 7084274890716363292816) (lf 6241755205) (lf 62129856716849) (lf 10470088732)) (node (lf 3288703013) (lf 999917878962077846) (lf 140754603065566) (lf 139648446742556))) (node (node (node (lf 3288473609) (lf 16643981379) (lf 3288473609) (lf 3288473609)) (lf 94905178124557991190806554) (lf 53332689952801) (lf 3391797)) (node (lf 1286173) (lf 11953832472922519257092) (lf 13355992209000642732074) (lf 3408225)) (node (lf 24741763391493) (lf 1695943) (lf 1007735) (lf 14362402902)) (node (lf 7449485359) (lf 136903762026697) (lf 141304224751809) (lf 138549740404776)))) (node (node (node (node (lf 73735) (lf 12080144436) (lf 73735) (lf 73735)) (lf 62125695639569) (lf 68725718556701) (lf 3514795)) (node (node (lf 46732801122323) (lf 16913129596) (lf 46732801122323) (lf 46732801122323)) (lf 4362444829) (lf 15906709733) (lf 3408193)) (node (lf 10805829783) (lf 12101532530700077023300) (lf 139104396091565) (lf 3441009)) (node (lf 127004935774371) (lf 8855446076609906966728) (lf 991336) (lf 109961363914776))) (node (node (node (lf 40134926016521) (lf 117660227125306) (lf 40134926016521) (lf 40134926016521)) (lf 483379) (lf 139103053717661) (lf 3358995)) (node (node (lf 1677910035) (lf 139652339056726) (lf 1677910035) (lf 1677910035)) (lf 4228341807) (lf 62129454243913) (lf 3195211)) (node (lf 35736342700049) (lf 876623) (lf 69826438291503) (lf 3441021)) (node (lf 1400875) (lf 120960776315076) (lf 16980476124) (lf 10469531676))) (node (node (node (lf 9961593105864873607174) (lf 126456722931776) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16711688373) (lf 140202833862871) (lf 3309863)) (node (node (lf 10268876937) (lf 136355548954736) (lf 10268876937) (lf 10268876937)) (lf 1144019321196232862) (lf 128108608430249) (lf 3424599)) (node (lf 8265006124671490523280) (lf 14027432077) (lf 13577312605488510795824) (lf 11543830572)) (node (lf 95119232770189) (lf 122060220711062) (lf 140203706269886) (lf 105564391079976))) (node (node (node (lf 82209907429036952849055752) (lf 123158724870216) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12752216218) (lf 1585320401457250336) (lf 3359031)) (node (lf 88521223397517) (lf 125908377247941) (lf 16040943787) (lf 3514795)) (node (lf 99517145063587) (lf 53331750395977) (lf 1007667) (lf 1867911)) (node (lf 12819243183) (lf 136904298930329) (lf 141303956250849) (lf 105564659515436))))) (node (node (node (node (node (lf 548899) (lf 116559775957036) (lf 548899) (lf 548899)) (lf 16040583343) (lf 14967087323) (lf 3195139)) (node (node (lf 11879456905) (lf 138551887888456) (lf 11879456905) (lf 11879456905)) (lf 4362559517) (lf 9445746397716005191840) (lf 3522871)) (node (lf 990879889489084564) (lf 56630687899719) (lf 13429734148749316948012) (lf 3506535)) (node (lf 99517413531813) (lf 62127843385361) (lf 8121147479) (lf 16644104312))) (node (node (node (lf 1237127) (lf 117659824472116) (lf 1237127) (lf 1237127)) (lf 132503030849709) (lf 139103053766869) (lf 3227913)) (node (node (lf 46731190509573) (lf 126458065109076) (lf 46731190509573) (lf 46731190509573)) (lf 8389042205) (lf 13208400242012188368966) (lf 3547567)) (node (lf 14966579355) (lf 119311039013061) (lf 139104127393965) (lf 3359091)) (node (lf 22542605918217) (lf 6107603027) (lf 8523849851) (lf 15302066200))) (node (node (node (lf 900812294652502150) (lf 136351925076026) (lf 900812294652502150) (lf 900812294652502150)) (lf 3557187621) (lf 1826911) (lf 3424537)) (node (node (lf 84023517438318590189256710) (lf 138553498501216) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 8523341871) (lf 66528037642313) (lf 3178833)) (node (lf 87046201075363972919820304) (lf 1925339) (lf 140203773485287) (lf 3441023)) (node (lf 102815948431523) (lf 1761367) (lf 14093884496544902529086) (lf 117658213859356))) (node (node (node (lf 1433735) (lf 13422362691) (lf 1433735) (lf 1433735)) (lf 16711688361) (lf 8265145767599913156766) (lf 3506473)) (node (node (lf 10404368998033204142098) (lf 139654889193596) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1153027620231053472) (lf 136905372803273) (lf 3162463)) (node (lf 11208532131) (lf 14832738445) (lf 141303419363537) (lf 12886007872)) (node (lf 1062946280693907620) (lf 136904298930391) (lf 141304358969585) (lf 116559507521576)))) (node (node (node (node (lf 1409359877) (lf 126455380754476) (lf 1409359877) (lf 1409359877)) (lf 62125695688745) (lf 1810525) (lf 3285391)) (node (node (lf 14027202705) (lf 1867855) (lf 14027202705) (lf 14027202705)) (lf 8389091381) (lf 1892581) (lf 3195197)) (node (lf 6375612447) (lf 127008023060679) (lf 139104127639781) (lf 3359083)) (node (lf 1368103) (lf 132505178579145) (lf 1040503) (lf 85772107743256))) (node (node (node (lf 13745036271621) (lf 131953475846196) (lf 13745036271621) (lf 13745036271621)) (lf 106114751766673) (lf 139103322218709) (lf 3211535)) (node (node (lf 117110136316053) (lf 139652204838996) (lf 117110136316053) (lf 117110136316053)) (lf 1564735) (lf 13208400242012120989734) (lf 3342663)) (node (lf 1318945) (lf 8560262138234951729288) (lf 62129856929895) (lf 3252619)) (node (lf 57727112224777) (lf 51132995510293) (lf 8523833403) (lf 138548666662936))) (node (node (node (lf 112711552966797) (lf 109964048269376) (lf 112711552966797) (lf 112711552966797)) (lf 12148048020) (lf 53332690001951) (lf 3244315)) (node (node (lf 13745439023113) (lf 16644866168) (lf 13745439023113) (lf 13745439023113)) (lf 140200686117051) (lf 13282196226605860044872) (lf 3391829)) (node (lf 106113677893777) (lf 6241787981) (lf 9372026984762365821102) (lf 10200743943)) (node (lf 1053937981860438178) (lf 12618104422856248573974) (lf 141304358887647) (lf 131951865233436))) (node (node (node (lf 927837191354318982) (lf 1867843) (lf 927837191354318982) (lf 927837191354318982)) (lf 136352328220840) (lf 1843297) (lf 3178801)) (node (lf 102265185861787) (lf 1613893) (lf 7449976939) (lf 3318163)) (node (lf 1351717) (lf 778319) (lf 9445818464107209818288) (lf 1695879)) (node (lf 1062946280693858444) (lf 123709622493385) (lf 141304358772929) (lf 126455112319016)))) (node (node (node (node (lf 4630814725) (lf 139649520484396) (lf 4630814725) (lf 4630814725)) (lf 62126769446957) (lf 53332555767837) (lf 3416479)) (node (node (lf 82814444134824463330082835) (lf 16643981391) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 4362510381) (lf 1892515) (lf 3326269)) (node (lf 6375596055) (lf 1646665) (lf 132507057823949) (lf 3285391)) (node (lf 6912532515) (lf 123709085524113) (lf 2039929) (lf 102264782405656))) (node (node (node (lf 40134925950981) (lf 105565599039546) (lf 40134925950981) (lf 40134925950981)) (lf 132504104607889) (lf 139103322218653) (lf 3326223)) (node (node (lf 116560313385109) (lf 131955757547606) (lf 116560313385109) (lf 116560313385109)) (lf 4362592287) (lf 1071984270166769830) (lf 3457353)) (node (lf 35736342732825) (lf 630851) (lf 69826572574767) (lf 3375485)) (node (lf 10920940892388331929608) (lf 12544200348022960848916) (lf 17181941996) (lf 98966515908636))) (node (node (node (lf 647185) (lf 117660629778496) (lf 647185) (lf 647185)) (lf 1396180759832051734) (lf 105785658223678075989245982) (lf 3178785)) (node (node (lf 1261021641035644936) (lf 136354877866086) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 140200551866527) (lf 136905372803303) (lf 3539285)) (node (lf 8265006124671624773784) (lf 14027432133) (lf 62129722499121) (lf 11274616839)) (node (lf 59926403915789) (lf 122060287959190) (lf 140754603065534) (lf 94569274638376))) (node (node (node (lf 5435957257) (lf 16912449603) (lf 5435957257) (lf 5435957257)) (lf 105015911211163) (lf 1585320401457348688) (lf 3473717)) (node (lf 51129237020685) (lf 117111747322053) (lf 16040960235) (lf 3440993)) (node (lf 29139809902597) (lf 1827023) (lf 974931) (lf 15033171975)) (node (lf 7449468971) (lf 119311307448473) (lf 141304224686305) (lf 139649252048936)))) (node (node (node (node (lf 188423) (lf 109963242962996) (lf 188423) (lf 188423)) (lf 62126769446929) (lf 105181121531399715726917660) (lf 3522821)) (node (node (lf 29139004497941) (lf 17047347326) (lf 29139004497941) (lf 29139004497941)) (lf 8389140525) (lf 1062977070777794724) (lf 3440961)) (node (lf 12819112095) (lf 12101424440460528091144) (lf 132507057627309) (lf 3457393)) (node (lf 127005338443943) (lf 8265082710607389065360) (lf 17249018089) (lf 10201194520))) (node (node (node (lf 40134926082057) (lf 123157785346106) (lf 40134926082057) (lf 40134926082057)) (lf 417827) (lf 139103053652125) (lf 3211543)) (node (node (lf 2080579607) (lf 15302656096) (lf 2080579607) (lf 2080579607)) (lf 4228341791) (lf 62129454243881) (lf 3244363)) (node (lf 53328528744465) (lf 876611) (lf 110620845065368920025317422) (lf 3539325)) (node (lf 58827831861283) (lf 990910679573102740) (lf 2089087) (lf 109961632350236))) (node (node (node (lf 1187975) (lf 131954281152576) (lf 1187975) (lf 1187975)) (lf 12148088985) (lf 140202833862815) (lf 3375401)) (node (node (lf 14563877013) (lf 138554572243056) (lf 14563877013) (lf 14563877013)) (lf 1581121) (lf 136905372803301) (lf 3473751)) (node (lf 1335331) (lf 14832738501) (lf 13577312605488242360368) (lf 12080021511)) (node (lf 130303739125925) (lf 119311441764553) (lf 141304359002361) (lf 11274838056))) (node (node (node (lf 10805715085) (lf 15302459464) (lf 10805715085) (lf 10805715085)) (lf 104466155389082) (lf 1585320401323032608) (lf 3408183)) (node (lf 86322065875085) (lf 116561924391109) (lf 1925291) (lf 3539297)) (node (lf 125905424130211) (lf 62127843418185) (lf 679987) (lf 15436144742)) (node (lf 16040468655) (lf 136903761928345) (lf 141303956250817) (lf 11543273516))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5cc3f64a67805200ac25b4881859e09f417380eb0451133622e83d28983220426684c10fdd22063f084c31101299652a885a87370d141cd4a6386f20dcc2b84a61874a0f3252fc48f118129764608a5b891e22fa52cc0bb07ad295e24788d494ab123c42e4a538176294622383d6949f123c2488550949b13f40e74a4b82f6071c0f24a498b4e1722523c1f304a9189e3978626948b030409c83cb0dbb11e430cc6190db9290e2c988da9483165445e4a3f8cfa036251ec29b10c91b163628340947708ec12c4a3991a6123c46d4a37870a0c8a51ac6f708fd28ce20a83b2946315ec1d94a2f817e02f44824a2d849615fc1d94993888e0f72332c9930cc928ae060859504ad09e6075827894530c1c2554a27845e089403746478c8e1cc437b89288c9b1cc432346218c421932317c62f00b9289626c85a48c37186c33246638e62198a511c18b049d28860508a16943f250c23f4a1d8be62322483c1b905c6241c3314929870611fa35fc6bf06811b3e49486ce943711cc06a4a198282035250bc1391425285627185a4942700fc06d46c1814a0ed2307c3410c1e1b02508c0bb13410af60c982bd04a9192e37e864a941f241c3234a0d87da2572505c4cb07060c8a504c593032a0952503c01f00420962502c195098a06d236cc7430db1280e20480f09403160c2cd49fb8eaa27ea4ffc497001927f63e5848f0f9927ee48587ca93f3150c2ea4229846e08a403749f785a2175a4fac50b13e7146c1a449f1861e0f4a4f7c5830b3127b613e840b0bb9276627b854f040e080c13d415d8b1e14cc25f88f282af055c030815c8b9b01d403982e28b97049c20584688aeb17342ba85ca934715e42be85c892bf13342ce46d18e621b42491c58f0582095a33ac2a10f65185e127818b0fd900be0e3827a801f267c0188923001e0044038807300ea00bc3c887f30c2e257c3ec46178c2e09a43ee46178eb21f9411d82990f66092c33a8283052e185c3ed87d70d3a0b8c157827b04fa07144ec499b9346266a4f5c30f07b9248e017892312e927a60c380b5049d279e35e834093cb177c2dc49e3918e0a7c40549e185aa0b5c03749df8bc6277622e85d893b70b044324923933e248a4ecc0eb00dd275e0e38280938302b44e0499787b21dd24b8c2cb132d25b622685c8923b247413d4223844601ba491c25f12da25c403a807300e20044007826b106208ec3c38899049619d414182970c2e211c409869d05c60abc15c88e513ae248c03749d7838a0b5413d497192da25c413587d092e30a644b840e3815a038a4eac4e70b49274e21b85b893a30a5c14187fa939f1d0439b49cd85a20b4c03749cb882a11fa4e4c3d70f45271e2ef85a4938b071c0f349c3852e0a6c40a49c1887a0f024dfc499069126f6418829b11c526ee14b88129373060412749b7853a1f5a4dac5e70b4926ce25d89b193061e9a2c3c5870b3526be2de85230f4d23fe2da849111fd0d7e1b0835f0b6926b6130879493570fec2f985a4935314542da49a78a86175a4d2c51d0b69268e4c8832f06620be41d1430386060caa4d0c30f07b1266e4cd898a933f16242cd499d8ece242c42d499b86620cbc17b83a2933308ec1254997859a01ba4cac1fd023e01ba4c9c61b0ced26461b983750661194e3108652931f1d74485880c931b20ac3b0890a93170cc419783570605186630c86f6931317e44c240b98172038a4c3c3a50769261628e85b69307123c3d44981891e20b24bfc783001925f63c3800c92832504367497b8ec200324bcc5230b6d25de3ae800c8cd71cd433549758f4e1d4448549738a4616f2132c25f04ca206a4b8c26b12df097c418496d84d60994430496b897616624b4c771111601ba4b3c767001925963b1800c92c7186436883b892c3206c41985f51061257e131825f0fe524b6287892c92bb13542d2495b8b8a25663a086f292af243432f4955824e03c24a9c0d50cfb19f43a1864292a301741a0862f129f1cd435e494d88620f024a5c4df0b49252621e85b8928f10bc1e0494588f2250e35186fb8dfa1bea39cc73912831cec37a493f8e821c6a381c7310e051a1e3108686927b105c09d84788e831d0c3a0493b8e061cc43a3493984f624de0b6800c926b1c04254412382460322499c0ed081924c63a386818e621a02497c7470e621b72496c5210691242604c8909049d24ae28c823303de020c2b9467b8c4219ea494c73b0c89249e30e86788e4f1c9c2c0492580ba010431687330c45248e075827c924302c4127491f8b2612a248ec1c70019246e02681ee8c6f1abc30ac05d0c2a18da48cc23105cd245e13387e08dab1c04479461d8c3a1b5248ac1ef03d605a40e849138e761ce2488c7430e01243e34d890d8e8619f2485c493001924260c2800c920f1cc434f49058012017430387350c5d18362bb83b28c170024306860a8d4b188435249038a2a16da480c73b0d9d23fe2118433069123f604c824e888b00241a0860b0e5e1afa1cdc347088908d61cd82350ae1184e00486150c2523ee076828091f319f412b48f78e7619d2337c05d044218b4399866e84ef09dc0f548f58a8a175a304c62f0c12181c0c8800891e7065425448f1885610fc1a44535833214d425448ef818a113c15b83cb0afe095a476c381083211fa475c2fb077923a642382851025) (q (ReplayFast.packedGroup 6 0x1e5a2e5c5b90be6177c2f885cb15bd2b8e14287f895c3293c40f4adf8ff620ec41f884b108a084c0a0858f05720b8c34d869f0d46243448887410c9a1ad437d815d10862b6c41c8add1346111c4f88a7c95bb28ac12b894f10792b6e01f84cb0706284c1928ad3875e11fa2e5c23d05622b5c34d869f121a19345158a0915a62b6445e88c911b605041878ac90132041c09185cb07a92b66158823d141228ac49180bb050a2024527880e95a70ac456b86a10caa1a6c4868ad3102e232444488e10b7a084c1c184cb0a02158256bc2851016204456ac14104360b8a569c2b1047a248c51580bb15a60a144044ad387b20c4c568c4970d312b3e1428806959b05bc47e4a458bea177c432858f157a105c55783e91489191e09c84170c8e2882562c2c10b1e08f44918abb04a92b0e16f8ac304e22b14565c7d3050e2122562c5a10b712b0e16f8ac504e22b0c3cb82870f1d2b0e56187b91092028409b85b90be6177c2f8883f1096211420b82b904360b8c34d869d0d3e1a8c48889010c9a1bec0ae83b9142e036c23f847910860bbc41c802d06f629f4187832a958708f415882870fa616e42f985df0be21f243ea87cf0282163c2d7821b05c61a6c34f890d0e821ad45158a09124617243e387cd0176111c52783d515861efa564ca1101a9183605080db01aa00cc01c8ac9082e11fc1dc836b05d22aec3068254959321b444688c915762412563ca5308f12b1641d82870f892b0e182803f14152b064f387989577064c55d4abf8cd21d32522c857074a11345224ab3855e1762375c03f156d115e05f8a2f0c160e14375847f08fa104422b429195560a445594abd8bea17cc42c4ab3902620544f387fc85232acc42382910fa12ace558829115652ae655b8ab90182215a199c6cd0de60ee423f82ef06f60cca55dc191145d2ae6160823d156e036c05d8643121a2824527885c956f035c33e8922956b0bcc1dc4ab38f76279c3e94ab1906e279c4244aaf814217d42f985f1109e216442f84170272191c50b4a358c9a28d2556c2150ac118de1b6863706192aae55587b5050a1ee2555c287053a1fea554c5f114e3135c2d249e78bea16e24a7c0bb149d24162c7825491031f8c3ef89048a07140c4a846f18c2a1bc22e9c48d0ba612123b8c8f70cfd0896112822f04f325c413c806e8eab102414047438476095a39dc1eb0a1a0d2239ac1c712cd1cce2f688808e6316544a7472f8ef20032396c78b00191cae3a8800c8e531dc400647218eea003238fc75500191c463be800c8e1f1e34006470d8eb20032382c76b00191bf63b783488ddf1db400646e78036003234cc02b00190dd63b4800c862b0dd418a431186ea0c42189c37506250c361b6830c86170db4185430986da0c22186c2eb06190c2e175830a86130bac18446978d321a5a314c6990c510d06377834080bb1bbc02e40098dde0022370c72f0e191ab639786ac8d871cd44f346078e6a181a347c7350d1d187e399861e8d4f1ccc37341198d4e046200cc6a7003119a635386688c731cc431c46b58e621ad231ac73b0c6918c639d86308d171cec345462d8dfa18b235cc6fd0dc11ade37e86b880fb1c8403e46558e421c7a31ec7210e0918ee39086b689eb1d0c27a40978e86025a2c0c72d0b0118e639585808c6b1ca42c044f58e1e13d2318c71109e90d0636183408233195408c40978c7a025a03ec63900f918b631d807c80bb18d402e461f8c5a0172308c63100b9006630f8018801318440044a6394c629c2517c01f145d23be2ca88ee8d7b0dc435e49d986f22762492c01d124914d62c98534949f0fa44d04923847a248a0cdc02103350e2e1b5838a85eb0ba417a453f86e214fa22bc36f08ad114e1b7845288ab0dbc22a4041803a0102186c02306190c2e011830a8613008c18440c7803e031a1d0c379149d0116012804486e70dcc1d0439f86e60e7a1d1c37307450e761b9839c8193009c064454d86f215320d0c029034111a61bb84688a970de42a5454f86f2153a236c37708d9119e1bb846688d70ddc235455186f21542023c025008d29361018a4c8b970ddc2e54123804e048a553c5ef154b1174243494f874a03041e546338c66017236ac7430da91ba61a0894f0dd12a8e060883c8c0f181c0044995832a06d2346c0bb07b11a26353868c8cb30a3c42046058e861a22045c08b132905e600481790c0a1ccc32c4aa1816e042a48ec233044e01ba393c7430e4d1c563b3891c8a23149428883488d7b0d0429f86bd0e6a1c5254fc5c70a66299254ec44707a52a6e20385d895330d941b381ea8e031d0c38084a6899313244f74a978a82175a2b7c35906ca15ba4b5c58512d52a5614788369527146424f4a9189ee175a547c2cf04f51826304805c951b0c141ec4a8b888e14b42ee431988ee0c641e44a89891e1dfa0a2c05d028a18b4399865694ab216c5048a548313062424f427784ee041216ec06300c20b7247cc74311f12a1e153828f0f710f6e18783da950b123c4074717891e2032319c7170c652a0e0c7852d096d2a0611d8a0894ff102413e4a7d907e212c226883c926b1d0c49a4a7b939a01bc11282e68ccb092c33281b294f319941254a77891e1fb253ac3a5076529ce3bf800c94e315c42b9836509ee0d22537c2af0a5a171a536c48f0f4d29ae247885a94d3) (ReplayFast.packedGroup 6 0x28244918ac510ae18dc42e80bb01a205d4527884f0996282c0dc86690d750f563408747153d0ab62dc82ad0bea177c4ed42ad83a616e42fa82ad10a90cce01f8923017e2b1431b80a307a90ab611e85f50bbe21942f8885f0b5e13cc2c78abd10a221343b2853f0d220ab455780a1148a105c55c802d006600e4562890d0d020ccc3a384d90b8e14cc42e4691847a16bc279858f10a221343b286910d261ab43578a2b1412248c12a8857061a217405d80bd0322182c52780330146213c1eac0db07aa282a357c6850d021bec3a385c90b8e114422585310c66183c1c4841308fd14fe09c8133027e0ab4347862e89e7163c0c9853704aa24c42e3400180020b7c13844f18bfa034e1f385a48003034c4248001050a205222bc02d091e262a000c001019906ae26c809387d21692000c8ad00020ac411e81ab01261016504829191b207de24788d081270ac411e87af11361e24456867f0d0a1a04345864b0d721d1c04988c707ce0fec45d88870b2a0e940608731007e0f3406b844701b20c1c04c8489026204f446c810702160394026804f06e6154c0b189f911cd058e2d785c704ea07dc279805d0e3214fa049c90d0d361a1435c864b01ea0ac43d7889b10ee1e24456814105c60864106821b0126058c06087311432113c04d80a30c220a4430541638df6192c44d88770f1222ec1f48887007e284c06c809b01460a4422b40938d021d1c342864b0d06186c33f868b047a226c43b87890b1e16bc2e485c7089a114422588bb00ba18cc1f487190ca2221c049803f142609d406c80a309e628bc29f8163140906ae00081d3056208f40d5837f941223644ae88d083570ac43d78685121a1ae434d81ab11ce16941bf88c7090e111c22e873111750dfe0a082e30436237c190c4df11a106ae34087470562163c2d7837f0b92231c223848680030004066c2870fa500062d081d3056208f43d7889d000228ac50488bb11b2033447385e90bce231c46f814104360b8c34f86a30c9a1ad437d8adb110e13641878ac90132042c026804513350336158823d1412236451588bb113621dc3c4858f0b5e248c12a80bb0326293c44381ab118e17f446f821b09960c8401f80bf0b5e163c15880cc83570ac42c78923017616bc0a081ab06430b8c34d874114a217220d5c03f047a0ac42c782550326248c05f8a09145608640d58ac50c6e028c19043d58c761922000c2b10f5e243434d800111ce17a42f388c715aa237a000c6810e8e243434d86850d721a0c31d861b0cfe240434582b10f5e226c43b87890b1e16bc2e385c9088e0dfc46385fd090a237c1bd821b0a6e14cc29882e3026204f430f805d0c661854354866d0dda1abc00084530d8a0e9406083cd061600fc26582f106490dfe34087470b1e0ac42d785c90b8e243434d86850c9619fc34580f5047a1ebc44d87890282114422582e30432083402e86330cda1944049827509e6070c148c15f0e59034e1488ac301a620ec3cb85b90be6177c2f8883f109621140a0858f0572086c171869b0d3e1a8c48689110e82193435a86fb02ba2b6c421883915ba268c2238a7d06730fa44f840d381a61e842dc85a10bbe1ec42d7858f05620ce434087470be21eac2ef87b10b8e14cc4d843398be21eac10d85df0f6216bc2c785f30f4a1e7c3a7879b056208f40e98a09124609543d480bb0326064419c874d0e961d2435286890d6e1ae432a82e3028604d402e86330c2a184433686410d5e0dfc1d280c3089a182c1e4830b006f132c1c1803705e60c921bfc0bb0f46031c52780950f3a09d42658383038613c42b043398bbe1ec42f987a50b92111c22689c881a716e42d085f10bbe17cc0e983d5056219fc3418685121a1a0434589010c3618ec32586b90d361d1c35980d311922b5447040d3856208f407a858f0b5e171c2e4837101a60504228844b05c60864106821b0f020174319866d0ca2024c13a84f30386057c4bf409381ce024c05e80d481a70dc42d7858f05621ddc43688c3043614dc299853105c604c409e861f00ba18cc30a86a90cda1bb4357800108a61b141d280c1079a0c2c01f84cb05e20dfc1924001847a0ce4201840504ea070c000819102c606c401f80d305ea0ee2359c8a315aa22a21eac5df07aa16f429188d287ab0ac411e8a09145617c42f9858f0b5e248c12a8a07017602fc0c983d50ec61acc0a082e30432086c0d581a90c6e224c43988b711aa2aec52780a311060c8606d82f30c9218ec19046b3847a0ac42c782550326248c05f80bb140e16bc5048a2b10da223445888c11186293c10d887d05c600fc26580cd827a033456286330c6e0bcc37683210d621acc3a089010b920ee420184528ec71a6c3a085c9088e16f429183d71165172e1c0895087ab228c45488a1114e050410d8a4f05c621e434d869f007e1d0435a85c91416111c18283d485230a442e587630ff620ec3cb8acf057227944254acf842616e42f985df0be220fc42588450282163c171869b0d3e1a8c48689110e82193435a86fb02ba2b6c421883907d22b7453e89a28ec71d8c14287928ec7172c158823d0b7217cc2ef85f115ae1a6c34f86a3121a193435a86fb14561d8c56c828510022b3c405881115bf050456d4763915e22f446488e107d2050456d88888b972b7c2e5875d050a1d8a56fc793050a))) (q (ReplayFast.packedGroup 6 0x8f405f82be95ff15042ea4afd831623f257dc8410926259257cc62f02e2181a389c289051e206a283c195036d0d061a087130a0d2bd657a88be95ef14ec2e34af589261cba579c133017e0362578c18512ed2bbe1b5836f08ed2bb617682e907612bae41c8a7d12a12ba6401875b0ffe2542573c88f10de1dec4a84ae5850a1f5a56fc2551576095a56ec1b902c206da15fc2bf04ad227644e834895b7229424788a69117222c1a44ad9930220aa4f9cad513e52b5e446851b10bd225628e852711292b5628a8521112b22541a449f3919a22444f9460f8a3a183a567c8110a2a2032564c2af0bad2b1e10a821b0ff92b0e16482c70c5d2b060c8823f04b2033c0db4abd807204f406d4ab981ea02d20bac56102ea0e24317441f86aa107a55bc1b3002206da558c9b912fd2abe11e8a9e954f104423c4727803e007406c46e582de093a000c99f00011a561a7834d0771183e29188cc8013002434a42438d8a184c1218726876b0dac1b7847c86ab0ecc1aa83b4883f183c372841e82c728240b144038806114a53ec2ed05d20ed2201c3a708060eca354c13f14f90bd630f862f0d52181c1d483b3076a0d5417a4a9f85da1c9a53ec039043a0e2431642c58b5e114416241758ac2156c1c08174858716bc16185370b8d000600087f514fa1fca3f2c7e5069129f63ed85b90bea1f7414287d712e61fb252ac9230cfa286229fc6390e8d02261978329011201121eac58f0182113429f42b385660f52528c8d1148b124c3964a1b8de611e2505c1850e59281e1fd8a1493f314cc2c585c493b711f42aa857493930e9c20883b288eb157c23a8574858b0b142e449b18a3a16f24c5c58d117125b647688ce80d301a4030823892c324fc2ad494f8a1e16f2476c49312f922364298348908f05cc4064839803e007406b479f958e03523bbc5210a1e1d8a3b8c5af0566043a3b1c82306911a9e27b854c8caf050409b87c886ff086c0a0837f05c514fe1d28a190796122636c864288ab24041dc44058b5e043a1eac5af01a10dfe35186fb0d3e1ad43268ade8617104420986c483af111c1bd848882eb14c4361410f8b1a25b2068c58b0a66171a041c1810e55000600080d1115a218c3d7884911c608f40eb853f014a05d44738083118e0f5445d859501820a34468810f04b206540a3c48f11b1043e06083a50cfe1a14480864b0d720ecc06b80d50e62100c01c810f028e1154353865683d31844356830a81071ebc45680a5109208f4237837f11be020c12584050df222ea041c16f02e6205446882310a32137c2b58573093e16942a0854509260d5c19381d1073e020c0f44405814a08f412586770c361014443874f89ce024a202c03f140a0a421bfc7af115a08f41bf8405117616540608259032a0a4237cc0c1074a19cc33c86d90c96187437c4405880a0abc3a78173102a1e2c44e82e7144e11942ec474f878e1e2438c888707d228544684719814a092c33b861b007e281438c440586fe101238cc0a5049619e433b864b0d6e186c348803f0996284c0da8a0b0266064c31b437f814a19fc341868511ee240430d864b0d72092c0b8817711a20dfc45d83a501821be63988a1b07650dfe348889b10ee123c46c837f007e1bb644386eb87d228521bfc4bf032a035c0db820f145d05d6052823d0b7e163c160837f118e05d446f84050b5e1a043a3828b0b8e2054296823111a21464239c4df0ad50dfe16085af0b1e08f42398487088e17243a6868706fd14fe43184f384ba20ca239c3e707f622ec44380c10dd5075e47188630bd618042ff88c711be14fc0bac8e7113621dc3c481d7051605d20ebc2c1047a10120bac0a5047a0b042d784f30b1e19fc342890d0d0223dc34589010c96075c3a3824b0d2217242e3817102ee1144225853102ea070c23983388a7f238c431825d12c1034600080d11562211a068c00101a2218429f82c111ca17962f285b88a7f14fc2dc46bb91ae1ace24788ce8cdb1dc412541c380ba18cc33686510386039c13a46af92e6233a29fc8610bca23942fc853f11b91a4e225845112a11a4601c813f01b514fe11e85af119e14fc3a6868714121112306c03f099606e229fc58f0b8e14cc222c48f11ad075e20b813909e6163c32186cd0de6075c476847908fe1a0422587470b8e14c4228838912a10ab64dc897c82eb036c06a8039145d03460008ac101a20ab40ba4097875202f404b43d587ce2a9a199c80513e620420ebc46f027218320bac5b9047a17d455e85f103ae215442f858f0b5e13cc199884f02ea28ac504892310ae253c42e4175814a214442687650cfe1a040ba88f712021d1c099813f04961724317817102ee11cc303833987520eca199c23d0b5e13cc052858f007e2adc05f80c114aa00fc3b286830d0205d431d8747027e282c2e385330c6d034606882ad858216e40ebc5f50bbe2192068c2ad0b7208f42fa8abd0bbe17c442a8765109a21443fe885f10ca08542c785af09e603440ba8a2b1412248c12a885710ba02ec05e8191149e213c01f84cb07060ccc19c861b0caa01f40dc81d70ac10ce61c186f90c921d2423f8a130b8e104420980a30a6211120bac6830d0a1a0431d864b0df61d1c56d85c90b8e213c223844d0a66215c19c885c81a308f42d784f30b1e0854428884d0eca04cc09f83d51456) (q (ReplayFast.packedGroup 6 0x18225afc2ed16bd2da62ca8b689647164c479499b8b262c8a349c36f0d2526464c8899a97ff068c00048818eae22025d0c5e7174102162738084864700ac19140978482025a168c5ed05a126d626b89b48c6f008c31b4333912a0cca5fec0b10e512b56055872a912b144c44a4acf8a1e2b52307c60f159d2fee2fc89a497f320141a4489991320d2218ac02b06290c4e01583128cdb08ec052866d04b12fde343858097eb17c44c24bf38cd206ca5f8c5130b6d2fbe0608b34941f283c06a43cd832a13141e64bed913e0d225f5c81f0552209a5f4c87f055222ca27ac55709e92cf61d280c116790e6e34f82e282a3153418983970916120c0a8839a89e711342794be784f6071c4be4be5809e24525f1c50f0b6d2f86013802b07b12f7e49a86f2862300ac1884bdd889a2de2154c4bd0a660aa21e2c30107892f6e1c2814308fd2f663d7879505361e622e2c5a70b892f5e2b5857106b602341cf4bbb8ae62eec2b84bd58bb21754597c207165e15321e8c3d10ba92f4e2eb8bd18baa04b42334bcf852a1eea5e6c28f05261fe215dc58b057614f42e34b518276105c5a84ab987562ae25e5c8c70be2230a5e4c5f112fd2f1e45685f111512f1642b821710112f0e40a85df102d2f065e085ff0bea237a5e0c85f0be2218a5dfc9670bfe25fa47ac4fb039d0b4616888f4977b163c561862f08a217225a8cb5108f12eee27b8550876f0bb417483b689eb172c2aa84f497730504509441d883a29d2593c2a7164d1f0e3e1834885530c1c2c6844d055124b644c892c93eb22644fa4bb7801a1c8434c802707b92ed637e800c96432c8412c4bb3946216ca5d8c38308ed2ebe2fc85b493ef15244fb4bad8bc2269a5d5c43f0a3616f25d4c14f029201ba5d3c50b0b6d16662a185d5025a175a2c2c585098616625d2c57d14552e8e1f083c097070984595460983261822590c1a701ad12ae0658b74879b164c060830717060f342bf8259164212aa5c1c59317061b7a5d0c4d717352e7e068893b927605725c8c141082a11e25c6c3fb17192c360ca8b9101a102161fd85fd072a0cc40228085010e2c34245840714c52d9e087874d0e961a1c35c8b66973b050408780d90c421d325cdc543134e12dc24b820503412e662bf83cc972f17244ac8478972b0f845ba4b93880e11a25c8c93104b52e3e0db895704b52e362f485a49717026c0518606971302c44a6496181a214cc4b04b8789ce26d25c2c0ad077d2e0e31e84aa87930f2423b4b81895618f43694b7f87ea275251aca3501b5254629b853112a113fe1d280a51465074627f81d096fb136c25b4b5196a21bd25bdc93b09590c6637d831907611ce62d9873908ed0f2630c83c89493292449783ce96f30e0c23e495392a61d0a5bac3d916ea0f4a5bbc5270b7924fe2ba893f16b52dd609580c896e715542e585ab0b8d2d8634286810d721d1c5b042498cc6193406d824903712dc61718b290ab92b4e0a08383043e00ec171869f0d46193435a86fb01b62b4c18f4b07857614dc1088b070ae92dae2d58b6a96df0e941e44b6d857608441714b6b8b5a2542347c62f0d1e0aaa2e5c3890b952da60608b67945615fc1e541ff8ae615a40ff855096cb027c50b4b638ae615a40ff83a096c30f2c2bd810e96bf15fc2bb8ade96bb17542eb8447055e11f44a1c94305c52d6e1c184cb0abd2d6621385b896af0fd45124b558d9e28625a9c3650b712d4648083b2969f05041714b4b969629d25a6c5f50b6d2d2e20785b8894f14b42ea42a9894e1c1c38186b90e8e0f242bd8b14801305c40bb800905512d2612c867d01ad2d1e20b83a507660f2448086da968b10ac1a44b4387e216925a0c51306912cfe090846c967b0ecc36780d4963324344888b189677050410d803f0706132c06d86490c9a195434f86f70abe0b8c2e1847c96730f2c24480d4966f17cc06945358a6a28ba59ac13901a92c6e1838b1a9667282448782e2966310bc2f985b8965f13dc2db435f86be0c02596c91109552cae14d828910312ca632a86a0964b243412a4af987c20f4a283c02f0e5913ce5158b090e610c8e2fe85a509ae139c18941d783ae1fd427288d0843b08ec15c8256841f0f9c26641d78b3e2c9425c878b11a2135427188d9110e0c4c107864b0d6e187435c803f0142284c06b812f0176075c45d83e707b1075e2c883a5060e29d419183c9081e075a107c8d109c6221c26a88d90642237c25c86850cce13cc01f889b10ee1e24283821d041e164c0ca823b04b2281405f80bd02ee2be2283c03f0a0d13ce33388d109c6221c01f84d511b20c8446f84b909e6218c10d8506964f0a644314b25964a23423cfc64b0df61e7a592c8c709be138c27288df110e191c3fa4b23832a28242568b218c7a1a0a58fc57d0b8d2c7611f82410c0d2c6e2628593032a12ac38487070d0e1ae4504857f07911b7636e87309633164c0ca84a90a5a2b2412a4b178c9a1bda58ac58d089a1712589c3b913920bc44a84b118d9e035a587c18b15252c362fe839507f61232585c0a1026e284a552c5e907ce2a92584c6b90d092c1e49f855e92b7256c23b4a078bd2281a4b1c41512c616ca582c2c1047a10144988a2a92c7258c39e4b0390fa0c3c4584b01891e246e2498a72845f08bc48d424d849a07ba35ec1f50d790af611e82bc857f) (ReplayFast.packedGroup 6 0x73c547407f8b1e02442f587f50f12205463285930b2a05cc14588d915f606ac167888713ba175c463854300fe237c2d2871907c222b2048c817054a239a023c577142e2bec147828d008e1f4a03fc4d511a1011e0ee859311b2032c122826d0b1e239c2f58c650f1627dc03f82e505a62734026804706860d1448a836501e629ea023c1dd0f1617ac4fb8ba90196091424b804d0bd606ac0238091009a17ac0e881ab03ca07ac0c6851909aa034c1ce407f8b1e239c2f58c6500fe175c2ec846118c5285e065824504da163c634802f0b2629cc2bcc48f0e2101fe0ee85eb0bb215e43fa878b18ca164c4ee846511b2231c51389f703560b9c0378887175201fc3e9809f142e191447b824b02de234429281ee98d30b3c51cc593147129ee0ee8ba914f5319e2ca87c698cb165445d4c63913a164c2a388d8964f270c43182a50ff928f659387d305361eea423ca3d11cd15de0ee80cb048a09b42fa85b916a616dc2078c6318ca2bec145828d0fae1ed44a4842b100e0d2428788470aed319663180cb048a09b42fa85b716a616e463282cf03ba2a4454d834898cb163c2dc840f0fee205c0b982a30faa25242bb88ae98c70774065824504da17d42db8b530b7225e42898c6318ca2bec1a4828d08561f2a632c2cf153600bc5da4c638b1e234a630c5b916a616dc11184230f86144c3da4c5f85162bea619cc330f7531760ee87d5016e1c3a62dc43d0e76072c3da4c59884e10e444c435f86be0ef262bc29b1175249e1418afa8aef15e405289270aee306a62ac2830fb5314e14c87b298a30c3c5ba4c4d954a2bea625c495111930fe1478afa98670a3457d4be987be23aa493c92704952d862c586ba9653103c3574aa583ba02dc4be4a4b89be13c24ebc4d701a526fe11187c493630a643e8490585321f1a44fc8e3118e0f9c45d43218bfa0c82448c2990f91214e30788150a32237a411c5f10f9d0d3e23c834f08f920161f483da8edf22b43e9843b0852227239dc43d084e10e43e1471d91c6204c4d888dc8ba7183c2de4559889a2d8212dc25b05c5152e009892489eb0bbc1964379802224921bbc74708e909e65a7869b121a1b645b4425b9652157a104c5f10b6d07763b7890b112104160ee8104832f06541294183832e181a0b3c23d120904562ad84f50ab101ae08a806b02ce099c429416784ce060c21f85bd0a42216a035c11500d6059a036c42b126501ae1048261104601b403585bf05be0b6c01782971009088e2f989d2841308240c1c4990305082605b8261087e16f4290880d052e20aa0fec8cb17d222fa0c1c34901da05b41404167822a059c0bdc49311a5059e0b385df184216e421589be82cf0de41bb889f0bbe175208ac49311a103761fd83e7062102de24b804e8117045406a4069914a02943d3404f989a0d1400589d7038e013c0c18069044a2a3c52581eb03ca2a6428f816f0302152c04582af12e2053c08580990fda20ac465823b0496312c339408b838e013c005822503ca06040b38c4d03d60d6c54c8c2d041209e45d480910216037405b4069989a002c0e3804f005e30cc045806902f6088c0f680eb0e3901a602789d7038e060c3f6806913ae071c02781830e762332034c1a3189a08ac616800b13ae071c02781830aa630fc0c081e503da082c034850106ca0d6c127827b0502026407d80ab03fa09c442d82af0f4e2294465825b117e2a942e98c4f91660f3443f425b882a096a61fc9d7038e013c0c1822b187e216a626c9d7137d312e4868a8098932434129425b969e244c34e425384b615e41294c478d4a2d3a622c0a5082a16cc39f873d0cf61b4451645d387f6174a618c58d104d1c761b2810888eb1a7c38e847505c508ae0b589d7038e013c0c181ed16822342111c00b149608ac1114c2d809e071c618800b13ae071c0278183185a30ac1128c4110b5144614d885c8307060c28881ec988720bc10d87d89883234461fc29b10551cee0e3827b05020494027800b13ae247439d4c3d8fd6086c4614c3b8b4e043a61cc553184a1fb261bc29b10b130d611d8a2a9867071c618c16b03c930be10d8b70809f275c0274c2d93ae10f42de8b418a4e2d02027c04f137d1cee0f5851f0e7529263f587e10fd21fd43f78791089a0c1c0608a48985706044904c1d8fd61f843f48c1d0fdd309e41780d1105907f60fe8c2698531fb446584bf1199309e11282da984b2334265887e98470fb41ff83109843177c5a9cb530b6d28de40985e9102d00f601e8a36983f13142ce4c1d8fe20aa43fb4905858224124ebc0ed13ad29ee084804d14f5306e05283b285970b2c13f4c1986ae0efa193c4df093e15cc2d28357064e0e7a126c57106b615aa07fc0ff0499305e0238090982b03b40844c13880e17525d9c13f007203625b9c3e1172a2dfc5b949139202244c5d94c11920228b2607c0ed04f92f1e21585b893ab22a45e389d48837106c09d844d172d30360bb81710c15302e25b849713ee0682604c67d04ad075e0eb87d28523221c1e68290980f281c4684c0593462822601c0d90cfa096a190c3210b4908762c7821c980315142b54b7394e20c4a589c4270b690dae1b58b7282a3018c0a840978136025a17aca7d05e913d61b584f4876f0edc58941518056054238cc23b0e3125461b889508b970dac2e546098042)))) (q (q (ReplayFast.packedGroup 6 0x144628887d905361fd453b8c1d182716e45a985b70856142c3f245798b6e149c60945118af2144261dccfd10010c662268415063230ea288c2b918ae144443f844d1636232a288c44d0a222c6c40f829b052e319a288c82d19e6144262bc82718ae22cc4bc8cbc9a03042c2de836900a133fe12a82570186182267ec0b70e0933ee2cd8860830b0614137c59b119d061613780df030933e650087f2830b093c0c28a0112f93016486874118092ade3198219156d33de0c2870c986f30dc4634cf58b6e149c28985b9084e0d225f5cbeb105933ce4bc85b916a616dc215850f0eee0a5c5fc4cf185321f3a677c44d116933b64bd80b715c533ae14b8ce9901e339e0278a7299cb26c44184ce3954a204a670c52309221cec2de4cdf8e761f1266ec4930e412a9e2258aa699b7124c34c4cd98a3a07ba380c5330e012d1e0548b4697d72fac41741fd83fa233266bc2870f8d335615088ba895f07cc2574cd385320a844194693839a25f215dc5c7057614e43494cd18b8212a2667c28715f5333615087d499970a744054cc98a16312a663c7d107f21f12662c8130c0625e4467407980f20512661cca3009e1cb2660c5bd0b721454301417b82f61c3a65fc42b087e2d02629cc530fb124164828826997b209c14b880899770a5c4034cb98e3e0a644bd4cb798fa1fe414e87b6996b10ac0834cb38e3e0a843964cb1882e02a453a4caf850620fc14c87c9052e32b64058b6f816e1cba1a7c479069e1044361436d889a2dba0f4c36d03d132ae65488068ee7007c0118a610ee5176e21385da994f329c2dc4ca9816e1ca23fdc8090ee21fea653c5bd0a3a180a234c46907b92b8e4e18833053e1fe24e8c9d115c620622bcc4970af1329609a847899472cac389883298ab31543ec4ca1915a106e2d3841a993b0a643ea4c8985321f1263ec299052e1ed218cc3a50e8a1d2c48086b9063130c614b87d697db20245dac0b70e4129b64fa85bc82fb05f44be4a6b915e16344504a0d9112163443d498b9316239241ac047186220d22c4cbe1121501fe03f85d8808f162402348e184561cba2edc439092a0d22232c5010a462b1c2b041a188ca176a03fc46500dd011e023807f191103ce4098aa50fa101fe359804780fe09a402381a104d203ca464c58f11cd173e470858d116d1526473858b11b10cce464858d11610816473858d1175080623085d4812331642de407f80fe218414c829705061f444098afb154a01fe023807f012209ac0d0c5930f5103ce0238a6c812301fc247804704d61e9a03fc1a10a9203cc03f8c9d01220fb414d8299052e30b42a385df138e30842db85b9066610ac27689790a1e2fe20d0ca6b00fe0a6c64e809103ee177c5068c7c81e703cc03f80910a922fb437585df053630b2079c07f193a02440d0848f01e6216a0d0c30f09b20fb425b81a10b9e0f4a079c07f012232741f684d9138e03ca0d0c4d907da1692079ca3d164e1c4c14d822b03420804102827a81232ed424a809101e6177c6108c9f989616e264ec24504d92e1621e8b848ad31244641408f8ad2023c2b54899885a226264dc513069113361f3845d166e323c25984cc96b7086c5ad4a438b1e290a520c58f148132662c787b0992f136c2758312992b0a6c4fb48db91b6162c2c688b499270a6414d829705061e3c3c98797192308ac3954c8f8bc61752389c2450e25141e59388630506141a619cc3305320a0c3dc40478b12011a646c8bb051e20f2424c8ad051e20ea283c5071091322e42a829b115931be42a82831075011e0238c6f1913164c46b4c8795f63216115897c990710ac21f88989237246c46542fd89220bf20f2c275037a0792640c4390691306660c848c98ff0b3c61f428d851a1f4a63ec4970e210bf617e834898f715041a44c79887214842da4c718fa22bec638881298ef123c1894c75947a0a6c14189c3109231ce51c872c98e328e44be4ad790be142c56b4c6f808e1aca636c5e1135102ce21e80b298d710e42138491113131a618983d282a305440374c138b72144c215888a8667154c2db85b90ac6142c609833298cf221c4bc880091b7236c2c888bc98bb317457d4a1d98ce28744734c678bbe17a44634c6388c20f72625c42b069130b62c988d897db164c4654bb58b262fb21ddc3bb093e05ac2488bb486bf10bc1af4bed8b2a22d25d4c44716f12d1605b870c968312445f648f1816e1c3a0eec1dd11e102de0ee80b6809f07740274a7b83ba2d02115c1dd045528e60ee8c2c944f07745d449e183ba289a112c1dd04490d260ee8348939b07744f0497183ba2732399c1dd0e6524760ee891c8453077411448ff83ba23fa2bbc1dd12e101be0ee806e83a3077405b800c808f011c133807f03a22c9c2ef8c210b7215dc3fe8593054621743dd842b189515de2ef85b918420a5c14c87b50b2610ac407849517f1074603f804704ce09140e885770e272bec141871310c5285e0ee80b712cd144628888d88aef077403f804704ce074451e80b70aee27de0ee80b70e5915de14d89668123319414d809083a307742ef8c210b7216dc4bc8513168a07422a4c59310b9151e2c987cc83a31f2c14c885a81e7319c14c80918b2a215a03fc58f1471011e2c780cb048a15dc1368047012217ac03f828f054a2bec16785930bae203c2a38549092e) (q (ReplayFast.packedGroup 6 0xdc19c89430632218c15386718ce21eea19cc943006e0c6401e8943006e0ce450d86b78b621ada50dc7dd127e29923a1c5590e850ce64a180370fba00f419c49c593fe217219cc5b106721ade42f8bc10b4a137c42d4339938a299201bc943006e0ce414c86b694230c141e9494592a22dac2e34339928600dc19c86b784c61f6219cc03706721eca260c5750b9216b44a84339806e130204ec09d067100de4a1803d006e1adc14c82a115c11ade5088945089a111c09d841705321adc50d8263057220b4413813518860b8c34d86a3078a1bec494881e94370ae449f8a728d6f0a644a285f11552098c416844d104e169427386b6928b2514508c2991421251614c8a1b14e6105c15c813b043625141714a1b8532105c15c813b1552098c4168c05143503c609280f0806f250c01e8037160e1f4c14d8ae6960f2c1c573493f927e2e7c2be8a08960f27f415e87cf0f9617c44a54ae784c61eda55bc93b13f929ce131882e806f00dc539894315c20a7c1448ab695c3098c4194ab795f6098c55b4a7385360a5c10ec815050627dc57d4037928600dc10e8afb050628461318824843b00dc10e894293e316e45a985b70856142c445421d84c6209414b8caa82bb1fe45fa882e806f087401b89430572098c542882f02ba24fc56c415d84c62a140ae8ad8927f1a043a386830c7a065425f8cd101a1057641782b9094228240ae857d0e061d1c613421d806e249c4a1821d052e11d623a86368dbf203c5fa88d48d6f111c2508c688c6f23345fa880c88eb08241bbc81106db02dc4bf421d852e11345f682bd052e111c01e836d06ee27c42a98297184a30ec15e821b089a1144225844705720e0c10e8683121a1a0431d869b0e8e11d417185370a62050c31b831d05e22b9a10eca5904390dde15e8cea86db123c67442bd84360ae45408533097e1a041bb403792860ae401e8a1115f608f42d785c90e9a1a1c50480370506098c09ac82d155220ba01bc2b90b5e17243a68687124602ec11e8a09057a1b7c3a586b90d6e1a9410d828305c604d40a18263103a208449f882706da33fc01b81e8927f0f1c10d881d104220b449f8ae09423250c5088263150a29cc4174ab78ff22a7605b897a950b17c45d585b90b6e10ac285876294e72b6449dc2b90a6624ec2ba493f8572132c35e8383127e04d40a18b070a6614c431b861507060c2c5d886f30dee1d0435a85c9063a0bc45b54a11942229dc5394a119286082415c8a1104120ae414b8811138a2a1253bc0b70e2129ce14b880c942302dc4bf848f14e6271654085330d021d1c2ba46718a221c4a1b5c19502cd088603d805d06d619c411049439402250c467495f8302271203ec44d127900c6018807c928728044764861853220c238ec2991049190650087d0830b28040c288ce8bb70a7c409828918990f6e1448ca910750f163a0890d061e0f6c05d83c48ad327dc38944c1850615a43ed444589221f9220dc9bb10610fde1878a11078b095c54e89a2814f01dc23f403d814e0fe41fb803d0fd623144af887c818f109c640403d814e0fdc1fc83c5014e0fe467c803d014e0eac1f183f707f2031c15c844519aa280420d88e2888b029c1fc83e307ee00f41d580c7088a0ae4320844d163613044af813b0572113435e85b1053a176c38e46bd8436250c5bc44c18982167446b464192be22e2222c59b1109031e66387b312be1efa053c03d014e21643e480c705320ea6131882886d316c44618bcb1205031e08b80a7807a029c3dd8cfb07da0ffc42b844d018e0c66131881a818f213c42a8b47060e2992054c0a9145a0ecc1d48c0c814f00f405387b305321f6414e87d710c21fb2053c03d014e165c1f683ff018e0c6415c8369194222821b4c13b082e0a8443b88bb110e11341d2893d16362e5c37986ff0dea16ac2d687410d4a24042ba82e306d20ec218cccc70fa61f1c3df82b90631031e1ff83ed018e0ae432084450d461bec49e844d04c62412222c13b05c60a6413183eb996e2fd4621436984360bc435e40c787fe0fb43e387bf0572113458d89fc814f00f415c8a01112e21d445587d1082e04ec06388b9089a0e9449e8b970de61bfc2be890d0db21a945a888ef05c6029c10c8cfe818f00f450087d106d20fac1e382b9019629dc34d869f0cc6233c063848f0981031e3c28875112e031c2224a7782760b8c109881301be0ab2430c0df14451b7e00f802104a50da62cd8ce4807b00f41fb83f906d20f163ee8861109e307c5324369807a0da41fc8a0111c60a7c409828915f60fe45524369807a10f405683f707f203842de810b19820da41e24641914221e42268b1b15b5082628a82088c7f2d143eb4569968a30c229ec85b1982218a03cc47900f211da288ca17164d047e08f82da8983130446b84c5110906162b48cc0807b00f442c818507da0ffc13188b1105221f43f58a5d04760ae418384c50536266c463853311860a5c5fa880a830b00f408b414581da32d208bc59b1189031e488890d057206545048c05032e2c8c11f8241022e14f4063863f0c822adc303403d81ea032c0c283ed07fe098c2d0851110a221343b287dd1036215442b884f14ee299416382c9089a065418384c506da1b7c36c863b0c7a1bcc01e84ad028a2b0c29c834e94ef215442787dd14ca0c1c5408b0906d9) (ReplayFast.packedGroup 6 0x1dc34a831b0716010431486ca8983171c42f85c888eb0a843e44003800614da1dbc53b0d7d0c2e01980da8007000c6448003061631ba18ec0c10e850c2e185800319510c2e0018cba82c316e45a9816085db16c45e586408007000c65742eb96de1f22123c42b182905e62078417104616e2001c2b90005058653f8440801f00bc38f4003857a1e6c0a080a505320a5c00187c10f7a1ed45fa87cf001e1d34352867b0c421a1c5b682e31432036c10f8246801f05043da8bf50f9e1ef43e08753001e1a7437a82e3154e087c260400f82821ed45fa87cf0f7a1f043a980a511ee24044e4823b12a602f44cc817900aa087c1c482e30d361a7c351890d0c9a1bec12a80db0d2211fc0b0800f0826182c30386bf0cb614e20bcc0a50282254c05f80bd0476243c1db869b0d3e2434326825501b60584008817880070a5c15e828315f611d43cd8141014a0994001874d0e8a1d2c352867b0c421a1c48086fb16da0b8c50c80db05da0ed403a824785d6091c008881d04a90bae052899880071e6c0528141057a165c132812b0006087c1c482e30d3a1a7c35086a31202193432a86fb05da272406d869108fe00ec20784130b7a14045b885610a6614c435f86e109a1000e09580a502820bac001830a85d7007c4a94003828202941758003000a001c1748a7d0476254c05f86cd0dae1b4c48686a50cf6188431d825516da0b8c4cc80db031e06944928881041605bc01681bb070612e418e430b82560504478812b052e050405288f712022184123890f12a602f405f83b70d361a7c351890d0c9a1bec12a80db02c200443038613145e189441b8041061624a21dbc0a5139204ac0a08b6d10a205045b6812b014a20841d983b90dfe15ec00b86210b8e172406d853108a20edc492490f8256086c0bb8b4f121e2b7a478c69d0dea2a9c260c8690703104c1c0847e88e325444a284c1042211c45b8486996da0b8c4a2845113b521864e4824b145a15f44d184130b8e217e228895090b32eac2dc8cc90b6d214620989448f370994141879b15f5213647b8c108f370a643c782970f350af615e829b107f166c4714821814a27240a08c1b083215ec41045398b5624343a082550b8e14e40cd48378b560ae429d85c70e9a1a943438a4705c50af62cd8299057920861f585c68f371e6c3c9481d82c228ba1e1c41915de0f0a3cdc5b119210bb617682e910d21b043cd475f8ebe205a3b2c8f1102d0996132817a8ebf00bc387471580d61cba338ccad0f9119062dc864116a6312a320c5b111862f2c5d345cb850e1f222b4c2a10f6e33b45954537853628f42b48b2686732c9c50b8a9484cb0ce4018853710c6099433845378e2a172c29b825f0c8114de29b8a3c84cb0a9c132471585320a8412f88328ce319c413246b791c60a7c409464190661edc54e8b2a8b97097c5714537992a1c4a19cc33904d600c219cc33919f511ee0b0819a86730ce412f803086730ce423d43c385c60f0c23f447b940220c215ec7d1052e0af4409433994020a5c19c441988a232921f5c2e308fe07d411043398672204a1e1c1f304410ea60a182e300f611fa1b8c29d0fa10ce643087d1057b16c415e4319990a1f4215ec283190d04ae1b8836f0ae901e62858348806300c403c812b186e0ea2062c2b9018904ae03c803110b20ea42d8829710160a0c14c883f11c21f22062c93f127501e601888bf00621fac462858514bd01263a4863d006d00f65d183c305f60c4c57c83d902562e4a01bc4c5145100c64ce803100f200f401b8ae105422b9a01bc079006200f401b8ae1053e0124061c28915f5012613183390ff100f60188a3d006e00c414d8318806300c401b8079007a27041318c5280630af403c8037007a190413188270ebe2074410844d057227041f587b70d361a84351813b121a1d0460286fb1346043c2ba813504aa095c2d585ad0a6e086c0c880c3018a172c23d841912a21afc30580490061190615e8079006e00f44e08c7d05322fd43e387cf089a2ada078c27b01e20a022edcbf9129e203215ec07904c600dc01e89c100f20af415c83eb0d362b644868c0514a6065a1f5c7b702760fac17142bd807a00dc03c89c1057a0a644e089fc857b0af465b8bf519e101e603c8a010b87238c288c2a10bb61f4223bc2410c110ce651c897a80f300dc01e807914020ce217ec42705f90ce64188339119d119603182da867302bc63583c080f300dc03c8c7486330a5c122881518e6328a03cc03d006e270414c8640806f00dc4a18319006e01e443182a70f760ce41608511106d01e601b89430b62098c40d807910be2f045fa85b90b6e1ff456b842b05461eea03cc03710aa119442b89430672098c40d87dd058e0b240658a65089a1d944268851032a12fc50d871b00f2103c208885b0b7a25cc2808ac702e9119601b894306721f743b3803d0d6e11942e189ff10ba12fc0ca844704c6206c23b8a11095911de223823b0e121a1c52c825888cb0f1c01b894306720abc160883704c6206c3ee82c705921d9c4e28765109a21440ca8533097e119450d871b08ee157c38a8ac688ef14cc1c483810c222dac35689f906122dea03cc6f30d9a19cc23b8079071202a43084a1b8a6624d2232c4bf0706286c20785bd10b625cc23287fd158e1c940b98bf2943714cc5ef8bb08673))) (q (q (ReplayFast.packedGroup 6 0x41657d8417043601de13080a680eb000c31d86d300fa00642088413082e050404c80a30136098408282e30d361a7c48686050e821934095872700ee16bc1628aaf0b8e130403a407782561044209840f02822bec2dc85f10b7a093c280807702ca095c05f816308e105962be84c102c71ffc511886e824b28ac12b8adf017621ac43389a110e1041604c8261075a028c2088413081e04940b1811f0b7204142f88892820b08f42d7810517ee2b120b1c5af04361d5c3ef823d0a7e1302092c261082e103c57d85b90be216f412780770436029e31f87b280ef05e440881df11f6225200cc141003201dc03d85cd066e0ea203dc69f0d46193437d80a701b501de0a0801f00a6165c130811f00720864171869f0d46198c37d8bdb020a0b6a00fc21f0712287c17140198282007400c8afb0282007c17185af172e1144225836f024a01dc37986ff0dea24343a086211202171c06d83b903ea004c17486110c4e0104562866e80830ba4009821b12a20bc4020407784c2050400c812515f6007c17185af172e11441b785b100ee01ec33781f503e6171c498816680f7050400f85af172e11441b7814105c608343198651050e112c11e8a55017a039c03d803301b6190c48686050e82058a03bc28702820b8c2d78b9708960dbc10d83810fbe0aac52a874d0e8a02f4310890100ee036c00983b8824b2bec0a0801f050e0b8c2d78b9708a2112c1b780a30136098409286f3121a18143a085c703ea01d4319821b0ca22204073823d02ce059413a41258282026c0518afb003e0a1c2d78b970b6201dc03dc11f020a0504171820b050e1144225836f041a18cc317865101ce01ea082c7ff17ea21ca03dc23d06de16bc092867f0d1609d40de86370c1e082408281e7102101de23f82e30b5e2e5c228844b06de084410d83810aaa155c30a88810fbe0aac3628745037e18c200fc5af172e1144225836f0d361a7434f86a3121a18143a089010c9a1bec2e3872700420284051809b003e098403ac5af047a059c0fd862f024a001c19f81c2803f16bc5cb844b07022bb42604019828201dc00f81f10442006403d807514690cde58b80da84431d6c1308bf50eae086c3c041f188a210645cb86f5120228c200cc077003e09840a080190de61bfc37a890d0e821884480812b01b60ee451882e903e100660a083b5154e11fc00c87d70fbe2fd43f88211125208843a687450c42240406d854b077100660a0820d043618bc1e183370d2a0d341a986cd0dae006448681848787185436580f90716036c32486370c36123c50286de83e3004c5cb85c7089607d40f886110c5e0bc4313818500810416104818b1021008623f8aa70d361a7434f874112021934074401f828209841be801d020a086410f811e803b007c00e802118050df60a08451083202fc5cb86f30afa23e2082c261014209cc2d8837d0de61bfc3a086a502562084082811e86fb0264130827302820ed408283098c2e1f5a082c0a10b62083434740778b2e0504171869b0d3a1a7c351890d0e82240432686630df61c9c20c847f020a2f6c1c4807701b62bb4130811f05b706e40d8819503222e2c38584ce820b11fc5538727025603a404c80a3020a093c576827b04c205a43868185019e18ba0f8c12b0c5e251409240e98e4e04ac06d83b914621a5417480e8820b2a9c09580990142028c127826115da0414317812507022512092c185023f1f5c5fa87f0820b02640f882db023e049414080cf0fae04143d940cf832606c40678252830b2c7456f407d857201f207cc6150d9619bc01f838a80fb06142cd87d1053a01f2074c31b098220da03ec59b198a06142cd87d1082e18ec0508785112e05042a9807d0e9a1d143a586a50c42240437d82e301b60ee420c847f0752004c34a831b07161344363820d0c3d01f62a981850b361f4420b863b01421e1443a8897028201f434e869f0d46240432686fb0772036c553841908fe01dc34a886880fb154c2cd8813030a1f4420b863b01421e1444b81410da60b8c03e86ff0dea188448080db077217341778a31172e171c22881f50cde00fc44288cf09c22c3a04ac2bb0d7501f63e8828702820b8c20b80a10f0a225c553893d00fa106423f83a9088e22e41e1837d06a61a5444286cd0dae2444310865301aa03e405d809501d227ac327865111ae1ab4319830903ea12ba1e1c141082e11fc1bd83a9083224f455382e3102614743c28875112e134c3f983eb0786171c2be8851164a1b32269c20b0f0a21d444b820d16d6134c4674869863620da430c5b917e2320a42fc06d14d921462bd83b301321a5e0be824e855710641f585c70b5e16ac2d682ab0d2e1b12364c8750aa60d3c22385bd194e27d4409806d050a2bea1a7c3b508fa17241c585ab069e1b2241bc38b0d921b1c361861f0b562bda269c8230b8e14b42b684d3140221d415d88d69047166c3c2418989ca148c0c4482182820b8c5b682170d1d2076171821f10d11ea610185508da7000c4c6463b84ca1b4c3d5863b0f3708243d3475399821e9a3a1c0c5092e1ea2369c0030c7609943ca86d304ca1b8637087a68107020c3c946e184ca03144c146d384c21e42320c9b90e5518ee13286298b361eb2312c4eb0125006601980188007000c4ce46138a4e223229bc5210b7913461dc847f01b6) (ReplayFast.packedGroup 6 0xb7c1d5800102ea000c0f98261082a03e400c887315da086c62386d6803310540a0847f003a165c2d3828915f62e5c2258451053e0a840df8b4f019e006407441bf84360ddc3e740f985122bec14f82a101f21ffc3de80b706e903e62a98415028211fc1bd85bf05be0eac0008175000607cc00e85970b4e0a2457d8b9708a20dbc14f82a1019e082c10c820d0586187c07c86c70716079c0df84df09ae232c5028abf057506fe2d385710ae614b428081bf0b8d079e2cf837b131e079c53b87ca83cf062c0f342c3882a169c1a8834d0b66258c39b80a3121a1d0408f42bf889a13cc39882ab925e268a13ac1410de61bfc48687410d4a18845a78241023d09460008a5084870afc49882c484431a6c34f82210c9a090208fc219041a047a0f3c5190ada079c0e283a08483028c18542218e82243456f811f0afa090411f85c70c160eda067c37d028211fc55382e30d361a7c48687410cc603a405180cf023e00e45ed82da81d31a7c326869d12021a6c3a0814102b603a20fdc00104ca1ebc150878f0f5e0a7c144879315f602dc39541f583e22b8a0f9cca310660a7c3fc81f185422a743db41e593ee1f4a0e1c29f0f5d06fe4e785b280fb1e4c14482a10f2e01f43c741999416093a0bac00102ea0a7c50088e282eb05d4150883e82eb05d42cd87d082eb05d4061883e82eb166c671407d816e2b5432040018c761b4c000807d03320ae41308ccb0fd6028409b817517ea30f20d8ca9906ce15bc101891482eb16c4171869f0c9a284c43e818502ea03044618bcb0e9e22c20ccc07d0da60984000807d0fd61f240ba82ec832310fc29b4185941e0b8a0bac0c514b9058e378845280fb000450088c4800f107c518400180fa18ec369800105720a74003404b80f60082003c0070132012c130807102b600ce0a0801d07aa084c019404b800e02641ea8141042e0b8c34f864d01b6035405d804b003e0e240ad803b081e16f42808b710a66098402ac7e90fc2293c3f7404b8282026402540218d461bec0a081f10041001e0a08261000e0f5400e805500e2084c0ad803385c61a6c34f86a3121a1d0432686fb0256036c06a8a13006602ec05f8021081e104c2dc85f10b4221cc45b888315be0d3c4d0857d0576235202ac141003a0f54130824f0aa6085c171869b0d3e1a8435187410c9a195437d812b01b6035455380bb017e049402a801f02b600ec20787df0fd21f842de83e91342140467b8c2902e904960a0804b8d3e193406a80bf0d461bec1c08aa70d361d04095869d12020074010840f0b7a140453e8470800f09842cb81410146001c00e807104260b8c34d869f121a1d0432686630d6a012c067840f075e16e42f885a110e6047c01c8bb30176030416d88b7070a2a3418f411f82562b7c0c2857d1779012e0a0821305c61a8c37d869f0cc6193400e8597009600e45d981b117b602ec060819502c60b6a038c7f10f6617c4609404b86fa050400e80a304260b8c34d869d0d3e24343a089010cc604ac067862f15da0612003c2610282085c171869b0d3e1a8c3a086fb02562a9c1c08019081e0eb42de85b90a021684003838916e211f42988533088e11342e0804b0fbe1fbc3f486c3078a1aac3f0830d15a5012e331864d00722ecc0d882510c71001e00c814105c61a8c37d8381154e1a7c32687270d361d04095890d000e1f7c26084710afa02fc12b400782820b8c35186fb07022a9c34f864d0e4e1a6c3a0812b0cc62434051837f018a04942be89a3021e111c22880068033050417186a30df60e04553869f0c9a1c9c34d87410256198c486801f083211e44948447089a001c3ef87e90fc213044a283e90afa0f1412a81990fdd001e3a0812b121a033c062894510d6219c08f887080030ae403e863b0da6000c1328019081e001c038804b00a600020b2c40f179216e20adc1410d220864073c64d0735000613985b104c200040ad8121023616e407385f11021014e2d7805700a6050410f82e30d361a7c3a0864d080a171c15985c90a62111c0b280db01aa1a4401d80bb04c21f843f788050fd1059620884130146026c1d68aaf0485012e2078afb0b7217c42de89d9037a103c2de85010282087c1c482e316e21a6c34f86a10d4614cc32686630caa1bec2b0847d0972111c22685c10096036c348803b04c21fbc3f487e1023f0fa41e2404b8826105c051809b04c2012c3f787b30fae299c0e8404b80a600e43548bb30362012c12881910c562a7c3054075823e16bc139814105c6082c00e80750e9a188434380db0352059a03ac5c9088e01d4073c5bd081a225203ac5c70a5a17243ff88110ff60aec2f8880f0e9e135c5eb400784ca18ec369807d0006006420784170826104403a81650ba600162d78005000e1a6c34e869f0e822404326812b058a171c161853115d5001e0a085b105c62db4105821b04c216bc13980010eae1ecc3eb87df0fc6040411e8a55017e02f426086330e1a1d3432881810d12039c0f240058b5e050413081bf0d361a7c30287410c9a04ac16285c705861c9c4a28531000a001c11e81c2837f0504171821b061105962078afb0b7217c40b281bd86ee05e20b2c40f15f616f4280841702820414171869b0d3e1d04326872701aa01dc05d812b0822104c0a0837f07aa02fc062847102c721c44358a4f10cd)) (q (ReplayFast.packedGroup 6 0x984027c001009e0774000804f0be6070c027800103f62bec2f9817883f717cc4e985b90b6e2d4c0f9c4231936079e29584fb01e107762f9817592f2274c0ba4179850e088c0bc41c9850e088c3df4179955607242dc81790b6d072621985270b75070e2db85b916a6142c0dec423069106b62f98299052e31820bcc51308461f0a0bac5b70b722d4c28784230f860a745fc41658ff216dc29385130b72108c3b1415f891e04061e688d8812b2344247824505be270c6618a3c809f00040278095022e04043d787f5010a0a4208bc59708de227c19041018002013c04a83fd0641025614d81010129041649889228203041408b80cb0002013c080808587f60c8c0424101822e013c0af800109be13c414f828905422bec0928cdd079a04020afc11702be00041f383130955057e62788ca827b0f34459412599d21f3208bc1030ad2098c00ec29f05421e4c3c7801d144501ee3c5807a809f013c08b81f6823f09144e18a3d13ee328a08bc04f020b123c081c28915f60a7c15080ce820330ec3df404f809e1fd446f80c511b103ee480898681d300fc0db404f809e0256150829f051201f60538afa809f013c06282a10f9a0a7c144880f19ce2bea027c2a10f9e0a7c40880c3009e25fa03dc297102a0a640e887d280eb2b8c14d81f080ab2ed43e3404b886616d2020c8d7097a00ce01988ce807717dc2dc85b7084627d2019c8dd004314542fb88fe803b124c56a40058e1a05a413d4001800a045c2df82df0756000c0028829000209843f54019827a18ba000c2df0b7e099400081a304e100060028001117e0a7c4638369018a297a000c0050b7e0b7c1d58003105200040b7824f000a0064463880b004200742078973117d008604c80050032231c40585bf05be0eac000816f057209943d281a315f608f42e58bf50e5e230c61e80c5118206fc5ff812f05c61a6c34f890d0c9a248c5158a13017622c4527887c803b001400c88c71016068c5fa88c3187a031446088e1013200142df82df057209943d287c90cae0b8c34e869f1202193453a8b0b116221f458183e916e90066002872f000a11d440580b70185000600285bf05be0eac00088c701860b7c2df800507560004463829f0b7e0b7c1d580050002231c6568474802f1f245b789e2800b00142df82df07561b4a002c0050dca0062002c59b004202642df82df003201f415c8005002e007441f8141104605bc43a88970fe61f444be815f0066204c01d869b0d3e01043a0864d081e104420980d501b602f400886070c16196c35f85ab0b92171c22385310a76237429c885f047a2bea020c141009500ee0a081d505c500ce43086030a3a08b4653810303dd008616f85bf04ca2ae200ec5bf05be0eac00c807d0572001400b8265107e0504411816f049e02640ad801d081e1044209802117fe055c08080330d361a7c35187410c9a1bec5098a0110ea1b2457d88dd0b5e1302019c16f169e082c0ea821b1402204c66c88dc8043006415c8005002e0b7c2df816f00fa20fc1278099003a104c20b840f02b605042dc860300421a6c34f86a30e82193437d8a1314021b243e840218132007420b8b4f03aa166c079401d82b6050441180e901b6190c322864d0e82240437b8a31077211fc23c8a0105d21a5404a401785be16fc1328629000b00640b7824f002e09840ba801d15f60a1c12185af0fc61f7c3ab807d0fea0ae400c82df0b7e09941d5809900e200841428004803b05d415c8261002e0afc03e87f5028200640b7824f0132007403880a7042e061417180bb0d3e0494326807b0712036c207803b0b7a0154280853316e100763f187df0eae0a7420b87d706fa2fd43f880210b5a28c44a0801c8043050400f802116da187c31182e3172e112c00e86f30dfe1bd43a086211202171c06d8041077100760a0801f00422db44948381103a1d34310837901b5005e00c816f049e05d400e8afb023e050413082b900fa006416f85bf04ca0eac04c8017081e104c5ff815701f600cc34d869f121a19340b381a701b500ce0ad8b4f050a086c03a401d823e05d415c807d003205bc127809902b6005c20785b90be20074092817902ca00cc1158810803b103c2dc85f104e62d3c0ea81050379005e0a0801d01d2005c06d82e9034b1154322411f82ea0ae403e801902de1e2443b889b023e2bec47e814104ea2a9c0ad8017082608845a781ad034a036c33e8166823f01f40ba82b9028221dc3c48275154e226c00c816f049e02640ad8017082e104c3e9822113ee2d3c0ea8814802f056c0a080e90042036c5a786430c8a24343a08901023e005c1dc41bf820610ac0ee8a7b039207b20bac2df0b7e0994130807d0f5e1e6c3d582df0b7e0994370879080a725645bc4005881e014c2088413000901f616f85bf0756000c03e80f98b6215a203ec01900fa03e4137859b11d903e60a084150b4e05bc13082b905420a7c5cb828906de112c57d824f0132029c074815b01b6008432186450c9a2d3c3a0890112261bdc10d85c715da0ee423f84ef069a0d0203ec5b10b7e0b7c13281c300f903a60ad81ad00422d3a00cc5bf05be0eac12882b90b7e0b7c1d5801903f5033e3e58a77101900662df82df0756000c000817503e60a2457d829f054209840538141003a105400c86f504ea240457640198b7e) (ReplayFast.packedGroup 6 0x94407d800701960b7c14f82a104da0fc40b4848f024a029c1f880c5079a05fc52581628323243436c819084df011c001425181f6030c14d825084bf044c3f342518226209414f82a1100e1f1405b8bfd1445091e4128835004108b6023831c83ef01ac00640fb81f6025414d80fa8287147c2b940fb800e032c0a180fb02062e540fb831281f7040c41980fb041b09843fa40fb8206221c00388bb0b7e08144198143007e0ae406080fb118e078e0828559174903ee44388bb079a236406082b9007e0fc407d88df0436039c09781370fa602c4218810b03770afc1df40e781ce03620cec077170506465cc8a2a80ef0a8414f807683071efc3e4803f0209015602a880882ff2e243e3416997121efa0b1c163105d0596435810510d9058e5c487ce81f70fc407d4145808e008464541438b1e00844568107853e201c15083db0f89041615c80c1173903e62fe8a4313ae2902056c0c1121a050c541825280a3229400288cc806b16fc53580050b9d00c62108898800f001c0188831124e00d40038031106216c414b82990632204a01ac031137a001e0828031006a001c07c82df008e16fc1328051053206b43e980ad129904160188035000e0a6c07cc5bf05be163c13280f9166220ca03ac075165503ee2fe8a70800f00d4003804700420b7c2df8265053606b445640d1900e32a43e240078062001c412405187da0ff441a8264806b00c401a4041966e325c5ba403599261e52018c00700821eb412f88ab05be00c42df82df0b1e09940578035053e0a241508c708083098c3d0826300821ebc13087910e5601443d5806d8be216e421c8427174e0d22028c5bf19321d0a020c263053e0a843c9878f18561caa01ac94711c500c62df83e307e6262c018403385122102009c2890f71001e2c7802102ca238c0108001006600160028013124d0016002800712d62b62003c005000d004e5008013008e00142c58ad88027004c002802110620ab43e840139402001414c8007822620c2002ca01000a044c359400580a2044c00287d10b1e000421b80070d5e23a2003c0510226163c00080050fa210dc46b8533000e0ae42de850101e6085c009874d0e921a9432a82e30ab61574097804106f6221446783e5056624b2009c7d10a6615d422388cf00da24b2002c113000e0f1c0838005014204dc46b85330b1e000444b88750f0a014407d821f0422085c40980d10e9a1d143a48621120218f412180db017e02f43178035124a004c59483b8806b235c43a8785008200d40c1891e81a314cc2c7800108de0ae400280d10aea15f42d68105017e058a082cc09048503ee00280a1026e14cc2c7800108de0ae410682e3017e1a6c34e8741120203442ba857b0b5616b420183550dd1001e08986b30226001445c80c111ae0c54003810515f5001e08981070fe61a5c02881130b1e000400280c10572235c29981430c86090c3e884370b7a140438d86cd08de225c43a809901e6001c06b821701a22584016855d01f612e4020837b05de0cb444241438b1e24343a08b1f1455044e2c78020820f001406582df0346041c2cb827080332e2c00c41078b1e008408940518b1e08b2002c58f0009010e150878e800b00140b48021020e050c021825f00a2249c15d4051800a05a401089ef0285010e1918169000a010c08380510fae3154055861682872bec1418142820f00843d689b3004227bc3d6405183a60a1419b89d080870b7c3c787b304be09d2002c3410b7e0004010822d064605a419f834d029a10dc08384b90976131c002863f03c6203c406880104de0644021824700a225da002c437029a0b7c0e98297000a097c416882b103e09440c88043028a091c16d805182fe067402880810375041e010832302d227bc19f4005886e05343ec80ab020e0014127434d864627ea1a0c32302d2008419f89b313dd0cfe3e88143055b2a944dd4169899205a213acc330f6d05a60b4832300421eb43e88afb11d20a0c41880ab055905a61918001045a00842df84c902d1078e05b827482d30b7c3d687d102d22a9420d4169886e0534055810704f616f41278aa50d2605a447a4107815616f4085824f020e078c07584651a010cde3cb825f0fb50c8e2cd82990042050c089c0c50d7504463a0890d022604444d1825686432c7431a41438fe625bc3d6401f8286007a062c58b018902a657680a8863f163c52440078b4e001a186c58b161900de2c880368617162c38040498b220122184c04712a50bb64a489f085d310b460c41e9808e19b2011c02303d10b6e055897a858b0b7c65142c3862e30e206ec0dd06450afe1b18300857712ec56c42b388b2121213ac9730e2109be2ed8191101909463bb85bc845b08b4010883e848704dc05080d4823f047c419422d8b360592115cafb05420a7c079422185121e5a003c5ab0b5a15ec0034219824a210a0b2c0210a2104c608188d0809f0a7c40882a10f9e0a241b688448043008400081ad0262008414d8a44804304c4000804f00420862027c04f026200040b28218820b041415941658be6139459b8261105e209c15c816503f503ee07d87448433013c0bcc26110660a8414f87b70ff22a745c14131800204c40bc81ad1055059606089d302ca1edc10b820d826e02840c241fb84d626b2098c17918810066098801882f3))))) (q (q (q (ReplayFast.packedGroup 6 0x228c4ea82b90b1e086c5a7869b121a1d041fb40d18be21d3a042c007002e097c02785bf02c6290401088a1089a0ae413c821b042603dc0e1404f802e000c00380cb07f602142f98a25166204ac12f4017800e013c00b80cb0b7e232401088ad172a336c468404f802e001c065804f172a336c081404f8006005c1f48007019631441448afb05420a7c2df8a430042034200bc2df002e047c03a8017800e16fc0278a41002e231c3fa88bb0182113415c80558ab2094c12b81070afa041200bc5bf1482001c2d38289053e0a8457d8055057203041598016820f06a413c404f809e123c098404f800e032c001810b020e0fd4027408989c60bec044404f82ba169c0038289053e0a8457d821902fe0ae4060804f061a029a0aec15d11bd041e0af85bf14820084083417d8be22dfa095c113025505962df824682c716fc0f3415f8b7e22b4102802082bb1fd406288d8826b044c412410b84c2021200acb610001000e00a800311d902b615c80c100f7156451582ab16d101463e88187124101060be8920802b233c001c0070196000c13a8014806b0f840204015806a000c00a82b900f6001c028815f04121394056810b052e08b4060880b026a3382085c10b091e0592085c18905fa25ca056c15d0622209c417882902c6050405686f30215059616f887b116222dc45a8bc502820e0c25e853304b5058e5f5882882bf005402884e5000601ec2f98b4280a300d40018015057201ec00380510756057c2f882ed02c62414060822d026a1f220b1c7b7053a2fd43fc415f862207f40ae82c3092e136c459872f028211345bc80ad0de5057640f887b045a21f2028c00302be01ea001c01500f60b7c01a80510b1e00840018b3709ca2292028c03500a201ea09ac137013e0c22028c2df0b7e094201ac261002b005402880350226058c3f34035802a01440b1805100f600d41564053800a014c010403580a201ec104800700f601440ee82b9006a00fc09a88a91146086c2658b3b02820afa09ac0050042162c52b412b914e0314454406d904a011c001405180f6014400a8007019601b41f08aa9057501b6028806d00f503de5fa880680db17c42db850b0b722fd408982ed100e0a7466f4053808e162c09a4051800e0054065827500a100d643c80051105005615c807b000e005401a87e90b1a00843f3806d00a617c44d48439084e1112029c5bf00a501b62c6802116621f9a029c48f183900d610481dd03c608240ee848f03ea22dc1e688d4802b0ae403d800700da2bec00a80350506207a01ac035002a154c02940038b7e000c4124053850a0a0c0ae4035802a01b4124803518aa0a0c16d4035850620ba00ac01510f60724582887c802b00d42d78249002a17c402987e90fd616340a0844d172e103c4d28ae480a7014c2f8894880a716bc66b82870305005612480150fd21fc43f5844d0ee205040294015849200d401f8c25002a24840b780f7120e06e40a0865f1162243411e8a2a81ef086c61e8b05116d005601f85af0cae0c7448382e301ce1a6c34f86a30e82193433186fb0256036c0db801502ca0c6455d80c1070e18b445887c701ee11fa18ec21b050e1f3a18cc7f1116e1f3c01f80c1026e28fc491424982be00d207cc7c7079a1f3201ac0cb049203e4200803483cf0ccc01088a2806b16fc01a8aa911b600844508b05114500d601a81c300421f9c45081e7114509262df8a0d004221e20e1c035004222a207cc5bf049203e40e14249806a070e0108287137d01b60e1806d049217c418c85f10b6e16e428582990e750c665a985b70b72142c21387628493070c036815f10fe0924161c8b7105e08b446142498fda0b0c16d8249028222fa124c03f04360b8c124869e85b7209c41481e7889a050435e410b904e2f74414406d838601b40e18b3102161f840f1c87b110621f410d81bb889a09e2085c1c3021625245a985b70b72109c0f38513018d042e0e18b310b7e29040f187eb187a22c401f80c101ce04bc32b843d0162042c2d081ba83c70b6c3f888b7007e03040f142db82820b0c16d87e9018211342ac8b690c322de216dc141007e086c59d82bf959a241a0fac5bf183a07d4062814119de1af2128c835004209420e1c0cb0b7e290401087e7114221e41e680c1007e229c0e1840111462aa40a0844d0d7a22a20e1c7e70be6088c0e187c5115204dc10d80e685770c4c5ca42ad855a011c2c58980855b00842df82df104a000c2f98979197509d61f08b7515a20c4a128c825035a000a0afc5f307e20d7a087c3dd01f7048c206407b8b86001c07d810f00f6057c06585bf04a2231c45d82b9045a0676130883282bf043c07d87f5033a057a128c8c9004209d4456419d891e16fc2a48021115a058e1f0858882bf001c087815f01f5051e45d83cd110d01ee087814700f60984162407b84c201ea0a3c10f01f6001c3fa81631496237c062814682c71fd40afc88702be22ea03dc07b1065043e07d800704a2058c08780cb04ea068c156829b033a16fc52085a7104e0ae406082b3889a2d9a156c29b04c220a2087c16304a203ec00380cb021e09d663b8b94821f123c06582b9063e07d42d38cdd089a043c3a6874b0d0e1ae45b441f590fa22c41e688c082c70a6c0b14191897a12fc3f0416382c62e0c13081f482d303040c841638186) (q (ReplayFast.packedGroup 6 0xeac06588870802031414380a1053a2bec0458815139a062c49540c58fea00fc3c587d3003a074440a80c5042623642628195036e199c325890901b501f602a816105420a7c1448afb019e0a2457d829f054208ac2f38671082a01f43a78cdd01820434092cb5514e901f6150829f051201f414f82a1024a1f243df87b515fa034a092c29f195a30ec14f80d3021b02641278a2315e1034e20a8141001e056c50986430c8a193448689010dee28cc1dc83b505e62d7a02ac16100aa034c471405585be0a8414f828915f6033c1158a071496043466e807d00aa04941e68c3a82c309842e1415f879a207a0aec135116d054600288b1118e287409a405780ae2fba0a2c6451202028420e41358142030412181350c89050e2f4845d13be2cbc647413592022d2a025c04b08ba2bfc1a484230b7104c60058bb6825700ac107410f88c2043a08fcacf13e6142c466411789f20d2206ec5e313a609843e580958f66281c04a848f0f7e083c07c405584c21ecc06e820f00a9044e23185d8821b17a406e8ba109d2150c53389a716fa08d40cf89cd0b320b62083c0c1145623bc1298bb308ed024e26c83e901260c3c1ec80bb0246094c13e818f0ba212da00cc21b001e00fc2658b8f15ba035c0c980188207083c04a88d08203098406983ab007a22ec60382910fe9034e3fa80cb022e03740858ba10202221a02ac1a3019603740858ba100a903162f38a7109ae150c1e88b9a812b281c63b403d807a17a406983e708ba083c16b82d50baa00ac2598150801f0014007878d055e0ac449c884a805b00b427a400f812a0abc079800e812b025402382bc801f003c04a82af05be141a04ac0950b0e03141588afa818b0abc08180f30189025e2ef8bc7012d04164bc882a81ef157c545847c812b0254157810301ee03ce2ef80f281ef267c41840958562040c157800f012a03dc4cf83ab05be032c57d81610bbe1f4414e881313d209c207bc2b101ed00d601a824e81ef2bec157810301ee177c4cf82af018902562f189df13a602543e382871079040e0078a5081ff177c61085b709ee1d8a079c5d70b722a6c5a980f30b6d03de2eb85b916a616dc21580f389ee0d22072c4fd04061532062c27b02da25f2025c51b009502ce1d383b2815b1f4c21a88c6812f177c61085b715221d8a04ac8bb0bc62d4c2db85b904f613ec0de408b8bce175c2a085430a5a1764230808b04c2050404a8c21069102563a78887185a23643fa8a13032a131449a86428117231c2f085d90bae2d4c2308c7a810b0e4c119814280db0f1c3b984891071016e086808a801f003c02cc5b100e9015e3678a74801f030c00782af067a0cec19a805b00b2015c14f8ae9005e1bba02ac0f90f7d014e13e85d9009f102c4aa400f853e0abc002875f009e0abc150800e809f267c157827d056e0ad413d806d038a072c0178c0f00aa0a7c15082e1009e288c388404f80a6013c20a809906ea2a94373800d00be1bf41a58085012a2cf43904095819e026416f818b0a4a03fc11c85650bce1d3c549870505de06945dc4085813210542ee85d7088e179c5c8897f0dfe1bd4310890112262af44e4850280db0abc13d829f02da25da02ac29f055e001402a875e801f0a7c00787b480ab0abc02a806d005e1cbc15782e100aa01b414f82a10b0e0abc13d81cb005e165406083a500a603cc2f48ab30bae111c3988b390dc602643108a2301b2126c01f84b1001a2e343b5406d8b2a0a7c002859b00d9015614f82a1000a267c02a406d901628dc03640558ebe015401780f30e4200bc01e872e80db175c13d816d149901ae072809680ab202c4048a3713b9014e053804f84c203ca01ec5e913b900c657181e505890076249872d0512259200bc2df019609c200ac4990691001e16f87af003a2f62002ca010005000600185830b7e0b7c13280010f41000e0028017000e0054635800705be000c00b8005002a00c42df8cc0807716e45f88c58802b001c4674005800e22ac00288dd002e00ec00a4035830e09c2018c3ef092200c4475402197ce2bea00bc00711c61444003c003000e032c2df801700420fa4130804f00d600d45ca830f00a62fa4059803c80a7000c010801707d201ac2d88be104c220ac141829915f607dc3e5404f802e008400183e904c213ac16f804f00a62cdc036404f802e098416f814502690086010806b166216c400b82610b7e290400382b9009e01ec4828055104d01ee060807a809f16c441488910506013a035c06b05360252035c179002d0156390806b124d013e38a8afa804316fc5208021000e228415c80c1009e01540b1807b889a01ea02ac003002e13ac4d5404f82be005c14d826102c9005e001808507ea015400b85890fd9005e0018055010a0fd45f0890b000e013c00b80850006015406880cb172a0c3c056830505722334614821b169e1a6c18588ca815b03dc4614055800602141fa804f002e001c2df8a41015a031455482b90206015445b848f0209015622680c100a9041610d81bb1165040e003804f015a296c06240ad8b7e29043f587e9089a02b2062c085002e000c0be80070196000c0428315011216fc520804f117e0ae406288b711aa03042ac8196818b0314465408987ea022207bc0c5118102160278003002e021406883e9000e097c2d881130256) (ReplayFast.packedGroup 6 0x27c5f7403989be00e44a540a78a26184a051c0a3156902861c781fe8137131407440998b021a1c12c4087810e018c1cc8bba812f09bc432409589be2a4a049c14500750246615896680fb01f442b408b882a163c2d3844d074a01ec36e873105920b1c09f86db0c5e240451980a3064101f624783cd10b901de4568209114901d61cc857080af0f344504055889a0f3a028c9210f1d012e51381c5059500ee0508bee806b000c457800f0f6100c61f08310805b0e4c28b85728043003c0168021006200d43f385df184216dc2dc8513084e1f9201ac02d004200c401a85df19e900d600785df0af21f14130871c806300c43fa80c300621fd40168b450ce900c601882df0e2600c416f8a3d005a3254018401d88c203ec00e4031804206740108b83004200b413081f0804300b40108831124e2a944d84021805a0b7c0658021013200d2010c02d0b86008401d85e3118a05042f088dd10ea225c3c281d3006222e42ca80c101aa061432186490416084410f890d0db205a432a8b691456094c47784490afa08f411f862f00ba2bec335865d0382066c4be84a3094a257c2808114806300b400788ab0b86032c0258afb050e00c2025c78713fe012c02a81230812014202ac97d14f61264048403180621fca028c01d021e0f7c189404b926e0a0201dc02d0b86003c01d88aa80430abc158802080630144455402d805a00c44db87b280830f8453882ba807b0fd450a4031806200b41308cb6807331e428a8c6d16260eea018c02d06e2204a016c00f005a00c42ef80391292201a01cc00f005a00c42ef8039052e252441240398b7210f413087e68063003c3f988ab10260a5c0208830805b1adc571802d04c21f5a016c29f0419003e007800502f5006608f85b680272b2c1508012802f10d421286fc801f267c00780390032005c2ef8afb15560a1c01e400f80620b7c065826d0072006400b85df0b6e14042dc840f184200c42d8800f0756032c07982d500aa012c02b865708820d1c20384090baa0a04296816d039e2fd40ef86a7049e136425a809900ea01dc0ae807d043630bc171837b0d3a1a7c480864d077200b406d407d826a1fa203bc03900621ecc3e787c70436031203ac1510f91015e2ef85b70b7230840858a0703e5012e2ef81ab00961d3c220840717a9015600c801701e600e42ef85b70b72308401883ab05be032c02a80570882100420389c70baa12742b184b109d9015e06582df075600640188017007203cc02a85df02ea037409a88b280ab0b542ef85b70b7230841e3804b02ae11041a3840708120a04098816d139a073c5fa81e103b60e7460b404b8bbe012c26681428073006400b85df0b7210ac2db8c21022d005e00b8031803225b42ef803105320a5c01c87b5007b25e43e540398bbe30842dc842b052e16dc64d8bf90a1e2032018c01912da00c42ef82610f6e0a7408287f8806300644b685df0b72088c21580310c4a098404b80ff17a100c600c896d0bbe16e421585b71842326c00c896d04c2177c2dc842b04462a1441480ff103e1fe441781410706085c5ae401f8bc2261200cc0190062006403a401d88c20f5a00cc01f11c6007446f878910ee226c007803915f608f413087f5043600f445d8c65018228ac3418685121a186c325869b0032221c6038b4f118d006601f801901b100f646f87f50436003c1d58103118e05041bf8b33110e23641f484d913420c3c05d845701cd00e646f88771136003c0658101118e050413087f504360dfc5a788870d361a7c48686d91222193433182410072041c46c8093117500e610d8195097e2ccc0cb81b7047e00e429a401f85122bec00e8055007a015c150800f00ee1f243e787bd0f82007c3e3407780ee003c05b807d02821054045821b169e1a6c34e869f0d46243436c89010c9a1bec5768241076a041c390408b86da01da03ecb6f00ef0a7c00789e3101220443ff8803003f050420a80c10436007c36e8125169e113c04d808a80af0a2457d80770a2100f602a801d05122bec2888261053e0a84053803d0542003c06580570f921f3c3de87c10cae105410d801f169e1a6c34f890d1222193404982410a8e1f3456f84bf032e08fc29a4057807a015c1f4800f016e2dbc0a0841500fa0db410d801f169e1a6c34e869f0d462434480864d0df609044e583b516be0dec1d882ef0b3e1a64194407d816e1bac3884057853e003c06589e310221ffc4018141082a086c00f8b4f0d361a7434f890d122224043268663012609044078b5f0b2612fc0cb8a33158214d202ac01d05122bec288803d053e0a8450380ce807b00f402a82a100ee015c06987c880af0a7c02b80b700fa1c12045c0a30d361824624407d853e015c05b800f16de01f41bf8ab080ab0984144829f0542015404a80ce80ab029c02a80b7176a1c141e68219091e033a02ac0550e2e086201ec29f05420eac01e807700ae0bac04580d3801e1f3c1bf87be811702dc03e8a230e0a003c1bf88cc80fb0264069870480af003c4f1881106fe200200ec01d00ae00c6669803080af007403a4055901220041e687d6803b01540b0807d11c61fd446388d10bce022c3a788bb003a028420b8056803b22ec3c587d3003a074440a8213018a02640cc40c58182050400781848117238c2f3894b09be231c0a0878b02c2))) (q (ReplayFast.packedGroup 6 0x267c3c382670eb205d43be402380f2008c1ad8365133e1e1c00580a112ce000c38785e9091a047c0828728823f008c1b083650779041603c800b133e1e1c007875104c6053409a876081430284032834300f2008c1ad8365133e1e1c300800b04d21cac24180f70ed6047c5f0846c81ef01e4011835b06c2267c3c3802b004a0fec195407980460d6c1b0899f0f0e00ac01280790ed6054419640d98016259c073821b007e042c06c409b891e246c1e680a080f3008c082877d00161cbc1c180f70046267c3c385210a4a1e2c3ae82a50ec209843ac848f0216085403c891b0e4a0654334809a81ef1d440a180f6820b1e0c28b877c81ef267c3a8878704c6056a079c96701ce1d444cf826b0f0d039e005899f0006008438740b9933e1e1c02f802b004a002c4c883f502c902860ab87588047008c3ac899f0f0e002c0ab896700061c3c13580210e55008e4cf87870016008c4b380030e1e028405c875104c6057205cc99f0f0e019c032805f00560094007896905ee0fd4195835907790286005802312ce02843c1821b03461dac26580b9019600fc07980e704d903ce02f806700ca003c4b4899f0f0e002c1f883e10e5e03643ba40e7933e1e1c02f806700ca002c01189670172003c4b4876b007e02843c184cb00061c3c10d802b004e0f643ba83cd01821dfc06c87790bd22d0c07980e7025e04dc09182e881e7267c001800b0e1e0abc25885d681b303044cf800300161c3c1c1814101b2039c324864d055e195437b80f68173267c3c3875104c6028401181050016267c011896700061c3c1a2878700ca017c012802701e6177c2da843f027e10e40ac80b881e7002c01180f312cd04164cf834506861e1c03383ed07fa1df4247854d02c2002c4cf878712ce000c387810501f505864cf82630f0d056e0058967133e000c0ae870e8047056c4cf8787004617ac05083450686019c0b0876b0efa123c50386eb0a9a2f4a0b0c1610ef90176167805c82c305843ba8175879a2a220b0c161133e1e1c01185eb01420d14033802b0016083c1f0872f0e52123c48d854d02d2259411e8175159228220bac19501421e0c1a2806700161a0c342861b0c96026c510820b042a1c7c5f2897682d30b3c2eb4161933e1e1c01185eb0056009c3be895d12360f344cb411f933e1e1c2f5812b0eea0f343bf895d0ef9008e1a1899f0f0e008c08f877f09aa1df208fc11f02b7050c3a8415189c61df208fc99f0f0e019401580270efa138c3b583cd0eea0544014c3cd023d008e0508067068a153c1a1802b0052002c01384b71236008c3b581430e560f343ba83d9133e1e1c1e6877500ca00ac013815187ce11a20a1c99f04d21e1a011c77d00ce02841a2854f005600a425b891b032a1e343c185330286163c4cf8787004a002c17c832d065e0e341f483ff09521cbc3ba872b0e121c1c38186210d0e1ae43a38022828700ac01484b9097e12dc3bf40a18142050c3ac810b02c21daa0a1c99f0016055c0ad896700061e32085c4c5021902862a9899f0f0e019c032805f0016050c3c68003177e05444b4810b01421dac4cf878d00061d9c3c38269133e1e34001876702ae1d640b1891a82a304342a9899f0f0e002c0a1878d00062efc3b3834500ce12842a881510ec205a405282690ea105a60ab8759032a267c3c3816908e61df20a8c99f0f0e050c0a840a1868a139c05041518f1a000c12e87668287267c3c3815104d2002c0a1815102c21dac0ad87590056267c3c38ba1123606542f3805f0e560f343ba8b730e521df412e8761047602940b4832702de29e409241698476082c118875d02e619920b0c02b133e1e1c01284e7071e0cb417c877c82a3267c3c385e70016259c0b0876b16fe0e3c0a881658e520ffc007872a82c3002c4b3802b133e1e1c0ad8ba112361d640a185e70686019c032805f0efa252c0b0899f0f0e019413183ed0ec21dd4233823b060e2acc253899a82c7267c3c3802b00161cac5ca83cd0ee9058639583cd001e1dd45b9896882bb267c3c38c2101f5056e4cf87870016068c0ab8967004209ac3a84157933e099c3c34151933e1e1c015802509ce0cc20a2c00b12ce267c3c383cd0ea2098c3b081ad01f5050e4cf8787028604ac3ba899f0f0e002c1f883fd07f61ca4395876b001e1d9c0a2891b079a099c3ac4145933e1e1c01582671741050e2f3894b0ef904ae4cf812b0f0d04fe21184330df9043e213810e826b0a6438f4131885210ec37e4125807e265202ac5d90ace1772011c3170182113403d805507960b1c164857f0af6096458a84a50a5a1dfc0118a67176613743ac412397fa1c7a08fcbe10ee9045e4b98976822b148c4bb410f88721bf2086c77f0217123c3be4109844e3002083c2070aa104162ef8bd2820717d42ef826480ff25c403f40fd944e012c0e280fd03d5036e21e8515175d03562f085b480f314145564073884e01e202ec5eb0bb1016e025810880230304052823b008e1b3436b890d0db219ec3108c3504b2298412580d701aa016c0fc8b21002201cc492805d060e197406d41018bfe135c2a18c0a81ff0fb41ec40378d0618f401b40fb8ece03ce3b0829b0f1503a60748a87051903a641982950f6d00561de82f7002903762fa894881b7069c23d40d382e606ca04cc195013103163468b488187) (q (ReplayFast.packedGroup 6 0x2bd2085c3f115e9040e2f48af481ff17ec57a402b80560b4403d40018bc217dc00040fd87f62bd207dc023111d025e2f38b7e8063057401885a4800300044ce800311ca025c14d829705060a6462e8bc281e726a4075c439084e2d0204bc001133a000c0238265006a0a643ea8949108d0006075800110c6025c079843d084e1eec61982a30ffa1cd407840f38002165c075853c8003000464e80010b2e09141378a3d196e0a5c14c8c33194e109c62d80f080030a5c075821d0002003c2cb8a01115e10f414b8ca7102d0006075804704ca165c3d787b100020a643c7843d0ea503ae14d80eb0b620ce2075c5b11479039e168800a80a717b4168805300f600aa033c03f140a2c0202dc06700de0764075805a81c7068c01040d982d60032069c05f0226006a064c0c90252047417340b980be1762050c21501a5027e0da81d5036d01fe0e380b701e1002e005807e8137002c07e405b8016016a025c00b0095022e00581d08113002c0bc407b8016289a037c00b13c1019e005822480cb002c4e6405f801625c2015c00b0e6500a6005891c804f002c1144025801615da011c00b1215006e005806e802f027c59a400d801a002e0058157002d002e00b81a3001603ca00bc00b133e00a40018967002e006c0c280230e0a0fd402f802b004a009c2ff899109c61c42014c01b030a002c0118705005600a404487108053002c38780230e0a005c0c2826912ce009c2f3859f0171009e00581850036008c38283f50255008e005801b0e1a0614011802b062e022c033897f00ca1cb4013870f00720564180816304d20fe41318967170a32e2013c00b030a267c0018967004e09a439540278016006c01380290e410196005801b004e1c840c2870d002e1cbc011899f00ca01ec2df800308d6259c04d872b079a2c140918afb04ba1bf44bd82a70e3e04c4499409b8016267c001814312cd01ee2d8800b00ce25fc00d80270e421c340c2802b0e1e05641e6872b04d203fa033c01b0016009c390818500f61cb4033896704d21cac04d871080f7022c005801b004e1c842ca8185002e1cbc03280a112ce0364134872b00f62c141578afb0b6e279c4a4810f140613ec13f40d9801602844b3801b004e1c8438681850e1e09a439583cd0246043c2f240a18016005c39783830116006c386810b133e000c10d80a10e1e2d742968b5b04b61c8c55986fb1751022e005801b004e1c842ca80170e5e0614071808b0e5a17d408180d90e55038e0c2899f001625fc5df85e700061c3a045c01b0016009c3908185002e1cbc03389670bd6022c3874027830a00ac01383e107b1019e033801a8143002c00b872f030a0094013812f0276050438f872b07f2038a033c2df0b62002c00b872f030a00ac07d82630e562e5406c87208037002c0c2899f00ce019402f89690142039c382801b12ce000c007870f0e56177c0c280ff84c603ea00dc1850056002c01382df0bd62efc387801b0e56043407f8720821b002c00b872f01170aa4086401b801606142f5870f0bea1cb42d380170e5e10542c782df177e0e0c01587690eda006c013808b021a1c84299899312b5039e02f806700ca25a400580170e5e06143b4876d003604544b385eb0bea17fc387872d01ce0fa41ff872101161caa073c023002e017c1d18185005600940738990822b017c033806512d2005c0c28023133e00ac012800b0006003c387872b0bce0ffc05c83a301cf138c18140a180160284395818504c625ec13489670e220a5c4bb897901f5028600587110016061402f806700ca25a4007896704ba25ec05087210e1a00ac0138b0101ce168c1ec40e780161c840c286eb0e0a00fc01182ff00be019c0328969014a0454073872c822b002c0c286eb0e0a017c033806512d2005c3978415022e05bc0b9811512ed045e502884d0cc1045602f806700ca25a400580170e5e105401181850dd60bfc382802b004e127c04a84910a0205fc4bf86fd07ba0e0c10084470e72169c38740e780161c840c286eb0e0a005c397801b120625fc38c816f02e6045424f40a18016017c033806512d2003c4b380170e5e1c340c2876d00360e9412e897b0476029438880110df228cc60d824b0e5a103c0b9811680531c340ba8710802f0614005801707fa1cac1f883fb0e0a0f9c0508720802f06140058017034600a44b380e704d61caa014c157002f002c0c2801704d21cac386813f0e0a05140148b00828b002c388413f80161c440058185004a005c134872b0c02019c032805f00561db400d86eb0112138c3908969065e09741d282ef12f600443604017801606144cf896700061c3c2f4870d002e1c14095ca150e21005e005896702a20c5c011805f06e6267c001870f02561c840c285e9028a048c37e845b0906005c09f8cb282a3002c4cf896700061c3c0958721030a05140a84185933e1e1a083c4a1020d060e25087a8810f128404340e589420392080c101123505fe25086a681f3128407c417d94e2246a0bcc9ff123505962508c2882c32e6c48d415d96ae246a0adcbad123505665d0891a82a326d448d414d8356246a09bc4a10a9904d62a1891a8247125448d411f89420c52082c4a10aa103de250831280f3135c48d402381ee1dac03c899f0f0e002c01183fd07e20f9c39587750143002c394800f0ece) (ReplayFast.packedGroup 6 0x46e48a898e822b07b44c7410f8a4e263a079c1ef131d039628f898e81c306044c740df92be263a066c207026d032e4bc898e80df01bc17340a78b6e16e40b580a6817b09f413d80e513da03cc2ee40b98a4e17e411881b117f502ce4c2898e810f021c1a440018002263a054c519131d028e00b88a88117022c4c7409191a6000c42d406b821e051405c40678122263a02dc00f0f4d012e007814a80130f8445683ed0f5e003c43185a310ee1e2413983e904ba263446880a500b604bc50986430c8a23dc4cc8173131e01443e9800900d6012a02dc3e1115a0fb43d7800f10c6168c12e898d014a23441f4805b02e6266433b861b00cd016e4c687af11a222b4007886310ee1e24139898f00a21f4c051840f00b62a840aa82e68147263c11d80a5008e00fc007886310ee1e2404e80090ce619e433b890d0c96187430d8af30d22028c0cb8199055e246417388df0416132c0db4009814a003c0048998813b029404e80bd16210146052804703462d9420b86430c8a244447b8901109a02cc1dc80a902de0bbc1788179093e2c0442981910a5e23ca026c2130b2e000c3d881a3075600c45b984c5032a1e8c183804d0cbe06cc14e816f00a102b600681c70eaa063c1b2836703d9024604880ad15f606a414480cc804300843c84091815a024457d40ad801a071c3aa807e812309744318091179d027e14482870edd026613187988127024c09880ac8127227409487c2811f0654262803f0b1e0b041b581ab0d0605bc30d8a93013e263a026c593165900a62f385a3011e206c049882701321e540fd813307fe0fe461180e101be04543ec881f104a058420a83a5098a164c0ca8307036a0a241778afb105606e432f86f301960c6c23f83c90276111c3db85d9053e0b5c032898f0052013428c8276819706542628a05036e05bc1098095812a263a04cc08f0196046c136409387c20fb4412800f0f29023e4158b0104ce1f6413487950bce04b404983e110561bac40f85a30132023c28b82fe811f0bbc40f803f01ce164c2628237011e15cc296837b064a1b5435840998922026457d82cf05a217640058461046e00b43b14099898a08f404c849f02de069408840998a322f32049c2690f2a099c3ec85e7104e024c1fa815f0061024e1348795104e03042ca82670fb2054441585e7025a20941d280930f6e00ac40c85a9047a026458041598462263a096c12d106505460d180fd021a067440f8827079a0402099c8330bbe04b6481882a8237165c13380e310350216042898e8173046c05c41278a8204b457f4119933e03764b6811901ba267208cc855023222a42fc89f0823304644528855160217d44b588aa823316e4215843f11162f8c45240bf82660b2405f40f3824e061a031c06302fe05d40a88158817f02fc0798451023104b62eb812d030d070606081a6830b06140cb41bf802213fa0dec195034d00c603c803102c106ee0088a748373165459641b5898a0c1c0ca8595074a2e041d8415982b2006a0d6c28f0f5d014602887a0800300044c241a998560032075c52301d5069e0238a3a8337234c28a8cbf0b7903ae07585bc82cf042c1e0415782ae298a0a1c143021a0f4a0a9c4df033d052e0cd88a48293052416682e6820b04dc2ea40ed86860d1c294408782d616e203bc4df1255018e0a581530035015e00b85851155005e13387e715b606540d4823b04d21e8402385ff00ae06b403183e91142030412c86850c96005c3e28077100e0a9417688ac80ef069c45781a9008e099c3f38adb00ae06b403183e91142113411d819504d21e8406082590d021d1c2ff85a300ee14b4118856b0a32229203bc5c500ed018e0d685a300ae2b6c13387e70352069c2ff8879010e05bc0b98807114a08c42488a930a322d8c2b58357020a018c0c4408780ae2b6c0d482670fce09a43d081a7115e17fc08881670cce0abc160864b10762d943e282ed115a0a94403823101d9015e56d82670fce09a43d08057035901160ab8331010e011202bc0fd021a015a0d6c5ff129622920cfc10d0b4903b648c809b009603b40cf416782ce2a020d5c195047a04444ab8254834f069c0d4c25d1049069e0d38bf5100e014c145883a834f22b442482a700561f120d2cb190cbd015e02b8878833f147c286888a833b03f408683108337124c39440fb82161692008c0fb0021066607d8608832f03ec56f419381f60bd20c2c0fb158505e607d86be82cf255c088416382ce0964551879682ab01340124125933a02ac092800f0e5606040aa87af037e26ba0aac00f01561cac05b8220824b1e4c00787fc823705640a9818481df058c0bf800d0782049420680af0162046c077815500360734547413f828204fc0bc412582fe02340bc4117822e16e2088c4c5024903ce2c78110807300e40794053859e014a01cc5f1007103a613980e8800317e4000418f88de110a0c5c46f08010626237839e830f11bc233418589162bd20bfc48715e905e62418af482eb123457a415382a62bd20a5c14b15e905ae2118af482c7108457a415d89022bd20acc39715e9055e1ca8af482a3117c57a414588b62bd20a1c45d15e905061c88af4827f10b457a413188662bd2095c43115e904a621b8af4823b17f457a4117885e2bd208ac3fd15e9044e3008af4821f17bc57a410d87ce)))) (q (q (ReplayFast.packedGroup 6 0xa8c2dc816b0125011608e810b02f900e600b80070b2e0a944c6825d012100d608e800b000e165c2748267133a03ec01a4017823a002c26f819f005e26741338b01023e00ac01c825d002e00c201cc11d120500c603387f4805f047400580070b2e00d4085894a805704740058007005500b60058974805703f40224029854e1eca013c3010686050409f8b3f02e900665e3801880430a2c0a8401f908e008200dc29d0019002e011800a801f0a3c149801e801709a400385970121001e005898d04c6001a005c02300162674013800b133a234414b8000800f002c4ce801b000e003c013c29b00430a7c00fc00d1319001e00d800b133a007c3d78007053607ea003c01f00361ebc005899d0f220164005899d003e001c3ce85e7009a003200fc5e716e6006c003800b133a165c07180310042019c00f829f0019007e005899d0036001c2cb80e300420164033401b8036179c4f285b7184201ca00dc00b0026179c4814017854a2632007c7af001e22b2003c097170e0ffc00580130bce2e1c1ff8097001626740a5800f1206001a005c25d131a002c0ac805318bd002e00d800b122e025c00b825d131a0b4401582690016006c2a982670eae1e4403e87e9002206fc65880710fe9002e005825d131a025c00b8269003e04d42f38027055e017c63f802f1502240c33f87af11ee00a2015c4e70bce03f4031806b02ad009e2f382d104ba00bc48182e700f603a40298afa8017007c09a80f70a820b4400d85e704d209743ce898d032a009c5ca800b005e005c26f80290ce624340d380bb18c600b41a44029814a26640b7817300ed009e00f81350036065412e898d04d21e7401482d10bce16fc43d80270d0a192c061802f00ca252c015807b03162bec01c888718fe0a2c09b40298036007c09a852d0bce164c0ca802f129609740a982690052042c43d879d0476005c01380c1014a1a0c0f48b490c7a06bc479402784d209743ce81c11319007e2f385d700be0b4c013801f09ce01d200fc5e702d2175c169802715f6006c00f84df041215ac44382930151007e2f3801e809722cc1e687a6803f007c2eb401b80f2179c027802f09be012c28b824d0ae615141c9805f0036176409082e6809702042a083490a8a0c5c027802f1602012c26f82690bce034c030805d0ae6023403f805515360354041806e80ff2c0407b82690bce082403f80c918c50176025804f005e2c0413485150152020c02e8c5e81070c5c23082a500cd020618b804f005e2c0402584df0bce09a42b585150a1217542eb834908c201fe63f80668097099c027802f0412012c3fa404f84ce09a418b82e5004e056403f80230fda29a4027407f8bce040409a81a1062101f62f3874f0fc100be017807984ba2632017c2670fda007c13487a70bce00bc468815b02a229a40ca804f10fe025c3a78017116603040f4404f809e08ec3d38a79022100be13482670fda00bc03f80170f4e179c00f8a9700fa0d2403c84e7071e15cc15280e480f3099c3f685e7003e2a5c13487a7005e01fc00b807d069201e40ca823b00d2011c43f80f7079a00fc06288b280ff1e9c2f38b7f02fa21fc5b9813c805f099c3f682690f4e179c0178b7f07c2313c018402f8bce007c54b82690f4e005c03e834900fe0a942d180e504ce179c084857302820d74073802e80f3179c09a8079049901fe00b85e7003e2a5c13487a70b4601f41a482a5010901f62ec877b028a11840df88b280b7099c3f6401f859e2bec12e898d051e2344145801e809f068c2f380690f4e2dcc4598031079a2dfc43f404b854e0a3c3d9802b15f500be0ac824500960b3c017818d01e5012e0ac811b068e049a021c8bb0b4e22f200aca9f0d9a2bb2006c25d001a052c00a812504c602d200ec3050e0e12b2009c05b114900360bc80130b2e000c00e88e7001a04ec666401d8026165c00182df01d60242009c013002b04b40064013803a098c04483ab008602c400680e10932012c0098015015a027c57d4013803a165c006804b04c60984010816d093202c404480430026025c03282a100cd004e00980bd05020b540278104809716dc02589e480cf051c3d740658f7e03e43c7401d8112177c033807d015e0034032801587c22e5407b801d0029019604480430bbe019c03e800d02da124c07080b10bce004c05e80f100ca03b406f8081022901f62d083c0809704a4063404384ba044c08182630086045c4ba804b014d010e03e80830086052c0b387d3199e044c08180430296042c04c807e8107044c08180430296042c04c808315f601fe03f800c813305140774083851201f6021814b0112097413087dd0132042c089810310b628540a1807d109d010e12e80830085050e08681130206285407b81428107003c4ce40438106098c3d7826304ba1e6412781250085020e131808280b7016c42d41138b2e05e4001811304c600d40b387d50542045c473417984ba2672089c5970226008c0484167825602c40b3406f80de263a053c0a7131d02e605c898e815b02b44c7416196ee263a03bc077131d03ae075898e80ff01fc4c7415f9312263a0aacbf1131d0426084898e8137026c4c7401f803e263a0a8cbf5131d02de05b898e827730ac4c7402f805e263a09bc919131d04ce117898e825f2fec4c7412d9372263a094c513131d) (q (ReplayFast.packedGroup 5 0xa940088b4d11a100660ac80b70292026c0378025031a04ca00ac16f02e604cc0ac802501360b9a008c5530146005c013825d131a0294015823b008e140400a801900da0e9400886f9130e306c12582ef081e05bc0b989e7012a234200cc501002a00242ff80190a2a00d637688ba8033140400a88d10bfe146c2858c9e8013154c051825d131a009c052800f0016005c01585ff062e00d40b989990cee186c088817d03160064004403584ba2634000802111a100562a980a3002e009c12e898d014a003c003802b0476011c20a82a50eca008401a85a7007e311400a8913013a1dec0b881770cfe19143038691030900d600b855301461054013825d131a02940078007005608ec02387650042169c62280150b66244c0b881770e6e1cfc39e867f0c8a1dec05f86d10d22065c1638192804f09744c6800b004e1ebc15280210f4d00be0ac809b0ad629bc09b402182b2003c2ff800709be00ba007c00b04ba263457d8021001e06b4013c5ff10b1003e57d8021000e003c013819b11cd009e12e898d15f60a2c0ac800f000e17fc00b802b0aa6028c11d8021004e0b042798035191a234426f86eb015215cc443818916020d5c04740358bfe05545e380b90691008612e898d004203a2018c25d131a00c401a82a710ed00d612e898d054e154c0518017001609744c68031006a1e2401c88bb002232c201cc5530146002c00b825d131a00c401a80f503ae1e2401585ff11a21bac44382a300a100d615387ae806309744c685ff054602ca015c2670bfe016c01589030fe900ae12e898d054e00aa017c0a90ad6026c5808491020e04da015c25d131a0a94015402d87c2252a015c2670f6600a612e898d011630fa013c237029e0b741734017823a005c27380fd0b49005e00b802b023a009c26f8b0102b202a42b58573000e12444a5810702ba04da013c027021a0474005817d01ee2dd2013c0350fda001c0168017001a26340158553004e028c02380a5116601b446983a510fe08ec0608011007e29d406b840f0c4204bc46885a70b01009e005802b006a011400b815f023a0104018800d131a042c003802f004e04ac0144027804e0ef2017c00b005600d4022801702be04740208031001a263400782a715f6022c032402b800e165c4ce8003005e234a00bc0070b2e005c0488039002e00d4026804b09ce00ac08f80d111a1012e00b887f00a6012c0268035002e09744c68a69005a044433088f7116609744c6823b01ee00b40058b9500ae02941254053806a005c3f6404b806a005c3f6804d002e21fc1e3800b0095013e3fb83cd1111013601c825d131a005c08e812311a2) (ReplayFast.packedGroup 4 0x1a004c0b713f5001e151811913f5000e09881608003001c2cb8001133a000c00487d500160a644c6400b800e165c000899d0006002400d87d4801300044ce80070b2e000c0cd85970006007c473400180120004014825d131a0a94004c0010b2e00241d582df01ba23442ff8009005a002c01e800101b6137c12e898d047600ac023800700221ec43d1879d0f5e169c5808195006e01240078162802317fc004802d04ce00f40038011117a013c58040118bfe0024016803d0002036c26f802b04ba26340238007002221ec45d80431602005c00a81110cbe1d04007401582e602a400a40178bfe0024016801104ba263400080db191900462ff8009005a002c01e800101b600ac00880671601004606085ff09be0004015825d131a011c00b85a7160a2bec58081bd0d021d1c007c2a5015200ba000c009005617fc0058001007a00b400780651601003e2ff8009000200b4005803d005609744c680110546032c007401196020002007c2a700cd00063e5825d131a0a9c151800111a1002601880090f96001c0188009001e09744c685ff09be08243e982a502b202a42b58b010922041c0c1827a8013003c2a9801704ba263401580a30bfe009c0528011169a00544cc86f90032008415280090069006612e898d0bfe003c00882670032))) (q (q (ReplayFast.packedGroup 3 0xb7c002882b0ef622cc006800700360eac20782690f4e01a40dd400d919e16dc002882b02aa043c1a48b590006002c4528cb10dae188401d82690f4d00160028009933e233a002c00504ba216a002c005053a0b7c00780d9049d001600280330e2200141508008800b003446788d1000a005c466896b0111003e00f800f0025002e2db85b916a604a40054017802e02ca00ac015105500462ce80110111006e4f3899c8033006c0668018803f02ac4fd401b8baa05ea00cc5d902f5005e2f0817a800703fc001401585062bec14c89fb052e022a008c4c30fd9003e05889fa8017312c4fd400382aa000c0434007852e) (ReplayFast.packedGroup 2 0x233c00088cd0fda0b7c002882b001a09a43d38003000e29a410a801b014a103c42686610c1a21fc0a68165032a0282001c8cf001a09a43d385b7000a20ac0aa810f06922d642dc800300162294034840f080e04e400088cd0fda001441580470c8e21fc0a683e902ca065400c879f07a614cc00e400d919e)) (q (ReplayFast.packedGroup 1 0x4468800510560a9c002882b00022344152800111a2001441580cf0cb10006000885b000a0052000c0010bea0022000c99f0002099c46740018022) (ReplayFast.packedGroup 0 0x46))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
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
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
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
  intro h27 h28 h30 h44 h50 h58 h64 h66 h73 h92 h113 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u94 := (R u30 Z1500 30)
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
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4005,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u71 Z1167 71),Z2271,Z3309⟩,⟨⟨(R u71 Z363 71),Z4109,(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2479,Z3575⟩,⟨Z689,(R (R Z1761 u66 66) u97 97),Z2753,Z3784⟩,⟨Z895,Z2025,(R (R u57 (R Z2929 u49 49) 57) u58 58),Z3931⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4023,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1205,Z2356,Z3339⟩,⟨⟨Z453,Z4132,Z453,Z453⟩,(R u30 Z1516 30),Z2594,Z3617⟩,⟨(R u71 Z740 71),(R Z1842 u44 44),Z2796,Z3830⟩,⟨(R Z964 u91 91),Z2060,(R u92 Z3097 92),Z3951⟩⟩,⟨⟨⟨Z164,(R Z4059 u50 50),Z164,Z164⟩,(R u57 (R u27 Z1251 27) 57),Z2377,Z3427⟩,⟨⟨(R u27 Z503 27),Z4148,(R u27 Z503 27),(R u27 Z503 27)⟩,(R u27 Z1566 27),Z2655,Z3666⟩,⟨Z777,(R u37 (R Z1888 u5 5) 37),Z2834,Z3880⟩,⟨(R Z1044 u5 5),(R (R Z2166 u105 105) u122 122),Z3225,Z3969⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4076,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u92 Z1435 92),Z2420,Z3509⟩,⟨⟨(R u92 Z591 92),Z4164,(R u92 Z591 92),(R u92 Z591 92)⟩,(R u30 Z1609 30),Z2685,Z3722⟩,⟨(R u1 Z814 1),(R u101 Z1937 101),(R Z2885 u64 64),Z3904⟩,⟨Z1112,Z2252,Z3292,Z3987⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4009,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1177,(R u101 Z2311 101),Z3320⟩,⟨⟨(R u71 Z367 71),Z4113,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u30 Z1504 30),Z2485,Z3589⟩,⟨(R Z702 u94 94),Z1787,Z2780,Z3792⟩,⟨Z903,Z2031,(R u57 (R u27 Z3003 27) 57),Z3935⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4027,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1217,Z2362,Z3359⟩,⟨⟨Z459,Z4136,Z459,Z459⟩,(R u30 Z1524 30),(R Z2616 u49 49),Z3632⟩,⟨(R u71 Z748 71),Z1865,Z2800,Z3835⟩,⟨Z976,(R u57 Z2074 57),(R u57 Z3112 57),Z3955⟩⟩,⟨⟨⟨Z258,Z4063,Z258,Z258⟩,(R u30 Z1305 30),Z2383,Z3436⟩,⟨⟨(R (R Z540 u73 73) u91 91),Z4152,(R (R Z540 u73 73) u91 91),(R (R Z540 u73 73) u91 91)⟩,(R u27 Z1572 27),Z2665,Z3690⟩,⟨Z787,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2850,Z3884⟩,⟨Z1056,(R Z2191 u44 44),(R Z3234 u64 64),Z3973⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4085,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u92 Z1439 92),Z2432,Z3515⟩,⟨(R Z625 u5 5),(R u37 (R u1 Z1666 1) 37),Z2691,Z3752⟩,⟨(R u65 Z843 65),(R u101 Z1941 101),Z2906,Z3913⟩,⟨Z1125,Z2257,Z3296,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4013,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1191,Z2330,Z3325⟩,⟨⟨Z386,(R Z4121 u50 50),Z386,Z386⟩,(R u30 Z1508 30),(R u121 (R u113 Z2519 113) 121),Z3601⟩,⟨(R u7 Z716 7),(R Z1813 u97 97),Z2786,Z3803⟩,⟨(R u27 Z919 27),Z2051,(R u57 Z3013 57),Z3940⟩⟩,⟨⟨⟨Z153,Z4031,Z153,Z153⟩,Z1223,Z2368,Z3385⟩,⟨⟨Z485,Z4140,Z485,Z485⟩,(R u27 Z1554 27),(R u113 Z2621 113),Z3652⟩,⟨Z764,Z1869,Z2808,Z3861⟩,⟨(R Z991 u28 28),(R (R Z2138 u44 44) u58 58),Z3158,Z3959⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4068,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u27 Z1355 27),Z2392,Z3446⟩,⟨⟨Z551,(R Z4156 u50 50),Z551,Z551⟩,Z1588,(R Z2671 u50 50),Z3710⟩,⟨Z799,(R u37 Z1908 37),Z2858,Z3896⟩,⟨(R Z1075 u69 69),Z2201,Z3246,Z3977⟩⟩,⟨⟨⟨Z334,Z4093,Z334,Z334⟩,(R u92 (R Z1445 u91 91) 92),Z2437,Z3550⟩,⟨(R (R Z647 u69 69) u73 73),Z1723,(R u37 Z2710 37),Z3757⟩,⟨Z866,(R u37 (R u7 Z1974 7) 37),Z2910,Z3922⟩,⟨Z1129,Z2261,Z3301,Z3995⟩⟩⟩,⟨⟨⟨⟨Z61,Z4018,Z61,Z61⟩,Z1199,Z2344,Z3333⟩,⟨⟨Z440,Z4127,Z440,Z440⟩,(R u30 Z1512 30),(R u121 (R u113 Z2532 113) 121),Z3613⟩,⟨Z728,Z1819,Z2792,Z3824⟩,⟨(R u27 Z935 27),Z2056,(R (R (R (R Z3074 u28 28) u58 58) u64 64) u188 188),Z3945⟩⟩,⟨⟨⟨Z158,Z4053,Z158,Z158⟩,Z1233,Z2372,Z3395⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z4144,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,(R u27 Z1560 27),Z2647,Z3658⟩,⟨Z771,(R u37 Z1875 37),Z2817,Z3874⟩,⟨(R Z996 u28 28),(R (R Z2143 u44 44) u58 58),(R (R (R Z3207 u94 94) u122 122) u125 125),Z3964⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4072,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R u27 Z1365 27) u28 28),Z2409,Z3488⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4160,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R Z1600 u91 91),Z2681,Z3716⟩,⟨Z808,(R u101 Z1933 101),(R Z2880 u64 64),Z3900⟩,⟨Z1105,(R (R Z2220 u105 105) u123 123),(R (R Z3260 u123 123) u125 125),Z3981⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4105,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R Z1494 u89 89) u94 94),(R (R Z2458 u44 44) u64 64),Z3569⟩,⟨Z674,Z1750,(R u113 (R u101 Z2732 101) 113),Z3761⟩,⟨(R Z887 u50 50),(R u101 (R u71 Z2000 71) 101),(R u57 Z2922 57),Z3926⟩,⟨(R u7 Z1146 7),Z2265,Z3305,Z3999⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4006,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u71 Z1171 71),(R u37 Z2278 37),Z3315⟩,⟨⟨(R u71 Z364 71),Z4110,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u30 Z1501 30),Z2482,Z3577⟩,⟨Z696,(R (R Z1763 u66 66) u97 97),Z2755,Z3787⟩,⟨Z897,Z2028,(R u57 Z3000 57),Z3932⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4024,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1209,Z2358,Z3351⟩,⟨⟨Z455,Z4133,Z455,Z455⟩,(R u30 Z1517 30),Z2604,Z3618⟩,⟨(R u71 Z742 71),(R Z1843 u44 44),Z2797,Z3831⟩,⟨Z970,Z2061,(R u92 Z3098 92),Z3952⟩⟩,⟨⟨⟨Z187,Z4060,Z187,Z187⟩,(R u57 Z1253 57),Z2379,Z3432⟩,⟨⟨(R u27 Z509 27),Z4149,(R u27 Z509 27),(R u27 Z509 27)⟩,Z1568,Z2656,Z3668⟩,⟨Z778,(R u101 Z1891 101),Z2837,Z3881⟩,⟨(R Z1046 u5 5),(R (R Z2167 u105 105) u122 122),Z3231,Z3970⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4077,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u92 Z1436 92),Z2424,Z3510⟩,⟨⟨Z594,Z4165,Z594,Z594⟩,(R (R Z1631 u28 28) u64 64),Z2687,Z3724⟩,⟨(R u1 Z817 1),(R u101 Z1938 101),Z2886,Z3908⟩,⟨Z1121,Z2253,Z3293,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4010,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1182,(R u101 Z2317 101),Z3321⟩,⟨⟨(R u71 Z368 71),Z4115,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u30 Z1505 30),Z2486,Z3591⟩,⟨(R Z704 u94 94),Z1788,Z2781,Z3794⟩,⟨Z908,Z2034,(R u57 Z3010 57),Z3936⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4028 u50 50),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1220,Z2365,Z3375⟩,⟨⟨Z478,Z4137,Z478,Z478⟩,(R u30 Z1525 30),(R Z2618 u49 49),Z3644⟩,⟨(R u71 Z749 71),Z1866,Z2802,Z3837⟩,⟨Z977,Z2117,(R u57 Z3116 57),Z3956⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4064,(R Z272 u5 5),(R Z272 u5 5)⟩,(R (R Z1312 u28 28) u58 58),Z2385,Z3437⟩,⟨⟨Z546,(R Z4153 u50 50),Z546,Z546⟩,Z1581,Z2666,Z3696⟩,⟨Z794,Z1905,Z2853,Z3885⟩,⟨Z1058,(R Z2193 u44 44),(R Z3235 u64 64),(R Z3974 u50 50)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4087,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u92 Z1440 92),Z2433,Z3519⟩,⟨Z628,(R u37 (R u1 Z1672 1) 37),Z2693,Z3753⟩,⟨(R u113 (R u65 Z847 65) 113),(R u37 (R u7 Z1962 7) 37),Z2907,Z3916⟩,⟨(R Z1126 u94 94),Z2258,Z3297,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4014,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1193,Z2340,Z3327⟩,⟨⟨(R u1 Z392 1),Z4124,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u30 Z1509 30),(R u121 (R u113 Z2523 113) 121),Z3602⟩,⟨(R u7 Z720 7),(R Z1814 u97 97),Z2788,Z3816⟩,⟨(R u27 Z922 27),Z2053,(R u57 (R u27 Z3014 27) 57),Z3941⟩⟩,⟨⟨⟨Z155,Z4032,Z155,Z155⟩,Z1224,Z2369,Z3386⟩,⟨⟨(R (R Z487 u66 66) u73 73),(R Z4141 u50 50),(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,Z1557,Z2626,Z3653⟩,⟨Z765,Z1870,Z2811,Z3866⟩,⟨(R Z992 u28 28),(R (R Z2140 u44 44) u58 58),(R (R Z3179 u58 58) u64 64),Z3960⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4069,(R u7 Z303 7),(R u7 Z303 7)⟩,(R (R u27 Z1362 27) u28 28),Z2404,Z3458⟩,⟨⟨Z557,(R Z4157 u50 50),Z557,Z557⟩,Z1589,Z2674,Z3712⟩,⟨Z804,(R u37 Z1909 37),Z2859,Z3897⟩,⟨Z1076,(R (R Z2217 u105 105) u123 123),Z3247,Z3978⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4095,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1447,Z2439,Z3563⟩,⟨(R (R Z651 u69 69) u73 73),Z1727,(R u37 Z2716 37),Z3758⟩,⟨Z875,(R u101 (R u71 Z1988 71) 101),Z2911,Z3923⟩,⟨(R u7 Z1135 7),Z2262,Z3302,Z3996⟩⟩⟩,⟨⟨⟨⟨Z88,Z4019,Z88,Z88⟩,Z1200,Z2345,Z3335⟩,⟨⟨Z444,Z4128,Z444,Z444⟩,(R u30 Z1513 30),(R u113 (R Z2537 u97 97) 113),Z3614⟩,⟨(R u71 Z733 71),Z1831,Z2793,Z3826⟩,⟨Z940,Z2057,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64) u188 188),Z3946⟩⟩,⟨⟨⟨Z159,Z4056,Z159,Z159⟩,(R u57 (R u27 Z1239 27) 57),Z2373,Z3397⟩,⟨⟨Z493,Z4145,Z493,Z493⟩,Z1562,Z2652,Z3660⟩,⟨Z774,(R u37 Z1879 37),Z2821,Z3875⟩,⟨Z1019,Z2154,(R (R Z3208 u94 94) u125 125),Z3965⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4073 u50 50),(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R u27 Z1366 27) u28 28),Z2411,Z3500⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4161,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R Z1604 u91 91),Z2682,Z3718⟩,⟨Z809,(R u101 Z1934 101),(R Z2881 u64 64),Z3901⟩,⟨Z1106,(R Z2221 u123 123),(R Z3262 u123 123),Z3983⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4106,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R (R Z1495 u89 89) u94 94) u125 125),(R Z2459 u64 64),Z3570⟩,⟨Z679,Z1752,(R u101 Z2736 101),Z3762⟩,⟨Z891,Z2011,(R u57 Z2924 57),(R Z3927 u50 50)⟩,⟨(R u7 Z1148 7),Z2266,Z3306,Z4001⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4007,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u71 Z1172 71),(R u37 Z2291 37),Z3317⟩,⟨⟨(R u71 Z365 71),Z4111,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u30 Z1502 30),Z2483,Z3578⟩,⟨(R Z699 u94 94),Z1765,Z2768,Z3789⟩,⟨Z899,Z2029,(R u57 Z3001 57),Z3933⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4025,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1210,Z2359,Z3352⟩,⟨⟨Z456,(R Z4134 u50 50),Z456,Z456⟩,(R u30 Z1518 30),Z2613,Z3619⟩,⟨(R u71 Z745 71),(R Z1844 u44 44),Z2798,Z3832⟩,⟨Z971,(R u57 Z2067 57),(R (R Z3099 u122 122) u123 123),Z3953⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4061,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1288,Z2380,Z3433⟩,⟨⟨(R u27 Z512 27),Z4150,(R u27 Z512 27),(R u27 Z512 27)⟩,Z1569,Z2657,Z3670⟩,⟨Z779,(R u101 Z1892 101),Z2841,Z3882⟩,⟨Z1051,(R (R Z2168 u105 105) u122 122),(R Z3232 u64 64),Z3971⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4078,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u92 Z1437 92),Z2427,Z3512⟩,⟨⟨Z599,Z4166,Z599,Z599⟩,(R u92 Z1637 92),Z2688,Z3746⟩,⟨(R u1 Z823 1),(R u101 Z1939 101),Z2892,Z3909⟩,⟨(R Z1123 u94 94),Z2254,Z3294,Z3989⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R Z4011 u50 50),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,Z1187,(R (R Z2325 u105 105) u125 125),Z3322⟩,⟨⟨(R u71 Z369 71),Z4118,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u30 Z1506 30),Z2487,Z3596⟩,⟨(R u7 Z713 7),Z1791,Z2783,Z3795⟩,⟨(R Z914 u66 66),Z2048,(R u57 Z3011 57),Z3938⟩⟩,⟨⟨⟨Z141,Z4029,Z141,Z141⟩,Z1221,Z2366,Z3382⟩,⟨⟨Z479,Z4138,Z479,Z479⟩,(R u30 Z1526 30),Z2619,Z3645⟩,⟨(R u71 Z751 71),Z1867,Z2806,Z3841⟩,⟨Z982,Z2124,(R u57 Z3117 57),Z3957⟩⟩,⟨⟨⟨Z287,Z4065,Z287,Z287⟩,(R u92 Z1328 92),Z2388,Z3439⟩,⟨⟨Z547,(R Z4154 u50 50),Z547,Z547⟩,Z1582,Z2667,Z3707⟩,⟨Z797,(R u37 Z1906 37),Z2855,Z3886⟩,⟨Z1060,(R Z2194 u44 44),(R Z3236 u64 64),Z3975⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4089,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u92 (R Z1441 u91 91) 92),Z2434,Z3524⟩,⟨Z635,(R u37 (R u1 Z1677 1) 37),Z2696,Z3754⟩,⟨(R u113 (R u65 Z856 65) 113),(R u37 (R u7 Z1971 7) 37),Z2908,Z3919⟩,⟨(R Z1127 u94 94),Z2259,Z3299,(R Z3993 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4015,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1195,Z2341,Z3328⟩,⟨⟨(R u1 Z398 1),Z4125,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u30 Z1510 30),(R u121 (R u113 Z2525 113) 121),Z3603⟩,⟨(R u7 Z722 7),(R Z1817 u97 97),Z2790,Z3820⟩,⟨(R u27 Z926 27),Z2054,(R u57 (R u27 Z3015 27) 57),Z3942⟩⟩,⟨⟨⟨Z156,Z4033,Z156,Z156⟩,Z1227,Z2370,Z3388⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z4142,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,(R u27 Z1558 27),(R u113 Z2632 113),Z3654⟩,⟨Z768,(R u37 Z1873 37),Z2813,Z3868⟩,⟨(R Z994 u28 28),(R (R Z2141 u44 44) u58 58),(R (R Z3205 u122 122) u125 125),Z3961⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4070,(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R u27 Z1363 27) u28 28),Z2406,Z3467⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4158,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,Z1594,Z2675,Z3713⟩,⟨Z805,(R u37 Z1910 37),Z2869,Z3898⟩,⟨(R u30 Z1087 30),(R Z2218 u105 105),(R (R Z3258 u123 123) u125 125),Z3979⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4097,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1473,Z2444,Z3564⟩,⟨Z652,(R Z1735 u50 50),(R Z2722 u49 49),Z3759⟩,⟨Z876,(R u101 (R u71 Z1997 71) 101),(R u57 Z2919 57),Z3924⟩,⟨(R u7 Z1139 7),Z2263,Z3303,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4020,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1201,Z2348,Z3337⟩,⟨⟨Z450,Z4129,Z450,Z450⟩,(R u30 Z1514 30),(R u113 Z2568 113),Z3615⟩,⟨(R u71 Z736 71),(R Z1839 u44 44),Z2794,Z3828⟩,⟨Z947,Z2058,(R (R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64) u188 188),Z3948⟩⟩,⟨⟨⟨Z160,Z4057,Z160,Z160⟩,(R u57 (R u27 Z1248 27) 57),Z2374,Z3401⟩,⟨⟨(R u27 Z496 27),Z4146,(R u27 Z496 27),(R u27 Z496 27)⟩,(R u27 Z1564 27),Z2653,Z3663⟩,⟨Z775,(R u37 Z1880 37),Z2824,Z3876⟩,⟨Z1023,(R (R Z2164 u105 105) u122 122),(R (R (R Z3209 u94 94) u122 122) u125 125),Z3966⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4074,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u92 Z1433 92),Z2414,Z3505⟩,⟨⟨(R u92 Z586 92),Z4162,(R u92 Z586 92),(R u92 Z586 92)⟩,(R Z1605 u91 91),Z2683,Z3719⟩,⟨Z810,(R u101 Z1935 101),(R Z2883 u64 64),Z3902⟩,⟨Z1108,(R (R Z2222 u105 105) u123 123),(R (R Z3263 u123 123) u125 125),Z3984⟩⟩,⟨⟨⟨Z360,Z4107,Z360,Z360⟩,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R Z2460 u44 44) u64 64),Z3572⟩,⟨Z680,Z1755,(R u101 Z2742 101),Z3763⟩,⟨Z892,Z2022,(R u57 Z2925 57),(R Z3928 u50 50)⟩,⟨(R u71 Z1163 71),Z2268,Z3307,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4008,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u71 Z1175 71),(R u101 Z2304 101),Z3319⟩,⟨⟨(R u71 Z366 71),Z4112,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u30 Z1503 30),Z2484,Z3579⟩,⟨(R Z701 u94 94),Z1773,(R Z2776 u50 50),Z3791⟩,⟨Z901,Z2030,(R u57 Z3002 57),Z3934⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4026,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1212,Z2361,Z3353⟩,⟨⟨Z458,Z4135,Z458,Z458⟩,(R u30 Z1519 30),(R Z2615 u49 49),Z3620⟩,⟨(R u71 Z746 71),Z1855,Z2799,Z3833⟩,⟨Z973,(R u57 Z2070 57),(R u57 Z3106 57),(R Z3954 u50 50)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4062,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u30 Z1293 30),Z2382,Z3434⟩,⟨⟨Z515,Z4151,Z515,Z515⟩,(R u27 Z1571 27),Z2664,Z3689⟩,⟨Z782,(R u101 Z1901 101),Z2843,Z3883⟩,⟨Z1054,Z2170,(R Z3233 u64 64),Z3972⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4079,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u92 Z1438 92),Z2430,Z3514⟩,⟨⟨(R Z621 u5 5),Z4167,(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1656 u94 94),Z2690,Z3750⟩,⟨(R u65 Z840 65),(R u101 Z1940 101),Z2893,Z3910⟩,⟨(R Z1124 u94 94),Z2255,Z3295,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4012,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1189,Z2329,Z3324⟩,⟨⟨(R u71 Z370 71),(R Z4120 u50 50),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u30 Z1507 30),(R u121 (R u113 Z2516 113) 121),Z3599⟩,⟨(R u7 Z714 7),Z1799,Z2784,Z3801⟩,⟨Z917,Z2049,(R u57 (R u27 Z3012 27) 57),Z3939⟩⟩,⟨⟨⟨Z152,Z4030,Z152,Z152⟩,Z1222,Z2367,Z3384⟩,⟨⟨Z482,Z4139,Z482,Z482⟩,Z1553,(R Z2620 u49 49),Z3651⟩,⟨Z758,Z1868,Z2807,Z3854⟩,⟨Z986,Z2135,(R u57 Z3118 57),Z3958⟩⟩,⟨⟨⟨Z293,Z4067,Z293,Z293⟩,(R (R (R Z1339 u89 89) u94 94) u122 122),Z2389,Z3445⟩,⟨⟨Z548,(R Z4155 u50 50),Z548,Z548⟩,Z1583,(R Z2668 u50 50),Z3708⟩,⟨Z798,(R u37 Z1907 37),Z2856,Z3895⟩,⟨(R Z1072 u69 69),(R Z2195 u44 44),Z3245,Z3976⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4091 u50 50),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u92 (R Z1442 u91 91) 92),Z2435,Z3545⟩,⟨(R (R Z646 u69 69) u73 73),Z1712,(R u37 Z2703 37),Z3756⟩,⟨Z864,(R u37 (R u7 Z1973 7) 37),Z2909,Z3920⟩,⟨(R Z1128 u94 94),Z2260,Z3300,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4016,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1197,Z2342,Z3331⟩,⟨⟨Z410,Z4126,Z410,Z410⟩,(R u30 Z1511 30),(R u121 (R u113 Z2529 113) 121),Z3604⟩,⟨(R u7 Z723 7),Z1818,Z2791,Z3823⟩,⟨(R u27 Z932 27),Z2055,Z3052,Z3944⟩⟩,⟨⟨⟨Z157,Z4050,Z157,Z157⟩,Z1228,Z2371,Z3390⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z4143,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,(R u27 Z1559 27),(R Z2645 u123 123),Z3656⟩,⟨Z770,(R u37 Z1874 37),Z2815,Z3873⟩,⟨(R Z995 u28 28),(R Z2142 u58 58),(R (R (R Z3206 u94 94) u122 122) u125 125),Z3962⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4071,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R u27 Z1364 27) u28 28),Z2408,Z3469⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4159,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,Z1595,Z2678,Z3715⟩,⟨Z807,(R u101 Z1932 101),Z2875,Z3899⟩,⟨Z1095,(R (R Z2219 u105 105) u123 123),(R (R Z3259 u123 123) u125 125),Z3980⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4099,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1487,(R (R Z2456 u44 44) u64 64),Z3568⟩,⟨Z670,Z1749,(R u101 Z2729 101),Z3760⟩,⟨Z878,(R u101 (R u71 Z1999 71) 101),(R u57 Z2921 57),Z3925⟩,⟨(R u7 Z1145 7),Z2264,Z3304,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4022,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1202,Z2353,Z3338⟩,⟨⟨Z452,Z4131,Z452,Z452⟩,(R u30 Z1515 30),(R Z2593 u122 122),Z3616⟩,⟨(R u71 Z739 71),(R Z1840 u44 44),Z2795,Z3829⟩,⟨Z950,Z2059,(R u92 Z3096 92),Z3949⟩⟩,⟨⟨⟨Z161,Z4058,Z161,Z161⟩,(R u57 (R u27 Z1250 27) 57),Z2375,Z3424⟩,⟨⟨(R u27 Z499 27),(R Z4147 u50 50),(R u27 Z499 27),(R u27 Z499 27)⟩,(R u27 Z1565 27),Z2654,Z3665⟩,⟨Z776,(R u37 Z1883 37),Z2829,Z3879⟩,⟨Z1041,(R Z2165 u105 105),Z3211,Z3968⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4075,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u92 Z1434 92),Z2418,Z3508⟩,⟨⟨(R u92 Z588 92),Z4163,(R u92 Z588 92),(R u92 Z588 92)⟩,Z1606,Z2684,Z3721⟩,⟨Z811,(R u101 Z1936 101),(R Z2884 u64 64),Z3903⟩,⟨Z1109,Z2251,Z3291,Z3985⟩⟩,⟨⟨⟨(R u71 Z362 71),(R Z4108 u50 50),(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R Z1497 u94 94) u125 125),(R (R Z2461 u44 44) u64 64),Z3574⟩,⟨Z683,(R (R Z1760 u66 66) u97 97),(R u113 (R u101 Z2745 101) 113),Z3764⟩,⟨Z894,Z2023,(R u57 Z2928 57),Z3930⟩,⟨(R u71 Z1165 71),Z2269,Z3308,Z4003⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
