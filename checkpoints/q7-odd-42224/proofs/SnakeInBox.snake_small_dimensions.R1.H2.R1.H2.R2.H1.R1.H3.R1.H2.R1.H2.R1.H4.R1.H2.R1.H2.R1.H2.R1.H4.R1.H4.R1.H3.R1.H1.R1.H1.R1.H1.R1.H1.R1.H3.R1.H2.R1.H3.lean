import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3277083) (lf 286725) (lf 286725)) (node (lf 87045020344130017658339344) (lf 105565599039546) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 103915996946589) (lf 6510338139)) (node (node (lf 95118293049477) (lf 3391829) (lf 95118293049477) (lf 95118293049477)) (node (lf 1368103) (lf 126458065109076) (lf 1368103) (lf 1368103)) (lf 117111747289221) (lf 1908841)) (node (node (lf 117108525670547) (lf 3506559) (lf 117108525670547) (lf 117108525670547)) (lf 130304007577765) (lf 15906611405) (lf 130307497500845)) (node (node (lf 102815008776339) (lf 126454307012636) (lf 102815008776339) (lf 102815008776339)) (lf 3557187621) (lf 6510288969) (lf 1711436586065690716))) (node (node (node (lf 4630618117) (lf 3522861) (lf 4630618117) (lf 4630618117)) (node (lf 8265006124671624741008) (lf 12885549120) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 4228309023) (lf 15101304993)) (node (node (lf 2214731789) (lf 3440993) (lf 2214731789) (lf 2214731789)) (node (lf 6715398561535624495238) (lf 2031856) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 57729796874311) (lf 136905372803301)) (node (node (lf 2080579607) (lf 1597575) (lf 2080579607) (lf 2080579607)) (lf 7449600047) (lf 12396644407632502259728) (lf 16175194321)) (node (node (lf 88521223397517) (lf 125355600674856) (lf 88521223397517) (lf 88521223397517)) (lf 135802505322663) (lf 136903761928345) (lf 16980517089))) (node (node (node (lf 581639) (lf 3277113) (lf 581639) (lf 581639)) (node (lf 55528357404707) (lf 15302418532) (lf 55528357404707) (lf 55528357404707)) (lf 12953575613) (lf 8634112179769926238370)) (node (node (lf 14027202705) (lf 3228009) (lf 14027202705) (lf 14027202705)) (lf 128104447402121) (lf 119311039013001) (lf 7315742763)) (node (node (lf 2214797333) (lf 16912539772) (lf 2214797333) (lf 2214797333)) (lf 26941055115281) (lf 14698586323) (lf 2056439)) (node (node (lf 2214846487) (lf 16107536428) (lf 2214846487) (lf 2214846487)) (lf 4362510361) (lf 1810525) (lf 3252619))) (node (node (node (lf 92919001391241) (lf 3408201) (lf 92919001391241) (lf 92919001391241)) (node (lf 125906229436579) (lf 138551887888456) (lf 125906229436579) (lf 125906229436579)) (lf 55530505183301) (lf 1062975421309026468)) (node (node (lf 29139004465171) (lf 3252619) (lf 29139004465171) (lf 29139004465171)) (lf 96218878664867) (lf 1925339) (lf 59930162339885)) (node (node (lf 972865490711134344) (lf 126454038577176) (lf 972865490711134344) (lf 972865490711134344)) (lf 132503030833297) (lf 121510330671253) (lf 8389615723)) (node (node (lf 8191210140627843104918) (lf 16644472884) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1126003273486385306) (lf 105180088500219139439820828) (lf 3244303)))) (node (node (node (node (lf 1204357) (lf 3522845) (lf 1204357) (lf 1204357)) (node (lf 106113677910169) (lf 12482895930) (lf 106113677910169) (lf 106113677910169)) (lf 9298023808194401697964) (lf 778271)) (node (node (lf 918828892453707908) (lf 3539285) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 88858040197222780681601030) (lf 125359358771296) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 8412634141899923931268) (lf 57731139051561)) (node (node (lf 117108525703317) (lf 10470088732) (lf 117108525703317) (lf 117108525703317)) (lf 8707709976289488486564) (lf 647239) (lf 1957999)) (node (node (lf 981871590655615122) (lf 94569274638376) (lf 981871590655615122) (lf 981871590655615122)) (lf 103915996881045) (lf 53332287332377) (lf 16980353213))) (node (node (node (lf 11074084997) (lf 3391797) (lf 11074084997) (lf 11074084997)) (node (lf 3422904355) (lf 125357211287616) (lf 3422904355) (lf 3422904355)) (lf 106115691405471) (lf 1859683)) (node (node (lf 3288604689) (lf 3539297) (lf 3288604689) (lf 3288604689)) (lf 2751782949) (lf 99135754527527676485877828) (lf 136904835899561)) (node (node (lf 84022336846697872777953286) (lf 14227767303) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 16040468655) (lf 123709085524113) (lf 16175177905)) (node (node (lf 103914386186389) (lf 138549740404776) (lf 103914386186389) (lf 103914386186389)) (lf 135252682399910) (lf 1117015867454455960) (lf 16712081601))) (node (node (node (lf 1630343) (lf 3440955) (lf 1630343) (lf 1630343)) (node (lf 55528894308389) (lf 1966275) (lf 55528894308389) (lf 55528894308389)) (lf 12953559201) (lf 13134568226422340206628)) (node (node (lf 1812111379) (lf 3211631) (lf 1812111379) (lf 1812111379)) (lf 8560081976655523119240) (lf 8560262138234951729288) (lf 16040960235)) (node (node (lf 88520954929301) (lf 98966247473176) (lf 88520954929301) (lf 88520954929301)) (lf 11215908654132681310224) (lf 1744981) (lf 2056403)) (node (node (lf 4228112411) (lf 102266661453876) (lf 4228112411) (lf 4228112411)) (lf 1405152774043533336) (lf 68725718605909) (lf 3416479))) (node (node (node (lf 6198790635083801870468) (lf 3162443) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 99517145063557) (lf 15034081376) (lf 99517145063557) (lf 99517145063557)) (lf 55530236715013) (lf 61029942616135)) (node (node (lf 29139004497941) (lf 3375485) (lf 29139004497941) (lf 29139004497941)) (lf 102816082649251) (lf 6241787981) (lf 139104396091627)) (node (node (lf 32437673631771) (lf 92369446043676) (lf 32437673631771) (lf 32437673631771)) (lf 132504104607889) (lf 990909030104334484) (lf 1007707)) (node (node (lf 35736342749209) (lf 12214362166) (lf 35736342749209) (lf 35736342749209)) (lf 106115557187741) (lf 139103053766813) (lf 3490065)))) (node (node (node (node (lf 1335431) (lf 3178789) (lf 1335431) (lf 1335431)) (node (lf 123705863938201) (lf 125356808634426) (lf 123705863938201) (lf 123705863938201)) (lf 1564735) (lf 122610177917086)) (node (node (lf 1433745) (lf 3473751) (lf 1433745) (lf 1433745)) (node (lf 127004935774371) (lf 138553498501216) (lf 127004935774371) (lf 127004935774371)) (lf 98531217785703672605851654) (lf 128108608659657)) (node (node (lf 99516339626117) (lf 12080021511) (lf 99516339626117) (lf 99516339626117)) (lf 8707709976289488437388) (lf 1695943) (lf 132507192090855)) (node (node (lf 18143888236565) (lf 105564391079976) (lf 18143888236565) (lf 18143888236565)) (lf 103366241058964) (lf 136904298930389) (lf 210014909087838))) (node (node (node (lf 13221601413) (lf 3522869) (lf 13221601413) (lf 13221601413)) (node (lf 11476967587) (lf 138551351017536) (lf 11476967587) (lf 11476967587)) (lf 105015911309471) (lf 7181492323)) (node (node (lf 10805715085) (lf 3457381) (lf 10805715085) (lf 10805715085)) (lf 2751782921) (lf 110514274869385) (lf 132506789159081)) (node (node (lf 100615985488019) (lf 15301927012) (lf 100615985488019) (lf 100615985488019)) (lf 12819226791) (lf 8265082710607389065360) (lf 8892402629997261095088)) (node (node (lf 121508719730837) (lf 105564659515436) (lf 121508719730837) (lf 121508719730837)) (lf 1107989974220062870) (lf 6107586587) (lf 138555110064320))) (node (node (node (lf 79790579942186610048679940) (lf 3350935) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 55528357404677) (lf 16913031292) (lf 55528357404677) (lf 55528357404677)) (lf 680003) (lf 130307497681061)) (node (node (lf 10134659219) (lf 3342703) (lf 10134659219) (lf 10134659219)) (lf 1400875) (lf 1695949) (lf 15772442795)) (node (node (lf 119307817394327) (lf 10201096216) (lf 119307817394327) (lf 119307817394327)) (lf 106114751783081) (lf 12544182333624451366932) (lf 16712130743)) (node (node (lf 86441664369572614550798358) (lf 109963242962996) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 11585104749883086422042) (lf 68725987057749) (lf 3383707))) (node (node (node (lf 1155085) (lf 3293515) (lf 1155085) (lf 1155085)) (node (lf 125906229502117) (lf 1966159) (lf 125906229502117) (lf 125906229502117)) (lf 97926681079912863791333380) (lf 13208364209366475784230)) (node (node (lf 46731190509573) (lf 3473789) (lf 46731190509573) (lf 46731190509573)) (lf 1053937981860438178) (lf 7315496973) (lf 139104127639725)) (node (node (lf 10404368998033204142098) (lf 102265050841116) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3691421747) (lf 1540282755513466902) (lf 16846250171)) (node (node (lf 53328528777241) (lf 13893025846) (lf 53328528777241) (lf 53328528777241)) (lf 139100906021045) (lf 139103322218653) (lf 3211543)))) (node (node (node (node (lf 873787397950718084) (lf 3522857) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 123705863905425) (lf 138550948364346) (lf 123705863905425) (lf 123705863905425)) (lf 4362592287) (lf 12986944728738600517664)) (node (node (lf 1695919) (lf 3277149) (lf 1695919) (lf 1695919)) (node (lf 100617059360931) (lf 138553766936676) (lf 100617059360931) (lf 100617059360931)) (lf 1646665) (lf 132506789404841)) (node (node (lf 7822122132367603810436) (lf 12482723847) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 7449485359) (lf 53331750395977) (lf 1080995317645164718)) (node (node (lf 10478164982626875818004) (lf 11274936360) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 4228309015) (lf 136903762026649) (lf 1720442135247568958))) (node (node (node (lf 7231862348606289805445) (lf 3522871) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1017906985415508131) (lf 14227767363) (lf 1017906985415508131) (lf 1017906985415508131)) (lf 4362592305) (lf 15369789603)) (node (node (lf 11879456905) (lf 3408231) (lf 11879456905) (lf 11879456905)) (lf 89464347790445215167578120) (lf 114912455598217) (lf 9150666052578913616040)) (node (node (lf 18143619768341) (lf 1966215) (lf 18143619768341) (lf 18143619768341)) (lf 1450033) (lf 6107603027) (lf 811091)) (node (node (lf 8117414157133615939724) (lf 116559775957036) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 4362526761) (lf 14967070875) (lf 3162371))) (node (node (node (lf 92918464454789) (lf 3547567) (lf 92918464454789) (lf 92918464454789)) (node (lf 99517145063587) (lf 125357748158536) (lf 99517145063587) (lf 99517145063587)) (lf 1728707) (lf 130307497435301)) (node (node (lf 945840594210685075) (lf 3424627) (lf 945840594210685075) (lf 945840594210685075)) (lf 58827831877675) (lf 1794255) (lf 59930565189677)) (node (node (lf 720660063086346376) (lf 13892780056) (lf 720660063086346376) (lf 720660063086346376)) (lf 97318390276241) (lf 121510330785989) (lf 16712016089)) (node (node (lf 10671579287) (lf 123157382692916) (lf 10671579287) (lf 10671579287)) (lf 138001528610971) (lf 68725987057693) (lf 3178765))) (node (node (node (lf 9887797121270329483268) (lf 3178833) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 8412490009117514285188) (lf 16912449615) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 125908377215173) (lf 8781695141208057757862)) (node (node (lf 86321931657363) (lf 3383707) (lf 86321931657363) (lf 86321931657363)) (lf 59926672416811) (lf 15906513101) (lf 139104396091597)) (node (node (lf 120407194837147) (lf 13892812828) (lf 120407194837147) (lf 120407194837147)) (lf 3959873587) (lf 1777753) (lf 1711436586065690716)) (node (node (lf 35736342700049) (lf 126456051843126) (lf 35736342700049) (lf 35736342700049)) (lf 106115557138589) (lf 139103053652125) (lf 3408153))))) (node (node (node (node (node (lf 155655) (lf 3293467) (lf 155655) (lf 155655)) (node (lf 87046200935750735069642768) (lf 12482797626) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 139100905971885) (lf 794719)) (node (node (lf 112711552966797) (lf 3424597) (lf 112711552966797) (lf 112711552966797)) (node (lf 56627600613411) (lf 16107864148) (lf 56627600613411) (lf 56627600613411)) (lf 125908377182341) (lf 57731273498697)) (node (node (lf 117110136283283) (lf 3539327) (lf 117110136283283) (lf 117110136283283)) (lf 130304812916909) (lf 14832738445) (lf 139104127393965)) (node (node (lf 120407194820755) (lf 16107405340) (lf 120407194820755) (lf 120407194820755)) (lf 3557187605) (lf 6510288921) (lf 208915598770268))) (node (node (node (lf 4630683653) (lf 3260721) (lf 4630683653) (lf 4630683653)) (node (lf 8265006124671490523280) (lf 13893107776) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 96111964126363120197550110) (lf 15101272225)) (node (node (lf 3288473613) (lf 3473761) (lf 3288473613) (lf 3288473613)) (node (lf 8486285992611741450374) (lf 16913399932) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 44535120453641) (lf 132506789388489)) (node (node (lf 3691192343) (lf 13422878792) (lf 3691192343) (lf 3691192343)) (lf 11879702699) (lf 123709085556937) (lf 16175194289)) (node (node (lf 103914654638235) (lf 126455112319016) (lf 103914654638235) (lf 103914654638235)) (lf 135802505322647) (lf 1117015867454554312) (lf 16980517057))) (node (node (node (lf 1122439) (lf 3309881) (lf 1122439) (lf 1122439)) (node (lf 55528894275619) (lf 15435874371) (lf 55528894275619) (lf 55528894275619)) (lf 12953575601) (lf 1876069)) (node (node (lf 7674638256168252833928) (lf 3359083) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 128104447385737) (lf 8560262142083443769540) (lf 7449960491)) (node (node (lf 5972893717) (lf 85772107743256) (lf 5972893717) (lf 5972893717)) (lf 35737416605713) (lf 14295916691) (lf 2023651)) (node (node (lf 4228128799) (lf 16644407340) (lf 4228128799) (lf 4228128799)) (lf 3557105689) (lf 53332555817045) (lf 3285391))) (node (node (node (lf 110511187435657) (lf 3424585) (lf 110511187435657) (lf 110511187435657)) (node (lf 99517413531813) (lf 14227767375) (lf 99517413531813) (lf 99517413531813)) (lf 42336097181701) (lf 1062977070777794724)) (node (node (lf 46731190509587) (lf 3449251) (lf 46731190509587) (lf 46731190509587)) (lf 102816082665643) (lf 1053962173398220994) (lf 68726792233005)) (node (node (lf 972865490711117960) (lf 16107372568) (lf 972865490711117960) (lf 972865490711117960)) (lf 106114751733905) (lf 990910679573217476) (lf 8389615707)) (node (node (lf 1318945) (lf 138550545711156) (lf 1318945) (lf 1318945)) (lf 1126004372998013082) (lf 123709890978005) (lf 3260687)))) (node (node (node (node (lf 1335429) (lf 3522847) (lf 1335429) (lf 1335429)) (node (lf 123705863954585) (lf 13893058618) (lf 123705863954585) (lf 123705863954585)) (lf 9298023808194401632412) (lf 123710025195679)) (node (node (lf 385055) (lf 3359063) (lf 385055) (lf 385055)) (node (lf 88859811084653856798556166) (lf 126458870415456) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 8412670172895966150788) (lf 1621353597059530792)) (node (node (lf 99516071190661) (lf 11274616839) (lf 99516071190661) (lf 99516071190661)) (lf 8707655931444491223180) (lf 778319) (lf 7449960551)) (node (node (lf 981886983952629915) (lf 98967321215016) (lf 981886983952629915) (lf 981886983952629915)) (lf 12617949348) (lf 48933972287513) (lf 1139548160517701820))) (node (node (node (lf 13221568645) (lf 3424565) (lf 13221568645) (lf 13221568645)) (node (lf 6644129827) (lf 126456722931776) (lf 6644129827) (lf 6644129827)) (lf 106115691372719) (lf 6913040483)) (node (node (lf 5436088337) (lf 3375461) (lf 5436088337) (lf 5436088337)) (lf 22542605918217) (lf 99135164195684672269221896) (lf 128108474212521)) (node (node (lf 87421443301523) (lf 14228185172) (lf 87421443301523) (lf 87421443301523)) (lf 11745452199) (lf 132505178546321) (lf 16175145169)) (node (node (lf 121506572230805) (lf 98967589650476) (lf 121506572230805) (lf 121506572230805)) (lf 135252682399894) (lf 1794139) (lf 16711950529))) (node (node (node (lf 1122313) (lf 3522875) (lf 1122313) (lf 1122313)) (node (lf 55528088969221) (lf 2031683) (lf 55528088969221) (lf 55528088969221)) (lf 869299194305052832) (lf 13134550210374361710628)) (node (node (lf 1812127763) (lf 3244399) (lf 1812127763) (lf 1812127763)) (lf 1044928033423917192) (lf 8560262142083443769480) (lf 15906726059)) (node (node (lf 84122774184073) (lf 100065759117336) (lf 84122774184073) (lf 84122774184073)) (lf 97318524526761) (lf 46734814781461) (lf 1859795)) (node (node (lf 6375596059) (lf 105565196386356) (lf 6375596059) (lf 6375596059)) (lf 1531963) (lf 51133398294557) (lf 3449251))) (node (node (node (lf 7379382255801213173892) (lf 3195211) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 125906229469349) (lf 15302516836) (lf 125906229469349) (lf 125906229469349)) (lf 55531042086981) (lf 56631493189671)) (node (node (lf 46731190542357) (lf 3391869) (lf 46731190542357) (lf 46731190542357)) (lf 129204361715875) (lf 6241755205) (lf 132507057873069)) (node (node (lf 32437539397651) (lf 94568469331996) (lf 32437539397651) (lf 32437539397651)) (lf 7084346957107568115856) (lf 990910679573102740) (lf 1007675)) (node (node (lf 53328528793625) (lf 13087719478) (lf 53328528793625) (lf 53328528793625)) (lf 139101174472891) (lf 123709890928845) (lf 3178773)))) (node (node (node (node (lf 1335443) (lf 3211559) (lf 1335443) (lf 1335443)) (node (lf 106113677893777) (lf 126456320278586) (lf 106113677893777) (lf 106113677893777)) (lf 4362592315) (lf 1843297)) (node (node (lf 1695889) (lf 3490135) (lf 1695889) (lf 1695889)) (node (lf 100617059377319) (lf 126459138850916) (lf 100617059377319) (lf 100617059377319)) (lf 927851487757353094) (lf 128108608659625)) (node (node (lf 117108525670533) (lf 12080701492) (lf 117108525670533) (lf 117108525670533)) (lf 1433647) (lf 1827023) (lf 132507192058031)) (node (node (lf 15944730714125) (lf 11274838056) (lf 15944730714125) (lf 15944730714125)) (lf 103366241058964) (lf 123709622493337) (lf 210014909087806))) (node (node (node (lf 11074183301) (lf 3359031) (lf 11074183301) (lf 11074183301)) (node (lf 15235063971) (lf 13423370312) (lf 15235063971) (lf 15235063971)) (lf 864796144299262110) (lf 6913024035)) (node (node (lf 11879456909) (lf 3506533) (lf 11879456909) (lf 11879456909)) (lf 3288670245) (lf 128107132035271) (lf 136904835670185)) (node (node (lf 711652314142883974) (lf 15435874311) (lf 711652314142883974) (lf 711652314142883974)) (lf 16040452263) (lf 8855446076609906966672) (lf 1007715)) (node (node (lf 6936696433977169445004) (lf 13087637548) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 4362526773) (lf 104576584825608357357961242) (lf 138555109933248))) (node (node (node (lf 79791760533807327459983364) (lf 3375425) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 55528894275589) (lf 13893173320) (lf 55528894275589) (lf 55528894275589)) (lf 811075) (lf 125909316706469)) (node (node (lf 10403094675) (lf 3482023) (lf 10403094675) (lf 10403094675)) (lf 32438747504683) (lf 1679555) (lf 9224444023324234498218)) (node (node (lf 119307280507017) (lf 13087473688) (lf 119307280507017) (lf 119307280507017)) (lf 132503030849705) (lf 12544200348022960848916) (lf 16577781943)) (node (node (lf 10805829787) (lf 12080242740) (lf 10805829787) (lf 10805829787)) (lf 105016045559979) (lf 53332555767837) (lf 3178761))) (node (node (node (lf 24740957921293) (lf 3342667) (lf 24740957921293) (lf 24740957921293)) (node (lf 125906229436549) (lf 1966287) (lf 125906229436549) (lf 125906229436549)) (lf 97926681115943859833552900) (lf 131407143526599)) (node (node (lf 46732801187861) (lf 3506557) (lf 46732801187861) (lf 46732801187861)) (lf 1053944579064430763) (lf 100344827939109294114897932) (lf 139104396091621)) (node (node (lf 10404369013426501148690) (lf 105563585773596) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 3959857203) (lf 1540279456575832086) (lf 16846119099)) (node (node (lf 35736342732817) (lf 116560447045686) (lf 35736342732817) (lf 35736342732817)) (lf 103916399599773) (lf 139103053717709) (lf 3227927)))) (node (node (node (node (lf 1089541) (lf 3195179) (lf 1089541) (lf 1089541)) (node (lf 123708011454617) (lf 12885450816) (lf 123708011454617) (lf 123708011454617)) (lf 4228341815) (lf 12986944728738600452128)) (node (node (lf 927837191354318982) (lf 3318163) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 127005338427555) (lf 16108011622) (lf 127005338427555) (lf 127005338427555)) (lf 44535120453701) (lf 136904835915977)) (node (node (lf 7822230218758660702340) (lf 12483354682) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 3154468903) (lf 53331750363153) (lf 1076488969238724782)) (node (node (lf 10478164982626875817996) (lf 13892911144) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 3691307031) (lf 136904298930377) (lf 16980582641))) (node (node (node (lf 73735) (lf 3178809) (lf 73735) (lf 73735)) (node (lf 1351717) (lf 14228676692) (lf 1351717) (lf 1351717)) (lf 4362592289) (lf 15772475619)) (node (node (lf 14026940553) (lf 3424615) (lf 14026940553) (lf 14026940553)) (lf 97318121824421) (lf 128107668906181) (lf 1925227)) (node (node (lf 1677910037) (lf 2031623) (lf 1677910037) (lf 1677910037)) (lf 26941189365801) (lf 5704933395) (lf 811059)) (node (node (lf 8117414155484147122316) (lf 123156845821996) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 4362526745) (lf 14698569883) (lf 3187075))) (node (node (node (lf 92919001325701) (lf 3178821) (lf 92919001325701) (lf 92919001325701)) (node (lf 125905424130211) (lf 126457259802696) (lf 125905424130211) (lf 125905424130211)) (lf 1859779) (lf 1062977070778040516)) (node (node (lf 1220629) (lf 3473779) (lf 1220629) (lf 1220629)) (lf 58827831861283) (lf 1925327) (lf 68726792478765)) (node (node (lf 7969714099905612644488) (lf 116558433779736) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 132503030833321) (lf 117112149942421) (lf 136905708339416)) (node (node (lf 12819095707) (lf 125356405981236) (lf 12819095707) (lf 12819095707)) (lf 855787295844155546) (lf 68725718556749) (lf 3195149))) (node (node (node (lf 86321394720901) (lf 3211601) (lf 86321394720901) (lf 86321394720901)) (node (lf 8412526037914533249156) (lf 16913129596) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 117111478853765) (lf 9076843046387410583718)) (node (node (lf 99516071190675) (lf 3408255) (lf 99516071190675) (lf 99516071190675)) (lf 59926672416781) (lf 14832738501) (lf 139104396091565)) (node (node (lf 102814874558611) (lf 116558702215196) (lf 102814874558611) (lf 102814874558611)) (lf 3959840803) (lf 6510288981) (lf 208915598884972)) (node (node (lf 53328528744465) (lf 16107618358) (lf 53328528744465) (lf 53328528744465)) (lf 139101174472885) (lf 9298167940976811344076) (lf 3490073))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3326235) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88521357631641) (lf 13087752250) (lf 88521357631641) (lf 88521357631641)) (lf 139100905971869) (lf 6510338079)) (node (node (lf 918828891648401540) (lf 3473749) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 56628003282983) (lf 16644735060) (lf 56628003282983) (lf 56628003282983)) (lf 8412670172896167502018) (lf 57731273498665)) (node (node (lf 86321931657349) (lf 10200743943) (lf 86321931657349) (lf 86321931657349)) (lf 130303739076749) (lf 1695823) (lf 9298240007368016167116)) (node (node (lf 120409073901723) (lf 16644276252) (lf 120409073901723) (lf 120409073901723)) (lf 3557072917) (lf 5973286937) (lf 16980484317))) (node (node (node (lf 4630814725) (lf 3309873) (lf 4630814725) (lf 4630814725)) (node (lf 1335331) (lf 116561118134336) (lf 1335331) (lf 1335331)) (lf 106115691405495) (lf 15101206689)) (node (node (lf 2214731785) (lf 3490145) (lf 2214731785) (lf 2214731785)) (node (lf 8486322024707295297670) (lf 16913465468) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 57729796874309) (lf 132506789388457)) (node (node (lf 3691175955) (lf 1695751) (lf 3691175955) (lf 3691175955)) (lf 11879702695) (lf 123709085556881) (lf 16175177961)) (node (node (lf 121506840682651) (lf 16107503656) (lf 121506840682651) (lf 121506840682651)) (lf 135801968320663) (lf 1008925627771322520) (lf 16980385985))) (node (node (node (lf 1237127) (lf 3359035) (lf 1237127) (lf 1237127)) (node (lf 29140078370853) (lf 15436636262) (lf 29140078370853) (lf 29140078370853)) (lf 12953575585) (lf 59930162274341)) (node (node (lf 1204243) (lf 3457387) (lf 1204243) (lf 1204243)) (lf 792726454291169416) (lf 7969930299079227113608) (lf 7181459499)) (node (node (lf 2214797321) (lf 92369177608216) (lf 2214797321) (lf 2214797321)) (lf 35737416572945) (lf 14698569875) (lf 2023635)) (node (node (lf 6375612447) (lf 138550008840236) (lf 6375612447) (lf 6375612447)) (lf 4362412057) (lf 68725987057755) (lf 3326211))) (node (node (node (lf 110512261177481) (lf 3457353) (lf 110512261177481) (lf 110512261177481)) (node (lf 95119098552453) (lf 14228774996) (lf 95119098552453) (lf 95119098552453)) (lf 55531042054213) (lf 1892455)) (node (node (lf 46732801122323) (lf 3187075) (lf 46732801122323) (lf 46732801122323)) (lf 102815948431523) (lf 1679437) (lf 13429720636300764741676)) (node (node (lf 1269787) (lf 16644243480) (lf 1269787) (lf 1269787)) (lf 132504104607913) (lf 990910679573217428) (lf 8389615675)) (node (node (lf 18144022470681) (lf 102266795671606) (lf 18144022470681) (lf 18144022470681)) (lf 106115557187765) (lf 139103053766869) (lf 3293455)))) (node (node (node (node (lf 1597573) (lf 3178785) (lf 1597573) (lf 1597573)) (node (lf 88521223381137) (lf 116560715481146) (lf 88521223381137) (lf 88521223381137)) (lf 9298010295745849426076) (lf 123160269373646)) (node (node (lf 9961593105864873607174) (lf 3408215) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 96218610196643) (lf 16107962464) (lf 96218610196643) (lf 96218610196643)) (lf 1630279) (lf 132506789404901)) (node (node (lf 117108257235077) (lf 11275395112) (lf 117108257235077) (lf 117108257235077)) (lf 8707709976289488486540) (lf 909391) (lf 7449927727)) (node (node (lf 981886983952621714) (lf 100066832859176) (lf 981886983952621714) (lf 981886983952621714)) (lf 12617949332) (lf 53332287234073) (lf 8255299647))) (node (node (node (lf 10000375941) (lf 3473717) (lf 10000375941) (lf 10000375941)) (node (lf 87650737709102135901454371) (lf 16107700288) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115691372703) (lf 7181475939)) (node (node (lf 82209907429036952849055752) (lf 3391845) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3288670247) (lf 99135754527523827993837576) (lf 136905372803273)) (node (node (lf 100615582834835) (lf 15033171975) (lf 100615582834835) (lf 100615582834835)) (lf 12819226795) (lf 132506252353681) (lf 16175145137)) (node (node (lf 121506572230797) (lf 100067101294636) (lf 121506572230797) (lf 121506572230797)) (lf 135252212498582) (lf 6376104027) (lf 16175079617))) (node (node (node (lf 40134926016521) (lf 3211583) (lf 40134926016521) (lf 40134926016521)) (node (lf 29140078338053) (lf 2031811) (lf 29140078338053) (lf 29140078338053)) (lf 565315) (lf 13134568224772871192612)) (node (node (lf 3422740499) (lf 3285391) (lf 3422740499) (lf 3422740499)) (lf 1044931881915957384) (lf 8560262142083443753096) (lf 16846282987)) (node (node (lf 119307280507029) (lf 102264782405656) (lf 119307280507029) (lf 119307280507029)) (lf 106114751783085) (lf 12544200349672429731908) (lf 137455464104146)) (node (node (lf 4228112407) (lf 12080144436) (lf 4228112407) (lf 4228112407)) (lf 11585104751532957909034) (lf 68725718605853) (lf 3514795))) (node (node (node (lf 7379454313395251101828) (lf 3244363) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 125905424130181) (lf 15435874383) (lf 125905424130181) (lf 125905424130181)) (lf 55530505150469) (lf 13208364209916567371846)) (node (node (lf 46732801155093) (lf 3416479) (lf 46732801155093) (lf 46732801155093)) (lf 129205167055019) (lf 5167947789) (lf 139104127639781)) (node (node (lf 50029725442067) (lf 98966515908636) (lf 50029725442067) (lf 50029725442067)) (lf 8855301943827497320592) (lf 6376071239) (lf 8255266875)) (node (node (lf 53330676293663) (lf 109963377180726) (lf 53330676293663) (lf 53330676293663)) (lf 103916399665325) (lf 139103322218709) (lf 3227925)))) (node (node (node (node (lf 1597587) (lf 3227943) (lf 1597587) (lf 1597587)) (node (lf 123708011454621) (lf 16107651130) (lf 123708011454621) (lf 123708011454621)) (lf 4362592311) (lf 53332689952801)) (node (node (lf 1433759) (lf 3539287) (lf 1433759) (lf 1433759)) (node (lf 127005338443943) (lf 16107995236) (lf 127005338443943) (lf 127005338443943)) (lf 8486430125394151096454) (lf 136905372803303)) (node (node (lf 117110136348821) (lf 12214255623) (lf 117110136348821) (lf 117110136348821)) (lf 3288719399) (lf 1958095) (lf 1080995317913796814)) (node (node (lf 51129237069845) (lf 13087604776) (lf 51129237069845) (lf 51129237069845)) (lf 1499191) (lf 136903762026697) (lf 210014908956734))) (node (node (node (lf 13221666949) (lf 3424567) (lf 13221666949) (lf 13221666949)) (node (lf 11476983971) (lf 1695811) (lf 11476983971) (lf 11476983971)) (lf 864796144030826654) (lf 15504023779)) (node (node (lf 14026940557) (lf 3539301) (lf 14026940557) (lf 14026940557)) (lf 7046832169) (lf 119310502125705) (lf 9150666052579048063176)) (node (node (lf 819742003734659206) (lf 15436144742) (lf 819742003734659206) (lf 819742003734659206)) (lf 16040583343) (lf 1728595) (lf 1007699)) (node (node (lf 8117288054694580748428) (lf 109962706092076) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 3691421737) (lf 16846135515) (lf 138554573062336))) (node (node (node (lf 79791760605864921497911300) (lf 3408193) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 88255274378863047984037892) (lf 116561655005256) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1614019) (lf 130307766132901)) (node (node (lf 10403111059) (lf 3359091) (lf 10403111059) (lf 10403111059)) (lf 32438613270563) (lf 1794253) (lf 1941613)) (node (node (lf 88520954912905) (lf 109961363914776) (lf 88520954912905) (lf 88520954912905)) (lf 132504104607919) (lf 12544200349672429617172) (lf 136356019617974)) (node (node (lf 10805829783) (lf 13893009460) (lf 10805829783) (lf 10805829783)) (lf 138001528627387) (lf 68725987057741) (lf 3227913))) (node (node (node (lf 24740957888517) (lf 3457357) (lf 24740957888517) (lf 24740957888517)) (node (lf 6641602578041397330052) (lf 2031695) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 117111747322053) (lf 9076870068535266394310)) (node (node (lf 46732801122309) (lf 3539325) (lf 46732801122309) (lf 46732801122309)) (lf 1053944579064422562) (lf 14027432133) (lf 132507057823949)) (node (node (lf 87421711769747) (lf 13087506460) (lf 87421711769747) (lf 87421711769747)) (lf 3557187619) (lf 1540282755513368598) (lf 1135045110511911098)) (node (node (lf 53328528777233) (lf 123157516910646) (lf 53328528777233) (lf 53328528777233)) (lf 139100906021021) (lf 121510330736797) (lf 3277079)))) (node (node (node (node (lf 1409359877) (lf 3326251) (lf 1409359877) (lf 1409359877)) (node (lf 8265006124671624773784) (lf 13087801408) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 4228341807) (lf 12986944728738332016672)) (node (node (lf 1187857) (lf 3375457) (lf 1187857) (lf 1187857)) (node (lf 127005875298467) (lf 16644882534) (lf 127005875298467) (lf 127005875298467)) (lf 57729259987013) (lf 136904835915945)) (node (node (lf 7822230220957683957892) (lf 12885426183) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 7449468971) (lf 12396576851988690042896) (lf 16175194349)) (node (node (lf 10478164982626875768844) (lf 116559507521576) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 11437260579116744491030) (lf 123709622395033) (lf 16980582625))) (node (node (node (lf 188423) (lf 3211577) (lf 188423) (lf 188423)) (node (lf 55528088969251) (lf 15033172035) (lf 55528088969251) (lf 55528088969251)) (lf 4362477601) (lf 15504007331)) (node (node (lf 11879587985) (lf 3457383) (lf 11879587985) (lf 11879587985)) (lf 92919941079177) (lf 119310502109321) (lf 7449976939)) (node (node (lf 2214797335) (lf 2031751) (lf 2214797335) (lf 2214797335)) (lf 35737416622125) (lf 745555) (lf 679987)) (node (node (lf 8117414157133615890572) (lf 125355869110316) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 3691323417) (lf 16846119067) (lf 3195139))) (node (node (node (lf 110511187370117) (lf 3227975) (lf 110511187370117) (lf 110511187370117)) (node (lf 99517413499043) (lf 16107765832) (lf 99517413499043) (lf 99517413499043)) (lf 1613893) (lf 1062977070778040484)) (node (node (lf 15944596496403) (lf 3506547) (lf 15944596496403) (lf 15944596496403)) (lf 10994736874783114616866) (lf 1794243) (lf 68726792429645)) (node (node (lf 972865490711134356) (lf 123155503644696) (lf 972865490711134356) (lf 972865490711134356)) (lf 106114751766673) (lf 121510599237829) (lf 2056315)) (node (node (lf 12819095703) (lf 126455917625396) (lf 12819095703) (lf 12819095703)) (lf 1126004373065261226) (lf 68725718556701) (lf 3162383))) (node (node (node (lf 95117487743109) (lf 3342673) (lf 95117487743109) (lf 95117487743109)) (node (lf 8412526040113556504708) (lf 123159530176596) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 125907571875973) (lf 9076870068535266164902)) (node (node (lf 117108257235091) (lf 3441023) (lf 117108257235091) (lf 117108257235091)) (lf 11068532859376786292772) (lf 15906480325) (lf 132507057627309)) (node (node (lf 120407060603027) (lf 123155772080156) (lf 120407060603027) (lf 120407060603027)) (lf 3959840787) (lf 5973385289) (lf 208915598884956)) (node (node (lf 53330676293657) (lf 16644489270) (lf 53330676293657) (lf 53330676293657)) (lf 106115557073053) (lf 9298167940976811278492) (lf 3522841))))) (node (node (node (node (node (lf 1106053) (lf 3490077) (lf 1106053) (lf 1106053)) (node (lf 106113677910173) (lf 109963645616186) (lf 106113677910173) (lf 106113677910173)) (lf 139100905906333) (lf 778331)) (node (node (lf 918828892453732493) (lf 3490133) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 56628540153895) (lf 138552693194836) (lf 56628540153895) (lf 56628540153895)) (lf 7822338331541218279556) (lf 57731273269289)) (node (node (lf 99516339658901) (lf 10201653272) (lf 99516339658901) (lf 99516339658901)) (lf 6936768500368374268044) (lf 663631) (lf 9298226494919463764140)) (node (node (lf 120409073868947) (lf 138548935098396) (lf 120409073868947) (lf 120409073868947)) (lf 1387137825643986964) (lf 53332287332425) (lf 16980484285))) (node (node (node (lf 10000343173) (lf 3375413) (lf 10000343173) (lf 10000343173)) (node (lf 2886000675) (lf 123158187999296) (lf 2886000675) (lf 2886000675)) (lf 106115691405487) (lf 8302034753247350751392)) (node (node (lf 5435957257) (lf 3514795) (lf 5435957257) (lf 5435957257)) (lf 1384489) (lf 57730333745221) (lf 136904835899593)) (node (node (lf 3691241495) (lf 1695879) (lf 3691241495) (lf 3691241495)) (lf 12819243183) (lf 132506252353737) (lf 16175177937)) (node (node (lf 86322065875085) (lf 16644374568) (lf 86322065875085) (lf 86322065875085)) (lf 104465886920854) (lf 1117015867454554264) (lf 16712081633))) (node (node (node (lf 1368199) (lf 3391803) (lf 1368199) (lf 1368199)) (node (lf 55528357437477) (lf 1966147) (lf 55528357437477) (lf 55528357437477)) (lf 12953559217) (lf 13134568226422340206660)) (node (node (lf 1543675923) (lf 3309933) (lf 1543675923) (lf 1543675923)) (lf 1044931881915957412) (lf 8560226109437932765320) (lf 109412288176133265261609002)) (node (node (lf 84628054144109948558278664) (lf 94568200896536) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 11215841098488869093392) (lf 981901281160872082) (lf 2056419)) (node (node (lf 2080595991) (lf 100067638165556) (lf 2080595991) (lf 2080595991)) (lf 1405158271735988264) (lf 53332555816989) (lf 3350935))) (node (node (node (lf 110512261243017) (lf 3490121) (lf 110512261243017) (lf 110512261243017)) (node (lf 125905692598437) (lf 15033172047) (lf 125905692598437) (lf 125905692598437)) (lf 46734143692805) (lf 61029942616163)) (node (node (lf 15944596496389) (lf 3219847) (lf 15944596496389) (lf 15944596496389)) (lf 129205167038635) (lf 5436448837) (lf 132507057873125)) (node (node (lf 17044376608787) (lf 138548666662936) (lf 17044376608787) (lf 17044376608787)) (lf 132503030800529) (lf 972894631594852500) (lf 1007723)) (node (node (lf 53328528793629) (lf 105565330604086) (lf 53328528793629) (lf 53328528793629)) (lf 106115557187757) (lf 121510733455517) (lf 3326223)))) (node (node (node (node (lf 1204359) (lf 3359011) (lf 1204359) (lf 1204359)) (node (lf 106113677893785) (lf 123157785346106) (lf 106113677893785) (lf 106113677893785)) (lf 9298023808193998979228) (lf 123160269275294)) (node (node (lf 1302673) (lf 3424599) (lf 1302673) (lf 1302673)) (node (lf 100616656707747) (lf 16644833376) (lf 100616656707747) (lf 100616656707747)) (lf 6912811079) (lf 136904835916005)) (node (node (lf 117110136316053) (lf 11543830572) (lf 117110136316053) (lf 117110136316053)) (lf 8707709974640019669132) (lf 1712335) (lf 13503516619794991923246)) (node (node (lf 1286173) (lf 102265856147496) (lf 1286173) (lf 1286173)) (lf 12148048020) (lf 123709622493385) (lf 7449862207))) (node (node (node (lf 11074117765) (lf 3506485) (lf 11074117765) (lf 11074117765)) (node (lf 11208532131) (lf 16644571200) (lf 11208532131) (lf 11208532131)) (lf 105015911309487) (lf 6778806307)) (node (node (lf 9731940489) (lf 3424613) (lf 9731940489) (lf 9731940489)) (lf 57727649128487) (lf 99135754527527676485877768) (lf 136905372803241)) (node (node (lf 100615985504407) (lf 15033491552) (lf 100615985504407) (lf 100615985504407)) (lf 16040452267) (lf 8855446076609906966728) (lf 16174948529)) (node (node (lf 121508719763613) (lf 102266124582956) (lf 121508719763613) (lf 121508719763613)) (lf 1107989974220062870) (lf 6376087579) (lf 138555110064352))) (node (node (node (lf 40134926082057) (lf 3277119) (lf 40134926082057) (lf 40134926082057)) (node (lf 55528894341157) (lf 16912449603) (lf 55528894341157) (lf 55528894341157)) (lf 581699) (lf 13134568226422339960868)) (node (node (lf 3422773267) (lf 3309935) (lf 3422773267) (lf 3422773267)) (lf 1044931881915941000) (lf 12175328519692063703106) (lf 16040943787)) (node (node (lf 88520954929289) (lf 105563317338136) (lf 88520954929289) (lf 88520954929289)) (lf 132503030849709) (lf 12544200349672429731860) (lf 16712130791)) (node (node (lf 6375596055) (lf 13087703092) (lf 6375596055) (lf 6375596055)) (lf 11585104751532957909018) (lf 53332555767885) (lf 3547567))) (node (node (node (lf 7379454317793297612932) (lf 3260747) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 99517413499013) (lf 15436734566) (lf 99517413499013) (lf 99517413499013)) (lf 55531042021381) (lf 13208337187768711561254)) (node (node (lf 29139004465157) (lf 3441021) (lf 29139004465157) (lf 29139004465157)) (lf 129205167022243) (lf 7315628109) (lf 130307900350637)) (node (node (lf 50031738724379) (lf 100066027552796) (lf 50031738724379) (lf 50031738724379)) (lf 8855301943827497287824) (lf 1540282755513466950) (lf 16980598971)) (node (node (lf 35736342732825) (lf 12214460470) (lf 35736342732825) (lf 35736342732825)) (lf 103916399665309) (lf 123709890928797) (lf 3162391)))) (node (node (node (node (lf 1597603) (lf 3309863) (lf 1597603) (lf 1597603)) (node (lf 106113677861009) (lf 16644522042) (lf 106113677861009) (lf 106113677861009)) (lf 4362592303) (lf 12986944728738600517712)) (node (node (lf 1695903) (lf 3359067) (lf 1695903) (lf 1695903)) (node (lf 127005875314855) (lf 16644866148) (lf 127005875314855) (lf 127005875314855)) (lf 1035941177349128326) (lf 132506789404873)) (node (node (lf 117110136283269) (lf 12214919222) (lf 117110136283269) (lf 117110136283269)) (lf 4228259887) (lf 1712209) (lf 1080995317913600174)) (node (node (lf 51129505521685) (lf 109962437656616) (lf 51129505521685) (lf 51129505521685)) (lf 3691405335) (lf 119311307448473) (lf 210014103650366))) (node (node (node (lf 13221798021) (lf 3506487) (lf 13221798021) (lf 13221798021)) (node (lf 15235080355) (lf 1695939) (lf 15235080355) (lf 15235080355)) (lf 1581121) (lf 15772459235)) (node (node (lf 10805715081) (lf 3359079) (lf 10805715081) (lf 10805715081)) (lf 7046766601) (lf 128106595147913) (lf 8855486620552901755048)) (node (node (lf 1253401) (lf 1966087) (lf 1253401) (lf 1253401)) (lf 8781505959783715651750) (lf 696403) (lf 1007667)) (node (node (lf 8117414157133615939732) (lf 13892943916) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 3691421721) (lf 14832853147) (lf 136355549806784))) (node (node (node (lf 84122371432581) (lf 3522881) (lf 84122371432581) (lf 84122371432581)) (node (lf 95119098552483) (lf 123158724870216) (lf 95119098552483) (lf 95119098552483)) (lf 1630403) (lf 128108474179749)) (node (node (lf 14161207443) (lf 3391859) (lf 14161207443) (lf 14161207443)) (lf 58826892337187) (lf 1925325) (lf 68726792478821)) (node (node (lf 119307280490633) (lf 10201194520) (lf 119307280490633) (lf 119307280490633)) (lf 106114751766697) (lf 119311307530437) (lf 16712130777)) (node (node (lf 12819112095) (lf 116560312827956) (lf 12819112095) (lf 12819112095)) (lf 105015911211163) (lf 53332555702301) (lf 3326217))) (node (node (node (lf 42334217805837) (lf 3490125) (lf 42334217805837) (lf 42334217805837)) (node (lf 8412526040113757855906) (lf 2031823) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 125907840344261) (lf 9076870068535266394278)) (node (node (lf 83418980732527781374738436) (lf 3359103) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1417261) (lf 14832771277) (lf 132507057823917)) (node (node (lf 102815008792731) (lf 109961632350236) (lf 102815008792731) (lf 102815008792731)) (lf 3557187603) (lf 1540282755110715414) (lf 2072701)) (node (node (lf 53330676293661) (lf 125356540198966) (lf 53330676293661) (lf 53330676293661)) (lf 106115557138605) (lf 139103053717661) (lf 3326231)))) (node (node (node (node (lf 1409392645) (lf 3457325) (lf 1409392645) (lf 1409392645)) (node (lf 8265006124671624773776) (lf 109964048269376) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 4228341791) (lf 12986944727638820388896)) (node (node (lf 1140957193) (lf 3408225) (lf 1140957193) (lf 1140957193)) (node (lf 127005875364007) (lf 138553901154406) (lf 127005875364007) (lf 127005875364007)) (lf 40136939708425) (lf 128108608430249)) (node (node (lf 1237015) (lf 12886007872) (lf 1237015) (lf 1237015)) (lf 7449468967) (lf 12396644407632502292496) (lf 16175194345)) (node (node (lf 88521223397525) (lf 123156577386536) (lf 88521223397525) (lf 88521223397525)) (lf 105015642742935) (lf 136904298930329) (lf 16980582593))) (node (node (node (lf 319495) (lf 3227961) (lf 319495) (lf 319495)) (node (lf 29140078338083) (lf 15033983072) (lf 29140078338083) (lf 29140078338083)) (lf 1441187619047604256) (lf 15772442787)) (node (node (lf 14027071633) (lf 3506535) (lf 14027071633) (lf 14027071633)) (lf 128104447402149) (lf 128106595131529) (lf 7315742819)) (node (node (lf 1677910025) (lf 16912449543) (lf 1677910025) (lf 1677910025)) (lf 35737416605737) (lf 679955) (lf 1666398938913718322)) (node (node (lf 1302559) (lf 126455380754476) (lf 1302559) (lf 1302559)) (lf 4362510377) (lf 9224371956933029675162) (lf 3227907))) (node (node (node (lf 110512261111941) (lf 3375433) (lf 110512261111941) (lf 110512261111941)) (node (lf 125905692565667) (lf 16644636744) (lf 125905692565667) (lf 125905692565667)) (lf 46734412161093) (lf 1044961022799544484)) (node (node (lf 46730922074131) (lf 3539315) (lf 46730922074131) (lf 46730922074131)) (lf 10994736881380318601250) (lf 1925315) (lf 68726792429613)) (node (node (lf 972861642219094152) (lf 125354526933016) (lf 972861642219094152) (lf 972861642219094152)) (lf 132504104607917) (lf 119311307415701) (lf 1024123)) (node (node (lf 14966579351) (lf 16107601972) (lf 14966579351) (lf 14966579351)) (lf 1126004373065261210) (lf 68725718491165) (lf 3211535))) (node (node (node (lf 95118293082253) (lf 3375445) (lf 95118293082253) (lf 95118293082253)) (node (lf 8412526040113757855876) (lf 125358553464916) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 125908377247941) (lf 9076870067985174806694)) (node (node (lf 99516339626131) (lf 3473791) (lf 99516339626131) (lf 99516339626131)) (lf 11068532859376786243596) (lf 13758931085) (lf 139104127590605)) (node (node (lf 120409073885339) (lf 125354795368476) (lf 120409073885339) (lf 120409073885339)) (lf 1482805) (lf 5973385241) (lf 1711436586065690716)) (node (node (lf 53330676293649) (lf 138550679928886) (lf 53330676293649) (lf 53330676293649)) (lf 139101174472861) (lf 6510338139) (lf 3195163))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12ba5a8c3ad07560cc45a84c55874e0af41c74c53988631465ea877c989f1dc413f47378e6e1cec3c08c4d8ffa1922625c3ef071531262d086b3188f019c2644c458c6218cc55a4c438ba2153a620c7350a9d2cae2328b2a987f1e0461ecbd50a9d30ee1478b109873123c3374b6788962d561ae834d013522c63bc87fd96ce22c23fdcb550ff51f3e3e787fc8fbf1f7c0464c37821e0e3261ac115071930ce2b4845d095930c6041830e90f31474046887911ca1f72617c857087d0bce19182f2985b0a5c1d44ac18e82004c0688ac1075a0cc41d54c2b81a20e32614c26b0715309e346865c984b047c20883aa90db21b42674c2385a20f32595c62b0c8d235631585370aa22cac43f88f911a930862d0875a982f035460b4c1f8c961ce42a84c1b8b0e306a60ec4651679306e23285549833099c32e4899829e0b12437c28f07511f0e44c84cf0f8621ba60bc1d9031930563c087330c912b865ff826d0596197432f84fd0056121a105c20b15c1304e22083d3081530463af86030ba2303e3ca8c0d97461df2604c74d07c615046044c0b87ba0f6c3b98c0983b20622445c8f9111509fe21283de84ef09dc005827e980f0f941c5484f8fc623344274c058d52300e13682ca8fd7001407b87b911ca1faa600c63508f21a4432f4bff84da120c32f4bfd8e2218ec33a4bfb81fa15925fcc12f01352fde366874c97eb0d4c04d4bf38dce18dc32d4bf1821a159a5f7c05d08f613225f6c36906aa026a434c0bd0652026a3ddc7bb10d2133a5f5c8e70f792fa624b869f09252f9e3af877a97cb0dcc1c38acb0ef5088e3648717066a0cbc1ee421d843a023c1114be38a6e15c25f0c4ad014e12a25efc76b07992f7639b879497b727841248a9697b31d043ad4bd786660ca41664bd591de220e471888296e307545b84391821e0e425e9c7370ef9201e403809b17a305dc21883de900f0b8c4034bcf86620b325e6c4790cb52f2e0bd8b20979318e432e4bc78dbe207a5e2c86b099d201e21783dc8f9b1f344034bc38862026a5e0caa7177f2e644a54bbd8b2a1d6a440c26b071d1f263e488810aa12eee12b82c48fa31f4442283ce97730b941f04bb782ee10c45b747c78fee133c3e3887296b7109c5ad4bb58c061e525d9c34b01352ec61ee81a907c52ebe3b588f78c061f4447b8794975b0a4c21783a697571ac45504b6196c2289a0adc5970212056a5d4c4790ad52e9e3a58564974b180c3bc879517472bf44744ba1859a08bc1674b9f884a0eaa5cec6b317312e6e149809a97331d443ad4b9784b60b2a5bbc04916ed2e5631a865a972709745c34b918daa1cc25c7c6f30cb92e361318b8b86b60b3a5c4c29705952e1e201838a970b1d7c36f877a9707150c2b34b81958619ba5bfc7650ef92df62bc8b3c96f70d6c5504b799586192a5bbc75b16eb1d3c24b4b738e8619725b8c625043d2dbe1d58b6d8e820f7a5b5c4790e86197a5b4c7a912c5207e17f881f0ef52d9e46988f096cb11e432f42c984ae0d2c14682c896c70a3c1d64b618f3a28c25afc01916bb115422b84c8905b20b43254b5b8852026a5acc8b111a622125a7c293169d2d5e14783a696ab229c4794b53864e2d460eb809a969f10ac1d34b4d86a20a4c1664b4b8a1e144426548098f9e202240fc8f111a6207a5a4c351013522b647688ac968f0b3c166822f04f92d1612c838a96870d945504b418a82159259fc4cb099213d424547cb8f962282591c74b0c722c8c2b34b3d8a6e154259dc5dd0f012ce63f887ff91ce1ffa59bc10316412cd62bc875a96072c0c4404b3381f60e32598c82910a92cbe2cb80fd02bd206e473881a8c17182c2df4b2d8d621acc5504a3b94760062595c5370e7d2ca629384ca964f16842ce8a8e964b16842cb8a84964703f400c4b218a860362457c8e3115d2816502891b00312c7e087859702bd2c76355826b05952bae575843e8fdf23943f74b1b95fa227258cc6030ae12c5e31c865e962b106c3ca4b13811a133c3ef88e710d52c461d483ad03ba04ca587c45d0acd2c363a585570cbd2c2e2f78564914b229c4524b098eb2195c2b34b078b321d6a582c61911d723ac581c8ed113d2c06081838c95d72bac47b48bb91c622ea41cc7cf10712bfe2e981f70c312bf647c88f695f71dbc3a64af98a861d3257bc6030c3120d6471883495eb0a5c1d4867b0cfa18ec19a871695e715c4578c8fd15df238c4474aed8a821d32575c8f910a520c63e7883095d31b543bd4ae78e7e1df446a88f911d12b9607e85430ac92b8e2ee877c95c3086404d4adf91aa1cfa02ac08d00aa1f7447287d295bb04541c84adb80fe0c423f3c08d0f8e1f9a56cc07f01352b5e2ec861895ab01fc0614ad3846a0a92568c6d50f012b3e37b82710cb92b361b3806105992b2e41588ee910f1f344434ac98af22b1e29b854e958b23b44754ac3915622de47c88b6906723e44194ac180320a8c06883ac957f00240098278957b08cc3204abb833a066403a816b02d21f06002808d0f7a239c3ef47bf800a1f043df482d905a2ae646988b090af1f3c42b4ab791da220255ac005099e1efc470886c90571f2c415482991da20a2559c699052e0b32558ca0714222834232854c89bf137c00c4aaf8246160c2b94aad8b8e17fc30c4aab88f2158a554c3b313c12a9e1d983bb1291) (ReplayFast.packedGroup 6 0x258a056c0730a3602b25bac1d901aa04d257ac3f300fe0c1a560c7490ac92af61f98ada94a30d641a58cbe949b0b9412b828f04721d0c1d683a9025e10bc04d806106b20b12522c0fd025a254c0ac8bad00c2026a1a6c42507ce2924225834d16aa04bc5224a4986ae112a522c3a707561d043a983dd05ca0a8a520c2e5198e005a51fc529018528ee3b985be87af0f9c1eb8443061928de31b874c9467018c29580c286eb0dd41bb87be943b27ac661830d09fe15a24f5c50109fa15a24e7c77312460f7a4d9c17708620f6a305c059018506162a08773030a178c305499587ce0d341ae894092eb18bc56f49538a8604ac0c080d892832d6c04d817707b524d63a48566926304d40ac46798cf21d0c33e4923830e1372490c4111023180c63747b988aa15a212ac7b90f7e204443686dd04a9243e18683070dd61bdc00b800d04f524363a98af49213003c560480787e6201a47cc76517c923b62888b76803324e400c48df925e237a46ec94111b9236e48388da91b324f446c48d7922e235a469c91f11a5231648988c491cf24ac51d48c3926a230a460c909118122f649888bc914f2434453489b921e226a44bc923112d238e2888b7489c7249c27144578092115a470c335188921462888abc8e37011c38d44978a22125a249c5110925125628884948a13249c42844918a12113c24844e39242138a00bc01709c5003600684e2802b005427140199492006246fca3f00312376528801891b7254c00c48d9949a006246bc9eb0031234e50e8018918b273c00c48c3948a0062460c975003122f65208018914f265400c489b9366006244bca330031214651b801889bb137400c445788ae006222cc4590031134e269801888ab115400c445b88b60062002c85100092076428881c900b214440247f790a21fda3ebc8510fad133e44d84ce811b226c04648039136200a449c8e1118120fe470883e902b238440a47f391c21fca3f6c8e10fd92176470885c90b3239c5e247bd91ce1ef23edc8e70fb5074642c81d09033216440c482190b22082405c8e31015218e47188628fd323b43f4484791da211a3f0c8a70fc102b645380ac90ef229c4494867914e219a3f2c8d30fc913ce46984f290eb234c45e486591a62192363c8f90d8d16ce47c85b2845b23e4116473f91b61cfa438c8dd0e7d203e46f873e9017236439f47e991ae1cfa363c8c30d8d1f9646286c68b67225c2d944f390ea13ca3f0c87709e5133e43884ce845b203c11641d190160742056c7e9015902363f2808c8f8b1f8404640058f8a0012622c6c90e3a1c5a411c58110452b0600a8ac095c30034570486b8a1a21aa5aec4531889088e28a82229647116c5914b3f96ba2cfa5becb7d1649015601d8054995315fc66a4b7788ae2dda644c205195131d62128c8897df1ac463a4be98b2e2fba5bac45717d12dc605f8b70963b019c58e4289807e0a22094c03d02510a2e01f828a8a3b141c28e4471889a11c2387c50d0e1d11ce226847280a700ec029405180760142248c0410921147e283851e8a43141c2904ad38ea20eaa434c51510d12af622b8b74890f1154243406d808601b2034c04300d101ae021806a8a63143c29845338a1e14ca297c50f0a5d04ce0228132826b011409a471b86562b4a151c04705450a8602382a0854b011c152454788b2151a242c4550909122622a84888e2b145438a47178a2a1c5a38cc5150e31190622d8abc8c23116c32045138a261842307c5130c1d1836289860c892f115c24b449388ae124a367c5150e35125622b849480df010c037432f865e1b3a620cc410ef9335629b81230ae11f8e3f1808c97d700145f587f0909f213c21147bd8f7a0012669c0590589334642388ed11f5333e0e78c6e999b23d45a9c3cf10972164425484591f2211205ec0bd16a5332e1ac809a95bf23e456f434f86c20d3c04d4cc985ca0f72663c77107b91516095854501b12b560318ad4998b11742a6486b899e1c3c43588e71191330e28085030619330661e877c997f026c65ec045008e0e9a65dc06702c532e61f9877105ce0f7265bc249152932d637b8662996706241ef48e58c12181c58948cd85020b323eec7dd0119208e30b849b0add203646688228403023410087dd8fba23944064cb18ebe1df2427c84f01191f8e46687e2995f0d7c1098ad4995b16d42db83de9957180c5074ad58a562b52245c45509153236646848b099932a607c812b02b9329e39c854b0c95329606d815c99470a041634ca18a2a144433e4b9b87560ea40978b9a992312346484c9f825a056264ec0330239326e2088c998e121e4a64bc06702c1325627d84f70985324e216842b0135324622e84c2991f011c024867c991b115422b84c296930d8c5a44c8b80c2030a644c3e907bd321e29b8572990b1b7c54a4c8380520562640c6350ce931fe351865a9807017c6014c7d8e7a0e0c2a846cf8d9e0bc263dc26d0cb931e612b82e5060d31de172823898eb0d9c03282cc98e70e7c1664c7186e60e1a2ffc53d0bfe15ba637c75f0f2931b603f820d03791ee647287b9000931ae03382cc8fab23843ea4c69895215bc633c88b10bd319609181f10ae2223e30c87cb8f96223a631c5a90ad531863b285d90ef921ce43984ce98bf1d6c62ec6ad0f69316e3a2856298b317dc2b24c578a36)) (q (ReplayFast.packedGroup 6 0x388c2e085d91c3e25c429a81090ade15ac22e82aa9c471d7c3be88e911e62bf44528bb51c4310ec30c4e1f8b8217642b2810912e11fce3f981289c0b1d442bc8a150f4e283c3ad86ad1c09387634a875a9c370eb419884329c33184c3da4e178b821df26a2ca0f19d228643af8afd11162e642bc85951956283429b8bb51a8a15c270ac62b1c270e3c11d86490ffa1e0a708c1150ac9383e57885749c1b166c3ad4e0b8bb232c258bc6a1162d38261ad82c69be337542ba4c998c562ae2322c80f15be20c443f88e9070e154c3228780906f2bf464c4835906e20d443b88fd1be12e1e1318b869c0f0ea41d68411023e2bcc3cb4def9a2a37bc32d4e058b02281a701c4050719380657e8d4296072c0c2a64dfb8ece37ea6ffc5370add37f63b48d429bf71da45894df98ed22ed26fbc107071937d608685670056057a5f8c47b17e137ce39c864c9a6309246984df18ae21cd45da4def806e121a155c6830c560aaa6f6cab70a9d0aae4468891115a219443a864b095a0aac33748bb8cda22fc45d887711fa15bc39a8d429bd7174c6f4c5370a9e15bc6f3cab71119379650986951429378e3d38a1496b32d642a64de18d5e2852558c5370a92281c2be8ab09bbf1ab450a4ddd8206045c5024ddb8c7209845b24dd987f630a26ebc65d0cc61d0c2af875a9bab21dc45f4dd3875a345c5694dd184d209645024dcf8f120e32451c8651145373631a867a971f1a945c74dcb8b2e159a6e4c3e307ba0fa40c44d838d661d6a61ec0eb0bba30f46c14d4b99fa0efc6a54bf5865608d4178436786ce2fd26e3c26307da0e2a3edc199033a072403c87db0fbd37162e981f10b122bdc2e980eb113e370e55b8d989b83149c2664dbf8bde04242b24dbd926a13ec5604bf999260ea41d5829f17f1362e36c8d8a9b7714f429f8ab485df0bbc11c4db98e7a15ba6dbc4790cbe36be3a585669aab10041c6838b04ba361255ccd250dbe2ae4478877a9a6b222c57e856f1a6a1e42653c5870ba21df447788af110623a42328689183636bc6d2854d0dba1b5c39e853b194e21cc6aa824b0009155607585dd0aaa360a692c6df1a4904e647988a511de220c474888b0b1204e26dac3f9071936ce3a7867b0cea36c619982a09b5f11943448dad8c8e1ce42a64dab8c722b3a6d4c3cf0196369e1e683cf0d8205c440288729b4b14e42e48da39b221df26d0c6a70b362e626cfc57f0ba21de46cec8e911de23cc4458883114a04e259ec57f1679365e2008d969b370ef41e289e69b3315fc56341e582d207940cc41398ba214dc3018c430ae204e430c4d958ba21de44778883115e36526cbc38b071a00cc12e8d1a9b2b0e2c1c6823b01b6192439c8c429ab30e2c1c6826f04ba35626c9c5891885155647788830aa9364647788830a9935ce5338d729b1f18d45674d8d8a7615426c5c62d1a4936260e081cf0c312326464870e9b0f17644bd4d85822203fc4734d838eca2b8a6c0c31910d535fe39c866e9afb21b431787be9af7206c3ef4d798d2e35de3a9863d053a19da56dcadb0895231e20d87928dcb1b9426788c69aeb24dc5238b129ae724b451e8b129ae3260c20089c08f8725f420089ba8bc31f0c2f04d6f838e0f3a6b6c97d01fe044446f4d6b8a0e142c30b4d6988a211342a6423d8c5e08f256dcadb1925359e31c86609acb29ec00b800d002a237267fcd6519fd358e37d87031ac5359637986ff1ac729cc00b800d002a006267fca9514d61be400b800d19fd358608f83aa847b08f43244d5f81fe04445024d5d81fe044446d497588b2116c3a6447190e61eec002885b06f625d42384d5b8a0e142c30e44eb8a9e13ac2a847a58f4a1e8c5464d5981fe00622d6c5390b5a153a0e2c1c3038a1e526abc50d0a161e4263fc76b0c0a31fa6aac23d0c5e329c56f4d4b9336352a6a9c8ff10ea19b26a8c80b11f9353e13783929a9b1e6c4d24d4b801a005c00a88a69a931dac56f4d078b36341a6a3c0ff11b9351608f841115a530ae1d483ad162211046154d438c061e426a0c11f075934fe31686489a7b14e42e1854e98ff107c3ca447788ee31fa69dca2f1a731e8c550436f812a023c1b74d378f362a0a3ecc7bb0fb133ee5118cfa99cb00346724d35891a1c2433a4d33882e10643e24d318c561a143244d2f85b22c4a696c4ad0c9622b44304d2b90a634a657e8d278ed6104c5da4cfd93aa33f2692c2470c91348e1d483ad03ba348606881329a3f07f40f7897c9a3b27c400b800d002a235a68dc0ff11a534662c480eb0ba6153a68bc3310545345631a868f0cb9344e33a867b06661c5a688c7911a1f2bc42b74d0d88ca192a685c5c30b9e21ca684c51b0a323402683c69b0eb53416315866e983f1a242328c1e9a0700bc0de4ce1801a3382680c6010c0a2c4a1a0c34100e60bfa67fc015117933f600b8015001a231267dc017002a00344694cf9906a23f45da4cf7805e236267ac11101fe2362679c08d119e1c3a678c25d071533be07f838c99db1dac5da4ceb96ee259a674c79b1429339e3cd898299cb005c00a88c099c70b644354ce1802e005446c4cdf8f3e1e7451347c185a61f0266eccdb14621ea45514cdb8f3e33663cd8a2c99af15ec4ae4cd587720eec4a24cc792ce32fe5bb8964988b1b0c5894be58cbe197427e8486978b0b545ef4b778f36) (ReplayFast.packedGroup 6 0xf0c4a74ccb994226441d9898c99430efc647c3b513cd3106015848a905f265c1df8a1e905720bc415888711de310248cc52909991fe62ee8d988dff0b1c05c82ca89370a5c24d83a90d3a1d6c3fc8297066a19cc33d80490dfd19ce14b869d0ce62464615872305991fe614b869d0cfa323c37fc4930b422c4224dc49b0d3a1d6c14b8ca10012003c00983ad075207743fc867d0cee1bfc31a82cb059a09f41938cca8ff30a5c1d483ad025a077408f800f09361a743ad857919422fdc3d387a90f360d9c559804b1cc61fe44ae8e6f944e0f044ec47f98ff2272c73589e29cdb180c73347f98ff2253c4b38e6b8c0639a60fb8e678ebe39962ec891a8ff307c407481470ff22b141e08e0b1461398e4a18d0792da0f044b94bf787520cd41d680d712322fdc38b4ce58c6a09b412d84570cf530ae02182970d3a328433e867b0e8e18f41d683a912ea077419a80590135126e24d8297075a011434e875b162230840a98493171219ec13482590e8e25d224dc29707520eb40ee80450d3a1d6c650812d1856339416686ff0cfa126c3ec46ff896a124a24dc69d052e0eb40228ca1025a30ac1d480d1071e098c1c68ce5059a09ac11d80d703ba1d6c2bc83d5085e0fc43a6809b0c520194249867d121a1c243d386ff075210441d6811f1a0e259c5488a9914c207c4301879711f624044568877114a15d430e84a10936192a683c75f0f261d7c47d8901158a22946838b850efa17644dd4d0792be2a240f8860315ad1bfe4bf896b130e25f45c28ba30dfd339614b83a9075a07741b3832701a20e3434e890d0866124c1f88d070f6925e64bc8ce49cc31d3c688c69d0eb522ee24785810c0622ec39987391a211bfe3af8d428df30a843a982a28ddb29dc37686ff19c11ba653b86f90dd2338272fc32d066208e272ec26107152b762008adc9afb18b46be43af86c60d44649809b025e0eba723c12d165d31366268b848b9b17347234bf98ea62fe272dc12f02c139660b181d502bd395e14b82cd02c6057c0ea83669c83090c3df4e3d8492193a6c7c68d1b1d38ee2fc86f90f1530661098c189c5f0d941634e2d80f2285a714c2bd098d3066103809a8a0706dc0d985030109029e31a86f71831029605380a50c39387e6bf856e940f2e8c3c9407980f2279450383bb1c5d38161c7802700d5378e19c82cc8ec31d8436d877a9bc3215c44a4ddf83fa16242e8861899d31d3c6834cab8f2a2c6c30c4b0b891e321a558c115161528362e48b12940f2ac45038ddf1c5a25346f18a0c981f04242b54a0d941e01e44f28ce9143228043da8415181e30445064ab1929a38f44c78e3b1562284c34e874f1c821d6a558cab10d5232ac5068c0f142932ae2c086131c512ac603c89e5093233a450c8a110d06378450a8581091e303c50685d11562381443f839b1116321a607c61300f227946748a190b321d6c3a287a91c3e32ac500875f082a303a72ac7630bfe38de71b877c9ca71aa43ad4e518c6a18e41524e4f841e3936084815c9c971d142b34e498b8a391e3b1877c9c8b1df43bd84ef0b8a21b2721c41103c6112a720c59f0b3228342bc8e2999d238a450c4e3f8e9e1a3c3ad4e3d9c5a280403c83b913c938e606d804b02c538de562888c9c4b389430b4e058c8618ac558866f110b21d44424ddd81b6374611d838e9abf23bc4418d989a8b17046584c67915e23bc5f34c53882e10645894b0588ba15a2504c6b31779281629b85d118a5280e63384ac92e314dc0768c4292372c143be49198c761c5a368c009162116be475877c8617009c01982ca80f301e471742f58d960bd204fc1f115ad01e648c894d0ea233a450c843707820f144e4898f013e01e41d683ab051e0a4c502841107160e3c06d8ddd1abe28344b8840b0bba07bc6cc88891106215c40488ef087e06743be8783067201c43ae86d50e9a0c2c36882f480f324644a683c5131e0f044e48ce9143210dc7028a031412047c48d828f140a0e2c1c780db1bba357c0688a0d12e2102c08c85dd03de0bdc00d8d9910fe2224441888b0f9e20244778be3028e06640ce877d0f0616bc03c4a05923225341e2898f052e284c1e089c919d2286411d82bf04c609ac4d78a110dbe18ac6748a1917ce23a447788af0c921a0c50a8a070f4e351248dc91919d228643a8891b16220ea40688411071e098c13589af14221b7c5f388e915fa31bc6f18caa8cfb1a7433e47d9866a10ca278cac50f05027e48c894d078227241e2898f1c7214d46748a19086e24644a68e050ea2246c5018a09023e035c6e88c3b140a0e2c1c78e370036036c0888a0d0a8e25c420585ab0bba07bc17b854f1112220c3e7880911de051c0ce877d0f0601e604f84f100f21d843ec4e399c7238ee6f18a0e9c7324644a683c113920f144c78751075a0a3c71b8a0d075610446748c11143138de2a18ddd1ba20e3a71ac6d717cd37b66f6889e9c6723ac3c14e3197462f9a48ccde3123138be5008e2d8f52285248ccce9143224642cc8a0d0b42281c7028e289c57031c0944e298a6e283c2e88cab0ebe1df447488ef11e6222c4418de5914a208c2a649198ea21d6c48c8de49c4f1de447586169233246450a4e258f9615ba48cc7510eb6283c7028ce9143224645018a090f521ab435786a1140232ac503898f14221d7c2478ca7141a))) (q (q (ReplayFast.packedGroup 6 0x364a345c2a714ce24b453e8eb9151a26ec21c879b067a0d0c54886df170a1d7c47488ef15fa22bc3c987950c0e18243e2808d1126233c6b9868b1a7e1c3a6b9c62b0e1619342358d7298a302a45b48c5105f53b3e1f48c1908953a9635987510eb60a5c16684b50cf22fdc6154c519d4a0f046288cdc9d9b1ea43cf8aa298a33a941e08ca918a1364e54d87a9145531463a88a090782361c75c85d10ebe08ec62885d10b1203b46c9873d105720ac1c349718b12180c4b88ecb9bce2f8a752c7511412275c4ef87a70f361ea44ec89e31396162421c8dc281532da40548cdf9d161ea47514ba588960cdc60c4b618ebe2e92054c6b306723b045b482fb04b209a45b080a9087210f41dd8ecb13e6235c3d3879b0b2a150c4fa89ff19ae160c301875f0b8232aa054cb6105f609ac13482590d660ce47608b69047602a4752859519be234c3cf88dc9d4b28943cf8a8699bf1acc3ad874519ae040c58085c11b9e27fc51887ab07f20f9466f898700f2160c30181f10ed63a92054cca9015215e42ca88e7144a3b3453e40a98eb61d1475c85830152239c5128ecd9c223aea054ccd70b8202a4761ca290f522a52054c6030ebe160c74a81030ace11743be891b11d223bc0f580a9027a222c57e88af0ae215d45da8d5708a21ce429e8041062e19343f386d70dba21ca74ac8d30f52006266bc5650ac6040c22a4b6185f62da42a48e9519ae2d846548d9d1d7132a63d587a714592d862a48cd71952184c3d58b609d2b0eec76587a70f363b0c4ff4d198f3627fa654c54919be32a429b879f13ce180c68c8e9512e5337e66f8a909b3b17443af8d9d0ef93b2e1dd89fa9d930cb41784ec78c06246a762c9d9076e27d2761c439077627cc60889f49d83010c02382cc9d7f0f045124ebd8a6e03ac2ee8c3f8dbe30fa75dc97b1a371d7c3018e9a82731d7c36f81389a333a2c12c8269080a346c1c64ca9950e2a444ff85370c060eec1db8ca91462278c446825904d22adc46e8d19130e38461fc8cee96d32ddc4b3875f1c2223ec7428bb508722da2708c2fb1c22252c5bb8967158a2da45538eb784d6098c74fc95f1cff2e144a3454b8ef223bc457864d0a962b9a708cceb0ea228244ad86b30eb6166c4ae89630f52253c21c8c109bdb37b430c4e0197420a92632c5c103c61862260c60311162bf45f1839917690bee26082fb12c52efe553894a85f7130417d87a712ba1ea43cd894f12ce10e421e875f0c063044655895b0b8217642ca8a0912862efc3a28e1112912f0e51683c113bd13063598e9f06720b3c3ad84c10b36282417d805f058e39fc75b8bc31b0e31943af8eb91c023ab61c780db14093806359875b0b363ae45048d871d763ab44e5875f1b3e1b5439889710e12380443f4ebb808e1ea453989df076e27ec14782931d0e006275cca270f522a326e1c75f0c0617445da8cab11f605046e14c6598ca28c26c3ca25187b1ea45414bc3887210f41e083bb1786278c4eb8c1113b12f0e0238c3d00f20e2c1c783ef0232034475d8d870ebe29ec5e189fe9b0f3ae46c34ebb808e29a44fa8bc385262f0c5694d8794fa2a1c4bd86030bb232aa61ec76b187a27cc53e8a87051e0e3c3018cab11ce03fc6c34c3d8ed614dc75c8a9113ea30f41478d6d071d3ae63018c11195627fc2e9828f071e351c4c34eb78f3e1e6c5168a83151a10e421e83c10776180c4ef89fb051e0e3c1c5801901fe0fc44c180790ba63ad63b58caa9d67180c758c5d319553abe1e08a309d5b3ab43ad4cf98246106c67c8e9098cb1e7c5048eaf0f562a443018a870a6e1eac548838b071e0fe422089870232174c0688c6515a627fa757c04714f6278c1db89ff051e0a4c46e8e8799263a1a756c59b0f693aae20083929d5327541e08a229d173a2c74789e69d170f047454ea7918a0f044694e879d0e026a3fdc7fb028d3a7e3a882fb1d3e10e421e83c107763a2c1c789fb0ea21e9c3cd89f513fe180c3af8c11195627cc2ec811512dd3a7e3a882fb1d3e1eac3cf87a9154627ec546875f076e180c4ef838b07f20f944c180790bb207c4752c41b19553a8e4fd8ea1876e277a74fc75113ce3a3c5168e9d8f4e289c301838f01b61e6c518875f140a289408a89731d37176474cc1f112353a5e5628b849d2b174c632413982721de217dc2fb16d23a4e7498a2d0b061e9c5134e938f561ea42c18a8c9d230de420d839c96d32da44a74cd799ae1eac512857f129d335e66b857f0b0629f266bccd712b53a3e4e583b7129d3a262bc8b9c9883134428785111882130a743c13107550bee359857908722efc743875b0ea23a2c1c782fb1d1201e44ad81150ed6250c5bb896712c61e9c4ae8e8d976a176460642fb8af21d6c3a88e8b07160bec1f88967077627fa745caa7138d0bee21e84390af21d6c3a882fb1d130eec2c189f50eff1e9c4fd42fb9292371c625838f0ebe251c4a180db12c61e9c4ae8bb50bb2240c47d8809158a067417d877e9d0f15ec2bf8e8592ba3a0e3d38962977f1acc1e083b3177d3a063598067059d39fe359880180ca0b3a3b6c7e310022c4c0b8876d079d285e1f883fb142e104c5174e7d83b204ca73dc1090b2e15aa73cc29d075939de17482389ceb057401381609ce72bf4445875f0c0e16cc2bb8c6f039204a2738ce6313220f044a24e63877e) (ReplayFast.packedGroup 6 0xeb40ee83a89d533ab44834e8b9d5225625dfce8b177e253a76dca29077627da76cc75f0f2121c62b9887710e13b5e4fa83bb144d3b564f983bb14493b4e2a3874c9d9f21dc4594dad8f0223bc44188af1b593b2e12783869d8b150c1c78ec384b209a422c4d7f97fe120c6bf86371d7f17d42f3800c9d3b3afc74e896c9d7f0f0474e89729d77159c2b284fb09113abe75789e29d5b003c00380111d4d3a96022804707593a760f885d91c66187a74cc9ff077628c2749ca1f077627b2747c6830c56119444188af183637743254e89943e0f044e84dd58e661cd43378dd50ae53a161638029059901661ac80591c4309941674d7f97fe044c66fc74b0ad12a9e2a180d10ad10d8e6bf857281532a9c054836319bd370e02f847d098d0d8e0548aa706c6370c3a88a091c42311273fc297075934d669a8a2a9c4337b47108e7d93c638a63cd89de9c430f0466e4e0d882607f421f482b8b120dcc4154ded8b1236726e1c6b30ea22cd41b187510f5228245538ecd1b3a2a0a6c2c0d51cf9311675f89d6905703b42e8882a86c731143a883629ae727741e08a2a9adb0a5c33b8c4f87520eb40ee87d8988b2a9c0548ec50f563a2a1b1caa7015231146b689d883b310941f483ab07520a4c1478ecf06ae0d8c04d894103b2313c1784d6d87823ae2622c6b31c192f064ed83c114512a9e05486b3154e25742cd87ab1782253a553c963015231144a58aa70f523a3a622cc450f36259a622cc450f52253a622ce891889351e3c7861a988b1d44504895b0ba21d7c3be88f3114a311268cc62b116e1d7c58987c50dae1c2c36388150ce2328e113828898a3105c3868792988b17443018e2118212dae02f8b6984da0b3a51ec4f90a6524fe29b892d83ee174c6f6431782220c5a495c41b19d922a61f7838c901b03ac2ee8cc0888f0fc403c8d2708262baa1a4c76f07e20f7a18bc269072504e63b58d2706f23542054c0a919ba32a475c860302721ea44a78e93062e361c2ca8a090e8a1d3c74e8d9304760964134826b04c63a5476189b1020618ac36f856717ce117447788af0c990c5e29b8349028204f47658c42827302a46548eb919ba1d7c3bb89630f6a04e418b84b515050c5e60380790d6616545cc89fb071633e42238ca282733a4c6548cdd0eee1ed475c86030ebe0964134826b04c6006454a89c10dbe367c6c3859502062c042a1856507f2170474c8982815304e467581390d660eec0548b991a3227ea054c1390d660eec40682fb03fa180c2bc85950eae3a5c054879b11520e2c1c6825904d2006407f89830ba60c5a454c3f1080a01e44c1876b08263ac2054c0a9077627fc0fe8603062e174c4c3868b185e14dc0fe86030d66222444a88a912062f8c2b7861d1a4e047c09d848d0a2e01e41d68b3d07de1174714838a8d17104420983a900f20a3c1f7838b071a09a46a342fb952208763cd8a8c827310dc05486b30eee1d7c17d868b1d0a0eec40687b513ea24bc51e8a6914ce24b43a88b99027228242bc823b04b209a41318a7d11be26ec29b86df170a207c47488f511de01c457e88571042220c17e892b087e10442098ad3075201e40688131057a0a4c15d838d01360fbc295821d018524ae21d81f9028207143ca87930b5a13ac449c31d188920363d3859b173227ea345c75f0c061a2c2e8857b182210ec48d468b8c061d7c34583bb03fa160c406813913e60e3c08a891b0bb225ba406c58303fa180c3af825904d2098c40688e713723aec36f80ff17ce0e3447483ef15fa349c03c480d84d20964359859514122e643a2891719ae170448d468b8ebe1acc4ad85951732252c20a8bb511f62b141e382631cfd0f1e1c781150efa17644a142fb8d660bec4b1895f0f4e09ac4ae868b078e256a345c75f096b15ec75642fb8d660eec25a826b13ee2a543a88b990f4e28242bc8a8914fe07f430182fa896b0eec359813913f627dc3d389f503fa180c1a489f3078f2dac50443498b060bee2e8831682731d7c359875117320e3c50485790b36036c09c892f14fa14dc66085dd12fa35b407f8c3a8273036c3a8875f03fa180c50281391cca25ea09cc92b01fe30ec6c240a985f62da40548c510d662e642cd857904d61d44504813915123b0c54a8a7f08721e6c6e18a988273126411d87511412098c3598b990b361a2c2bc826904b2180c09c87770f36337474b8019087a0c5c2e9898301fe380a18bc619113a227c4458ab717c604ec6cc4139893208ec3a88a0904c61acc5cc859b0d160c5c54189c11546174409c43178d660ce47608b9904c6126411d87511412166c34584b50cca125c2bc826904b20dfc1ca82a70f52224c6b98411062e10e456983a9078e3a5451181310526210404d880d013a0d22449c6030d662e642bc826304d609a412c875114120ce4760849919ba3a5c53d893f14f223744e28439087a0cf41a18893057a0a4c752890110ee22945f1861d0c32048427488789d4b180c676879700f21c24245852b013610c40988ad289171cc426384fd0915224e3018751075a0ea45f7811f02622f8c04d8aef085e23f46768078896b180c2bc875114120ce435988931ae63a5c29b8ea50f362a7c14b8ab31c0e12d4768c7090cf13a967528a9a9d2f34dc5434d738c06370c63789b91a7f3a5c47d48938ea2104421c83a9052e)) (q (ReplayFast.packedGroup 6 0x39bc2c687510a0e13c427a8d73091e1d7c27b468b8b8204f434544f78c060eb41d4811f082215d45788bb489eb1d44357849b052e19e433d87230e2618d4559867309ee00a403580af016e05ec13e83f3036513c63a887a907aa3aa428380a909260b7435784f509e235ca283c013187513d614b86790e460b1a278c3d505ba1ea42838ea70f363abc0548e890f4e39bc2c68d9d188a180c7548e8b0ea21abc332848f09e22f0434188bb0e122cd42a18569091213f427a84d50e621b3c1b3813103022c82278c2dd07aa1ea43cd8eaf01523a243d38e6f0b1a367462285071d4e150c7548e8b0ea21abc363856908fe1b443a6865d0e521b9c27882cf002a176403580af016e16f40da8d068da3150c3a38637002a1b4459083ab0306248c70d46d19b0a04c430785be89e3180c3a884f08d8f1abc3a8879b1d5e1e9c7378d9d188a1d6c30185c10aba198c278c6d516c210441d5811f0aea13c4446450785ba0f543d4879b1d5e02a474487a71cde16346ce8c450ebe3aa42498e8b0d5e00245828d730da230ac6bf848317fe198c65a840f0c521d1c3a586370daa1bd42b4800d17ea3a742e085ab0b6e0f8428385190a362d8403c841d083e104c50d891d13621e0c58988e90e160b643634c2b8f520b741ea86af01523aa4249879b1d5e3a243d38e6f0b1a36746228009160a35cc301875117822cd409f46d18f520f5475487510da12cd62e0813d15f12c163a8829718560b2a57cc75f0c06123c345ce370ae904f63af813d123504fe75486d105020a5c6b9848f0d0618ac33788bf10ce21dc2b785750a6a04fc61943d585ba1e9c3d486af01522e6459a85a51dda1d4475284930d5e2e642bc87a70f362be417d8a611462237430181fd02062c042a1838f047609ac1318a9907aa0fbc345807909ee33b43b58a9f120232ac24786830c5621dc2e08b051a592be63a88ea509261abc5cc85790f4e1e6c68f838f071a09ac13183d507de13dc57c84d50a82179c244856895f301e43b285790ea21b3c2e08c4f15f207f47634af9943e28a44d88af91455313e52b8a8913762a2c57cc6df0d063852367c6cf189e1dd457c8974989f135c26f84890a8615a2367c74b0c2215a426b848889ef0a5c627867887ab1d4475286af0936102c6b685430d9e13dc2b4848909ae13f427a83d489ef13dc2fe46cf89c21dcc3208aec89ef135c4f584f707ab19043a683d507520a4c15d86cf0e6135b622a84d309ba11642fe85689a3f040c08a8e9511be347c73688c09a1b222c2b74c1183b610ca59ac259051e241e37f8e04903b09a41c78027059d0b763d3895d0c060b723e5c6830c56343216ec7cb0d5e02a44aa87a712ba30443a88b3505ba23cc45288e915fa1e6c4b3875f0f52253c4a8890512ae1e445da8411083210ec20b86190c3a175428d83a916260a5c77247cb8d5e1e9c4ae8c110ea22cd416e88e915fa1e6c4b387a9129e1d7c2e28601123610ec5da42dd8f36259c3d4894f18221d443af87a712ba02a44aa8951120a255c357877b0efa17542e2875b0af2180c16e889f11f62ed46a184190876105c35e8b13078f146c30e42dd8f36259c3d4894f078e25243e589070f4e25743af877d0ba2256c3578c110ea21d6c2bc85d9128617142ea85c10ef602a44aa8959108e0b744af825b11b6031408085430ad211fc329874d103a1dc43b98014903b180c3a8894f12a2255c03c8d6d06e6104c1e78d2712c2369c480848f038e21dc2ba42dd908e20a4483823b0ebe1df42e8895b0bb2250c2e285d50b821dec4a889570152190c5c28e351dde251c3f6825711b6031408085430ad212240418e9f00f2104c6388873103a0e0c07b800117be369c04582dc9d3f0fcc0bd81ba920f09b41328e9e8f971e9c4ae879b12ce1ea44a7875f0efa17444ad86af18221d443ad86030af217644a185c50baa1dec36a80a912aa25444828957120e2ed46a18411083210ec20b86bd07562c4c435811f0a36123c30e87cb0ae9241e35787510eb615e448088ff10ee21d4483895f170a251c1ad82c705020a5c4b08c398d0618ac61c490792b2345432e8dd70cc635fc4b086370c7211fc46d848f002a15d40be811f16410f1e60883950f36259c3af87a712ba1ea44a786af01520a9c1bf83c9173220fc4838eeb11f62b1475b877d078e17444ad4eef9c6a3912483c75112b2241c4828957082234cc4378ad307520274149809b0262169446d8eed84d2045c1c74eeb8f36259c3af87a7176a2572772c70b12c130463cd89670f4e25743d4894f0152241c5df894b082a3b944b08ee712be3bac608895a9dd71d7c5da88fb158a2e143be89470bb2250c2008c349dcf1abc3a7826b1a2a18d438e84930ce93b964a587a9129e10543cd8967177e1d7c3d3895d01521abc3328ee512be09ac1a98ee7176a23ec56283c69dcf19944a584150ebe256c2e8877d11d22bf4637879318a21804302870b1dcd0d4e16782cb06a61ca45e482a49dcf09ac7738ee9804e0e3a773c951120a255c357806b013a024437f8b13054a13942438b169dcb02a44a587a9129e1e6c4b3875f0f4e25744aa8ee38c561a0c20a85810c062ed4247890111fe21dc43a85751dc30e6c3374d2d8aea04fc6964edf88c211a455a4917923e245c1dd89069dbb180c5da87350add381670282ca9d5b) (ReplayFast.packedGroup 6 0x2bf477283b5176a2762772cbb513e9069e0d681a70ac93b561938ed49dbf269454a868515353b6e4f183b513fd3b5e17283f30022397c1838ed5932a10d26dec5630356159a618c4791da92b66172801117720fcc6de8c3104be18e472f8ed508fe005c3778eaf061e076c56c4ed58c72097c2b186610bea1bbc00b4c319b7a0b940058bb907e63aec61885630bea06ac75fceaf002d30c617283f30022002c24484fd09f613fc618830d046602f4193899503720f640ed874d0ea210d26dec2e500222ee41f98cc914820f6c6de85f5010605dc084856309fa30c41868257069e2d545168ebf13493b2654a868914b93afe1e28962928311d42fa8562853708bc11a829b15ea250262bc5a1092501360268c5697730fcc0bf877317713a6674c89fa9d73180c6554c638ad2318c3518e0c9d6f1b7c123881e86431e5419087908fa305943e84e9d8dbe093c74e4eaf8ee20f82754c6df0ebe1e02753c6e70cb934762fa85e71a393a763b28c7115961e0274cc7a913f93a4e3b9817f07bd3a2e20a89f69d1317640fb86030b0232aa743c5dd0a6e15f466048bd8ea2167c3ad86810f4e0e24087810b020e03ec7528e3f117a0fb4609829d0c7a0cb675683a904720cb42194c1392ea137c26e8774917b304c46e88c111ce225c45e889b0ebe32142ee84650afa36b2609c29d0c7a0ea460982389153041c4544d658d5a2ef23eec6f50dce3592101c7dd040539ce11788dc98ef18f412b8c769cdf159475f8eba9caf1bf43758d649c6f0b9c37587110da5386e3b886cb07c538560bf8a3a9c1b1d2c32d4a4d979a11e42cb8dae948b01840ac49178e9e245a43cc00f1489139e0088a4c830f003c0c3449b8ea6126a177c63f05dd11c628885150cf100f62e8875f0efa23a457e8d430af6222c29b860311de220c2a688f3114a208c5da832117c60734286803d0c32185c05584e710f1113622684709c0b14f473943538d4a0d4a6f7c6991cad36ee2268ede9a13142c68444c18af613025fbc75317ed239628588e49a03142c6804c2b84da30aa278c74b09e133e63b58cf89b4b003c7434a058af62812053c68d014d35d62288dba96a329c46ba40ad83ea02b24a0c3e912812c467528b5095c32c445704ce58d263392283c0110a0d35662008d588ec71d8c6d24909801224220c3c773030d2d861ac8b6096571a0c5954c4198822d2a5b5c6ab16d504f609b813c984f18d4613467d8e9e19f223bc6f508ed30ee2c98c3a9ac732a475c4af995f2269a6aec1071ab933863788d6292a729dc67048e381fa254a024c04911c521460248850892f012424b44958092125251fc07f147d37062ce8dc09b9b08d415148858c5614dc247857d08ca19bc44285509b8715f424785370c561a0c232864b115622cc4458867110e15cc2568551023e012c06d815e9b7f1d0c5f24c0580b6301416783250549367659f8d73821635b6134838e9ad722ac3254d698b3200243a88745021a016c6fa8e59026934b645b86c69a3f057405b806c9a0f1d0c3538b64961f036c5874d05817601a25d8c7411761334e23c856696e3019c0b184cb16e2057a65ac08f00c204d40b04c4f88d2094c3254c3b8e8a36fa4e7c62b0d0619220c3c1870026002427089cf1d920f8256dc3fd15b530ae355847d1b8628f43314c1b953a2c1614b87531609300e08988d8978310941d44b6184ca334a59ace85058e095c46c4b118d56300a582c6931b992be61e189e095a33a9458849178c6a19d468984d70d9237ba3b6c67b0927012424946d18dfe01ac16546cf852610bc1d4461f8c7a116a27bc6031c4d13c62b18565006a034422d43d593c20edc4fe42dd91c219d209ec0df027905160058027061600d4167865f064a18d4152414187e22d1209ec9fb077628b206fc0a90f521e6c3d382dd027a2efc48b8e931d323b5c2c683d51daa04fc06f8eda827f1abc1358ee706a63ba4357806b01221bfc1528639162e197437a848681bf16342e8875f0efa23cc4528d6b11de220c6b488f510ae23a44228465183636942a6814101d6037c39e891b0c3e051430285190a3613c45a2831719de04fa278c14508020fbc03c84f1123a279c4d8841b17be13d6169876c89e30eec2098e0d122a26b419e876c87ab1d7c3018e9b028a04541c7825904d209ac131813f1db62c041f7807907aa0eec6938d3f13590f563af89e71362106c5c28ba3176905164b783bb12e504fe46b83bb1d2904f616e87a70f361ea435780a90ea20f547548e6f1d5e3a24249858d1b3a180c6228507027e051475380330226341c2ec813d160a2be46b941459b3a31143af8603020203441d58411176a2404452809f1a0d04fe3a887a907aa3aa428382dd0f363abc0548e890f4e39bc2c68d9d188a180c24986af09e213d46b9848f09ee0a0414982bb027e3a9c2a181450aea047c09e8b21075617640ed843302f6341a0a2c48f0b1a3674622875f0c062234448888b15de2b144328875113a23f46a187090d8e2f040a285690b82185c28b8ad10e6105162c6845d0cb21cc428b861d028a12aa363c6831a0904fe27b828101521ea416e83d51d123aa4249879b1d5e1e9c737858d1b3a31143a8850709e213d46b9848f0c0609b45e0813f0d0618ac2e0866f027a37c227bc0a90f520b741ea8e891d52124c3cd8eaf0f4e)))) (q (q (q (ReplayFast.packedGroup 6 0x26cc008811b069e18f414e8bb9059208843a981a70d721db20d2c3350751046e0dc81a505ca18f414e823904ba1d4c1f989b3033e0b24008800b1772004c2a3874d176610bc1ec809b0376083408d41a585ca2ee41f98cc3034a3afa0dcc2e505920fcc1868753053a18f421a8777033e00445dc81b919860a6c00b87710d92201c6bb867f044612dc51f4223834e0fcc5dc82e50592088418681b91986005c3648d770c7a0a7411c825d121e1ae43a98af483730fcc008800b17720b9431e829d047209740d382c9121e0c343a989b3033e004c0dc81bd02362ecc21783d90136088c6bb867f075a052c24984b301852ece3a985fb853a0ea2213c3b513f9085610a83f300222ee41728995034e0b24183825d121e1eac5504215842a00440cf800b00260b941f982c9132a0c1c12e8bb9086a1ddc14d81bd02360d340d3890f063f27ec4ef83b513490c6618f831905710ec647d87928537330c2fd421587e600445dc82e5132a069c164830704ba243c0cf830d0daa0a6c21a8215041e30642138cc907b61d043ae8d850762277c5d989631b3e2a0a5d9c99f076a27d2378c3f300220b94164830d132a1bc412e89df077e28b257acaf51aed287617282c907e60c340088bb91daa2902391cca113960ee44e346f184661a543918676886b0b24172801117720fcc21a8a1d061e0c3412e8257069e1bbc4d9876f13fe278c1da89a8886b2ee421a86f115452d9e3a88bc095eb19fc34d849295b3167c31345f18a0206e221ac43515450ca634d86770652151c3a687710e2d10d61f9876f0f160fcc172801105920c344ca876f061e0f7419383e103b608cc0cf8bb9002617c421a87b70ea23b4a076c0ed12c928763788e568e072fac71542c997720fcc0418dbd1481069e1488c76833f069c1728bb907e60b2452083db010605dc0cf8559134d156e1a789a48ab3004463c83591765067e17283f305920f6c0bb8cc900222ee45208749034e067c50e834f1541067e0d383f3199200445dc8a4105ca0f6c0bb80830e82067c2ac83a9045e2a841a783068ab327f41dc8b67145d13e64d28cb713bd0b264a08dbd09f20b241ec86ef034e2a8227cc3f300222ee41728dbd034e250405e8af5121e2a820d3cc3100de00444a0870305ca0fcc2ca81a70e920f74377874b1b7a28242ad822f07c2076c56c830d0ab213e422287b5195228f64d288e1877e277a2acc69b11c219da27cc94100de16540d387490dde30c450489a500de16540088bb912821c0c0d3874905ca0fcc1ee86ef07c2076c6de822115b20c342ac84f9147a144c73d84110a6a397c2128aa30ebe2a344ef8a95153627ec32a862b06e2354273dc5ef0c4d28f605d8a3c9cbf3b9c5dfced7145913e61f9806f0b2a069c172874907ba36f42ac801107c2076c56c830d0daa156c1178c310e9628245dc822112821bbc381870109f2005c3648e5f0cfe28f451f8ee7082226945518a8d0ebe2ed447d88ad177e277c6988a94977f27741da89f8947b2d6c51e88070bde39ec5df4ed7877227ea72fc4b30cee125a56cc595017a0c9c04d80b901821564380c4cd098a1a6c24b455b87e630c40378595034e1d2c172874907ba36f41f081db00220c1c72f80bd013602e40608bbd0d36125c26285598ab615640de406f85ca0fcc008806f0b222b643a5874907ba0f846de81db0e02095c63c83591cbe026a380c3f317720b94037859115b21d241ee8dbd04422504377874b0bde30c476b87008443097c110830e9daf0b941ee83e103b600442898ed7017a0c9c31380c101353b5e172830d060e08bc76b47018b223ba2037cc3112820b940088bb907e601bc084859915b21d2c3a483dd07c236f40ed86ef0e023b6c1868307044208bc2cc8ed71dd31adc3ad4ee7884a1ed276dc1db017a0c9c04d80b902c51c066de82e507e6004463c84e71da91bbe17283f307ba0f840ed8dbd00222ee41a78af5121d01be1f98011177201bc5208cc9128230c417283db1b0a1d240bb86ef07562efa377cb55143a067c225465590222a8a037c06f002236f405e82c903b60d3c17289950e061ed2164c2e517720fcc0dc8eaf0bea005a110c6ef0e0101be6de8c3112820b94008800b17720fcc1648af500de0c34183890f0caa08bc11986b71db6005c2fa84fd044213e4048808f0186306476b8c310e9215a421a8d21075908865ad8ed707b206e40eb82209daf088c76b4edb8d923b5e249867e9b7b0b940088bb907e6020c03f801716b618fc757877103b6201c21a8e5f066a0c143694af585ca00445dc83f304ae31e457a8083002e18fc7578e5f1dad0b26172801100162ee41f98dbd04ae31e457a808300d6005c1648eaf1daf076c04d4dbd8e062504172801117720fcc6de89b3084a10bc04d807f121e1ed26decdbd0e072ee41f9876f0bee1e2c378c7030de2005a6dec00b00de250417280111b7a1ed41f9844516b601fc061830d09f214ba6dec2e517720fcc3d4890f0106005c31f8eaf0ee21bac0ed86d3066a10d2618c7450eae069a487c30d0dfa243a4a0c25d15b91c063808016834f0b940088bb907e62b644a08017148218fc75787710822076c3a6875118623b540d38ed7061a08ec12e86f10dd631e40d38dbd08ba1d3c3a88edb18761eac5df4edb9dbe0c3436a89a51db61d7c54a864f1156) (ReplayFast.packedGroup 6 0x37443244435891e15ba1ecc4011bed0e466c283a686df083c225436b821e2c1c1c78b09068b0984139831f8a861162187c5370c0624b2111c10b0725088611a82a0812729dc5398093063d04fe315875f1571026623285370c06123c155856e812f047c2ba4093861e29ec26d84d909a229cc53b80970d5e352c4cd83b913e2024c535869514de18ac3568a530d021d7c55c89b70ebe29dc3a8899b012629ac5398a35124a141426c84db09a21e9c5348ca714ca0d141f68401141625e42098e88812f29dc53985150a1e04fc3d38a690f3629ec398809314d6025c4cd835b01be26dc5c288e915fa1d7c01e8bb514ca1054583875113e1025e1e283b904462562049ca7714e6136426d84d10f52288c1b78d4b012604fc539850f0a2a29dc350873101321ea41b7836b1336288c04b8acf04e21d1c1c583ed086608841dc89f086df29cc53b813f0d421ea4511879b14f61e9c53484d101be0dbc4ea83b3044727c43a8822286df09ac3318b7318422c1c1c7810b090d0d4e09683ac869f0fc41c642c9822a36d20abc603176a390c30c413f94ee04fc53984d909b6055c5358cff0fba0b244f883b9063f1ea451142c98d421d443d48a230f4e29a41e2895904472c1c01e8a6484431d4421a84d901322e641d482a3002618e4117865f0e9a0e3c2af854682af29cc26d84d10c86055c3cd870682af190c09f82a70daa29cc493851109b20264049850f0a2a338472b81570ebe088c53786950e9e19d423886290c7a0a8439487a714d208841a78b99063e09bc1c6868908b60b24529810309150d3e11d8643054e1444287827b17ce00a401b88ef098e22bc52986890c910c7e493838b173209bc1c687a70af2116c53481031b2a2992111c6d50d0a18ac111875113e20a1c18f834f14a60ef424789590cde22e44568d31139e275411d8390869f0a9c356834f076a30dc4ea431f8c861b545328353063e294a1a9c62b091e2e04595431f8d5a1d5c62042238d0a1d7c153822313aa0c7c52986ad18421e9c4ac8a69069e29942c48d94869f1444049850f0b2a130c5a5847b00d10c7e3d48a2304462754332875f0c860a9c18f8a650f4e29a41a28ee313e10d1649384db07160d14320826f04ba2c0422c874c863f0c7c2e888b116550d161c5826f04ba0e34484850882af136472b86d502ae0c7e3d38a6885370d1421f4157854e136426d84d117ce23a457e87a91446352c1f6829a827f1b5453984d9133604fc37b8ce11cae29ac53b87a70f5229a45118be711d22bf418f89d502ae2f9c47488b705020ecc4f882970ea229bc01e8a65141230e4529431f8f52288c3d38a691b8e0a6e6938a0a82af1ea45118be711d22bf43d38a6907b21d441b7413f933629dc14d8a73027e1e6c53d413f8f52288c26d84d10eee1c1c3578435124e026418f89d504d60d3c152800b162e0e3c09f835304d6024c3d38a69007a2994683810f00d504fe1358e5306a6157c25e8157027d10d628885150e9e32021a7c26b0d5e0a3c39487a7059e2074534834f0a110c7e26d84d10eee1c1c35787290f4e29a418f82cf086a0ecc4f8828f0a12016c06f4435869e0f661d989f0869f002404987511ca600f45328d650b3201aa18fc6d517ce23a457e888b0a22143c15e86590766131c4f88a53052e1d445378e530af2180c408848f082235842ba429b8daa29cc26d84d1061e29ec383831f0536288c1a7826b13aa29dc3d38a6917ce23a457e83b313e20dbe49083a8869f136c26887070d4a0c02194c6a504d638ba18fc7290e8a1d0c35285110126143c53b87a70eae29a457082cd058e00f412d865914ca1424261856701fa01aa187ca730f3629da180c729058d0b260ab802700d10a6e3d48a7684431d7c288850f13360e2c4ea82490ef623bc45786490c9a1a2422e8a53098616542d08a651b3e256210acbbd092506e675686cf0135067e2cd849282370fcc10a81a7033e046c678898a8237088410a819f023606e437e89df07e633c2110c3f319e208540cf89e0842b0fcc00882e50592046c11089b3042a0d3c37e830c842b0fcc16482e5044226cc2ac811b09ae1c5414d821513490a6e212829a8443046c1f9801105ca0b24110899518f20c3418386fd04ba0c7a14dc2e507e60b240088995060e08bc5d2422182360fcc00882e505920884180829b017a0ca412b8559061e05dc2f8432987e60b24172811b0442269437e830f04ba332c4c5429b85ca31e414d43018442046c1f9801105ca0b241ed81770ab2156c14dc30d0dfa2692110c2e507e6004414d822107b605dc1a78bbe85370fcc17282c905360c1a10ac21514590886008811b07e60b941648221061e0a6e12e872284430a9c37e836f1da9046e1f9801117720b941648017148218fc757877102ee088418686d3069e0c9c38c822105ca0fcc5dc80171d5e05dc08d8a1c84432ee400b86eb07e60b241728eaf02ee15644d2843504422a5436a8d5913be067c54d822398ce34c210ac3bf1ab2277a0dcc74f05920b941f9830f045e1bc20cfc215034e332c08dc1a70c7a067c1f9801117720b9400989b3053a1d4c08d834f0372088c19489a684470fcc17289b30022046c1a7863d053a08e418087530de22a820dcc1b907e60b944d9801102360d3c31e829d04720c043a981a70de226920dcc3f305ca)) (q (ReplayFast.packedGroup 6 0xea477fc32b1b993bf619086190c2e071405582008fe71fcc6994efb8f161bcc3db4ef99302123c4bb4e798e8239e277bc42f074e0cac1ee4a6b808629aa6b6c63d1ada116a77ac753052e0eb40968ead07523a941c6838f07e2096413484331de7116c778c335146939960fb8e649ddb3a941f8876f071a03ec08589749b7b36f44d44eeb820e0eac7378158958f174c0798ac681670eb467f8ea5012605340594ee9852e1d4c5da841107513b9e0fa83c69bff180c6ff4ee386ee04a276acd27143139e63c58e438df61eda529c7531cf1245e3a98e43122e0a5c52983ad182304b40a68c79071d245e72187530af2245c5478a2f182226140fb8ed5164a180c2e98619113a222c57e8be31a4e047c71683ad07560a742088ebf10223b6e1a78aa49dab390c48b8a8f145e30444c281f7134e15e47448a85021e0e343018ed31cce2a92769ca1708060fc44e18e2d067e2bac6934ed1811e075c0ac802900d93afe07d810b11b130467218917151e12cc5528aa1182200f45924c1189662a940838a2f151e1d4c7448a85186a22a41c78493080238b44e18d2711f62b145c28a970c6a1a3413082730cf6236414f812d164230441d54e898a92168a737c10711520e3c2198e5f805239ba6f2cdf7080a30be01e8aa4922f16646f289170f3630bc5138e579ade2892617c6950f36166462b85a10ea615e46178a5714fa25f454885370ebe17743be88ef1106153422e8465151218d45ca871d0ce930be62b879b0b3216842bc8c2f1cae25ec7358a869caf16842bc8b038c0614dc01e898714c22a640fb85d308ca2c0c30c4c2f8d2a1d4c57a879b1d4a18d46c786750e121c7468a8b9504e611540968ad3082230bc52a897b150e320e3af8e88985f180c01e87971352261c4e2890303ee0cfc6174917945a379454685a114ba166454185a118ae166448b85791cbe395c1c683f100f2104c641811f1cf7180c6768af117c5320e1c683f108060e3c3a983ad15a60a7c14e843304f2075c6414e5f8ea63a942bc80fb021605341d68ad3053a10444ba88c10eba174c3018d61176937962cc8c570b421d4c2bc818f1bee041c20283ef080233fc6f2838f00f208ec72f869515ea39ec13c802902b2047c73e899f14ae29f43e18a8915221a2423286df170a3abe3fe864e9cfb180c69388fb12022b1443b8be3150e26e45c28a7e9cf71d4c57a838f1d4a18d41398675182604b456981590fb239be047806c9cbf2a345418e57807a2a8a721ccc314a624f45508e37852e1d4c1d68ead02a62c42683c9850c06329a529c2970ea6315c34e8a529987341c6614e2f8ebe3a1a70aca871942261a6f7c97f1943180c6504de59afe289a6dec03d133936d66a689a89a0f341c6d4c9d9133e0efc5134da5864221ac3c84d078b32341c6cac9d7007a39f2683c5991a0e35fe5128cd91adf00f45184d618a6e23ec4808ab710ee379248bc68f122d341e2cc83bf133a353401e89a899ff05446404ce181f2041446e4cc581f204144734cc393c228bc65bc3bf134d329e4f08a85194314dc5f6460f8bee1dbc3db8bd10f16183c37485411c29324e0bd81b2979704b45e54c81841a1c5263cc25904d2236263bcd6f1b51319e1c782691d7531065cc86950f6930c614b863d04b20cb25ddcb45071a2eec1c54af58c7a2bd260cc029006e131a607c103022e25d2601c04b02b12fe602d82c497db03cc4964beb89522f8428f4bbf8b8233121d7c297075d2eee01988d897730a5c1d782cc8bf717ec46c4209842e082404d4ba582c6159c0158eba8dfb270c37e86eb12a52e6e37a86e712a52e5e136825b11b12e06030809a96c3083404d4b5b8bce27525aac159169704145a4c0f911b12c461b38ab296132d841ac8bbb11b12b562fb8c0e86c30d841068ad48bd717ac4a94af5853a19ea570c28f172d2b6e136807b007129ee048821e94ef28dc4ea4a738af6160452a4a6f80ae058a534c06314d129ae031809a94d308340b14a658d3a1acc24a4a538cf619e41d683a9025a0cd43394a518b8217642b28109130929065628cb0947f12347684a358cfe012433b45f98202300a2f4c5e90bf2254a0ecc1d9008e2f02511c293013528764ea865e941717d44f8c5e700292756241847f136f138c00a801708a926ce2e08b7e9337179c2fa8952890317d4240499588f615aa4bcc11f12b30a0420883a68d8308bc15041b98d821b92049c0930371046e049811a924f024c737492581262d22377c0930ddd01be049806e9243024c56d43af81260eba0ecc09303b1243e0498da4921b024c6bf4909812637ba43cc093183120d60498bf886cf024c1b3400d8126003200ac093002920760498878900f024c5aa47dd81262942273c09309cd005e0498016869b024c1a6476d8126324a05ec09301791c660498b9a8e2b024c58846f181262fb2105c09304151ae604988068c83024c5ad463f8126243204dc093013518ee31a86f71799120608984810ad517ce22e856a8be31a6455045e58ac600d42b2455b8bca17cc4a945598176030416645158d3a1a6c4cb45118c761dc471b450f8d362ef2059c0b30379142623e84548a0b2a144c285f7154913a630c84e90c39136e54e86af1535136634e874f160d13463018834896f117c2a644b3880a37da245c269044511c633f86810c52) (ReplayFast.packedGroup 6 0x22ec385870d07423c141e38aa507e2285c7168ced0ed6240c480884b10ee36e41e743c78bb23c2a1d0c10f071e09ac54b8263138612cc5528d3f038d0c564c38a99125a09ac06d838e85db0fc41c68b4501b603ec08588c1127e239a126cafd111631bc3948a60819b0334517423f911622dc2b787350e721e544ac866e83ff081404d40cd888e0a9c48b857905da278453a8a4b12762a745928a5f091e180c066811f0aea22344458aef158a227447e8d271c5a059c4c28f03154a1d7c5f38cb118de3b6462884ef0b8a10640ff4167891e180c2ba8aef11fa059a066ca850c06245c54e8b2514be123c49e8a4b14ea111c2bc80cd154a1d7c7348985038e240c47d890110962b1443b8be7196215d42ff856f09de1cf40e88e2d082631da0e8c10906462eb45e587b90862026a0e3c1090c06349c6378a231c5903365428917153a2c9452f848f1276292c53a84470af20e5409b81c71e0a022c0008e2c811707dc301848f0ed6104c69383731956240c48088ff0bae171c42b884b10ee229443a843f079e15d42b78ee702d2032c39c81d0800307dc301848f127629d41ca8137175a0334481890111fe215c418886710ee229443a85750bfe15bc77386190c3a13a439e87390a7e170428b8001087e10643f940019542123c49e893b149629d41538395026e0ce40e8808b037e026c030823f0e121c2c000423f891e22ec33886811199074609487f10fea21643f1870b062a19c2066cbad1542180c247893d1276292c53a82a7072a04dc0b381d10822106420b8b57074e0eac1408743019a1fd43f1809d1dce026c44e88e3116e23643638a9704da2e3a066c48f1c5604a4066853f0ade2254448883110ea0e1c363823b171e2a5a0e8c1f71542180c2478a4b14ea0e543ca8bdd0f2e3b7439987670ed21c2438688951122222c42b883110ca21d444e843f1dce186430e84e90672170428b8001899e1eec41288170fa60d1c0e8866f00020a2406d823f070d074634086830e621bcc54b4001872a19bc1408289075a00043a280511865059e0fb8603091e15d444a888b113a2ab4773861909d2059c20c83a082cf20c442b879517ba1e5c21f87670e1a133c589886d104a07440b38347032a0e1c11f824d0f7d0e8620b8b131bf61c2c6a141c78c06111c2bc8395026e063c1d08e2d0ed6104c6938373120624044258877079e15d42ff80cb038e05c459c812883ff1c2c58981ff078d288e2088bcb0f730c8c5ab8cbd074e288c1d5820502ee2edc3a0815907c60fcc02d84df17e90e86084832307411ca62478edc8bd311643dc43a18bee2eb43b783f5176e1e2c3db809b0e521c94760432380c208340ac42ed985e152422385791d12019c1d0811f008a04b4097814d02a2180c6538be3130a2bbc47e8d271c5a1dbc1fa8b5501360a4c21783dd05d20c8c17688d9058a17a46814b55954228ce03386b106ce28cc5d08cf7059d0e862238e8900ce152448b857916aa278453a893b153a180c29b8ca7130a0e840ac80db01f2041446c8b5708223c54716876b06e6349c73d890311f620c44258ab70fd20e1c1e78b7d1a7a13ac065802516b93c565ab828f127a2eb4218809b1e1f2fbc55043a1927a019c10682051446026c1d080bd175a0b3471686ab0ed60dcc6938a971dd723ec31587e896ab111c74480670a9215e43018ca7130a0eb467f828f16a9288e65e8a23074d34063c98c510e1634026e9c5d303ee32ac39a8bec9aab0a3c46c4a139426230c02d876b082605640f18caa998704b468b44479e1e330c2238d550b42166452b8a7d1e2e2a443af8dd3071e036c0838e8712f9374e2238f1715221d7c6618d551e2a245c54585a114ae123c2cc8a7d0ea215e46e985dd12fa1f0c67f8eeb023e04b4643888d158a2e14544827304c2237a775c7511dd5374e11d85371516123c4cf86870ea21df45ac88e91512222c1308c87023e374a78bcd550eee111c17d4b598c5611945ac864a9e2b1d441c5838d01f6042c0a68f1711bd355654784479986245c2bc84471346269c3a885a10b32265c4ce86030a6e123c2b78aef11fa349c7168f111b79111e66189170af23c543a885a10b323c7c78c8a551502180c34388bb091e1c2c3868447150e1d7c6aa8e6512f5355651c892914c622a46aa8e2d1e3a26e2223c4b3080625ec4dc81f7067e111a78fc5a10af23c7c3018f21007a2a7c53089871e47123c0fb85d3111e37fa790c8a91c5a349c01e8901153e298443b848f1bfd3bae56983ad06623baa78fc5a10ea215e42598f111c5a1dac20986031a4e240443b8dff1df23c6e0fb8eb09e2b330c48b85791e2a3c6c3018a9d154a2c94542875f14be043c34388bb091e0e34385870d1e3e39947824f1f9276292c53a83ef080238b44e18f1d8826349c19f890311f6240442b8ac510ce21dc21f804d0bfe07b458985d519613c6e2598a851e0a043c0fb8ed307193c661c6838b01f6042c087814d11ce3c5e11783ac9e2b30bc6618579096626140fb86030a6e3b4c1c68f1381b624b2788c3f1071a0e2c0a683ad045e3bb2787ca2f144e16646bf43b18c621c2c3f483b09e1b00f44f142ab88ca0aaa68bc3ad1a2e0eaa785c75f0c0632c448d8e5511e607b40ff88a516263c2628c86169e0f00f454f4f05930a16644bd4f0387ea183c2d14f0187ba))) (q (q (ReplayFast.packedGroup 6 0x205e4d3834f10cd1fce40b87f301b62a14301857b0a6e238c259892d1309238e4d38867877e2782424c3f107151fce3f98817985e2a123f9ccb7134e2784259838d0ed326140fb8ed28ecf057405b8714880f17dc2038ac10f151cfe3b9800c8c231a8c526460f87ea183a223cca713090d2e405884883ff095c162834b06b2026a066c12f00ce0d9c16682cf073e3064295871880f7111c48b80cd0ea216842cc807b1516295c53e861116c607fc1d682810d8e205c1c746c7847609ac544862b0d0611945bc8c3883ff111c066875100f6245c545861116c6166453e85a114ae27640ff80db0fe61b1c4be41ff819a166403d8a7d088e245c54586110b42295c0ff897d01e61b1e71782fa8c23168452b848f0b3229f44978579023e04b40978153190e224443a86550c220d9c546461197420b3416788df050209b461c8a8883ff03342cc807b14fa14dc2d08a57125e245c5458751088e0c8c0ff800919fe0eb41d5815905020a4c16082bd013610c40ba8a0f01b21dac1b9874b17ca2a243158611187107fe22380cd0ea22d8c03d88df00b607fa32ac6af1519184643a873e80f703342cc8447122e01ec6bf86030b3216843a885790d8e0e3c32a825904c609a41358a8111861844581812d13023c4456981f70ba601e42088eb48d8f1d4475285990af203ec083810b029a2b4c5b1841111ce25d4460875d1e35195630185990b4215e41c7826304d6184432a8a550e5225ec53f848f0d0604b40fb823f113a2b5c74b46558b421d442bc8b031e221e6c03c8a951a4e23f44c18a5d0ba63a3a308c4b311523c8403c89b914fe2a1c059cd3f1a4d01ee06685990b421d4422389170af201ec0a68b630166272c5158a1f144a180c058848f045625ca059c5990af202cc4ee8a810a6e180c5f68981020a03e446140b38b3216842bc860301621fdc059897b1cd2184454140b18c06036c662810501f2225c24780191bd21e6c2e88ce080f703342cc85a1088e245c2bc80b1023e0114096812f02a601ec5158a1f145a2894301848f0d5e0d9c5f18ba1059a0b3c44888d3050209b443a86c7145101ee05880cd0b32111c48b857900f6219c08f85990b420a9c2bc87f70166295453189291472059c4bd40b3807a02cc308c79b1c29173e3578a830167180c29b8bed130501ee0668599122e01ec5408f070f362a6a03dc0b102a604bc0968045023e03342cc85a1088e15e4301807b14aa123c54185750d5e0d9c4488ba1059a0b3c43a88e7050209b461c8a7e80f7180c0a98151025e04b4022811f0b421d442bc8be3111a22445778ab710ea23f46938e2d0d9e026c059886f07520a042e7803d0caa14dc61c8611003201ec551465594ba1e6c530407b952a0fd403d8adb177e06f2308c367059e1e6c46e826d1531173e34086a90d5e2a54315866f091e2972059c12f008a1d442bc811f0c062f8c57788fd1a4e38b4367809b013a225442b853702a61684208839f176a1e5c3b387690e1a1d64166833906ce195452e83f5091e02cc21f85c103da389428c8b50816303342cc85a10ea2245c2bc80b11456287c5128603091e37fc57788fd075610446378cdc845703cc6f541ff99020562058c0cd0b321d4422389170af202c41d5841103fe08ac4ee8a810b9e2602115c1ff0ea20eac20883ad001e16642d085790fee08ac0ac81e30c2108ae2088293072a04dc030809b045610c452a8a63125228e44bd808b00f11fde4e889d712da180c79146118b3215e430188e30457180c01e8dd319ce38520ffc751075610441d68293018a003c00485990b4215e41ca8137064607fc04d8159037e10c40ba82bd058201e406c876b0e9614d45f2822b13ba290c5368a8114b60dcc73d86031a4e04a448188fb1ac21fdc42587e91a161b141e6422b8b3201e42d0822b06e63652115c76b0af2180c69388fb12021fa443b862b0ade123c52c40b1888e03343a88b630b32245c2bc822b0c22016c058886793ba2a0465089808c2323144738ca1118102c611580cd0ea2056405883ab090b075c53d84328163111c0ac822b019a1d445b18599122e15e475283ab0e2a104405e80b1090a231447388c10b9f180c6e94485882216642d085790b9e00e416786a90d5e121426a84d70a8e18443a6876f16062a0a2e7c5990b4215e411d826d0b9e219c4e889d712da1a0c29b85d316b1219e30181e310ce238e4bd8e671d2d219e3018b031ba6339a2e7c9db1bde29fa115c447019a1d445b18599122e15e43dc80790ed6104c43389dd1266290c5368a8111860dcc29b8e7b0c06349c00d8a13120623ec2e785c310961fa41e783cd0d8a08ac0658ab490cf033422387510f7201e45b185990b4215e4433805b11ce225c466cd27091e240443b8dfe90cf03343a88cff02b11ee61918bad0f7210c4752809a819b0334547486586ce0b3a40bc0fb0216237a409c47d15b630ac1b38b6a8fe704143f941ff864607fa3fac7bd10260a2211fcafd047d1fce07c88de819b033451742ed84b209a446940cd819a111c60882ec8fa700f4542472984b209a447342ed819a111c48b82ec878f3afc1c743a1942e2a92176c57907422c942cb86031bca261457f889d15fa349c71682ed185d0e8654e893b149629d42bc8a5f0b46180c2478549021e0e341c7826b18f22a5c590868302ca) (ReplayFast.packedGroup 6 0x104c693890310ae10fc19c8aa10d6203323b4cea50d9e026c396caa10d62284a395c06716c6057c59786fb821a2362066c0cd096b2e845af44478c06101e542857b088d01be02b80bf00ce01bc3218ea500f612d40848ad5080e29a40b1847b0e3202f45d58b46896b2784033813f153a2a143158537096a1bbe716876b06e6354469344b58d9e1dbc1fa8bd11542026c1068a32817f015c1ca813713c202fc37784b4817f015c037807b13c23a9405f807b15aa11742038a9d14be270c31585810d06123c301824f012e35aa05fc9e114e62a7452f8a85090a370c367876f07ea2a8411d824f17a20d9c4e1809b0df62af2037c0571d4a01ec037872b092e2a5c03386ab15c2132c264847d16be04b40b080bf0e291cae02b89e1096a0e5409b86ef8dde29d4525893b153a297c71689850b02022a377c2a714ea292c49d8a9d14be26142c081670003047c00044b594e6341a037c0571d4a01ec0378a9700ce04fc3558ae116be041424b8e59102504fe09680f902bd01be54b807b00ae04fc550806f096a04242fb890d0aca2b045d38543171e3a9412d8974896b2a74539848594be2a144668e2c80df0fd4037413f80ae02663528aa080df1a94367876f1d4a2f4404d836700c208345d082cf02c209b4096897480af01ec3b4875100ae267c497806f15221d7c04c8b991882317c34087b51516295c3508a890c562ae44dd83d912fa04fc53e810f071a0aac1c7413f9b86377474340f78142080a04cc0571b5101be02b821d0ed1015e3b4875100f6015c5cc8ea50d0201bc62087b50d421ab404c810f071a0e3c15580f71362264466e8a2b027e28a207bcb990d02043c30180f7096a1d7c24286ef1cca16044cb8a5b193226d2377c969130232644b5448594b225fc242858103ee222c44e8ad6896b180c4d48a9f153229844c389c51176123c2c081f7067e12d42a3841115d61e522a3c75115a60ea408f8281148512d639a878d0ade378421f42ab87da09bc12e8ebb0a86304a07bc10f071a1d44454840100f2104c3018d2711f6240447f8ac510ee21d41558485170a26d44df8a3901ee30e2242ca9314b2123c2c0856f0aea14d408f8df51d750aae54f8a9914c2123c61c8581046715d407bc2811a81026604c8cdd144a28ac5148a1f0ebe12d411d8dc2813329cc07b8603013239a45438a9f153229842e980c31d1e228204cc96912f626044bf89771df20aac04c40f794e61d440838df71152100403c8e7d023e1eca037c76900f6015c3bb80f700de337207bc4b30ea23a945cc810f1b9e0d3c1c7856b0aca00dc2a18459045e3ab41d48433090a02440b184bf00d901be3b480570f3612cc3bb806f00f21dac2098603176a240445289831d2e030e2bd8afe813325ec77c8dfe80df1d4477683f10ede004c1c582330a8d015e3b4875100f601bc5108a1b123a26444e5809914621d7c0618b070f6a1a0434a86a11aca28ac5148a1f049218ac30185811176123c385870d0dde015c50080f712e6318411fc8e9012f222c04b823e81ef0dcc2a4875f026e063c084872b120623ec41888ad158a1fa46388c4f1dde14fc3f680f68e5716043018c7f0e5617042e285d50ad61594589845d0a6a146c634472b8ebe2dfc4758efc80af1d44583869514561a045188d65143e22ec38685810c06247c48e8a21072a0f2c02b89731c16399c47481f503ce2bf44278c6e80af1d446b28b070d4204245e5892700ad1bbe51886b9957226c202bc7510d721bbc106805702c5030e0378e57013301bc66d876880df1da43a8807b01322c1c34088e10f6a1a543508d650e5a1cac03789991326242c4c589a9134626844cb875f0c0618ac2c088bb091e39a4385870d1e1625a42e085c50baa04242b2886d0a6a15bc44688ad0fd2313c1ba406f8ea22c1c34083bf13ba24444e689d313c6276c4e8862b0ebe180c2c088bb091e2ae4385870d135639944b6810900de272478589010b8221dc2b285350add01be489875102122f2c0378927118a1ae402b80810185290e61c8581091e37c2493c7490ee2249a02bc6b900ae25d251cc603138a26fc4da88110b02123c70740c3841a030a04cc8e11b7a01ec3b480990ea228e470e8a82947323841df8f0c944738743da409991c236f403d87690ea202643ad4a138a56132a04cc76911c231743b488e10f6a29cc35083bf13ba275c4ed809913a123863b48d4d0ed21e6c47047698ed22a3a3f9c12d16411ece640815c8ed31da451744078212390c20347698fe62a744d388e31426043c1c687690f65284e3018753150a37944c281f70ba615ec29b8619113a222c57e85711a4e047c71683ab142610444088aa494271d4c77683f10ede0e2c009863d0a8f08c43a683e10b76151a4e4cd27139125661f689c4902f35142b247f3951e1fcc51744e989d22ab458947f38fe6205c4d38959021e219a4acce2d082601ec693890311f6215c5628867071a0e3c3b48aa512b2270c2008c611309256619f8b85087e2a5c0f1893f84e609840ae8917825a23623b4c4b30ed1205e3f98817021e238a40bc7f30cca01ec24b89a70c06205c55288e3071a22a41f68985138607dc2ec8e6d0b02297c49f8b85122e1e0a49fc8ef11e622bc452861b1542145c4948a97126718ac3428d24925311e435184c2922f2a8436a8611152d)) (q (ReplayFast.packedGroup 6 0x17446b0881085172054145421f88de192a0ebc27304c2229a0e9c27311ad030e20a841313c901ee139826111b1015e75d80370acd010e1718dcc800301ec02b80010346010c3a88d831ca639845cc86af145a1ed454a877709660bec357898309b63a5c30185d3018622847478a5c8347074405881fe808728bc000805700f6075c021805b00c207440d18753052e1c641d68ead012604b404d8c311de50746033805b0086043c1c7825904d60c7c75d41a380ae075c030800100f60f4c3a281d101f604b406c815d071a074c0d1821e83a3074454743d380ae075c030800100f60f4c07d80cd825a03321e9c05703ae2a3c033806100b6010c5398a9d090a2364147809283af000402b807b0162075c0ffc10f02be0e3c6b9804504b23b0c22a856683af01ec02b8001151e02c40e8c1cf0c0631e45428de5130a0e3c29b8f12839f15ec542416784d61a941c7810b17c902fe147886f0c7202f619683d3047102c607d812d02bd000602b807b072a00043a88e531cc202c45158a1b123a272c5148167144a02f40258067017e287a0b3c751160e1abc51640bd8ea2360c7308a250ea2394c5148a2b145a287c6e1823b049e02f44d840bf891e1a0c09b85370afa11946e184ad0486094c42f886111162adc643856f0aa2073c0638702816301ec02b80011cc202c43a886550eb502f63578b8a8163000402b80bf13ba059c4eb80bd00b6018403389d10b0e02c43fb41678ea22c1c35789de817b02fc02b80010ea23a9403d8d8313ae15ec3a88e5313b627744e889df0fee370c35780bd047604bc43240bf80ae00043a88ea500f6394c0b3805b00c2019c05f8b0705820b0c1d6812d025e052c04d8ebb0d9e1d2c1968458817f01ec000805702ce019c05f875114e607420b3c0bf00ae00043a8807b02ce075c5838a090d5e160452e41d78ea2394c24b81ff14e5059e05f805700021d4403d81d714122c1c35784b5023e136c153898314ba24dc5238a7102cd12d60af8b63080f03f4106c10d003107fe3598c4916e200d459f41d780ae00043a8807b017e07462e7875a817f000402b807b017e016c030806703a229cc05841d180ce018402d87511d4a394c583810900de3aec16082c3025a1d2c22c8093065902c603d805700021d4475280b1023e04bc0e8809a81631d445b180b1019b1c540ae40b181f202c446140bf80f6015c00087511d4a394c05f80cd160e282408486af1cb2058c54a87b5041a111c04d85350d9e01e42c0876b06e6349c7758a5a819b1d446c18a72817f01ec02b80010ea23a9405f8b07021201bc3578e5902c6047c3da820d088e026c29a86cf00f2180c5798d26817f01ec02b80010ea2360c03d805700021d4475280bd025e047c09f8e5303ae026c1068163020a02fc461828f038e2a6a05fc60301b61d4405880cd051e21bc0ff889515de071c20889c1106223f454a824f017d075e3a881d18d9e01e420986031a4e39ec4808a8110ee03320e3c6af0ed103365f180cc817b04fc24b875102be2d8c08288c308aa31240584001951e000451740499c1625ca000c00100ae01ec49e8aa50ebe02f43a98297075a04bc01e8ee9150a23ec5628cb11c1617044c281090ad62e9c51a81c70092124c25882cd10d2058a0e3c5f10cf502f65528a9d092e180c05e898503ee382c2ec8e6911e616044528a5f0c36019c55085170d62132a05ecaa5007a2a1449e80bd025a04bc0e38581096a297a0e3caa5017a047c01e8a850212180c3af81c70e8a2944658891b11d2078c44581630aea019c2478a5e838f2a9405e811f007a2a140848603127a071c0b1806100ce297c38c848f082215d45788810838f2a9405e812f025a047c01e8a850c0624f4106809b0d9e38b4693890110ee15d4550848f03ae297a05ec03d150a24f403781c703a21d1447d8e2d14a2022e5628b7e80df04240ae83230e290006517806f00f6015c00087531d4a0a5c4f089850c0607dc203808b0b02297c033869f07522e24166841104760ce405e843f02c6214c42a80db15fa20a405fcbdd070d022e3018753052e0eb408f808b113a0ea430c85c10ea60a5c1d6812f017e01840a5809b174e3bc205fcb111541022e301888b15fa15c439a8ee880df01ec02b80010ea63a9414b8777031e0eb408f812d025e01bc54285050212183c5d38a350fb20ea2037c603052e1d4c29b857b0ae22bbc47e8d271c5a024c7038061041a1c240b18a35020a187a000c05700f601bc3a28497017e24f44f08a9d130a180c203800114be022c096812f096b2a840ebc0670969022e0338b2f1bea058446c8b5703ae1cb410f40019276292c53a82a7072a04dc2c0808b02ce000471644b58d620d9c5f484b48a13019c1fac4790d56132205fc06f0e8a015c03d84470a121cac4f08a9d150a18ac29b86ef127a019c3a083f517a202fc1d287b70d621da61b382cc8e5701ec4f08a73153a297c54286030d06123c24284651b8614dc04b83f5049e21fc4e1854d0b8239e2284c49700ae01ec3958067027e24f454b86ab09922b84284472b80f601bc3a284470e821d0c02b8a73153a2a5c24283f515423bec3c286a51c7631ec243865a888f042462c40cd8aea123c52a40bf8e822f440b08ef716c101be03d8057017e019c0378447092e3a944c281f70e5604b409787691c5a) (q (ReplayFast.packedGroup 6 0x16643da86af160e2f643a187451ad2093403384cb07ea1c8439787271d020b345a385870e3603f436985651a3a2dc2126c60313fe1d7c4f789e9122a27b42c0848f1cca25bc08485650b82347465886bb11d23c2c20b824c888f000418bc9e104470ecc4fe41ff824a074c000878b0446166426c879b0b9e049c4ef81d1821e07440ff85430629088e09281d30002088c394810f13fa10541a78a75149624ec22389850e5a38b430181f708061dac1bc8d271386240c48088571072212c452843f17be0f3c19c8343067a0b640b48aa109d2160452f8067163e1ac408f82cd05023a4218ac38f04d6319a111c78b024a074c00085790b2e27f420a8603044607dc4f08a75149624ec52f872d08060fc44e18e2d0ed60de46938cab120624042eb85c710ae212c452843f079e2f7c773833d02d234ba111c1250a923c1409287290212380a09cc3b313f5049e2cc80c180ce1acc62484cb08ea0302092c1d3062e0494542813913ae088c2d080670d66360c09387b484470494512800113e6105418b8a8703a604e44eb881111f62b141118a55190625ec083840113722e144408a7e827304945128001076627ca092c3171ade074c3d98317024a1ed43f6803d0d66019c2d089e31b06049e4288d7309962cfc393826b16e504963d983170fda29cc01e85f103a6278c29b860314c229e45278415062a01e476a876b06f239ec09c89031ac20494093884b0ba6170c5ef83cf0d8a05c44028d0a862b14dc30188a91606190c18a47f78d5e1ed23f6c317076617c600085f08f6f22bc4418df30a991ece18b8c2e8a1b27841318393020e261218bc3171a6e14322e7ca6511d903062998091018238042ac4317862e336428643178af6173c20a850d062e0ecc3cd861f13bd0c5e18b85cf0a1a1e6c1d98983080a38a23cbc40519cd0c5e2bd85cf082a14340e98797168a2ccc24583170c3e230218bcb33168a0c5c3cd80188f2f14343cd89df0f170ecc2e7450d950a28bc2e781d30e521434396898507e238b42bd876b0ba607dc20a8eb88e532aa42e74223968a2ccc473872904451cd6716876b1d711cb65a287039d7e0e32286c405020e33bc63c839281cb03946c6450b8a1a142c3cb46b9818a236230fc6030e59173e00085cf0e05183e72c813502bd161e132825711ad13ee07d88d68983096413488d683a700040e9861e86331774454897c83a70c642c3860f0d5a074c3078a310ebe13042c389910002279c18c8a2b0e6a272c087878b0aca159c27d845d0f6628a4342862b0d72204447d88ad1ba2192a35cca310ebe104420d8a01115217f465683ed0d711ece0878a310ebe28ac3c585670aca170400089e7050e11e450f86030b02123c3c68811073215d4520888c8f1b240447f887710ea19aa3c5c10f1462247c3a2838d071e2c1c62f836b0d0228a4155862b0d7119ae2c08687091e387a307c1d30eee33742c3ca2f03a7000430781d3131a26a420a875f0b0e3a344b445878982074c0008ccb1316043c4c6860f0b0e0c640c788a90cd601e23b4c54303ae0e3a335c9a9082a2044480887711f62b14481884b1072180c1bc875f132626643be877b0b8217542e2856518ee14d43a2839d0aee04e4511866b13451d26474877c83a7183c2608587063200041dc872313fe043c0e9896f0e920ee439180c3071a0fb44d6860313fe17647118e0b0b0223bc4f688af18be1d143a7856713f211e44998e8a8e9317643af8c0d1dc9074e00089ff0ebe22a40618ee5120623ec42b8ac503a60f644d641d39152030c3af810f067e2e1421f89f703c60e3c2a781d301ae385c2b246ad8e9e288a307c78b0b0e00041dc85ce83130f740c483e08bef38fc4fc44a38d4e2f32223c405088e17dc3a48541094512d625a89a68983130400089e70c1e106c5008411144a1ab439ac00119951ab63b489ca8c1f1304512858706321cd451885d1145a180c2bd853710220bec47d8901143e2adc43b88a50d5a183a39ac5870eee130466e472d8ba607dc65587350e5913062608dbd09821e2e6a685868f0b017401c472b958a382a0c4c1db03111bbe3b783f1069e0f741c580fb021608c446b46e98216353a307c6170a9a37fc28b8c9089830ee4260454f820e0572260c587000227cc30180010b9e27fc2e8857b1c450d1e52088fa811b0234412834689471e2c37487b684972cfc01b84c8843f092c10f43198dde000430f84c10af2000430789e7132228944b98a2f0b42287c39589cb0f0a180c2e9891d1436288417d8d610a9e28c46768bb50f2e21fc44488831402222c40c88a107e237fc5f186171dce0e2c6c485190942128c11d83191bf51e16208841b14021da66b7876f07e20d3c1c583dd01f6042c11888d28e57323c4c8454f85f628c429b86030ba635846768a01158e153c39589ca8e5b1dac49680790e57036c1a74703800227f2260c4c10ddf16642c341d384c2074a018c0310911130600084c10c3f27d44cf83b9144d13060c78579000204dc2c385a10c1e288448e89e7144a287c3018cdb14621d7c2e884c11ac2227477e460f8002161c2d085790c3e0ee4307461f931a267420a899705f636d2307c9f30b9e17c601e89fe8b9f1e6c4fd4587800215be4d38505945e12d61dc89fc890b1a1c52f43d38cf619d41178db0863f09cc46f42fb8c06) (ReplayFast.packedGroup 6 0x20246ab819d00e60b7c6d0875f1d0e297216fc5dd0efa23bc45788f5103220846428a950077091c6c5823d05720bf416f803b1af5014e0298964893b1d4c61640538b86104c4a6854909f6161c1f78943082a252c21c843b08221d441d48281045e173c208841512962b4c08f823b0ebe17743be88ef110623d440c88e911160bdc39a82a700a609e46d089550a6e15f42a68573093a127c15c405384761d7c2ee877d11de220c47a88191042202420a894b12ae25444828419082e104c00d827312be3adc36f807305fa34cc3ef87d50ffe014c07187bf0c5e08a42a5405383322b242d88b990aa61a0423280530571170e3af8413129a152427d858707de250c2ee877d11de22bc44188f51042202439a85c312c916c62d8853b02e5170e2ee84151296255c482837f087210ec20c841708260e3c06d819d00e634cc3ef883f10360f242e1895f048e1b7c17e8ac917321a046c5823d05bd170e6d08e2f12a9161e209894d082a252c208838b12ca1d44569838d075203440198729023113ee20984110e6a1e2c2c384fb0b861cbc50c8403135d1cbe1f8895889f7105406189ff135a21241a78b9304de13ea2e1c7d716661d441c5838d07521e743974587928e259c2e18b870b0e25123c5c78b082638b439a83ed13861e9c4e047b3929a0fb44a3478b8ebe105420984110e6a1e2c3d987d78fae0e2a3f6c7ed04c60964134889a8fdb2624137825d114d1f5e4e1825d0e051ece39a8411082610543af89650f1701e41c6838b00661e2c599859f0f2e235c12e89ac8f2f2ccc1c68107071600cc06d875115a62e641d48c0b045e0afc19588c11d0e373434d88968f1700cc4a5894715a6097406888da85f31d7c4238ac517be0be43bd4735843a1cd44cf843700922a3c06f8a8c8e6b087421b8049078a2572396c26117910c6e18d89e08d8b22946ad4587878a259218dc6c51291087621b8549043a0c6c024872d0b0d1cbe0198e728e5b259c1e289a90be3037c551431b886e152418d85f10ba2290444f431b843a012418d472987de0e341c5822f1ab91b161e2865593be037c4c545f18c06377a2c4c75f10a6215457e8ac50f261de43848b908b0f0874617430f80f21dbc1f883490d8a0f7210ec30f043a2a3c187c5f10b0e16240fe830f07e2195403c876b08263acc3cb472184d2096400c46558be20c3c1f884050b0e07f42c489850ba6285c39a461f80e60672187c5870b1217c4024830f07760f14363838d071600cc32a818f0232034456984110c3d19561e2838d071600cc32a8d4c8d8f04f44c646c5871a034c3624655968a1e6c32a80188d8b1d441c58ea5006608c44ba46ad81fe044400c465581fe260a187c5870b12195418789848cab17c432a8cef177519564d383c50b0d0c3e075830e8be317c41268e288be309344f045cf863225122c3c04912c61e6c2c345c388221054209894b00f21d4456983a907e20d3c1c580d1045e00cc46d458780922592126c049049a0e6a245ccdd145d111e384873087671f5c43e439b929e0dfc7388bc3072f037c517434599b628ba126c37f00920934622895a849b09341e0804912ba0c6e01e8966849b0f040248b7704990c6606f8962849b01241e0896483ff041c75541af821609cc1c9412788f230041a28566824b0434591404983a601244978127076627640878ec5151e166426c824d0aca125c09241278092049c548875f144e00044fa81d314fa2a3c1d989d9049a14dc18d88e911de220c18c86ad1516125c54686af0eb61d0c6b981ff12fa17740d7857d14ae019c2658b71167e1c9c1c4865c835f29f429b854d035e117462341ff820e22a41c78a0f04d60de40ff431993ea10543af8a7d063623a457e87930e1223bc44185370af2168462b8a57035e2a2c34e874f0cea18a431a880b15120de42328a0f0632153218dc24d196217744be87c3020e2e144408a88835f295c247866514fa14dc4fa888b190e19541cb839b15be0c6c363862915122f9400581ae8767012400089f50766289a18dc48f0d0618ac3f4887111723b82145c0fb071d09365a2848b1666237a0ffca890c562b7a0d7c6a91809049e024821d00922a3a092c1af0629012600081ff024a074c517859909b2125c02480670d6628240938c4917b2132c5f487430e8a11d4390872f0e4e2e841668e950e3603f4369856513e22dc2024c1ff03a60494126800113ce28bc30184d9145616645188a1f145a160424786af160e1d141458811073215d44468ac50092205a145c603146223ec4808ac510ee22942ba811f05160126084804885171594632815c849b07fc66c8a2f03ff04940e9800103fe0934087828b0b32136424b831b0e8a0d1e1c68315035e159218dc7f7160d06be03386b316e206bc0b1428b93fa0a2c5528415021e24f4762881114a20d1a145c597154a1d7c2bc8415054e29d4525872d14be180c64188111c46261448188fb120217542e288a9080220e44258ac510ee38b44e18be706f231dc3b08bdf073a15d4722831b044e123c145424d83fe04940e98001088e166426c8497049a278c4e38415102223ec562858700ce1acc504812709962fa43a2872f174232c446285c117f5161e40888fb158a16644ef89d10d5e320c583896d0e8a042440b424d8766049422381d309b200044fc81ff092e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x104c716841111c632f421d8735045e0a4c15e82bb041601640ac80cf074a236438c802f0c1614b45504059997a01f402c40718006030c01084131c5a1044471853710ce32f43af843b0832105c20a873500e20b5c14782970526082c06788d90036016c0ac8163023e0e942bc859d0e3206ac04e8a4b127629d454e8a5f1a66123c1ba8c8710e222343188ac517ce1df42778a0c85af238c7168cbd07520e9c3a1812d025e08a402d806111b239dc04d422991c60b141b38aa083630e9c097812d11c638b427387dd17f223620d5c4110b0d033e65e812d075605643a2806101b2060404d407191c638b465e8777086e06ac067805981b6238c1478b4b197a238c149820b0a6e1d7c4c285dd1c5e1df46608a5f11ea15e4033880902c2396c0ce812d1816026c02c807117ea0d642948c8a8043104439a87510b3e00841d583a9025a08bc0d8803305bd06c63d380188357238c65e8777086e01f4067c3a7025e052c16283670f6101f629b80db11c61d7c149820b00fa04b407c89850bba38bc6608a5f0af2325a03ec8e30526082c147853701b61d7c46c8105004e01f404d8e5b0af233042ee898480fb036c47187770a9210dc207811d06b201f46458529130a38bc52f402188221cd401080cf05ae18ca0b6c32b1815033e209807908221d441d5812f025a0ea42cf8cbd0a9206c40b6811d04520eac0a4812f025a0ea465e88a7176608d414c8f0107b6026c3b887730356033a0b6c14b0292036c2cf8777020a00b401a8c0b0656026c0b687a71ca601645fa83590622322c292870482db0cac21b898b12d237347178515123220ba02cc4e10ee232ca010c41300f210443a883ab025e04b41d487350b3e32f43af843b082e10dc18c80590b620b5c4c4898b121626641f9853712d21774079877d1c5e23d4477882f1012220c0ce855300e2117401084ed0fb6027404d82990f0a229a02cc411082601e43a883a905020eac097812d0e6a167c65e875f0eee10ec2a4843701b6052c0b6840f023a00d40d883490f4e1c6472982970fba0164740868109b61d7c52e8e87110a25fa1a4c96913161774743877d105e23d438088090a4614a40cc809b02ca0b8c1f187710e7d0c6620887510e6a167c3bb843705ee103c0b682df8b62170c16bc73503630efc0d4c7a713bd05b6108841300f210443a883ab025e04b41d4859f020a06a40d8816d04531e9c437801882db32f40b683bf114e08d414c83e301361dc43b980cf819e352a0b6c8c5046a0a641f1809b0ee21dcc67e80cf8a26149431340c3800610dc4a48e7100a70c644b24003882a104400180530186252c37789fe80a7000c27d82f70826104439a8053019e05b41d08e2d1db62a9475f876f04620f720b6ccbd0ea22b4c2cf83a90f3a04b45cc822f0f4e0afc46e810b04e600a40b1862504160a7c24f40cf929a259c1a783f10ede0d2401983dd01a608c446d40538006104c39a805307420e2a029c07907160fc401dc7a71545000e27d8439082a1cd43af80530006030c48a89ef13d2033c4c6803b047609ac26089f7018a03ec5c286df11ea207c410807105fa05b44b783ef0422324a0b6c75f0832105c2ee807500ee01cc69987bf0c5e0b5c1148b130a722b9a01dc415087627f401d838e819f1cd420a84370efe141201dc75f082a030c454896f0bba1df447a88090e6a167c4f489ef122a106420b80db021603ec0cc819d11ae01d403b8073044a34cc3df853b02da033c5898ae70c5a18c42fb8e8a8007014c27d843b0e6a000c3978797071a1cd420884130ebe00ec599810705be1e2c5a289688faf31e44d3479780060e2a01dc03b00f11cbe2088b330ebe10e42098e2d071608ec01d807b152e2e1436f88f511de208445782fd12660b4454e8753075637dc605403b8b3e1e5a001c0530ebe13ec21c8419082e105420984110e6a000c1c4803b0c661cba3eac98f07de25a2397c23b06fe38b44d383c9115224ec53a898504d6210454b872f0fc51e2e4b482691181075e13581d68e5f01cc5e3458794ea161a319c7510b3e16c42e1c7a7134900ee1c4823b0ebe10e421d8419082e104c20887351c5a0fbc2e18a4b127629d44c285dd0efa23a447a88ef1012208440c88af00761d143a98a9d0a6e24cc54b807b018a04b406c81650332066c078807700e634cc3df863315be08a417e86db11ca16cc589403b94ea0eac1d4812d050208bc46c8273006e00a454b8eb70dbe01cc01d86810d12297c394cdc11541170e65e82f70ea22b4c1d4811f025a1e9c2e1877d0bba260a2e1c59f17321a043d3822f05020a9c11d88e911ea222c40c82b90096058c312820b053e127c6d08273112e230c2be8b0a893f09e435b80370e01000e2098e2d07de000c4c2805309f610ec24f45b1997a1c64030821902c5161e65e893b134e0f2438c8841013a1f8a24fc38f05bf1d7c2ee877d11ea202453a893b1496106420b841101b63afc0ce8199044a2ecc03a807700e62a7469987e70f7e14ec0b680cf10e618c457340038ebe13ec1bf843b083210542098735071e036c3d389830bba0b7c3be83c911d223d441e883b107e2bf440487ff0fde355c0ce819900e634cc02080031c0a05ca16fc73500a6167c5cc86810ea21e9c20883a905021d7c27d84390876106420b84130bba1df447488f515fa) (ReplayFast.packedGroup 6 0x297c25b8313053e0ea41d6842f025a13044e1840b170a0cfc75b818f11d223d457e885718de10fc30480f6898309bc12e88d8896f1674105815d02c604bc53544b38e6a1e9c6748a5c882f269c28a859f0eb5087e08387350ebe1ddc21b80bd0476087c6748a4b127629d454b8ebf130a097457189c311d223d436f833f1d6e2bf4410807700e631bc3c982fd0c0e1824449421f94be1e9c52e40bd81f6042c3a9838b043e33a475f85fb053a18f405e421f843e297a1e4c735153a1e9c54d40f18e8e18f46b9897481c7126439a80e3092603c460d82dd8ea2167c72940f1886e03c454e8a970ea60a5c23283a9075a3ab40968c7905ba2a9477a884918623afa16ecc790afa14dc49e84370ebe10e425b89851ada0e4c1f787d9146903c62cf8b991cc2136a071c4990e6a10dc16e80e301e22a74552875305520d3c1c7807b025a0eb41e483aa855318d43a980fb1d7e01ec14e819790920cb2078c59f0f3a38fc54f40e385ba1cd401d8a9d134e2a5c55282a91386091c19f84b3130a1a242328a751276292c24c84930a6e15f40cb864b1b16193c314873b0e661b8420b834f1c5a038c43f8889108a2bf442b8bdf0f261e5414d831d11c9038e34484650c96307c2a680f101c6172c6be44178afa1d4c06d8ebf183a0a7443f88370cfd0f26768829f0865065e45a88b310ae221c21f8551032e153216ec3c9082e2a7431a87530ebe126421b84930a6e15f425b838f00f604b41d683ab1da20a7c21988a9130a10e4550845d0d1a0b7432d44178e6a167c3d38e3f15350f263af87350792269c54b84650d12130424c85370afa10e420b85c11b4513065c286df048e3aba25bc0db020e3a1c4c243c9886e1cd424c87770b3e2e643d386b70ebe0f2429b857d081e127e54a898308ca10e62ee8d9115c5103e10f87511d4a167c45482110a9e058c096802900da304c048829d1cde0ea21e4c0db020e3a1c4c1421f871622f41c741f383e6087a1e3cb3300f5087e1a1843e8407080c10f82de8633030c39a42a988062e4c3814203843e199402c873504060aa418c43a58d622ca218cca5f15420ace2ce80670d62149c24b84ca8553080c02c821f0a921264154816784d60e3c5508ebf0c72059a154c203054e1d7c10f837f00b20e540018a970792210c1548ae3170a26144e184010a190aa653a8a4b0ebe23a44778afd115e31bc3c98b2b0e161b7430384ce85471a1c4d342038006016410f82a904061d7c39a89a714be16741518ae3130a084418c42a39542297c35182b313860cfc39a859d0ebe199447488f511e62bf442b879318a21c2c151843f130a078c18cc107127e0e3a159c2711b560f1a151c29b0bba31bc39a8aa114be149c2ce8a7512761d7c309833f087e07143f3887d0a4224ec525849711ca130c371807708ba1f82101c00300b2087c154875f0cca1cd421b849904062b8c4c28211020e0e3c03d826104e604b40ac806d012239bc15183a6840712640018059043e0aa43af87350c2623a447a88ef11162bf442b88830a1631bc3c98c510e16292c49d89a70a6e15f424786090ae6047c15983a5130a0cfc1088107087e0e3c0ac820304e6027403642b38bba0a6c18c42a9952e0aa434289a685532a5c3af873505520acc5718b8514be270c4c2859d081d0ace3af873511d223d44778afd10ae22bc637879318a21c2c4d3893314be270c2ce82b3130a103e108810703fe0574137825d122d0ace49d8a4b05660a6c36e88e4853707cc14d42b39276292c31586470c9211ac159840f087d0aa654b875f0e6a12641548ae3170a385c20bc9851386084408381ff080209bc12e8c6d11b201b464f42a991d223bc45b88af134e2a5c31584650c960aa461c43d98ef623bc4578b2b152d0e964e183d91309087e1bf8059072a1cd43a8859f0f3a1e9c10f82a71b06394c1e4883d15461cd43d3853714e2291c54a8a5d074a11942be887f11d21d8c2a68e350bb6216210fc7350f4e1e74551800300b2087c39a87a70ebe2a546d08a5d082e260c2ee83a50e91105e3d3859f0422041c2a7838f025a09841398018874b1d7c3a887a70b3e222c2be848f074a321c10c811f0e290e962be848f190e047c2a7815d1306036c74342ad8a6e15f421a421f8e6a1e9c3ce8aa30e6a167c5cc86650f4e190c35b8499134a1d7c39a87a70b3e2e64340862b157227041ec89830bba1df44748afd0f261c2c47788af043e314463788f510ae22dc5238a71126e14dc30383a50ada19bc15482ad0c9210fc36e840f83e623921d2c5dd0efa23bc44188e90a9a330423580db01c60e3422683ed00f1016602c896486b323a44458afd190e28fc3c9419f852e1d44730819f0cfa2fdc56843498d3a39840cf863e863314dc472857d096d016674187348007000c02c41b1874e04b44718e2d09ce06c413288d880b3016416fc73505772a94061c7a1154101f65c78aa080e31a0c44240598e6a00ee3ce803a8007105439a80030efe27f2010cdbf1ca5000e3bb8413000638b420887350a9210dc061802111c601c411d805907520e9c3a08753025a125c03e81ab11b2139c12d8231019e0f742ce8067081e08440b141ab8476238c014826504da033c2ce8bab0495033e54e8a5f13862a5c5c286df0ffa273a03ec033023a23641188bb080b301c400180c30042)) (q (ReplayFast.packedGroup 6 0x1aa472980211d022dcc4288067163a0c9461484cb060614a41b6413f8e6a1e9c54d85490e6a167c24c813f004309ac3548021028a0e3a09fc7350f4e04fc3ce8aa2827f2a54232857d0a6e1d7c21c80f7093e35c46fb40f7970a1b7c47788af1655008613586a9004103d600e84370ade1cd4078c7a713f60ee44d240e599aa252a01ac06102c5007607b80590e6a152400e8753052e3a9401a80e514be167434f8067075a2e24166812d025e33941b380f117ae1c5c25b809b09ae0c2c2948c8c81e3019c14b869f059a1d4c51a8d7708b60ea41858327096d039639a80350ea63a9414b8499075a04b4097849315421d4c34c8b1115ea02f602d88d8806b167c730401d81ee016439a8549003a00d4028ca5f00ce1cd42ce8497074a2a8201ac7510f4e3a9424b8a5d05ba167c35980671892092c59f8e81059600d419284b6803b065c16f8549017a065c54e8a751496278424c849501ee016439a875f003a15f455080f1152e1a94072874301ea01444748ae317ce261436a821116e606ac12d88d9025a03e40ae40f581ca1d0c0cb8a4b127629d454e8549017a278439a805901ee126424a801d0afa2a843af80f1152e1a94247820310be23a45718be7130a1b545b9865b0356096c22e88d9095a012c09f40e5832e24ec53a8a9d0a9202f44f0873500b203dc24c8495003a15f4550875f01e22a5c352848f0a6e000c154833510fe23a45718be70efa261436a85db0b920844189866308ba31f42a880e501b603d45ae815d023e21c2189c21106250cd6247857d0a6e1d7c49e89e10e6a222c57e8c870f26047c33383ad16c62b7c149838304163a1c73a815d16922612154c197153a1cd402c801d091e15f429b875f066a10e44c282110552217c43f84ad1c721542154c5370ebe016444582a9190e176c08f8ca519810cd60cb8a9d0a9202f44f0873500b203dc24c8495003a15f4550875f01e22a5c352848f08ba117c15488e915c62f9c4c286d50422198c189c1ab04b62d241a942a994ea292c49e80f700b20e54001873511162bf404b8c870f26181c304811f0e160eb45b1885905261fc410581291cea1ae2078c57d08ca03c200ec0bd032e27843af87770a922a7453a8a4b0932125407b80590e6a10dc2bc82a915421a9400e87430e8a0c4c02888e915c62f9c3be89850daa17041088b730cb606ac12d826711b2121c09680f901b213fc0bd8105881206f2028c48f0a6e1d7c05e819701ee01641ca80030e6a222c57e82ad190e1e4c30386090e16199c0828050862700743a18197153a0aa407b8a4b127629d42a480bd0af21cd402c8aa10d4a123c3af8499092a080c42f88e915c62f9c4c286d504222dcc32d81ab04b6117446c84ad025a03e46014203891e14dc3af80bd032e03dc02c839500061cd44458afd012e321c62887930c0e182438581050406176c6d142038c12181c29b885911ca1fc45f08e2b0f922182082c5490932125422e845f0cbe21640d5825b06e900760cb8a9d055203dc525893b14ea152405e89e10af21cd402c8aa10d4a123c29b875f093212541ca8003003a080c43f88e915c62f9c3be89850daa176c2e48211020a0d4c331845d0aa231f407280f507622d7442c880b10e21fc447e8ccf1c55080e05e8059091e14dc2bc89e10ebe29d452580f7072a000c422888b15fa0ab464387930c0e182438586670626014656f820306ee2f4c09485db0f8d00760cb8a9d055203dc5258a750a9202f42bc873500b22a84352848f0a6e1d7c24c8495054e184c19a8ae317ce1df44c286d50bb61724108810506a6198c22e838110be21fc2548be1095a154428f801d076601421c0c0f700b20e54001888b15fa025c64387930c12047c3858b6302b2216402d83758fe22364062812886a706ac12d88d9025a056415e83ac866b02f402c848f0a6e15e43af893b149603dc00188e911de21144458afd012e218c4418c8718a21e4c30386090e160c4c5f0854d0bb62392189c11f13c229d449d8a4b072a119c22f885910da1fc41ba8e2b02523a1c06280cb130a0f3c08287b91c590aa605e8735091e15e44f0875f14ea292c3098a970c561a0c23283d90ec61b5c36e88590fe221ec154885f17d50aa629b83951116025c56f8c870c123b8a101c8e911de2b7c4418c7c820b053408280f916c623620cbc7350f4e1e7455187350f4e2a6c05e873500b203dc16e87a70b3e2a543af846513be15f4078cdc3070a03c207bc0bd11c61cd43d38a3c81e30e0446a40e38eb61e9c35b40bd80b2000c39a820301c602f407b8753052e3a941d483ad1d5a04b40788a35066a026c0308b110692297c63c869f0dfd03de54e8a5b0b3e2e7205ec00300b2080c0718735086e03dc0cb87531d4a087c52f8313055202f2189c21f0ea612dc1c7829f06a601ea05ec21f01f601ec05e421f8b3e38fa0cbca9d1b42296a07bc00300b2080c07b80e30e6a087c3a98ea50626297c5528197071e12dc14f83a9075a0cd409683c9082e23621e4c73500ba00dc39486971541065e3a98437020e042c07d8ebf0bf6294c14e863d025e065c1c48231079210cc19a84179af22a821e4c76f15f606242dd83e0862733a43ce8a60843f2a743ce8a9e81ef000c02c820301c60f2439a8753082e087c21b8ea50ebe1ddc309838f071a12cc49d8a75152e) (ReplayFast.packedGroup 6 0x2c2119c68519310336752810f071e0e342c982ab0982033425b401b80361d44550407980f611e40968d1f0161006e0fb8665054e0014752823300360e3c13082731a2e04b403d897508aa239c2cc8934803700140fb8233086e012433282a700f23a940028a83154227042c9838f003609bc12e84b70032033604880cc80f319943af82a700f108ce0878a8283ef1d7c002895b12ca1d440fb8943186a0fbc200894d128e104c4b18d650f4e25544ae86871932257c3508b990af22ed4247860312021e3443b823283ef1d444a889050ebe258c6b289550d0e1e9c4ae81f70bb20d241c683530d42257c3158e1319321df436e87b311d223d42098afd10ae31bc14d8d0086a72e642bc848f0c06186404b889c86931d7c08b810311b60d4c4af8c990efa0d24474841311ed0d4e3508b990abe098458b4349928e1ecc678410b82160cd6139838e8083010401f866e864f1b743234319878a0f044c543138ea639fa187c41108260c3a185c00d002e25d210fc21f0f69061e0c3807a855709c415543038ea62ee2179c57b158d0b7e6ad84e885bb1d4c33942cb8b8a39520cfc7a7033d03c600780f08577114c6be422b8af608aa159c75318610aa63a985fa81273a9404942898ea60eba128cd9b0d8d08862cb8bf0842b1a3431d4203842e2912022c04509e107fe3a98af4837f0fec5a241b990a208520d5c3f91bed00c627f8030832f0cac11041758ea62a720b3c6a904d6241a0a3c59b173905162be8c1c827f2054144412b930635c407bcb450d5a0e32021c3a91e020f6c3b8804317e903964c4840119de1fb41c540bf8ebe0f340dc8be680f33b7c64c8a9480371d44071859f12c5001603c831900060eec03c89fd078227841e289a7154a1d7c550800504d61a941c780db00361d0c5b9865f0daa1174072401b84d60e3c06d838b086e02fc67a898515c617746af400580f2000c5508aa50ebe0eec4fe83c113c20f144d3893d152e00143a98699052e0ea41d68ead0822047c1b382c704c6270c5c2857f06b100160018079152e0f044f083c5134e2a7407b801b000a098c1c7400580f22a7400d8aa5000a270a02ac6b106ce015414982c6822304c40ba80d880ab1ac41b38801013500163af800300f22a745c288e915fa23bc45786df0c560f044f083c514ea24ec525838d071e08ec3eb864d018a11ac23785370afe2034405898507de38b4209837b0f261e54002870b0c0e21ca00dc0db0e6a01e40018aa114be149c1e289a70d622a943af83bb13fa0f044f08a75127624f400d82f704c60d6c5c68dc707160b1c0328e2d08020a4c2098985013607bc57185dd037e23a447a858915fa202421f8c51033a028c046401b800615fc0018079154a270c5c288ef110623a406d8aa1078a269c52f86b10c561d7c1dd89fd0782278453a893b00361d0c29b8b3d1b32203440584eb08de17244c280ff19ea31e4147823918960b1c1798e2d0d760df4226401b800601e4552875f170a23a457e8c5111de22bc44188f510121f3c06d8aa114be0f144d386b1077627f41e089e114ea24ec525893d00361e4c3ca870b0b5a01543348111130a33d414782591d5a0d9c16341118ebe2e144748afd18a223d4404885703de17740f9819d033201dc0e58d1880ab1b7c315875f13fa269c53a893b149604dc3248647048209442358873000a14ec40689850a0e33d200dc0db077627f41e089e1078a269c53a8411083210ec1d5886f023e034467a814711b2261400d85dd0c3e015207bc079153a2a9400180790782278454b83c5134e162c23280f71386098c1c58dc7080238b42aa898480f3000c1e283c1026e10dc03c898b01be2f0a03cc7350f3a000c09b873500b2037c0548a5d000604dc39a805901be10dc1e283bb0d8e1d44752807904d60e3c1c580bf01b62a8c3af8e8713060fbc07f8111182503d618586d080f31cd40018059086e0f141dd86c7026e037c1a4858b15362a8c54a80f708ca27046e38d5900f215544c140e58ef62f5459e4059878a170a028c2970ea624f41d68ead02962c4200ec29f053a082c13c802902c5000e001801d00a2014c02c8317096a24f439a854901ca04ac07a8b1c825709ac34986351ae62f9207ac0670b3a0a54148820b1d7e058a072c0e505bd03c6105816302ba0184095809a81cb12d449e87350ebe03c452f859d0d3e019c072898515c623d442b80f502c603ec75f8c7905220b2a07ac1e3041610fc14a8de281e312d439a89fd152e119455080f1130a199409f80e500c21a6424c84370a0a24f424985370afa03d43eb82bd191219e4389809a827f1d7c54b8a4b096a15e429b80f50476098c4e18b850dbe23a447a88ef0ec62bf441088af0f6e1e4c32685db0c5a21ac6c0831d05f903d6083875f152e292c0ff839313860fbc5c287631c5a23a44778379108a2bf44418adf17be1e4c2a6862d063a176c43540f18ebe0512072c211020e058a02cc735003a0144029859f0e9e344439a801d01e1014e02980e480a3007407a8059027e2a7418b8735154201440cb85490932059a0cbc2b314bd0146028873505761d7c54b846501ee270c13181ff130a051629b857d087104fe02c80f5003a1cd43d3813f027304e44ef413f8e6a1e9c2cf8549086e04fc0a28a5d0d66360c03388511b3905163d3859f04d6))) (q (q (ReplayFast.packedGroup 6 0x211442b883115421a940d88e2d06e60f3c638816501b6064421f833901e23a14163825b0fe62362078c293051e0e7c10580f11cea23620d8c431085e0d9c105809b00c231cc0b040cf803a00b40e889650006006c4f084370092124c5828a9d0c8607dc552893d14ea24ec52580cf1c5a06c45bf85c1017e209c63880db041902fe5bf85df0b9a0dcc3af884515fa0f3c1e68c6f0f2631440ca86c3017e23946388b3103e506c600d801d13c20dcc4b2875f086e01240018593127a23a447a884515fa215c41887930e122a8435283cf079a31c40c882d101b610fc19c81b105260a3c05ec20b01e202f40b141b1874e0cdc166812f1701033e2c983cb03a500b600e801b062e00744b280030036278421b80490b2607441ca8a9703ee0a9c52f8aa5127a29d449d8a4b0362033c5c28aa1138602841ad8683046638b4218842f09ce082c04d881d00c214b464588d9005a058a067c01d12ca006c4f081d1072a2a5c0fb82a714be2a943af893b149623a457e87930e12033c716821f01422a82067c01d12ca000c21b80490b260744552893d086210bc105809b103a01840b0816307460e7c0868b0911b2033c31e8a3483630e5400e8a9703ee07441538a5f154a1d7c00d89e112ca10dc02480030b2624f453a893b1496089c5c2877d1542270c2e080a10c561a0c1198e2d036207fc27382931156082c325881d08ba2364121c10d0ad5089e00e81d1072a2a5c0fb82a714be2a943af801b13c224ec52588e903fe38b410f8a9d02ea30b210fc683044d07fe00d801d12ca2a9445b81d1152e297c1e5849d153a033c61c8281036107de0e881ff03ed08362c985b10e8a15920ffc01d12ca10544fe84131c5a104400d84370092000c2c9893d03a707fc0e981ff05ae0e9c136891683ff0a3c12d82d683ef10440e884131c5a007420a89fd12ca127400d8aa5086e01240018593127a033c27381b103a70a4c105881d043e23620e8c01d0036238a0a3c6350d1a309c32d81ff006f00dc22a41398d46017423e8dc0819b1e3c33640a1953a1a6449e817500a238dc14b8909075a016c096849303fe236201dc01d086e03344b24003803a000c542401d803610dc00e80a10076074c02487a70d522e6409c407995fa0c8201dc079003a10dc01d804880f3007421b80490f4e01e454a413f827e21b203cc01b003a01e40e884370092074c3d384d9153610dc02487a7014204e421b80490f4e0a9c49b8a4714e21d7c3098549072a1d440a38b9914ba1a040fb820d1c5a089c5f38cb11c6a1b742e0823313061784108810900de16ac2b58c17006206d2119c75f044e32c42e08be70dba38d45c283730c5617344368815046622ac62782ab048609546ba816b16a6203a155c8ab104e31c432580db0be508ce42288b715fa0f3461c8c511945089e1b9862b11d223bc42288b715fa2b7c45783cd1872314429f8c4f044e1fd2106c437009207dc75286cf041620741068b851382139c00c821f80b604340b1420d891e18ac3af88e911de22dc57e88af187219b46288c6f05021c2c3048607012602745a88461064d07de208886f075616c4096820c83db043453741d38036007421b80490f4e07441df89a483a310dc0d4804880f301e400e41a3800a34da03cc00500f102862cf8048803b006c00e85ce80a718dc3738bcc803b0efc4a4401b803a00140298a85021e006c4d38881086e01242c9810f127a269c76281d28037014c21b801b0a09014e00e8053014210dc0248599086e1e9c4d281a3141207420e9c565016218840b141a38b32043c3a28851068d02c6033805b1d750286153801d086e074c00d87a71dad014e0028079003b014c00dc005086e006c00e80a1150a269c0d1859300010286002801d003610dc03c85990346087c4d24079886e01243d38a82803b006c002895b12ca33ac4a2801d17321abc4b1401d8ea215e42c8895d0a0e01e400e888112bd006e00d80a101622a9421b80cd81860122058c0a1054e10dc058879d03a502c600d80a1054e10dc10f8aa28143006c663401d822e040c46d401b854e001421b801b03da05d40fb821f150a074c087838f02ea1ddc06685930162270c19f823b153a29d449d81751d4a1d7c1538a97003a1b7c5c28eb7075223a447a841115fa215c410879318de10fc17e831d0d8618240508cf2843f1e9c0e941758ea205d20fbc1ed054e10dc0e981ed00361ddc002843703ee087c542810f0b2602c41c7421f9d4a087c1b58a8083ef07b400d800515422a0c2cf810f071e0e34752875f0eee0a9c21b8a9b19d2103c02b82ab09261d2c2a0801d08160ea4756867f082210bc04d85130e12082c0b180bb15b21704503877c83db006c3af8777000a10dc4ad895112ae25944b0874f1d4a258c3d38695188225740dc81ff0af2180c03c895f1b1e18d44a38675067e1c2438e87111a86345432d89d5120623ec48082730aae157c22a85ab15da1dcc2de885710962b1443b838d018a253420580d90826063c08f843f0ae207b439e877b0efa13bc6d340798c061d7c7328943186a0fbc200894d0166251a00dc75f054e001421b81f70092006c3d38a85021e164c1c7823b04661d142b3856508ba00dc2e0829b00f22a5a14dc6850c56192c3fe877c8467043c1c785930eee03344e18233152e02c603d812d0ece) (ReplayFast.packedGroup 6 0x6a2046cc5101190266066801b019e00145428003026e09ac1c7811702062364147809901e9033600d80030362006c55280cd1c5a104c067800314be0774547858d127a04dc2d48e6b07820bec4c289e1150a0454082413f827e067a0f4c3c5134d04fe08d85f50106120409f41dd80362a9454b8437000604dc0ee8e2d0826033c0028a85077627f41e089e103ee270c36f8b8511de22bc0ff840b0bde045449e8ec50ad211741c7823b0c9a1cec134848909ca0a9c3eb80c511ea20844748afd108a29d449d8a4b041607bc0f481f9087a31bc17e860709e9082e00d80cf152e07747168005150a000c1e089e1077627f40ff8aa508261d7c52f893d149604dc21b81f71386102c36f8b850bde045447488f511de3b141c78afd10ae22bc2b4823b04d231bc3c9843f08ba122432689cf0c0e13943168d8083ef2dec0fb41ff96022eea0fbc263071e045c08188d90a0e0a3c3a182c5047201ac170808f086634845ab41dd803603340ebc00303630eec4fe40cd819e006c54b8003003603340d4c3c113c1067e1f98cb91d26254a0cac24f005904fe46c81011d3d03360668395054e006c552875f14be29d45258003026e124c6e389c30dbe2e1447488ef116e2bf44578c6f0f26181c384813f153a05d414b8d2308e219e209fc62b0d06314461c89cf0e16191c1208461027d033600d8aa514be104424e8a9d0d0618ac0018585091e371c4e18b8511d222dc0668096819f006c02cc0cf134d010e02183aa8037000c00d81950036033c4d4401b8006016400d843701be1ed2072c6a9173209ac1c7855f022e040c22d865e81bf04dc06f401d8dea196a00dc01b000600740e883c5134a1a845cc40e38b0a160c52b401d80b2007400d80030af2038c71681d108261d7c21b8751078a265c4cf83c1190607f43018d27131625a4655890311f6240407281150b82215c43b88a5071e1da421f861d03ae15a419c89a50a2e044432b86590e621f641d5811f0ae21cf417c40e381c60742095c77313a9038e1e087510926038c34786350cea1c241e585790256082c0ff412b83ba1d7c3018d431636027a071c3cb0416038c0ff83c5132e320c4cf40e38af206a40fb818f036207f405e8911139a27444c589dd009e1a1c301848f117604ac071870b0a32067a105c18f078a0c643ea8c3483ef15e40fb81ff878a25a20fbce6b03bb0f144cf41d38782000a02cc01d0036000c21b80590b221aa45cc813c83a310dc1dd825080b301640014021878a269200ec437003a093400e801b000600c400289d7026e1aa40e885a50041074609b85a5173106c64ec897d07de33bc1c58e5d063d010e6c280428037000c1e0801a816702cc2b241a98ebe355c533890103fa1b120cfc51b18a5006e00d80cf1352000c0cac1370be1006e00d8003019e268409b80df152904e62f28cd6825717fc2e2888e81c7187445184ae8167158c2f2810108a9006e00d80cf0166000a05ec3ef186902ce21b813d0776263200dc0cf0036265c001813701be297200dc0cf0036000c09b8493017a038c2c2812b0166195421b81390626127424d829703ba30d433e83ef0fb104e64cf896901ca30d45c287d51a5223a2059c9dd13022a2c61a83ef080238b405989be8257063c095849b1cd6267a095ce6b1515038e09b80e2824b04547628ab081c7038c0cf85c2817b000c09b866501c6049418d85850d0618ac09580bd0d0604dc06f8969091e180c09c80e4817b02f44be802d022a3742095c683134a2a34095848f0c0604e611f8b84824b000c2c281251cd6000c09b80df133d04967358a8c81c706a42c887511d4a038c3d3850701e20416762831481e3045c0818018819f0f1400140bd93b225f43e18c34803700c4001813701be006a018c003000a0f144ce402d8dbe313200ec7a7003700145414003886e00744b2804915421e8400e8aa1005a08ec4b284370092000c2c9893d0062006c23c86a302722c8c32f401b8062007400d89e1154200b411d8965152e2f6c12789a71386019c3588b8a80630074550802d0476259421b80490006164c0e880310d4a028405f803b0c721974180801b003a27841478222814318dc7534031803a006c18b80bd1c5a104c00e8a9703a20a9c52f8aa51542259400d89e1086e0124001859314ea24ec5258395006202844c28683046502fe2f185ea817b007400d896513c210dc0248003005a08ec0e88a97049e270c550835b062e164c2738093017a0a4c36782c50e8a02c205ec93d0179024e07e86fa80df11e43558b65024a36da01dc03b15ca2362028c10d132900ee2418242805b00ec00d801d062e00b40e8801d12ca019c21b80490006164c49e806f074a125c028890880df0074550402d80360074001843712ca07440168985062e00c602485ef0b2604242b58ba7042230ec03785b102c604b41cf805b00c22364049832d04b6095c0188104805b007400d8317003a00b40e889650006006c4f084370092164c2498b05153a190c0fb8aa50ebe29d449d8a4b019e03c45f3877d0b9a13bc2e08ae5036238b41b980bf104e0e1c06d80e101de06542b28b5d079e14d41a541b1803a259400d84370092000c2c9893d086210bc105809b00c205840b1839f021a236412d822881e300744b2875f0036278421b80490006164c49e88e911ea)) (q (ReplayFast.packedGroup 6 0x1d320d1c1a3022e040c2af8b1711a507e613886f71bae0e3a0fbc60303a6253c2c6875111d223bc479888b15fa22bc4528811013e10444b983ab0a8e365c08f8a2b136215c424e8739033626420f9c1ef0a6a1d2c3ac8579071e08ec3a881d3123e16442ca85431d8a289c50f818515a22644514822f0d12234c13789b10ebe180c0168b850c5634d447441ef944a07a601e8d628147028c44188ef1c15079630185748397107c1e781cb0f29077666f866083af1a9c61041d3995201220d1ca2d033a00044c8839703460122000c9cb0e46398c51787a7000106a620e83cd063a1e4a0cec23b033a00cc08188d304c209741c48231035226c20ddc1f1037506a6514810311a608944c8811512e6043c4a780db123a288450d81a9144e07c40e98a01068a28c40ddc5d90375074e4a78a27091625cc0f885d903a61dcc1f0816503321f344798e0a83a725cc2ec86df03e206243ae878103a323cc452809883771b7c3b2878111ea20244108341157606c6169833b05f906a651681a38f4e28ba0cfc4d509c21c1a0cec10305d9066e3448d24830b09cc130845882e704542a18569146e282a0b3cc0104c209cc22b414183aa04ca09fc22f075104e610c8209009104962ab8e0c820b159c5ad856481171704045401d93aa0072061c25b058d02fe36f824f139d02a61298e40814703ac3fc408d80ca131a03ec17d0375014e0a28de70559011e1bd8bc4808b0a3411c401b888e1e42002c26f166602a2001c03103ae000c023803100fa000c09b801b0062014c0028045011a11e405186f30d46198c5e683890c6e156c631408d88f217b42c780bf155615ac3a285430a821bb4330803311b208bc69140458006011c0188045130a01f40018053080a011a022c031152e000c04680470062014c02289c3080601f2022c0a300622a3c00181ef0186011204cc58315ed01160298005006224f400d8003078a01144d38a1707e21ac4716876b0b06180c04c8cab067217040b3825918f2150c09c40c38062001400d86030af2000c0f7805314ea292c24c83c5008a269c50b83f101321ac4716833906861dac69381671956240447f8c79071217042eb85c7114a150c30e85690a3a12f443d8ab310b22a7431686d905b21c2c3f240a380622a8204cc0530062285c1f8843f1a5638b2046c0310186014e04c800500360234018893d0006014c08281e880a700140468031154a000c0298a8f03fa1d7c2bc8603030a32ac1e285d9134e26141358115071d02360018031152e06a401880030362066c0928031138600140018053151e07f4552875f14ea24ec21b83c5008a05044d384011c5a098c4c28c61071e176447488f501b6045c0818afd10ae20240ce88d9087e079405182b3011a2a72092c0310336270c0928005154a000c0298a8f0822104c716813f02e5066e0188aa500a62a3c5c288e915fa20440c2c03100062a940298a8f000a104c71680bd02e726142c18e6a824b00c42bc8053151e2a947358985024a270c200807c824b00c42bc8053151e2a940028e6b130a2e144748afd017a349c71640538062074c02989e0817f163c3a58637017e2aaa029c125003600142c78aa10a4e1a8c494817300a602fa0b9caab092e150c03d8c00820b11e4355826b0cbe36dc3a18747020904960188003024a06a20a0c3ed160213041c5412580622a5c00280310036000c1dd83c513fa269c09289c304c62a84358835b02cd0496018893d000a006c2c78003078a269c0928045086e0bdc2058031154a000c0028045170a23d4404885711d22bf40a083c5134e0eec4fe801b0b1e0f2c05e898503de07cc21f8aa106720cf4358816718f20e2406285430aca170405f86bb14ea24ec5258c6f0c0e18243f387df0ffe05cc0cd807710e5059e1c782c7022e040c6aa41418062000c1dd89fd000a01141e289a7154a006c2c7893d0822104c24e8e2d153a125c1f6862b13862a8436f8b850a4e1ac41d288ef0986017c457845d08ea193411d838f00aa040c0c288d912a60a3c177400580620012082c639181d03d63a7850e81cb16543538068819f17942b18475136d02a600c825d138101a623c84c9098602ec0348029004e36da018c01b000604dc05480310036000c1e281d10ea235944d2407d80060114002c005150901663b581690c0a2f741e74045878a00860ff89a68037006c022802100060f141e08005134e2784542826b071e045c08188d90c7201f2022c021000606a402c8021152e297c0018585092624ec525801b0eee04dc21b80cf151e16a410e81fd0c062a140ff83a107e2100c2028e2d138626143b58d271956240c4808aa10776170442b8877114a27f40f9843f067a039454e81750d320c4c14b82b3008a19ea072c6030b0a1a0c24788bb0aea1c2c09082de80b3008402c40cf8036030c010c0210133000c023c13707820c6a010c021019e000c09b84370132059c023813d01c71d4428380e48133006c3cd800300360084067879d01c6026409b8a5d152a2a3430181fd01ea38b43b58d271956074447d85c10ea2141c75288ad01e23b141c7838d0ad208ec202845d09362a6c31586830c9503d60a080f1069d033e0d1801a8043006c001879b0041026600d8003026e0f040e8830f0635006e00d809903ad033608b810311b1026600d80030132) (ReplayFast.packedGroup 6 0x1d445cf8b67084a258c2cc812d02da027414783a303da00620b6c449041e05b4104409d8ea2258c21b8cdd173e04bc0968599160e15240128b67084a1eac546809d05320cac00c810d02c600ac49a8daf15da372204ec6030ebe2e7c097812d07960e5421b8a71126e026c04e81ed00320a7411b823507de036c08489830bb2382c03c88e911ea213c57e8809038a07240cc43ef973e04bc04d812d084a058c05c8a6b044e0c64604812b12690ba61648e9b1305062666e8c431ac5011617480448237004c172811b03110fb666e8aa0804b2a840028962800f001c0124151800e054209cc007027106160038184806f001c01b4017800e005a185c007061502ce00380b2828f001c0a34055800e0152093c007024d071e00381c687c3001c2f44289800e0a22104c00704110c0e003830287b3001c49243d3800e24821e8c00719ad0f2600388788677001c19d4367800e0d9a1e2c00712450f060038806877f001c22a43bb800e116a1dcc00709b90ece00384de8763001c22c43af800e134a1a6c00706990e96003876c8747001c38c43a1800e1bc21cdc0070c810e5e0038b228137001c04d4385864a0a82106ce9913cd023630281c50c3100463d487590691003e358852b0119001e49e8011000e003c0018e94804b1994012420b8cca08320b3c1670415010e332804287072ff41054147828e082a189c31304150e0624e820a86fb2c141054127824e082a1bac3d304150a26144820a85530aa410543038606082a1b6c4d904150dae730820a842b085410543598cca3b7a1a9c5110415069e0d3820a85bb0b74105434f97ee082a1a5c49b0415029e053820a8693344c1054347972a082a1a2cc2704150d0e33e820a867f38fc105433d9b66082a19dc83504150ce668a820a866f35e4105432d9aee082a193cc0104150a7e14f820a852b0a5410542918522082a14ec29d04150c7e389820a863b1c44105431b8c7a082a14bc29704150c6633286b6862f1a3c10543158e9e082a187c69904150c06349820a85f71a7410542f98d3e082a177c69b04150bb6348820a85bf1a5c10542d78cca1c6a152c66505490b4633f820a857319e410542b38cee082a155c67b04150a3633a820a84e318d410542558cca125a129c6650d690946559820a849b1a3410542438cca1d52120c1b707fa021211fc55d0ac2058a119c60311162bf42b88c25102100965b38b9f084a0d341f38eff025a083c605402388e6008c012838682a308240a88b4e815302a443642298eca2812113c3e9084a0dba111c05b16d1030e14780c2843f0dcc1e8421d8d462f3210cc76b1629084620880f48377091c0dd420b84162a72106c0131985082e10584371b25016620f80588417000c51541f98b02146c30b40798ebe32c403c88e883ef22b45628c1483e7000451741ef86e635220d1c12d075504f609e87990e72343a0cec76b079e2f7c0b4816b0f8100160d187a9000903d669f8810800b2a0c0ce80f5000907ae49986df116100160e88437000a04244c18cdd03a72044037c72b11f5001600289df134a06740e886031536166449c8437076a27ec3a88bbd19ba1a043538c6f152a13e447d862b115a2b14692806f1382117449a856b0b822dfc50a834d084a11247804005833a269461b810f000a074454d83fb07f22a8c4c188110bb223ec4568ac512661e0c54a86d50d4e2932002c9c107ee00141c941d1886e358a0cec79f154616640e88e3f154610dc6b18a5d0b32180c408858111f624045628877033a047c2b8853503a6260c084820f1749074e7058aa283a310dc6b18a5d0b32269454d860310221604247878d11f624041408287158a21dc4fd81e516ce047c50a8e4f18c2260a0d1c437187a13646c987a919ba32a46b1859909b2204424b88fb12022b1443b80c103462972060c4d90b322e7406041a38b02123c0f2811f033b393c705898282e730e456189ce827b354c3cc40e3849e01241c3846108d2209c6ba8d0c817b007c06387be80df192c3158a9a802f01bc355850917fe096c22b400d89c6005c006801508aa11642b140a38ed6231a024c82d070d00066548049129e04f46548a2d0092253c66e8d63000225cc0518a2503e217643a8875f1aca287c2c68ec6800332a400080491b2e05ca000cca90092253c09e819d195201244a780011362358c66e81a3017a25cc2ec81f101c601244a78a2903a22e120cecca9009205ce1cd89ca81bf07c4733400182e628b406f89910346067400041a383de33720cec38b033a0e320b9c1d3129e05cc09ec9e7077a04f44c84173945a1e6c20489b11ac633743a88173144a35940718a1f145207dc5c2417383d23372071c751145a1a843ad857919ba1d7c3cd8d6303a6253c48f891d1442286c6b281f90372068c50f89b101c60e3c1c681f30c06264411d826104e605cc02788d308ba194c062874d02562804205818f0222082c5158bfd0cea19ec4ea87090e261f6414085ab1a86026c1d5890311f6240404e811f109620645628877114a15c40f2873d0efa2f9c3b085d5041a0ae4250861d03d62c4c20e8da6841b2b143b0833b05f2107c589420b891e1a1c256809710bd04ae3b8812a82e7098413988d30c0615a4105865b172a1d1c5158173091e1a1c4b98097113a027a105c6e713d6194467d81fd8b6a)))) (q (q (q (ReplayFast.packedGroup 6 0x3043a880b0818300f412840b181b610dc3d484071b0e15ec29b8189046621fa052c209006a02940ae404581820b1403083a5074e04bc04d814b07460e3c09687510e8a1d0c1b5844b00b6044446c804504720b84175813d0eee10340a68a85020a02c20a6c03d060504460888b250b422c9c01e813d9a722a92088c4e502220e942218061058a0b3c147839f0eb2080c049843e822313940a880df03ba0a041478111023e04b40978153029a0f64167844b0eb2297c21f81c5154a1e8c3c3813d04a507162bc83d9059e1a0424781c511d237541608403117d0b061ec82cf0eb230e454b86a515d204f2088c1dd051e0a4c14084e502a2037c1d587430e8a1d4452f843f091e024c0ac82031542016c160809b0f462364552811101b226140c18e0b095223a46968a9689cb103c181c4151541077606083a702a60b1209ec41303ba04f422341dd83ba0f82128c093150908a65928e2d04522a9206fc0df04a10a264ed8a99142226f464288f884a30c0c17d828904a22a820e4c6ab03910776136848303b90ec62a183b086ab2c9c65d420186aa0c3c14a82c6815702ac100861889c70d9422544df8b2e2aaa055c0ab0c311376138865c89b7019c2cb8162815702ac30b44d9852e0cb20c0c49305710486090818101350c8e104816285331aac5b240fb81f604b414c4111825a03e41918111013506be72e8b33035e239a25ac4b5150512de1cd83dc896b12dc25a44d389260a32267c263052e0c3c70444b78f522a1225ac003144912ce0488432895f232c38744ab821e015c1c744a98142287220ec541083a2aaa06ec16b01ba0662250c1750e99127e1fd8392893b1ea452e403180620002200c003145d02a620080a8833b10040ce41bb880206ea15dc4010575126e200884e840310041004497880236ea24ac40118ed122e2008d7489131004589448788021eea240c40110b111f620087e688e710043ef447188021f12076c0ed150911be249814688d70024009827488cf124c1be445f8e12028a22dc3fb071511660018d3a88af1e7c69c445595fa24aa176c5bb0b7a1d32142c003136109ce135828a824f0c54142410385da102c0818479064e049c26484c304d609cc0878d04888b0bb41388bcc81c71004071416d888a05b20d4c76b0351072e3b581ca807f00fc3fa401d89aa00721f8c6b107e104e6048813880a3165c028444d8f460fba223c6130f5d10fe30985a2887b184c2d3443b8c2617f221cc6130b5110ce3098530885f184c29944218c2614ba20fc6130c1907ee31081fa883b178c0fd421b843607ea20cc62303f5105e29381fa882b1eb40fd44138b2607ea207c59f03f5102e2c781fa88131eac01e81fa880b1ea41f7440188020fba201c87703c9100653a87a914e10fce3cf83ee87e30d946354349851a0d24364834687df000c0f940a981521b921cbc4790b2e0e5a1e9c3f707190f2e39283d286d708241498899169d094606f825086c70dcc3b281bd036617040b28ccd16fd0d2e087838e865b05d45e0432b8d462d9201ac21700690c9619286c085df0f941c642ad842e0cea14ccb4f040608241d28c5502b10a16177875a846f0a5c5f783a5070108d631c83ba83f7059c54741c988f236dc58685688383150c0c28b0c82cf000c6b1410382ce040c093419d808e067209ec7890895048e3a28209042e10ac1d140178b2e005a090c39b07bd037e1c080610749030622183d9025e0e9a052c12f0135023614e832d19360ea2021c549008616642ca859112c6023452e40978ed61074386813c811b047c09189fb0ea22e7c50a843719ba023416489df013a0a5c1d6408d951a260c052834a80872a0c08f843706d6010c3a889fb0246258c72789830f5633740528d628087047c1b584370eb628243408a5d19ba32a46b1848f0b02180c05289830086023404b80de814b0954052859501822e7406fc963024627ea052c6030ebe297424780a515fa0c843c8870b039102964748e0a808723a444e8a5d091e358c3018cdd0ebe28b40218435055a07942ff873d19621dec2ea81fb11fe21d405289a50d0e19ac45d82850381029608f8a83031e02344b18123024227ec50a875103b102362cc8e4e808733743af8d630c062bbc47e87910e1628b444e8795008623a452e848f03d22a0c3be86030ebe2bbc47e8321113a217c2e085c50baa02345a88963014a146c2cc81090be612aa04ec48f1ac6160c3018cdd0ebe28b406f8373130607a41658a83013a22744748b7f0ef6175409081e5112a2bbc42588fd039606a43c8870b011904864c1848f0c0629c4523811f024627ec0fd890311fe212c43a8c77082210741d3812105021c2c35f867083f7180c190879103831c2c090409d99ba358c3018583091e1d7c4458afd03ca1e54495811f08222b4c4fd408d8ebe180c57788fd0f2a222c44e8a2d14e2291c2e285d510b22d4442681fb0c3a146c52e808d0b2a2bbc47e892b13f60b245ce89df07862692046ca2d142a108c1f48395186a3a8a021c4110ebe108420f808d13f628542e8875103b20fa4541809d026e010a090ca4714e2216454185810382187428d8b510242073401241c1823e29c449b81e303821f7c0fd89630b3239320e4c5d90b02180c73381d31c160b2c0e181f511e62d444528f08838b222c45b8362813b) (ReplayFast.packedGroup 6 0x1d1422581e303aa0504690808b0b06180c48d85c10aca2a9c21c84bb097a0b32045c745083207ec2b2406b87ce2f041c88b6c804f27844b282f7004e2a5c045842517820e443a08c75130a03a455083910e820f8c1d3811f12ca1a941638e85059a030c5cb804b01a202dc03584791c9615e406b840a816f0cbc048855905e2386c398408b804e2a5c716808b08220e9455086a517de105416380c3087220440e98b9711f626142a18ac5136602ca045c3a7023e38b40138a9713c20bdc3bb896515421a941638e85059a030c11d8b970a860ea43a180df14be01ac2c2848f016e112c20a840d08720794059808b1119037e5e6847708f21b543738aa711f2005407485e71309009e4f08965004e0c0c10883a7023e036636f862b0c0606545f388e911162bf42ba86691db1009e2c18302801b269c200805700a62594013823b04c609ac3eb825913862a5c315800d150a0b240ff80cd0a8626141f283fb1c5a2a943b586df154203643c088ef11e622bc452864d139e117452f85670816180c0f8857915ad03660ff83fb154a0b244c280d38bb21052006c9a70802009c3eb826b152e098c4e1805312ca15fc29b800d0e8238444c280eb01b20e3406880d3074e09fc2088e2d0ed6037c55287a50c0607c475840df8afe3af206cc3e507f638b455285dd0ed630fa006c05312ca269c20080270afe09ac54b823b00ae0ea41d683a5023e00347878a5e804f10044d380a500a60b1406c838f011233d4013811901a20e9c220838a81b30e2c0058013134e100406c844116ad036605289a7058a0b1c0298133011e2eac03540d783e21fec70540a5934e2d0c2004089819a0e3a02bc175134e0a5c0298aa1061e0224267835b13c2000c51784d9046e2cd416383811c5a297c23383ad0822348c2498a9701ae0ae43b58709082a180c21c879900ae23ec54280ed156e0512044c9a715420c3c0ba829701120c4c7568367058e1f5c0688401070211041c64089934e2a84187829700a6000c517823706ca0b1c74281750a0e124c1be827c80a7269c0028400808b124c168403f802602543a286f901b2076c1d34037852605d40d282b8806705bc0b48488805f03f4590402980b6388200cc02f0c15001600c8029000a1272014c751008a037c03386b31412075c2d08255049500660028a5f0052083c00c810909b500660148045000a297c5428019007e2d2a00cc029041e037c0228019172e2a5c31582a70fae27840028a5f00ce08ec0718355025e0f641138e2d06e600dc1b7803307fe0ff455289c30ba21d9436f854a806f0e941cf8f0e806700a40028a5f00ce038c09783d9044e083c0b1835506de0ffc1144029854e011400c87d713c22e5c54b80df0c5608ec4c280331c5a00a4542853701e631c40f78826805301140028a5f0a9200a401f82508053001452f8597014a0a4c01440338032001452f804500a600dc46c80890066165c0528e4b0d9d02260228019130a0a9c3eb800514be019c64e808901c72d3c104815881132a1429b82a7008a00643eb89e1023e02c40e7860305e6379c2b84053808a001452f803f845e00a61f88aa08033001452f8067008a08ec00980fb1c8e04b44f08a85169e082408281590182036c07c80d3154a26141798889106231c4716842507d62dba002c499008a08ec06f82a702a2047c096812f07b200142bc815300321f5c24789e1172e2a5c0068a85082600fc46c82571742270c129802903c900fe00c804504ca270c00280df0476054408f8579025a2e5c54b800d150a104c15387d713c2123c0f28aa10053223445680bf038900660a8812d008a1ea4014826d04b60062014c151000a1ea406f85990af2047c022823b152a2a0c006c48f190e3b3c3e5400582a204bc24c80450476037c0068005024608240a4829300521d4472981c700ae2a546e18a82805300340028209169a05440a48123041e086c096804501be0a9c3eb898513c2123c24c860304562a1455086a500ad00360a8812d0932011411d80df00520184161814b074a2e6446c83a304b61d1454b8ebb1b862a12002c151025e0f640968499008a037c0b18033001a0e9404d844b01622d341c4803f02c21d4443781110009003602281630066054409783d9025a126406f80b1007e003446c816117410036058803f008a058c01980db0476037c3a88e5317320afc5b3800d0212041c3cf811104ae180c029400d82a204bc1ec8045006604b424c800504c609641d78088800b1d44022803302a204b408e85490f3e00344378411000902262108089191500361d983b9075e10ec006403f82c61ea406f80450066036c0a8812f07b204b408f823b072a0a9c525893b0b021f5c46c848f13c2089412b825b1742180c0f289c3152e1a0444688910c56290c45688750c92313c33686bd0e1a038c1bb803e80a70a240298a8282c3236412d825282a32d3c104818902c205441818151008a2d3c104818902b2126421f80931542095c12d8b5713862a5c20880f5038b1e8c55241518af206242cc8151081d062602282bd00c20e941d34151969e08240ac87a915061d445b180df008a00cc08889830ba6036c24786031bd1044607c801880e301c452f410580ce2c9c0b04045808a02c620a81d11541011622b8437008a33745524045822201141478293014a)) (q (ReplayFast.packedGroup 6 0x16040b9406d84de117423c8a5d0d0e16042478a0303c900ae2e0827d00561764095402b8212083c72781630aca2d040158745160e12fc036808f017202bc04481b5044e305a13fc405006909f62e085d90ad607a6084812a830b0274095401788f2005c07e85431b9504ae13e898481b3038c6b381e9025612dc06c81c6812311e42cb810f1706061203ac09100e909f6202898281f30cfc18b8315080a06e407c40fb84aa01a207cc0fb01f109e618a8271067e0044076833883b70ab410d413f862a0014078838d071e0cec2208449027e29bc0ed40078ea2001a13bc4b30e6107de12386df03ed09d621b83710419010631586850082123c61c866d05061af4245411182220b32137c035134909b646c80f181e2000c000c0010f3e03de00087a9008503c6001826d01e203dc018805b16023a52136c0030002016c1c5426989fa14042b1425784ae0a2a133caa102a3000c66e402985ee0542013c029004d09961e9802684c71ba4013411b8236009a12fc2f708d509766788026834f069c013425986a6009a10ac215004d001e0038026833f0bdc0cf425785ee2afa129c4c1004d09461b08026814f029c013424b9282009a11cccc9004d08de56e802684670bdc5fa422b9492009a114c3c1004d08961eb802684370d34013421785ee2d1a03fc07f004d0846173802683ff0c1401341fb85ee1c1a040c081004d07a6172802683bb0d5c01341db85ee09e20ecc2f704e9021e17b8086810b0bdc04241d5861a009a041c083004d073e17b8276838f0c2401341bf8622009a08ec6eb004d03de12e802681e309bc01340d986ba009a04ec3fd004d016e1fb802680872a0c0e38aa2806f059c5504035954200c40e78c3d006e38b402d809d1d4630f40e88603086e016c0218963006a0db44c1825503aa04744748a5d1116123c2c08574813b301c1f28b010e41016e01b8e2d0ea2001406c81d912c62a8c07b8982806f30f421b805b13f61d440028a0912c629742c2876b19ba074401b860305d2277a01bc7511412124c52e809d05f60a5c1a1803705560d3c16e405b80b6260c61e841b004a03c407bc0b703a103c61ca8aa31d4606fc1fd8b0101e21c8424f405b81ee3a8401ac963000a27ec01a83e91c5a016c20d802480b700d41ff8409154500d621b81d119ba00f44b18005041e30f401281090b32104401a815d02c629245ba805b0a0503de1fc80f683ab382c66e41cf9542000c66e81c7800607a455041af85c6009a0d2c307004d06763a58221072d0616087838f030a159a0c4c3e5186d061e0d78b331cba043c19a83e083031bdc0134173911610d20b7c52b00c613320b4c3690e61058620d80f482a71e8c517415187ca061a0a5c5d50929050e1388b9b179a050a0a4c145150a00f4035414580060c0c5174143868e275418e818082831504555413b84be009a09accd31752150c2a08501061504ce1fd8e5d16663afc093c07b0725048e5678026823b16543598c4900ce11d4265842f042e32d407e80348233099c01341178866156404880bb02232e84152410581be2782081c37908362f7a06fc0df13bd03ee2ab8759062a09c4008828d0d9a28da07cc271069103b6364828c81d716bc30b40e986be009a071c3e7004d037e3d4800313950366153879f0019011618d829d02ea0cdc022405784b6015a067c595019d03461bf80c395f22592059c37f01530f544b240a5801a27f2045c29518d502262a1813480eb043c031832280e711ec08b856680e3102c20e40578c720a6202ac4170816040c12a892880a716540934049862e0d1a013c9c113861ea4142401980ea01cc007c379033900362008303001e269c006828f0802015c029860300322a943af802701121f4a013c019154a25942c18255050208ec13182bd057e09ac4e18a970dbe05cc52f802705923a6c4c24027887a092a00cc2550502376422d83fb152e0af415f826903fe0e34542843d01b62cfc038400f934e014c02b80a5080200340138a85051e259455080190d4a003c52f8415089a2a9424780b7009226142a1890d11b10126552875f14be25942c284390c0602dc4c2868b0165003e1478b6b11b2009c54284790d4a0a4c12a800f121e1d0c195821d057a1c9c263401993c22a5c00c8049089a2a92024c41500aa0fa41fe8e2d13861b7c12788f9028604ec06c401993c22a5c1478293082a113455280490032015605b898480330f24225842d074a0154032852b003232bc13e40498c562a1452f80c3138602dc4c283c90bf2112c20883a5084a01fc1b18e2c804f2a8422c8aa5007a1052006c9a700ae0294200800d13c2009c542805301da02a44b2845913c210947168373154a034452f858b1542037c54b862b0d061194024823b01160b1a06fc6a5082a0b1c11d882a81a33c3c1d240c38d060652054c459154a0e9c08f89e112ca25c4181408b84a61e8c552808b0ba21052045c76514be1a0449d8a4b152e18ac74e84650c8a36b402485390a761b5c36e80a8804f009c035c4591549009e00689a70802029402b8053004e01ac20883a5084a030c18189c30eee022c2ec898507fa084c03f8447037a04042fc8b3504ae0f2a061c42508221704181808b9c5a2dfc5d788e880d70ea401389c300d638b43b283a712ca022c1fe8985060602de2c18d1a8117) (ReplayFast.packedGroup 6 0x74c20882a9084d01460148003005e28bc038809f01f20424340807d00de00e402e8073020a2a9402880e904a204e4095844b0822074a039c05b04b901763408029005e000c517807d013e03e4038806f021200e42a0859700ba016c0398087960209b202ec02f005203e403e8aa50182165c082805d0272018c0b1405d800628bc028c33b084d00e654b854109aa165c55282a7033e0454060812308f60144039805d02de179c0e780870071048e54b86df0ebe0a9c46c8257020a1dec090c8e915fa350c1da870913fa05a419d41158b2e004c08a810500ea043c6e584b10c1d045636f875f0ef623a457e8d43076a1c2419b89fc821315042cb827103fa0502037c2a717d201bc54b8271064e085404882ab045e0762037caa5022a018c5f484d50ebe190c0378709063e350c104809b11f62b14705812b0bce04240bc8241036901be552811500c61504153828d05721d1c18d833b01820e140378dcb033e12e4398411597d215042cb82a70992132c23c852b152e045414682b90e8e0c6c1dd833b15ca27f40cb82a100de16dc198816107c638b208ac52b0a82165c3af8709063e350c104809b11f62b1408a8e0b0256179c0848179158216fa08ac1df02b6382c09540f9805e2594017807d154a0a9c0018a2f15f202dc056c2c90255027e0178aa080fb00bc5508003005e054a038c003005e28bc014868100e202b45508415038a2a5c0ba89fd00fa058471683bd12ca0ed40c4810480fb2a8403e817513fa1d043a2806f01f204ac04f81ab03ed03e63af83bd12ca088470588e915fa24ac4088d431c5a1044384825901c6046c1ee816912a60ebc0d7812080df2a5c3af860313fa292c2d580f90256045436b86dd00de369207cc2c903ed01f63bb817513fa1d043a286d501f2067c08a812b013a179c0fb824b046e033412981ff00f904563af85d90ef223a457e892b102238b420880e304720f7c1e2822101f702dc4b240f98dfa2a5c3bb817513fa1d043a2854901f207ec13489eb03ee2c9408a8965016e04aa07cc1611c5a1b2c07a841107ba0ed41f28104815b05d44fe81f70122027e1de896480e31d043a28743000600bc51780290d020a9c3428a97154211e45e68b650daa06043798b9b04762a94038809109be372c110810503b216dc06d88f9046238b4213842507c501c63a18bcd0daa0a9c4b280fb00e215e43018af9059204ac2ec8e33013d00be01482a7080a001c0178851062a03941ac402f80521a045de40298052073455081d7000603e40f9402983ae000c34082a7080a07cc242827103da13741a3848300520414056831d13aa048c0c382ed034604ec1df80d1025a00ba0d1c2a704be11ba0c3c12303ae1a04202848503da0a9c26e8271044d048e2028485005204140ba8426815b10541a3847f09ba02b40ba849303f20ae2056c27109a500a600181f3082a075c0e18405090a1a040f684dd04c20d1c241807b04e2048c49d8a4b14be000c0f9875f054e068c01481871c5a1b6c371821f13fa106c1bc892b077a240c4808965056e0ad442581ab025602b4019422789260dd210fc0cd076205d425082ed0b6a2cdc2b2812d0871068e202834704e227540a1831d0346124c1c141f9864a09dc36041a38e8205d40cb86d2830f0d1c24184dd04c20ec403d8271005238b40c381f907a1061e2a4855d0872061c7088441025617643c188e915fa24ac4fe8175034507b60eb8405090a000c0f981c30d0206045cd815d0e3a087c1388493051a05d40f6421f8daa09c432c821f020a0ed44fe817509a5087e2a0827104c200a40668e2d0ad207e62e085b50f061284474845513f907b620281ec83ef109c08241ed93fa109c1de8105069625920ebcec9080a297c3448a96839b1a1c52e41c384ce06560018405038a07ca0c8c09d01d20dbc12883a482d314ac0b440758b2e01d20b9c5e70255059e0f6833a82bb101420a840082a318b436c864880670f341e782d3006504fe08a812a81770e6c1ed407580ea0cea05cc025134d02ae19084ae8113001c550406d8f3e010a003c0031ac6001c01e81508097101454a402b880a2a8a003c00702a10096202826e800f101400385991505001e0b380031b0e1ddc2028e190ebe04dc13f802b0096190c137802500da014c31580071c5a07ac65880f111d223d406f84f903de20c4638829b0a6a2c3a003c0530c561014137868504fe062406f81950112001c4fd406d8eee101470c806d13f6106c716808980f2062406f4079880a0ed4137406d880a09bc3218ec914ba24dc52387771c3209fc0158751160e0c6403680df09f2180c03c889f158a07dc7058b7f025638b4107821a80f316041ca875f000604dc0fc8619038632c403c88e911ea126c055847d08e2211457e883118e223446a180ef01c2064438787bf05b6087a036c053186e043c255844902c6057409f80891cbe0d2a025c777080a386413f802b0ebe04dc301826f148e24dc0128a95067e0954025812b017211e40368a5c81730cfc20280b914ba075c0ce84a30d4e1d1413484c3099202ec21740b9880a24dc523826f0c061d7c036c6870b02123c45d870d0e1601b40f285ff039a399c07581f5015f1464244406d8e562232025c33f0c0600ac2028109041e393c0b1811f009601b42b38e4b0a6a075c6588a5d11d2))) (q (q (ReplayFast.packedGroup 6 0x1ef40d8847280570654015800b016e01c2015c405000607cc016813b00562a14022c13f071900ae0ca875f00961b7c0058d9f00e10086039806f1c5a0de4023400f8f4600aa005c089000607cc016804b080a0114226802b0dbe1d7c2ec877d11d223bc479888b115e229400780a5034a091c0058ab903d6193c39c803d150a01d403e86031045003e022844d0056012c2ec875f0efa23bc45788f5104223a442286df080a000c0f9802d00e601bc010824700160d04327873702a200f4542810f00a2003c0254021808a113401585d90ebe1df44748afd080a000c0f9802d00c62a1401083e500ef24ac7164063889a017601e802a808b00b4001810703e500b6082802d029a0092016c00303e62a840828045038600b420a805d1542012c36f824f000607cc70585d911de22bc1e183b512ca069401e80770e761cdc19d864d0d02075c031852b08ba2c94266407780ba012c70588f5106223bc457882111d217643af86df049e01cc0378ecb01de038457e804b0c06350c1908077056a08f46c580ec80ef2bf417e82ff0d8601dc0c98da50a7a16ca02ecaa10ebe012c00181f301a607aa016c00d015201740828045038602941b8800303e62a8405c8415000607cc025875f017e2a1436f824f00e601bc70585d911d223d447788f1106222bc76580db01de0384045807d02fe0254016864d094a129c27b409595fa012c316862f0576180c3df80ab1bf9017602281c3014a003405c8aa1000607cc0d98415009618ac082875f06e202fc54283650dbe1ddc1278e0b0bb200b447488f511de23cc0c78681106622dc41888af114a2c9403383f102223b2c32682170502025406d845d17d204340af805d091a078c08f85170ce2351c1ce40bf8dbe03cc59d8acb1d95011608280bf029a05c408281c3017e000c0f98aa1082a0a9c068804b170a23d441883b5034a23bc457893302ea23a457e888b150a2a843af86df00e601bc00181f3026e05240de807d03ae066c71e8739047a1cec2348ecb0fd6031406381bf02ce2364046871f008906fe2bc8b18837b2a140f48149164a058c0d6c063067505c608280bf019205361e1800700e103260e18003029a07ca05fc26f02ba04140de802b0ebe00940528371000607cc13780b906ca00340258b85015223a447a88ef0292211457e8831115e3b2c01e8a85035a01f405f830f019238b40a084e308520e6c030810d042d032620d81030396028c0d483cf1bf20b6438780c902e2200c46741bd800607cc3d1826e836f05cc2dc8168810f0e4c5808086821304241ed411382262362083c13b020d00ae0158aa481170be426d820906a2022a0dac06705f22c9426d8e5907b2022a086c009021a24c20d9c00d0151058608f8160835b07a426d41ab979e04420b0c281073904860b0812102d1041e083838c834b27f420289fa83470a4406641a180b60082017c0f1005e25920cfc2df0565065e0eb826e8097012c54b412f8272020c0144115825e045200dc5170c2a006a0bfc51902fd06460038aa48117022c104400f8836003c2368032831f2a9452f8a97020a3aa43fe80be83170a9c006418984e212820c3ce2d19f201c20c1c015030615120bfc6e10bae01dc23084f2808f106c4228afd0352040c02380a305b203b63de88c880930c5418b80ed0091019626484c300ca10ba0bec6cd0e2d05ee1388317062a1014155828d067a0ccc38b86c90e590456218811503c105e60c7843a82ef063c0c5412b836604aa0b6c1b5025505a60db812a82c30814095415b840e04aa03fc07f02550206040812a8227044c0954153842604aa0a4c20f025505061f4812a82770fe40954101820204aa07fc0ff0255041e083812a8107020c09541398bea04aa098c17f0255048e0d6812a824305e4095411582ee04aa084c1a1025503e60be812a81eb05ec095403f826200fa008c7570021036609d80d881830c5c13c40bd880a1bf204fc3e5185102762028b9a810f03c4129402f81e200ba00bc19d002d01f652f840514b901ce49d8405126d01c64b2840512c501be5258405148d007626b801c80db09ec0d282f5037d01a6123862f05aa0dec11e822d055e0bf202ace93025500be017800300e628ba017cebf000609945174029837a04aa00fcc0707ca0f1a005c01f000607cc005840500d9007e0a4800b80061a04014802f145e01c40058685152e2a8402a801e80bb0954263401f820a0a9c00f8b9b043a0674068405588f22fcc15380910f46376c4b28aa5019a095402a8069038215a405b8039933604aa00fc541054e2be44b2819d03fa137a005c00b005e0512005c02f0052002c04f8039003e2a5a01ccb9b0889007e01c8029005e000c517807d154a03e402e8105048a180c2cb875f00e224ec52584990dbe2e1407a88e911ea10444458afd106220841908d43076a27f40378e2d18e20ad440f82fd003e0b6416a870f119621743df80bd092214fc2bb406f973e0cb4096816d02ce0aa202ec09100ea043c54b89fd02c201461778e2c807300bc07c8003145e00e4082805b04c609740434039805e01f4552809f0052002c37e8003145e03e43af8681007204ac0908e0a8073000c0178a2f00520644213400b8052000c0178a2f00e2027c07c81090d0201f4037803900ba01cc082800b00262a94028809d0256) (ReplayFast.packedGroup 6 0x344d34063857a08fa006c3650046022c033801d001a018c16382cf04020a4403083bf013603f40c1408f8a82050409881b71475014e059800b8046002c20280df01120c5400a8b99014206e406b874c802b0fbc04481b9018200ac068400b87de2a940058105015a00540878091186e0cec1c783e5011e014c1d880d301b61dd40bb80d90765036e04885bd077203660968b36802b005455040d782ea008c155828d053e05f2001ce510005035611a80028093012400140d38312000a00ec01d000503460bd8002803f007c00140cf81b2000a04fc09f0005005e00b80028183030400140cd9102000a065c119000503260ce8002813b027400140c78266000a05fc135000502f60a1800281772e5c001405780ae000a055c4a90005029e0e48002814709cc00140a18382000a04ac2230005024e5f980028123042c001408d843a000a011c271000500260048022811709340014089862e000a043c0a70005020e1a280028103051c001407b94ee000a03cc125000501de0728002807700ec001407580f6000a039c3f5000501be494800280db1844001406b97ca000a034c3290005019e5ff800280c7197c001405984b6000a029c2610005013e3518002809711fc00140458cb2000a021c65b00050106329800280670604001402f8d4a000a015c26b0005009e23c800280331a9c0014015815a259405b8414801f000c0ba8271049a007410a81810926051c1c180fd025a2c84176801480172a941f780b100060414005802f12ca043c048875f127627f400f8a5f1c5a0de420d800f0276176400c87830dc61b6c013889d0b02180c5da8ee71206212c0194027908a2bf401540198bb238b420d837912761d7c47488f1108a2bf400c8103079e028c0d482191bf20b640b5886b1a120084371846309e5003e0018b33024d0036001824d0141002e00583bd13f9002e001813704e204144d3830117fe09ac193838f03461b42004c64300070fbc0018a4b0f3e000c525800712a2002c07880df004e0112001c003096a01641f7813d0086012c00583ef001e013c082800d04920024029875f0bb2382c14d88e911de23cc44588b7115e229469886dd00c6297c23486030082208a031c00f0086002c1f7804f020a00341e1896500a6002470588f3114a23d4418804b049217643af829b08ba23a431582550c06074c2088063043638b463881ef01b614d46e5406380062c9402981e30c36145c2628155029e392c1d5404380860166003806300e1010e1f7813d00160fbc007804f020a0024025800d0492018c4b281db1c5a0dcc0298e0b11ea20c41c380e101de23bc45788e915fa1dac49d8aa100b2297c0eb8043012a19240f786d70c0614f46d240598096002c1f7804f020a0034124800903b638b41b980531c1623d4418838701b623a457e876b02ea000c59281ad05be391c0b1808d11b2082423d8daf00b1018e007800b07de013c082802787860032007c003004e002c54280f101be27cc02983b5001d009e0d28063020a01e40318105076a0fbc69c89a70012014c5528e0b11d223cc57e88a5004e01dc52f800900a62a942ec875f07de002c0ee80e300d1009e031810500122a940298e0b076e25944748afd00d6269c03b806707de002c0ee805301c6111c35883f1004e06ac5d082d711b20f6c06a8b2e80d70694031810500da01bc031810500da01aa037c00707e60edc4b3406d8012014c3af85d91c1623a44798afd114a0ed41db802512ca269c03b83ef00160774001805301c6069c04981b514be01a62c0815680c7002c07889fd005e0fbc1de81a080b714fc094400980120fba022c00b01e2037c4f4837112a2014c2298451089e293c3af87e9111a2aba004c06f00b60024006c0250019002621b820d001600240378063008a0edc082404781d206140238069023a08440ea807f024602ea034c047025e05cc4a9406380de016e005818500b6041409f808680b70f0c0044013830a056c0a982290736026c0d7810903a90026034807100b6002c0c280530292001410d806f000e07a4223826501d2112c21583a5085a01fc014812b02e60634004801300d9016e034807100de07a4003814900160614029802f00c6016c082875f06e201cc4d3822b088e104403a8e2d010217040b48165079e3344495408180a62dfc22a88e880eb07a40038149030a011c1cd817300fe02f4112812a80e70ed4082406f800612d2034ccbf000e34e202dc9fd000e252a001c05b0006337406440638322259a02dc03d00a5011e01481690106020407a813112a6011c46c405982ea0a7c18f819e80a702c41f740438dba010a028c3b1019d013e02d80f104ca097406640478ee2046a022c0f1034100de0808112801f00943e9800e805b13441ce400f800607cc007826e801700b400580368087177c2308eaf0f0100b6005815c805708641bc8103014618040d48ce2801700b4025800303e601bc039800b00e200ac550826f048e01140f880510eee1b7c3af85d9008e010c70581eb1c5a23d447788f300a60f941c68809115e229403e819701b6013c2c68151047a193c0cc80d7155a032c24b40518056099a022c02d0056000c0f9813b07da1ddc0228042808f012c5c288f510421b7c123834111de22bc40488e915fa21142ec81f100d2016406e81bb01ce)) (q (ReplayFast.packedGroup 5 0xc08289fd076a269a006c0330026033c01b804680072a1400189fd0002297c552800b1c1623a44458581091e074c1cc81e48007002c0548105000200d400b827506ca2a9452f89fd0ebe000c0a081851c5a003400a85c1027205cc5bf8117013a23a43988afd08bd005600580bb0a8627f41b2809503d200042b48243009601140208603022e1cc43a6808f0d9a254a006c9fd14960b1c140841b001a1d7c2c08bb5005a240c47d884b158a32c40a58be68007002c1b28095029207a42718411035601841cd8e2d002a000c05d85430032170409c8b7f010a23a43e8812a803300a42b4804b0109000e00581ab00c207a416383310006026c05581730241005600580330196071c16b82c6801b37e45d18e48800300343cf8000801b2a843d180018162003400380010032259c00a8dc5150d005600a800c803300040068015016e00f44ad4015803206e403b8595004e006420280651412325462d400d954a002c12a800d0fa6165c0648aa1011a1c9c037400d954a03ec000c00d000e00340e8800b001a10dc12a800100321014013859500ee01cc032805700be135426b813900a10036181800d154a00f45428aa1009e0052007c149084a003c20f844b022a0e8200ac0270b2e07a40368093126a392c05f400d801a2a946f68964801b2a1405680c3165a009c00680931541003602b80370072009c05385690a8602ea005c00d006200343cf800d0062074402e800a802304ec1c5838d01fe01d2005c00b0969003e212814100a900360a28459154a1f4c005c011000e100469c8401001a292c552800b06fe003c1818aa10ebe004400281750046022c00d8493051a005438486d51c62350a00dc08b0022009c2cb816f0675003e0068011001e2a8200ac08304be0202006ca4b0019004600d8031002a0c540448405004606e43ad828d0022035c27086c9009201e403d40158036005406f8025076a069200ac089080a00545cc81b90142035c069401b9496116400d800b12ca0e541e180a48037292c22c800c802f00bc01a400d87de2a94550875f00a6002c011808b003a27f41b88415001a109c11d89a7010e005c1b280bb00b2031407e85430086382c47488f511e62bf441888a5070e03bc010801b02f216d42db84e10926074c6a184110e120f8c11982b8803717643af803b0ad215e402286031cce006c30b40438116008c0a4806702e6027405e80630085019e30181490176150c07e8365002e021c011808b00ce27f400e8569008a023c05e8953057a0c740ac873116ea10cc05a816c811f052407e808f01f238b40b6841b043202144818203159a20e40b0400d876a) (q (ReplayFast.packedGroup 4 0x460098ecd0021004e008801700e200542ec800d0ebe16340f880130049005e0008011002a02dc4aa40158eee000c21b80ad01ed004609e8003001a00444b281f10002297c2c68395014a1d7c2ec80138132002444e400f818e2a92006c0b1001e003400981a5000e000c00f8e2d00160a1c301878d1255004e0068437041a0ef4038400d801a000c05c80a30056000400b809101aa01ac08780cc801b09bc05c81a50006027c0348281030d000e00680070005003e000807c801b000c06f840512c60f0c01240098016123c301888b116e2bf4335857512f22ed2001c0b11a7230bc69c8a850016004c0018395000210dc00a8137020a003449d8a4b154a297c0528aa10ebe0a8c2c0848f0c0622ec165870d0e160064240884d001238b400781d31cce079c211400980161d7c3018019091e0b2c00440198dc6175428c8e268013002c1b988bb0e161c34301848f0902121c3f8885b0032209c42f8009009a12b424482b10f1a31fa00cc00b0c06123c422888b15fa072c21a805b03c9003e0a0800e801b002c00081051276292c5528a5f15421d7c1518581091e180c45d870d0e1600342ec8e6701d60b2c0fa81e7015d003601980e90ebe05240c2800d089638b420883a506e6204403f890303aa212c61140158186004e0c580039a72) (ReplayFast.packedGroup 2 0x1f780b10022001c0008011001e000a000c011000e002c001800d0022001405c8001090a004c2ec875f14be24ec525801f0b0238b4301848f117600f400480eb012e1c2c25a889d0a32146c0878ad7071e079c03a8489041604b401f8b210b5605da009c1070005)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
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
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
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
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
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
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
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
  intro h28 h30 h43 h56 h58 h60 h63 h64 h89 h92 h122 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u43 Z3011 43) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3446,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z779,Z4050,Z779,Z779⟩,Z1543,(R u63 Z2385 63)⟩,⟨⟨Z290,Z3708,Z290,Z290⟩,⟨Z917,Z4135,Z917,Z917⟩,Z1756,Z2647⟩,⟨⟨Z473,Z3885,Z473,Z473⟩,Z1115,(R u101 Z1939 101),Z2798⟩,⟨⟨Z637,Z3975,Z637,Z637⟩,(R u28 Z1290 28),(R u43 Z2228 43),(R (R Z3183 u30 30) u58 58)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3534,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z809,Z4068,Z809,Z809⟩,(R u63 Z1572 63),(R u128 Z2477 128)⟩,⟨⟨(R u7 Z336 7),Z3760,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z964,(R (R Z4162 u56 56) u60 60),Z964,Z964⟩,Z1824,Z2684⟩,⟨⟨(R u43 Z500 43),Z3914,(R u43 Z500 43),(R u43 Z500 43)⟩,(R u7 Z1149 7),(R Z2036 u56 56),(R u128 Z2893 128)⟩,⟨⟨Z680,Z3993,Z680,Z680⟩,Z1385,Z2269,(R u128 Z3304 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3585,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z871,Z4092,Z871,Z871⟩,(R u128 Z1636 128),Z2537⟩,⟨⟨(R u71 Z370 71),Z3795,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1006,Z1862,(R u37 Z2710 37)⟩,⟨⟨(R u28 Z558 28),Z3936,(R u28 Z558 28),(R u28 Z558 28)⟩,Z1194,(R u121 Z2096 121),(R u121 Z2935 121)⟩,⟨⟨(R u7 Z710 7),(R Z4013 u56 56),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u28 Z1406 28),Z2329,Z3322⟩⟩,⟨⟨⟨Z184,Z3653,Z184,Z184⟩,⟨Z899,Z4112,Z899,Z899⟩,Z1724,(R Z2592 u122 122)⟩,⟨⟨Z446,Z3854,Z446,Z446⟩,Z1050,(R u101 Z1901 101),Z2772⟩,⟨⟨(R Z597 u92 92),Z3955,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1224,Z2161,(R u57 Z3110 57)⟩,⟨⟨Z754,(R Z4031 u60 60),Z754,Z754⟩,(R Z1498 u89 89),Z2351,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3458,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z790,Z4054,Z790,Z790⟩,Z1548,(R u63 (R u43 Z2401 43) 63)⟩,⟨⟨(R Z298 u69 69),Z3715,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z938,Z4147,Z938,Z938⟩,Z1761,Z2663⟩,⟨⟨Z479,Z3898,Z479,Z479⟩,Z1124,(R u37 (R u7 Z1971 7) 37),Z2806⟩,⟨⟨(R Z647 u69 69),Z3980,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1331,Z2236,(R u128 Z3200 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3564,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u1 Z828 1),Z4073,(R u1 Z828 1),(R u1 Z828 1)⟩,Z1582,Z2488⟩,⟨⟨(R u7 Z342 7),Z3764,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u28 Z972 28),Z1839,Z2688⟩,⟨⟨Z514,Z3921,Z514,Z514⟩,(R u71 Z1165 71),Z2055,(R u128 Z2900 128)⟩,⟨⟨Z684,Z3997,Z684,Z684⟩,(R (R Z1389 u89 89) u92 92),(R Z2274 u107 107),(R u128 Z3308 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3593,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z879,(R Z4096 u56 56),Z879,Z879⟩,(R u128 Z1648 128),(R Z2563 u58 58)⟩,⟨⟨(R u1 Z392 1),Z3820,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1019,Z1868,(R u101 Z2729 101)⟩,⟨⟨Z573,Z3942,Z573,Z573⟩,(R Z1207 u56 56),Z2117,(R u121 Z2940 121)⟩,⟨⟨(R u7 Z719 7),Z4018,(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R u28 Z1418 28) u60 60),Z2335,Z3331⟩⟩,⟨⟨⟨Z188,Z3661,Z188,Z188⟩,⟨Z904,Z4119,Z904,Z904⟩,Z1728,Z2600⟩,⟨⟨Z452,Z3873,Z452,Z452⟩,Z1060,(R u37 Z1907 37),Z2781⟩,⟨⟨Z602,Z3960,Z602,Z602⟩,Z1228,(R Z2168 u122 122),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z764,Z4036,Z764,Z764⟩,Z1529,Z2365,Z3397⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3488,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z797,Z4059,Z797,Z797⟩,Z1553,(R (R Z2434 u107 107) u127 127)⟩,⟨⟨(R u71 Z321 71),Z3721,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z947,Z4151,Z947,Z947⟩,Z1788,Z2676⟩,⟨⟨Z483,Z3903,Z483,Z483⟩,Z1128,(R u101 (R u71 Z1997 71) 101),Z2833⟩,⟨⟨Z653,Z3984,Z653,Z653⟩,(R (R Z1339 u89 89) u122 122),Z2261,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3570,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z843 65),Z4077,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1591,(R u57 Z2499 57)⟩,⟨⟨(R u71 Z362 71),Z3780,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u28 Z978 28),Z1848,Z2692⟩,⟨⟨Z531,Z3928,Z531,Z531⟩,(R u71 Z1172 71),Z2059,Z2908⟩,⟨⟨Z697,Z4002,Z697,Z697⟩,(R Z1393 u89 89),(R u37 Z2294 37),(R u128 (R Z3312 u127 127) 128)⟩⟩,⟨⟨⟨Z162,Z3613,Z162,Z162⟩,⟨Z883,Z4100,Z883,Z883⟩,(R u37 (R u1 Z1677 1) 37),Z2574⟩,⟨⟨(R u65 Z415 65),Z3825,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1023,(R u101 Z1889 101),(R u101 Z2745 101)⟩,⟨⟨Z579,Z3946,Z579,Z579⟩,Z1213,(R Z2141 u58 58),(R u121 Z3029 121)⟩,⟨⟨Z728,Z4022,Z728,Z728⟩,(R Z1472 u30 30),Z2341,Z3341⟩⟩,⟨⟨⟨Z247,Z3668,Z247,Z247⟩,⟨Z908,(R Z4124 u56 56),Z908,Z908⟩,Z1735,(R Z2620 u59 59)⟩,⟨⟨Z458,Z3877,Z458,Z458⟩,(R Z1072 u69 69),(R u37 Z1915 37),Z2788⟩,⟨⟨(R Z621 u5 5),Z3964,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u57 Z1239 57),(R (R u43 Z2193 43) u59 59),(R u121 Z3149 121)⟩,⟨⟨Z771,Z4040,Z771,Z771⟩,Z1533,Z2371,Z3424⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3515,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z802,Z4063,Z802,Z802⟩,(R u63 Z1563 63),(R Z2458 u64 64)⟩,⟨⟨(R u71 Z332 71),Z3746,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z954,Z4156,Z954,Z954⟩,Z1818,Z2680⟩,⟨⟨Z488,Z3907,Z488,Z488⟩,(R u7 Z1139 7),Z2022,(R Z2857 u127 127)⟩,⟨⟨(R Z675 u30 30),Z3988,(R Z675 u30 30),(R Z675 u30 30)⟩,(R u28 Z1347 28),Z2265,(R u63 (R Z3237 u59 59) 63)⟩⟩,⟨⟨⟨Z87,Z3579,Z87,Z87⟩,⟨(R Z859 u89 89),Z4085,(R Z859 u89 89),(R Z859 u89 89)⟩,(R u28 Z1611 28),(R u121 Z2523 121)⟩,⟨⟨(R u71 Z366 71),Z3786,(R u71 Z366 71),(R u71 Z366 71)⟩,Z993,Z1857,Z2699⟩,⟨⟨Z547,(R Z3932 u56 56),Z547,Z547⟩,Z1182,(R u57 Z2070 57),(R u57 Z2926 57)⟩,⟨⟨Z702,Z4008,Z702,Z702⟩,(R u28 Z1399 28),(R u101 Z2317 101),Z3317⟩⟩,⟨⟨⟨Z179,Z3620,Z179,Z179⟩,⟨Z892,Z4108,Z892,Z892⟩,(R u101 (R u65 Z1703 65) 101),Z2586⟩,⟨⟨(R Z436 u89 89),Z3837,(R Z436 u89 89),(R Z436 u89 89)⟩,Z1032,(R u101 Z1895 101),Z2760⟩,⟨⟨(R Z593 u92 92),Z3950,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1220,Z2148,(R u128 Z3095 128)⟩,⟨⟨(R u71 Z742 71),Z4027,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1489,Z2345,Z3372⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3689,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z913,Z4128,Z913,Z913⟩,Z1752,Z2643⟩,⟨⟨Z467,Z3881,Z467,Z467⟩,Z1080,(R u101 Z1934 101),Z2793⟩,⟨⟨Z629,Z3970,Z629,Z629⟩,(R u57 Z1248 57),Z2223,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z775,Z4045,Z775,Z775⟩,Z1538,Z2375,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3447,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z780,Z4051,Z780,Z780⟩,Z1544,(R u63 (R u43 Z2388 43) 63)⟩,⟨⟨Z293,Z3710,Z293,Z293⟩,⟨Z921,(R Z4136 u56 56),Z921,Z921⟩,Z1758,Z2650⟩,⟨⟨Z476,Z3886,Z476,Z476⟩,Z1117,(R u101 Z1940 101),Z2799⟩,⟨⟨Z638,(R Z3976 u56 56),Z638,Z638⟩,(R u28 Z1291 28),(R u43 Z2230 43),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3548,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z810,Z4069,Z810,Z810⟩,Z1574,(R u128 Z2480 128)⟩,⟨⟨(R u7 Z337 7),Z3761,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z966,(R Z4163 u56 56),Z966,Z966⟩,Z1825,Z2685⟩,⟨⟨(R u43 Z503 43),Z3916,(R u43 Z503 43),(R u43 Z503 43)⟩,(R u71 Z1158 71),Z2048,(R u128 Z2894 128)⟩,⟨⟨Z681,Z3994,Z681,Z681⟩,Z1386,(R Z2270 u107 107),(R u128 Z3305 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3586,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z873,Z4093,Z873,Z873⟩,(R u128 Z1641 128),Z2541⟩,⟨⟨Z386,Z3801,Z386,Z386⟩,Z1012,Z1865,(R u37 Z2716 37)⟩,⟨⟨(R u28 Z562 28),Z3939,(R u28 Z562 28),(R u28 Z562 28)⟩,Z1196,(R u121 Z2100 121),(R u121 Z2936 121)⟩,⟨⟨(R u7 Z713 7),(R Z4014 u60 60),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u28 Z1408 28),Z2330,Z3324⟩⟩,⟨⟨⟨Z185,Z3654,Z185,Z185⟩,⟨Z901,Z4114,Z901,Z901⟩,Z1725,(R Z2593 u122 122)⟩,⟨⟨Z447,Z3861,Z447,Z447⟩,Z1051,(R u101 (R Z1904 u69 69) 101),Z2773⟩,⟨⟨(R Z598 u92 92),(R Z3956 u56 56),(R Z598 u92 92),(R Z598 u92 92)⟩,Z1225,(R Z2164 u122 122),(R u57 Z3111 57)⟩,⟨⟨Z758,Z4032,Z758,Z758⟩,(R Z1499 u89 89),Z2356,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3467,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z791,Z4055,Z791,Z791⟩,Z1550,Z2412⟩,⟨⟨(R u7 Z314 7),Z3716,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z940,Z4148,Z940,Z940⟩,Z1763,(R (R Z2672 u56 56) u60 60)⟩,⟨⟨Z480,Z3899,Z480,Z480⟩,Z1125,(R u37 (R u7 Z1973 7) 37),(R u63 Z2817 63)⟩,⟨⟨(R Z649 u69 69),Z3981,(R Z649 u69 69),(R Z649 u69 69)⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2238,(R Z3209 u122 122)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3566,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u1 Z830 1),Z4074,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1584,(R u57 Z2490 57)⟩,⟨⟨(R u7 Z343 7),Z3775,(R u7 Z343 7),(R u7 Z343 7)⟩,Z973,Z1840,Z2689⟩,⟨⟨Z520,Z3922,Z520,Z520⟩,(R u71 Z1167 71),Z2056,(R u128 Z2902 128)⟩,⟨⟨Z685,Z3999,Z685,Z685⟩,(R (R Z1390 u89 89) u92 92),Z2276,(R u128 Z3309 128)⟩⟩,⟨⟨⟨Z141,Z3596,Z141,Z141⟩,⟨Z880,(R Z4097 u60 60),Z880,Z880⟩,(R Z1653 u92 92),(R Z2565 u58 58)⟩,⟨⟨(R u1 Z398 1),Z3821,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1020 u92 92),Z1869,(R u101 Z2736 101)⟩,⟨⟨Z574,Z3943,Z574,Z574⟩,Z1209,Z2126,(R u121 Z2942 121)⟩,⟨⟨(R u7 Z720 7),Z4019,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1447,Z2336,Z3333⟩⟩,⟨⟨⟨Z189,Z3663,Z189,Z189⟩,⟨Z905,Z4121,Z905,Z905⟩,Z1729,Z2610⟩,⟨⟨Z453,Z3874,Z453,Z453⟩,Z1062,(R u37 Z1910 37),Z2783⟩,⟨⟨Z605,Z3961,Z605,Z605⟩,Z1229,(R Z2169 u122 122),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z765,Z4037,Z765,Z765⟩,Z1530,Z2366,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3500,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z798,Z4060,Z798,Z798⟩,(R u63 Z1557 63),Z2435⟩,⟨⟨(R u71 Z322 71),Z3722,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z948,Z4153,Z948,Z948⟩,(R Z1813 u107 107),Z2677⟩,⟨⟨Z484,Z3904,Z484,Z484⟩,Z1129,(R u101 (R u71 Z1999 71) 101),Z2839⟩,⟨⟨Z657,Z3985,Z657,Z657⟩,(R (R Z1340 u92 92) u122 122),Z2262,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3572,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z847 65),Z4080,(R u65 Z847 65),(R u65 Z847 65)⟩,(R Z1603 u127 127),(R u57 Z2503 57)⟩,⟨⟨(R u71 Z363 71),Z3782,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u28 Z981 28),Z1850,Z2693⟩,⟨⟨(R Z541 u107 107),Z3929,(R Z541 u107 107),(R Z541 u107 107)⟩,(R u71 Z1174 71),Z2061,(R u57 Z2923 57)⟩,⟨⟨Z699,Z4004,Z699,Z699⟩,(R u28 Z1395 28),Z2299,(R u128 (R Z3313 u127 127) 128)⟩⟩,⟨⟨⟨Z163,Z3614,Z163,Z163⟩,⟨Z884,Z4104,Z884,Z884⟩,(R u37 (R u1 Z1678 1) 37),Z2577⟩,⟨⟨(R u65 Z418 65),Z3830,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1025,(R u101 Z1890 101),Z2748⟩,⟨⟨Z581,Z3947,Z581,Z581⟩,Z1215,(R Z2142 u58 58),(R u121 Z3040 121)⟩,⟨⟨(R u71 Z733 71),Z4023,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1475,Z2342,Z3351⟩⟩,⟨⟨⟨Z261,Z3670,Z261,Z261⟩,⟨Z910,(R Z4125 u56 56),Z910,Z910⟩,Z1737,Z2632⟩,⟨⟨Z459,Z3878,Z459,Z459⟩,(R Z1073 u69 69),Z1931,Z2790⟩,⟨⟨(R Z625 u5 5),Z3965,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u57 Z1242 57),(R (R u43 Z2194 43) u59 59),(R u121 Z3150 121)⟩,⟨⟨Z772,Z4041,Z772,Z772⟩,Z1534,Z2372,Z3425⟩⟩⟩,⟨⟨⟨⟨Z35,Z3519,Z35,Z35⟩,⟨Z803,Z4065,Z803,Z803⟩,(R u63 Z1566 63),(R Z2459 u64 64)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3756,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z956,(R Z4158 u56 56),Z956,Z956⟩,Z1819,Z2681⟩,⟨⟨Z490,Z3908,Z490,Z490⟩,(R u7 Z1141 7),Z2029,(R Z2858 u127 127)⟩,⟨⟨(R Z676 u30 30),Z3989,(R Z676 u30 30),(R Z676 u30 30)⟩,(R u28 Z1349 28),Z2266,(R u128 Z3301 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3581,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z864,Z4086,Z864,Z864⟩,(R u28 Z1612 28),(R u121 Z2525 121)⟩,⟨⟨(R u71 Z367 71),Z3787,(R u71 Z367 71),(R u71 Z367 71)⟩,Z997,Z1858,Z2700⟩,⟨⟨(R u28 Z549 28),(R Z3933 u60 60),(R u28 Z549 28),(R u28 Z549 28)⟩,Z1183,(R u57 Z2074 57),(R u57 Z2927 57)⟩,⟨⟨Z703,Z4010,Z703,Z703⟩,(R u28 Z1400 28),(R u101 Z2320 101),Z3318⟩⟩,⟨⟨⟨Z181,Z3632,Z181,Z181⟩,⟨Z894,Z4109,Z894,Z894⟩,(R u101 (R u65 Z1704 65) 101),(R Z2588 u122 122)⟩,⟨⟨Z440,Z3839,Z440,Z440⟩,Z1041,(R u101 Z1896 101),Z2762⟩,⟨⟨Z594,Z3951,Z594,Z594⟩,Z1221,Z2152,(R (R Z3102 u92 92) u122 122)⟩,⟨⟨(R u71 Z745 71),Z4028,(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z1494 u89 89),Z2346,Z3373⟩⟩,⟨⟨⟨Z284,Z3690,Z284,Z284⟩,⟨Z914,Z4129,Z914,Z914⟩,Z1753,Z2644⟩,⟨⟨Z469,Z3882,Z469,Z469⟩,Z1092,(R u101 Z1936 101),Z2794⟩,⟨⟨Z631,Z3971,Z631,Z631⟩,(R u57 Z1253 57),(R u43 Z2224 43),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z776,(R Z4046 u56 56),Z776,Z776⟩,Z1539,Z2376,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3449,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z785,Z4052,Z785,Z785⟩,Z1545,(R u63 Z2392 63)⟩,⟨⟨(R Z296 u69 69),Z3712,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z924,(R Z4137 u60 60),Z924,Z924⟩,Z1759,Z2651⟩,⟨⟨Z477,Z3895,Z477,Z477⟩,Z1121,Z1958,Z2800⟩,⟨⟨Z641,(R Z3977 u60 60),Z641,Z641⟩,(R u28 Z1302 28),(R u43 Z2232 43),(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3550,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z811,Z4070,Z811,Z811⟩,Z1580,(R u128 Z2481 128)⟩,⟨⟨(R u7 Z339 7),Z3762,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z969,(R Z4165 u60 60),Z969,Z969⟩,Z1830,Z2686⟩,⟨⟨(R u43 Z509 43),Z3918,(R u43 Z509 43),(R u43 Z509 43)⟩,(R u71 Z1161 71),Z2052,(R u128 Z2896 128)⟩,⟨⟨Z682,(R Z3995 u56 56),Z682,Z682⟩,Z1387,(R Z2271 u107 107),(R u128 Z3306 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3589,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z875,Z4094,Z875,Z875⟩,(R u128 Z1642 128),Z2560⟩,⟨⟨Z387,Z3806,Z387,Z387⟩,(R Z1017 u92 92),Z1866,(R u37 Z2719 37)⟩,⟨⟨(R u28 Z563 28),Z3940,(R u28 Z563 28),(R u28 Z563 28)⟩,Z1199,(R u121 Z2109 121),(R u121 Z2937 121)⟩,⟨⟨(R u7 Z714 7),Z4015,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u28 Z1411 28),Z2332,Z3327⟩⟩,⟨⟨⟨Z186,Z3656,Z186,Z186⟩,⟨Z902,Z4115,Z902,Z902⟩,Z1726,Z2594⟩,⟨⟨Z450,Z3866,Z450,Z450⟩,Z1054,Z1905,(R Z2776 u56 56)⟩,⟨⟨Z599,(R Z3957 u60 60),Z599,Z599⟩,Z1226,(R Z2166 u122 122),(R u57 Z3112 57)⟩,⟨⟨Z759,Z4034,Z759,Z759⟩,Z1527,Z2361,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3469,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z795,Z4056,Z795,Z795⟩,Z1551,(R (R Z2429 u107 107) u127 127)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3718,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z944,(R Z4149 u56 56),Z944,Z944⟩,Z1765,Z2674⟩,⟨⟨Z481,Z3900,Z481,Z481⟩,Z1126,(R u37 (R u7 Z1974 7) 37),(R u63 Z2824 63)⟩,⟨⟨(R Z651 u69 69),Z3982,(R Z651 u69 69),(R Z651 u69 69)⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2241,(R u63 Z3226 63)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3568,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z833,(R Z4075 u56 56),Z833,Z833⟩,Z1585,(R u57 Z2493 57)⟩,⟨⟨Z360,Z3776,Z360,Z360⟩,(R u28 Z975 28),Z1842,Z2690⟩,⟨⟨Z522,Z3925,Z522,Z522⟩,(R u71 Z1169 71),Z2057,(R u128 Z2903 128)⟩,⟨⟨Z687,Z4000,Z687,Z687⟩,(R (R Z1391 u89 89) u92 92),(R u37 Z2278 37),(R u128 Z3310 128)⟩⟩,⟨⟨⟨Z160,Z3608,Z160,Z160⟩,⟨Z881,(R Z4098 u60 60),Z881,Z881⟩,(R u37 (R u1 Z1666 1) 37),(R Z2566 u58 58)⟩,⟨⟨(R u1 Z401 1),Z3823,(R u1 Z401 1),(R u1 Z401 1)⟩,(R Z1021 u92 92),Z1870,(R u101 Z2740 101)⟩,⟨⟨Z576,Z3944,Z576,Z576⟩,Z1210,(R Z2138 u58 58),(R (R u121 (R Z2945 u89 89) 121) u122 122)⟩,⟨⟨(R u7 Z722 7),Z4020,(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z1469 u30 30),Z2339,Z3337⟩⟩,⟨⟨⟨Z190,Z3665,Z190,Z190⟩,⟨Z906,Z4122,Z906,Z906⟩,Z1731,(R Z2615 u59 59)⟩,⟨⟨Z456,Z3875,Z456,Z456⟩,Z1064,(R u37 Z1912 37),Z2784⟩,⟨⟨Z606,Z3962,Z606,Z606⟩,Z1232,(R u43 Z2175 43),(R u57 Z3123 57)⟩,⟨⟨Z768,Z4038,Z768,Z768⟩,Z1531,Z2367,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3501,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z800,(R Z4061 u56 56),Z800,Z800⟩,(R u63 Z1560 63),Z2444⟩,⟨⟨(R u71 Z330 71),Z3724,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z950,(R Z4154 u56 56),Z950,Z950⟩,Z1814,Z2678⟩,⟨⟨Z485,Z3905,Z485,Z485⟩,(R u7 Z1135 7),(R u101 (R u71 Z2000 71) 101),(R Z2853 u127 127)⟩,⟨⟨Z659,Z3986,Z659,Z659⟩,Z1341,Z2263,(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3575,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z849 65),Z4082,(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z1604 u127 127),(R u121 Z2516 121)⟩,⟨⟨(R u71 Z364 71),Z3783,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u28 Z988 28),Z1853,Z2694⟩,⟨⟨(R Z545 u107 107),Z3930,(R Z545 u107 107),(R Z545 u107 107)⟩,(R u71 Z1175 71),Z2064,(R u57 Z2924 57)⟩,⟨⟨Z700,Z4005,Z700,Z700⟩,(R u28 Z1396 28),(R u101 Z2310 101),(R u128 (R Z3314 u127 127) 128)⟩⟩,⟨⟨⟨Z164,Z3615,Z164,Z164⟩,⟨Z887,Z4105,Z887,Z887⟩,(R u101 (R u65 Z1692 65) 101),Z2580⟩,⟨⟨(R u65 Z424 65),Z3833,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1028,(R u101 Z1891 101),Z2753⟩,⟨⟨Z583,Z3948,Z583,Z583⟩,Z1217,(R Z2143 u58 58),(R (R Z3050 u107 107) u127 127)⟩,⟨⟨(R u71 Z736 71),Z4024,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1477,Z2343,Z3353⟩⟩,⟨⟨⟨Z264,Z3675,Z264,Z264⟩,⟨Z911,(R Z4126 u60 60),Z911,Z911⟩,Z1749,Z2641⟩,⟨⟨Z460,Z3879,Z460,Z460⟩,(R Z1075 u69 69),(R u101 Z1932 101),Z2791⟩,⟨⟨Z626,Z3967,Z626,Z626⟩,(R u57 Z1244 57),(R (R u43 Z2195 43) u59 59),(R Z3155 u127 127)⟩,⟨⟨Z773,Z4043,Z773,Z773⟩,Z1536,Z2373,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3525,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z807,Z4066,Z807,Z807⟩,(R u63 Z1568 63),(R Z2460 u64 64)⟩,⟨⟨Z334,Z3758,Z334,Z334⟩,⟨Z958,(R Z4159 u60 60),Z958,Z958⟩,Z1821,Z2682⟩,⟨⟨Z491,Z3909,Z491,Z491⟩,(R u7 Z1145 7),(R Z2034 u56 56),(R u128 Z2887 128)⟩,⟨⟨(R Z678 u30 30),Z3990,(R Z678 u30 30),(R Z678 u30 30)⟩,(R Z1367 u59 59),Z2267,(R u128 Z3302 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3582,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z868,Z4089,Z868,Z868⟩,(R u28 Z1623 28),(R u121 Z2529 121)⟩,⟨⟨(R u71 Z368 71),Z3789,(R u71 Z368 71),(R u71 Z368 71)⟩,Z999,Z1859,(R u37 Z2703 37)⟩,⟨⟨(R u28 Z552 28),(R Z3934 u60 60),(R u28 Z552 28),(R u28 Z552 28)⟩,Z1184,(R u57 (R u43 Z2076 43) 57),(R u57 Z2928 57)⟩,⟨⟨Z704,Z4011,Z704,Z704⟩,(R u28 Z1402 28),(R u101 Z2322 101),Z3319⟩⟩,⟨⟨⟨Z182,Z3645,Z182,Z182⟩,⟨Z895,(R Z4110 u56 56),Z895,Z895⟩,Z1712,(R Z2589 u122 122)⟩,⟨⟨Z441,Z3840,Z441,Z441⟩,(R Z1046 u5 5),(R u101 Z1898 101),Z2770⟩,⟨⟨(R Z595 u92 92),Z3953,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1222,Z2154,Z3105⟩,⟨⟨(R u71 Z748 71),Z4029,(R u71 Z748 71),(R u71 Z748 71)⟩,(R Z1495 u89 89),Z2348,Z3382⟩⟩,⟨⟨⟨Z285,Z3696,Z285,Z285⟩,⟨Z915,Z4133,Z915,Z915⟩,Z1754,Z2645⟩,⟨⟨Z470,Z3883,Z470,Z470⟩,(R Z1098 u30 30),(R u101 Z1937 101),Z2795⟩,⟨⟨Z632,Z3973,Z632,Z632⟩,(R u57 Z1254 57),(R u43 Z2225 43),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z777,(R Z4047 u60 60),Z777,Z777⟩,Z1540,Z2379,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3456,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z787,Z4053,Z787,Z787⟩,Z1546,(R u63 (R u43 Z2394 43) 63)⟩,⟨⟨(R Z297 u69 69),Z3713,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z926,Z4138,Z926,Z926⟩,Z1760,Z2657⟩,⟨⟨Z478,Z3896,Z478,Z478⟩,Z1123,(R u37 (R u7 Z1962 7) 37),Z2804⟩,⟨⟨Z644,Z3978,Z644,Z644⟩,(R (R Z1313 u30 30) u58 58),Z2234,(R u128 Z3199 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3563,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u1 Z823 1),Z4072,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1581,Z2483⟩,⟨⟨(R u7 Z341 7),Z3763,(R u7 Z341 7),(R u7 Z341 7)⟩,Z970,Z1832,Z2687⟩,⟨⟨(R u43 Z512 43),Z3920,(R u43 Z512 43),(R u43 Z512 43)⟩,(R u71 Z1163 71),Z2054,(R u128 Z2899 128)⟩,⟨⟨Z683,(R Z3996 u60 60),Z683,Z683⟩,(R (R Z1388 u89 89) u92 92),(R Z2272 u107 107),(R u128 Z3307 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3591,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z877,(R Z4095 u56 56),Z877,Z877⟩,(R u128 Z1647 128),(R Z2562 u58 58)⟩,⟨⟨(R u1 Z389 1),Z3816,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1018 u92 92),Z1867,Z2722⟩,⟨⟨Z568,Z3941,Z568,Z568⟩,(R Z1205 u56 56),(R Z2112 u107 107),(R u121 Z2939 121)⟩,⟨⟨(R u7 Z716 7),Z4017,(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R u28 Z1416 28) u60 60),Z2333,Z3328⟩⟩,⟨⟨⟨Z187,Z3658,Z187,Z187⟩,⟨Z903,Z4118,Z903,Z903⟩,Z1727,Z2595⟩,⟨⟨Z451,Z3868,Z451,Z451⟩,Z1058,(R u37 Z1906 37),Z2780⟩,⟨⟨Z600,Z3958,Z600,Z600⟩,Z1227,(R Z2167 u122 122),(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨Z762,Z4035,Z762,Z762⟩,Z1528,Z2362,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3477,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z796,Z4058,Z796,Z796⟩,Z1552,(R (R Z2433 u107 107) u127 127)⟩,⟨⟨(R u71 Z320 71),Z3719,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z945,(R Z4150 u60 60),Z945,Z945⟩,(R u43 Z1773 43),Z2675⟩,⟨⟨Z482,Z3902,Z482,Z482⟩,Z1127,(R u101 (R u71 Z1988 71) 101),(R Z2829 u56 56)⟩,⟨⟨Z652,Z3983,Z652,Z652⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2260,(R u63 Z3231 63)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3569,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z840 65),(R Z4076 u60 60),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1590,(R u57 Z2497 57)⟩,⟨⟨(R u71 Z361 71),Z3778,(R u71 Z361 71),(R u71 Z361 71)⟩,Z977,Z1843,Z2691⟩,⟨⟨Z525,Z3926,Z525,Z525⟩,(R u71 Z1171 71),Z2058,(R u128 Z2905 128)⟩,⟨⟨Z694,Z4001,Z694,Z694⟩,(R Z1392 u92 92),(R u37 Z2291 37),(R u128 (R Z3311 u127 127) 128)⟩⟩,⟨⟨⟨Z161,Z3610,Z161,Z161⟩,⟨Z882,Z4099,Z882,Z882⟩,(R u37 (R u1 Z1672 1) 37),(R Z2567 u58 58)⟩,⟨⟨(R u1 Z404 1),Z3824,(R u1 Z404 1),(R u1 Z404 1)⟩,(R Z1022 u92 92),(R u37 (R Z1888 u5 5) 37),(R u101 Z2742 101)⟩,⟨⟨Z577,Z3945,Z577,Z577⟩,Z1212,(R Z2140 u58 58),(R u121 Z3027 121)⟩,⟨⟨(R u7 Z723 7),Z4021,(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1470 u30 30),Z2340,Z3339⟩⟩,⟨⟨⟨Z191,Z3666,Z191,Z191⟩,⟨Z907,Z4123,Z907,Z907⟩,Z1732,(R Z2618 u59 59)⟩,⟨⟨Z457,Z3876,Z457,Z457⟩,Z1067,(R u37 Z1913 37),Z2786⟩,⟨⟨Z609,Z3963,Z609,Z609⟩,Z1233,(R (R u43 Z2191 43) u59 59),(R u121 Z3138 121)⟩,⟨⟨Z770,Z4039,Z770,Z770⟩,Z1532,Z2368,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3505,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z801,(R Z4062 u60 60),Z801,Z801⟩,(R u63 Z1562 63),(R Z2456 u64 64)⟩,⟨⟨(R u71 Z331 71),Z3733,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z952,(R Z4155 u60 60),Z952,Z952⟩,(R Z1817 u107 107),Z2679⟩,⟨⟨Z486,Z3906,Z486,Z486⟩,(R u7 Z1137 7),Z2011,(R Z2856 u127 127)⟩,⟨⟨Z665,Z3987,Z665,Z665⟩,(R u28 Z1344 28),Z2264,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3578,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z853 65),Z4084,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1606,(R u121 Z2519 121)⟩,⟨⟨(R u71 Z365 71),Z3784,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u28 Z990 28),Z1854,Z2696⟩,⟨⟨Z546,(R Z3931 u56 56),Z546,Z546⟩,Z1177,(R u57 (R u43 Z2067 43) 57),(R u57 Z2925 57)⟩,⟨⟨Z701,Z4007,Z701,Z701⟩,(R u28 Z1397 28),(R u101 Z2311 101),(R u128 (R Z3315 u127 127) 128)⟩⟩,⟨⟨⟨Z178,Z3619,Z178,Z178⟩,⟨Z891,Z4107,Z891,Z891⟩,(R u101 (R u65 Z1698 65) 101),Z2583⟩,⟨⟨(R u65 Z428 65),Z3835,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1030,(R u101 Z1892 101),Z2758⟩,⟨⟨Z587,Z3949,Z587,Z587⟩,Z1219,Z2145,(R u128 Z3084 128)⟩,⟨⟨(R u71 Z739 71),Z4025,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1487,Z2344,Z3359⟩⟩,⟨⟨⟨Z267,Z3677,Z267,Z267⟩,⟨Z912,(R Z4127 u60 60),Z912,Z912⟩,Z1750,Z2642⟩,⟨⟨Z462,Z3880,Z462,Z462⟩,Z1076,(R u101 Z1933 101),Z2792⟩,⟨⟨Z628,Z3968,Z628,Z628⟩,(R u57 Z1245 57),(R (R u43 Z2196 43) u59 59),Z3158⟩,⟨⟨Z774,Z4044,Z774,Z774⟩,Z1537,Z2374,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3531,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z808,Z4067,Z808,Z808⟩,(R u63 Z1569 63),(R Z2461 u64 64)⟩,⟨⟨(R u7 Z335 7),Z3759,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z961,Z4160,Z961,Z961⟩,Z1822,Z2683⟩,⟨⟨Z493,Z3910,Z493,Z493⟩,(R u7 Z1148 7),(R Z2035 u56 56),(R u128 Z2890 128)⟩,⟨⟨Z679,Z3992,Z679,Z679⟩,Z1384,Z2268,(R u128 Z3303 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3583,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z869,Z4090,Z869,Z869⟩,(R (R Z1630 u30 30) u64 64),(R u121 Z2532 121)⟩,⟨⟨(R u71 Z369 71),Z3791,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1000,Z1860,(R u37 Z2706 37)⟩,⟨⟨(R u28 Z554 28),Z3935,(R u28 Z554 28),(R u28 Z554 28)⟩,Z1193,(R u57 (R u43 Z2080 43) 57),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z705,Z4012,Z705,Z705⟩,(R u28 Z1405 28),Z2325,Z3321⟩⟩,⟨⟨⟨Z183,Z3652,Z183,Z183⟩,⟨Z897,(R Z4111 u60 60),Z897,Z897⟩,Z1723,(R Z2591 u122 122)⟩,⟨⟨Z444,Z3841,Z444,Z444⟩,(R Z1049 u5 5),(R u101 Z1899 101),Z2771⟩,⟨⟨(R Z596 u92 92),Z3954,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1223,Z2158,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u71 Z749 71),(R Z4030 u56 56),(R u71 Z749 71),(R u71 Z749 71)⟩,(R Z1496 u89 89),Z2349,Z3384⟩⟩,⟨⟨⟨Z287,Z3707,Z287,Z287⟩,⟨Z916,Z4134,Z916,Z916⟩,Z1755,Z2646⟩,⟨⟨Z472,Z3884,Z472,Z472⟩,(R Z1102 u30 30),(R u101 Z1938 101),Z2796⟩,⟨⟨Z635,Z3974,Z635,Z635⟩,Z1288,(R u43 Z2227 43),(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z778,Z4048,Z778,Z778⟩,Z1542,(R u43 Z2383 43),Z3443⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
