import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2480436 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3211559) (lf 286725) (lf 286725)) (lf 55528357404677) (lf 98531217821735768159698950) (lf 130307766132963)) (node (node (lf 647199) (lf 1105999) (lf 647199) (lf 647199)) (lf 486415151055323148) (lf 647239) (lf 59930162339885)) (node (node (lf 14295408773) (lf 125355869110316) (lf 14295408773) (lf 14295408773)) (lf 34638307680295) (lf 9076798002144061571222) (lf 2056437)) (node (node (lf 14832345229) (lf 16912449603) (lf 14832345229) (lf 14832345229)) (lf 140200686117039) (lf 9298154428528259072156) (lf 69827176546366))) (node (node (node (lf 2483134469) (lf 3211591) (lf 2483134469) (lf 2483134469)) (lf 56628540203047) (lf 119310502125705) (lf 468430992672604198)) (node (node (lf 3288473609) (lf 17046683655) (lf 3288473609) (lf 3288473609)) (lf 7449600047) (lf 123709085524113) (lf 139104127393965)) (node (node (lf 118208171548823) (lf 126456051843126) (lf 118208171548823) (lf 118208171548823)) (lf 9076653868811560468630) (lf 977398781112287384) (lf 16980549845)) (node (node (lf 12819095707) (lf 14362001487) (lf 12819095707) (lf 12819095707)) (lf 35738289045536) (lf 123710025195679) (lf 141304359002353))) (node (node (node (lf 319495) (lf 3211615) (lf 319495) (lf 319495)) (lf 11879637129) (lf 876623) (lf 132506789404901)) (node (node (lf 7674638256168252833928) (lf 126454038577176) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879702701) (lf 14295916691) (lf 140203773485231)) (node (node (lf 88520954929301) (lf 138550948364346) (lf 88520954929301) (lf 88520954929301)) (lf 16980074669) (lf 14967070875) (lf 8523833451)) (node (node (lf 123705863954589) (lf 125358553464916) (lf 123705863954589) (lf 123705863954589)) (lf 811075) (lf 123710025212113) (lf 3195139))) (node (node (node (lf 110511187435657) (lf 1277959) (lf 110511187435657) (lf 110511187435657)) (lf 129205167038635) (lf 6241787981) (lf 7449960491)) (node (node (lf 1243039678052057092) (lf 15302099044) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 3691405347) (lf 9003002018649834406084) (lf 141303419314385)) (node (node (lf 1270064574955216914) (lf 13423370312) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 35738356211743) (lf 139103322218715) (lf 68727732019293)) (node (node (lf 1335331) (lf 126459138850916) (lf 1335331) (lf 1335331)) (lf 117111747322053) (lf 7181475939) (lf 3260687)))) (node (node (node (node (lf 1204357) (lf 3195179) (lf 1204357) (lf 1204357)) (lf 15369281699) (lf 8486466157489704943750) (lf 128108474179749)) (node (node (lf 1302673) (lf 14362001415) (lf 1302673) (lf 1302673)) (lf 15906250925) (lf 1695943) (lf 139104396091627)) (node (node (lf 47830433718291) (lf 139649520484396) (lf 47830433718291) (lf 47830433718291)) (lf 34088551858198) (lf 123709622509781) (lf 2056439)) (node (node (lf 2214846487) (lf 13422420040) (lf 2214846487) (lf 2214846487)) (lf 140200551866551) (lf 53332690034719) (lf 141304358887615))) (node (node (node (lf 10000343173) (lf 3244363) (lf 10000343173) (lf 10000343173)) (lf 11745419427) (lf 119310502109321) (lf 131407143526599)) (node (node (lf 5436219409) (lf 100065759117336) (lf 5436219409) (lf 5436219409)) (lf 16040468655) (lf 8265082710607389065360) (lf 9298240007367613317292)) (node (node (lf 118209782145171) (lf 105565599039546) (lf 118209782145171) (lf 118209782145171)) (lf 549473243359428634) (lf 6376104027) (lf 2007253)) (node (node (lf 14966841503) (lf 15301640271) (lf 14966841503) (lf 14966841503)) (lf 35738289045536) (lf 140202699612375) (lf 141304358904001))) (node (node (node (lf 1368199) (lf 3178861) (lf 1368199) (lf 1368199)) (lf 15637815461) (lf 1695949) (lf 16175145191)) (node (node (lf 5570207763) (lf 11544002604) (lf 5570207763) (lf 5570207763)) (lf 132504104607919) (lf 51132995625029) (lf 9372026984762365821102)) (node (node (lf 119307817394327) (lf 109964048269376) (lf 119307817394327) (lf 119307817394327)) (lf 2072769) (lf 1810525) (lf 8255135803)) (node (node (lf 88521223381137) (lf 139652204838996) (lf 88521223381137) (lf 88521223381137)) (lf 1859779) (lf 141302345474257) (lf 3285391))) (node (node (node (lf 1207006482650996740) (lf 12214255623) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 837765199746654370) (lf 7315628109) (lf 16846266603)) (node (node (lf 10537312403) (lf 17046929534) (lf 10537312403) (lf 10537312403)) (lf 1499315) (lf 9003002017000365523092) (lf 8892402629997261095088)) (node (node (lf 102815008776339) (lf 14227767363) (lf 102815008776339) (lf 102815008776339)) (lf 34638576148511) (lf 123709890928845) (lf 68727664902236)) (node (node (lf 3422904355) (lf 16108011622) (lf 3422904355) (lf 3422904355)) (lf 117111478853765) (lf 15772459235) (lf 3227925)))) (node (node (node (node (lf 1335431) (lf 3260721) (lf 1335431) (lf 1335431)) (lf 15369347237) (lf 57729259970569) (lf 9003056068993060733092)) (node (node (lf 1433759) (lf 15301640199) (lf 1433759) (lf 1433759)) (lf 1433647) (lf 53331750395921) (lf 139104396091621)) (node (node (lf 47832446984211) (lf 13087719478) (lf 47832446984211) (lf 47832446984211)) (lf 105015642742935) (lf 123709622509721) (lf 2056419)) (node (node (lf 4228112407) (lf 123158724870216) (lf 4228112407) (lf 4228112407)) (lf 140200551833759) (lf 69825364451415) (lf 140204310388927))) (node (node (node (lf 11074117765) (lf 3178833) (lf 11074117765) (lf 11074117765)) (lf 15503581351) (lf 8560226109437932765320) (lf 9076843046387410583718)) (node (node (lf 11879456909) (lf 13087473688) (lf 11879456909) (lf 11879456909)) (lf 12819226791) (lf 6107603027) (lf 13503516619794991923246)) (node (node (lf 7896026205551422750854) (lf 12482895930) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 9224227823600260169882) (lf 6376087635) (lf 16577781975)) (node (node (lf 53330676293663) (lf 1966159) (lf 53330676293663) (lf 53330676293663)) (lf 17248559295) (lf 9371950412022486253726) (lf 141304224555201))) (node (node (node (lf 9739988966106397196292) (lf 3285391) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 127554490237064) (lf 1794255) (lf 15638241481)) (node (node (lf 10134659219) (lf 1278019) (lf 10134659219) (lf 10134659219)) (lf 132503030833297) (lf 46734747664404) (lf 132507192107217)) (node (node (lf 119307817394313) (lf 117660629778496) (lf 119307817394313) (lf 119307817394313)) (lf 2072733) (lf 53332555767885) (lf 16980598971)) (node (node (lf 123705863938193) (lf 16107880534) (lf 123705863938193) (lf 123705863938193)) (lf 55531042054213) (lf 9445746397716005191888) (lf 3178761))) (node (node (node (lf 112710479126669) (lf 12885426183) (lf 112710479126669) (lf 112710479126669)) (lf 1053944579064422562) (lf 14832738501) (lf 16040943787)) (node (node (lf 10537345173) (lf 11543273516) (lf 10537345173) (lf 10537345173)) (lf 12550856883) (lf 51682885648454) (lf 1007715)) (node (node (lf 981886983952629915) (lf 15033172035) (lf 981886983952629915) (lf 981886983952629915)) (lf 69823216672799) (lf 123709890863261) (lf 17249050845)) (node (node (lf 11476967587) (lf 17047617662) (lf 11476967587) (lf 11476967587)) (lf 8412670172896167502018) (lf 15772442787) (lf 3195163)))) (node (node (node (node (lf 873787397950718084) (lf 3350935) (lf 873787397950718084) (lf 873787397950718084)) (lf 15369347237) (lf 468418346611146760) (lf 56631493189671)) (node (node (lf 1187857) (lf 1966087) (lf 1187857) (lf 1187857)) (lf 7449485359) (lf 132505178579145) (lf 139104396091565)) (node (node (lf 87421443301523) (lf 116560447045686) (lf 87421443301523) (lf 87421443301523)) (lf 1107989974220161190) (lf 119311307448473) (lf 1859763)) (node (node (lf 10805829783) (lf 138551887888456) (lf 10805829783) (lf 10805829783)) (lf 9371810785588751483038) (lf 105785658228184424664121374) (lf 9445881521099733975230))) (node (node (node (lf 13221798021) (lf 3195229) (lf 13221798021) (lf 13221798021)) (lf 8486322024707295297670) (lf 647245) (lf 7047274597)) (node (node (lf 14026940553) (lf 116558433779736) (lf 14026940553) (lf 14026940553)) (lf 1450033) (lf 6107586579) (lf 140203907735783)) (node (node (lf 17593863946260) (lf 123157785346106) (lf 17593863946260) (lf 17593863946260)) (lf 1532077) (lf 14832853203) (lf 8523849851)) (node (node (lf 10625756950164884619280) (lf 17046683727) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 1597507) (lf 53332622934048) (lf 1157564759124213952))) (node (node (node (lf 10268778629) (lf 3187075) (lf 10268778629) (lf 10268778629)) (lf 58827831861283) (lf 1925339) (lf 7449976939)) (node (node (lf 1220629) (lf 1695900) (lf 1220629) (lf 1220629)) (lf 132504104607889) (lf 117112149942421) (lf 141303419363537)) (node (node (lf 972861642219094152) (lf 16107700288) (lf 972861642219094152) (lf 972861642219094152)) (lf 35738356244527) (lf 12839366271999406669900) (lf 16846250171)) (node (node (lf 123708011454609) (lf 126458870415456) (lf 123708011454609) (lf 123708011454609)) (lf 55531042021381) (lf 9445746397715736690848) (lf 3195149))) (node (node (node (lf 253969) (lf 1597575) (lf 253969) (lf 253969)) (lf 59926403964965) (lf 14832738445) (lf 59930565189677)) (node (node (lf 14295441557) (lf 13892943916) (lf 14295441557) (lf 14295441557)) (lf 12550824083) (lf 122610110881991) (lf 811059)) (node (node (lf 14832345243) (lf 15435874371) (lf 14832345243) (lf 14832345243)) (lf 140200686117051) (lf 139103053717661) (lf 69827243663455)) (node (lf 15235113123) (lf 8412670172895966150788) (lf 486445941139456068) (lf 3178785))))) (node (node (node (node (node (lf 286739) (lf 3227943) (lf 286739) (lf 286739)) (lf 1315075282931302404) (lf 127008023060679) (lf 130307497681093)) (node (node (lf 647215) (lf 1695879) (lf 647215) (lf 647215)) (lf 486415151055273996) (lf 778319) (lf 68726792233005)) (node (node (lf 7822122132367603810436) (lf 126455380754476) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 30239992635415) (lf 9076770979996205891734) (lf 2007267)) (node (node (lf 8117288054694580748428) (lf 16913031292) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 140200686117023) (lf 1826911) (lf 69827176415294))) (node (node (node (lf 2483200005) (lf 3227975) (lf 2483200005) (lf 2483200005)) (lf 10846928735012479320070) (lf 128106595147913) (lf 495453140528185382)) (node (node (lf 5435957257) (lf 17046757502) (lf 5435957257) (lf 5435957257)) (lf 11879702699) (lf 132505178546321) (lf 9298240007368016167084)) (node (node (lf 118209782161559) (lf 16107618358) (lf 118209782161559) (lf 118209782161559)) (lf 1531963) (lf 1008925627905540248) (lf 2072821)) (node (node (lf 14966579355) (lf 14362992726) (lf 14966579355) (lf 14966579355)) (lf 4362584112) (lf 140202833862871) (lf 141304359002337))) (node (node (node (lf 581639) (lf 3277151) (lf 581639) (lf 581639)) (lf 15637815463) (lf 745539) (lf 128108608659657)) (node (node (lf 1204243) (lf 16107372568) (lf 1204243) (lf 1204243)) (lf 132503030849709) (lf 14698602707) (lf 140203773452463)) (node (node (lf 84122774184073) (lf 139650460008506) (lf 84122774184073) (lf 84122774184073)) (lf 16980074653) (lf 14698569883) (lf 8523833435)) (node (node (lf 106113677910169) (lf 126458065109076) (lf 106113677910169) (lf 106113677910169)) (lf 1614019) (lf 141302345490653) (lf 3227907))) (node (node (node (lf 13490069641) (lf 1278087) (lf 13490069641) (lf 13490069641)) (lf 102816082649251) (lf 7315529805) (lf 4501501009324950700074)) (node (node (lf 86321931657363) (lf 15436316774) (lf 86321931657363) (lf 86321931657363)) (lf 3691405331) (lf 8117540287063797563540) (lf 141303419314353)) (node (node (lf 87421711769747) (lf 1695811) (lf 87421711769747) (lf 87421711769747)) (lf 69823350956087) (lf 123709890977949) (lf 68727664902236)) (node (node (lf 2617548835) (lf 16107995236) (lf 2617548835) (lf 2617548835)) (lf 125907840344261) (lf 6778806307) (lf 3293455)))) (node (node (node (node (lf 1335429) (lf 3260715) (lf 1335429) (lf 1335429)) (lf 15369281699) (lf 1646665) (lf 9003074085041039229124)) (node (node (lf 1433745) (lf 14362402902) (lf 1433745) (lf 1433745)) (lf 11611185293) (lf 1827023) (lf 132507057873069)) (node (node (lf 30238650343447) (lf 102266795671606) (lf 30238650343447) (lf 30238650343447)) (lf 30239925518358) (lf 119311441764553) (lf 2023651)) (node (node (lf 4228128799) (lf 13893173320) (lf 4228128799) (lf 4228128799)) (lf 140200551866543) (lf 69825498701911) (lf 141304358756543))) (node (node (node (lf 11074084997) (lf 3260747) (lf 11074084997) (lf 11074084997)) (lf 12282290339) (lf 128107668971721) (lf 9076870068535266394310)) (node (node (lf 2951695242168969035784) (lf 102264782405656) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 11745452199) (lf 8855446076609906966672) (lf 1957999)) (node (node (lf 118209782210711) (lf 12482797626) (lf 118209782210711) (lf 118209782210711)) (lf 549471593488007194) (lf 6241869907) (lf 17114783975)) (node (node (lf 8191210140627843104918) (lf 15302516836) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4362469408) (lf 140202699579551) (lf 141304358772929))) (node (node (node (lf 1630343) (lf 3162479) (lf 1630343) (lf 1630343)) (lf 15637717129) (lf 1679555) (lf 15638257865)) (node (node (lf 1812127763) (lf 12215091254) (lf 1812127763) (lf 1812127763)) (lf 11879686289) (lf 46734814781461) (lf 9372022478413690945710)) (node (node (lf 119307280507017) (lf 12885549120) (lf 119307280507017) (lf 119307280507017)) (lf 16980123805) (lf 53332555817045) (lf 17114833147)) (node (node (lf 106113677893785) (lf 123159664394326) (lf 106113677893785) (lf 106113677893785)) (lf 1613893) (lf 141302345474209) (lf 3293443))) (node (node (node (lf 86321394720901) (lf 12214919222) (lf 86321394720901) (lf 86321394720901)) (lf 1053937981860438178) (lf 14027432133) (lf 15906726059)) (node (node (lf 117108525670547) (lf 100067101294636) (lf 117108525670547) (lf 117108525670547)) (lf 1532083) (lf 9003002018649834291348) (lf 9445818464107209818288)) (node (node (lf 120409073868947) (lf 14228676692) (lf 120409073868947) (lf 120409073868947)) (lf 69823216705591) (lf 139103322218709) (lf 8389492828)) (node (node (lf 6644129827) (lf 138553901154406) (lf 6644129827) (lf 6644129827)) (lf 125907571875973) (lf 15369789603) (lf 3277077)))) (node (node (node (node (lf 1335443) (lf 3326257) (lf 1335443) (lf 1335443)) (lf 1351813) (lf 468418346611163204) (lf 9003074083391570215076)) (node (node (lf 1695903) (lf 15301927012) (lf 1695903) (lf 1695903)) (lf 3288719403) (lf 53331750363153) (lf 132507057823949)) (node (node (lf 47832447049751) (lf 109963377180726) (lf 47832447049751) (lf 47832447049751)) (lf 135802505322663) (lf 119311441666201) (lf 2056403)) (node (node (lf 6375596055) (lf 125357748158536) (lf 6375596055) (lf 6375596055)) (lf 7084410014100092207262) (lf 52232909938719) (lf 140203773386943))) (node (node (node (lf 13221601413) (lf 3211601) (lf 13221601413) (lf 13221601413)) (lf 15503646887) (lf 8560262138234951729288) (lf 9076870068535266164902)) (node (node (lf 14026940557) (lf 109961363914776) (lf 14026940557) (lf 14026940557)) (lf 16040452263) (lf 5704933395) (lf 13503584176538449985582)) (node (node (lf 1253401) (lf 13893058618) (lf 1253401) (lf 1253401)) (lf 1581243) (lf 8255168603) (lf 16577781943)) (node (node (lf 35736342700049) (lf 1966287) (lf 35736342700049) (lf 35736342700049)) (lf 141300197744817) (lf 1843297) (lf 141303419248833))) (node (node (node (lf 9740205138888510980100) (lf 3309935) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 127555161342088) (lf 1925327) (lf 16175145161)) (node (node (lf 10403111059) (lf 1597596) (lf 10403111059) (lf 10403111059)) (lf 12953460881) (lf 50583239688212) (lf 132507192107185)) (node (node (lf 720660063086346376) (lf 123158187999296) (lf 720660063086346376) (lf 720660063086346376)) (lf 1135012671697289372) (lf 68725987057749) (lf 17114816747)) (node (node (lf 106113677861009) (lf 138552827412566) (lf 106113677861009) (lf 106113677861009)) (lf 46734143692805) (lf 8302034753247350751392) (lf 3211529))) (node (node (node (lf 112711552868493) (lf 12886007872) (lf 112711552868493) (lf 112711552868493)) (lf 1417261) (lf 15906480325) (lf 9224444023324234498218)) (node (node (lf 117108525703317) (lf 13087637548) (lf 117108525703317) (lf 117108525703317)) (lf 12282388643) (lf 51682885648406) (lf 1007699)) (node (node (lf 981886983952621714) (lf 15033983072) (lf 981886983952621714) (lf 981886983952621714)) (lf 96114251527134608856825886) (lf 139103322218653) (lf 16980549869)) (node (node (lf 12013838499) (lf 139654889193596) (lf 12013838499) (lf 12013838499)) (lf 7822338331541218279556) (lf 8634112179769926238370) (lf 3244315)))) (node (node (node (node (lf 1089541) (lf 3178821) (lf 1089541) (lf 1089541)) (lf 15369281669) (lf 114912455614661) (lf 61029808136231)) (node (node (lf 2214731789) (lf 1966215) (lf 2214731789) (lf 2214731789)) (lf 3154468903) (lf 132506252353741) (lf 132507057627309)) (node (node (lf 100615582834835) (lf 117659958689846) (lf 100615582834835) (lf 100615582834835)) (lf 1107989974220161174) (lf 123709622395033) (lf 1728691)) (node (node (lf 12819112095) (lf 139651399532616) (lf 12819112095) (lf 12819112095)) (lf 9371806279240076607646) (lf 105785658223678075989245982) (lf 9445881521099197104318))) (node (node (node (lf 1105927) (lf 3244381) (lf 1105927) (lf 1105927)) (lf 11879637157) (lf 630851) (lf 57731273498697)) (node (node (lf 11879587985) (lf 117657945423896) (lf 11879587985) (lf 11879587985)) (lf 35737416622125) (lf 102157552558725185994768402) (lf 132507192058031)) (node (node (lf 13745371906056) (lf 125356808634426) (lf 13745371906056) (lf 13745371906056)) (lf 1532061) (lf 16846135515) (lf 8389615723)) (node (node (lf 10625756967207516225552) (lf 17047347326) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 565315) (lf 53332622835744) (lf 1157564758318907584))) (node (node (node (lf 110511187370117) (lf 3219847) (lf 110511187370117) (lf 110511187370117)) (lf 10994736874783114616866) (lf 1053962173398220994) (lf 7315742763)) (node (node (lf 46730922074131) (lf 14228357204) (lf 46730922074131) (lf 46730922074131)) (lf 8855301943827497320592) (lf 121510599237829) (lf 141303419363505)) (node (node (lf 972865490711134344) (lf 138551351017536) (lf 972865490711134344) (lf 972865490711134344)) (lf 35738356244511) (lf 12839492374438441861196) (lf 16846119099)) (node (node (lf 7084274890716363292816) (lf 16107962464) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 97926090784102505085681668) (lf 9445746396616225063072) (lf 3162383))) (node (node (node (lf 647185) (lf 13422362631) (lf 647185) (lf 647185)) (lf 59926672416805) (lf 8707854109071898083468) (lf 68726792478765)) (node (node (lf 10537312389) (lf 116559775957036) (lf 10537312389) (lf 10537312389)) (lf 1351829) (lf 119311441649815) (lf 679987)) (node (node (lf 14832378013) (lf 15436636262) (lf 14832378013) (lf 14832378013)) (lf 106115691372719) (lf 139103053652125) (lf 69827243663423)) (node (lf 8338730055520019054755) (lf 1630279) (lf 486445941139456036) (lf 3211553))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3309863) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11611185315) (lf 7896134315035445444742) (lf 125909316706469)) (node (node (lf 9961593105864873607174) (lf 14227767303) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879686315) (lf 909391) (lf 13429720636300764741676)) (node (node (lf 1237015) (lf 16107536428) (lf 1237015) (lf 1237015)) (lf 34638307581975) (lf 9076798002144061472918) (lf 2007251)) (node (node (lf 1302559) (lf 17046683715) (lf 1302559) (lf 1302559)) (lf 105015911309487) (lf 53332690034775) (lf 69826371108926))) (node (node (node (lf 4630683653) (lf 3162443) (lf 4630683653) (lf 4630683653)) (lf 10847144907794593103878) (lf 119311039013061) (lf 495452590436827174)) (node (node (lf 3288604689) (lf 10470227992) (lf 3288604689) (lf 3288604689)) (lf 11879702695) (lf 132506252353681) (lf 9298240007368015970476)) (node (node (lf 100615985488019) (lf 138550679928886) (lf 100615985488019) (lf 100615985488019)) (lf 549473243359494186) (lf 1008925627771322520) (lf 16443547861)) (node (node (lf 12819095703) (lf 15033172047) (lf 12819095703) (lf 12819095703)) (lf 4362584096) (lf 123710025162911) (lf 141304359002305))) (node (node (node (lf 1122439) (lf 3318163) (lf 1122439) (lf 1122439)) (lf 15637733513) (lf 876635) (lf 15638257893)) (node (node (lf 1543675923) (lf 138548666662936) (lf 1543675923) (lf 1543675923)) (lf 12953460911) (lf 14430134419) (lf 9372026984762366017742)) (node (node (lf 119307280507029) (lf 12885450816) (lf 119307280507029) (lf 119307280507029)) (lf 1581229) (lf 16846119067) (lf 8523833403)) (node (node (lf 123705863954585) (lf 16107864148) (lf 123705863954585) (lf 123705863954585)) (lf 1630403) (lf 123710025212065) (lf 3252619))) (node (node (node (lf 13490135177) (lf 11543085063) (lf 13490135177) (lf 13490135177)) (lf 129204361715875) (lf 6241755205) (lf 16040960235)) (node (node (lf 10268876947) (lf 1966236) (lf 10268876947) (lf 10268876947)) (lf 3959840803) (lf 9003002018649834406036) (lf 9445818464107210014928)) (node (node (lf 120407060603027) (lf 1597519) (lf 120407060603027) (lf 120407060603027)) (lf 69823350956079) (lf 139103053766869) (lf 8389607532)) (node (node (lf 2886000675) (lf 138553766936676) (lf 2886000675) (lf 2886000675)) (lf 112713432342661) (lf 7181492323) (lf 3326223)))) (node (node (node (node (lf 1597573) (lf 3309867) (lf 1597573) (lf 1597573)) (lf 1417381) (lf 44535120453701) (lf 9003074085041039229092)) (node (node (lf 1302663) (lf 15033171975) (lf 1302663) (lf 1302663)) (lf 15906218149) (lf 1958095) (lf 139104127639781)) (node (node (lf 47830836387863) (lf 105565330604086) (lf 47830836387863) (lf 47830836387863)) (lf 34088551759894) (lf 119311441764505) (lf 2023635)) (node (node (lf 6375612447) (lf 116561655005256) (lf 6375612447) (lf 6375612447)) (lf 140200551866527) (lf 53332690001951) (lf 140204578824415))) (node (node (node (lf 13221568645) (lf 3293515) (lf 13221568645) (lf 13221568645)) (lf 15503515811) (lf 8560262142083443769540) (lf 9076870068535266394278)) (node (node (lf 9731940489) (lf 105563317338136) (lf 9731940489) (lf 9731940489)) (lf 12819226795) (lf 1728595) (lf 69826438324327)) (node (node (lf 6715326495144419672198) (lf 13087752250) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12819325099) (lf 8255152219) (lf 17114783959)) (node (node (lf 1318945) (lf 15435874383) (lf 1318945) (lf 1318945)) (lf 12953575601) (lf 8265145767599913156766) (lf 141304224686305))) (node (node (node (lf 1122313) (lf 3211631) (lf 1122313) (lf 1122313)) (lf 96768164659336) (lf 1794253) (lf 132506789388489)) (node (node (lf 3422740499) (lf 12483526714) (lf 3422740499) (lf 3422740499)) (lf 16174686381) (lf 50583239802948) (lf 132507192107241)) (node (node (lf 88520954912905) (lf 13893107776) (lf 88520954912905) (lf 88520954912905)) (lf 1417373) (lf 68725987057755) (lf 16980599019)) (node (node (lf 123705863938201) (lf 125358687682646) (lf 123705863938201) (lf 123705863938201)) (lf 46734412161093) (lf 141302345441489) (lf 3326211))) (node (node (node (lf 95117487743109) (lf 12482723847) (lf 95117487743109) (lf 95117487743109)) (lf 1053944579064430763) (lf 14832771277) (lf 16040943843)) (node (node (lf 14295408787) (lf 102266124582956) (lf 14295408787) (lf 14295408787)) (lf 1466531) (lf 1761367) (lf 9445818464106941382832)) (node (node (lf 837756402579759250) (lf 14362001475) (lf 837756402579759250) (lf 837756402579759250)) (lf 69823216705567) (lf 123709890928797) (lf 16980599021)) (node (node (lf 3615787041520735256611) (lf 139653412798566) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 125908377247941) (lf 15772475619) (lf 3211543)))) (node (node (node (node (lf 1597587) (lf 3211583) (lf 1597587) (lf 1597587)) (lf 1876133) (lf 468414498119122952) (lf 9003074085041038983332)) (node (node (lf 1695919) (lf 15435874311) (lf 1695919) (lf 1695919)) (lf 3288719399) (lf 12396644407632502292496) (lf 132507057823917)) (node (node (lf 84022336846697872777953286) (lf 12214460470) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 135801968320663) (lf 123709622493385) (lf 2056371)) (node (node (lf 6375858207) (lf 126457259802696) (lf 6375858207) (lf 6375858207)) (lf 9371810785588751548590) (lf 69825364418591) (lf 9445881521099734106334))) (node (node (node (lf 11074183301) (lf 3293523) (lf 11074183301) (lf 11074183301)) (lf 127005875298467) (lf 8560262142083443769480) (lf 9076870067985174806694)) (node (node (lf 10805715081) (lf 10201194520) (lf 10805715081) (lf 10805715081)) (lf 16040583343) (lf 6107619411) (lf 132507192090855)) (node (node (lf 18143619768341) (lf 116560715481146) (lf 18143619768341) (lf 18143619768341)) (lf 12953542829) (lf 6376087579) (lf 16577650871)) (node (node (lf 53330676293657) (lf 16912449615) (lf 53330676293657) (lf 53330676293657)) (lf 17248559281) (lf 53332690051105) (lf 1157564759124345056))) (node (node (node (lf 84122371432581) (lf 3342703) (lf 84122371432581) (lf 84122371432581)) (lf 127555161325704) (lf 1794243) (lf 1080992019110461640)) (node (node (lf 14161207443) (lf 13423050824) (lf 14161207443) (lf 14161207443)) (lf 16174817457) (lf 119311307530437) (lf 141303419363561)) (node (node (lf 7969714099905612644488) (lf 125357211287616) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1564735) (lf 68725987057741) (lf 17114816731)) (node (node (lf 123705863905425) (lf 139652339056726) (lf 123705863905425) (lf 123705863905425)) (lf 55530236715013) (lf 9445746397716005191840) (lf 3227913))) (node (node (node (lf 918828891648401540) (lf 548871) (lf 918828891648401540) (lf 918828891648401540)) (lf 26941055131685) (lf 13758931085) (lf 1941613)) (node (node (lf 10268876933) (lf 109962706092076) (lf 10268876933) (lf 10268876933)) (lf 12282388627) (lf 47834259308566) (lf 1007667)) (node (node (lf 10805813403) (lf 15301640259) (lf 10805813403) (lf 10805813403)) (lf 96114251522628260181950494) (lf 139103053717709) (lf 9445872513900345131228)) (node (lf 15235063971) (lf 8412634141899923931268) (lf 1876069) (lf 3277083)))) (node (node (node (node (lf 1409359877) (lf 3195205) (lf 1409359877) (lf 1409359877)) (lf 1368103) (lf 119310502125765) (lf 495453140528414790)) (node (node (lf 5435957261) (lf 16912449543) (lf 5435957261) (lf 5435957261)) (lf 4228243495) (lf 132505178579089) (lf 139104127590605)) (node (node (lf 118207768879251) (lf 123157516910646) (lf 118207768879251) (lf 118207768879251)) (lf 1107986125593821334) (lf 1008925627905638600) (lf 9224480056518695862450)) (node (node (lf 14966595743) (lf 14227767375) (lf 14966595743) (lf 14966595743)) (lf 1581121) (lf 123710025195735) (lf 9445881518900173848766))) (node (node (node (lf 73735) (lf 3277149) (lf 73735) (lf 73735)) (lf 11208532105) (lf 745549) (lf 7047274569)) (node (node (lf 14027071633) (lf 123155503644696) (lf 14027071633) (lf 14027071633)) (lf 35737416605713) (lf 14430150867) (lf 140203907735727)) (node (node (lf 17593863946248) (lf 126456320278586) (lf 17593863946248) (lf 17593863946248)) (lf 2072763) (lf 14967070931) (lf 8389615707)) (node (node (lf 88521357631641) (lf 117661971955796) (lf 88521357631641) (lf 88521357631641)) (lf 581699) (lf 53332488618016) (lf 1157563658807279808))) (node (node (node (lf 13490004101) (lf 10200743943) (lf 13490004101) (lf 13490004101)) (lf 10994736881380318601250) (lf 1679437) (lf 7449960547)) (node (node (lf 46730922074117) (lf 14362574934) (lf 46730922074117) (lf 46730922074117)) (lf 1466419) (lf 119311307415701) (lf 141303419347121)) (node (node (lf 972865490711117960) (lf 139650862661696) (lf 972865490711117960) (lf 972865490711117960)) (lf 69823350956091) (lf 12839492372788973043788) (lf 9372081034554964132026)) (node (node (lf 8265006124671624773776) (lf 138553498501216) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 97926681079912863791333380) (lf 1859683) (lf 3211535))) (node (node (node (lf 253959) (lf 13422878792) (lf 253959) (lf 253959)) (lf 216197523944275980) (lf 1695823) (lf 68726792429645)) (node (node (lf 117108525670533) (lf 117659287601196) (lf 117108525670533) (lf 117108525670533)) (lf 134152365310100) (lf 9076798002144061571270) (lf 67076786634802)) (node (node (lf 10537312397) (lf 1966147) (lf 10537312397) (lf 10537312397)) (lf 106115691372703) (lf 8265136760400524181660) (lf 69826438225983)) (node (lf 1351717) (lf 56630687899719) (lf 468429893160960036) (lf 3277089))))) (node (node (node (node (node (lf 1106053) (lf 3326247) (lf 1106053) (lf 1106053)) (lf 1351843) (lf 8486430125394151096454) (lf 134706081112293)) (node (node (lf 1187975) (lf 14228185172) (lf 1187975) (lf 1187975)) (lf 11611234469) (lf 1712335) (lf 132507057873125)) (node (node (lf 30238247673875) (lf 138550008840236) (lf 30238247673875) (lf 30238247673875)) (lf 34088551858214) (lf 9076798001593970114710) (lf 2007219)) (node (node (lf 2214846491) (lf 17047249022) (lf 2214846491) (lf 2214846491)) (lf 105015911309471) (lf 69825498701915) (lf 141304358985919))) (node (node (node (lf 4630814725) (lf 3195211) (lf 4630814725) (lf 4630814725)) (lf 10847144912193109417990) (lf 128107668906181) (lf 128108608413863)) (node (node (lf 5436088337) (lf 94568200896536) (lf 5436088337) (lf 5436088337)) (lf 12819243183) (lf 8855446076609906966728) (lf 9298226494919463764140)) (node (node (lf 118208171532435) (lf 139650191573046) (lf 118208171532435) (lf 118208171532435)) (lf 549473243359494170) (lf 1794139) (lf 2007269)) (node (node (lf 14966579351) (lf 15034081376) (lf 14966579351) (lf 14966579351)) (lf 35738289045536) (lf 140202833862815) (lf 141304358904033))) (node (node (node (lf 1237127) (lf 3342687) (lf 1237127) (lf 1237127)) (lf 11879620745) (lf 12175328519692063703106) (lf 132506789404873)) (node (node (lf 3422724115) (lf 139648178307096) (lf 3422724115) (lf 3422724115)) (lf 16174686383) (lf 1744981) (lf 8855513644349823500462)) (node (node (lf 88520954929289) (lf 13087801408) (lf 88520954929289) (lf 88520954929289)) (lf 1581213) (lf 9224371956933029675162) (lf 8255266875)) (node (node (lf 123708011454623) (lf 138552693194836) (lf 123708011454623) (lf 123708011454623)) (lf 1728707) (lf 123710025113761) (lf 3260675))) (node (node (node (lf 7379382255801213173892) (lf 11543830572) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 129205167022243) (lf 7315497029) (lf 15906726115)) (node (node (lf 117108257235091) (lf 16912711804) (lf 117108257235091) (lf 117108257235091)) (lf 3959840787) (lf 9002984002601856041108) (lf 9445818464107210014896)) (node (node (lf 120409073885339) (lf 1695939) (lf 120409073885339) (lf 120409073885339)) (lf 69823350956063) (lf 121510733455517) (lf 8389607516)) (node (node (lf 3422871587) (lf 139653278580836) (lf 3422871587) (lf 3422871587)) (lf 125908377215173) (lf 15504023779) (lf 3195157)))) (node (node (node (node (lf 1204359) (lf 3178801) (lf 1204359) (lf 1204359)) (lf 11611185285) (lf 40136939708425) (lf 8707908163813707907236)) (node (node (lf 1433735) (lf 15033491552) (lf 1433735) (lf 1433735)) (lf 8707655931444491223180) (lf 1712209) (lf 139104127639725)) (node (node (lf 47832447000599) (lf 12214362166) (lf 47832447000599) (lf 47832447000599)) (lf 105015642841255) (lf 123709622509769) (lf 2023603)) (node (node (lf 2080595991) (lf 117661166649416) (lf 2080595991) (lf 2080595991)) (lf 140200551833775) (lf 69825498701855) (lf 140204578824383))) (node (node (node (lf 10000375941) (lf 3342667) (lf 10000375941) (lf 10000375941)) (lf 12282355879) (lf 7969930299079227113608) (lf 8781695141208057757862)) (node (node (lf 10805715085) (lf 10201096216) (lf 10805715085) (lf 10805715085)) (lf 16040452267) (lf 5839167571) (lf 69826438291503)) (node (node (lf 7895918115861830975622) (lf 109963645616186) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 16845889723) (lf 6241869851) (lf 17114783927)) (node (node (lf 35736342749209) (lf 15436734566) (lf 35736342749209) (lf 35736342749209)) (lf 12953575585) (lf 9371954918371161129118) (lf 141304224686273))) (node (node (node (lf 40133852274697) (lf 3244399) (lf 40133852274697) (lf 40133852274697)) (lf 127555161342116) (lf 1925325) (lf 16175145189)) (node (node (lf 5570224147) (lf 12886179904) (lf 5570224147) (lf 5570224147)) (lf 132504104607917) (lf 50583239802900) (lf 141303419363565)) (node (node (lf 119307280490633) (lf 116561118134336) (lf 119307280490633) (lf 119307280490633)) (lf 2072749) (lf 68725718605909) (lf 16980599003)) (node (node (lf 106113677893777) (lf 126458199326806) (lf 106113677893777) (lf 106113677893777)) (lf 55530505183301) (lf 123709622460577) (lf 3350935))) (node (node (node (lf 112709673787525) (lf 12483354682) (lf 112709673787525) (lf 112709673787525)) (lf 1053944578930204834) (lf 15906513101) (lf 16846282987)) (node (node (lf 86321931657349) (lf 105564659515436) (lf 86321931657349) (lf 86321931657349)) (lf 1466515) (lf 52232641470487) (lf 9445818463007429755056)) (node (node (lf 981871590655615122) (lf 14362894422) (lf 981871590655615122) (lf 981871590655615122)) (lf 69823216672815) (lf 139103322218701) (lf 17249050861)) (node (node (lf 11208532131) (lf 16913399932) (lf 11208532131) (lf 11208532131)) (lf 125908377182341) (lf 15504007331) (lf 3277079)))) (node (node (node (node (lf 1597603) (lf 3277119) (lf 1597603) (lf 1597603)) (lf 15369281669) (lf 468418346611163144) (lf 1892455)) (node (node (lf 927837191354318982) (lf 15436144742) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228259887) (lf 123709085556937) (lf 139104396091597)) (node (node (lf 84023517438318590189256710) (lf 13893025846) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 855784546461073558) (lf 123709622493337) (lf 1859795)) (node (node (lf 10805829787) (lf 16107765832) (lf 10805829787) (lf 10805829787)) (lf 9371810785588751548574) (lf 105784551419033653416149022) (lf 9445881521099734106302))) (node (node (node (lf 13221666949) (lf 3178845) (lf 13221666949) (lf 13221666949)) (lf 127005875364007) (lf 8560262142083443753096) (lf 1908841)) (node (node (lf 11879456905) (lf 13892780056) (lf 11879456905) (lf 11879456905)) (lf 8781505959783715651750) (lf 5839151123) (lf 140203907735787)) (node (node (lf 18143619768329) (lf 117660227125306) (lf 18143619768329) (lf 18143619768329)) (lf 16980123835) (lf 14967087323) (lf 2056315)) (node (node (lf 53330676293649) (lf 16913129596) (lf 53330676293649) (lf 53330676293649)) (lf 1153027620231053472) (lf 53332622934096) (lf 1157564759124345024))) (node (node (node (lf 9731907717) (lf 3252619) (lf 9731907717) (lf 9731907717)) (lf 32438613270563) (lf 1925315) (lf 1925227)) (node (node (lf 7748434236364146507923) (lf 1278031) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16174686353) (lf 121510330785941) (lf 132507192074417)) (node (node (lf 972865490711134356) (lf 126456722931776) (lf 972865490711134356) (lf 972865490711134356)) (lf 35738356244535) (lf 68725718556749) (lf 17114816699)) (node (node (lf 123708011454617) (lf 125359358771296) (lf 123708011454617) (lf 123708011454617)) (lf 55531042086981) (lf 9445746397716005126304) (lf 3178765))) (node (node (node (lf 918828892453707908) (lf 1105987) (lf 918828892453707908) (lf 918828892453707908)) (lf 59926672416811) (lf 15906611405) (lf 68726792478821)) (node (node (lf 117108257235077) (lf 11543371820) (lf 117108257235077) (lf 117108257235077)) (lf 12550824099) (lf 51682885550102) (lf 811091)) (node (node (lf 10537361549) (lf 15302418532) (lf 10537361549) (lf 10537361549)) (lf 106115691405495) (lf 121510330736797) (lf 2089087)) (node (lf 11476983971) (lf 8412670170696942895236) (lf 55531981545509) (lf 3326235)))) (node (node (node (node (lf 4630585349) (lf 3227973) (lf 4630585349) (lf 4630585349)) (lf 56628540137507) (lf 110514274869385) (lf 495453140528414758)) (node (node (lf 2214731785) (lf 16912539772) (lf 2214731785) (lf 2214731785)) (lf 7449468967) (lf 132506252353737) (lf 139104127590573)) (node (node (lf 100615985504407) (lf 125356540198966) (lf 100615985504407) (lf 100615985504407)) (lf 1107989974220062870) (lf 1008925627905638552) (lf 16980549861)) (node (node (lf 10671579287) (lf 14228774996) (lf 10671579287) (lf 10671579287)) (lf 35738356162593) (lf 140202833862875) (lf 9408965512754617893054))) (node (node (node (lf 188423) (lf 3342685) (lf 188423) (lf 188423)) (lf 15637733541) (lf 745551) (lf 7047258185)) (node (node (lf 14027202705) (lf 125354526933016) (lf 14027202705) (lf 14027202705)) (lf 1369121227842879504) (lf 14698586323) (lf 140203773485287)) (node (node (lf 17593863929864) (lf 16107651130) (lf 17593863929864) (lf 17593863929864)) (lf 12550774941) (lf 16846151899) (lf 8389615675)) (node (node (lf 106113677910173) (lf 123159530176596) (lf 106113677910173) (lf 106113677910173)) (lf 680003) (lf 123710025212121) (lf 3187075))) (node (node (node (lf 10268844169) (lf 10201653272) (lf 10268844169) (lf 10268844169)) (lf 96218878664867) (lf 5436448837) (lf 8255299691)) (node (node (lf 1243006692703223812) (lf 15033663584) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 3959873587) (lf 121510330671253) (lf 132507057660081)) (node (node (lf 1269787) (lf 13422362691) (lf 1269787) (lf 1269787)) (lf 35738356211759) (lf 123709890978005) (lf 2072701)) (node (node (lf 8265006124671624741008) (lf 139653010145376) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 97926681115943859833552900) (lf 6913040483) (lf 3244303))) (node (node (node (lf 385055) (lf 1695751) (lf 385055) (lf 385055)) (lf 486415151055323172) (lf 663631) (lf 68726792429613)) (node (node (lf 14295474325) (lf 123156845821996) (lf 14295474325) (lf 14295474325)) (lf 1499191) (lf 8191327264458147414166) (lf 2023669)) (node (node (lf 14832345237) (lf 1966275) (lf 14832345237) (lf 14832345237)) (lf 140200686117047) (lf 9298167940976811278492) (lf 69827176546398)) (node (lf 55528357404707) (lf 98531217785703672605851654) (lf 486445941139210276) (lf 3309861))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc224fac3e709c1 0xd844fbc4f30df6 0x13d24fcc1130b1a 0x115c00c49fb821e) (w 0x1924119825288af 0x81c109801893fb 0x7440e0809693ff 0x1f6c42c880e9403)) (q (w 0x294501c085057e 0x281e39f8764940b 0x1f3600287cf0f99 0x282625282d70dd9) (w 0x8e2505c2b90745 0x2836129825503de 0x20a2507c6750ec9 0x1422387c310ae))) (q (q (w 0x22404583929423 0x15842b7845a9427 0x1f0e3e287c2942b 0x216c3ee47c5800a) (w 0x285e00280850f82 0x1bba50cc1f50be5 0x193c16b82550172 0x12942eb4a1b842a)) (q (w 0x287e10a82fc943b 0x94a510c1b50749 0x1832511c2d700be 0x8643064a258d2a) (w 0x17c50642198d2a 0x28361c182d5012e 0xc943b282770745 0x152433a8768944f)))) (q (q (q (w 0x2143e787e49453 0x1f962a4876a8f9f 0x1be41854a2b8cea 0xcec46a4a2d8c3e) (w 0x21643e84a2f925e 0x28c604280530fb6 0x28ce16a81c3076d 0x25a506c37f1419)) (q (w 0xd3447a4a3583aa 0x28e607888d4946f 0x28ee07384c109c9 0x116a51ec4bd09f9) (w 0x16e251fc5710ac6 0x34c0964a418b16 0x19143164a43833e 0x193c4cb4a458bce))) (q (q (w 0x292625e8502948f 0x1392525c3630745 0x13543084a4d8ada 0x6940974a4f8e2e) (w 0x209a528c319063a 0x21422387dd10b6 0x29561b5878294a7 0x1bb252bc1a302dd)) (q (w 0x8541284a5985aa 0x1ca44e34a5b8ca2 0x14640ac4a5d8e46 0x291c4c94a5f81f2) (w 0x298616a86e6948f 0x1fd63fa88511015 0x202e496886f0031 0x27fe4b0887d13fd))))) (q (q (q (q (w 0x25a531c4c101ad 0x1382532c887133e 0x18e42fe4a678e2e 0x127c21a4a698bbe) (w 0x25ae4b5801894d7 0x2022536c20d1201 0x39c0ac480990b6 0x3b45314a6f8a32)) (q (w 0x1fc642d87f094e3 0x1342539c72d0a01 0x11ac1fc4a75895e 0x139253bc4350866) (w 0xb1404b4a79897e 0xb14117825294f7 0x29fe1bd831694fb 0xa9c540c19b012d))) (q (q (w 0x8ac17983169507 0x2a1e387831e950b 0x29fe1178a7f06f6 0x2a261e183c50865) (w 0x8ac1264a8b8032 0x8ac179831c951b 0x2a461f38610951f 0x1bcc3b34a938e4a)) (q (w 0x2a5e39f8766952b 0x1d9254cc4c109cd 0x2a7639c8a9b8cfe 0x2a7e20187310a05) (w 0x1dd2550c7570661 0x8cc1284aa38e96 0x11cc2388774954b 0x1cbc1c8831a954f)))) (q (q (q (w 0x83416682549553 0x19d42a487749557 0x2abe348860c955b 0x182a558c69f0c19) (w 0x8241284ab38bce 0x2ade1638252956b 0xc7255cc22f012d 0x7bc12a4abb8456)) (q (w 0xe0c04b4abd84a6 0x146c2ed4abf8702 0x15cc0e68ac1893e 0xa0c32d825c9587) (w 0xe1418b428384fa 0xe2418d4ac5845e 0x2b262c58782958f 0x15e439084bd09c9))) (q (q (w 0x154c2694acb81e6 0x2b3e3898500959b 0x2b462d1872d0f31 0xe3404b4ad38f46) (w 0x1cbc18d4ad58716 0x2b6632989c495af 0x2b6e16f8357064d 0x183256ec827088d)) (q (w 0x1cd418d4adf8bd6 0x2b8e1f3860a95c3 0x1d9a572c54909d1 0xdac1844ae78dea) (w 0x1af416386ec95d3 0x27143d689be95d7 0x2bbe37a878295db 0x104a578c7450649)))))) (q (q (q (q (q (w 0x13ca579c4150146 0x15042d74af5895e 0x19742fc4af78346 0x1ce43b24af98cb2) (w 0x1024325840495f7 0x2bfe2ef85fa95fb 0x1efe3df8825088d 0x2c0605d82a9012d)) (q (w 0x25a581c4a3012d 0x1bba164c2d90592 0x1c443cb4b058ca6 0x1ae4119862c960f) (w 0x16c1f484329613 0x2c3607b84e69617 0x2c3e34385e90c15 0x1382588c2c7012d))) (q (q (w 0x6b41d24b13897e 0x2c5e08f8096962b 0x2c6635a85ed0c55 0x2c6e35b86890dc9) (w 0x1c9410b83ef0c21 0xf9c3218610963b 0x12fc2744b1f8bce 0x2c8e1f684e09643)) (q (w 0x205a592c21704a1 0xdd4593c7e110a2 0xb4c1db4b29810a 0x15945904b2b83a6) (w 0x17ec37887649643 0xfc020830a965b 0x2cc6322824e965f 0x1cc420186430c61)))) (q (q (q (w 0x48c18e4b338bce 0x28d60e28a34966b 0x1844239802d07e5 0x2c7410b82510c1a) (w 0x1da437885fa966f 0x2cee1f586109673 0x1c442f48a150ee9 0x67c0b94a158e3e)) (q (w 0xaac0fb827082e7 0x111c3e4882a84e3 0xc62415c83d0f93 0x51c1264b3d8456) (w 0x2d06091831a967f 0x29d25a1c6450c19 0x34c0b94b4587a2 0x2d1e2da813882e7))) (q (q (w 0x17e25a4c1230a05 0x12bc2664b4b8bbe 0x20a64148446969b 0x23a25a7c1a102e1) (w 0x2d4e3a58b5186a2 0x27c25aac1290639 0x19043064b578c9e 0x2d6e3d789f096b3)) (q (w 0xc625aec4af099d 0xa8c1364b5f8466 0xb7c1ab830696c3 0x2d962ef861c96c7) (w 0x18823eec7dd0109 0x43c1844b6787fa 0x29461158a5096d3 0x133a5a5c3d11695))))) (q (q (q (q (w 0x154c2674b6b8de6 0x2dbe1e884d096db 0x13aa5b8c7090631 0x139a271c4e30e0a) (w 0x13ae39482fd0e36 0xc6c11e86ff05f9 0xd5c1d24b73862e 0x2dde39f8a9a96eb)) (q (w 0xcec1a689431212 0xc6c1588a8096f3 0x15942a34a81863a 0x12f428584e496f7) (w 0x20be417844696fb 0x2d4014814d00cd 0x141426185ae829b 0x1ae43154b7f8a06))) (q (q (w 0x215c3ea4b818e56 0x2e0e03282528fab 0x207a5c2c295060d 0x1ce43c1481f90ae) (w 0x12d42c284f0970f 0x2e2e03182529713 0x85c3064b8d85ae 0x19c41354b8f8e3e)) (q (w 0x179c2f486ca9723 0x4142c185009727 0x2e5e4378096972b 0x1d9a5ccc5e71701) (w 0x11b43774b9b8e72 0x2c9602e8b24973b 0x278a5cfc64d0c15 0x12bc27a4ba18cfe)))) (q (q (q (w 0x1854381860e9747 0x185637984cc8c1f 0x121c3764ba58ece 0x1c243cd4ba7891a) (w 0x17c060479b8f3a 0x2ea64bf845a8f3b 0x12bc5d5c3fd09e9 0x2ebe091815a975b)) (q (w 0x2ec61c78391012d 0x19bc18c82330d8d 0x1e6c3cc848d0e2a 0xb4c53d466f8e5e) (w 0xf0c1e2842c94f7 0xdf41bd80969767 0x11c4236842c976b 0x2ee608284f2976f))) (q (q (w 0x14e629c853709f9 0x1bbc23b866508b5 0x46c0a94bbb8dda 0x2efe327860e977b) (w 0xc6c18c811f1571 0x2f0608e85009573 0x132e37b84cb0bf9 0x1e625e1c40309f9)) (q (w 0x1cb42d1850f159e 0x2f1603180c0959f 0x2f1e32386b90dd9 0x24b64968a3f1199) (w 0x2eea1fcc3c307f1 0x162c49b4a3f9766 0x1f825d9c9391286 0x2c9c04247e190a2))))))) (q (q (q (q (q (q (w 0x1c34282437386e6 0x121c2ec44ff89fe 0x1afc3cb45058916 0x1a54108860e964f) (w 0x1f6c42c87f89777 0x1ae437347f9810a 0x16445294bc98f52 0x193c4724bcb8b2a)) (q (w 0x2f3e32786ee979b 0x183a5e8c05f02a5 0x1adc3cb4bd38d2a 0x2f5e032815c97ab) (w 0xc5a5cbc933172d 0x25c17880470092 0x48c27f4bd9972e 0x2f762a48a9697b7))) (q (q (w 0x1e6411787150631 0x1cbc1904bdf8cde 0x2f8602380491146 0x2f8e29d85370f31) (w 0xc6a5f2c7150f31 0x1da5f3c7350256 0x1e740ae8479005e 0x21443fe4be980be)) (q (w 0x216c42647fd9022 0x204622386b1104e 0xe561cb80910729 0x58400287c30fe5) (w 0x1f0e2a98a96872f 0xb0e16882c3012d 0x168c24f850f0ba1 0x2164424868485a3)))) (q (q (q (w 0xc6a342c447104a 0x1ce43b147f38252 0x209e388862c904b 0x2a0a424c5eb03f5) (w 0xf442094a838176 0x2fb62a9876297d7 0x9325f7c5830f3d 0x193c3734bf180ae)) (q (w 0x1f063e0800497e7 0x2fd638586ff0c25 0x2fde39787570f3d 0x13ca3f0c7e10109) (w 0x18aa5fcc4af021e 0x17525fdc7310806 0x2dac3b34bfd8b46 0x30062ef861e97ff))) (q (q (w 0x300e1bf87a9076d 0x290a602c4a1012d 0x122c57b4a43808e 0x536022814c95ef) (w 0x101a157c2af1721 0x12343654407878a 0x10161e284048d97 0x16b2204c3c50811)) (q (w 0x122c2d845ad8916 0x17ce1e485f28b63 0x1b2250cc3c91431 0x123436246c9891a) (w 0xfde1e183f68d8b 0xfc21fac3c307e9 0x122c2d743f18786 0x8e602482388b5f))))) (q (q (q (q (w 0x4b2363c48d0d8d 0x11c098412d808e 0x4be023812e8263 0x12aa253c487094d) (w 0x121c25444ab890e 0x19e02280668953 0x2c821f9c3c307e5 0x1c9458f4b218e42)) (q (w 0x2c062468b00963f 0x2e4a5c8c38917ed 0x1c9c10c4b93891a 0x45e01f81168433) (w 0xffa24ac47f0929 0x10c20043ff8086 0x14601e80508803 0xf6a029c03d00a5))) (q (q (w 0xeec1ef43db8776 0x1666241859887bf 0x166a2cbc4830b2d 0x1214358459b8906) (w 0xf761dd83dc8d63 0x12ea359c4850d65 0x10411344bb877e 0x8960208224844f)) (q (w 0x88a08ac03f0229 0x19452d42238082 0x2ba616f8ae894b7 0x2bf2562c2f11589) (w 0x18e457f4afd878a 0x2c6e3d08b1a95ff 0x2dea585c5191615 0x24cc4964b7b897e)))) (q (q (q (w 0x2e363298b8c925b 0x28c250ac3c91429 0x2a2453b4a31807a 0x2046242881094ef) (w 0x28fa544c00d166d 0x1f1c0024a3f974e 0x163e580048f8f 0x2123e5c7df0109)) (q (w 0x1f8c04247db8fb6 0x111e4168446810b 0x212a25dc8350975 0x21643ed47df90b2) (w 0x1f6642d87d88fb7 0x20723f1c85b0fcd 0x216c41c47e790b6 0x1f0642d87c0903b))) (q (q (w 0x208a416c85b15b9 0x215c3f4482390ae 0x200e42b88028fd3 0x123e3c8510f8d) (w 0x21140424005908a 0x111e4228446810b 0x1fda25dc8450975 0x206440347f79032)) (q (w 0x204e40c8812900f 0x621e4c3c90031 0x112c00c43c38786 0xf1e1e380188897) (w 0x621dcc3b90031 0x115400c43c5878a 0x20664b2801888ab 0x6241ac9670031)))))) (q (q (q (q (q (w 0x23cc00c483992c2 0x212e4c38018908b 0x62428c9770031 0x25ec00c485791a6) (w 0x216e4b7801890b3 0x62469c9470031 0x22c400c48f39222 0x24464c180189163)) (q (w 0x624a3c9730031 0x5422d401992fe 0x36006845a802b 0x116a00bc01708b5) (w 0xef41ff445b90f2 0x10061de840087ff 0x10021ffc48107fd 0x220c41a44018902))) (q (q (w 0x101e2448406906b 0x1022202c4890809 0x21dc1dc44098912 0xf1602583c48773) (w 0x116a40cc8811031 0x122457e445b9106 0x220e3a78b7a90f3 0x211241cc87d1071)) (q (w 0x228c425484590ce 0x214644988509097 0x216242bc86310ad 0x222c42d4859912e) (w 0x218e443896a90b7 0x23ca433c87311a5 0x217c458488790d6 0x234e44f89109163)))) (q (q (q (w 0x62479c88f128d 0xe0450640199136 0x251e1e184e89223 0x11524b0c01510c5) (w 0x1c2c319416b82d6 0x1c6c274462f8c5e 0x1c4c27346338e0e 0x5a406b49658e02)) (q (w 0x46617c84c10232 0x1bf20b4c7250c25 0x15c06042f98bc6 0x11dc23984e892cf) (w 0x25be39289f492d7 0x25ce17883891541 0x25de39285e90e39 0x13fc2808731080d))) (q (q (w 0x25fe3ad854692f7 0x54c562805f012d 0x260e073811b0232 0x2944c3c7cf108d) (w 0x1d9c0c685290b2e 0x1ce45c383a50746 0x12943d386ee93eb 0x12943d385da941b)) (q (w 0x1c0438984e49543 0x67c0698130958b 0x1cac35f862a95bb 0x183423983f295fb) (w 0x160c3cc4b378c22 0x258600b896096f7 0x2fde00b801510ad 0x301e00b80151015))))) (q (q (q (q (w 0x302600b80151161 0x302e00a80171089 0x1ac2606c2ed11a5 0x1e52607c08510a6) (w 0x1fd412d4c118e22 0x14d40b047f582c2 0x5400688669827 0x12cc2674c15802e)) (q (w 0x306600a8850982f 0x241434b800d1815 0x346034c0b91f2 0x7d60fa871c980f) (w 0xffa60dc5df0c41 0x307e3e58c1d9046 0x30862a58551105d 0x238a611cac91235))) (q (q (w 0x2c0814c2586a2 0x1d145644c278026 0x3400a88869853 0x237a615c917002e) (w 0x3440974c2d836a 0xc6418e81a5185f 0x30ce33286c69863 0x30d63a2835d1591)) (q (w 0x30de1b283670f95 0x30e601f803d0275 0x30525fbc00d17ed 0x4141904c15929a) (w 0x160c2794c3b843a 0x25860068960987b 0x57e0af85830a8d 0x133a5cfc3e3173d)))) (q (q (q (w 0x1e0a61fc4b10a96 0x1aac3164c4186ba 0xefc1e086fc9887 0x1214241877e988b) (w 0x6ee3fc81ba988f 0x31260c5818d0f05 0x312e2588529099d 0x25625adc7a516b5)) (q (w 0x31365ad895d0f42 0x313e0d7835b0749 0x31461df83bb09a1 0x1ec63d887af13b5) (w 0x29d426784650ab5 0x20dc4218597095e 0x165e62587db0fc2 0x20de3e4883d0ab5))) (q (q (w 0x314e267846509a1 0x315623f84830b75 0x206c17282f907b9 0x315e41787bf0f9a) (w 0x31661e383c90e39 0x316e1a783511191 0x31763d187a113b5 0x317e1a48351119d)) (q (w 0x318601f803d0279 0x318e62282df121d 0x319607480fb1161 0x133c41bcc53106d) (w 0x1d3c6044c4b9896 0x1f72604c8b70e9a 0xeaa1b8c37106de 0x41418d4c67836a)))))))) (q (q (q (q (q (q (q (w 0x239434888e098d3 0x31b624f85d698d7 0x1a5c00b800d1831 0x2ea260cc9e31356) (w 0x1a4434e8ba99366 0x1a643508ba898df 0x31c624d85d68d43 0x1dd260ccc6f1831)) (q (w 0x184a639c71f0d22 0x346044c758796 0x30263a7874d116e 0x1e0a4b0c99f12c1) (w 0x544694c778b06 0x31e64db8017001a 0x1cbc174837f0635 0xda61b4830898f7))) (q (q (w 0xe9263ec72713c9 0x314c4174c7f835e 0x320637987470e92 0x184a641c64d07e5) (w 0x17ac1e44c858bd6 0x32260d987ca990f 0x294a645c4c30e39 0x32364d489751122)) (q (w 0x30e661c8c5114a5 0x1332647cb2f10d1 0x221a648c3bf0776 0x120c2db4c9385de) (w 0x3ec4794c9588fe 0xc9a64bc8df01d2 0xd14464418f831e 0xdfc56b4c99868e)))) (q (q (q (w 0x20ae415855895af 0x326e46f834d11fd 0x3276472834d1209 0x294a64fc1b30755) (w 0x294a650c88d12e2 0x294a651c89912fa 0x1332652c8a1130a 0xdac3c04ca78962)) (q (w 0x32ae172832a9953 0x32b643088d114a5 0x178e41485e30f89 0x32be35b87530f29) (w 0xda2658c6f70c41 0x17e2085c2df0216 0xa6440843698bc2 0x61e0c383269967))) (q (q (w 0x32d617384b30df9 0x218a17cc2e505f1 0xe9265bc0fb01d2 0x16e20c3c35b030e) (w 0x1bf265cc1890326 0x179c10c4cbb85c6 0x264420189ca997b 0x32864d28ca0997f)) (q (w 0x1b92660c5530ecd 0x1c143054cc38836 0x197632e86fc998b 0x20ba663c54f0ecd) (w 0xc9c32d81610fee 0xc9c0658cc9864a 0x332e2f582188197 0x33362fc86f70999))))) (q (q (q (q (w 0x1ce4667c3630f05 0x334e1a388cc99a3 0x3356381871709cd 0x1e9c1c4872f17a9) (w 0x168c51e4cd78eb2 0xf9c66a861099b3 0x1f9c3e94cd58e4a 0xb8c3e047e787b6)) (q (w 0x42450b4cdb85c2 0x164c3e54a17821a 0xbd41e14cdd9052 0x12dc5084cdf85e6) (w 0xba418e4ce1896a 0xc6c11b8b1699c7 0x1e0258bcbb50632 0x11c45624ce58dea))) (q (q (w 0x169c602496592ca 0xfd2602c5d50bb6 0x33a62728ce7806e 0x4b2675c49f086d) (w 0x2e542dc4ced8332 0x208c4144b958272 0x33c63a2894099df 0x9aa588c2d71621)) (q (w 0xe920fbc2ab03ee 0x33ce1b082ab8362 0x33d6485873f1249 0x2aba67bc3ef0785) (w 0x1c6c2724cf98c9e 0x4142c1897a99f7 0x33fe2f3863099fb 0x13ac17782ed19ed)))) (q (q (q (w 0x84c22b4cf785fa 0x84c103880a9a03 0x3416238860e9a07 0x1872528c2ed14a1) (w 0xe41f94d0787fa 0x1b9415486ca9a13 0x1bec2794d0b8dde 0x2c32686c10f16d2)) (q (w 0x177c49d4b0d87d2 0x34462f6871c9a1f 0x294a689c6f70c39 0x12f42704d158e86) (w 0x346657783069a2f 0x345268dc4af09e1 0x1f5c0344d158e82 0x342430547d78fb6))) (q (q (w 0x1c6c0d48be69a13 0x2dfe27f850316fe 0x18d268ec47107f1 0x1cac35c87a7160e) (w 0x2f965f2831a960f 0x2ca268fc0f909d5 0x1d8a690c58b0b1a 0x1e2c18d4d238de2)) (q (w 0x48c5a484ff0e36 0x349606281148f17 0x942693c21d0c45 0x942694c02d0072) (w 0x13a2695c029006a 0xd9c5294d2d8796 0x348c2fc4d2f86ca 0x6640ce8be49a47)))))) (q (q (q (q (q (w 0x34c637885f897cb 0x294a699c1050639 0x294a69ac58d0b0a 0xeac679835f036e) (w 0x15344144d378746 0x34e63b3876508d2 0x153469dc73d0ecd 0x34fe38684e69a7b)) (q (w 0x294a69dcd3b1a6d 0x3743e04d4188be 0x3fc5264d4381b6 0x35160878bac949b) (w 0x16e26a3c6fb09e9 0xbbc4054d498aa6 0x6943cc4d4b85da 0x13fc38984c5025a))) (q (q (w 0xc2a6a6c5a309fa 0x43c1fe84f50df6 0x15342aa882c9a9f 0x354e42085989aa3) (w 0x2db26aac55514a5 0xafa54ac553152a 0x1cec39e8a530d06 0x1f6c40787670ed6)) (q (w 0x1cec33d87649aaf 0x155441782bf1ab3 0x1f6c4078d570a9a 0x203e1af83610f9e) (w 0x10c26abc2b904a5 0x194c3764d5b80c6 0x12942d380969abb 0x16ea6afc6eb0f36)))) (q (q (q (w 0x1e5a6b0c0a3013e 0x1ae439587950352 0x15342aa8d369ac7 0x1cec3418d3a9acb) (w 0x35646b287670ed6 0x2b8e3928ae29a77 0x35962d187a70f29 0x2e62698cd310ec9)) (q (w 0x7c1ef4b998c82 0x359e0d6813887bf 0x2c0e5e38d631605 0x25a6b4c49f0dd9) (w 0x17b431641bf837e 0xb541274d6b8d6a 0x1ad42f68bfa9adb 0x6fe0e781be9adf))) (q (q (w 0x182a0e7c6411979 0x32f632085e70e3e 0x35c614c82950c3d 0x2c426b9c8030f95) (w 0x94c0ae81590332 0x6640ac4d758466 0x47c0ad4d7782ba 0x1b0c1c087969af3)) (q (w 0x2c5e3998b169af7 0x29226bdc72b1af5 0x35f609187350a1a 0xc7a6bfc11b14dd) (w 0xb145da8097023e 0x1c4c274431f85a6 0x17862f085e29b03 0x178e26886f70bf1))))) (q (q (q (q (w 0x360e39d86770ec9 0x141c27e85110259 0xf1442d85a30e5a 0x116c00a8017078e) (w 0x1d543968c8a9b0b 0x1d443ad8c789917 0xc5e54383169b0f 0x101246cc8d917ed)) (q (w 0xf1431844218842 0x2a1e2f382170412 0x9425aac2f516a9 0xf125fbc24f016e) (w 0xb41fc4d8985e6 0x55c014815a9b17 0xbcc11a831c9b1b 0x167c3aa8798846b))) (q (q (w 0x67e0cf812e9b1f 0x9526c8c06304a9 0x49418d4d9380ca 0x365e33286ca9b2b) (w 0x3666246848b0f29 0xbd45da8d95012d 0x1f742c787829b2b 0x1af43cb437186e2)) (q (w 0x6fa6cec3811b37 0xdfc18c83b7045e 0x1140248252837f 0x138407683c29b3f) (w 0x100c2194da189ca 0x204e409882e9b47 0x232a6d2c47307f1 0x8545574da786a2)))) (q (q (q (w 0x81c109884a955f 0x2a4610a8a909b53 0x9526d5c4730ddd 0x36be02e8dad842e) (w 0x36c61b286af0f01 0x200c31281e50445 0x1f2c33b86ad0cc6 0x18962ef873914a6)) (q (w 0xc72069c0d3033d 0xfac218419f8466 0x32c427a4db380ba 0x130406884e89963) (w 0x36de38b84e89b6b 0x95259ec2f31679 0x36e61658057041e 0x94a6ddc66d0e39))) (q (q (w 0xbf26dec24f0056 0xe3c18c4dbf83fa 0x2fdc16d4dc1845e 0x3a417e4dc3849e) (w 0x12418e4dc585de 0x11c41fa4dc7808e 0xf1a6e4c4e709ca 0xbf26e5c2070426)) (q (w 0x37362608dcb0e36 0x1e5a6e7c5630a8d 0x1dfa6e8c7570712 0xdc1f94dd38e72) (w 0x375e0d485069bab 0x376618e81a50631 0x162c56486f309e1 0xf3c1ea8a109bb7))))))) (q (q (q (q (q (q (w 0x34e66c18d389bbb 0x18ec5b3c5df16cd 0x124c0db85bc9bbf 0x131409485069bc3) (w 0x29460098a509bc7 0x18b260dc63b1835 0x1a926f2c5ef045a 0x952144c2890cca)) (q (w 0x13f26f3c2d300ae 0xe1418c4de98e36 0x9421c2c2f1045e 0x25a6f5cbf700ce) (w 0x10126f6cbb517ce 0x191467f44058096 0x2c963288b2499ff 0xc625f8c20f17e1))) (q (q (w 0x33fa6f7c37705e2 0x18326f8c2330e66 0x13d26f9c70b0dfe 0x18ec2fd4d139a26) (w 0x15a400b4df58bbe 0x1bcc3b24df78abe 0x37ee16686e89bf3 0xbf26fecd770261)) (q (w 0x380607a8dff8426 0x380e12a82a50471 0x381637f870b166d 0x17f2703c0d902b1) (w 0x38262ef863b07a2 0x19ca705c51b19d5 0x1c2438582ad056a 0x101e02584069c1b)))) (q (q (q (w 0x21e2204c04b0811 0xbac6a548798096 0x361e3ac8d869a97 0x462210c04b0841) (w 0x24cc603411981ce 0x2bf62f68afc980f 0x1a82637c68d18dd 0x3c4632468f8d1e)) (q (w 0x319607f8cb68d43 0x35ba65bc6911979 0x1cd46f14cbd8c8e 0x2d5639a8b549adf) (w 0x2e7a605c68f1815 0x1c7c67c4b9f8d26 0x2d662f38b5899f3 0x35925a4c7351691))) (q (q (w 0x1cbc6e04d658e5a 0x36763d48d9c9b83 0x36ca6d7c6511b5d 0x18ec5a54db38ca2) (w 0xa2636982889697 0x331a5f8c2cb17e1 0xe445f24cc78e7a 0x2a463288a9097cb)) (q (w 0x2a1a528c01114a1 0x2c945444a878c8a 0x2a066e38a809513 0x328a592c8d71959) (w 0x26e46524ca39362 0x32b63928cf6994b 0x3652670c3bf19c1 0x1ca46d04cf7801e))))) (q (q (q (q (w 0x14162828c049b2b 0x33725e5c4831795 0xfc50b4c058906 0x33762418d34942f) (w 0x3772690c4831a41 0x1e9c6af4d358776 0x35d63248d749abf 0x312a0dfc72f037d)) (q (w 0x120c2cb4c4b8906 0x315e1dd8c568b2f 0x1a8e351844f0d51 0x18ba354c5531735) (w 0x301a6d0c489091a 0x37763ab87530eaa 0x2a425f2c72f17c9 0x3c4c14a918e4e))) (q (q (w 0x312e6288c4a9307 0x2d4c39085650ee9 0x331638b8cc49bc7 0xcc20b3c16712fd) (w 0x31e2335c7590cd6 0x310a34dc69b0d16 0x25946c3497f843a 0x310e3a9879692cb)) (q (w 0x31e23fcc7f90371 0x1d726c3c6930d0e 0x1d7662c845708aa 0xc640fd82ad0731) (w 0x15543b54e0f9bb2 0x2f02709c67d1c23 0x31409e4bc1898a 0x385e343860c9c2b)))) (q (q (q (w 0x184c30684711905 0x38662a487669907 0x214a5eac75317a9 0xa843bf4e1b810a) (w 0xbb46494e1d8f06 0x178e1e885e29927 0x1adc3754e1f8c7e 0x101c2834e218d0e)) (q (w 0x1bb423786e69c47 0x389633f8bec88df 0x3672713c3ef0c65 0x12b42674e298e2a) (w 0x305e06d8c169c57 0x2472716c36b060d 0x1ce45644c239846 0x38c62c887829c5f))) (q (q (w 0x25a719c6f9060d 0x26ea1c2cdd9070a 0xb7c7164e3595f6 0x38de3248da09c5b) (w 0x368632482331b41 0x38d633a87a91c69 0x38e632782d5174d 0x34ec4d34e359c6a)) (q (w 0x122c246879b0f4e 0x38ee4b1887f08fa 0x38ec71ec3550745 0x355271dca4b1376) (w 0x1cf43d389a719e6 0x1dac3b28d591376 0xaec15e86ed15f6 0x121c2468e3b0572)))))) (q (q (q (q (q (w 0x193c4b1887f08fa 0xe8c13a8afe9aab 0x1e6c4dd8745064a 0xbfc16f83570726) (w 0x254049848b091a 0x34d2499c933129a 0x17e425a84b703c6 0x13d460d86ad15fe)) (q (w 0x4144d183fd1a26 0xe6418c83170e6a 0x11f404a80930eee 0x38ee31c85df10fe) (w 0x30ba6ccc72f1b31 0x30be12882fd00ca 0x194c61781fd15fd 0xc6418b898b0e6a))) (q (q (w 0x36644dd83991c76 0x1db4499891705d2 0x254049876f0ee6 0xd2471b89af0cea) (w 0x11442298c19067a 0x1e6c4dd40939366 0x12341d18afb06aa 0xaf43ee40958916)) (q (w 0x35b23b6c82d0576 0x245a3b9c64f042a 0x1cfc6038b911aaa 0x123457d87651376) (w 0x1144229848b0892 0x26dc71a894d0cea 0x2e9c15c80949267 0x112449986a6812b)))) (q (q (q (w 0x26cc04988f908a6 0xd5c1d1409391f2 0x11241a888d89267 0x1a9c5d3c45108a6) (w 0x30be22984490bea 0x30646c3864f0129 0x11442298c2f1356 0x1a9a04ac9b30cea)) (q (w 0x2544a68e390692 0x2564d984530892 0x26dc617c67515f5 0x35563d489bb0f5e) (w 0xd7c6b6c2bd14a5 0x245c1838cf31a6e 0x301c4d38b910aaa 0x1bd439f873d0f4e))) (q (q (w 0x1d946ac876b1376 0x122c224848d15f6 0x21fc23e845108a6 0x253447c867512c6) (w 0x36643b789b69b33 0x24c04a8d55043a 0xaf440740939366 0x3556062830a812b)) (q (w 0x26ea6ccc7351479 0x1cfc39c8c071722 0x114c2458449091a 0xcfc46c4e3588a2) (w 0x11243b2873f180e 0x1a6c33a845108a6 0x26cc04984510d1e 0x1a3e3968d4c8127))))) (q (q (q (q (w 0x17fa6a6c1050a0d 0x2a7447c4e3787a2 0x26ec4db894d068a 0x26ac37587a90f5e) (w 0x12344a6864f05aa 0x38e604989b3090e 0x38ee54e82cd11f1 0x1bac71d864f1355)) (q (w 0x121c24687770f72 0x1d7c1ce80931366 0x23e271dc5b31c72 0x1d9446c867f069a) (w 0x114422984491c6a 0x154c1e88ba49c7f 0x294c6b88d369c83 0x1d9c6f0867d0e7a))) (q (q (w 0x258c43f847d0ed6 0x390e6798d830bbe 0x18742dd83fd0b35 0x1f3c35981b70152) (w 0x20b46b88841109a 0x15342aa8d37105e 0x11f46c18cf31c86 0x245c2ef896310fe)) (q (w 0x26ac4d7898b1c7e 0x18dc32786490ca6 0x109c1fa4e3f9366 0x13a427286090072) (w 0x390e0db87ce8c13 0x38ee71c8e3b1c7d 0x1bac3cd82b91c79 0x121c245848d0f4e)))) (q (q (q (w 0x175a71ec0931366 0xd3446c4e3f835a 0x112622884530892 0x193c4d58a9b11f2) (w 0x294a228ce351366 0x11a42948c49014a 0x2e6c1d286590532 0x292c3c1878115f6)) (q (w 0x38f44dd873906c6 0x245c4b1887f08fa 0x38e471d89a708a2 0x122c2848d9888a3) (w 0x2e9c4db44538912 0x1c2c0fd445188a2 0x366639a8b408913 0x20d471cc11b0639))) (q (q (w 0xba410982070476 0x26ac712899e906b 0x20d417e87270e52 0xb3447c835301e2) (w 0xed44db8e3505d2 0xed43dc872f1722 0x20d64d3848b091a 0x258c43f847d1a75)) (q (w 0x26ae47c89a70572 0x26ac69dc2d51299 0x1ba441a89170892 0x24c4d984510dca) (w 0x2e9c4db848d090e 0x26ae17482fc906b 0xeac2a481ad0ba5 0x122e243848b1736))))))))) (q (q (q (q (q (q (q (q (w 0x26dc4dd894d0572 0xff431e84169c4b 0x27c0538da1135e 0x35641b2891714a6) (w 0x153c62483a31496 0x11f45cd83ab0aae 0x23e439c896310fe 0x26cc37482b9059a)) (q (w 0x267c24684870126 0x144428d89a31316 0x25344dd8e250a2e 0x1ba441a87b30f4e) (w 0x24c4d984510dca 0x2e9c4db848d090e 0x13c41fe86b0906b 0x14a44d1898b0efe))) (q (q (w 0x114c28a84450a56 0x21542d9899f0ab2 0x294c3e7854f107e 0x35641b289170d06) (w 0x6bc1d18a4b15f6 0x122c5cd83ab0366 0x26ec39c844911f2 0x11f43d987a7129a)) (q (w 0x1ba415c896310fe 0x24c4d984510dca 0x2e9c4db848d090e 0x319a224c835116e) (w 0x11244d38d3b0572 0x24c4d984510dd2 0x20d445b848d090e 0x112610a8cf88127)))) (q (q (q (w 0x1d9a228c10509ed 0x152471f44538a52 0x121e26083c688fb 0x13c2245c58b15e9) (w 0x1ffc101448d87fa 0x103c30e4005800a 0x87408283168407 0x1cd41788b408fff)) (q (w 0x20fe0878d12906b 0x41443fc2f10639 0x23e61ae83a4916f 0x15e42b2857511b1) (w 0x15dc2b38c78922f 0x16ea4a6c9c711ce 0x138a4b1c5b908c2 0xfec20a498b87ce))) (q (q (w 0x158c2618166933f 0x268e285896e82cf 0x179c5438a891bd5 0x13945538ce6934f) (w 0xdc27249af89c2 0x19144d349b389c2 0x26de5438b30934f 0xf9602e83e51b45)) (q (w 0x28024ddc54d1059 0x24c04b4a018126 0x24460498910812f 0x285251ac0931469) (w 0x24c1644a158126 0x2a060498a808593 0x2f62161c0930585 0x24c55c4b318126))))) (q (q (q (q (w 0x2afe0498abe9573 0x2ec256ac09315a9 0x24c5414b418126 0x2e9e0498bb49507) (w 0x260a00bc093002d 0x24c00a49838126 0x36049800c802b 0x2c5a588c0931621)) (q (w 0x24c6af4b178126 0x2ed60498d749763 0x2c0a5bfc09316fd 0x24c0df4b038126) (w 0x2f660498dec837f 0x3612673c09319ed 0x24c18f4cf78126 0x34ee0498df6863f))) (q (q (w 0xe1253dc09314f5 0x12f44d140938126 0x8442f38a24870b 0x2896423859a9347) (w 0x31e26afc1b50279 0xd545684d758ea6 0x368635c862c9b0b 0x8746d1c355062d)) (q (w 0x37de06c81389bdb 0x38964df857311b5 0x38d60238049062d 0x1752282ca010a09) (w 0x1af404b4e3b9402 0x11c02585029c7b 0x38fe3d08c728a07 0x20e2722c2f10e39)))) (q (q (q (w 0x1d5c7224e47802e 0x39261f484e29c8b 0x1b92725c6471701 0x2c02726c6b90c8e) (w 0x10b437786e50096 0x1e8c3d389ee9c9f 0x2f0e2878bc29ca3 0x2b1a729c49f1c99)) (q (w 0x1ae46b24ac785e2 0x395e2f5871c9cab 0x216234ec69d1545 0x396600a8017001a) (w 0x396e00a80170785 0x39761f783ed08b6 0x54006801711e5 0x5400b885a9cbf))) (q (q (w 0x15bc34e4e61801a 0x143c2ec469d8e3e 0x399626185469cc7 0x28f2733c0150031) (w 0x34ec0068015078a 0x362269dc5690a12 0x131438e4d8985ea 0x39ae11780969cd3)) (q (w 0x39b63a986b70f3d 0x253626389171299 0x39be1198d8919fd 0x39c61c482f10641) (w 0x265a739c4650825 0x397a73ac9e30c7e 0x39bc38e4e5f8aea 0x39de32285e7163a)))))) (q (q (q (q (q (w 0x362273cc75312ed 0x1c6411986311b7a 0x1a3634686129cf7 0x18d273ec38915a1) (w 0x359273fc6bf0bda 0x1ae43174827904e 0x157c69d4e818c92 0x18d443c862c9a77)) (q (w 0x1ae432488268c6b 0x1d2c3d18794904f 0x35a63298d6890f3 0x32ca741c5a90f31) (w 0xd41264cb38cb2 0x1646c681591506 0x3a1e3228a889d0b 0x39ec6958a8302a5))) (q (q (w 0x1641198317063a 0x3a2e2d6879e9d13 0x25a746c1c902b9 0x1847464e8f80c2) (w 0x8dc08f809680c3 0x371c5a083190636 0x3bc02a815c9d1b 0x3a462c1879a80ab)) (q (w 0x3972749c3550d56 0x8ac55a497792ee 0x371c5a08ab8956b 0x25c5a08be69d2b) (w 0x3a5e3aa8e5c97cf 0x32dc202841b1c99 0x1b9a74ccb990d22 0x3a763728e9b817e)))) (q (q (q (w 0x27f274fc6c30c69 0x158c63c4ea19622 0x33de0068cf69d47 0x3400a801710a1) (w 0x3a9e0e480969d4b 0x574090805f012d 0x8445584ea982ae 0xd541d24ab18e3e)) (q (w 0x3ab611880969d57 0x3abe3aa85a90f29 0x1062058c0b10305 0x70c04b4eb1891e) (w 0xc7c12941c383a6 0x16ac04b4eb38466 0x2c9e3a98b269d6b 0xc7a741c7551d05))) (q (q (w 0x47c5544eb78466 0x3aee2518bc69d73 0x3a2467f8d890639 0x1e8474c4cff8466) (w 0x1d4c3aa80169d13 0x3af601b86109d33 0x1c641198e871cdd 0x3ad43cc4e6f8e0e)) (q (w 0x362455d88589d0f 0x194537815901ee 0x48c2868d7d080e 0x3b40808c589577) (w 0x17bc1038e0e9d6b 0x372275fc23305d2 0x1ca417e8ec18426 0x32e0c780ca9d87))))) (q (q (q (q (w 0x4a406b8af71add 0x724540418f898a 0x38c07788629d8b 0x38c077885a9d8f) (w 0x38c07788d29d93 0x3b360a48ec49d97 0x3b3e70e88110efd 0xc746ec814b1d41)) (q (w 0x1ccc32486310e32 0x1aa44734ed18466 0x192c394851c9da7 0x2d6276acaa505fa) (w 0x32dc34883f30072 0x3b660d885b89daf 0x3b1a11ac7330469 0x30d44764ec781e6))) (q (q (w 0x30d44a04edb91fa 0x11c476b4edd93a6 0x237461a88cc9daf 0xffc22f8cee9dbf) (w 0x2d342db87410e86 0x33be2c58ac91bb6 0xfc0218ba31111 0xef46ed896c9dc3)) (q (w 0x307e2408c1e9dc7 0xaaa772c58b1a35 0x1c6431a4ee786ce 0x1dfc1aa86ab0632) (w 0x162c11987331592 0x13cc45b89289dd3 0x1ccc77486f30e8a 0x22de4a8858b0466)))) (q (q (q (w 0x2a744e68c351275 0x219a76dcedd1db6 0x18d2775c0e501ea 0xe64776c3c9056a) (w 0xbf419e82070426 0x376418c8dc70e46 0x338c08d812305d2 0xf22777c7330466)) (q (w 0x3bc638185ef1bfe 0x51409182e91da9 0x1ccc1198ce30296 0x3b541038d009dab) (w 0x3bc431a82b50d92 0x46c0a2814b1d42 0x338c18c8dd90246 0x1ccc1748dc70466))) (q (q (w 0x34060228e8e8d93 0x2352747c2bd0755 0x3bc64718ed587fa 0xefc4b6858b09e1) (w 0x16d41d24ef3877a 0xf1c6eb80969deb 0xac40a9805900be 0xc74766818f0456)) (q (w 0x48c39a8dc70636 0x375e3a28c40831f 0x12b43798c770a0d 0x1e0c3a2893e9d9b) (w 0xa9c1294ef78ca6 0x39ac18b4ef98732 0x162c4e84e6b9c6a 0x3a9a77dc6531dee))))))) (q (q (q (q (q (q (w 0x3bf60a98ea7837a 0x54a77fc10515e9 0x251a780c05f0392 0xff46ed4947878e) (w 0x1d1449789371bb7 0xd0c46d4f038f06 0x3bc427b4f05926a 0x162c46e4f0791ba)) (q (w 0x1640778efc9e13 0x1e0c6f686209dfb 0x37b627886f30dee 0x63a785caf512a1) (w 0x239a0c7c2e901e2 0xcf44664f0d970e 0x1e0c3a28f0d1e1f 0x27ac19e893c9e1b))) (q (q (w 0x3c4e1aa8f0c9e23 0xf1c78ac0f505f9 0x141c6b787051b96 0x101c0c78f130b06) (w 0x144c5478dc70636 0x3c4e17486c90e6a 0x3c5e1a8833b1db5 0x2e1c4cc8ddb13a5)) (q (w 0x25ac68589e29bb7 0xf2c1fa8a69089e 0x2f42dc854909d2 0x260c08c81ad03ba) (w 0xc6c42b823f0e1a 0x1ee46ed8355062e 0x84c10381fd067a 0x83410a86c91e2e)))) (q (q (q (w 0x1ca417480f905fa 0x377a08ccf130a3a 0x24bc49d8ddb843a 0xd541ae8317126e) (w 0xbf410a81191e06 0x147439482e901f2 0x2a7478841199e26 0x273c48189e1186a)) (q (w 0x3c0c78481189e07 0xbf410682151e2e 0x1b2428e872901f2 0x236a08ccf1305d2) (w 0x3c2619d833d1da6 0x6f45c383551cd5 0xd4478081531dba 0x3b767848edf01e2))) (q (q (w 0x3b1473583131df1 0x3c47808153037a 0x146476e4ec585d2 0xcec46e4edd80ca) (w 0x3bec76288dc9df3 0x162c77c8bb306ba 0x4640328f131dba 0x85478b88568233)) (q (w 0xbf4103820d0426 0x2ece174851d0e52 0x3b76103821310b5 0x1c9c19d834d1db5) (w 0x218a76dcedd05fa 0x24d277dc2070426 0x3b6c245833b186a 0x236a784c2e906a2))))) (q (q (q (q (w 0x146478488dd0916 0x48c08d81451766 0xbf208cc119020a 0x233a5d9c2150e4e) (w 0x1b242898407031e 0x8746d187829e23 0x25542788c1b0de6 0x1ca407c82fd042a)) (q (w 0xba44a4851d07fa 0xd5477b4da392a2 0xcec0de8e6b1d8a 0x233c03281531e02) (w 0x3c44674ec58b16 0x162c6d18ec51def 0x1b244ab8f1112a2 0x84c4334da38232))) (q (q (w 0x1ca417e8ec5840e 0x25442c58f0b129e 0x414091811b028a 0x46617481191b46) (w 0x368e3e088010445 0xe8c05282bb0ff1 0x3d44794f0b874a 0x3c4e0c788de9e23)) (q (w 0xd4419e8b21169d 0x8741e589dd062e 0x298c60d8a69153a 0x85447f88f313ae) (w 0x7f4103820d0426 0xff439480f905fa 0x264478989cb0a3a 0x2d3e17489d9080e)))) (q (q (q (w 0x23ca789c65313b5 0x95278bc2070426 0x1bfc18d8a831e26 0x3c66174888f05fa) (w 0x1d141ae8e3118ad 0xf644ee833d1272 0x29a454e84670cf2 0x23fc4eb80c315fe)) (q (w 0x7f410682151e2e 0x26944ec81531e32 0x12bc032840b111a 0x144c4e58519137e) (w 0x4643648953169e 0x8ac789825098af 0x39407a8f1711e6 0x1b245a7806518ae))) (q (q (w 0x2c4412a4b4f8232 0x1ca428e89db0ca6 0x5140a58f1705fa 0x2d3c091811b023e) (w 0x46608c888f05d2 0x23a2447c22f0499 0x63e2898407031e 0x93416082cb012d)) (q (w 0x31427a4b4f840a 0x21343594c57896e 0xf3c33c882d1c63 0x18742fe8aff053e) (w 0x279c2ef8b891bbe 0x7f410682151212 0xff439480f905fa 0x26144cd851d0c7a)))))) (q (q (q (q (q (w 0x3c4e4ea89df1372 0xcec4f987c31285 0x14644e488e906a2 0x63c4ef82e91e26) (w 0x46608c86c913da 0x2d220c7c0f111d1 0x16f2364c71b1b12 0x2a42dd4f13891e)) (q (w 0x55c05a8a809e33 0x1cd40918f1b82b2 0x362602d8d889e3b 0x3c7e1f3864d0859) (w 0x3c740ac8d89080d 0x362639a812316fe 0x13ca790c339120d 0x3d41e24f238322))) (q (q (w 0x8d4793c0e51e4b 0x1ccc0918f1d16fe 0x48c5bf423585d2 0x3ca6251843496ff) (w 0x24ba6f6c4511bd9 0xff46f64f2b986a 0x3cbe2c58f2d8c7a 0x38c0ac4f319326)) (q (w 0x21fc1cc4f338236 0x124046808f1c6a 0x2f45404f35808e 0x2a2c66f811b02b6) (w 0x2ad421a843307d6 0x37b266fc0650ca2 0x3cde31c83fd0b16 0x2632794c6531e51)))) (q (q (q (w 0x3ce657a84f707fa 0x3cee5c783f30c15 0x37b279ec04502b1 0x3bc646a8ef10c7a) (w 0x1ccc3228a871549 0x1bcc7744aa58466 0xf12774c58b09e6 0x2732537ca6f01ee)) (q (w 0x3ccc76d4f3f9e62 0x237417480f106a2 0x3d060828f089db7 0x3d0e0788f3302b2) (w 0x9340fe8e091df5 0x46c6ef8f45843a 0x3d1e6bb81591622 0x2d9e671821d16cd))) (q (q (w 0x47c6ef8b111e89 0x23547a380e516ce 0x18dc79f8edb1e86 0x4147034b678c9e) (w 0x381e1e88af514ea 0x273c4e189950b16 0x2d9e3278b6713c2 0xb5c08f8a811af1)) (q (w 0x46c0ac4f3f9622 0x3cdc41c4f4381ca 0x85476e885910a2 0x3cfc12a8abd0426) (w 0x2d9e7a182e916ce 0x17ac707832d03f5 0x64707c22b167a 0x85439382fd01ea))))) (q (q (q (q (w 0x3cdc4cb4f4585d2 0x3d144f18edb13d2 0x2dfc79a8f4316ce 0x3c425b3c119080e) (w 0x2e8c0828159151e 0x26fc4c889cb07fa 0x3d0c5bf8b6713b2 0x3b6a5b3c4070232)) (q (w 0x3d459b4f118e6a 0x3cde10a864f05fa 0x30d4497833b1de1 0x2652778cf2f0b16) (w 0x3bc44f089c31c0e 0xba4788858b1e6e 0x265a703c6ff0e16 0x27444f48f119e5e))) (q (q (w 0x237a703c7351c0e 0x3c5c17e8f4581e2 0xba45b386ff1c0e 0x3c925b3c1191e86) (w 0x48c6c48b7f151e 0x29dc10982549b13 0x337c17486531e7e 0x381e19e89ee99bf)) (q (w 0x271461a86a9127e 0x337c4ed8edb9db6 0x3d0c79a8d890812 0xf0a792cb670232) (w 0x296c55a83eb0092 0x3cfe7a1843314ee 0x380479f86531db5 0x194c4ed840905d2)))) (q (q (q (w 0x1cd42048e011e7e 0xba45b38f250dfe 0xf0c2734b678232 0x380402382071b96) (w 0x3e4394815905fa 0x3c9607888dc9db7 0x3b741268a8302ba 0x41418c8f431dd2)) (q (w 0x1ccc119823519c6 0x376475089db05d2 0x3cd417487330466 0x3d0c76d8b670e66) (w 0x2cda5b3c2e90232 0x383c67183c9048a 0x85439382fd0286 0x19402c804505d2))) (q (q (w 0x50c78488dc9dd3 0x16442d8a8f020a 0x23547a08a8e9e13 0x162c79688391472) (w 0x24c614893c9473 0xd5451c88590456 0x11478482e91572 0x28e6032805f00b2)) (q (w 0x18e41fe83d10829 0x26fc4c889cb13ae 0x3ba451c8f0993b2 0x1942038b7f009a) (w 0x55a51cc11916ce 0x28e4072811b1502 0x2d9c02f82e90232 0x274478888e29473)))))))) (q (q (q (q (q (q (q (w 0x3cdc17e80f113b6 0x1c2c03282e9042a 0xbf2774c7350dfe 0x3b4a788cedd1e4a) (w 0xbf478180f1069e 0x3bc44e18859040e 0x3ba478482e91e22 0x1bfc0328059009a)) (q (w 0x5d40ee4ee98e6a 0x46c06b8157032e 0x28e43868ee901ca 0x2d9c02f82e90232) (w 0x8542438dc89473 0x3e439482fd040e 0x121e0328059008a 0x46c04b8ebf1dd9))) (q (q (w 0x2ae46718dd90126 0x28e439982350466 0x11402c805f090e 0x28e6174811916ce) (w 0x3cb44a48cdf12b1 0x362420489510b16 0x28e44ab895310e6 0xbf25b3c1191e86)) (q (w 0x380443382071dee 0x4647a18b670dfe 0x2dfa5b3ca3905d2 0x101c79789510e6a) (w 0x255c5b380651292 0x2d9e51c89530232 0x4645b38235116d 0x3b6a11aca3912a6)))) (q (q (q (w 0x22de17484871e86 0x212a11ac119046a 0x2a0c18c4a398236 0xbf411786ff049a) (w 0x35dc6d481c9012e 0xba44518f4302ba 0x1f8c3f64b6781e2 0x3140128d2501be)) (q (w 0x13c426784cd0326 0x2dfe25783fd09ea 0x24c6718ebf1471 0x2dfc4f687330466) (w 0x16402f80651336 0x27cc4ea855316ce 0x4cc07883511e3a 0x23a417488a305fe))) (q (q (w 0x28e611a89df0232 0x101a5b3ce0913cd 0x28e44e444238846 0x35443ee4235846a) (w 0x8d251ccd590ece 0x242a08cc119116e 0x333a11ac36306ba 0x12146074b7f8e8a)) (q (w 0x2bbc3c28741191e 0x15444164c0f999e 0x1d043a18cef1042 0x3b94564848107fe) (w 0x3c62410c4ed1dc6 0x7f42fe4cdf814a 0x17fe23485fe99df 0x34963e387eb01bd))))) (q (q (q (q (w 0xc326a8c03307e9 0x1e026c4c03f0082 0x6c47214da98c2a 0x397e2b28e5e9c87) (w 0x333a6f4c70f1bd1 0xd8c5c38cf199e2 0xa6467283069dc7 0x1a246054ee9852a)) (q (w 0x12bc25981169817 0x3bc60d683a69ddb 0x333a77bc3eb0c1d 0x1ce41b18b9b1dea) (w 0x215424887ce9deb 0x186c248c6b11022 0x13c43c285bb053e 0x1d043a1830713f2))) (q (q (w 0xd8c66786f50de6 0xbb41e14f038b16 0x33f667e87829e13 0x25ea788c1191b4d) (w 0x131408e815900ca 0x1344cf497b81ca 0x1e124cfc2510c62 0x308278cc4850906)) (q (w 0x1e465c83710e82 0x1f043f7811700fe 0x36a203cc7cd0f8e 0x1f8406f829f004a) (w 0x45c3f687ef0fc6 0x1f8203fcf19018a 0x3bb43c087ef053e 0x3c6403f84cf0de6)))) (q (q (q (w 0xea415e88f480ff 0x1e208bc1b71bc2 0xb8c26684cf004a 0x1fc18386fb05c2) (w 0x36246488cb9022e 0x2dfa03cc3631e32 0x2ba478741178b6a 0x233408b807886e3)) (q (w 0xd441b8833d074a 0x1e627683630266 0xc1a08bcf110a26 0x3b943c28aef0c36) (w 0x1f361b1858b1042 0x1f34410c35111b9 0x3c4408b851d0816 0x33e44ac4117869e))) (q (q (w 0x45e08b8c5e96ff 0x45c610c35111b5 0x32e605485bc822f 0x303a6d4c1b70752) (w 0x1e140db83fd053e 0x3c0c3e689f91dca 0xd8c78c8d890b16 0x163e2c78ed88f9b)) (q (w 0x1fe183807f0611 0x3462607c20114d1 0x1f361b1858b0f9a 0x1f363e683bb1699) (w 0x1f342c78da900fd 0x1e203fc3631b12 0x4140ad8edf00ca 0xd8c1d28371035a)))))) (q (q (q (q (q (w 0x3c441a7833d06a2 0x18e45b24079822e 0x1f362f38aae822f 0x1e6610807918bd) (w 0x3b8c16f85b500fd 0xe94473833b1282 0x4cc354892506c6 0x1846bb809680ff)) (q (w 0x2ec0ee4aaf81e2 0x256a5b2c15d1aee 0x1e408c807f0d52 0x253c77a89c680ff) (w 0x46403c807f1232 0x1fe1a188ca80f3 0x1f32674cce91a2d 0xcf476f47cd8c92))) (q (q (w 0x346603c850d06a2 0x3c226d4c3630749 0x11402c8487023a 0x47607c815d02ae) (w 0x3b0e17e82151d85 0x25ea76cc19d0b5d 0x121c76d497b801e 0x101c31382549dc7)) (q (w 0x84c5868b65049a 0x140428183c3028e 0x3b8c38782ed1bd2 0x159408e8ed912f6) (w 0x12f456584e709ca 0x3b7a565c0f90e42 0xcf468c8acb06a2 0x13047614b6580f2)))) (q (q (q (w 0x121e07c84871db6 0x101c5f886271b71 0xf140908b0d03ba 0xbb46f4850106a6) (w 0x25ec771870f05d6 0x11c40bd857f0a6e 0x12f427384e5023a 0x47639480f90a1a)) (q (w 0x308a2bfc7291b99 0x1ce4465833b046a 0xcec6784627924a 0x3bd44e9858b11ce) (w 0x4645b2811d0c4e 0x18fc57c462780f2 0x2c36614895092f7 0x2b2c5864b658a1a))) (q (q (w 0xcf4494836b16ca 0x1e43138119121a 0x2c3619d88ce9597 0x2544717836b1252) (w 0x2434565895b023a 0x1e608c80790c4e 0x1a3208ec35111bd 0x2e3c1f946278bd2)) (q (w 0x1a442bd8f3a8d1b 0x39417e457b98e6 0x2d964798acb85de 0x4725f8c21d1aad) (w 0x31243fc4c2380f2 0x33c61d280a50532 0x269409987811496 0x277439c8363111a))))) (q (q (q (q (w 0x355e38c82fc9a33 0x254c08c8d191239 0x2d4403cc0791846 0x35646b68d369847) (w 0x36e615d8d1999e6 0xce448486831a6e 0x1cfc39d873d1286 0x261445087670ed6)) (q (w 0x46449389df1372 0x1e44ae8c2313e6 0x24246dc89329b9b 0x228419d834d1286) (w 0x153447489b9130a 0x4644938dcd0aaa 0x277c4ae8c2313e6 0x1db469b407980f2))) (q (q (w 0x11942ff411999e6 0x1db635488c48bff 0x308e38e85491c55 0x36e625884b302c1) (w 0x32de6398ed7196d 0x187a6b6cd591ad9 0xd44452429d853a 0x81c10988b09b9b)) (q (w 0x3b5e03c8dcc9c57 0x3b6607480fb0031 0xcf40da88f91199 0x2c4412648f986a2) (w 0x23e476b4edb9bb2 0x84c103801891f3 0x20de41b8b6a9daf 0x1baa47cc8f90239)))) (q (q (q (w 0x28843b64b6b9e26 0x229c19c88aa8edb 0x3b8e07d88d29dbf 0x3b4a772c33b11cd) (w 0xd7435489410676 0x1db603c88f90eda 0x23e626281290a01 0x1db2776c6950ddd)) (q (w 0x239a3b6c777073a 0x82c56f4ee39dc6 0x38b44bf878095bf 0x3bd61a688de92ff) (w 0x280a781c1b30fb9 0x1c9c4eb4f098532 0x3c4e61683a49e23 0x3c9649c833b11bd))) (q (q (w 0xaec6b64f3b86ba 0x153c1d18c4f1e83 0xcec49c8b9b0aae 0x25c444689a511be) (w 0x22f479d8ef511fe 0x1db41ce877700f2 0xd4479d8f129deb 0x3bd44ee8079117a)) (q (w 0x1db63b68777073a 0x83410382131089 0x3c8619e8f209deb 0x3c844a0834f11d9) (w 0xa401b8cea9e43 0x2d7e3998b5e99d7 0x188a79dc21310ad 0x3cb431e83fd0efa))))))) (q (q (q (q (q (q (w 0xff43be8d129e8f 0x2efa7a4cf2d0c7a 0xf4406188bf1c56 0x1fb457981150796) (w 0x155c33a882d1796 0x36c43b387650d5a 0x16442ca8ba30f02 0xbfc796863d07fa)) (q (w 0x1ce445a88af10ba 0x37ec4534bbf9176 0x1d9454e86ab0cea 0x2d826fdc7390f02) (w 0x2b7c12781fb0d0e 0xd34350822b0bd6 0x85417e88a50676 0x194c24f8dfb117e))) (q (q (w 0xba43b68bbf1166 0x383c54e88be977f 0xbf41a686a1114e 0x160c6b788a51c56) (w 0x1ddc2058407170e 0x37ee39a861705d2 0x1d7404b85a511f1 0x2aac19c805d00c6)) (q (w 0x8bc57d867f114e 0x1d7c17487770456 0x176329850f0e6a 0x2d545888e2b049d) (w 0x169639a82e91bb2 0x23e202ec65300ba 0x1a84675810318ee 0x17445f821505fa)))) (q (q (q (w 0x143c32985a50456 0x1cd479a8dfb1166 0x1ddc263839d177e 0x17639c82e90eda) (w 0x2c4404b82b50dd9 0x169679a83191bb2 0x1d763488a1519f1 0x22c033849f0b49)) (q (w 0x2c446de833d0732 0x3cd43d686491d42 0xba41198dd90632 0x12bc24640678e66) (w 0xef41e0861c8b4b 0x19f45798624977f 0x2d2c1fe85910b2a 0x238446888dd07a2))) (q (q (w 0x2a741a688fc8c4b 0x17ac79b4c77939a 0x194c5354dbd90ae 0x235454e8a3694d7) (w 0xf345794a379326 0x1fb43f7882d0fc2 0x1fbe41089d28fdb 0x214406187ed0229)) (q (w 0x7f41038e0912ea 0x36462541158c7a 0x12bc700811505fa 0x376c4f2411587fa) (w 0x1fb637f872319c6 0x1e046d886ad0229 0x13d478c876d0b66 0x16542c883fd095e))))) (q (q (q (q (w 0x1de63bc861c822b 0x4143f681150de2 0x12bc79683fd09ea 0xba417f8ee10fde) (w 0x3941e341158c7a 0x2d2479a8a8f01ea 0x144439a81231e3a 0x2a3c79347ed85d2)) (q (w 0x1cd40918f1d0fda 0x234a3f6c2e90a22 0x194479f47ef840e 0x240a5a4c51b00ca) (w 0x27844718a9d069a 0x17bc7008c589897 0x182a6edc7030e22 0x1eb43278691142a))) (q (q (w 0x1de46f64dfb8e3e 0x8bc51a47798de2 0x17c0ae4a3582b6 0x34a67018d289bdb) (w 0x29aa3aec7ad0eb9 0x3c40ae4e038812 0x48c2044e0f839a 0x146c0328a6b02b2)) (q (w 0x14442028ed09c57 0x1d7610a875c9da3 0x93a695cd2b1bd5 0x10242184f278456) (w 0x2c446c880969e97 0x58c06b4d918ca6 0x8bc1274f4d824a 0x3d3e3298b111b22)))) (q (q (q (w 0x274a553caa707f1 0x3d460828123175a 0x3d4e1dd83c10bf1 0xc947aac1e50449) (w 0x239c0748ee29eaf 0x32260d78c889dc7 0x23627acc18d0ff1 0x347234f5b8ac2)) (q (w 0x6bc7814e47802a 0x199e33385f29e07 0x1a7e34f8a151561 0x20da558c7351669) (w 0x20de3a087430de6 0x232259ac0651c1d 0x34ba7aec33b0672 0x25a7afc3ab0366))) (q (q (w 0xcec4724f618582 0x28127b1c35d127e 0xe942ca82991ada 0x1ce45c387810746) (w 0x16565cd854f0aae 0x16541d1829913e9 0x1ce43c0876d0b66 0x26c444c8f630b2b)) (q (w 0x1ffc7a349f592fa 0x146c59a47ff9e92 0x27d64fa89ee940b 0x25a59accdb0611) (w 0x9326b6c0470256 0xba46494f4780be 0x11d623a8d509927 0x1a6a6a8c6911b0d)))))) (q (q (q (q (q (w 0x1cac73f469b8d32 0x2c9e3958b269b0f 0x39c2563c72f158d 0x1cb47574e718e5e) (w 0x1a763d1869c9cff 0x397a313c71f0c4d 0x1c9c56f4e5f8ad6 0x23e639a88f895bf)) (q (w 0x3912757c1d317a1 0x1e9c7294e458e5e 0x268e32089a29ca7 0x293a737c70f1cdd) (w 0x18c7944a4f8e4a 0x307e0218c1e9e53 0x3d323e6c71f0f99 0x192c1f24f4985ea))) (q (q (w 0x2aee39a8aba87cb 0x39ea413c72d104d 0x1ccc7464e7b8e1e 0x3ade3998eb69d1b) (w 0x3bf25a7c011169d 0x1cd43c54efd800e 0x24e6e380928f17 0x33fa75ac7291d69)) (q (w 0x1ccc73b4cff8c8a 0x3a160038e849cef 0x178275fc7331d7d 0x146c76845e18782) (w 0x26be39089ae9da3 0x3b6a761c7291d85 0x1c2c6ed4edb9b8e 0x3cfe45b8f3e9bb7)))) (q (q (q (w 0x20da248c4850921 0x1cbc74a48378e72 0x24e17880929d2b 0x39da67fc73319fd) (w 0x1ca42434e778e4a 0x38de31f8e36890f 0x3cfa759c7331d65 0x2947ac4f3f80ca)) (q (w 0x1e0c7a6c3a50746 0x3c6443088cd0e8a 0x1d147ab8e2c9eb3 0x1bd41844f5785be) (w 0x31627b1c1891892 0x101a7b2c00d002e 0x33945b44f678a1e 0x67e399819e99cb))) (q (q (w 0xd747b4c3511199 0x24ac3a28c629ed7 0x274c09188c49edb 0x19fc1ae8ede9edf) (w 0x22d442e87650b2a 0x22927b8c739115e 0x3dd64558f738676 0x1c9c02e8f7786ba)) (q (w 0x1747b888be80bb 0x188202ec9f5118a 0x1fba021c0430082 0x33ac79f47ef8426) (w 0x33ae715851b0ca6 0x266431e83fd0ef1 0x1fb420489d319d6 0x1de630b87770e72))))) (q (q (q (q (w 0x189646e86250b49 0x33ac51b863d0676 0x311c3f684091dc2 0x1ddc3b686171b62) (w 0x39442b4e2b873a 0x8547008adf05fa 0xcec57d86750c9e 0x1de41748e2b0e4e)) (q (w 0x1741ce876d13ea 0xd74687861c9c57 0x16941fe8f4d0efa 0x28dc770862518ee) (w 0x1db42d98c471b62 0x18f431c89928c4b 0x10246758625146f 0x1de430b87770fda))) (q (q (w 0x18961ce876d13ea 0x2d2407880e51b79 0x854700840905fa 0x38ac31287270fda) (w 0x185c1748777098e 0x1741ce876d13ea 0xf445d989e48c4b 0x3d440a9804d082a)) (q (w 0x274c4cc83fd0c7a 0x1fb407881cd140a 0xe7402e862511ce 0x176174876d0eee) (w 0xbf2312c5111e39 0x312a3bcc0f50436 0xba447180f11766 0x81c5fb8092940b)))) (q (q (q (w 0x215c32482331d7e 0x1ccc07880e501ea 0x2ed402f80929693 0x24e3998ed10466) (w 0x1ddc5a487331e6a 0x3b44584bb5873a 0x1646e44c4b8202 0x3dc00c4c7780ca)) (q (w 0x36f656e81829a1f 0x1d643ad8e5d09c1 0xfac7054e2b8e26 0x380a02dc64d00b6) (w 0x146c032883516be 0x380e01c83c287d7 0x3922705c7ad18e5 0x7146bc4e4981ee))) (q (q (w 0x194c5888abc9d7f 0x385e2f48e169da3 0x3cd629484b509e1 0x6279fca4d11c9) (w 0xf0a7a8c10101da 0x3dc627089b301d6 0x36527bcc10110ad 0x351c5b44f7b9366)) (q (w 0x1d1467e8ae89a8f 0x3dc67b884e499fb 0x25a6a3c10f1a8d 0x3b44794f7d9412) (w 0x1a4c3054f7f8202 0x1f6c41884949f03 0x1a0c33d882e9f07 0x3e1e234882a9f0b)))))))))) (q (q (q (q (q (q (w 0x3e2657d8b9b1ab2 0x32ca7c5c54d1f09 0x2bec5cd84690a52 0x3e36349860e9967) (w 0x290e2838a430a8d 0x3dea7c7c2df16d1 0x34327c8c7170bde 0x155c3424f938b16)) (q (w 0x3e5e1748d989f2b 0x271a7cccef9126d 0x2d7c4f54f9b953a 0xd54174805d153a) (w 0x2a744924f9d86c6 0x3e6e1b18f9b1f3a 0x1747ae8b5f1279 0xba41b1835d06aa))) (q (q (w 0x24d419c88fa9f3b 0x3e767cd835d1f3a 0x3e7411a833911d5 0x27827cdc3631f36) (w 0x247c45f805d176a 0x3e6c4e0893b13ea 0x2aaa7cdc36306ba 0xbc41f54f9d80ca)) (q (w 0x1e43b688b887d7 0x3e6c7cfc777073a 0x2ed65da8a049f37 0x2d7c5024fa180ba) (w 0xd8c1aa82e900ba 0xbf2502c35d1282 0xd447874cef99de 0x3e961a188e49f47)))) (q (q (q (w 0x3e8a561c7ad1585 0x22c27cdcf9b06ba 0x16527d1c00f000e 0x22bc42e8fa79f36) (w 0x24a7d4c8c5116a 0x227c47389eb01e2 0x3e7c02e89f5176a 0x6e202ecfa905fe)) (q (w 0x3124049c2bf0ffa 0xe8c1d28299014a 0x1ce454e87fd8f02 0x1d146788780976b) (w 0xe8c5da889d1282 0x3e7c2d9805d1e32 0x22447d3405d9f36 0x1744f289a912ea))) (q (q (w 0x2d2c13d8e0880bb 0x2ed46b488b2976b 0x1aac15c80671182 0x229c3a287810746) (w 0xe7419e834f1156 0x22fc46187ad0eee 0x19e02e8f9b1f3e 0x33c602e835111c9)) (q (w 0x1e143558c0b0dd5 0x2b042ec85610b06 0xe8c1d282b9035a 0x2b0624f851b0f5a) (w 0x3bba605c105033d 0x33ac46a4b499692 0x2d244718409022a 0x1ddc1ce83510fda))))) (q (q (q (q (w 0x3e6c7cf8cf10ebe 0x329a02ec06700ba 0x24542ca40678a9e 0x369c492890f10d2) (w 0x24a02ecf9b00ba 0x2943c08c490532 0x4562b08a3e8127 0x3c641d28f631e15)) (q (w 0x3e7c2d987ed9b12 0x1fe25a4c05d1f36 0x24c7b186f5170a 0x3c641d183a5014a) (w 0x3e7c2d98b491b12 0x270202ec05d1f36 0x2d264e38093953a 0x37d25c2c6531f39))) (q (q (w 0x2d22653c27504ee 0x3e7c2d987fd00ba 0x1744e387391f36 0x17602e88db06a2) (w 0x16525a4c3e31f19 0x22bc42e88c51eee 0x1d747cf4595916a 0x16562ca88c300ba)) (q (w 0x33ae3a785611c15 0x33c61b18fa113e9 0x33c46b4c33b1195 0x33c61b185951f3e) (w 0x16546788a051215 0x27aa502c36306ba 0x2d7c4e989990ffe 0x2504178883507d6)))) (q (q (q (w 0xd8c5028355124a 0x3e7c2ca89f506ba 0x94c08d8a3487d7 0x2ad40258b111516) (w 0x16c0328a6b1d7e 0x20b202dc64f0a36 0x1fe43fd87ff90ea 0xaf415d8c490372)) (q (w 0x155c1d183a51ab2 0x16cc39c8b9b0a9e 0xfac39c8c471f3e 0xae410a82548373) (w 0x193c03283eb0746 0x1fee2ca89f500ba 0x3cdc70080e5190d 0x1c9c10a82eb05fa))) (q (q (w 0x27d42ca805d0ff6 0x3c2a3fdc1b9113e 0x1d143c183a5031a 0x26d444e87fb1282) (w 0xfac7cf85b30372 0x16cc39c87fc8373 0x1fee0dc83eb1f3e 0x3c22502c33f11cd)) (q (w 0x25043a287811892 0xe8c1d280a5140a 0x1fec4da889d120e 0x3e920dcc3eb0372) (w 0x2b0c46543eb80b6 0xfac49f47fb9246 0xd741b187fb00b6 0x3ccc6d7801887d7)))))) (q (q (q (w 0x23943288065156a 0x1fb415c87fb00b6 0x16cc28d83eb0746 0x6e42ca805d1f3e) (w 0x37ec327868c80b7 0x28543a88c730ade 0x342a346c7ad0d22 0x1c543a6849b16be)) (q (w 0x193c5c7857b07e6 0x285434688cd1bf6 0x15ee38f86910f5a 0x15ec4728343127d) (w 0x248c34682348af7 0xd541ae83630af6 0x1aac5f9457b8eee 0x15cc70587370f02))) (w 0x1a443d6868d1eb2 0xae402e8f9f0b66 0x3fdc3a30576 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,19948899503771746941583364),(6,128657491853445),(10,128657491853459),(11,128657491853475),(12,131952268165252),(33,57181517660167),(40,1188963496839159812),(41,1188989885118226436),(42,7969714102104837202053),(45,64080484602696863781855256),(46,1026937271796375576),(48,7969898749689559416977),(51,68725584339012),(60,139653010686105),(63,139100771762230),(66,14942214005766452543494),(73,8412670130559935741997),(74,20771155021009460529056559064525676550),(75,95668115996806),(88,66497450946868960168149137),(101,20272937941219549022912573538493153303),(105,117658147291287),(133,32439284260889),(138,42540427911504256740660273025220419760),(139,60480052568134),(140,17614238560734473457059873699915997190),(142,16980377696),(150,819742003801809042),(151,963857191877664914),(152,963870386419851410),(166,109961968525449),(175,9224362949183414198299),(179,8302034752697527656605),(180,8707894651364685938852),(181,8080516166485946712196),(185,119859250946199),(195,549474892626935839),(199,139648245604478),(207,127005875388566),(220,9298113846095309709336),(221,237708063957665923211175526406),(223,633902376256382602410282164358),(225,869290396399902854),(231,132506655170733),(250,75566940622992358264578211),(251,128654404575399),(257,33249297426094276479590409),(268,1085495068914892973),(273,1324087980348203042),(274,1324114368627269666),(275,1324114369164197927),(282,837769594772398143),(284,1035927981531652258),(312,128655344099495),(321,737829794609565677363315097612),(324,1135038513643356337),(334,4058752127208773902383),(341,53330676531231),(343,131403183644834),(353,1085464828586475654),(356,1085473624947933318),(360,77380661380305079072645321),(380,549494685379813411),(395,104465886920854),(399,74356059173768195860537478),(436,486447590608248900),(440,1139496476154978326),(441,2555776748051376657561661292544006),(450,1031445275377049801),(458,1144019871287689398),(459,222849155601905810708910620676),(476,89070240825411),(481,887298196832829572),(482,109412279795844),(483,950348591616016516),(484,1022406185653944452),(493,11953868503918762827780),(494,11953940561512800755716),(495,11953940565911115702281),(498,8523368657784583823493),(501,626466879183515497434771365951),(504,1026937276964864197),(505,954875284611965060),(506,1026932878649892996),(507,1026937276696404100),(508,1026937276964839556),(511,179227241021511),(512,179227241136199),(514,14362935495),(515,15436677319),(516,15436792007),(528,119311374540937),(529,128108541304969),(547,14942340130748496445506),(548,139104396026082),(549,923326993851793540),(552,83019436843078),(553,68727664795739),(554,986377388634980484),(555,1058434982672908420),(557,128657491853447),(567,9445818464106941358256),(570,125357748953229),(574,9445746397715198877729),(579,972894630923616409),(580,9113493306615820222627),(581,572010484829167638),(582,463922444504809545),(584,18445188629502782599727253331441336326),(586,1513262256791060496),(595,1080987069898653896),(596,1008921229187940496),(597,1080987069898653840),(605,14942268070955837972498),(613,3837377677628765667349),(625,990910679573102740),(629,972894630655066260),(639,999917878962077846),(641,1108004270019068039),(642,5192928275965058066074050271355014),(668,9076793500193768792262),(701,626466879183565062869195694143),(703,117112149540998),(711,572010485164548127),(714,7822104104220903350296),(715,2515256504055474295104290190131206),(716,12913288357932669026334),(717,12913288357382577635358),(722,463922444504834121),(726,1008928926708973726),(727,1144037465621479582),(728,1144036915530088606),(752,250093812170447533423001124868),(753,3984965149813551734804),(761,1053968771944571042),(767,468429892825489444),(772,604185167217784900915444359316),(775,1062977070777794724),(778,67626139820100),(786,8302003207706443456660),(787,1139539913710534820),(791,1071984270166769830),(793,990909029164671124),(794,9076870067985174937766),(814,549500184615862322),(819,1067479570826682530),(821,8744815141316914987162),(823,77380661375799828164305070),(834,269902968788186869195566759980),(838,76473450452716847258730683),(839,633902377437122862257838407832),(845,1085497816955330684),(846,1148557008570163405),(847,9445872504003733758125),(848,89070979162136),(849,1135039063399366828),(852,69827377766485),(856,1648378493627318318),(857,1648386740300103726),(866,1144046262788374758),(867,1080995317913796782),(868,7969961814379738636420),(869,1144045712696983726),(942,139104396026081),(950,123153825833025),(953,132506520658086),(956,1099004215106412677),(965,77682892722613246647263385),(973,1153061708313116862),(974,7674638256168789745804),(984,141304224292960),(991,14352044320389790793794),(992,14499438098204019703812),(993,68725986992187),(994,14647012050793696116740),(995,14794586003383372529668),(996,14794766178158820032578),(997,14610172612439680614406),(998,139104396042469),(999,15089787958356128956422),(1002,3252489),(1003,193141617416327572405648146436),(1004,3219725),(1005,14351918195407746891782),(1006,14462598659850004201478),(1007,3187055),(1008,14794640053176776130566),(1009,3219733),(1010,14832083052),(1011,9777152703221035737092),(1012,3252501),(1014,38386936840394692861730840),(1015,138549539258492),(1016,3219739),(1017,9076766462650871070867),(1018,2150158261098418866108090116431890),(1019,3350811),(1020,237708063293524588112805756934),(1021,5132046380903255879748876998385688),(1022,38387896210699763944095768),(1023,14499618272979467206663),(1025,3252519),(1027,3350823),(1028,3219755),(1029,837758600931737658),(1031,20771155021009460529056559064525438982),(1032,33551602663466231138893870),(1033,11252991316006586122306),(1036,89070240825423),(1038,3219805),(1039,3252549),(1040,16980295766),(1041,3252551),(1042,69827377856604),(1043,9408924972110761877670),(1044,14610298737421724516418),(1045,262472305979671137239970709570),(1046,14499618272979467206722),(1047,15053020595190753755202),(1050,968378386040152217),(1051,38387933104198907553398804),(1052,900808995714924616),(1055,33249297426088228964196377),(1058,774708206148550700),(1060,8449410519962276364451),(1061,1144003375592931454),(1064,1026909785281298532),(1067,89070912028804),(1068,1035916984536039526),(1069,963859390498111574),(1073,954852191243370580),(1075,864780198695960640),(1084,9408979023553500029150),(1087,1107988324952621206),(1089,1139532766214004890),(1091,819744202422255670),(1095,824255500577439880),(1112,729666712316706840),(1115,118761551487129),(1129,1134996176338190460),(1132,128657491853468),(1145,1008895386771816544),(1148,999917878961954963),(1160,631422266376500905837547692166),(1163,139103926198485),(1174,1053966022695403578),(1177,35738087776304),(1187,604181237950387018668943917188),(1190,128657693253756),(1200,1053962173800874068),(1201,53332622811168),(1202,9261238419632245866620),(1203,7674638256168252833925),(1205,9003078578194030895252),(1207,8449599696438547857609),(1209,1148520721598988442),(1211,619044377030187124733630783666),(1213,499958389288804420),(1215,4990047236500343923828955613192247),(1217,7859155249146639884435),(1219,12949965645805820968966),(1221,8449599696438547783828),(1231,4990047236500344099492433643511876),(1233,1099010815733571757),(1235,609140252326830783960810979474),(1237,134152700854420),(1239,5192923331760982463072209833967816),(1241,9003002018649834406021),(1243,9076838541684915880082),(1245,973058653721318497155226894402),(1274,1135039056016220225),(1275,423386197889835030),(1276,436896996973273119),(1277,391858252256043033),(1278,1085494516071661704),(1279,109962236936264),(1280,1013405584475791494),(1281,23575861470594266571079686),(1283,8389492795),(1284,9445818464106941522065),(1285,11878801470),(1286,77077913394053208400593041),(1287,15905824890),(1288,2150158270771006118228631549427716),(1289,864796144299327633),(1290,9445872506202757030113),(1291,1764762774112797123438590556241924),(1292,1053968771944571045),(1293,1153054011597562001),(1294,77380144799411771899379857),(1295,134155787976852),(1296,53330676531225),(1297,1085495064686436497),(1298,15053110669932885622814),(1299,37783433161279211439538221),(1300,130306959974522),(1301,15906611325),(1302,4058752127205888016406),(1303,13422362682),(1304,23576710020813959689478148),(1305,9445818439365110784153),(1307,125357748199527),(1308,20771662128294900127937373534419025926),(1309,9003002018649833939091),(1310,9076798002144061595846),(1311,5192893615759615162255549444726960),(1312,572010485164728352),(1313,41543364890752995782598201984075350168),(1314,1108016365720871078),(1315,128106527227976),(1316,9076770979996407218326),(1317,69823350890544),(1318,9003024536647971258525),(1319,8560320693827207323812),(1320,1108003168359571608),(1321,2150158270771006118235229424582662),(1322,572024229194063927),(1323,1004422574141300882),(1324,9445818464106941382849),(1325,125907571622041),(1326,16442687572),(1327,959377231817392264),(1328,9445818464107210014913),(1329,7859114700806403817619),(1330,954858789118541908),(1331,9003033546046450606276),(1332,56631627382820),(1334,125355399348268),(1335,527423212600541440821798543496),(1336,959364587500781715),(1337,9408839395470833500310),(1338,47834460618772),(1339,574473094970082794893887996036),(1340,9003002020299303198868),(1341,106114751643782),(1342,1044941228704391304),(1343,106115154436246),(1344,9076622340864248823952),(1345,105015240040582),(1346,104465886896278),(1347,9076838541684244783250),(1348,9003056068993060487301),(1349,574469467638996418572978274436),(1350,824255499839234184),(1351,135252212474006),(1352,125909249728713),(1353,8560320698775009566884),(1354,68725986992148),(1355,8389361723),(1356,9002984002600916123795),(1357,68727664844845),(1358,69827377799213),(1359,8523368657784919367830),(1360,77077913344507014825640081),(1361,9445881522748867313884),(1362,1040457420286083208),(1363,633901773896676366566060236932),(1364,1148518522240098454),(1365,132506721820808),(1366,9445872513900344090717),(1367,65289410634020263767900294),(1368,968374537145335961),(1369,9003074085041173471428),(1370,1044961019913592968),(1371,1085495065290522760),(1372,74355948493304302486552710),(1373,8486470664936548933734),(1374,127555161317512),(1375,1148524020670529670),(1376,5132046384832301804112244608843820),(1378,1130524467246309524),(1379,140200283398294),(1380,572024229395619902),(1381,134151425695891),(1382,563003285440069652),(1383,77380661308241986201305238),(1384,9445881521098324631742),(1385,9408979025751650787518),(1386,1148522920890466438),(1387,1148524020133937302),(1388,128107333361748),(1389,549474892626976794),(1390,117659959255191),(1391,129757943210147),(1392,968378385771675798),(1393,8707908163813708046537),(1394,9002970490152766570589),(1395,8389361715),(1396,69822948237334),(1397,9445881516150992011439),(1398,1157564206682996820),(1399,69825297104947),(1400,571991241496346666),(1401,468414498119122961),(1402,51682885672982),(1403,139653010940059),(1404,499958389490360388),(1405,8523849836),(1406,1148547113166889158),(1407,59380540940324),(1408,1076457628526428294),(1409,5192928283521619269470572959350918),(1410,9445818463005819084976),(1411,77077913371531360161218726),(1412,77078097884011944036024503),(1413,8560248627436069265541),(1414,12886433856),(1415,9003096604688644874436),(1416,132503030710406),(1417,9003002020299303198916),(1418,10805059646),(1419,69822587350213885338714246),(1420,9076883580983483097286),(1421,9408979020804519690448),(1422,1044961022799683717),(1423,1040457422299799716),(1424,1139531116543770772),(1425,73752924596188818204934349),(1426,47152018080079915230937104),(1427,1153061708111863998),(1428,2555776747748960717202868393869318),(1429,1153027620230865041),(1430,563009334029361188),(1431,3691397127),(1432,7010587002409554411578),(1433,1040457422434017446),(1434,118779397026608461018873860),(1435,604184865318429938479321612420),(1436,4612172464368527310884),(1437,73753035317191153861034117),(1438,135252682399907),(1439,6494001601654664929431),(1440,1148522920622030982),(1441,9003074084491283415204),(1442,454911396825079828),(1443,3579096243393221804052),(1444,8892375604549394178212),(1445,486445391383535689),(1446,50583374045252),(1447,779214005940240520),(1448,17047724158),(1449,16980598910),(1450,118209782268051),(1451,139653614968958),(1452,9003096605238333579428),(1453,141304224292990),(1454,50583374045204),(1455,127006345191602),(1456,1053944579265757355),(1457,35738087776294),(1458,73752739876516811135549536),(1459,76775201828336747751743524),(1460,391847256133091353),(1461,633898146676459607517467213856),(1462,563003285440184340),(1463,454910297112125460),(1464,1130507972357013670),(1465,7010587004608040829065),(1466,35738087776288),(1467,68726255214637),(1468,1144000625471627365),(1469,9445881521099733712991),(1470,9003002018100078518420),(1471,9335083949869401145408),(1472,9408924972660920434886),(1473,1044945626281066649),(1474,132504641446041),(1475,69827377741886),(1476,53332421566534),(1477,1044945626281066641),(1478,132504641388689),(1480,1148548761762881719),(1481,1144045712361414830),(1482,4990007617582793082266799927664660),(1483,837765198806908986),(1484,1148550411634647238),(1485,8523849820),(1486,77380144848956865426071728),(1487,9003096601389707141321),(1488,1080989263283986477),(1489,47834460635158),(1490,68725651447876),(1491,869299743725060230),(1492,131957100593356),(1493,463918595878494230),(1494,463918596079820822),(1495,7969961814378463568008),(1496,5172611207969905655086658834776198),(1497,15369388180),(1498,3800484189480675581997),(1499,8560284664479895593158),(1500,83019436843090),(1501,1085495068914647213),(1502,6752228991040648011912),(1503,60480119693379),(1504,9076798002144061104275),(1505,74357461315493724436447433),(1506,7674750854956036792460),(1507,77380661380308376802107568),(1508,77077913394053208803385520),(1509,2576128491667288936085706539925510),(1510,15638241436),(1511,9445818463007228428464),(1512,720660063086346385),(1513,8892375604548789969060),(1514,9445881518900375281854),(1515,972888031169290388),(1516,64986884071755370049175686),(1517,8191327264457341984921),(1518,14832083003),(1519,77380661402831323680719031),(1520,855784546460819582),(1521,9445881518899032973502),(1522,1153061704621629599),(1523,77076953924640905016508550),(1524,4482947375374627096552869110947985),(1525,3837377677628564643910),(1526,563017030879158357),(1527,9408965512754617630815),(1528,127552476028967),(1530,1112518865702125732),(1531,127554490237073),(1532,423386199433338905),(1533,8781695141208057897161),(1534,77380661308244735987212448),(1535,68725651447828),(1536,495453140528439334),(1537,9408924951217222058144),(1538,8032096675049588280127517135863814),(1539,1053962173263855674),(1540,1139548708125474840),(1541,127005875388439),(1542,1135005522187026556),(1543,463926291520135173),(1544,9445881518900173889758),(1545,1270067323734286354),(1546,1053962173263904832),(1547,50583239335955),(1548,1139541013557887076),(1549,463926291855884326),(1550,218259903807559),(1551,3763460089245669244944),(1552,16980279380),(1553,619044377583625480137834405908),(1554,16980426854),(1555,954852741670437013),(1556,572010484828979259),(1557,1053962173263822902),(1558,1008892082800304153),(1559,15905841277),(1560,74356833937019841417511061),(1561,1080995318115123374),(1562,572010484829003835),(1563,119688341966159519812812806),(1564,17614096571487847502423012084151386128),(1565,9076653868811559428119),(1566,122601385639958),(1567,53332421550100),(1568,572024229194113083),(1569,9445881518900173955262),(1570,8187830322),(1571,8523825231),(1572,69827175915551),(1573,959355791273533464),(1574,141304223744064),(1575,35738087579673),(1576,5704802324),(1577,46734747738132),(1578,6510207008),(1579,47833453600787),(1580,619044377583409274917980520580),(1581,2072620),(1582,141304359002208),(1583,2072640),(1584,2147688455),(1585,100063745957947),(1586,89070979162196),(1587,53330676416537),(1588,1107989974220161047),(1589,139104126992484),(1590,77380144799411771899715744),(1591,139104127590618),(1592,77380144799411771899748512),(1593,9445872513900143747292),(1594,9003074083391569952837),(1595,604183655912936430035876872329),(1596,1135035763589218428),(1597,140200686051478),(1598,138554907787364),(1599,35738288906265),(1600,123314971882583162079371284),(1601,4949504701725016120719537022992516),(1602,9003074083389556687011),(1604,119686534126683053747281926),(1605,9408938480160462266546),(1606,564532698138107373520033136656),(1607,12214222855),(1608,6174711875),(1609,12013568054),(1610,6510313551),(1611,123156175167584),(1612,1581100),(1613,15033172012),(1614,1966124),(1615,35737349333009),(1616,554629177676250378731163729936),(1617,72539460291987127899766800),(1618,628911625031406149845175746576),(1619,3800484182881995169835),(1620,572024230267805751),(1621,549471592951078938),(1622,8449581680387482091654),(1623,9445881518900375281886),(1624,3837386685926659637270),(1625,38388006958738543791849521),(1626,549493036313698323),(1627,5192923331761572853466408125366472),(1628,436899744678412305),(1629,549493036112338963),(1630,1085496718316462281),(1631,8523404677778193956936),(1632,68727664812117),(1633,633898146676459638310772990149),(1634,1062977070777917636),(1635,8389353557),(1636,166075907614470545595699802427335911915538),(1637,1085495068914458787),(1638,3984965149814021595204),(1639,572024229194113079),(1640,572025878461554743),(1641,12953534522),(1642,70126147119328882098208916),(1643,9408924974309784903863),(1644,77078097811945552831226054),(1645,14499438109751106387972),(1646,2150175607069896720337866078683142),(1647,53332622581777),(1648,262469585527588075253608267780),(1649,135252212498582),(1650,4685968438514153873433),(1651,9076667379610173989008),(1652,4949472510447811757483962417119432),(1653,1139543212245655771),(1654,819743653069250706),(1655,73751042703972546491727940),(1657,53330676473887),(1658,1135009372893569078),(1659,631420150498008126055739801686),(1660,1139543212245663908),(1661,9003002018649834152084),(1662,4381532852081638356040501611159607),(1663,8523427186984063516806),(1664,905319193217540233),(1665,102265655541818),(1666,8707908163813372436644),(1667,4058752127208774099017),(1668,4949492321115697447297210518143141),(1669,633902075796053851399440351440),(1670,423386197889835033),(1671,8855396511171925418130),(1672,75566940623006105717063858),(1673,4058752127208035762198),(1674,2576170576490284032236265043787782),(1675,9003002018649968648388),(1676,170157302175528129783450955514526300479494),(1677,51682885673030),(1678,1026942225304035460),(1679,972894630655066265),(1680,1967628966458137380985054450286598),(1681,4612172464368527310916),(1682,19948530510336330769154052),(1683,752161617890566214),(1684,574473698731881199075310239877),(1685,8560190061397178253461),(1686,9003002017000365129797),(1687,21103644591356310488466182758950109190),(1688,563009334029361220),(1689,1107986125593821207),(1690,2150185509078721673959301611405318),(1691,17614238560734473457059873699916021766),(1692,119688268377361402070417474),(1693,74357571995958167096451285),(1694,8389402715),(1695,9113790569483148492948),(1696,17614096561584326929975633642000613382),(1697,118780098020886115820675078),(1698,3800421139085892444185),(1699,391851654649405465),(1700,563003286044188704),(1701,12013568058),(1702,9076798001593970114583),(1703,3800421132487614578713),(1704,1085497817693896828),(1705,14462814860124271362078),(1706,247725469846380563),(1707,134155653644436),(1708,8389484589),(1709,8560226109437932765329),(1710,9445818464105330712752),(1711,436884899660742664),(1712,53332622319625),(1713,9445881521099398504607),(1714,9408965510005838848215),(1715,88512363937812),(1716,12550848566),(1717,9076883580983483097254),(1718,968374536876777616),(1719,999917328065290387),(1720,468430992672432175),(1721,10883930309550351187974),(1722,9408974522701309378684),(1723,972864940955304072),(1724,7969817686545936883848),(1725,9445881521098727104687),(1726,968391031162069145),(1727,7859218299540953260168),(1728,9261364524271848161428),(1729,8389484645),(1730,9445881521098324631615),(1731,1148547113099509926),(1732,4161200135),(1733,1026937276964839561),(1734,972865490711134341),(1735,9445881518899301408958),(1736,8892235962721624113286),(1737,1044945626281050265),(1738,66498890031626627358703748),(1739,1144045712898310318),(1740,968378385771675801),(1741,77380661420849022000152751),(1742,9408965512754818982063),(1743,15570698375),(1744,77078097884011944036024486),(1745,163424407381511107640194809860),(1746,1067478470241067140),(1747,16980033590),(1748,69823350890528),(1749,77380144830929271703249072),(1750,1044961019443609733),(1751,125907571703941),(1752,572024229798092847),(1753,1031438677367636101),(1754,9003002016999425630355),(1755,9003033546046249140372),(1756,1270061829732941851),(1757,75566940623008305008754866),(1758,544758301532252208708914937996),(1759,134152365178917),(1760,140200014921903),(1761,72544109330914749225156772),(1762,134151425728659),(1763,135252212596871),(1764,604183655912936430039030988932),(1765,116009550889094),(1766,16979787800),(1767,75566165760667020611002522),(1768,9445881518900173562039),(1769,69827377872990),(1770,954875284611965077),(1771,69825297129531),(1772,1107986125593821343),(1773,8523418177036029673606),(1774,140204578537530),(1775,463926292795432998),(1776,436899746289295377),(1777,9445872506202085826686),(1778,1108016365787996323),(1779,1044941227429077125),(1780,999917878962077875),(1781,8560190061397178253444),(1782,972865490711117969),(1783,1107991623756079270),(1784,127008962560183),(1785,1112518865903722660),(1787,81915763957782),(1788,8389492819),(1790,534854781217937638013594124424),(1791,134152365179013),(1792,134152365219973),(1793,887299847174111366),(1794,74659729681894429093560452),(1795,16107659388),(1796,463926292661215268),(1797,9335178533710396661980),(1798,1112518866104737967),(1799,1013428673951506568),(1800,68726725288013),(1801,68726255525965),(1802,144128933380644872),(1803,9003096604688644874404),(1804,14832083066),(1805,13540261456164526620678),(1806,69827176415279),(1807,486444290798067732),(1808,77380661380310577234706608),(1809,74357424408490929508909206),(1810,1139532215987470420),(1811,8449599694786998206597),(1812,9408947495604309090479),(1813,75869098223371226418159803),(1814,69822948237350),(1815,572025878663061566),(1816,1765480330611736622),(1817,54429986775078),(1818,12752183431),(1819,486444290798067748),(1820,9076622340864584392851),(1821,633893310382813303043425280134),(1822,9408924976504311513222),(1823,9408979025752724644060),(1824,563005485268770889),(1825,123616244075262640916799494),(1826,9408938480159858057399),(1827,1053962173263970376),(1828,8117540287063193231493),(1829,9408924972110828871878),(1830,77380661380311127124738249),(1831,42540184510209612195661434540143157406),(1832,141304358772860),(1833,9408924974859943682249),(1834,9408965510005369086167),(1835,75566940623002805772632227),(1836,1053968771273293926),(1837,8634058123378244501636),(1838,1053968221517553861),(1839,1139539363417989216),(1840,1053962173935091798),(1841,77379554490086765215948960),(1842,9224371956933029716122),(1843,8855491117553848434820),(1844,75566940623001156840734867),(1845,855784545118765200),(1846,9408947495607128015038),(1847,127008962437299),(1848,1148520721598955670),(1849,3837341646082565283910),(1850,131956697792617),(1851,9224412494277075681463),(1852,77078097856988695796269234),(1853,1044962119425351856),(1854,77380661420837475383206071),(1855,1153061708313092311),(1856,1148550411634393254),(1857,9445881518898898723006),(1858,7969853718641088053381),(1859,5192928283521803664847668568522886),(1860,9408979020804251230422),(1861,5172633493308538213648956292317342),(1862,9408879909723054481552),(1863,35737148063761),(1864,1153061708312854623),(1865,1153061699789250623),(1866,1148518522240049296),(1867,9408970009756571443397),(1868,140204578537635),(1869,77380144857966264442298513),(1870,9445818464107210014865),(1871,77078097838972648086167718),(1872,8892371075657844719750),(1873,76170960725379559961370748),(1874,1053967671761666148),(1875,783714856385847430),(1876,65289927142855976902885510),(1877,12818325536),(1878,1040423333747884166),(1879,869278850789572753),(1880,941309501624582152),(1881,70126220802705889611022470),(1882,75566940483363176556175494),(1883,8523265057399088816262),(1884,1148518522240098457),(1885,77380661380308376332140689),(1886,73753035317191151377883269),(1888,604183655912936430039031128212),(1889,7969952822025300361364),(1890,105564190425152),(1891,729669461565677652),(1892,7895936133009253769302),(1893,9297888682611179692156),(1894,74356870898046587466571838),(1895,314473646127153998485709750338),(1896,8892235956673907327110),(1897,1134992876527951957),(1898,900805694293991495),(1899,16107479186),(1900,131952268255381),(1901,74357830061199821733396616),(1902,117658818330710),(1903,83566776385560),(1904,14361993223),(1905,138549337956476),(1906,16912965756),(1907,69825498456095),(1908,571991241227903023),(1909,864780199165861952),(1910,77380144830940816776495277),(1912,88515048620080),(1913,117656267792451),(1914,11074158636),(1915,8707908163812029923461),(1916,14362828886),(1917,116559306702932),(1918,783712657094131845),(1919,83019436843093),(1920,707149264204234897),(1921,118477608307068424572575750),(1922,139102448681018),(1923,8486466154188283559958),(1925,237708063994631475549702389766),(1926,85770430562366),(1927,16979820602),(1928,134705207607392),(1929,1008892082800541721),(1930,1098976176620380293),(1931,123156376469600),(1932,8523472958),(1933,74356907723996135383285908),(1934,7969961814379671527572),(1935,72846230213461798211363014),(1936,8321974316),(1937,423386199232077855),(1938,15033172026),(1939,1044935730676400291),(1940,1085486270942593169),(1941,60453153741537363517571137),(1942,6752080344761529720905),(1943,6752080344761731047497),(1944,564561110957194481574668410967),(1946,51133398310982),(1948,7822320263809481760790),(1949,90720582205586),(1950,972861642219094151),(1951,9003092095590385492178),(1952,20771013044145257318815120054573842438),(1953,972878135094829192),(1954,123155571187808),(1955,792724804889419921),(1956,7748456757111532191891),(1957,70126184003807081483763848),(1958,237713202408993703785947922438),(1959,8892235967669426438278),(1960,131955690848405),(1961,59380608049219),(1962,1324114368627302439),(1963,88860733674071217379139630),(1965,9335106467319728668828),(1966,1531948),(1967,172881056492390895521514969161321442123782),(1968,797232252404760710),(1969,571991241227771935),(1970,5071211541165355067697819817230470),(1971,1035951623917723847),(1972,16980066362),(1973,1139512968829476927),(1974,102266796236867),(1975,9297983254902872915992),(1976,604181238061297200778131513478),(1977,12550602776),(1978,10201022488),(1980,959355791541969042),(1981,73752592536779443454361734),(1982,633898146676441620062160535686),(1983,1008923425392205920),(1984,73753367372096930460573892),(1985,237708971168674583382570696710),(1986,123315045777652445849600045),(1987,269902968640626434002379194434),(1988,314474552452529779289507774509),(1989,1010196855010560369844457848877),(1990,8892375604549394137252),(1991,391847256401567769),(1992,73752998414692509659340934),(1993,4685909891718998056985),(1994,20771398479259623451688947986171707436),(1995,118210252169369),(1996,14362001466),(1999,1008922873286893592),(2001,89070643503128)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2480436,get4 s2480436 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2480436 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3644e882f10c49 0x1d1441b8af5127e 0x3d3478587830312 0x1fec4be88991246) (w 0xe943f68f190576 0x16cc02d857b0746 0x6e42ca805d1f3e 0x24141a0893e80b7)) (q (w 0x1ff456087450683 0x1747cf85b307d6 0xfae02d81b90b2a 0x1a34327869f11d9) (w 0x1ff43a283410f5a 0x16cc02d83eb0af6 0x16e0dc805d1f3e 0x29a20dccd090c19))) (q (q (w 0x8a40fd434183fa 0x20dc2cb878287d7 0x2bc22bdcf1918a2 0x350c7b482e504ae) (w 0x110c2ad8c9084af 0x20742bd82570876 0xaec78c875f1e06 0x2940d785b318b6)) (q (w 0x3dac1d1876d074a 0xd444304257867a 0x1ce44da425784ae 0xcec592443b988e) (w 0x35641d582bd0887 0x156c0d984428ab7 0x2e6c6ac854f0aae 0x3b947ae836506ce)))) (q (q (q (w 0x1964221455b84ae 0x1e042a785570532 0x29439c8b9b15f6 0x156c1d281af0746) (w 0x23b2221c2571dca 0x110c1ae88cd069a 0x35647a08f5e8ab7 0x153c2ab855b06ce)) (q (w 0x21b449589411736 0x110c12b843b06ba 0xafc43a88128ab7 0x355c30642bf9406) (w 0x3234393864f042a 0x30e406c82bf153a 0x155c33a82990cb2 0x2e6c57d87810a9e))) (q (q (w 0x95c21d89f50e72 0xe940d783a3014a 0x304c19342bf8ab6 0x3743e287f105ca) (w 0x15ec6448f0301b6 0x1d143c087830532 0x16cc44e89411302 0x110c12b843b0eda)) (q (w 0xe940d783a3014a 0x237212bc2bf0ab6 0x237c47288e31caa 0x1e9c56842bf91d2) (w 0x155c1eb8ba48887 0x1cec23387c88ab7 0x1d9c3b58ba51922 0x7b4508457b998e))))) (q (q (q (q (w 0x2fe20f6ccc715ce 0x156c52946258b06 0xeaa346ccc71b06 0x15ec40b469f852e) (w 0x110c4b6476d86ea 0x3d046518bf90eae 0x155c6508599194a 0x1f3c42382570aa6)) (q (w 0x119c7a047ed857a 0x1fb45d28c910ed6 0xd846308cc71ab2 0x1ffc40a47ed86aa) (w 0x237a3fdc3751652 0x3e6447488e50886 0x246a221c3230676 0x1e9c6b287970e5e))) (q (q (w 0x1ffe2a984428ffb 0x1d5c409c33b11d1 0x65457a87fe902b 0xd542ab87fb0322) (w 0x20546ac8cc70646 0x1acc20882028fff 0x214c40f83dd044e 0x20a400e81ed100a)) (q (w 0x4f409c8c17088e 0x2e9403e81910776 0x19fc13d82770ff6 0x1d9c3b586f10d06) (w 0xc8c6638d590ffe 0x3d7412b82bd0fda 0x1daa03ec69f0756 0x155c2bd41ed8d06)))) (q (q (q (w 0x210442183bd105a 0x20b2101c5991746 0x16645d18841077a 0x95c1b08bf9021e) (w 0x104633881f6844f 0x1a2338c2af0f2d 0x86140827f0042 0x294a034c55703d9)) (q (w 0x2cda13fc96d1112 0x95c221469f8e4e 0x1fb603e81b506aa 0x166457a8105158d) (w 0x2344465882d1082 0x1a4113833b11d2 0x95c3f68cc71ab2 0x205403e81b5035e))) (q (q (w 0x295a03ecf5d04ae 0x1e9c4d842278a82 0x346c4d0875715a2 0x95c4dc84810906) (w 0x1fee0da8c548fdb 0x1f41aa87ed134a 0x1fb65888bc480fb 0x248a3ffc07d127d)) (q (w 0x1e9c3ff883786ae 0x2e5a3ffc35515a2 0x24bc63681c103a2 0x1adc49e892d1a8a) (w 0x1e643cd872b0d7a 0x23345fc85830f4e 0xd544858937127e 0x294a43ac7ff00fa)))))) (q (q (q (q (q (w 0x28166ac8f41193e 0x155c502834d11d5 0x1d9c63189151196 0xd641ad8357198e) (w 0x1ffc77088750e7e 0x2a439d8d408fff 0x319c6638767174a 0xd840da85530b7a)) (q (w 0x24ac485893906be 0x1ffc03e886d1262 0xd5c3e1891c8153 0x2a63ff80a910eb) (w 0x1e643cb85a71c79 0x26449f87ff8f4e 0x95c5f082ff1652 0x2a439782e906aa))) (q (q (w 0x28d603e893110da 0x24dc56887a7127d 0xd540c8819515ea 0x1fb44974a5780fa) (w 0x23341fe8071035a 0x346c49e8c070756 0x24dc2c186b90d6e 0x1e5c6c78089094a)) (q (w 0x1e9c3ff8ad10f32 0xba412b8be1127e 0x295c51a82970e5e 0x28d6054835500fa) (w 0x1db62a982570ed9 0xa5c3b681951a91 0x1db649c81b518ce 0xbfc03e8931146a)))) (q (q (q (w 0x194c2904a358152 0xf8c46a4a579542 0x1a342d2847b11c2 0x234446e88e311b2) (w 0x131c52b81d1015e 0x1e9c15c86ef0132 0x346c4d040af894a 0x1fb252bc48108f7)) (q (w 0x29ae0448e6100e2 0x29ac560cc6915e9 0x1294174825717c2 0x2b0446e4a6b835a) (w 0x6b4550852114d6 0x19d452b80af0756 0x3b843b387650a92 0x363c2c186b90d6e))) (q (q (w 0x1ffc56887990f2e 0x2f8426381330f4e 0x1cfc39782e904ae 0x25f47a08c9c815f) (w 0x155c63089b1198e 0xeac057873f0ece 0x1d947c28c9c94d7 0x22644be87cf198e)) (q (w 0x6cc057873f1362 0x281464d40af94d6 0x155c4d28971111a 0x1cfc66387670aa6) (w 0xd641ad80af14d7 0x2a61aa80a9146a 0x155c502834d1211 0x2284663876711d2))))) (q (q (q (q (w 0x250c39f89851372 0x250c1ac835b04ae 0x1f412b80a9015f 0x1c4c5678e228153) (w 0x287251ac5a30e12 0x2802561ca010ae2 0x2b3e3cd85d70d7a 0x350c0b082591955)) (q (w 0x126c2b88ace84b3 0x1ae40238a3495cf 0x1e9c2d1879b15ce 0x160c4378ae6971f) (w 0x23345c7893717f2 0x21be3d3890b1bba 0x1d546158b8f1195 0xb0c3754bc58ea6))) (q (q (w 0x19d42d3878d11d6 0x331c3b28ae7140a 0x21a422e849b1196 0x30ac48a886b121e) (w 0x21bc1ac835b06ae 0x1cdc03e83550f4e 0xb0e05487530eaa 0x1f41618837127d)) (q (w 0x37745c788cc8587 0x259c06c8d66906f 0x112c79d806f05fa 0x4143808715171e) (w 0x168c3cd86b9146a 0x2b3a437c4a50f4e 0x2c4443788d91c32 0x1d5439b8709167a)))) (q (q (q (w 0x1294094812b0ea6 0x1af435c8a351ada 0x21be3d385a30f36 0x28d638a825717c2) (w 0x169c3c68b111761 0x14843298a0c9763 0x17445f281db1602 0x1e9c3cd8acf0bae)) (q (w 0x23642908e3a941b 0x2ec4506849b093e 0x1d9c3b285490cea 0x131c1ce81331b82) (w 0x2f843a987550e6e 0x28363d3871504ae 0x28d60548355146a 0x1d540068e991ccd))) (q (q (w 0x281464e4acf8ea6 0xd6c567845d198e 0x22644be89b106b2 0x1f41618a35127e) (w 0x330449c42c38152 0x2a403e88750e6e 0x1f4498876c8153 0x2a616180a905fe)) (q (w 0x2a41ac835b14d5 0x95c03e80af0586 0x2a843f6852080fb 0x268413f407180e2) (w 0x2be2c18ac08153 0x1e7a13fc48314ad 0x15042d642c38d72 0x1d5c4a0476d8346))))))) (q (q (q (q (q (q (w 0xcf477248758e96 0x3da44a04a0580fa 0x2b42502c07d140a 0x274c1aa89dd1ca2) (w 0x2ed44f24a3580fa 0x9544cc8a030c9e 0x26402b8f4f0756 0x27ac4698b110fde)) (q (w 0x370409581291ada 0x22745708b5f167a 0xba439689b5113e 0x274c1aa8a5793de) (w 0x28d40da807d124a 0x28141ac835b06ae 0x15c24e80c0946b 0x35b40d68b1100de))) (q (q (w 0x295c095812911a6 0x227c5708b3d1b82 0x1be4f782e90e5a 0x4ae473857113b9) (w 0xd6c1ac835500dd 0x24943aa875318f2 0x274c51a807d06ae 0xbf2037ca0500fa)) (q (w 0x4a462c82131bee 0x1cb45708b3d020a 0x95c5f0872316a6 0x547b2449d85d2) (w 0xd5c24e8da6946b 0xd44616449d86aa 0x95c5a98ad3093a 0x20840378a0506aa)))) (q (q (q (w 0x18943cc406f80de 0xd5c19d8940893b 0x1f4502c9251043 0x1c252bc07d11ce) (w 0x363c35b8c790ae2 0x2240e884a50f2e 0x13b426387ff1ca2 0x1c64f7872f113e)) (q (w 0x29ae174835518d1 0x27ac560c3fd1331 0x1b5436c86b9086a 0xfec02687990f3e) (w 0x2bd45d1813d0b06 0x277428f81b514d6 0xd54263813300e2 0x27bc52b872f09da))) (q (q (w 0x1b6603e88e700fa 0x160c77f82e90635 0x227c7288ae7159f 0x1d5463c89ef0e5e) (w 0x1fc412c4ad38ea6 0x36c0508a530fba 0x2bd409c813d0b0a 0x27740da83ab14d6)) (q (w 0x26d444e835515a6 0x1cdc52b872f1302 0x117443a835b06b2 0x1d4c03e875518f2) (w 0x96603e88e70db2 0x294410a8ee305f9 0x7ac19546d985d2 0x16643a485350dfa))))) (q (q (q (q (w 0x165c6a1884705ca 0x1ba0f5c7dd0f9e 0x116c51a425984b2 0x14d61ab8f0e8657) (w 0x23922cbc3511196 0x14f438e48758f42 0x21d45678798946b 0x1cbc12b8b5306aa)) (q (w 0x28c22cbc59706a2 0x165c12c48758142 0xd5c492406f80de 0x165e2f9871c84b3) (w 0x247252bc6ab17dd 0x2662535c93906ae 0x1a5c46c4acf8862 0x1f41a889f295cf))) (q (q (w 0x95c474806f04ae 0x2d444f9406f80de 0x1a46638f4080fb 0x248a5a8c3a31603) (w 0x1adc67b4bb18f4e 0x28742b18ac317c3 0x15c46384bef9402 0x1e5435b832b17e7)) (q (w 0x356415d8ca29827 0x288260bccc700d2 0x39946034c4780de 0x233435b8bf3125a) (w 0x31a639685a30f2a 0xad40d08a13172d 0x1e9c6b28c6915a2 0x24e41d281ad127e)))) (q (q (q (w 0x1bc1ce8937188e 0x31c651089dc98d3 0x373a3fac2770fe9 0x2a0c3754c878986) (w 0x133a648cbf30936 0xc9c0b08db90a5e 0x3c0c3e787f11902 0x41c09a82950366)) (q (w 0xc1c08583a50746 0x1fc616f806f0612 0x2b446c78b8f1ae9 0x321c63c4b8f8e5a) (w 0xe4c50081a117e6 0x227c3ca82b50d6e 0x2e3e5c785a30e5a 0xa6c0f284410fe9))) (q (q (w 0xe8c6638765020e 0x42c19383250fe2 0x318c6c48309060e 0x41e39f806f05be) (w 0x12042cc8295130d 0x43c6a38bf9061a 0x1752085c4ed1dc2 0x282214dcc6d0a42)) (q (w 0x17ac63a47f58ca6 0x282639b8766930f 0x28742a485631826 0xe3c3978b411402) (w 0x31b6174872f1b8e 0x1c263ac2e91b8d 0x158c50e407195a6 0x41c41b4ad39826)))))) (q (q (q (q (q (w 0x3e625e2cad1178a 0x26844b6891b0fe2 0x321c6154c139112 0xe4c50081a117e6) (w 0x41c35b86bd10d6 0x168c1ce8c691aca 0x2c545f94c81978a 0x321e03781071bba)) (q (w 0x21ac6158a0f1921 0x1d543a9878f190e 0x168c5e28c810e6e 0x24fc08389228f1f) (w 0x1e3e3d3878e978b 0x311c48e81071271 0x2f143c78c129857 0x23aa3c7c33b1856))) (q (q (w 0x42c48789151602 0xe8c66381af0366 0x1e3c2768ee1074a 0x311c0378257069a) (w 0x23345a88f5c8f1f 0x235c1d28107035e 0x1e3c46588d110c2 0x1fc44a0478f80de)) (q (w 0x26d444e89251302 0x1e3e3c788e70676 0x1fc6349864d0dc9 0x168c63688370f31) (w 0x1cbc49c8f990f4e 0x2b4241bc33b188e 0x1e9c3978c7510de 0x1c7410a8a1890df)))) (q (q (q (w 0x169c09780d51b8a 0x1ff43cc831b0d6e 0x4cc4378a0d16be 0x1e9c174872f05fe) (w 0x2c4450786ea81ab 0x31b45a08793094a 0x31d43d380d50722 0x2e437640d58e5e)) (q (w 0xb5c10a864f04aa 0xbf456f8c9690df 0x19fc4eb82150c9e 0x311c39f87650cea) (w 0x20dc39f80d51936 0x9b206acc4705d2 0x184c0fd83f3089e 0x8ac56f85eb0ca2))) (q (q (w 0x85417e80fb1db2 0x37043b286751742 0x24fc39f82e9098e 0xd3419d80d5193a) (w 0x24c458088ec81ab 0x4d45d148379256 0xaec7a08c39077a 0x6bc6638ee11ab2)) (q (w 0x2836276827f0366 0x37141ec82151201 0x6c06e884514ea 0xb9c17283969433) (w 0x280c14983250652 0x28344788a511432 0x1cfc3b3855704fe 0x331c0d781b3106e))))) (q (q (q (q (w 0x13b477083a50746 0x1cbc037813301aa 0x2eea06ac34d0676 0xf6446a88e10ca6) (w 0x13441cb83cb07a6 0x36437d82e705ca 0xa4c17e83250652 0x233439f8a03041a)) (q (w 0x2c044728f5d1192 0xe8c66381af0366 0x234443088d7074a 0x356174806f01aa) (w 0x2fcc56985631ae9 0x28042d187a7143a 0x2f9c3978c71113e 0x27bc44f8dc113a6))) (q (q (w 0x8f41e58ace85cf 0xc742688b45047e 0x41409a83fb094a 0x1c457a8d1b1682) (w 0x6d415d89dd03d6 0xe941d18c4f0366 0x26d444f889d04ae 0x1b644f284af1302)) (q (w 0x13b45288ee305fa 0x25041a6890705ce 0x4cc03788e70676 0x1e3c17480d50e5e) (w 0x1c63c780d513de 0x6bc0d98b011405 0x35603783a50746 0x14a0f5c3890631)))) (q (q (q (w 0x1bc1d242e78132 0x35941c68be08653 0x1e9c3ab816715a2 0x16620b3c5a309da) (w 0x3e543b243979086 0x1bc42ef85e50ece 0x35c406a45e5998e 0x1e3e35b832a8db3)) (q (w 0x1e9c24f85a31cc5 0xb463d382d0906f 0xf442f18aad09a5 0xb7c46645e38c7e) (w 0x1bc5b48a0d867a 0xfec3474a1986a2 0x18e446a861d0a1e 0x2b3e3d185e30bbe))) (q (q (w 0x1a7634e8ceb11b1 0xe847048bb50009 0x350c2878f0311aa 0xfec110821f0d1e) (w 0x187430f80db01ba 0x23842ef8639159e 0x359465786ab0d3a 0x237415f872d0b46)) (q (w 0x2d4c03781331432 0x235c43088d10b66 0x1c43d183511196 0x1c41a888e504ae) (w 0x1dd450a8c22800b 0x452347cc6b11c2 0x2f9c28782d105ae 0x194c24f87a315d6)))))))) (q (q (q (q (q (q (q (w 0x3aec0318f4a822b 0x363c1c88b411622 0xf2c551869711b2 0x23745ae8a750a92) (w 0x194c63a8b1b022a 0x127c174872f0f46 0x28562b78f5a822b 0x1e8c2d182d1195e)) (q (w 0x178c08a88d49433 0x1e8c1a88b530d1e 0x456174872f04ae 0x2d2c33a8a150ee9) (w 0x168c657869d11c2 0x16cc5a988dd057e 0x2ab426642bf8f46 0x23840fe83d11c6e))) (q (q (w 0x12bc174875d05fa 0x1e8c1a88b53057e 0x21e215fc72f04ae 0x2364471859f0d72) (w 0x178e33a869715fe 0x1bbc20482470861 0x84c55385e31ca6 0xbf44708b1b03fa)) (q (w 0xba43d1875d0ca6 0x23543978a19093e 0x131c08a80d9057e 0x95c038835116a6) (w 0x1c41a8800511ca 0x306434489e2800b 0xd44038411598de 0x1603780051e26)))) (q (q (q (w 0x1c626185a91485 0xafe2838f670a01 0x178e3978b410ffd 0x28d2347c4a31609) (w 0x1cbc59e87990cce 0x2944333871c8d3b 0x1d7639785a90a7a 0x2e923d1cc4713b1)) (q (w 0x23541e883a508fa 0x25c5f784a511c2 0x101c2838047034a 0x1af42d187a709da) (w 0x11f458a883688fb 0x59c5618ad488fb 0x11f44738b8f113e 0x168c6b28ad10d7a))) (q (q (w 0xe8a0b3c39d0f4e 0x11f62ef86390db2 0x25c44d2888d13ae 0x1b6662387a300de) (w 0xca418681370829 0x24744eb863f07a2 0x39540b3441580de 0x1bfc38287230e4e)) (q (w 0x59e002870100de 0xfec65f821d0829 0x192435c8b810c5a 0x1c0c0b389dd0db2) (w 0x311c39384ed0dfe 0x2f0a0b3c0050e46 0x31a220ac7050dfe 0x248c4828107067e))))) (q (q (q (q (w 0xe8c60b870111ca 0x141d281b3035e 0x27bc0b384ed00de 0x41e0b380050e46) (w 0x28742a48a971259 0x32bc6b68329035a 0x359435e86ff0b46 0x1c043d38ad10712)) (q (w 0x168c72a82bf000a 0x1438287010dfe 0x1bc23e4167820e 0x100424a8412857f) (w 0x20a43df88231062 0x155c1d28d830366 0xf4431f8cc7174a 0x392a200cc4700de))) (q (q (w 0x27642008991197e 0x269444689d7057e 0x1c0c0b38c4712e2 0x59e002872709da) (w 0x10c4be89b1057d 0x265a23ec6390bbe 0x10544be89b10802 0x168c4f1847d13d2)) (q (w 0x140b3872709da 0x105462389da882b 0x3a8c2eb416782ce 0x129447381d11586) (w 0x35942f18caf0d7a 0x105644f87a70b46 0x1bfc20a8c4713b9 0x1c8c0b381070e02)))) (q (q (q (w 0x1c8c0b389ef000a 0x2b546cd4107800a 0x30ec30f4167812e 0x1aac37f870709e6) (w 0x1bfc3cc87970b06 0x2c0c4c744158e02 0x273c20082910f4e 0x273415f868d13a2)) (q (w 0x14380888b12da 0x1bc1d182b9020e 0x358c3248f7c8db3 0x248c49087a70d72) (w 0x243c34682bf0522 0x1b64085891f10d6 0x9fc77083a3198e 0xca40d781b30e4e))) (q (q (w 0x14380806f04ae 0x274a085c107188e 0x1c8c63e46d98e46 0x15246b3829a8f47) (w 0x4cc5fc858316ba 0x1ffe08787a7098e 0x3c0c56a82e70279 0xb7c11087d31282)) (q (w 0x2da41868b351a8a 0x26044da889d00de 0x1e52173c10f113e 0xb9c4f586b9187a) (w 0x43c24e87ff01ba 0x1c8c3d384af124a 0xb9e36c87010dfe 0xb9c24ec72313dd)))))) (q (q (q (q (q (w 0x42e08380050216 0x1a3418682950745 0x275c19481af0366 0x1c8c393810f13ba) (w 0x25c44d2888d123a 0x42c623806f1396 0x24da085c107000a 0x39341c48675140e)) (q (w 0x100425287fd131e 0x1c043d385e30d72 0x272c445810b05fe 0x222415f89cf188e) (w 0x41c002896d1342 0x1b6439389cd13a2 0x1e62173c107000a 0x1c0437f8707015e))) (q (q (w 0x1e9c00282e70216 0x127c43e85e2815f 0x35c431b86ed094a 0x160c3c980d50b4a) (w 0x2c042a485e50536 0x131c0998c5116ba 0xca40d781ad0e02 0xae40838ee104fe)) (q (w 0x1e9c03780050746 0x15242bd40d58216 0x160c2cc829b1086 0x2ba200ccc7098e) (w 0x100457a813501aa 0x6b40d7827f0f4e 0x4cc12b8107188e 0xb9c00287a30652)))) (q (q (q (w 0x35639389e0815f 0x224c2908aa10bc5 0x2bc06a8b991c96 0x4d41fd8b5d0a92) (w 0x1e9c2008af51a36 0x1c0c12b84c70266 0x6b4623810b0e02 0x1e8c13f8329035e)) (q (w 0x3c4408382e7000a 0x20a2057cc47000a 0x314c5a282bf183a 0x2bd468d8135077a) (w 0x3b846638d830802 0xca40d681af04fe 0x311c25782570266 0xa6c3c987f48803))) (q (q (w 0x26642f188e71402 0x1c042638133113e 0x10541c781070802 0x42c3d384af0bbe) (w 0x18e45ae8549168a 0xb9c0578723000a 0x78c53447f5800a 0x20b435983d70c3e)) (q (w 0xbe442a87470e92 0x43450b87cf0fba 0xbe62ef8639095e 0x32bc14d8ac31d45) (w 0xa6e44f8a010f4e 0x4d417c8d710741 0x178c04c829b187a 0x260444f894111ce))))) (q (q (q (q (w 0x1bc12b84c70266 0x9fc20087010dfe 0xe241c781071dc2 0x12bc31c85df082a) (w 0x37408580050f4e 0xb9c00287f50e46 0x1c8c4f540dd815e 0x1c1c6058c3c8537)) (q (w 0x1bfc38086b90f2a 0x100406e829b0f4e 0x42c08380050f4e 0x37605782e7095e) (w 0x276435c82330c69 0x223439189dd057e 0x2bc06e8971134a 0x41c00286ff0e06))) (q (q (w 0x278a057cc470216 0x166468d40dd8e4e 0x20b4411884107fe 0x314c5a28c511052) (w 0x80c57a410b895e 0x331c6c1810b026a 0x11f419481af04fe 0x37424e8c4704ae)) (q (w 0x1408382e7015e 0x25cc19d816e800b 0xca40d78b50815f 0x26144dc88a100de) (w 0xd344848257000a 0x1be002825711d2 0x1612b800500fa 0x37626185a90a01)))) (q (q (q (w 0x41e539841d0a0d 0x1412085c64f04a1 0x142466c413595d6 0x80e3a58e3e82df) (w 0x95e4e3867f1381 0x76a13fc209049d 0x8cc74041db817a 0xb9e72e8f80857f)) (q (w 0xbe65fb8f61049d 0x194c10883e717a5 0x14542b681348653 0x2ff209ac653093e) (w 0xbd43f943a18a12 0x10562b189608803 0x115223ec7150f3d 0x127638c82f5163a))) (q (q (w 0xeac15e880f1441 0xcec46d4505836a 0x1c23a3c0050bc7 0x258420387550ac6) (w 0x236c0d68bf3106e 0x168c4138caf074a 0xc1c4de821d0e5a 0x24d416f835716d2)) (q (w 0x246409989c50e8e 0x24642828005137e 0x23ec4b48885133a 0x39f23a3c005138e) (w 0x105450e47498eae 0x1d241a981d11586 0x1cbc2d18be7195e 0x25ca20ac2e91b82))))))) (q (q (q (q (q (q (w 0x2b1c0698cd704d6 0x1d945d982568e93 0x31943a489350e7e 0x4cc20a8a5111b6) (w 0x144e388fb073a 0x10561748dc10e5e 0xc642d48411015d 0xe243cc87970802)) (q (w 0x2be174872f0eae 0x1d2633a8a1b04ad 0x27123f9c7571b09 0x1d244e24415882a) (w 0x2bc49a873f0eca 0x31d46e08be70112 0x144e388fb05d2 0x1bba057c7470e5e))) (q (q (w 0x19c44b947498d26 0x28e2338c72f0eae 0x24d439f87f5989e 0xaf418d80d30ce2) (w 0x28846338355052e 0x25a4442899d0266 0x19c6397800511f6 0x29443388415137d)) (q (w 0x1cbc09982e918ea 0x144e380af0e8e 0x10563d389c4815f 0x22144ce8505137e) (w 0x19c600288fb12d2 0x17e220ac0050829 0x4f42ef8c1b081e 0x18f432789c104ae)))) (q (q (q (w 0x3d3c02b898d04aa 0x270c77d8863043a 0x100459e8319020a 0x1cbc1c48ac716be) (w 0x37045f382d70112 0x2b7c632405785d2 0x1c9c10a864f05fa 0x1d9446d867504ae)) (q (w 0x31d402b89350e7e 0x1cbc00289c705d2 0x3ca45984057836a 0x2ca469081851e72) (w 0x1a0c4dd418586aa 0x313c3b287670fba 0x102408281850e7e 0xd545af831b1386))) (q (q (w 0xeac15e82bb1442 0x37046ac89bd0a3e 0x1ef40da82e900ae 0x24643978415137e) (w 0x23ec4e380af0ce2 0x4cc4ce888512d2 0x15e3bb8005073a 0x101c2528ead104d)) (q (w 0xe8416885d10332 0x140c0b78caf1a76 0x168c25e8a730e5a 0x18a436340af8a12) (w 0x1e5438e838b0cda 0x1cb43ab82eb15a2 0x6640ed41858b46 0x12f453983a10ba2))))) (q (q (q (q (w 0x25a0edc5090b46 0x1e5450981a5056a 0x76c69d875315a2 0x5bc3948a4d030a) (w 0x12f4539872d0a06 0xe920b7c5090b46 0x23920c2c93f0fe6 0x76e0d683a10ada)) (q (w 0x76c0c28b751245 0xe5c2794185815e 0x237446b810f0fc2 0x1bcc39e8c8f03b7) (w 0x13ca12bc7650dea 0x43c39e84b508a6 0x1a0c168c8dd164a 0x35642d9877704ae))) (q (q (w 0x3a3c1d2835f06c2 0x2eac11242578676 0xc2c0708003096e 0x28c466d87e91006) (w 0xd8400e87cb0fba 0xaec1d28139027a 0x24c408783ab057a 0x95c49b892b10da)) (q (w 0x35a44854003800a 0x76a001c00304af 0xb4421e86831bf2 0xe8a0edc8611ab2) (w 0xe2e1af82d18576 0x1664279439783b6 0x13ca1d0c6f30e7a 0x1d947c284b50a52)))) (q (q (q (w 0x1f3c42183a10ece 0x100608783a18fc2 0x24dc495886d1262 0x1ddc1cb838b0676) (w 0x6bc0d982570b66 0xd5c51340038006 0x248212bc73f05be 0x20ac5cc8f3507fa)) (q (w 0x1d9433f8683123e 0x10144898d590ece 0x245448d88cb026a 0x1cfc12b886b121e) (w 0xe2d980050006 0x2841af83611405 0x4d609e83ab074a 0xe5e16f835716d1))) (q (q (w 0x23f4464833b11da 0x2742001c00311d6 0x22644be89b10802 0xeac1d282bd06c2) (w 0x76a200c9230716 0x95c49f838b0676 0x6cc0d785b30eee 0x16cc3bb84011246)) (q (w 0x614001890503b7 0xefc27a400380ae 0x120c27b4185877a 0x5ba1d0c3a10902) (w 0x12dc3e240af815e 0x27ac1fe821f09ea 0xc2c202821d160e 0x1f7443a8cdb0816)))))) (q (q (q (q (q (w 0x741aa83610f96 0xe944f782bd0576 0x26d41d5813d0272 0x274c087889d1302) (w 0x1454560822482df 0x160c64485d51006 0xc344fb82bb05c2 0x20841d18d4716d2)) (q (w 0x5bc0d688e70ada 0x274c087889d136a 0x15c1ce8133015e 0xe0018925120e) (w 0x24e449589310a09 0x5be4bb8f8c815f 0x4c0fc82270661 0x17cc10a816e83f3))) (q (q (w 0x1c7431b833b03f2 0x16a419586b9097a 0x1cb43cb86b70f32 0x5be3ab872905d6) (w 0x27644bc89ad0a09 0xc140b7861e83f3 0x17741aa87970d56 0x1d5c25e82eb0e3a)) (q (w 0x1bf2182c7290e5a 0x3d043e0873d0192 0xc0410f84810fba 0x5bc5168bbf0c3a) (w 0xc1409e8139003a 0x1774195845d03f2 0x1aac35c86b70b52 0xbac3cb87990e3a)))) (q (q (q (w 0xd5c1b080af0eae 0x31841d282bd06aa 0x1ca425e872d0756 0xcec49c416f8716) (w 0x6d461681f984ae 0x1d5c5bd416f82de 0xd5c40788ed19be 0x21945108c6706aa)) (q (w 0x5bc47f88f711e2 0x5be00180570e5a 0x25f44d8809513b5 0x30b204acc610756) (w 0x276a12bc0950676 0x6d449c43019442 0xc041ab809504ae 0x256001816f120a))) (q (q (w 0xe820b7c1b31d1d 0x25c444689cb021e 0xc064fd896c84af 0x318428283bd077e) (w 0x31fa182c1b518aa 0xc1412b43a186c2 0x5be1d0838b02de 0x23fc08781b50269)) (q (w 0x5bc43288f711fa 0xc3bb809504af 0x242c67a87f4812b 0x2454434890f1ad2) (w 0x247463382bb057a 0xc04a88eb060b 0xe8641088e6812b 0x2774200c1b5074a))))) (q (q (q (q (w 0xe0018095124a 0x142425e87291e7d 0x386c35940958f4e 0x26242824415890a) (w 0xd54221443d92be 0x2bc3ab84ed0eee 0x2342221c35718c2 0x315428244538676)) (q (w 0x3184057844308a6 0xb0c20340af86ae 0x2ba161c72d09f2 0xcec53540af812a) (w 0x25405781b5185a 0x28840fc8f12815f 0x15c0018095015e 0x2be3d38904812b))) (q (q (w 0x29cc283850b0585 0x23b466f87570b06 0xd541ab880f020a 0x6d41d58a21026a) (w 0x23dc05787bd11fe 0xe7404a886511e2 0x15c25e872d0006 0x5bc3d381da812b)) (q (w 0x4d604a80030eee 0x4d43bb80af04ad 0xc1204ac003012a 0xc04a88eb1762) (w 0x2560828df68007 0x1882057c2e90631 0x1e209ac3fd0c7a 0xc620b7c1d50386)))) (q (q (q (w 0x9520edc1ef03e6 0x280a0fcc2150c9e 0x61c1d1829304ee 0x95e39f8765064a) (w 0x1d9c32d852f1f0d 0x1cfc3b28325064e 0x8ec11e80c084ef 0xc6c18e8dc71682)) (q (w 0x1cbc174818302e6 0x14fc22c85968527 0x1ef433742c38b5a 0x110e3aa8546860b) (w 0xc142218e6d0029 0x94c18882330586 0x2ec05a842707c2 0x3d2409481df0a46))) (q (q (w 0x1394274894714c6 0x28042bf8213040e 0xd440ba817b1d4e 0x1ca46e08c7505fa) (w 0x3fc1a3872f05d2 0x109e3a98d1083bf 0x114e49e8a691275 0x147e4f28a6913d5)) (q (w 0x23bc4948b7712a9 0x14fe1d2852f92b6 0x15e42bb878f0f79 0x1fb22cbc79f0f32) (w 0x1e543de84a30302 0xd1c0ef850b0b5a 0x15b42bc84e7001e 0xba43a9871d0cda))))))))) (q (q (q (q (q (q (q (q (w 0x15dc2b380150e5e 0x3fc39484c109d2 0x298c08d85228303 0xba42b680ff02f2) (w 0x4a40bc8a628b33 0x13a427381810b32 0x1ca400784c11682 0x6061c882e901fe)) (q (w 0x165a0face9903e9 0x1e522cbc5670ada 0x19fc3b545998cda 0x1cfc476893b0c53) (w 0xba46df465b8ece 0x4a416185968cdb 0x1ca47a48a630302 0x1cbc1a382e901fe))) (q (q (w 0xbf43f781790ada 0x31e43a9871d0be2 0xcec1a684db0cb6 0x1cbc2a485670aee) (w 0x15e439480ff05d2 0x27ac3368a688303 0x139c32d83cb13ca 0x152419d834d0302)) (q (w 0x6062bc872901fe 0x604213865b1299 0x1cbc2a4833b069a 0x37fa0c0c72905d2) (w 0x19b6394859785d2 0x39e41958a091299 0x1cbc17487290302 0x6062bb85670a92)))) (q (q (q (w 0x60407f8dc70afd 0x24020c0c72f05d2 0xf1a195cd831ab2 0x3a5c38e45778416) (w 0x24f2337c4e91cf2 0x1cfc49b892f026a 0xa4a338c7650de2 0xfd4226846b03be)) (q (w 0xe419d818108ea 0x3fc174872905fa 0x1354030812e8527 0xe445a0831d097a) (w 0x4c0ed81ef03ea 0x371c07f872905fa 0x1861f0872f05d2 0xc7412980d30161))) (q (q (w 0x5473683048163 0x5dc53184430622 0x8cc11d82c30182 0x10a428a84250162) (w 0x182404b850b0a32 0x77c2bf8f4909ca 0xf840308e031b82 0x371c0c083470526)) (q (w 0x1ca417e83510e5e 0x19ba030c0ff05d2 0x82c3028e030982 0x1ca417e818100c2) (w 0x1cbc1748dc701fe 0x2c610d857680c3 0x371c030857f09d1 0x1ca4174872f0302))))) (q (q (q (q (w 0x2ddc449406181fe 0x15fc68187ef1dea 0x13a41a882150982 0x462097c0ff0e52) (w 0x19fc48f88911352 0x1d94195854d18c6 0x114c28f865b0e7e 0x29ac16f827682ef)) (q (w 0x24744b889a513ba 0x5de229852f02ee 0x5dc4808a691205 0x18ba0c0c1fd02ef) (w 0x76e35c86e90476 0x77e0c18add02a5 0x12411e82311d4e 0x58c780809683eb))) (q (q (w 0x251c753818315ba 0x21c16d8d9e82c7 0x76c31786c302c6 0x1840fa82070e52) (w 0x304431a41db81fe 0x58c04886c30b5a 0x76c32487bd1136 0x81c0c0872b03ea)) (q (w 0x11ac1a88347069a 0xfd4226845d08e6 0xf2c01c821508ea 0x18407f84c7025e) (w 0x101428b87290676 0x8c474f412f8a1a 0x3a9c6de8efc82c7 0x1b5c16d4181928e)))) (q (q (q (w 0x21c12682510c6a 0x58c0c080450092 0xd34565834700c2 0xbf4176870f0e32) (w 0x11d428680ff0e52 0x1ca409782fd0c66 0x1644a3418181fe 0x18450241db808a)) (q (w 0x311440788ea83eb 0x7d4338876104f6 0x258c2dc8cdf02ee 0x874159879f0b06) (w 0xd54535824d18aa 0xeac29f8c8f0572 0x1c5438782dd098e 0x3fc1a8872905fa))) (q (q (w 0xd1c19d8efd00c2 0x2ddc4694177869a 0x5dc6a5884510a2 0xbf4176834d1596) (w 0x14bc07f83510e52 0xd441a683470676 0x76c0ef81ad0292 0x145c03084750302)) (q (w 0xf2c1768acb0a1a 0x1ca409782fd0c66 0x42c44d417781fe 0xfbc1e180450092) (w 0x2b2c176863302ee 0x1ca407f812f05fa 0x4be0238f3c8217 0x121a0bbcdfd02b1)))))) (q (q (q (q (q (w 0x1ca408584e50e36 0x19fc596410b81fe 0x76e0168d288303 0x294c1ba810f0309) (w 0x1d9c231873b0e7e 0x166c3f088170ed6 0x31843f088430b7a 0x6d42dc819518aa)) (q (w 0x32406386fc830b 0x4e409e801d01c2 0x1cbc3248b08818f 0x1c5422883208193) (w 0x3bb20efc72f0f2e 0x44c60f41f58c9e 0x3b1213bc4f309e2 0x1164353429381da))) (q (q (w 0x1cac6d042db889a 0xaba1bac649060b 0xab4134426784ce 0x2e345a042ad865a) (w 0x287a157c72f0632 0x36dc0b4432d85d2 0x10a6394832c884b 0x22f2221c7270659)) (q (w 0x20a2228c8c31c16 0x7aa229c76b0aaa 0x165445c44638e5e 0x147e6e688c489ab) (w 0x2e1c3c08cb30745 0x9b40fd452f8e72 0x15de3ac871c8a7f 0x1bb22cac35d0a5d)))) (q (q (q (w 0x3a4c27b46098946 0x18d60878d471a26 0x1bf227cc4f90809 0xd34477466f8e7e) (w 0x1d1e3a28ca88ce3 0x13823acc36b19f9 0x3400a83c3078e 0x396a22dc45b002e)) (q (w 0x33b23c7c3e907c2 0x1e5a068c14101a2 0x15fa0a0c7531b76 0x3b476144d789ae) (w 0x82c64147e185de 0x39ec5af47ed8016 0x85c6f347f38c92 0x1ff63288ef68feb))) (q (q (w 0x35640348cc71051 0x2a3c53781588fff 0x143439a81231afa 0x179c5a1480f80ca) (w 0x1943258250902f 0x109e39584269043 0x18d631e83fd0c69 0x209e3b38f8b0ec9)) (q (w 0x20de34386930019 0x1be263806f00b5 0xa540528d731ea9 0xe941838325030e) (w 0x1cfc1ab82df1266 0x210e4d68895064b 0x21564f487a113d5 0x46c17a8f011d29))))) (q (q (q (q (w 0x8ac7a38e9490eb 0x81c42c487985e6 0x84c42c487d9c02 0x22260788875040e) (w 0x154c19c8a971279 0x22343148902911b 0x1ef416b81f913c2 0x17c2d9875f0aa6)) (q (w 0x1446082e91d2a 0x238a42ac85512ae 0x224e4e1888d80c2 0x1c9c32d485590aa) (w 0xd3444482fd0676 0x270c2a980f105d2 0x22564f588e300c2 0x225446080051125))) (q (q (w 0x3aac0a0489392ae 0x378c2ba84d71cb2 0x1c8c4f688970eea 0x4c0b6414196a6) (w 0x1c741c888830be6 0x396425f869d0eba 0x50434b86890d22 0x6d4391872f05d2)) (q (w 0xcf400289c300c2 0x27a44f68b531182 0xb0c2cc85f28283 0xcb410380890e3a) (w 0x225c74a8abb0afe 0xba407c82fd0e5e 0x27a20b6c7230b66 0x21f442c822b1db6)))) (q (q (q (w 0x17c3918e010e5e 0x1472161c2e91d2a 0x141a26bc4090862 0x35c20381710a82) (w 0x2f426b84c50a26 0x338c0a98aa7047e 0x46c7a1833d065a 0x17c16180e51596)) (q (w 0x5b474a8e010112 0x1c8c5a9814106a2 0x27b439788551126 0x5064ab85b305d2) (w 0x1654471833b1279 0x50461289eb02db 0x238a0a0c95712f2 0x25e40b642c38676))) (q (q (w 0x27aa0b6c95713da 0x5b60b684d7984a 0x5b202dc00500b5 0x222417e4575911a) (w 0x5b417488e301e2 0x15d44e180051182 0x3945de459992ae 0x17c70788e28be7)) (q (w 0x5044ec82e91d2a 0x255c00288c102da 0x34c20b6c5751386 0xd34481869d8cfe) (w 0x265431f83d111c6 0x5044ec816d0a36 0x15d44e180051182 0x255c2cc829b01aa))))))) (q (q (q (q (q (q (w 0x5061a388e281ab 0x193c56f40d581aa 0xa6e33a882482db 0x1d8a2bac74514a9) (w 0x135a2ccc73d0a9a 0x354490893d1086 0x29c206ac14112ae 0x854306414185de)) (q (w 0x1d763268ae289af 0x1daa421c7a11545 0xb0c06a48558aa6 0x12f428684e481ab) (w 0x9fe115827e8587 0x3a5242cc0591b59 0x1cbc59581c31c52 0x21f616a87a91806))) (q (q (w 0x194c3768d970d1d 0x3a1a441c4a30116 0x2eba444c72d157e 0x52453f488d8a26) (w 0x82454648938386 0x136c26f815c912b 0x223453f81c289b7 0x2e5a446c0650246)) (q (w 0xcfc4224897867a 0x238e71a886a9183 0x3e1a47bc05b10c5 0x1e0457d85910d5a) (w 0x22040378b9b0f06 0x16cc39c888b10ee 0x23ca481c89f01aa 0xcf444f89031c5e)))) (q (q (q (w 0x238c1aa837710ce 0x3c39987351116 0x39c44518011000e 0x234043808f172e) (w 0x238e43580470092 0x126023804910fd 0x12243fc343113d 0x2340438b9711c6)) (q (w 0x371a024c86b011e 0x238e43580071926 0x215a481c1cb10ad 0xd1c003800f0022) (w 0x24841cc8e349243 0xc8c471872f011a 0x126435808f0092 0x4ba191c0f9025d))) (q (q (w 0x23404381dd01e2 0x5540788856825f 0x1c0228047025e 0x56a097c011001e) (w 0x114023812f1206 0x4be008800f000e 0x21ae5fc810f168d 0x12b43948c6509c9)) (q (w 0x215c53285b509e6 0x3c087886b0272 0x2340438011000e 0x21ae2a48049011e) (w 0x21cc198833504d5 0x23c008835506c6 0xcd6384870f0092 0x2e1c471c33d113d))))) (q (q (q (q (w 0x15d422c8b97066a 0x1cb445185af15ee 0x23c04680871492 0x11c27f85830092) (w 0xd2c44f43358096 0x142a9887310ae 0x3c479833510c6 0x227a19ac011000e)) (q (w 0x1e62481c5530e46 0x1ca4532492d8f52 0x23c04680871206 0x212c496889a9207) (w 0x12b4279858b1137 0x3c2a98a6509ca 0x2340438011000e 0x21ca496c549011e))) (q (q (w 0x202c1ab8ae91136 0x1240088007001e 0x3464460489b86aa 0x24b442b886706be) (w 0xec44f85550a9a 0xd5448188771102 0x36404685ad1136 0xcd4445810f10d6)) (q (w 0x23cc024812f1f46 0xcf40088007001e 0x43c04685ad1136 0x3e8c02483351116) (w 0x227a44dc011025e 0x218c2a9885706a2 0x152444d8a791183 0x222c481886b01b2)))) (q (q (q (w 0x23cc0978fa3066a 0x226e0088007001e 0x2fe444f858b16a5 0x3c56288630aa6) (w 0x15240248011000e 0x154c43f8856925b 0x44003800f11e6 0x743e387eb01c2)) (q (w 0xb7c2da8b97027a 0x2da468682e105c6 0x23404388770076 0x222c024810f011e) (w 0x44003800f11e6 0x1c3427288c081c3 0x240c49680e11136 0xcd4445886b01b2))) (q (q (w 0x1c00788f30a92 0x386008812f1f46 0x21ca19ac34710ad 0x614471486b9242) (w 0x21c1ab835f172e 0x21fe024808f011a 0x2cd41d482950fb9 0x1614051887f061a)) (q (w 0x4f42dc85bd003a 0x6d44fc8a410272 0x220401d810f10d6 0x1c00788f310ee) (w 0x124008812f1f46 0x6d4435401d81c2 0x13fc2c185b9052b 0x3e8c070804b008e)))))) (q (q (q (q (q (w 0x3c00888f3025e 0x7600e888b000e 0x17e2070cc6510ad 0x23ca097caff004e) (w 0x3e8c003800f052a 0xcec42b42958022 0xe941ab83a9972e 0x21c0088007001e)) (q (w 0xa54024808f011a 0x44007800710ce 0x5ec08542959242 0x114023815303ba) (w 0x146407c808d010e 0x248414a8079003a 0x11c0788152803b 0x215c14a81cb008a))) (q (q (w 0x42e003800f0022 0xa54022804702a5 0xe941ab889690ff 0x234043887f035a) (w 0x1c0078867011e 0x3c4024810b0022 0x3c0088857052a 0x94692487f800e)) (q (w 0xb8417184cf099a 0x12443b803b0df6 0x37c2bd87ea85c3 0x227c0998881018a) (w 0x133e44f855317fe 0x2e922bdcbff113d 0x226e00e88630aa6 0x3c479887f113e)))) (q (q (q (w 0x15ea460c011000e 0xc2446084cf004a 0x154c14a813305c2 0x21fc44f801d10c6) (w 0x44003800f11e6 0x226c47942958092 0xb860088007001e 0x34dc529839f1971)) (q (w 0x331c3b5873b08ce 0xd7c1b082e11982 0x220401d8867052a 0x227c2a9804910ee) (w 0x23cc00e886310fe 0x42c0088007001e 0x1a840e68152803b 0x3c002885f10ae))) (q (q (w 0x1140088007008e 0xcd4439403b803a 0x44003800f0076 0x1161998b968077) (w 0x1ce43a28897113d 0x13fc2c18049199e 0x1cb4451804b008e 0x299428484bd0a06)) (q (w 0x21c047808d0076 0x15d4022410b803a 0x160c451810b10e6 0x142428184ff0e5a) (w 0x1240258047097a 0x23401d8a65003a 0xea2022c087011e 0x44003800f072e))))) (q (q (q (q (w 0x222c043808f011a 0x1e024886b008a 0x1c42f85170645 0x23401d8a65003a) (w 0x2f3a003c087011e 0x1a1c372400f85aa 0x7632080d48023 0x101a01dc9fd01a9)) (q (w 0x185c32a40458c2e 0x12630b86ca808f 0x352025c6170811 0x17b406a40878bce) (w 0x23e35c80d4811b 0x352085c6170d89 0x18c406a42958c56 0xc8e31680d485c3))) (q (q (w 0x8e219ac62f01a9 0x185c36342398c2e 0xea632380d486bf 0x352203c64301a9) (w 0x192c06a44098e66 0x140e32280d4899f 0x24422bdc64901a9 0x1cc406a45e78c2e)) (q (w 0x18ae39580d48bdb 0x352119c23301a9 0x1ad406a45ef8bde 0x18be35f80d48c5b) (w 0x352318c6c301a9 0x100c06a46418d76 0x8b611680d48807 0x352118c23101a9)))) (q (q (q (w 0x2a7c06a4237846e 0x191659980d48c87 0x352323cb1f01a9 0x2bf406a4649978e) (w 0x19565e480d48c97 0x352350cb1701a9 0x358c06a46b59732 0x1aee5ac80d48d73)) (q (w 0x35235fcd6b01a9 0x2fec06a46c3997a 0x1b1e58180d48d8b 0x352365c6171a15) (w 0x35ec06a41cf839e 0x1cc654380d48e57 0x352399c9a701a9 0xf9406a485f936e))) (q (q (w 0x21ae67f80d487cb 0x352439ceb301a9 0x392c06a48779d12 0x220673b80d490ff) (w 0x352445cd8701a9 0x2acc06a48979c9a 0x227e59380d49137 0x352451cea101a9)) (q (w 0x39bc06a48c19346 0x240e52280d491c7 0x352488ce8d01a9 0x2a9406a49219d6e) (w 0x108e30b8422925b 0x3523e6c7cd01a9 0x32dc06a4931933e 0x255e6f880d4927b)))))))) (q (q (q (q (q (q (w 0x3524b1cb5f01a9 0x376c06a419f833e 0x199e30b866692db 0x3524bccde501a9) (w 0x3e4406a49919632 0x25fe4bf80d4932b 0x3524cfc6171e0d 0x185c61942bf857e)) (q (w 0x76e30b81da9347 0x352182c30501a9 0x32406a437586ea 0x1fce3f980d48193) (w 0x352410c82101a9 0x205c06a4427884e 0x3560b180d4902f 0x1e6a0b1c6171105))) (q (q (w 0x77a30bc6bd0702 0x8cc17041df9d22 0x356a170c57b0812 0x251a251c6530946) (w 0x397c22d488381c2 0x220a22dc5b30a2e 0x144318b9b0a92 0x218c394800711a6)) (q (w 0x140704883800a 0x269448b8946934b 0x14431872108ae 0x220e0038883134b) (w 0xa4d2c0071349 0x391446983398672 0x112c22a8c07078e 0x212c00383c908ae)))) (q (q (q (w 0x1ca44a38bdd134a 0x1c441800510c6 0x234a070c00501c2 0x116a070c0e1134a) (w 0x1ddc03c88f70e42 0xe74225845508ae 0x116e00380e11162 0x221c649872f18b1)) (q (w 0xd641684883800e 0xd660038a7a85a3 0x179a04bc007012d 0x1c16445e7800e) (w 0x221e0038ab88593 0x2b5247bc007157d 0x1c5a049a5800e 0x26b60038a82934f))) (q (q (w 0x112a4dbc007174d 0x1c1e3444b800e 0x115e0038456878f 0x11524ddc0071515) (w 0x1c1e44455800e 0xf0e00383c28793 0x31620b5c00702d5 0x1c65649c3800e)) (q (w 0x273e0038b109397 0x1b1a350c0070d41 0x1c0df46c7800e 0x27660038bd8837f) (w 0x372a4f0c0071b29 0x1c18f49e9800e 0x27ae0038eb4863f 0x21ca435c00710d5))))) (q (q (q (q (w 0x1c4514873800e 0x27b60038ea89147 0x24820e1c0070385 0x1c4a34921800e) (w 0x15fe003857e928f 0x25b24fdc007155d 0x1c7a7496d800e 0x28060038f7a93fb)) (q (w 0x3b42502c0071b21 0x1c4ca4a09800e 0x284e0038f70932b 0xbe224ec0070939) (w 0x1c0b342f9800e 0x28560038e0282cf 0xaba3acc0070eb1 0x1c75342af800e))) (q (q (w 0x1e3e003878e942f 0x5ba058c0070161 0x1c43e416f800e 0x2226003888890fb) (w 0x2232449c0071125 0x17b438e4007800e 0x9cc351488d897a 0x2866169879c8d47)) (q (w 0x98e17b826307d5 0x25a05dc0bb012d 0xfae77e82f7823e 0xd6450ec11f062d) (w 0xdfc43e43b38766 0x289e4db83b690fb 0x28b63f9805f136d 0x269415389a70725)))) (q (q (q (w 0x1e543738e9d0352 0x18e43158a358f2e 0x15ec51a4a398c6e 0x1cbc6e84a41811e) (w 0x203c0228d7c9487 0x1024179871c901f 0x70c0ad4a458bde 0x2b405c879c949b)) (q (w 0xdec4db8abd0386 0x2b61158b3d063e 0x56a18fc771076d 0x130442f4a5580be) (w 0x217e20482331102 0x1122532c50b1a2d 0x4744ee4a6b8bd6 0x190e2858642823b))) (q (q (w 0x1e524eec57b0669 0x143478e4a6f811e 0x1de6174877894e3 0x23ca539c6910d75) (w 0xbf2479c2ed05de 0x23c3cb4a7589ba 0x293c2744a7b8c56 0x293e39283e719aa)) (q (w 0xc1600e80870609 0x3972541c5eb0791 0x26dc3f94a879916 0x1fce11982d5171a) (w 0x1012545c2f108c5 0x2a3615f88a300ca 0x21ce267806510e5 0x67a54fca9d13ad)))))) (q (q (q (q (w 0x2dcc0a94aa185d2 0x29fc75781c3136e 0xd1c46f4aa585d2 0x104422c8e8a954f) (w 0x17c12a441183ee 0x1b6c35e80971e2e 0x1e643cf87bd0daa 0x47c20889730eda)) (q (w 0x2b1c2318f970236 0x1e449c872f0712 0x4743af87370e7e 0x2d92208caa705d2) (w 0x118e3938779042a 0x8ac2318a9b13ad 0x1046208811d11fe 0x17c78b8edb13b5))) (q (q (w 0xc7418c89a70236 0x1e439782e90822 0x1a40654411954e 0xdac5748afb198e) (w 0x121a231c73905be 0x143424346d585d6 0x23fc10a8a9e8db7 0x193c4ed476d823a)) (q (w 0x2a7e54e88fe9537 0x1b1a03ccaa700f1 0x39fc20246c78592 0x47439f8f24955b) (w 0x37b2557c11d0eca 0xb7c3374ab383a6 0x1ca42bf84e48cdf 0x2aee3288b3a9573)))) (q (q (q (w 0x276c4e786dd0d71 0x1844306825503b6 0xbb447980591536 0x85417e87190e2a) (w 0x1e603c84110e4e 0x1e44eb867f155d 0x1e67a288ff023a 0x23a208c64d149d)) (q (w 0x23ce27e879b008a 0x2a6e176820705f9 0xdd62f7822d06e9 0x277c557c3630a5d) (w 0x25c4119891d0006 0x2a9c4a9811d0ebe 0x47255fc079117a 0x8ac0014a9f953e))) (q (w 0x144df875f1efe 0x2a9c4a98079117a 0xcb40014ac1823a 0x26fc394811d0ebe) (w 0x22f45538953000a 0xac380f2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,77078318979195458072092697),(2,5704785945),(3,968384433756758169),(6,128657491853445),(7,9445818463007228428481),(8,77380144857965714686648528),(10,128657491853459),(11,128657491853475),(12,131952268165252),(14,132506789388390),(16,81002014753200038947930128),(29,1085468127322505318),(33,57181517660167),(34,13423403111),(35,1080992018976014439),(36,1144045712696524903),(37,14362927207),(40,1188963496839159812),(41,1188989885118226436),(42,7969714102104837202053),(43,9408974501257744490521),(45,116556756066369),(46,1026937271796375576),(48,140202028228765),(51,68725584339012),(52,68725181620269),(55,69827377668161),(56,5172633493307874108342654270357656),(60,123156846288992),(62,17046683772),(63,139100771762230),(66,14942214005766452543494),(67,15369789542),(70,15772442726),(71,140203907735654),(73,8412670130559935741997),(74,83023127379993),(75,11678236816),(84,529870376669163829950157144080),(86,9076843025493803688089),(87,135252682399910),(88,125908242702482),(93,97318457319582),(99,83420383000362343303684118),(100,1148550411298725990),(101,20272937941219549022912573538493153303),(104,100066363891861),(105,117658147291287),(106,9408947487359381135462),(110,9408947483511224983702),(112,729663412841750553),(131,631423777164772998001934770326),(133,1144046262788374631),(138,139104127500388),(139,60480052568134),(140,17614238560734473457059873699915997190),(142,15033401440),(149,1135028615890567264),(150,819742003801809042),(151,3984965150914137309189),(152,963870386419851410),(154,463924643527991334),(160,117108324352147),(166,109961968525449),(175,9224362949183414198299),(177,77380624486803734560645223),(179,633902378359595188225049870480),(180,8707894651364685938852),(181,986391133604241540),(182,132506990715043),(183,1144009973669503121),(185,119859250946199),(187,65289890285392777876488328),(192,563007134804320292),(194,20937876475001057692959566288476381200),(195,549474892626935839),(199,139648245604478),(207,100617260548198),(220,604186074354943536047022768328),(221,237708063957665923211175526406),(223,77380661164109204395786397),(225,106114550341785),(231,132506520494182),(237,70124966374558836703928423),(239,633902377916621096989640810566),(245,9408947465916824043686),(246,68725651382317),(250,9445818459157528182957),(251,128654404575399),(252,132506520518792),(257,1148557009375502556),(268,1085495068914892973),(273,1324087980348203042),(274,1324114368627269666),(275,122606016749714),(278,11208515686),(280,11745419366),(281,12282290278),(282,837769594772398143),(283,100617059360870),(284,819750800901554279),(299,309508586273183539191775100934),(300,9297978736455878959163),(305,1017916331868324003),(307,1076489516108578987),(312,128655344099495),(315,252568180981081323446043262992),(319,1044961019913699491),(321,737829794609565677363315097612),(324,1135038513643356337),(329,959372284820365376),(330,9076870068534930620518),(333,130300651741276),(334,4058752127208773902383),(341,53330676531231),(342,105014904578210),(343,9408924955615268585638),(351,1148550409419677798),(353,9003002018100078125204),(356,132504104607902),(360,35738087710765),(365,1135037413527871660),(368,1085491768299282534),(371,4949504701120663904890212757184717),(379,824254399589310608),(380,1044930232447172766),(384,7895575797204536188953),(386,1148550411499913318),(395,104465886920854),(399,9335047902930306203808),(401,9076870068534930358374),(402,37782695350064707480772614),(404,1085493418573504685),(405,125355869315179),(406,134155788017812),(410,1071984267951915110),(412,77078319001718953767084057),(416,90716622331972),(428,12953460894),(431,1080995317913337959),(436,486447590608248900),(440,1139496476154978326),(441,2555776748051376657561661292544006),(442,140203907113062),(450,1031445275377049801),(453,35737819275309),(458,1144019871287689398),(459,391848905669009433),(464,1134975280180879415),(468,132506789159014),(473,9482495749231985606809),(476,89070240825411),(481,108312768168068),(482,109412279795844),(483,116009349562500),(484,124805442584708),(493,11953868503918762827780),(494,11953940561512800755716),(495,11953940565911115702281),(498,7969961826475842773094),(501,6752292043634789974149),(504,1026937276964864197),(505,954875284611965060),(506,1026932878649892996),(507,1026937276696404100),(508,1026937276964839556),(511,179227241021511),(512,9297717512834084429849),(513,118210990497894),(514,14362935495),(515,128108474212454),(516,16577388646),(520,72846230231476196250779796),(522,38085258972452033805811718),(528,119311374540937),(529,128106460422247),(530,604186074244222532060219474068),(531,9408938485107660308582),(532,125908377067668),(541,16912474191),(542,4056791435059263179423762069266438),(545,15369429140),(547,14942340130748496445506),(548,139104396026082),(549,112710814679172),(552,76473782494107421224206360),(553,980486294030858289695934758978),(554,120407396073604),(555,129203489095812),(557,9334782164709875376193),(561,314474552046647356575489384493),(567,9445818464106941358256),(570,125357748953229),(573,963822003008692294),(574,9408947493956987895987),(579,972894630923616409),(580,9113493306615820222627),(581,572010484829167638),(582,463922444504809545),(584,18445188629502782599727253331441336326),(586,1513262256791060496),(590,70126147132839679772483746),(593,1085478024404041873),(595,1080987069898653896),(596,1008921229187940496),(597,1080987069898653840),(605,14942268070955837972498),(613,3837377677628765667349),(615,15638012006),(618,954846692409614360),(619,1099008067021611234),(621,8154420255612885737608),(625,990910679573102740),(629,972894630655066260),(636,122610110759111),(639,999917878962077846),(641,15638241382),(642,2535541384400568912233950777384966),(655,10201563160),(663,4686036000755170156606),(666,1139496471994294327),(668,9076793500193768792262),(671,4746643452373866307779312733159587),(685,68726255427661),(698,69825297080375),(699,74357940975877835846017202),(701,16175145062),(703,14295916692),(711,572010485164548127),(714,4686036000755170156603),(715,134152700723333),(716,68726725288027),(717,12913288357382577635358),(722,463922444504834121),(726,1008928926708973726),(727,1144037465621479582),(728,1144036915530088606),(752,250093812170447533423001124868),(753,14228611156),(754,37782732338139443466092588),(755,77077913376017367132479591),(758,16577650790),(759,15235047526),(761,824246703007883400),(767,468429892825489444),(772,77380144857964063338397841),(775,1062977070777794724),(778,67626139820100),(779,9445881516150320799919),(786,1004350551364132889),(787,1139539913710534820),(788,68726255484973),(789,17114783846),(790,132507192090726),(791,140203773485158),(792,140203772993638),(793,990909029164671124),(794,77380660758732454326886425),(800,132507191599206),(801,7933059333877948137574),(802,1031442525658071142),(803,1031441426146426982),(804,77380661380295731948421222),(805,1148547113166618726),(810,77077913394053206253109350),(813,1026922981165604956),(814,549500184615862322),(819,1067478471247413351),(821,8744815141316914987162),(822,117110270492805),(823,563003834994483255),(824,105563652882476),(834,269902968788186869195566759980),(838,2535551290036946105958170873692166),(839,9445818463005349118097),(845,1085497816955330684),(846,563007134804508717),(847,70126147164364328548991108),(848,7121267469050499432550),(849,1135039063399366701),(852,69827377766485),(856,1648378493627318318),(857,1648386740300103726),(858,1148550411500175462),(860,9445881521099397914726),(861,9003096605238198829158),(863,9076883580983482564710),(865,1085496717242605670),(866,8781695138458540515430),(867,5192928283521619134358185957376102),(868,7969961814379738636420),(869,633902075796053851399440171111),(874,972894630923690137),(876,134704536715350),(877,968391031296245913),(917,9445881521096176820326),(920,9076829499850306502758),(921,609140252252913184584141783142),(931,69826370822199),(932,77380144830940816776732848),(940,65289927305007551975219255),(942,8892393618949313044681),(950,1008900885604982880),(953,132506520658086),(956,1099004215441956997),(965,77682892722613246647263385),(967,1053962173867958469),(973,1153061708313116862),(974,7674638256168789745804),(977,16442687588),(984,141304224292960),(991,14352044320389790793794),(992,14499438098204019703812),(993,68725986992187),(994,14647012050793696116740),(995,14794586003383372529668),(996,14794766178158820032578),(997,14610172612439680614406),(998,139104396025958),(999,15089787958356128956422),(1002,3252489),(1003,193141617416327572405648146436),(1004,3219725),(1005,14351918195407746891782),(1006,14462598659850004201478),(1007,3187055),(1008,972894631594885267),(1009,3219733),(1010,14832083052),(1011,9777152703221035737092),(1012,3252501),(1014,604187585659792006923771609251),(1015,138549539258492),(1016,77380144857962414540955849),(1017,1085478024068391014),(1018,1044961020584534149),(1019,3350811),(1020,237708063293524588112805756934),(1021,53331616079897),(1022,1062975419631042693),(1023,14610384303065865404461),(1025,3252519),(1027,3350823),(1028,3219755),(1029,837758600931737658),(1031,968391030155190375),(1032,33551602663466231138893870),(1033,17047183486),(1034,16845856894),(1035,1099008066819752038),(1036,89070240825423),(1038,3219805),(1039,3252549),(1040,905314795573682278),(1041,3252551),(1042,69827377856604),(1043,123315045836203089296113709),(1044,14610298737421724516418),(1045,262472305979671137239970709570),(1046,14499618272979467206722),(1047,15053020595190753755202),(1050,968378386040152217),(1051,1085497817693896837),(1052,900808995714924616),(1055,33249297426088228964196377),(1057,9408979022454189818076),(1058,774708206148550700),(1060,8449410519962276364451),(1061,1144003375592931454),(1064,1026909785281298532),(1066,68726725288021),(1067,89070912028804),(1068,1044961019443748997),(1069,963859390498111574),(1071,9224403478279714373734),(1073,954852191243370580),(1075,864780198695960640),(1077,1031424930250670182),(1079,1153054011731779729),(1081,905329640255725670),(1082,9408663722645611774099),(1083,9408979020804116889702),(1084,9408663733091710558361),(1086,1148550409084133529),(1087,9408924969360372056166),(1088,9224403478281526370406),(1089,77078245471436843982553142),(1091,9076653868811560362128),(1092,77380661420831976348565648),(1093,1148547110884655206),(1094,75566866754954021261688934),(1095,824255500577439880),(1097,977387234293719193),(1098,1031424931794280584),(1099,77380661380311125581176934),(1101,9003074085041038983270),(1103,1153061708111528038),(1105,1085468126114545766),(1112,729666712316706840),(1115,118761551487129),(1120,1099010815598895206),(1129,1134996176338190460),(1132,128657491853468),(1137,125906363768934),(1145,42540468488705584409246073594341556414),(1147,140200686117008),(1148,999917878961954963),(1153,1108016365586137190),(1160,9408663734190483832934),(1163,139103926198485),(1168,869295345275969638),(1174,1031424929780793446),(1176,4990047234986973206645117291143236),(1177,35738087776304),(1182,5192923331761572853465307472789606),(1187,73752592523240602864861316),(1190,128657693253756),(1195,125907370434662),(1200,1053962173800874068),(1201,104465887019110),(1202,9261238419632245866620),(1203,7674638256168252833925),(1205,9003078578194030895252),(1206,1022414982216826982),(1207,8449599696438547857609),(1209,1148520721598988442),(1211,619044377030187124733630783666),(1212,1108016365787439206),(1213,499958389288804420),(1215,4990047234985534171455081400459319),(1217,7859155249146639884435),(1219,9003074083387409195077),(1221,8449599696438547783828),(1224,9076883580983482826854),(1226,9003033546046450606182),(1231,7896107269241982140438),(1233,1080995318114664551),(1234,140200551866512),(1235,140200551833744),(1237,134152700854420),(1238,12819243169),(1239,5192923331760982463072209833967816),(1241,9003002018649834406021),(1243,106115691372688),(1245,70125667436400930001584260),(1249,75566940622974765004636292),(1253,1031443076219175060),(1255,16174686366),(1260,7932969247040450445456),(1262,1085498365368909926),(1264,8117540287063797284996),(1268,14161322130),(1269,9224480039473044013205),(1270,7969961809430661243028),(1274,1135039056016220225),(1275,423386197889835030),(1276,436896996973273119),(1277,7969898759035676729480),(1278,1085478023397146782),(1279,109962236936264),(1280,9003002018649834406050),(1281,23575861470594266571079686),(1282,1085478022793167006),(1283,8389492795),(1284,1085478022054920328),(1285,11878801470),(1286,139098690347059),(1287,15905824890),(1288,2150158270771006118228631549427716),(1289,73752592536779443454361757),(1290,108312969625746),(1291,95668317429913),(1292,7674714817362455044236),(1293,1153054011597562001),(1294,855784545655709849),(1295,134155787976852),(1296,53330676531225),(1297,1085495064686436497),(1298,15053110669932885622814),(1299,9445602261084499345552),(1300,130306959974522),(1301,15906611325),(1302,72844901899249358763794534),(1303,13422362682),(1304,23576710020813959689478148),(1305,9445818439365110784153),(1306,5192928283521803781967651320692928),(1307,125357748199527),(1308,5192928283521619301015012877607013),(1309,9003002018649833939091),(1310,9076798002144061595846),(1311,5192893615759615162255549444726960),(1312,633902378359595188228338483302),(1313,1153061708312830135),(1314,9224471030624857383014),(1315,128106527227976),(1316,9076770979996407218326),(1317,69823350890544),(1318,7969862730238389305480),(1319,70126147137343280607690900),(1320,1108003168359571608),(1321,2150158270771006118235229424582662),(1322,972865490711134353),(1323,9408965512751395758175),(1324,9445818464106941382849),(1325,125907571622041),(1326,16442687572),(1327,959377231817392264),(1328,9445818464107210014913),(1329,7859114700806403817619),(1330,9003002018100078518468),(1331,9003033546046450606276),(1332,56631627382820),(1333,139104396026019),(1334,125355399348268),(1335,77380661420849022000414822),(1336,7933059319032997683348),(1337,9335151512112631939174),(1338,9002988506200610848932),(1339,574473094970082794893887996036),(1340,9003002020299303198868),(1341,9445881521099398168678),(1342,1044941228704391304),(1343,106115154436246),(1344,9076622340864248823952),(1345,125909316288644),(1346,104465886896278),(1347,5172618634400957297853993127026866),(1348,9003056068993060487301),(1349,140200283398310),(1350,77077913294947074067079270),(1351,135252212474006),(1352,125909249728713),(1353,8560320698775009566884),(1354,68725986992148),(1355,8389361723),(1356,9002984002600916123795),(1357,16375898260),(1358,69827377799213),(1359,1008900883054633056),(1360,12282151014),(1361,9445881522748867313884),(1362,869295343665332372),(1363,15033966688),(1364,1148518522240098454),(1365,132506721820808),(1366,9445881514500852089031),(1367,4686036000755170156599),(1368,968374537145335961),(1369,972883632652976273),(1370,1044961019913592968),(1371,1085495065290522760),(1372,120960776315028),(1373,9003042556543233196165),(1374,127555161317512),(1375,1008900885738995808),(1376,9408848378477610704992),(1377,9408870925063385415776),(1379,140200283398294),(1380,572024229395619902),(1381,134151425695891),(1382,563003285440069652),(1387,1148524020133937302),(1388,128107333361748),(1389,549474892626976794),(1390,117659959255191),(1391,129757943210147),(1392,968378385771675798),(1393,8707908163813708046537),(1394,9002970490152766570589),(1395,9335137999115062558876),(1396,69822948237334),(1398,1157564206682996820),(1399,69825297104947),(1400,571991241496346666),(1401,468414498119122961),(1402,51682885672982),(1404,499958389490360388),(1405,8523849836),(1407,59380540940324),(1413,8560248627436069265541),(1414,12886433856),(1415,9003096604688644874436),(1417,9003002020299303198916),(1422,1044961022799683717),(1424,1139531116543770772),(1425,73752924596188818204934349),(1426,47152018080079915230937104),(1428,2555776747748960717202868393869318),(1429,1153027620230865041),(1430,563009334029361188),(1431,3691397127),(1434,118779397026608461018873860),(1435,604184865318429938479321612420),(1436,4612172464368527310884),(1437,73753035317191153861034117),(1438,135252682399907),(1439,6494001601654664929431),(1444,8892375604549394178212),(1445,486445391383535689),(1446,50583374045252),(1447,779214005940240520),(1449,16980598910),(1450,118209782268051),(1451,139653614968958),(1453,141304224292990),(1454,50583374045204),(1456,1053944579265757355),(1457,35738087776294),(1459,76775201828336747751743524),(1460,391847256133091353),(1461,633898146676459607517467213856),(1462,563003285440184340),(1463,454910297112125460),(1464,1130507972357013670),(1467,68726255214637),(1468,1144000625471627365),(1470,9003002018100078518420),(1471,9335083949869401145408),(1473,1044945626281066649),(1474,132504641446041),(1475,69827377741886),(1476,53332421566534),(1477,1044945626281066641),(1480,1148548761762881719),(1481,1144045712361414830),(1482,4990007617582793082266799927664660),(1485,8523849820),(1486,77380144848956865426071728),(1487,9003096601389707141321),(1488,1080989263283986477),(1489,47834460635158),(1490,68725651447876),(1492,131957100593356),(1494,463918596079820822),(1497,15369388180),(1498,3800484189480675581997),(1499,8560284664479895593158),(1500,83019436843090),(1501,1085495068914647213),(1504,9076798002144061104275),(1509,2576128491667288936085706539925510),(1510,15638241436),(1512,720660063086346385),(1514,9445881518900375281854),(1515,972888031169290388),(1517,8191327264457341984921),(1519,77380661402831323680719031),(1521,9445881518899032973502),(1522,1153061704621629599),(1524,4482947375374627096552869110947985),(1525,3837377677628564643910),(1526,563017030879158357),(1528,127552476028967),(1530,1112518865702125732),(1531,127554490237073),(1535,68725651447828),(1536,495453140528439334),(1537,9408924951217222058144),(1538,8032096675049588280127517135863814),(1540,1139548708125474840),(1542,1135005522187026556),(1543,463926291520135173),(1546,1053962173263904832),(1548,1139541013557887076),(1549,463926291855884326),(1552,16980279380),(1555,954852741670437013),(1556,572010484828979259),(1559,15905841277),(1560,74356833937019841417511061),(1562,572010484829003835),(1563,119688341966159519812812806),(1567,53332421550100),(1568,572024229194113083),(1569,9445881518900173955262),(1572,69827175915551),(1573,959355791273533464),(1574,141304223744064),(1579,47833453600787),(1581,2072620),(1582,141304359002208),(1583,2072640),(1584,2147688455),(1586,89070979162196),(1587,53330676416537),(1589,139104126992484),(1593,9445872513900143747292),(1595,604183655912936430035876872329),(1596,1135035763589218428),(1597,140200686051478),(1602,9003074083389556687011),(1605,9408938480160462266546),(1606,564532698138107373520033136656),(1609,12013568054),(1610,6510313551),(1612,1581100),(1614,1966124),(1619,3800484182881995169835),(1623,9445881518900375281886),(1624,3837386685926659637270),(1626,549493036313698323),(1629,549493036112338963),(1632,68727664812117),(1633,633898146676459638310772990149),(1634,1062977070777917636),(1635,8389353557),(1636,166075907614470545595699802427335911915538),(1637,1085495068914458787),(1638,3984965149814021595204),(1639,572024229194113079),(1640,572025878461554743),(1641,12953534522),(1645,14499438109751106387972),(1646,2150175607069896720337866078683142),(1648,262469585527588075253608267780),(1649,135252212498582),(1650,4685968438514153873433),(1651,9076667379610173989008),(1652,4949472510447811757483962417119432),(1655,73751042703972546491727940),(1657,53330676473887),(1658,1135009372893569078),(1660,1139543212245663908),(1661,9003002018649834152084),(1664,905319193217540233),(1666,8707908163813372436644),(1667,4058752127208774099017),(1671,8855396511171925418130),(1673,4058752127208035762198),(1674,2576170576490284032236265043787782),(1675,9003002018649968648388),(1676,170157302175528129783450955514526300479494),(1677,51682885673030),(1678,1026942225304035460),(1679,972894630655066265),(1681,4612172464368527310916),(1683,752161617890566214),(1685,8560190061397178253461),(1686,9003002017000365129797),(1687,21103644591356310488466182758950109190),(1688,563009334029361220),(1689,1107986125593821207),(1690,2150185509078721673959301611405318),(1692,119688268377361402070417474),(1694,8389402715),(1695,9113790569483148492948),(1698,3800421139085892444185),(1699,391851654649405465),(1702,9076798001593970114583),(1703,3800421132487614578713),(1704,1085497817693896828),(1705,14462814860124271362078),(1706,247725469846380563),(1707,134155653644436),(1708,8389484589),(1710,9445818464105330712752),(1711,436884899660742664),(1712,53332622319625),(1718,968374536876777616),(1719,999917328065290387),(1723,972864940955304072),(1724,7969817686545936883848),(1726,968391031162069145),(1727,7859218299540953260168),(1728,9261364524271848161428),(1729,8389484645),(1732,4161200135),(1733,1026937276964839561),(1734,972865490711134341),(1737,1044945626281050265),(1740,968378385771675801),(1742,9408965512754818982063),(1745,163424407381511107640194809860),(1746,1067478470241067140),(1747,16980033590),(1748,69823350890528),(1749,77380144830929271703249072),(1751,125907571703941),(1752,572024229798092847),(1753,1031438677367636101),(1754,9003002016999425630355),(1759,134152365178917),(1760,140200014921903),(1761,72544109330914749225156772),(1762,134151425728659),(1764,604183655912936430039030988932),(1766,16979787800),(1769,69827377872990),(1770,954875284611965077),(1771,69825297129531),(1772,1107986125593821343),(1775,463926292795432998),(1776,436899746289295377),(1780,999917878962077875),(1781,8560190061397178253444),(1783,1107991623756079270),(1785,1112518865903722660),(1787,81915763957782),(1792,134152365219973),(1794,74659729681894429093560452),(1795,16107659388),(1796,463926292661215268),(1798,1112518866104737967),(1800,68726725288013),(1801,68726255525965),(1802,144128933380644872),(1803,9003096604688644874404),(1806,69827176415279),(1807,486444290798067732),(1808,77380661380310577234706608),(1810,1139532215987470420),(1811,8449599694786998206597),(1813,75869098223371226418159803),(1814,69822948237350),(1816,1765480330611736622),(1817,54429986775078),(1819,486444290798067748),(1820,9076622340864584392851),(1824,563005485268770889),(1825,123616244075262640916799494),(1827,1053962173263970376),(1828,8117540287063193231493),(1831,42540184510209612195661434540143157406),(1835,75566940623002805772632227),(1838,1053968221517553861),(1840,1053962173935091798),(1844,75566940623001156840734867),(1845,855784545118765200),(1849,3837341646082565283910),(1850,131956697792617),(1855,1153061708313092311),(1857,9445881518898898723006),(1858,7969853718641088053381),(1866,1148518522240049296),(1868,140204578537635),(1869,77380144857966264442298513),(1870,9445818464107210014865),(1874,1053967671761666148),(1877,12818325536),(1879,869278850789572753),(1880,941309501624582152),(1884,1148518522240098457),(1886,73753035317191151377883269),(1888,604183655912936430039031128212),(1889,7969952822025300361364),(1890,105564190425152),(1891,729669461565677652),(1892,7895936133009253769302),(1893,9297888682611179692156),(1894,74356870898046587466571838),(1895,314473646127153998485709750338),(1897,1134992876527951957),(1898,900805694293991495),(1899,16107479186),(1901,74357830061199821733396616),(1902,117658818330710),(1903,83566776385560),(1907,69825498456095),(1908,571991241227903023),(1909,864780199165861952),(1912,88515048620080),(1913,117656267792451),(1914,11074158636),(1916,14362828886),(1918,783712657094131845),(1920,707149264204234897),(1922,139102448681018),(1925,237708063994631475549702389766),(1926,85770430562366),(1927,16979820602),(1929,1008892082800541721),(1930,1098976176620380293),(1933,74356907723996135383285908),(1934,7969961814379671527572),(1935,72846230213461798211363014),(1936,8321974316),(1937,423386199232077855),(1939,1044935730676400291),(1940,1085486270942593169),(1941,60453153741537363517571137),(1942,6752080344761529720905),(1943,6752080344761731047497),(1944,564561110957194481574668410967),(1946,51133398310982),(1949,90720582205586),(1952,20771013044145257318815120054573842438),(1953,972878135094829192),(1956,7748456757111532191891),(1958,237713202408993703785947922438),(1960,131955690848405),(1961,59380608049219),(1963,88860733674071217379139630),(1966,1531948),(1969,571991241227771935),(1974,102266796236867),(1975,9297983254902872915992),(1977,12550602776),(1978,10201022488),(1980,959355791541969042),(1983,1008923425392205920),(1985,237708971168674583382570696710),(1986,123315045777652445849600045),(1988,314474552452529779289507774509),(1991,391847256401567769),(1993,4685909891718998056985),(1995,118210252169369)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2480436 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xba433f8dbf15fd 0x2b04561800313ae 0x1ca408e875f11fe 0x2a9c4a98005137e) (w 0x2afe55f8079117a 0x38b449c833b1e25 0xd8c10e8079117a 0x2afc4ef8aa712a6)) (q (w 0x1ca43b689ab123a 0x2afc4ef8005137e 0x2a9c4a98079117a 0x3dfc6178ade8edb) (w 0x2a744eb876d0c9e 0x4744ed8abf13be 0x254c00289bf11fe 0x1db603c88bd154e))) (q (q (w 0x34aa48ecafb0239 0xc56182e9055e 0x2a9c4a9811d0ebe 0x8543b68079117a) (w 0x3a7255fc9db0c9e 0xfb4254808b0092 0x19d430786cb07ce 0x2afc4ef87b9123a)) (q (w 0x1d7c10a864f1c2e 0x26fc39489db023a 0x22f45538953000a 0x2a2c49c491d80f2) (w 0x1d944ef873f0006 0x24744eb867f153a 0x254c03c88bd11fe 0x1db408e875f154e)))) (q (q (q (w 0x854617881691ff 0x47454f89d7123b 0x254c00289bf0e52 0x23fc03c88bd154e) (w 0x18ac0f5800293af 0x4743af89d713be 0x254c17588ff0eda 0x7ae03c88bd154e)) (q (w 0x1db63af80610005 0x4744b8859513bd 0x24e447f8aa712a6 0x1db41a9459583d6) (w 0x144df81eb0b2a 0x1e445e8aa712a6 0x237c1a6811d0ebe 0x47617a8e3880f3))) (q (q (w 0xbf20f5c271051d 0x364a2cac72901f2 0x46c56348bd8ca6 0x23fe33a8a0691bf) (w 0xea444cd9d1111 0x2cfc53f4939945a 0x25a4a9c1c3045e 0x5a24b8c2cb0582)) (q (w 0x1c641f786331452 0x275e37f8d3e937f 0x3d024edc499112d 0x2e6c2a685551dce) (w 0x277e19f88aa8a9b 0x114a4bfc36b12fd 0x1cf40c244539b06 0x1204242861c9453))))) (q (q (q (q (w 0x2a7e02d899c945b 0x13c2553c2d51705 0x28b255fc4830902 0x2b0e2788ac18dee) (w 0x120423f863b17d5 0x2b3e2a98c94958b 0x2672568c63f17d5 0x3440c4ad39a36)) (q (w 0x325256ac017002a 0x11dc6824aeb8a92 0x145628a807895ef 0x1e23d5c7ab00f1) (w 0x15ac03c47ad8f5a 0x145e28b80788ad7 0x1e23d9c7b300f1 0x15cc03c45bf8b7e))) (q (q (w 0x7460e880788ae7 0x1e20e6c1cd00f1 0x1e9c03c456d8ada 0x125e24b80788f4f) (w 0x1e22b7c56f00f1 0x15a403c45718ae2 0x126e24d80788ad3 0x1e22e1c5c300f1)) (q (w 0x167c03c45a38b46 0x16862d080788b3f 0x1e22d3c5a700f1 0x171403c45c18b82) (w 0x127e24f80788b8b 0x1e2250c4a100f1 0x171c03c45cd8b9a 0x129625280788b8f)))) (q (q (q (w 0x1e22e7c5cf00f1 0x146c03c45c98b92 0x143e28780788a37 0x1e2288c51100f1) (w 0x75c03c45098a12 0x157e2af807883af 0x1e22e5c5cb00f1 0x158c03c45618ac2)) (q (w 0x16762ce80788ac7 0x1e20e3c1c700f1 0x70403c41c5838a 0x7660ec80788383) (w 0x1e20eac1d500f1 0x174403c45db8bb6 0x17562ea80788ba3 0x1e22ebc5d700f1))) (q (q (w 0x176403c45d38ba6 0x16b62d985ac80f3 0x129a2d7c5b30b5d 0x16cc25544a78b66) (w 0x12a62d984a88957 0x1eea2ecc5b30f79 0x16cc29147bb8b66 0x15f62d9857c8a47)) (q (w 0x14920eec5b303b9 0x16cc28e45258b66 0x1ee62d987b88a3b 0x38922d9c5b30f69) (w 0x146472447b58ad6 0x2bf63278bba8f7b 0x185a0b7c08b02dd 0x12643f846178f52)))))) (q (q (q (q (q (w 0x74e0e98a188933 0xb9a3f8c653154d 0x1046d142e7889a 0x28660c58f628083) (w 0x1bb2553c36b1ead 0x2c0604b82c90c82 0x146428a87fb1169 0x1ec1a88b249607)) (q (w 0x10fc21c80830102 0x168c5ed4b058882 0x120423f8ad0960f 0x120c560848c9613) (w 0x2c4624f86ee9583 0x2b0e24184811585 0x32ba560c63d1581 0x174258ac72d0b46))) (q (q (w 0x109a58bc5d5017a 0x157c40c8ad505da 0x138408080ed0ad2 0x21c5714b1989ce) (w 0x8543234ae3880e 0x2c661e58b189637 0x1ad458fc43b1371 0x2b0a560cac1160a)) (q (w 0xafc48a4ac38c7e 0x13dc21d810f1372 0x2b044d48ac39586 0x268445a8989080a) (w 0x120428485170a2a 0x2c964d88b050906 0x104c2568b191371 0x120423f84f10876)))) (q (q (q (w 0x2c663948b050906 0x1742593cb250c7e 0x33a2598c49b0ad2 0x32bc58f4b33897a) (w 0x17b4599855f15aa 0x20403d8b270152 0x110421f84390106 0x26c43948b051662)) (q (w 0x2c9e4c489a9164a 0x18b44d6879b163d 0x1e42af8ad5147e 0x2c9c1d4849f0ba2) (w 0x2c144d88b251662 0x28b62ef8a2c964f 0x26a45938b338c72 0x2cfe582843a964f))) (q (q (w 0x1744587855f15a9 0x2cc424f83e70c9a 0x2c9c39289b1164a 0xa9c4d282689683) (w 0x1b9c56f8e9d0432 0x1d4c3cd86730c9e 0x8662f486870d6e 0x2c7a4d2c2151c2d)) (q (w 0x2c9c4d88b050432 0x7e436f8ade8433 0x2804272814d0c9e 0x12fc2af85d50ba2) (w 0x1c945a0821915aa 0x26c45928b31164e 0x8b431e86228433 0x3b46958819043a))))) (q (q (q (q (w 0x12044e5810101f2 0x188e10a840b090a 0x142427c8ac11341 0x193c31146df8816) (w 0x1382311c2190dbe 0x2e7a270c5370a7a 0x138456a856914ce 0x14541f3864d161e)) (q (w 0x188c4c446df8e4a 0x188e4d882190dbe 0x43c4dc8c7b1229 0x120427b843b020a) (w 0x192236fcb050906 0x26e42d38a2d139e 0x188c4d4849f167e 0x2c6248ac9b10432))) (q (q (w 0x26a448a89891666 0x262248ac9a10c46 0x145427c88b51586 0x12044d089150a2e) (w 0x188c4d48b050906 0x26e227cc9b10432 0x86427c85a3167e 0x1bb4120833489f3)) (q (w 0x25c2d08ad4922b 0xf8448a86410c5a 0x864794842d086a 0x176a48ac49f0a2a) (w 0x13840ce8ad50ad2 0x864031841f012e 0x2824500419d8a2a 0x1e3c29b853d0b42)))) (q (q (q (w 0x864320819d086e 0x245424f85150e52 0x6743c78436883f 0x1bb44e782c70b42) (w 0x14543948219083e 0x2c7a0cec915093e 0x18b437689cf0b4e 0x26c44c4849f033a)) (q (w 0x13e431b863f0c72 0x86431189a9160a 0x109c0438a86833b 0x1e9c4d84219897a) (w 0x67420fcb3f1372 0xbbc1768818833b 0x86420286b4884f 0x2624392863d1362))) (q (q (w 0x26e4213841307ce 0xf9c1f78989167e 0x866240847f0796 0x12b425e84f11341) (w 0x152446b80ff09d2 0x120c240847f0b6e 0x1c9410c8427833a 0x138639484268433)) (q (w 0x268427284ad157d 0x235c362841d01fe 0x152404783a910fe 0x104c2db89b91312) (w 0x120423f8b331ba6 0x26d40ce8483090a 0xf2c10c89a9160a 0x25e220ec72909c2))))))) (q (q (q (q (q (q (w 0x12fc1e3878f0c5a 0x12b61f4870d0982 0xd1c2728b031295 0x1ca42a488d701fe) (w 0x18e44c484ad192a 0x67420e86370c7e 0x107627082191352 0x100c36185390f1d)) (q (w 0x10744d844ad8bda 0x1c0c2568994883b 0x26c459984ad8a16 0x109c20e82191352) (w 0x28ea27cc41d0e06 0x14e60ce851915d6 0x22d43fd86df1295 0x2ccc2f788190a72))) (q (q (w 0x13e44d084e107d2 0x1c0c10c89a9033a 0xf2c209419d883a 0x6744c4863f084e) (w 0x8644d4841d0e06 0x20620cec48108fe 0x2b3c4ce421981ea 0x107658289b5033a)) (q (w 0x854565441f883e 0x120c0ce8ad2884f 0xf9456a44e18902 0x13f426184c5078e) (w 0x2cfc4dc864b0b46 0x1914116841d0a1e 0x138405485ed0806 0x10e4041808100f6)))) (q (q (q (w 0x2a62038441087e 0x23c35a8aad106d 0x183459f89b91362 0x107c2818215166e) (w 0x2a4393819d010e 0x674584899c8153 0x1d921f2c0a91352 0x273c33a86b90e6e)) (q (w 0x2c144da8649112e 0xf944c48b1f083e 0x107424f43e5960a 0x2b444c443e587ca) (w 0x2674240847f07ca 0x2a605489a9033a 0x26c2068c0d105f9 0x127c4d840a98152))) (q (q (w 0xdc014842f07cb 0x252c1a389ab0206 0x13f445a8705000a 0x267439a88f917b6) (w 0x1e2014c50f033a 0x107c38280d107ca 0xa42878de909fe 0x13f43968b1e8053)) (q (w 0xa62878b050052 0x1cb427e84c513d1 0x40e582843b1372 0x862014c50f0052) (w 0xba40918f1d151e 0x76403c42198e6a 0x8bc05743e58942 0xf94201c9d9136e))))) (q (q (q (q (w 0x86445a80051296 0x2674174873511f2 0x866287841f033a 0x4b424b81c700f1) (w 0x1d4c3aa850115aa 0x2cfc4dc87990e26 0x10ee10c850f083e 0x56c1db812106b1)) (q (w 0x486287806503ae 0x49c04b86bd1361 0x1e6c21d87130a02 0x2cfc4dc872d0f32) (w 0x107c28783e50242 0x48447b8b1e8243 0x143c20f8b0507ca 0x49e0ce8a9e8243))) (q (q (w 0xf8c20d85810ba1 0xbb42f58c8b0c22 0x954152823913f6 0x1c9c10a865114b6) (w 0xa4287841f160a 0x1445a80650432 0x26e4054819d133a 0xa6090894b024e)) (q (w 0x3232090cb330151 0x20403d81210052 0x110421f84390106 0x5740bf88d68053) (w 0x40c02680d10baa 0x2f6c27f8de9082e 0x11fc00288b50a22 0x18f4022841f0902)))) (q (q (q (w 0x26245628c8d0e4e 0x2040ce899d0052 0x1ec0418439087e 0x1dca081c0a90882) (w 0x121424089b11a4e 0x2a45628c8d0c7a 0x10fc040819d133a 0x110403d80830872)) (q (w 0xa44c481031296 0xa42d18b1e8053 0x6744ce847b160a 0xa620e84810906) (w 0x239c03dc5530cb5 0x2f9404b80b503f2 0xd140df83490666 0x37043d482d51806))) (q (q (w 0x1ec4f7408185d2 0x2041a283490666 0x36454a89ee8107 0x20c1a48727065a) (w 0xd1c46540818102 0x85453640818102 0x1e4443788e48107 0x11cc26c8e990e3a)) (q (w 0xec41a38611166e 0xbb454d85eb15be 0xdfc3fa8bf70472 0x85439388f70702) (w 0x19c400288a68153 0x23ba05ac0f1069a 0x332a081c8a7000a 0x186418541218c9e)))))) (q (q (q (q (q (w 0x12bc08786fd09ea 0x150c2a2871c824f 0x1be4181813482ff 0x2ea4075844a833b) (w 0xd4327820911ca 0x17d460c81690c16 0x1c4c48b84e90e22 0x1c7c3a6874f1cba)) (q (w 0x5c006845a837f 0x112a10ccc15002a 0x2dfa181c20b01da 0x1c440df8b5300b6) (w 0x33e44e243458692 0x6fe38881bf068a 0x10121a2c2331205 0xf8e4ab823316aa))) (q (q (w 0x28c21f2c34b11c9 0xa4594441d8052 0x10e601487ca883f 0x1f6a21dc0291051) (w 0xa4042443f8052 0x110601487dc810b 0x20ba22dc0290f9d 0xa4416447b8052)) (q (w 0x120601487c888ff 0x111a241c0290f7d 0xa441544478052 0x125e0148684890b) (w 0x30da270c02914a5 0xa40dd44f98052 0xdce01483728377 0x338229cc0291991)))) (q (q (q (w 0xa4065453d8052 0x150e01487d68197 0x34e22a2c0291a69 0xa43fc45818052) (w 0x18660148e428b43 0x34522f0c0290bc1 0xa478546238052 0x192e0148d188c93)) (q (w 0x280a08cc0290231 0xa47a0465b8052 0x1a160148f4c8ce3 0x3e0a361c0291a5d) (w 0xa47c446df8052 0x1a36014868c8df3 0x3e123c8c0291421 0xa428247bf8052))) (q (q (w 0x179601485e48a0b 0x1ffa12bc02904ad 0xa419247c98052 0x1f2e0148826864b) (w 0x1532231c02908c5 0xa4229454d8052 0x6fe10a81be8053 0x14a04fc09f0375)) (q (w 0x207c21d40538fce 0x29ba229c3db0377 0x18b400847cf8c56 0xba4204871c8023) (w 0x12fc2af896e8faf 0x7640e38b008fb7 0x15042d747dd8f66 0x11a432c84968fcf))))) (q (q (q (q (w 0x1ac642786b0892f 0x25821a2c4090689 0x1bb23fac6870d26 0x169c3c987f9939e) (w 0x146c0ea80788f27 0x25c0fa80571172 0x1ba23fdc49f139e 0x1e623c4c6ef0f12)) (q (w 0x2c423ffc72d0b46 0x29412b48198ca6 0xb7c1ab8933074a 0x20a639f8768904f) (w 0x289a415ccaf12c1 0x1e22e7c4a50b9e 0x127c21a482d894a 0x21be33f8afe905f))) (q (q (w 0x140c52d8a89166d 0x21fe04382150e4e 0x225e4e387a11389 0x2e1c1d285b50df1) (w 0x6fc63948b59736 0x71c0ec809691af 0x76628785d0838f 0x13f247cce951171)) (q (w 0xd3446d49158b46 0xaae1ad82aa922f 0x93a4a5c6bd012d 0x834119857b059a) (w 0x1904047839892df 0x1d543a989608733 0x23c1d489db146a 0x262661089c692f3)))) (q (q (q (w 0x1514088c11109e9 0x1d946c186f30e7a 0x18e42ef867f0bf2 0xf542fe454587fa) (w 0xd1c46d499d8402 0x1cfc2f189349343 0x262433f89a98eca 0x27044c4c91711f6)) (q (w 0x26d61748eb89363 0x20aa4dcc1b51b51 0x330c44d482b8ade 0x276604786b5003a) (w 0x1d5435c872b0d8d 0x2e7c4ec868712c2 0x1b1e4d880870e4e 0x226c372846b0371))) (q (q (w 0x21c00e872712f2 0x24720dcc08f1362 0x26c43e689c70e4e 0x253c36384048e57) (w 0x1ad404780571cfe 0x1f3448b872b1392 0x1c9c10a88170fea 0x8544d8491d9362)) (q (w 0x1b1c57d89c892f3 0x1aec33a8349138e 0x1b1e4d8872712f2 0x2cda4ecc59f0f9d) (w 0x25e416a86c710b2 0x26c4043801d0e4e 0x1fd2363c91d1172 0x23c0dc84051cfe)))))))) (q (q (q (q (q (q (q (w 0x1b1c4d886b50c56 0x1b1e0e6815c8373 0x6e60dc872b1391 0x2084565822d10c5) (w 0x21c39382151576 0x26c448e88b90372 0x1a4461789c68373 0x22d44e3472b9362)) (q (w 0xcb448c83631842 0xfcc4b080370a4e 0x183c70b86cb08d6 0x23ec4b482150c9e) (w 0x1cac3bb8727122e 0x20864a781b91362 0x127c5108acb1171 0x1ff470b88630d96))) (q (q (w 0x6e43bb8727042a 0x26c4410864d15be 0x178c49a835d0e56 0xacc5c946cb929e) (w 0x30bc395c60d0dce 0x854327877305aa 0xd244e387270eee 0x2812365c9b10d96)) (q (w 0xedc1c080a90706 0x2a610a864f05aa 0x1ff617f875f0005 0x271c19e83971269) (w 0x1b2c4e489170ffa 0x24d23fec9a1129e 0x178e44285e3104e 0x218a410c9a1129e)))) (q (q (q (w 0x29ac565860f03b6 0x1a4439382150c9e 0x22e441089c703b7 0xbfc0dc89b10ffa) (w 0x15842d1882a8ffb 0x41c29248218e5a 0x2f8c1c981a501ba 0x1c5c2be86bd0a6e)) (q (w 0x76c3078af7146a 0x208410a864f19f2 0x6fc1018351067a 0x26840dc89b10d22) (w 0x1ff44de872d05fe 0x384206ec6cb1392 0x1f2c39e847b0f7e 0x33cc6ac809908b6))) (q (q (w 0x24d43ab81670716 0x41e4428969104e 0x27243fe89bd0e5a 0x253c48b88fb0d96) (w 0x16ac06e89c71342 0x1b2c4e487fd137a 0x1e641c6810683b7 0x221441389350eae)) (q (w 0x26844a7891711f6 0x27243fe89bd0e5a 0x76c06e89c70d96 0x144400188b8820f) (w 0x18320edc9c705fe 0x130c26287f50162 0x393a292c7270e2e 0x11c63fa896108e2))))) (q (q (q (q (w 0x11c473f86bd0ff5 0x127c03c85d10332 0x149427e8501008a 0x76c39685a3195e) (w 0x26f406e81071362 0x27244d0894f0ffa 0x193c48b81b90d96 0x193c4d840dd9362)) (q (w 0x182c23586e4820f 0x1fd408384d68373 0x26c439387110eaa 0x23e2083c6cb1392) (w 0x245c3af80571436 0x246436589c905d2 0x26c44d0894f01ba 0x269c5f1896083b7))) (q (q (w 0x1adc10a8a1b15ee 0x37448c872f146a 0x271c10189a1020e 0x26c436589c903b6) (w 0x26a206ec9b10c9e 0x37434889c70cea 0xa9405d40dd9362 0x216443f815d1aee)) (q (w 0x854308802d006e 0x2ee39380870a06 0x2712083c1d1012d 0xfcc31340dd81ba) (w 0x18f468341db889e 0x21ac08d892c854b 0x1c842b5877487e7 0x109e393842688e3)))) (q (q (q (w 0x38c7808f49012d 0x46c55244d78236 0xd1c474450181ca 0xbb458e884a8a4b) (w 0x1c9c07c82fd0e32 0x212a2bec427042a 0x16ae043822d1576 0x27c449982d512b9)) (q (w 0x216415c8233124e 0x2cdc78a82eb1286 0x21c213887f0b56 0x85439385030afa) (w 0x94416382388afb 0x2c02c88590ef2 0xbf2005c2150e4e 0x2c42582ed031e))) (q (q (w 0x15f421382150e4e 0x38c20c7c9f116ae 0x2de4474423988fe 0x1e420c7c18f13ce) (w 0x8cc35f457d83fe 0x63c03e45ab8af6 0x1a0433c857c831f 0x8cc6ec88a28afb)) (q (w 0x8c455b460b85d2 0x194c24f84368c4f 0x1b1e07886c68d23 0x64c14f8af90829) (w 0x2e8c6ef861d15e6 0xff42ef83d10b4a 0x1496292895c8d97 0x95a3facc4d13e5)))))) (q (q (q (q (q (w 0xb7c1ab83a50366 0x250a3fdc8c71142 0x63c3fd87fd9026 0x1fee292807d124e) (w 0x100a2e7c7b30b9d 0x3fc47444038e6a 0x144e487291356 0x1fec0c788c70a4a)) (q (w 0x19fc50387fc831f 0x8544f3820d1212 0xfd203ec07d031e 0x3b450084e90a2a) (w 0x63e39480090026 0x273c4b887311b85 0x238c6ec84c10552 0x22041a2850310be))) (q (q (w 0x2a4a154c4090466 0x1944cd45258ca2 0x1ff61778e688ff7 0x4ea409c7b314c1) (w 0x112a04fc139013e 0xeda09dc0ed0202 0x1ac2410c7b303ae 0x1d0427883ff1046)) (q (w 0x162c56487850de6 0x26c04e85ba8d63 0x10642328810813b 0xcd431b86b11ac2) (w 0x16dc10e86ab07f6 0x1bcc278861b0922 0x44c5778307053e 0x3bcc3c2874113ee)))) (q (q (q (w 0x2b243a18d8909da 0x411246b18b16 0x2014232841900a2 0x21413b86230fa2) (w 0x18dc2db86b1087e 0xfec30d83350922 0xc1c278821d053e 0x1bcc3a187410d56)) (q (w 0x2b243c28aef0226 0x13b46c48ef313ee 0x27ba000cf930b16 0x14640ae422586a2) (w 0x19452f427780ca 0x10fe2ae85b88833 0x70a14dc5490535 0x334c49442c5858a))) (q (q (w 0x12441998b0c8923 0x41b583630923 0x13c620685b68003 0x1682311c49f0dc9) (w 0x1e043578a19014a 0xd8c2978a4b074a 0x168639c886111a2 0x2ba42ba85910195)) (q (w 0x1684248836b05be 0x45cd8afb08d2 0x239c39c813311a2 0x1ac628d8bd68b43) (w 0x61a3e8c3490b41 0x2334324874505be 0x4cc430833d18b6 0x16843e888cf06c6))))) (q (q (q (q (w 0x43c1b845a18002 0x12421b8c5a1114a 0x1684452810f15d2 0xc3430d852e8c93) (w 0x19241b18d4719ca 0x1684452810f11a2 0x16c21b8c37111ce 0x113424d85d70352)) (q (w 0x186e24f85da8b43 0x127c29046498a2a 0x1723e8c5d70baa 0x343a408c7210e3e) (w 0x66c04b482b81ce 0x217e263805a8337 0x131c5a981bf00b9 0x13041e348a1800a))) (q (q (w 0x7540e280969147 0x85c1f78424838b 0x194452744258e4a 0x12f43968914916b) (w 0xad46b648f98a12 0x238c4b1840500be 0x255c1f9834510d6 0x245673a863d10d7)) (q (w 0x29fc00c8efd11c9 0x2ac40918b5505e6 0xf944f749178466 0x7f410789050302) (w 0xbcc00c8059049a 0x278c490823305ea 0x245448b840512ae 0x3b5c1264915932e)))) (q (q (q (w 0x1a8418e805f0236 0x10241198921122a 0x254c02f8a26863b 0x21cc18e46a1849a) (w 0x239a18ec9211272 0x21ce06c8a951d96 0x2456410851b008d 0x2b5c2d985171389)) (q (w 0x1e7c25f85ac922f 0x1d9463c491d8e3a 0x1cdc3a9875512d6 0x145c2d9891d0e26) (w 0x8bc18a89a3138a 0x47c0a58145049a 0x1dbc3038601122e 0x36641da831d0cea))) (q (q (w 0x180632782e90762 0xff409a86f709e9 0x4147b789990c0f 0x1c9421289468def) (w 0x1dbe29b85ac884b 0x17a42d9835f0f3d 0x184c3b7831f0e22 0x145c392842509b6)) (q (w 0x22541178315138a 0x47c0a58145049a 0xed4449831d0236 0x193c17483b11b32) (w 0x137428e41458c02 0x2fd412287b102a6 0x51418d8317122e 0x3664449864f0c02))))))) (q (q (q (q (q (q (w 0x2a920a2c2e90762 0x51412a814b029e 0x3cbc4254145876a 0x39c0a7c85b1072) (w 0x145c55280f7063f 0xec45428d99063a 0x245a212c2e915ae 0x109428e88210f62)) (q (w 0xba41d88d99076a 0x377c79789e6884b 0x266c54e88f489bb 0x1bdc46e84dd1326) (w 0x1e740a7806b00da 0x25c60187af0dc2 0x8bc1158915008e 0x52c1268255043a))) (q (q (w 0x514212811b023e 0xed418e88930266 0x1b617483b11b32 0x3bf438684d70031) (w 0x41453f831b150a 0xc741fe8ba311ca 0x265c0a2cd9913a2 0x1b4263851d1042)) (q (w 0xba41d88d99076a 0xec61f285b280db 0x46c472806b0031 0xec474a8ad70f3a) (w 0x10ac45e824d0456 0x1b4032851b1b26 0x1ae44982e9076a 0x1b60228d7d063d)))) (q (q (q (w 0xed628e831f81ee 0x1ec21f2cebd1c09 0x1ecc4f744259e5e 0x265a212c4251e5e) (w 0x109621289990f5e 0x3dbc1a587af11c9 0x13761ce87f5084a 0x281c29488070f7d)) (q (w 0x32c43b384f70446 0x250c12f873f1212 0xff40f0826303f6 0x27544c2899b1096) (w 0x13944e242638522 0x1d9c3d98549028a 0xa4639c831d1e5e 0x97c47a8a9d148d))) (q (q (w 0x1c34148883903f6 0x4cc03584dd04c6 0x50c37f811f012e 0x1c2c18b81050236) (w 0x17c74a89b7110e 0x18dc126806500b2 0xba455883b3049e 0x2742148c2ff063a)) (q (w 0x23f454e89cd0c9e 0xa4442d81fb04be 0x47c04b84dd04c6 0xc5c38581050236) (w 0x17c74a89b7110e 0x93431b806500b2 0xbfc1d9824f1562 0x97e174831d0266))))) (q (q (q (q (w 0x70c55982f702ad 0x259c37089d084c7 0x25c42d8255005e 0x47c091814306b2) (w 0x98c0e1822b0236 0xbe035825f045e 0x19402f8403131d 0x10bc1d884a08523)) (q (w 0x100c42d43b1806e 0x56c6c6850100be 0x8ac03582e9005e 0xbe12f822f0386) (w 0x1ecc0a2882b1389 0x98c11582e91e5e 0x17c4db802f063a 0x8bc0e1806b02b6))) (q (q (w 0x38c46a414584be 0x363403281451072 0x98c0e1822b02b6 0x516035825f045e) (w 0x128441c80ef1da9 0x2d742c185490ba6 0x3646588af50916 0xec2077c11b020a)) (q (w 0x3bc4c68863117a 0x12c3bb822b043a 0x46c18e802f09da 0x95431b81c3012e) (w 0x5140a1811f06b2 0x1ac12f822f04c6 0x20e42518ba881df 0xf0c22b84550896)))) (q (q (q (w 0x3ba1d9c4ed0096 0x8ac18e83b301ee 0x1ac131811b005e 0x8bc0a2811f012e) (w 0xff465840ef84be 0xd6412a863701de 0x514082811f0286 0x8bc131821d005e)) (q (w 0xbe18e806b04be 0x272470286cb13cd 0x212c4db888701ce 0x56c6c6805f048a) (w 0x181c01f810515ae 0x874174840b0c7a 0x8bc13181c30456 0xbc18e806b04be))) (q (q (w 0x2b5c3fd815a807f 0x12c1d8884a81df 0x21cc4e2414589da 0x5143d587a51056) (w 0x46c18e822b117a 0x50c08f8359012e 0x70c017803f01de 0x97c117826305d2)) (q (w 0x2a544cc414580d6 0x3dc3d587a5131a 0x46c0a288391336 0x8ac174803f01de) (w 0x8bc13180d90386 0xfe017806b04be 0x3be3d4878b13a1 0x5160918a550805)))))) (q (q (q (q (q (w 0xbc01f80ef13a9 0x8bc0e181450096 0xc74174806b04be 0x3a541bf8b2a805f) (w 0x254a01fc02f05d2 0xd2c765406b858a 0x3abc1da815a81df 0x8ac4db831100be)) (q (w 0x27c416a86a1076e 0x1ac01f802f063a 0xb547578a26828b 0x3cbc0a789970236) (w 0x1ac01f802f063a 0x25a0a2c4ed028a 0x53e08f83111656 0xc7c0a2805902a6))) (q (q (w 0xfc18e822f0456 0x28720a2c02f00d6 0x1a84122c359075a 0xbc0a7425f805e) (w 0x97a0a7c25f045e 0x14746bc4145828a 0x2cac1db8e6b0482 0x53c12f806b005e)) (q (w 0x17c28e815a858b 0x1ac0a282c5136e 0x24fa0a2c4ed029e 0xeb40b189f11852) (w 0x58e1aa89b706ee 0x1aa4162c0ef11c9 0xedc16a89f1138a 0x56c0a9851902c6)))) (q (q (q (w 0x1ac01f814500ca 0x53c12f822b005e 0x146c0ad4145863a 0x904513416380ca) (w 0x97c035802f00be 0x1bfc38583e48483 0x265c6ef89e28763 0xc6c16a82430762)) (q (w 0x16821d8c21d076e 0x238203bc07708f2 0xec41d68255179a 0x56c0a281630a2e) (w 0x54c6ef802f05d2 0xc74035814f0482 0x621d9c25f043a 0x5f407181d30b9e))) (q (q (w 0x26dc115822f1dfa 0x58c28b83b1075a 0x9040a9815b028a 0xc74174825f029e) (w 0x23841dac02f00d6 0xec41d682550c9e 0x56c0a281630a2e 0xba412f814f02a6)) (q (w 0x904017806b063a 0xeb46ef88d4875b 0x53c0a28163043a 0xed4035831d04be) (w 0xeb41d98996875b 0x1ac0a7814502c6 0x2dbc06e4145876a 0x3bc47043ad9d9a))))) (q (q (q (q (w 0x14741d689c1152a 0xeb602280d9063e 0x5142888ec911b9 0x53c120815b02a6) (w 0xec6035825f0456 0x263454a80ef11a9 0x3641d8831f075a 0x954327831306aa)) (q (w 0x54c16a88bd076e 0x8ac0a7824102b6 0xfc017806b04be 0xbe01f807d063a) (w 0x14444e28a950589 0x56c12f822b101e 0x53c120815301b2 0xfe18e802f00d6))) (q (q (w 0x1ae07380f710b5 0xbc0a2803f13a1 0x17c4db8316805f 0x1da01fc02f047a) (w 0x173c3ce828b02fa 0xfc0a980350f66 0xb4c0178a7f0386 0x70c0a940ef936e)) (q (w 0x29fc52640f794fe 0x53e6148516828b 0x5f608d80e701ed 0x20e2120c207005d) (w 0x26340be82410426 0x145c0ae425f805e 0xa7c359428b83ae 0xb4e109802e858b)))) (q (q (q (w 0x176a189cf2f0639 0x1ecc4db84a517d2 0x81410480471042 0x75c0178249063a) (w 0x1ecc41689b6863f 0x16c400c81d71042 0x35e4079831f08aa 0xc4c0eb85170516)) (q (w 0x1146be802f0492 0xc4e3bb817d063a 0x2a744e9834b11b9 0x81410488fd139a) (w 0x97c017831310b6 0x5f418e80451afa 0x16b40eb431385a6 0xdfc43e8bdf076e))) (q (q (w 0x21f400c431f8e5e 0xb4c18982411096 0x3bc4e242d382fa 0x70c4e4815b1e5e) (w 0x29fc18b8ad7137a 0xc7417a811b16aa 0x129403b81d28627 0x1ecc4e389b70696)) (q (w 0x3cbc54e81d71042 0x11c4de887d1392 0x82455888fb1382 0xc7443181f3040a) (w 0x1de017823f0492 0x5744db85cf0f39 0x26f479781d71042 0x3dc43e81231392))))))))) (q (q (q (q (q (q (q (q (w 0x85c01a8031008e 0x97c169831300ee 0xbc11f8249063a 0x10bc23684aa80ef) (w 0x14643de828b1566 0x12c01c8035138a 0x92656c807683a7 0x92412fc519116d)) (q (w 0xd6455e407780ee 0x14645858d791376 0x12c0be8a7d0386 0x181a124c31d101e) (w 0x94c41c885b043a 0x35e40828359157a 0x203c53e81c3028a 0xb4e124817d063a))) (q (q (w 0x1cbc56b835f08f9 0x3dc036887d06fe 0x20e42d68607020a 0x203c42d845508ae) (w 0x3da036c17d063a 0x1b408f831385f6 0x29f40178253043a 0x1b612482d30a2e)) (q (w 0x5f403682d50031 0xb4e1be8a1c80db 0xbc0f782451579 0x91654e842483df) (w 0xd2e47a89931336 0x1ebc4e843ad8c0e 0x273447e8a9d13a6 0x36021d6c3ad13aa)))) (q (q (q (w 0x16b41af879f0e02 0x129c226844f08da 0xc5459583ad10fa 0x94c4b3821d0622) (w 0x41408f8359012e 0xc410780f70516 0x28540368217006a 0xc74407817d0492)) (q (w 0x7bc53e81c3005e 0x147425181d280db 0x259c1888b2b0b9a 0xd6404b804b04a6) (w 0x3dc131811f0246 0xc7401c80350062 0x1b453e81c3005e 0x38c46d417d80ee))) (q (q (w 0x5f4431811b01ee 0x1b603b81ef00da 0xba03bced311d1 0x128c28e40e38626) (w 0xc44b3417d9042 0x216c30388388063 0x8742198263006a 0x46c50a8105047e)) (q (w 0xc74091804b0456 0x70e017822f01c6 0x70c0be82130031 0xc4450a80970096) (w 0x38c08d811f0246 0xc74117822b0476 0x38e03684c7005e 0x202c61480ef0031))))) (q (q (q (q (w 0xd541bf83771096 0x62077c85b062e 0xff40bec8390ca6 0xc7407781051746) (w 0xb4c1ac825300da 0x11a077c85b01c6 0xc4215851d094a 0x2d6c4f74031842e)) (q (w 0x27444f181810916 0xedc28e8653120a 0x41401889b7122a 0x85c01a820f01ee) (w 0xc7401781fd01de 0x94c31b806d098e 0x224c07182d306b2 0x20e2018c2410a02))) (q (q (w 0x94c18e8651175a 0x41407182d306b2 0x1b401780350236 0x2144704817c81df) (w 0x1b40fe885b01de 0x38c169835904a6 0xd40a2811b063a 0xbc01881d702ba)) (q (w 0x122c4cd40ef8482 0x5f47978b6682fb 0xcdc03b417d91ba 0xdec08582b704de) (w 0x16f42a988e680ef 0x83c03b831f0f4a 0x12ac226844f0896 0x94c023842f091e)))) (q (q (q (w 0x12c07182d306b2 0x285403680ef063a 0xbc0a2811b0482 0x5740e581ad04c6) (w 0x5f2023c0311566 0x7f402387f110fa 0x414071831d005e 0x72c03680ef028a)) (q (w 0x215a023c03102ba 0x72c0238077842e 0x51408d802f02ba 0xc7a023c2410062) (w 0x2db442588d30f4a 0x115442d84af0916 0x90402380d9006a 0x514082811b01de))) (q (q (w 0xd64036802f0062 0x16ba018c0e305a6 0xd4288837f08aa 0xc5c547871b0a0e) (w 0x2d5402280f7028a 0x1c09187351562 0xc7407182d30062 0x275c6f74007805e)) (q (w 0xadc431828704de 0xff468986ab1746 0x216c22b88390c7a 0xac032831d142a) (w 0x41411e82d3012e 0x50c0a581230236 0x91c01f805f136e 0x23ea015c02f000e)))))) (q (q (q (q (q (w 0x26f44e089c9048a 0x344c1fe834a8063 0xa4470489cc806b 0xadc35581fd006a) (w 0x1bfc760803103e2 0x92c056870d0296 0x8f416980971b82 0xac0f982050412)) (q (w 0x51c02f89b7076e 0x48c0a1802f048e 0x1c032803f020a 0xac1048a37063a) (w 0xc74017800700ca 0xe1c70b826c800f 0x47c6ec83170dfe 0x9fc15189cf059a))) (q (q (w 0xbcc11582091092 0x16421388388057 0x109c4c9402f8056 0x2352018c63d0c72) (w 0x273c163811f1dfa 0xac018883910b2 0x18f431c89971326 0x81c12840318c6e)) (q (w 0x3a5403e40358456 0x95439482d700ba 0x2c10980f50b2e 0x252409980351072) (w 0x17201fc2e9000e 0x81c023c99b0b2a 0x17c01788391d2a 0x4cc174803f00b2)))) (q (q (q (w 0x11a017c0071292 0x4cc02f824b1d2a 0xfe17480071292 0x187a023cf0111a9) (w 0xc444c78af514ae 0x3a5402381050246 0x263402e821d00fa 0x1bfc38087291db6)) (q (w 0x2524018813305fa 0x3b6a036c2e9000e 0x20e403e822b0e5e 0x1b407c80f500ba) (w 0x177c00389490266 0x193c01f82e9148e 0x3a52017c9ff005e 0xfe179887905ae))) (q (q (w 0x3a52017c02f132d 0xb04447406d85e6 0x3d43938596815b 0x3be43a88d481c7) (w 0x145c0ba804703b9 0x298c0a98159032e 0x46c17a800701ce 0x3940774047805e)) (q (w 0x4cc023805d1336 0xbc0038949084e 0x145c4c18f2a808f 0x203c45b898f02a2) (w 0x3a544cd842700ba 0x2524099804700be 0xbe01782f5000e 0x16402f806d10b5))))) (q (q (q (q (w 0x1b62888b06808f 0xcb407c805b1379 0x3be00389510e4e 0x23f44e68a9d13a5) (w 0x27541a680ef06a2 0x2fc6d940ef91ba 0x3b2443a40bf9b5e 0x38c213885a81ef)) (q (w 0x11c76d89d08217 0x4c179822b0412 0x42e077872f0216 0xabc251804b0465) (w 0x274407782e91d2a 0x22454689d08287 0x9520a2c0ef1d2a 0x2244e889cf1dba))) (q (q (w 0xb5c4e8414780be 0x3bc74a805f157a 0x199c0bf817082a3 0x14743c48a630e52) (w 0x21d40a981d5017a 0x237c7a180e50636 0x17c397885b0236 0x3a5404489d1139e)) (q (w 0x240a3415981de 0x3a54085815102b2 0xba40a2c14501de 0x3dc07741438286) (w 0x26ac07a888281ef 0x274c36c874b1596 0x3bc17f8b4b0cfe 0x54639489aa828f)))) (q (q (q (w 0x8fc0a389bd00d6 0xfa0acc98f0456 0x3bc397811d1dba 0x216c035866c82fb) (w 0x194c0ac811d02fa 0x27340a189d10af6 0x1ae077872f0216 0x26f470481fd028d)) (q (w 0x27340ac817d00d6 0x194c4c7857b0216 0x2372035c14313a2 0x1ae03588fd069a) (w 0xc4413886e11885 0xfac77e833f0182 0x954056872f142e 0x2374166828f049a))) (q (q (w 0x187c2fc86ab0cea 0x93401885df043a 0x3bc166803b117a 0xcc1e5810b139a) (w 0x3bc02389d100d6 0x1ac50a83c311fa 0x11cc03981ea8063 0x35fc1fc403b889e)) (q (w 0xea039c00907ea 0x17c1658073041a 0xbd446f811d1d2a 0x3bc39788fd0062) (w 0x2742018c06b0216 0xc6c11f823b0f12 0x11ac239872f0236 0xbd474a805f00e6))))))) (q (q (q (q (q (q (w 0xee035810b01de 0x2742056c0e714c5 0x2b41fb80c193fa 0x1cc22681710076) (w 0x3dc74a8aa900be 0x2417a811b11be 0x26035810b01de 0x30201dc7231c01)) (q (w 0x2240358009142a 0xd4a039c0ef1d2a 0x3be401d89670392 0x90c33683f108d6) (w 0x1c74a8073028a 0x3bc01882730216 0x241e18033006e 0x1e5a004c2e900d6))) (q (q (w 0x1b5c37189a70e2a 0x93439782d71db6 0x11c50a89d104a2 0x3bc3978009023a) (w 0x3b7476d400980d6 0xbcc115804713a2 0x3bc39780090026 0x4e0788f008013)) (q (w 0x15043f38ac702e1 0x135c06b8d6f0342 0x3c742888123098a 0x2554720895a8063) (w 0xc443380e30076 0x144428980451292 0x203c1178f1d129e 0x67c6718ae11dd6)))) (q (q (q (w 0x48c547800705d2 0x22003c0090e6a 0xc3c54040339f2e 0x48c6c68e8503aa) (w 0x2428880330e6a 0x17c0ea815a808f 0x6a40228bda80d7 0x2a0404b816300e7)) (q (w 0x2ac4117823300d6 0x48c28880470d92 0x11e01980090e6a 0x8bc1198073012d) (w 0x19402f86c91562 0x24091815b1b1a 0xe94003406b8066 0x1ac01981ad06aa))) (q (q (w 0x1c4c70089c280d7 0x131439a8123151e 0x1ce004871b0e0a 0x1e0038eab0065) (w 0x1c0d680f502a5 0x1e004812300b2 0x16bc42b8013134d 0x11c547800708aa)) (q (w 0x1cd403985070352 0x1e01980090246 0x2d5411780e50061 0x1c004803305ea) (w 0x1141198ce2800f 0x1cd40358513000e 0x3002003c0090246 0x18ec36540098c72))))) (q (q (q (q (w 0x128c01c8a048027 0x19428d882e8063 0xe623f8d528067 0x1ae38d870d110d) (w 0x1c6418b80d505ed 0x1c2768e95134e 0x174a039c2330812 0x1c9c02e40ad893e)) (q (w 0xba478d40c18e52 0x35e0b781dc81ab 0x12c5d184091a65 0xf2c53440e387f6) (w 0x3be62d88e681cf 0x233207bc7230659 0x222c29f410b9266 0x194c01941438bde))) (q (q (w 0x51659082da8067 0xdf44db83591715 0x1ecc0e383b6828f 0x56e328825482b3) (w 0x2c4a0b1c56b135d 0x12fc4d7416f8aca 0x3bd20b8c5650e9e 0x2342bb417d8982)) (q (w 0x26ac05a88c8811b 0x2d648080830e4e 0x1c2768a8d1209 0x1c43280b50026) (w 0x217c0818909136a 0x2412009c8f511de 0x24244da80b593fa 0x23bc08184c700b6)))) (q (q (q (w 0x1cbc18d811b1dea 0xba4263805b1212 0x146a0c0c8ef0206 0x241c1a989fb0f86) (w 0xe3c680838911da 0x16c48489b50302 0x65e08188ef098e 0x4744da8ef50169)) (q (w 0x16c484872f0206 0xea05ac8ef098e 0x39c21841a185d2 0x2f4119823f0096) (w 0x54c0fe85131202 0x3945658f4301ee 0xc4411581a1108a 0x34040cb8723016a))) (q (q (w 0x26d40c0838f134e 0x40c009805b1212 0x3c7a009c8ef098e 0x127c28a8b1b0096) (w 0x2f63d387fe816b 0x28842b685151425 0x26ac2bf835d040e 0xd4c03080ff1212)) (q (w 0x1ca412f88a711da 0x3d7400988fb11de 0x39e2f5852481cb 0x39207bc49f0ba1) (w 0x18446440e598b6 0x3e452889ea8207 0x1ca417489e905fa 0x1c4c25e84c10e1a)))))) (q (q (q (q (q (w 0x2e1c2c884848303 0x3d74476835d186a 0x18fc3b385ff0656 0xbf40fe88f10bea) (w 0x3e453888fd0e52 0x20c39c88fb05d2 0xba407c872905fa 0x237c77a408391f6)) (q (w 0x20c484806106a6 0x1ca417480f905fa 0x39447a801311f6 0x1864778c5b120e) (w 0x4c47d81031211 0x39619d88c88107 0x1212081c57f09d1 0x1e0451085290cb2))) (q (q (w 0x394476835d170e 0x1ce45cd8afb08d2 0x241c03088a70106 0x23bc478801318b6) (w 0x188414f82228027 0xa641d140618c3a 0x142468b40838542 0x20e04186b281cb)) (q (w 0x65e10e8c010465 0x1e342d382c90dd5 0xbcc72b41a18f52 0x74e3d988188387) (w 0x51e11984cf028d 0xd020f5cdc102b1 0xd1c46441ef8796 0x4e64c801283e3)))) (q (q (q (w 0xba417f808103d5 0x20844da82c88103 0x20616a808083d7 0x23ba0f5c37f03d5) (w 0x252c37341f183e2 0x179c16a8b2b1466 0xb8c6aa41f38f52 0x1cec39e843a841f)) (q (w 0x6ee0dd83dc842f 0x17211dc70719f5 0x1940ad423f800a 0x90607c827682b7) (w 0x4c4758865104d 0x1e2009cc5b120e 0x7c09f4243935a 0x197200fc3db004a))) (q (q (w 0x14543ed42458cbe 0x9263d38b14848f 0x92e25e850909c9 0x7c40098f5d11d9) (w 0x15040d185ac8027 0xfa408084e68347 0x193451f41f18e52 0x94624f8247070a)) (q (w 0x4c626084bd0261 0x1d14193815f0ae9 0x2ba20afc2df06d6 0x12f429140cb8196) (w 0x98e3a2897e84a7 0x94e274825309c5 0x9be4de80011231 0x115a138c20901cd))))) (q (q (q (q (w 0x25dc72e82ed05de 0x13a439682c300e2 0x9de74d84a880e3 0x41a13fc29309d1) (w 0x14243ac41078382 0x29041ac86e6850f 0x1ae4315808f0af6 0x1cbc396891a8517)) (q (w 0x26041a888d0851f 0xeaa149c67f0523 0x17e42fe829984f6 0xa7215bc5df0c7e) (w 0x369c492429d8542 0x229407f81508543 0xa741d142c19172 0x6c402184410597))) (q (q (w 0x1c16042d3836e 0xcec49989408583 0x42a16dc351124a 0xb6c47388cb067a) (w 0x152c266410b8582 0x42c1fe8b888583 0x11fc3e084b90582 0xa4c15b81b505a6)) (q (w 0x9ec33f86790d02 0x17e40fe820103fe 0x177c31f80430bfa 0xe9c6f086c28527) (w 0x20f430c86b30aba 0x11fc240847b109a 0xeac0db8542856f 0x33427a42d393f2)))) (q (q (q (w 0xb4c02084b7048a 0x198457f828103fe 0xeec02182b70cf2 0xa4c1ea83cf07a2) (w 0xff430e829f1712 0xb4e31f8ddf0bbe 0xb6e27a81930919 0x10440284b7010a)) (q (w 0x187414f804300c2 0x12dc122404187fa 0x46422087c119b6 0x2e24021804113f2) (w 0x2161fe861d053e 0x337441e8619087d 0x2bfc33c848108f6 0xb4c15e808503c6))) (q (q (w 0xf3c1e883bb0086 0xa7c5c4829307aa 0x377c2ef83fd0c3a 0x200c03040858c7e) (w 0x192c57f802903fe 0x2e2414f80850cfe 0x10c1fe8ddf0c3a 0xf3c1dd85df0c7e)) (q (w 0xcac11c40298526 0x17d433f8a9d0b32 0x163c270408584e6 0x20f415e86b30aba) (w 0x11fc24082b7109a 0xade0ca83a48473 0x33cc030840d0b76 0x358405542d38362)))))))) (q (q (q (q (q (q (w 0x27415e81b70926 0x2104169859b0882 0x91204ec0431002 0x18466d8b35019e) (w 0x16e42db839f081a 0x10e442388030b36 0xeec3e086ad08b6 0x16e2055cde10086)) (q (w 0x8405581b1056e 0x1f6440e855d1bc2 0xf5457f81ff013a 0x8e433086ad0052) (w 0xeec1e883cf010a 0x18fc2ef80430526 0x177c02182390cf2 0xeec1e7808507a2))) (q (q (w 0x1102010c63f0526 0x18204ec1b1036e 0x6541b085bb081a 0x8e629485ba8157) (w 0x1aca15bcde10926 0x306a169c84f09f2 0x14ac20686fd03ce 0x2ac2dc85bb0a5a)) (q (w 0x2ae31f85df0b12 0x1bf460d81e700c1 0x16e42dd852b081a 0x10543be877b06c6) (w 0x10c16988030156 0x18fc15b84450bbe 0x13c2055c293074a 0x79437e8c1b0a56)))) (q (q (q (w 0x177c141827d03d2 0x7940fe810a83cb 0x1d0c3c1839f06ba 0x10542a188090b0e) (w 0x6c40db81b5013a 0x10c01084450156 0xa41ea83d10bbe 0xa4c1dd83cf010a)) (q (w 0x14b42db40218c7e 0x336c11140858a66 0x14ac2db40ab83ce 0x186451241e58a62) (w 0x15742de85b70362 0x21423f873b0e82 0x319c0854085903a 0x2bfc13a81fd1ab2))) (q (q (w 0x79423f86790cc6 0x187c1ea80ab0dfa 0x8430e840d010a 0xeec1e883cf0052) (w 0x18fc2ef80430526 0x35646af810a8157 0x198c57f827503fa 0x11fc067810b8cf2)) (q (w 0x33e2ef81e50976 0x16f2085c5df0215 0x6dc21c41e58472 0x42c23d81e50362) (w 0x1bf40f387c1019a 0x20144018807019e 0xeec02180850156 0xa41ea83cf07a2))))) (q (q (q (q (w 0x1874207840d0c3e 0x18fc14985df0042 0x192c0ff82228053 0x1102042c67f165a) (w 0x2741d58cf3057a 0x19e457f81ff0446 0x2142ae883d0902 0x200404e85bd03ca)) (q (w 0x187430f840d0052 0x177c31f80430042 0xa4c1e783d10776 0xaec2ef82ca8043) (w 0x242a010c63f0042 0x166a014c92500fe 0x88c6ef861f0d5a 0x138433c8aff03fe))) (q (q (w 0x10e4401845b108e 0x1fe2ef863f0086 0x11fa042c63f1339 0x22ea055c6790d02) (w 0x3b0a066c8b90a12 0x12f41748b3d1896 0x22e445d80cd0e6a 0x23ca023c355008e)) (q (w 0x231c39685a30f4e 0x3344618363097a 0xd5445488b91176 0x33e1b1807c819b) (w 0x249c54e835d0051 0x1c4c05e4029819e 0x168c51e84fd138a 0x24da05ec5110e5a)))) (q (q (q (w 0x246c28b83570daa 0xd5401480bd137a 0xa60228047019a 0x1baa023c72909c9) (w 0x89c335833104ce 0x15a42e0856d18f2 0x4a409c80d9008e 0x28f4524859d020a)) (q (w 0x58c492873505e2 0x12f428482730bea 0x259404a8a48817b 0x37dc02340cd8e12) (w 0x28f452485c3020a 0x2f43d689250e6a 0x381c28480cd097a 0x2541254047808a))) (q (q (w 0x1cd42b587211492 0x1424023890b1282 0x2a741ae89b1008a 0xd5401085f50816) (w 0x11e15c80cf00fa 0x1ffa04ac5091479 0x271402b87a70e96 0x11c39685a3012a)) (q (w 0x84205804504e6 0x2ddc4e9404786aa 0x2f63ab874b126e 0x9cc4e980af0005) (w 0x33434b8470819b 0x1adc730861f043a 0x1e643cb859f0d56 0x274a066c7a70bbe)))))) (q (q (q (q (w 0xd5c49b833d0006 0x2f4066872f051e 0xd54010863f04e6 0x24dc1a188dc8007) (w 0x275454e835d13a6 0x11c4e889bd0006 0x102c1d583a50052 0x2ed41d540038042)) (q (w 0x16c36540038006 0xa62ef8043098e 0x2cb40ff85450081 0xaf44f7897d0cfe) (w 0x2146ef80430756 0x11e001863f0bbe 0x1d343a7821916a5 0x1df479640bd88e2))) (q (q (w 0x24940ef807d019b 0xff4375849b017a 0x40a05ec3550d56 0x840238f510ad6) (w 0x18fc01489890e52 0x33449240478006 0x2f43d387ad13e6 0xeec02081e1008e)) (q (w 0x21bc53486750796 0x1874010839d15fe 0x8742ef808507fa 0xc01489891bbe) (w 0xeac15e82b9074a 0x3d4c02040478c7e 0xaf402381ff04f6 0x2146ef863f0756)))) (q (q (w 0x1e0a001c5df0006 0x1acc2c9874306ce 0x2bfc36f86790156 0x177c31f80430c3a) (w 0x20cc1dd82bb07fa 0xf3c24a88310fbe 0x12d424640478042 0x1f4c3ea80ab180a)) (w 0x21633c83cf0776 0x13dc25a810d09c1 0x5ec3fd091a 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,69825498636343),(1,31133566426178101128306720),(2,5704785945),(3,12282175574),(4,60480052568102),(5,8892375604545903960167),(6,128657491853445),(7,9445818463007228428481),(8,77380144844453266335596646),(9,1409068),(10,128657491853459),(11,128657491853475),(12,131952268165252),(14,132506789388390),(15,97926090784102505085403161),(16,3800484196077745479725),(20,31435871794170939535073345),(21,8892375604547917471897),(23,900820541056540744),(24,72845197114707433351159941),(25,1085478024403689568),(26,127555631079560),(28,311992929976338370547667189790),(29,139100167544965),(31,9408924945718388744345),(32,141574580437447696382658252322714494828548),(33,57181517660167),(34,13423403111),(35,140213118439643635379307458724040253145104),(36,1144045712696524903),(37,14362927207),(40,1188963496839159812),(41,25390246441303523916324868),(42,7969714102104837202053),(43,9408974501257744490521),(45,116556756066369),(46,1026937271796375576),(48,88859885128367218314625058),(51,68725584339012),(52,68725181620269),(53,950363987261989008),(54,9408807860375689306208),(55,69827377668161),(56,2843685335725674477007042718093744578957049988),(57,1148518520562253926),(59,1031415035250049170),(60,9445732883617782431840),(61,8412553061708635840597),(62,2080894),(63,1148625867586971205927484638252863313791926288),(64,9408924951217691877461),(65,1648386740300103745),(66,360717421756975620110833210757579349819398),(67,15369789542),(70,74357940975869038209417318),(71,140203907735654),(73,8412670130559935741997),(74,9076798001594171441248),(75,11678236816),(78,14462684238689358585862),(79,237703832053142423362898919430),(84,77380661380307276283510887),(85,14499631789826468495405),(86,72845971977060813584466016),(87,135252682399910),(88,125908242702482),(90,8892362085504711729248),(93,8449581679836987957350),(94,144296839291685566582711240661426665291782),(95,1031434828875178117),(96,134698697760792),(99,83420383000362343303684118),(100,1148550411298725990),(101,21103969156955317185496258599125966898),(104,9002830860969984663703),(105,117658147291287),(106,9076770962400194248852),(107,76773873820419668957143137),(110,17181605972),(112,729663412841750553),(113,64684873977780596732780629),(114,9003002018100078477408),(115,1031441426146427043),(119,10469998636),(123,77380144785899873237540960),(131,95668317429856),(136,391858252256043027),(138,139104127500388),(139,60480052568134),(140,2150175605558333572413412574863366),(142,1107986124788408467),(144,132506520494243),(147,36876037919385274512982041),(149,1135028615890567264),(150,819742003801809042),(151,3984965150914137309189),(152,959382731321753751),(154,463924643527991334),(157,117111747002517),(160,117108324352147),(161,42373158743313214712928752920243232870),(162,71637267513869819694121108),(163,905329640792842342),(166,109961968525449),(167,65592084716189600811827259),(168,117110270623892),(172,8892199942721503608928),(173,1031434827398938777),(175,75565981279710531260211255),(179,633902378359595188225049870480),(180,8707894651364685938852),(181,986391133604241540),(182,132506990715043),(183,9335151500017132019908),(184,77380587534778690275287240),(185,119859250946199),(187,65289890285392777876488328),(190,117112149680172),(191,9076897086833690034331),(192,14295916727),(194,20937876475001057692959566288476381200),(195,549474892626935839),(199,68916889244808478203207776),(203,824250548412547173),(205,105015038714000),(206,3800421132487614685207),(207,100617260548198),(208,631425289023118373828836204640),(209,122609909063777),(220,5192901046120561239042211402498253),(221,262473514794747230434431090692),(223,16980599013),(224,88521357631584),(225,75566940623002805772673187),(226,95668317397088),(227,106114550341728),(230,88521223381088),(231,132506520494182),(232,88521223315552),(233,8892393603553935360096),(234,88520954880096),(235,106113677860960),(236,77379443800615123703898208),(237,76473229091780815112929412),(238,7084274890716363227233),(245,9408924951217221869664),(246,68725651382317),(247,108312969142373),(248,972894631594893445),(249,77077913394053206252920935),(250,9445818459157528182957),(251,128654404575399),(252,132506520518792),(257,1148557009375502556),(263,30239120072723),(267,1783494180170465346),(268,9335106463470297022591),(273,1324087980348203042),(274,16107413628),(278,11208515686),(280,11745419366),(281,12282290278),(282,837769594772398143),(283,100617059360870),(285,990910679572963476),(287,1026937271796539457),(288,117111478550681),(289,77379443782596875762671712),(290,61030076661810),(291,1031444725486919776),(292,1148550411902967904),(293,9003002018100078084192),(296,5192893614852736316591391848661088),(297,604181237950558181843465830497),(299,37781330218942359796842502),(300,9297978736455878959163),(303,117111478739097),(305,74357498213433237096063031),(311,7896161326732772384852),(312,125908377215139),(315,5192893617573557357046250717380705),(319,604181237950603217842424029248),(323,532378599941141297919093596215),(324,1135038513643356337),(325,9445881521099398545510),(328,1015875),(330,9076870068534930620518),(332,490928096531488800),(333,130306959990909),(334,468430992672546863),(336,12214829110),(338,495452590436966473),(340,9224403478280318410854),(341,53330676506655),(342,105014904578210),(343,9408924955615268585638),(351,1148550409419677798),(352,436899197338927172),(353,9003002018100078125204),(354,1648386740300103719),(356,132504104607902),(360,35738087710765),(365,3800421137436625125407),(368,1085491768299282534),(371,604187585586018543077418508493),(379,824254399589310608),(380,1044930232447172766),(384,7895575797204536188953),(385,8449568165190620586116),(386,1148550411499913318),(401,9076870068534930358374),(402,4612145421327467470854),(404,1085493418573504685),(406,134155788017812),(410,1071984267951915110),(412,77078319001718953767084057),(418,130857253134438),(436,486447590608248900),(440,85770430505015),(441,311980235037580650697946431494),(442,140203907113062),(453,35737819275309),(458,1144019871287689398),(459,391848905669009433),(460,72846599040244785240850534),(464,1134975280180879415),(468,132506789159014),(476,89070240825411),(481,108312768168068),(482,109412279795844),(483,116009349562500),(484,124805442584708),(493,11953868503918762827780),(495,11953940565911115702281),(497,1031434278112747622),(505,1031424930250555494),(506,1026932878649892996),(511,179227241021511),(512,9297717512834084429849),(514,14362935495),(515,128108474212454),(516,16577388646),(520,72846230231476196250779796),(522,38085258972452033805811718),(524,117111478493334),(526,2656538328690782707716),(527,311979932621640291905047756806),(528,119311374540937),(529,128106460422247),(531,15369183379),(532,125908377067668),(540,1783450743219552262),(541,1783483732595408962),(542,4056791435059263179423762069266438),(544,1765436344710070278),(545,15369429140),(547,1824016129241743426),(548,139104396026082),(552,76473782494107421224206360),(553,262470492258837264976979705860),(554,120407396073604),(561,38388006841625159854907437),(567,9445818464106941358256),(568,9445872513899808071776),(570,125357748953229),(573,1837526928123854914),(577,1751958535203815490),(578,32040076413534074370097218),(579,972894630923616409),(580,9113493306615820222627),(582,463922444504809545),(584,524346),(586,1513262256791060496),(587,33551713334925124348428332),(588,9445818464106740031689),(589,132505178579040),(590,70126147132839679772483746),(591,132505178546272),(593,1085478024404041873),(594,132505178087520),(596,941364485729419361),(598,72846156421981903275991142),(613,3837377677628765667349),(615,15638012006),(618,954846692409614360),(621,8154420255612885737608),(624,262470491963644309505084358662),(625,990910679573102740),(629,972894630655066260),(639,999917878962077846),(641,15638241382),(642,309514328707733705427297443846),(644,119311441764448),(647,119311441666144),(648,119311441272928),(650,119311307448416),(651,119311307055200),(653,119310501748832),(654,977398781112287329),(655,10201563160),(657,977398780306587745),(663,4686036000755170156606),(666,1139496471994294327),(668,20272937941218944191049868701333700626),(670,32039744327097051387052036),(674,2535556246633138598861260141641734),(678,314474552489315170598563192838),(685,68726255427661),(687,121510733455456),(688,139103053766752),(689,121510732996704),(692,121510330736736),(693,139103053717600),(694,121510330343520),(695,139103053652064),(696,121509793472608),(697,139103053258848),(698,69825297080375),(701,16175145062),(702,2211032737889233837254991509766148),(703,14295916692),(704,14610384323408374276162),(718,122610245099616),(719,140202699612256),(721,140202699579488),(722,463922444504834121),(723,140202699120736),(725,1108018015256371302),(726,1004422578033639521),(729,1157564759124344929),(735,122610379333728),(736,122610379268192),(738,122610378874976),(739,122609573568608),(740,141302076940384),(741,141302076547168),(744,9445732885817342951520),(746,9445732885817342558304),(747,9445732885816805687392),(748,1157563658807017569),(749,9445723876418527690848),(752,30529029805961730265759748),(753,954831846116958263),(754,4612149943620537434156),(758,16577650790),(761,824246703007883400),(771,463918595274227734),(772,77380144857964063338397841),(773,1108018011766325350),(775,1062977070777794724),(778,67626139820100),(779,1148550411030372527),(780,15089873537195483340806),(781,77380144776890473952575584),(785,77380144857966264442232928),(786,1004350551364132889),(787,1085495065290276966),(788,68726255484973),(789,17114783846),(790,132507192090726),(791,140203773485158),(792,140203772993638),(793,990909029164671124),(794,77380660758732454326886425),(800,132507191599206),(801,7933059333877948137574),(802,1031442525658071142),(803,1031441426146426982),(804,77380144776888824685133920),(805,20771155050723043823357217581513940998),(810,77077913394053206253109350),(813,1807988108997664309254),(822,117110270492805),(823,563003834994483255),(824,2535524052635556007099489067450374),(834,29017724844893168734502918),(838,309515538334534093508253450246),(839,9445818463005349118097),(840,8892303531561588949088),(845,1085497816955330684),(846,563007134804508717),(847,70126147164364328548991108),(849,1135039063399366701),(852,69827377766485),(856,905311496300560480),(857,1648386740300103726),(858,1148550411500175462),(860,9445881521099397914726),(861,9003096605238198829158),(863,9076883580983482564710),(865,2576128490155725788161253572739078),(866,8781695138458540515430),(867,972863841443577952),(869,311992325771710000214114377734),(877,968391031296245913),(879,29017208385589903601303558),(892,38388006891177951573327917),(917,42540448201344221117015027899698569380),(920,9076829499850306502758),(921,609140252252913184584141783142),(931,69826370822199),(932,77380144830940816776732848),(942,8892393618949313044681),(950,77076880088113466116153369),(953,132506520658086),(956,1099004215441956997),(967,1053962173867958469),(968,262470491963644302907209203716),(969,633902378027490734609299660896),(973,1153061708313116862),(977,16442687588),(979,141304358903904),(981,141304358510688),(982,141304224686176),(985,141303418986592),(986,139103052759124),(988,1157564759123951713),(989,1157564758318645345),(990,990909029500002437),(992,14499438098204019703812),(993,68725986992187),(994,14647012050793696116740),(995,14794586003383372529668),(996,1783494177620246573),(997,15053106181177134825517),(998,139104396025958),(999,9445881521099398430822),(1000,5192893612737263701714228334493792),(1002,3252489),(1003,9224471039422762508390),(1006,72846340857886445178503264),(1008,972894631594885267),(1009,3219733),(1010,14832083052),(1012,3252501),(1014,604187585659792006923771609251),(1015,138549539258492),(1017,1085478024068391014),(1019,3350811),(1020,9445818464106941382814),(1022,9224480056518695903379),(1023,9445881521097653338208),(1025,3252519),(1028,3219755),(1032,1139545404422496280),(1033,8892402629997260972128),(1034,16845856894),(1035,1099008066819752038),(1036,9445818463005349118048),(1039,3252549),(1041,3252551),(1042,69827377856604),(1043,562985691509088262),(1044,68726725247035),(1046,77380144785897670455730272),(1050,968378386040152217),(1051,1085497817693896837),(1055,33249297426088228964196377),(1057,9408979022454189818076),(1060,8449410519962276364451),(1064,1026909785281298532),(1066,68726725288021),(1067,89070912028804),(1068,1044961019443748997),(1069,963859390498111574),(1073,954852191243370580),(1075,864780198695960640),(1077,1031434278112796774),(1079,563006585048506404),(1082,9408663722645611774099),(1083,9408979020804116889702),(1084,9408663733091710558361),(1087,1031440874041712742),(1088,9224403478281526370406),(1089,77078245471436843982553142),(1091,9076653868811560362128),(1092,633902378359595188226929205392),(1094,75566866754954021261688934),(1099,1157565306194853972),(1101,9003074085041038983270),(1103,1153061708111528038),(1104,139105065934913),(1105,117112149655684),(1112,729666712316706840),(1114,8449599694788474732692),(1115,118761551487129),(1118,1085478022927384729),(1120,1099010815598895206),(1129,1134996176338190460),(1131,1153060609002873052),(1132,128657491853468),(1135,1148520721598849171),(1137,125906363768934),(1147,140200686117008),(1148,1148536116775272544),(1151,15905824827),(1153,1108016365586137190),(1160,9408663734190483832934),(1176,4990047234986973206645117291143236),(1177,35738087776304),(1182,5192923331761572853465307472789606),(1187,73752592523240602864861316),(1190,128657693253756),(1195,125907370434662),(1200,1053962173800874068),(1201,104465887019110),(1205,9003078578194030895252),(1206,1022414982216826982),(1207,132503433486438),(1208,11879686302),(1209,1148520721598988442),(1213,499958389288804420),(1217,7859155249146639884435),(1219,9003074083387409195077),(1221,8449599696438547783828),(1224,9076883580983482826854),(1226,9003033546046450606182),(1231,7896107269241982140438),(1234,1099010816002031845),(1237,134152700854420),(1238,12819243169),(1241,9003002018649834406021),(1244,572010483352526873),(1247,567040919897271695007047196794),(1253,1031443076219175060),(1255,16174686366),(1260,77380661420846271743967328),(1262,1085498365368909926),(1263,779209057398898712),(1264,8117540287063797284996),(1268,14161322130),(1269,9224480039473044013205),(1270,7969961809430661243028),(1274,1135039056016220225),(1275,423386197889835030),(1278,1085478023397146782),(1280,9003002018649834406050),(1283,8389492795),(1285,11878801470),(1286,139098690347059),(1287,15905824890),(1290,108312969625746),(1291,95668317429913),(1292,69822679621663),(1295,134155787976852),(1296,53330676531225),(1297,1085495064686436497),(1300,20937876539375450966860835164537430032),(1301,15906611325),(1303,13422362682),(1307,125357748199527),(1308,5192928283521619301015012877607013),(1310,9076798002144061595846),(1311,5192893615759615162255549444726960),(1313,1153061708312830135),(1314,9224471030624857383014),(1317,69823350890544),(1320,1108003168359571608),(1324,9445818464106941382849),(1326,16442687572),(1327,959377231817392264),(1330,9003002018100078518468),(1332,56631627382820),(1333,139104396026019),(1337,9335151512112631939174),(1338,9002988506200610848932),(1339,574473094970082794893887996036),(1340,9003002020299303198868),(1341,9445881521099398168678),(1344,9076622340864248823952),(1345,125909316288644),(1349,140200283398310),(1351,135252212474006),(1352,125909249728713),(1353,8560320698775009566884),(1355,8389361723),(1356,9002984002600916123795),(1357,16375898260),(1358,69827377799213),(1360,12282151014),(1361,9445881522748867313884),(1363,10847257528572945293358),(1365,132506721820808),(1367,4686036000755170156599),(1370,1044961019913592968),(1372,120960776315028),(1381,134151425695891),(1382,563003285440069652),(1389,549474892626976794),(1390,117659959255191),(1391,129757943210147),(1393,1062975420436652134),(1394,9002970490152766570589),(1395,9335137999115062558876),(1398,1157564206682996820),(1400,571991241496346666),(1401,468414498119122961),(1405,8523849836),(1406,132506520682669),(1407,59380540940324),(1415,9003096604688644874436),(1419,9445732885817342435424),(1421,125908377215078),(1422,1044961022799683717),(1425,73752924596188818204934349),(1430,563009334029361188),(1431,3691397127),(1434,118779397026608461018873860),(1435,604184865318429938479321612420),(1436,4612172464368527310884),(1437,73753035317191153861034117),(1438,135252682399907),(1444,8892375604549394178212),(1445,486445391383535689),(1446,50583374045252),(1447,779214005940240520),(1449,16980598910),(1454,50583374045204),(1456,1053944579265757355),(1457,35738087776294),(1460,391847256133091353),(1461,633898146676459607517467213856),(1464,1130507972357013670),(1467,68726255214637),(1470,9003002018100078518420),(1474,132504641446041),(1475,69827377741886),(1480,1148548761762881719),(1482,4990007617582793082266799927664660),(1485,8523849820),(1486,77380144848956865426071728),(1488,1080989263283986477),(1489,47834460635158),(1490,68725651447876),(1497,15369388180),(1498,3800484189480675581997),(1499,8560284664479895593158),(1500,83019436843090),(1504,9076798002144061104275),(1509,2576128491667288936085706539925510),(1510,15638241436),(1512,720660063086346385),(1514,9445881518900375281854),(1521,9445881518899032973502),(1526,563017030879158357),(1528,127552476028967),(1535,68725651447828),(1538,8032096675049588280127517135863814),(1540,1139548708125474840),(1542,1135005522187026556),(1543,463926291520135173),(1546,1053962173263904832),(1555,954852741670437013),(1559,15905841277),(1560,74356833937019841417511061),(1567,53332421550100),(1568,572024229194113083),(1572,69827175915551),(1573,959355791273533464),(1574,141304223744064),(1579,47833453600787),(1581,2072620),(1582,141304359002208),(1583,2072640),(1584,2147688455),(1586,89070979162196),(1587,53330676416537),(1589,139104126992484),(1593,9445872513900143747292),(1595,604183655912936430035876872329),(1596,1135035763589218428),(1602,9003074083389556687011),(1609,12013568054),(1612,1581100),(1614,1966124),(1619,3800484182881995169835),(1626,549493036313698323),(1629,549493036112338963),(1632,68727664812117),(1634,1062977070777917636),(1635,8389353557),(1638,3984965149814021595204),(1639,572024229194113079),(1640,572025878461554743),(1651,9076667379610173989008),(1655,73751042703972546491727940),(1657,53330676473887),(1658,1135009372893569078),(1673,4058752127208035762198),(1675,9003002018649968648388),(1677,51682885673030),(1678,1026942225304035460),(1679,972894630655066265),(1681,4612172464368527310916),(1685,8560190061397178253461),(1686,9003002017000365129797),(1688,563009334029361220),(1694,8389402715),(1698,3800421139085892444185),(1699,391851654649405465),(1702,9076798001593970114583),(1703,3800421132487614578713),(1704,1085497817693896828),(1707,134155653644436),(1708,8389484589),(1710,9445818464105330712752),(1718,968374536876777616),(1723,972864940955304072),(1729,8389484645),(1732,4161200135),(1733,1026937276964839561),(1742,9408965512754818982063),(1746,1067478470241067140),(1748,69823350890528),(1749,77380144830929271703249072),(1752,572024229798092847),(1754,9003002016999425630355),(1760,140200014921903),(1762,134151425728659),(1764,604183655912936430039030988932),(1766,16979787800),(1769,69827377872990),(1770,954875284611965077),(1771,69825297129531),(1772,1107986125593821343),(1775,463926292795432998),(1781,8560190061397178253444),(1785,1112518865903722660),(1792,134152365219973),(1798,1112518866104737967),(1801,68726255525965),(1802,144128933380644872),(1803,9003096604688644874404),(1806,69827176415279),(1807,486444290798067732),(1808,77380661380310577234706608),(1811,8449599694786998206597),(1813,75869098223371226418159803),(1814,69822948237350),(1817,54429986775078),(1819,486444290798067748),(1827,1053962173263970376),(1835,75566940623002805772632227),(1838,1053968221517553861),(1849,3837341646082565283910),(1850,131956697792617),(1857,9445881518898898723006),(1866,1148518522240049296),(1870,9445818464107210014865),(1874,1053967671761666148),(1880,941309501624582152),(1889,7969952822025300361364),(1890,105564190425152),(1891,729669461565677652),(1895,314473646127153998485709750338),(1898,900805694293991495),(1899,16107479186),(1901,74357830061199821733396616),(1903,83566776385560),(1907,69825498456095),(1908,571991241227903023),(1912,88515048620080),(1920,707149264204234897),(1922,139102448681018),(1926,85770430562366),(1927,16979820602),(1930,1098976176620380293),(1935,72846230213461798211363014),(1936,8321974316),(1937,423386199232077855),(1939,1044935730676400291),(1942,6752080344761529720905),(1944,564561110957194481574668410967),(1946,51133398310982),(1949,90720582205586),(1961,59380608049219),(1966,1531948),(1974,102266796236867),(1977,12550602776),(1978,10201022488),(1980,959355791541969042),(1991,391847256401567769),(1995,118210252169369)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2480436 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x105442685930155 0x14405e8bcb0106 0x2bfc20b8679010a 0x177c31f80430c3a) (w 0xf3c1dd82bb07fa 0x11e534804707aa 0x1f14028810909e9 0x1232028c03d0faa)) (q (w 0xff429e8051180a 0x14601e83cf0776 0x12dc3e281130871 0x20e1fe848d09ee) (w 0x1f1418483610871 0x21637d84b709de 0x214122819d09e9 0x187401e80510106))) (q (q (w 0xeec6ef804107fa 0x20ca01ec63f0bbe 0x12540ca8193166a 0xf420b86df0106) (w 0xff41dd83cf0082 0x177c31f80431bbe 0x8040ff827b0bf2 0x177c31f82bb008e)) (q (w 0xb6c36f403d8042 0x104c4bd86810a7a 0x18fc021861d0bf2 0x7fc01083fd0bbe) (w 0x18fc2ef861d053e 0x18fc5798ddf07fa 0x1066078a6907fa 0x13c20b80a70279)))) (q (q (q (w 0x11e25e82868087 0x1e5a027c2cf0025 0x1782028c75706f2 0x1cca041c0db0aae) (w 0x24f2042c3e30466 0x106c2e840a7837e 0x1cb42d18c5d147a 0x2f6390856b1a2e)) (q (w 0x33616f836b15e1 0xe2c325855503d9 0x34f408c40cf9a7a 0x36e42a86830cf6) (w 0x19c2081c1c500f1 0xe9462486830a52 0x2bec5c38a4b1736 0x1742084c3630e72))) (q (q (w 0x19c2085c49f0f4e 0x4361d283ab06c2 0x44e0c6818913ed 0x258a09cc58d1e45) (w 0x15cc46c416391c6 0x15bc095418998f2 0x844009412b8312 0x22ec00289bc8313)) (q (w 0x77e04783348363 0xf120f0c005117d 0x79600b800d002a 0x104a095c5630255) (w 0x32a0f3c41707be 0xb7c39f8a071a7a 0x15545cd40cb86d6 0x127c08140cb8196))))) (q (q (q (q (w 0x119c01281ba8207 0x1dac5d28bff0e76 0x4a0ddccc70ece 0x1dc45b541e98d2a) (w 0x1cc407341ed8a92 0x12f426088a3080a 0x51407f88a48423 0x1a5c2fc82190796)) (q (w 0x11c433a86890d32 0x17d426a839d0f5a 0x51646186390bbe 0x29142c18ccf1151) (w 0x145424f8a010ba2 0x1a5c10c84bf028a 0x22ac3a2839d0d12 0x230c3d68471067a))) (q (q (w 0x89e26a856b1022 0x22a435582330669 0x1424202815f0f02 0xd742bd822702e2) (w 0x12fc19e88ab0e8a 0x11c434486970432 0x17d40a288c30f5a 0x51626a856b073a)) (q (w 0x22fa0afc7ad18e5 0x13542b5814508a2 0x175c15c8ef0828b 0x230c3d6849b0dd6) (w 0x1e0c2c18c090ad6 0xd7439b87810d56 0x5143a888ab09aa 0x5c434b88c282e3)))) (q (q (q (w 0x95a0a2c1451812 0x5c649982df057a 0x193c461421986ba 0x312c073822b1bd6) (w 0x1c9410a832d0202 0x231454e88bf09aa 0xe2c34240e7828a 0x39c4548363199e)) (q (w 0x514462873910ba 0x36c41b2852e81cf 0x1a143c142278e72 0x9161ae89de8473) (w 0x22bc11388a50472 0x39c009873910ba 0xeaa073c145118a 0x1ce42a687cb0c32))) (q (q (w 0x19646e94145844e 0xeac0db85b50d86 0x1e0a11cc5550746 0xe9212bc39f0b6a) (w 0x4c11c8257048a 0x1d9c57d88a5028a 0x39c42e88af1a7a 0x2cea073c51f0e72)) (q (w 0x1b1211cc21b080e 0x1a4c0dc42458752 0x45a12bc01d0373 0x281c7ba426787fa) (w 0x10dc287804a84eb 0xeac15c81ec84f7 0x1ffc287824283db 0xea43ee42438b46)))))) (q (q (q (q (q (w 0x1c840b7427d893e 0x51e0a3816282df 0x6820b1c0e71159 0x71c6ce86170b8e) (w 0x13ac05884e68343 0x3882058c72501f2 0xab4151879b0b82 0xcf41a787ed04d2)) (q (w 0x2d4c35b86730e3e 0x92a0e3c5e90f5a 0x43c46e426981f2 0xf0c2734283914a) (w 0x8a413281fa850f 0xbac17e42298be2 0xba46e04265842a 0x248c06d8224851f))) (q (q (w 0x27c41a68013051e 0x72c50b8959047e 0x131c2fa897d1132 0x154c33f8d228397) (w 0xf441a68013044a 0x5740328e75132e 0x136a0e5c5f50396 0x139c2728c7702f6)) (q (w 0x72c4e287290afe 0x15b455c41cb8bea 0x248c6498e948527 0x256411f882713e2) (w 0x226419d893f068e 0x17d41128293138a 0x7340ae805f00b2 0x16436341cb8396)))) (q (q (q (w 0x89439f80191982 0xbf449f89c505da 0x85419d87271396 0x660e589e3084e) (w 0x72e34281950071 0x1234192833b127d 0x331c0348d590396 0x22643af89f50716)) (q (w 0xd34009813312fa 0x12bc0e686b1132e 0x145c4e2851113a2 0x281c49f42938032) (w 0x26ac393833b1742 0x248c4f888751dae 0x145c4e2829313ea 0x1d7c1a680130032))) (q (q (w 0xcec03d4019844a 0x5444d589c50e4e 0x1ee00c834d044a 0x278c43a8a9d13e1) (w 0x4c03d82151dae 0x248a03dc225069a 0x89400c807b019e 0x25f444c834d0026)) (q (w 0x641a389588033 0x8644f8401981e2 0x327419d876d127e 0x271444c8225069a) (w 0x1ee00c88c3000a 0x86628485a30ba9 0x248c1968ba1140d 0x89464e807b127e))))) (q (q (q (q (w 0x2714394833b01fe 0x230c1a38959000a 0x1c644b640198032 0x6600c88e480f7) (w 0x1394046855f0f1d 0x145c2bf84e7090e 0x236175872901f2 0x972112c38912c5)) (q (w 0x4a12ec279140e 0x8340094279869a 0xa4e1668012841b 0x4a102c2050025) (w 0x1a2c009428d851a 0xab613983528547 0x9aa136c27304d9 0x9cc03a426b84e6))) (q (q (w 0xade13986a680eb 0x4a165c2730d49 0xa14009426184c2 0xb365558012850b) (w 0x7da167c27316c1 0x1a6c00941f784e6 0xb6e460801285a7 0x4a171cb4f0025)) (q (w 0xca400942f5970a 0xc3e57e801285ff 0x4a17cc2f90025 0x73c00941f583ea) (w 0xc4e4b88012839f 0x15a090c1210025 0x25bc009405784e6 0x50e13981428027)))) (q (q (q (w 0x312a0f0c1e112a9 0x384458427381f2 0xc5e00a800d062b 0x22a218ec1e11381) (w 0xc7e4868919000a 0xde26f80371a39 0x544174872f13d5 0xca63278e16864f)) (q (w 0x369218bc017062d 0x22434784a30062 0xcae1e186108063 0xcc645980051319) (w 0xcde4628005138d 0xcfe2c08e13042d 0x16aa1a0ca750c21 0x126c3a443438812))) (q (q (w 0x175c2ce85208697 0xf2c758434d8bb6 0xd3e28480e50bb6 0x1da21a9c01d0ca9) (w 0x19fc2fc86fd0992 0x23821acc6390bbe 0x75c3d583590152 0xb7c1a488e70e7e)) (q (w 0xccc46681eb1196 0xdfc04041d791ca 0x1a4c2cf88d88103 0xedc0ac81a10c2e) (w 0x92405483af0f56 0xd6446e88e10e5a 0x233439f82df024e 0x20446582d50666))))))) (q (q (q (q (q (q (w 0x23943d581d7114a 0x20664c834911ce 0x154c1ce8a970921 0xd2447388e90102) (w 0xf2c56687b28103 0x193c3b9860f0e56 0x1ddc06c82fb05aa 0x1c9c47286750102)) (q (w 0x239c64c867f11c2 0xbbc50f40a98692 0x326433f88e10e4e 0x49e054834911ce) (w 0x1da0d0c20b10ad 0x118c46589ab0416 0x238439380a9024e 0x234464c84910cfe))) (q (q (w 0x2041a488e7073a 0x239c57d808080ef 0x232a03bc0770692 0xd541ab88dd1f2e) (w 0x61c37e8539095e 0x233c00288a511a2 0x261c42b408180ee 0x6243bc84d11596)) (q (w 0x1fac47080df0e4e 0x21843c887c70cee 0x153c2ab867511a2 0x32141e440a9914a) (w 0x1c9c0c486131596 0x6c1e583d911c2 0x1c9c0c482fc8037 0x3640118a6911c2)))) (q (q (q (w 0x232c054801b09a2 0xb7437d82e505be 0x144528cb50102 0x23342a785570cea) (w 0x1dc46787611eba 0xe200dc8d10bca 0x2b7c42b40238326 0x2384213864f0016)) (q (w 0x229400d867f11ca 0x1dc4678675000a 0xd543ff899e8037 0xe2c18487a70396) (w 0x14468886101b6 0x233c263805b11d2 0x6844d5408180ee 0x31404088cb0ef2))) (q (q (w 0x36420580df0186 0x2ffc0dd83d30fd2 0x1bd439b873d042e 0x22944688767174a) (w 0x1c9c03b88cf000a 0x1a0c33d88e511c2 0x2332054c01b0cfe 0x61e39f81279eba)) (q (w 0x6c05481a18ece 0x168c08588e48037 0x16c3b588e90a92 0x144528511098e) (w 0x2a603b88cf0036 0x160c2d18cd111d1 0x1cdc04088e48377 0x331c0348d590dea))))) (q (q (q (q (w 0x13fc0828f5d0eca 0x1445285110376 0x6c50388cd008a 0x23a2034c077119e) (w 0x1a4465806d00b6 0x229426380a9008a 0x1a603b88cf000a 0x64c2ab873b0071)) (q (w 0x2e8c3b58765198e 0x234446a8ed50b4a 0x233c263805b0036 0xcc472403980ee) (w 0x1a446e804b0072 0x1dc4678005114a 0xe400d88548073 0x26416884408037))) (q (q (w 0x21841748c5b1d2a 0x37c61f40398556 0x29a406180ab07b2 0x81c4708f3b15fe) (w 0x1446881fd042a 0x1a63f18077119e 0x220c01fc03f11c9 0xec62d80691596)) (q (w 0xba439188a10072 0x14452833d119a 0x233c263805b11d2 0x232c00d88e700ee) (w 0x220c103803e8073 0x3a540e2805f0be6 0x1c8c450803b051e 0x233c00288a505d2)))) (q (q (q (w 0x6c47388cb00ee 0x131c02d88e90072 0x235201cc077119e 0x12c51c80290066) (w 0x92435b88e111ba 0x15bc46c88e5038e 0x1445287750ac2 0x16c4748c5d1142)) (q (w 0x1c8c03b88cf098e 0x42a014c01b11ce 0x15842cf88d50a36 0x1a5c63588d91696) (w 0x239c00288a50d12 0x131c02d88e90036 0xa433a8077119e 0x2ed4470402991ca))) (q (q (w 0x93c45e864f11aa 0x88404e865b00d2 0xe46798861043a 0xae401481b711ca) (w 0x1dc4678005114a 0xa450683068053 0x6c47383a50746 0xa603b88cf0072)) (q (w 0x6c47385350071 0x6e0148077119e 0x215c07182070285 0x1c70081230236) (w 0x2444045819f0466 0x3bc391801b05d2 0x23a400288a50ebe 0xa62638c5f00b6)))))) (q (q (q (q (q (w 0x1940fe8e3711a9 0xa2c313824f0cea 0xa9c18288e10af6 0x1ae41c9801b14f6) (w 0x239410e87a114f6 0x232c1ab82df060e 0xd24466801b0052 0x23a400288a51142)) (q (w 0xcf42638c5f00b6 0x23a41b888dc8053 0x236201cc62b0bda 0xee53d889f0eaa) (w 0xfe3d98c2f0dcd 0x19043c0835502b1 0x15ec01f87390d56 0xa447382d50036))) (q (q (w 0xa447386a911ca 0x3d402c815c807f 0x23dc5f684a480d3 0x19d4466803b0e7e) (w 0x1954028846f0dda 0x23a4315808f0f52 0xa447382d5007e 0xee00d88e50af6)) (q (w 0x15ec1198a2300e5 0xc9406d8126807f 0x2344430803f1196 0xa4473801b11ca) (w 0xec4678005114a 0x59c252879280a3 0x1d5c3e786b914f6 0x232c3d38325119a)))) (q (q (q (w 0x23a4315803f00a2 0xa4473886100de 0x229400d88e50af6 0x6e01d88cf000a) (w 0xa646588271199 0x218407780131eba 0x1eb41a7401391ca 0xe940d68137036a)) (q (w 0xa0c25e864311aa 0x6c46d8729114a 0xd5c16f8309020a 0x10140ef88e88077) (w 0x139446e8519029e 0xec07c857f0586 0x87435f894d0e52 0xe41ab82df060e))) (q (q (w 0x6c46d875f0af6 0xa0c25e86428077 0xec31f88d50832 0xd5c16f8309020a) (w 0x1f34470801b11b6 0x265427d84208077 0xe644a68323066a 0x67c2d5860b034a)) (q (w 0x102417489630466 0xab43af803b1196 0x4c472857b119a 0x233c00d88db0e52) (w 0xaa454e88e08077 0x8944b188e9065e 0xcf447382eb0026 0x233c00d88db0076))))) (q (q (q (q (w 0x23847098118807f 0x27ac04682651a7a 0xce43ab8375114a 0xe455788e91ab2) (w 0xcf4473803f1196 0x2394009803b05d6 0x1ca446788d110c2 0x312a009c01b11b6)) (q (w 0x3e4076810101c2 0x102401c88ca8077 0x92c0e1803a8073 0xfe39284bd0e6a) (w 0x6fc3da815f11c9 0x123446a40518036 0x236c46e80b500db 0x38ac01f406f8036))) (q (q (w 0xd74466806f0a12 0x1524294852b170e 0x23445cd86f911ca 0x6c46d87250026) (w 0xfe467805111ce 0x5a4274821b0605 0x397446c86750a92 0x1d543a987650ece)) (q (w 0x1c9438887130e6e 0x39ca039c01b11b6 0x1de79a848508c2 0x1bc011c02309e9) (w 0x1dac379873d0d06 0x3b5431e80770ece 0x234446e80b511aa 0x2066ac801b11b6)))) (q (q (q (w 0x11424f824304a1 0x1e9c04088f90a12 0x6c46d88e900e6 0x14a466888ca8103) (w 0x2045cd86f9007e 0x4c00d88d111ca 0xfe467805111ce 0x14600d842911b5)) (q (w 0x4fc0268bcd0069 0x3e401d88a5036a 0x6c46d805101b2 0x239201ac8cf007e) (w 0x229428288e714d6 0x234443080f90076 0x233c01f801b11b6 0x239201ac0351196))) (q (q (w 0xbf415687190892 0x1c9401a821504ca 0x3ba01ac01b11b6 0x3d744668861104e) (w 0x236c392832d1196 0xfe01a88cf0036 0x1e045c38529092d 0x2392026cafb0e72)) (q (w 0x6c46d803b0242 0xd601f8035119e 0x1d9201fc4650909 0x2b6c4654051830e) (w 0x3d740a88161119a 0x83409f80d9018a 0xa740c8865b0142 0x6d45108c67018e)))))))) (q (q (q (q (q (q (q (w 0x4c2ef863910c2 0xcfc3f4801b11b6 0x11ec3fb80510ec2 0xd447088cf1b06) (w 0x14646881a10aaa 0x21847ae89ab0051 0x236c07c8729119e 0x34b453440298036)) (q (w 0x3e401481fd02fa 0x6842a48051114a 0x1ca401a88e10026 0x3bc69e801b11b6) (w 0x23745dc83208053 0x192403688dc80a3 0x1e9c00d88db0432 0x87447c805080db))) (q (q (w 0x1aac08b861f07f6 0x2f5446c849b0dd6 0xe941d583550572 0x1e9c397806d035a) (w 0x14ac2938c4111d2 0xba42a484850a52 0x19f4465876711ca 0x281c413873f0cea)) (q (w 0x239c7ae8d83119a 0x2344430802918b6 0x18e4467801b11b6 0xd447080130bbe) (w 0x2a8c3448ae68053 0x14600d88db0e42 0x19fc47387211085 0x238400d88db0cea)))) (q (q (q (w 0x142036c029006a 0x1d9447340518f42 0x149c2a4806d00a2 0x2f4022408d8a5a) (w 0x239204cc8f90a12 0x7bc271408d811a 0x27639480f91356 0xea036c06d11c9)) (q (w 0x1cbc04e82fd14a2 0x157204ec72905d2 0x114c40f883b1ab2 0x804050c46507b6) (w 0x234401085fb0bf2 0x177c31c88cf0036 0xa401a88e10026 0x197c25b8cba8153))) (q (q (w 0xa9440187c500c2 0x102c46e883b1daa 0x28407284850ab2 0x4bc0ff83cb08ca) (w 0x218439485fb0bf2 0x18e400d88db11a2 0xd447080130bbe 0x1b405485490052)) (q (w 0x30c2030c549011a 0x27417481510a2e 0x145c68f408d8e5e 0x239c62e8635114a) (w 0x7fc04688cb0a8a 0x218403685fb03fa 0x1041e585df0c72 0x377c10e8029119e))))) (q (q (q (q (w 0x102c02288f911ba 0x2384009801b11b6 0xe5c452408d806a 0x27446680f91196) (w 0xf2c28a833d09c6 0x17ec2fc88d503fa 0x264036808d11ba 0x236c31488e70f6a)) (q (w 0x177c31c88cf0036 0xa401a88e10026 0x144472408d80c2 0x239c00d88db02de) (w 0x17e41e580610c52 0x238400985df0c72 0x14a028c029006a 0x4f42de845f0146))) (q (q (w 0x14644528283036a 0x18400d88db00a2 0x18e42fd82010bf2 0x4c01088d50bbe) (w 0x233c014803511c2 0x14645284051811a 0x232c397809d064e 0x1d2c00d88db00a2)) (q (w 0x7f4030862911ce 0x23542ef86390bf6 0x2384009808d0042 0x29944678029006a) (w 0x239c390802111aa 0x236c01480610c52 0x2342fc83cb0036 0x4c2ef8639119e)))) (q (q (q (w 0x2e52028c03511c2 0x36407c88a5036a 0x236c25e872d09ce 0x161422940538036) (w 0x2662de85b908be 0x6b40da82411149 0x14a04ec01b11b6 0x27404c88dd0a16)) (q (w 0xf2c028894d0cae 0x23442fd85f90402 0x8446a85df0c72 0x18a447387210026) (w 0x23840148061011a 0x6c46d88cf006a 0x14e0da81ec80a3 0x19474e8d7703b9))) (q (q (w 0x146407c86530482 0x1e8435b8053114a 0x19d403688e5129a 0x235431488e700a2) (w 0x236c030808d0042 0x238400988cf0036 0x35a028c029006a 0x146412080651aee)) (q (w 0x235446d805101f2 0x233c014801b0042 0x14e01a88e10026 0x1d0c2c38c411e1d) (w 0x239c468881b0906 0x233c02888e9153a 0x238401486790d02 0xa645344061806a)))))) (q (q (q (q (q (w 0x6c3408061003e 0xd447080130042 0x14c45281b50052 0x319c452401f919e) (w 0x4fa030c8cf00a6 0x110420e87c11c2a 0x18415d82bd1dce 0x7c2fd812f03fe)) (q (w 0x8402988a5036a 0x177c31c88d110c2 0xa401a88e10026 0x7e467805111d2) (w 0xe94029c35d1e1d 0x23a40148a9d11ce 0x233c01a88e100a2 0x2a7402988e680c3))) (q (q (w 0x238402888e90052 0x1752029c8cf006a 0xa942c188dd0a12 0x235402985df0f0a) (w 0x6c3da88db0c92 0x239c00988e50f5a 0x1444748029153a 0x1840d6803511c2)) (q (w 0xf3c03f406d803e 0xdc402085910366 0x142428b88dd114a 0x23442c1818d0baa) (w 0x1ed446d864911aa 0x239c47287ad0036 0xd44708029153a 0x7c03081ad119e)))) (q (q (q (w 0x144474806d0d5e 0x1d1478740138026 0x239c02980130f06 0x1444748029153a) (w 0x1242009c03511c2 0x7e1058c8511fe 0x6c46d80ed1ef1 0x228c57287668053)) (q (w 0x26ac248821b0e7e 0x4c1ce801f0052 0xf9c00d88db0e4a 0x2c200fc01b11b6) (w 0x1c9428c80f91532 0xe74248403587ce 0x1dca029c01300a3 0xb7c472830b043a))) (q (q (w 0x232c01a828300a6 0x4c00d88db003e 0x193c0f9401f89da 0x1ea435a8635114a) (w 0x14e009837111d2 0x79c007c48f001d 0x1ea435a863d1daa 0x17d4009801b11d2)) (q (w 0x2394276840511aa 0x162c7968ece80c3 0x14c46580610e72 0x1a0c472843b103e) (w 0x356469e88d10cea 0x13b400f840511aa 0x4d416282a480a7 0x111c42988e50d6a))))) (q (q (q (q (w 0x1dac47486f10aaa 0x10140298afb0eca 0x2344276801f11aa 0x14200fcd591a7a) (w 0x16da028c013140e 0xde43cc8583001e 0x1cdc39f8761119a 0x239400987a90cea)) (q (w 0x14e1768e56801f 0x1c43fe86051355 0xa427483ef10ae 0xb641a9804500a6) (w 0x236c25e87251112 0x4c3d4872d0036 0x3c3b3854900e6 0x19d400f88dd0e5a))) (q (q (w 0xa2007c05111ca 0x32c465405382da 0xe74468832d0922 0x6c46d87250026) (w 0x19d400788e900a6 0xa2007c05111ca 0x142c3ae84e70bd6 0x19d4472800f07ce)) (q (w 0x7c46e84bd00a2 0x3e00d88db0e4a 0x3c00fcc990025 0x19d414588e4801f) (w 0xe742488073140e 0x14600780130f56 0xa442b821b137d 0x6c46d82ed05de)))) (q (q (q (w 0x2bc11b8ce68053 0x226c74e8adf142a 0x1aec1aa86ab1196 0x1dfc2ba87b3003a) (w 0x1be429488e51e1a 0xe744688c990922 0x6c46d87250026 0x2e6c39c8039001e)) (q (w 0x1444748afb0cea 0x364082809e8073 0x92c39a831b114a 0xd541b688cb04d2) (w 0x3c3470e857500de 0x20424285290a56 0xa447286830a92 0x356439f8a070ece))) (q (q (w 0x23444308c990922 0x236c3928013073a 0x3e01c800f0036 0x6e47383490025) (w 0x1cb4741400f801e 0x6c5bb801e8053 0xe74248800f11c2 0x3e3c4a0400f8026)) (q (w 0x1da009c8c513a6 0x17c17b401b87fa 0x7e0e2815d02ae 0x3a01cc1cd001d) (w 0x14e27280518ada 0x10244408b1d0421 0x255c2818233010e 0x1b61a8800e80c3))))))) (q (q (q (q (q (q (w 0x1f2037c0f3001d 0xd5c0b8407193b2 0x1de07f800e80e7 0x33a03fc7a10031) (w 0x24644e3888512d2 0x2360d889508103 0x3a04cc3311291 0x41c007409d82ea)) (q (w 0x255411f89c0813f 0x71428889ec8147 0x2ae100857c8153 0x3a057c57b0dc9) (w 0x16740ec40b18382 0x2f619b895a816b 0x30e39285691645 0x3a063c22b1a55))) (q (q (w 0x4ac00740d78ace 0x274c000892481b3 0x4546a889ee8003 0x17ac1058a9281b7) (w 0x2a2c0fb897281bf 0x39613b86e481c7 0x1f2077c71516e1 0x1c5c06140f38b46)) (q (w 0x3c7c58781e505ce 0x14541f3849f0c9a 0x1f2061c725048e 0x17d402640f58f4e) (w 0x1d9c1ae896900ba 0xe8a07fc9350e8a 0x89c0d981af0cb6 0xd744b48885074a)))) (q (q (q (w 0x271a07fc0ff126a 0x218a083c0dd15da 0x109c53587191e2a 0x39c02e82150892) (w 0x271c0838a5d0f76 0x28841ce80dd0eee 0x271c782835d020e 0x41e19d800e80bb)) (q (w 0x2b7c59b86dd02b5 0x1c9c06e88630bd6 0x1aea085c215084e 0x42c00588590dba) (w 0x42e06e8727042a 0x1d9c1b181090099 0x3194007404d8e72 0x2b7c0268919065a))) (q (q (w 0x221432787650cea 0x1c9c2fa873912d2 0x1d7c3bb80dd0f6e 0x3fa026c39d00ba) (w 0x24a07fc05d1eba 0x13607f805d009a 0x37202ec279001d 0x15ec00c40938f42)) (q (w 0x21e46ec831281ff 0x1cbc10282f30456 0x1f43d380dc8213 0x28208ac019009a) (w 0x2cb43148d3d004e 0x271a013c67f0d3a 0x45401080270126 0x13403e89690c72))))) (q (q (q (q (w 0x9e00c89c100ba 0xafc38c82af0809 0x13b401380c90466 0x9e00c804d00fa) (w 0x1c45c809300ad 0x174026807d004e 0x24c03e40278032 0x1e9a049c019009a)) (q (w 0x1f404980dd0102 0x9c00c805d009a 0x24e3d080a6804f 0x24c02b810b1171) (w 0x140c026807d05b6 0x202049c019004e 0x73c43b87a70192 0x13403e808f048a))) (q (q (w 0x3740498027010e 0x20601387270032 0x15c135802b1171 0x68c10189731eba) (w 0x1e640148be30d7a 0x1d5c39781151486 0x193c026807d0712 0x38c03e4029804e)) (q (w 0x15c03e4093809a 0x21640b54057809a 0x24c02b88b90056 0x258401487a11eba) (w 0x9c327804d00fa 0x20d404485ac8053 0x1e8402b88b9110e 0x19cc5ea8b9104c2)))) (q (q (q (w 0x11642f486870d6e 0x1d5c3978115004e 0x13403e838905e2 0xac42c88628113) (w 0x80a015c64f11be 0x24e34987a1173a 0x22e404980571eb9 0x13403e80290056)) (q (w 0xa604480270c9e 0xb5c74a8c671171 0x13403e80290572 0xa600c82f1022a) (w 0x14740078a1700a9 0x1c276804b017e 0x13403e8e951b82 0xae0138081022a))) (q (q (w 0x194413681db0bb1 0x82455a88491db6 0x370439781090456 0x3c0202ace9500be) (w 0x218c08d800f1d8e 0x9c74a802b00aa 0xa406e804d00fa 0xa61748115073a)) (q (w 0xcb4015c0fb001d 0x309a02ac0270e4e 0x15c38f832d06a2 0x20601488b9004e) (w 0x1c9c1968279184d 0x20601480270102 0x62400787271b89 0x1540408863004e)))))) (q (q (q (q (q (w 0x9c03f8056804f 0x1f406e80291172 0x178c48c4027809a 0x13403e8897004e) (w 0x113c173402781ba 0x126c6d540298e4a 0x1562cf807c809b 0xbf202bc579001d)) (q (w 0x25aa03fc6ff0e1e 0x1b44ad40818276 0x24e013894e8113 0x9a02dc05b004d) (w 0xba44b140a1847e 0x2fe38f8a72814f 0x2d22064c1010cd9 0x17d406d40e38c9a))) (q (q (w 0x3ee45189e081b7 0x7d2084c7291401 0x15ec313410b8526 0x45e32789a4822b) (w 0x74a008c01d0021 0x21c11c401d85aa 0x20639480808243 0x1f82091c2f30939)) (q (w 0x13040c741278982 0x2e327800a8257 0x40a097c4b10581 0x21c12b41038a36) (w 0x4de1dd8452826b 0xf209dc57f1d85 0x21ac042403d857a 0x44e0c58112810b)))) (q (q (q (w 0xd0209ec36f1dd1 0x97412d413f8e4e 0xc616b80308287 0x1f20acc72f00f9) (w 0x1d4c03e415b8e5a 0x5863aa807c82bf 0x1f20b3c62b00f9 0x1ea403e41698f0e)) (q (w 0x5b61c4807c82d7 0x1f2047c08f00f9 0x1af403e416f8d6e 0x5d61bf807c82e3) (w 0x1f20bec63100f9 0xe4403e41878b52 0x62e1c7807c8313 0x1f20c6c38100f9))) (q (q (w 0xe3403e418f8706 0x64e360807c8323 0x1f20cfc62f00f9 0x1e6c03e41a18b4e) (w 0x6de3cb807c8347 0x1f20ddc79900f9 0x1ddc1ca407d8f2a 0x1263bb80488383)) (q (w 0x1ee20e3c7770735 0x1ddc2d941cd8eee 0x5960b2800e839f 0x3a0bcc179001d) (w 0x3a400740f181e2 0x3ae075800e81d3 0x3a0e9c347001d 0x3f400741c98392))))) (q (q (q (q (w 0x5ee0bd800e81fb 0x3a0dec1bd001d 0x15c400741d78ac6 0x7460e8800e83b3) (w 0x1b92007c183001d 0x66a0c1c0f5011e 0x2c5c0dd85d502e2 0x66e38086ff00fa)) (q (w 0x23a0edc171012d 0x28fa0eec6ab04ce 0x273c6ae41df939e 0x194c02684a283cf) (w 0x13413d41eb939e 0x25c4e781eb00c6 0x25a026c653093e 0x7ae2ea8b170162))) (q (q (w 0x1c1c443818b012d 0x16944a841ed8dfe 0x219a0f7c58301e6 0x1f20f9c02b01d2) (w 0x1aac0d141f58326 0x1bc02884e283ef 0x81606b8a788407 0x3ae07580fd10cd)) (q (w 0x14a07ec55f14f1 0x188a029c51700de 0x23c4ee42098752 0x8461d486088417) (w 0x8662168d8b0869 0x57c112c1e50529 0x89e0b3871102c2 0x1f5a0bcc1790355)))) (q (q (q (w 0x1f20d5c727010e 0x57c752423782b2 0xc5c60a423982c2 0x8de07a8236847f) (w 0x89c03881670449 0x6a43fc407181ea 0x59c03e81b70b82 0xdc34842258af6)) (q (w 0xde28d80650d62 0x194c24f87b314b1 0x63c0c680968487 0x85415b820c831b) (w 0x91e541869e831f 0x91c28b80f91395 0x95445e8acb00b2 0x38cc48f42478e4e))) (q (q (w 0x23c51b861f0bbe 0x52c0bc83550382 0x1b4436786ab00f2 0x16fc0d381568297) (w 0x25c0788f5d0296 0x1b3416682f500be 0x8740e28c9903d2 0x55e0c7824e8297)) (q (w 0x1b3423b806d0296 0x55a0a5c6d30cca 0x11dc036814b0566 0x52e36986650d9a) (w 0x256c4128009011d 0x209c76f40098d56 0xcdc002885d02f3 0x37418f831d0012))))))))) (q (q (q (q (q (q (q (q (w 0x87464c823f0abe 0x1524036814b02ae 0x1b3c36684770cea 0x260f486d30cca) (w 0x24a20a5c76b066d 0x5640dd816d1052 0x157c0a5895b104a 0x152411f85370a76)) (q (w 0x199436784770cea 0x1dac4ad414b80da 0x55e33a854900da 0x14dc0818b4b1331) (w 0x23c3f289e505a6 0x19d406e80a102e2 0x240a5806d0d9e 0x26aa0abc15703d2))) (q (q (w 0x55c07c8729051a 0x2664c80090296 0x1b34036818f048d 0x2415b86d30cca) (w 0x2623b866500da 0x240eb81d3047d 0xa1a004c66508ee 0x3400b8015078e)) (q (w 0x157c28b80f90e52 0x55e07a82248297 0x256079815b0129 0x1f1411184b70221) (w 0x1acc100884f1006 0xa9457f81e3053e 0x2544e98ddf07fa 0x266411280450bbe)))) (q (q (q (w 0x19d4036889d1302 0x8c246411181ea 0x442011c3fd079e 0x195c33486651456) (w 0x4460368477056e 0x1524088876b13c9 0x892088c06d0cea 0x1cf42fc8023011e)) (q (w 0x1cdc37886f30e76 0xee442d863f0ed2 0x5c00a8e47012a 0xb4c75281e5001a) (w 0x19d42a481110546 0x8e2af80f508ee 0x446079815b00f9 0x271c31f83d11999))) (q (q (w 0x348a0b6c99913ca 0x3720c7c6750a92 0x5b407a818f07a2 0x1b42a486750046) (w 0x5840af8e46831f 0x7060eb8e46834f 0x78e0c784770cca 0x7060c784770381)) (q (w 0x8dc489866f145d 0x1e4439e87688447 0x88c2c184f3018a 0x21ec4af85f703fe) (w 0x3d4088898f095e 0x5b459c83d7004a 0x26345a68b5d0cea 0x78c088898f0a92))))) (q (q (q (q (w 0x195c0c780f5034e 0x8c23b81c10546 0x89c11240c580da 0x31431b8a37011e) (w 0x1d8a062c0f508ee 0xc1c10f87c5042e 0x8dc1aa891f033a 0x160c27a8c570346)) (q (w 0xf340ab85a507fa 0x2d742578b4d004a 0x19d42a48111139a 0x5b44ba889101ea) (w 0x264c03685490cea 0x31411c80231382 0x75c752402388ee 0x11dc06280230cca))) (q (q (w 0x28ac0eb80da8047 0x5d409640238046 0x14440d181a5047e 0x3cc0ad84fd0a0e) (w 0x8fa012c01503ca 0x146c05b81a3031a 0xf0c21684310b7e 0x79400b80150dda)) (q (w 0x11dc343864d106e 0x2de011849f01ea 0x10b4027851b047d 0xf0c0f2849f0dda) (w 0x194c00b8015001a 0x8c07a8477056e 0x8a006c06d016e 0x1dac05e40158ca6)))) (q (q (q (w 0x68c4d680790a2a 0x127c07a81e70342 0x1524025803300da 0x127c07a86ed0cea) (w 0x19a407a82250046 0x6340d081a2802f 0x1bb400b82d90592 0x127c07a800d002a)) (q (w 0x92006c1d70046 0x444389816102be 0x2407a8477001a 0x560028026801b) (w 0xa6c006401781ce 0x1524028816c809f 0x75c02780db0cea 0x199412140b780da))) (q (q (w 0x11dc0eb804f18f2 0x28205bc0b700da 0x36c05b895b00a2 0x1b400681d7009e) (w 0x1b9c2e486e8801b 0x24941b18a0b001a 0x31e4316857b0686 0x2de03685690abe)) (q (w 0x2dc4ad857b1025 0x157c63c862d001a 0x89205bc06d0ad2 0x18b405b80f502be) (w 0x1b42b4855f18f2 0x9423680ae816f 0x444389816102be 0x26641e88b4d13a6)))))) (q (q (q (q (q (w 0x342a480f50412 0x9603680b7138e 0x12c425980ab0995 0x18fc1e884cd09a6) (w 0x1ecc104899902da 0x152401280a112b6 0x17d44c0889d001a 0x9603680b7138e)) (q (w 0x96012862d01b1 0x1e2055cbb70431 0x28401c80f501e6 0x74036895b017a) (w 0x3432980ab0096 0x131c24f80250bea 0x146c00e80bc804b 0x1b400684c7004a))) (q (q (w 0x2ae26f8dd4804b 0xd8c057c0a71249 0x41c00940b786aa 0x60425e892506c6) (w 0x145402880ac818b 0x28842c189ef035a 0x25041ae8dd7074a 0x36a2056c8c5020e)) (q (w 0x22dc12082a1035a 0x3c9a056c0ad0a32 0x2b405040e7840e 0xf45508924815b) (w 0x34c083805d0026 0x13a44e98475001e 0x14403b80c50496 0x266439488c51442)))) (q (q (q (w 0x279405683a5035a 0x260c4a0403d8142 0x22dc00387ef029e 0x96a062c0f902a2) (w 0x2a9c10f8661194e 0x33671680cd0e8e 0x334069c1071281 0x10e422088031012)) (q (w 0x314492813d1432 0xe940d680a5007a 0x26644f2889d0142 0xc790403d815a) (w 0xd8c1ae80b7073e 0x2b44cc89e5007a 0xe8c1ae80d28007 0x6da001c06d0006))) (q (q (w 0x101201ec08f02d6 0x256a050c2950222 0x296009894106ae 0x24ec33f863f1a61) (w 0x1cc48f40ad925e 0x2ddc062c891016f 0x14244e940ad815a 0xd5c1d28b69036a)) (q (w 0xb740568941124a 0x1c1c4d98e2705d2 0x18cc1f483cb0e36 0xc5400280930076) (w 0xe7409982ed05de 0x2b602e806d05d6 0xe7400280510125 0x24c0da8050819b))))) (q (q (q (q (w 0x2502096c39d000a 0x28a43b3413d84b2 0xaf415d8235027a 0x1b406683ab074a) (w 0x2b42a4812d00ba 0x1a8a056c2eb05d2 0xbbc606400d801a 0xf2c25189ee819b)) (q (w 0x2794025809714d2 0x110c094812503fa 0x8bc01d88d302a2 0x32418c831b167a) (w 0x5645488002824b 0x4f2092c1250e16 0x2b4092812d820e 0x26641aa88c5066e))) (q (q (w 0x29a40fe80d0824b 0x139c0f883cb019a 0x3e40cc89e50262 0xd452f85190e52) (w 0xd6032825f0482 0x3464f782b91179 0x193c4cc802113c9 0xae44f7824f117a)) (q (w 0x4c65b18933043a 0x27f435585d9036d 0x54c18c811f032e 0xeac1d181ad06aa) (w 0xba41ce806501a2 0x4cc06087010dfe 0x844cc89ab0f46 0x24944d587a30c72)))) (q (q (q (w 0x72454040c18262 0x30406940d18292 0x634113803c8183 0xc7201ec167011e) (w 0x3762069c0f100ee 0x39c17c82850912 0xba44d5803b0456 0x8ea098c20d0e52)) (q (w 0x312034c06902f6 0x174175893b05d2 0xc62062c06d13ca 0x3cc420441498316) (w 0x224405b825f000e 0x2794083893b00ba 0x1bfc386805300da 0x564067891e829f))) (q (q (w 0x25d44488053029e 0x1b44f2870d00ba 0x56405b40538dfe 0x24ec4f280530146) (w 0x174448810700da 0x41c49d4053873a 0x17444880b780e6 0x53e03689e4819f)) (q (w 0x8f40abc0d10be5 0x214408d811d01aa 0x5b617e8e01040e 0x6240688bd103d9) (w 0x2142068c31b01aa 0x278a06ac213040e 0x1ac20bac3111db6 0x87430389930f86))))))) (q (q (q (q (q (q (w 0x41c4b183191276 0x72402f80d502ea 0x41408f811b03da 0x247c003816d01a2) (w 0x28c0138053019e 0xe7406980c5029e 0x247c039893a804f 0x9c394816d020e)) (q (w 0x1744488053029e 0x9e062839d01a6 0x17444880b7029d 0x15ec0c14053923e) (w 0x14ac6eb848d00bf 0x281c33d84850a52 0xf844c989e30ece 0x273422e896b08d6))) (q (q (w 0x144125812b09d2 0x6040f0805d12ea 0x24ec39f815101aa 0x53c18e8729020e) (w 0xe7401380d300a6 0x1a0c15e84e080a7 0xeac14b835b0cf6 0x6d45108a071a7a)) (q (w 0x1744ba889100a6 0x41c49d814f117e 0x160c0fb4027804e 0x14e1aa84f71a26) (w 0x9e01381d312a9 0x1742051c1a10205 0x6842eb404f809e 0x844237803c816f)))) (q (q (q (w 0x25a01ec16b0752 0x1922062c2b50322 0x4444e940cf81ea 0x152406c8b4d02be) (w 0xae015831481a3 0x28a069c51b0c35 0x62404b40a38122 0x3662b4814a81ab)) (q (w 0x416495886d09c1 0xc5c3c7856909c5 0xc5a07ec51501fa 0x1ac208dc16102be) (w 0x6208fc03901e2 0x8cc105412b81ea 0x5c438a81108297 0x53e07a80a905fa))) (q (q (w 0x219a0a4c22f0291 0x5440ac8a5101da 0x172c0fa416d8192 0x57406c80f30152) (w 0x31dc272871502ee 0x22dc03f857f05fa 0x1ca428b80f91596 0x24c410e820e82eb)) (q (w 0x1fc2bd85dd0bc2 0x19c5a585f90aae 0x80466680f11c3e 0xf4471b895903fa) (w 0x9c33f88710c7e 0x1fc08f894880ff 0x2434049808900ba 0x77411989dc80ff))))) (q (q (q (q (w 0x101431f89590d96 0x13b401388711292 0x1fc003811f02ef 0x11bc60a407f8126) (w 0x59c2bd808f1322 0x44406281ba823f 0x316079815b102a 0x5d603f8ec502e9)) (q (w 0x49e03f8517024e 0x56c0798bc102e9 0x5d603f851712a2 0x1d4059812b0bb5) (w 0x5541f08add001e 0xe403782030f7a 0x13b4032851700a2 0x1fc02e812702ea))) (q (q (w 0x17142e581ba8073 0x1ac63b823b02ba 0x62c0f680ef110e 0x7c0458091045e) (w 0x145c01c815901f2 0x804041401f80fe 0x38dc70f8ccd0bf2 0xf4431f867f00ce)) (q (w 0x19e43880890073 0x174405881d703bd 0x2564329849f00f2 0x1b92035c0f30a1e) (w 0x7640068c1502de 0x79a037c05d03ae 0x1f4405881d103b6 0x194c24f862500de)))) (q (q (q (w 0x2524035895112b2 0x22b4486809300ce 0x1b4013805d003e 0xff408f40678256) (w 0x68402a84f7139e 0x8744ee406b8b06 0xd546a3830d07fa 0x10140ee806b0346)) (q (w 0x1ae4a8810f1292 0x1e3c04b822901f5 0x74426089e907d2 0x1394271823b0162) (w 0x1ac28a864914f2 0x256439480770496 0x7c48688ad004e 0x19e095806700a2))) (q (q (w 0x1ae05881a10fa1 0x5c4047804d056d 0x273c0f3881902de 0x194c24f806f00d6) (w 0x7c02e895102ee 0x136049895900ce 0xe604988710071 0x127c287806f0ba1)) (q (w 0x3cc01c89490ca6 0x22b402e8027009a 0xe64ac895b003e 0xe2026c1590291) (w 0x17a01cc06d0256 0xfd457f849b08e6 0x139427481fd0a2a 0x1dc064818102da)))))) (q (q (q (q (q (w 0x19c00f89590e52 0x256c33f803900a2 0x6200fc02700ba 0x7ac0c581a302e2) (w 0x19c00f80f30a12 0x4ac036803900a2 0x127c0278818803f 0x13e0ea882c8073)) (q (w 0xcc0f3804b011d 0x1a72019c49f0146 0x28ba02fc63f07a2 0x17c489887b00e6) (w 0xce00c80f50066 0xbe202802f0295 0x3d4017803701a5 0xba402681c50032))) (q (q (w 0x7c013803300be 0x1c0c38c8cee805f 0x7742bd82950bba 0x101402081670032) (w 0x274c205863f07a2 0x127c0b881e68067 0x35dc0e2801901ea 0x266428d80650d62)) (q (w 0x62019c0f10066 0x8cc08e807b05c2 0x102c1e884050082 0x7c0178032806f) (w 0x2ddc497402f804e 0xe416381028067 0x3d402780c50066 0x3cc013805f0032)))) (q (q (q (w 0x66a01cc02f0a22 0x3d40a7817101a2 0x1fbc07880a90032 0x14440798bc107a2) (w 0x9407b404f82b6 0x13c4cc801901ea 0xbc07985110072 0x9602e8093004e)) (q (w 0x21bc14081ff0285 0x19c434683ff0136 0x72c089880d1a36 0x331c08684471046) (w 0x156c1c587c91b06 0x19fc42e88af1152 0xbe002851f00be 0x8cc0478dd903cd))) (q (q (w 0x1ac04b403982b2 0x12c3b580310a92 0x6407a849f0072 0x6c401782e9009a) (w 0x147c02f83310cfe 0x9c049805d000a 0x1742017c01f004a 0x6407a849f0fca)) (q (w 0x143c002851f0cfe 0x17c198802f01e6 0x9c02e80250a3e 0x1b400f8093000a) (w 0x934006828c800b 0x1f44d682b11c1a 0x17140af81930346 0x57406c81c50b96))))) (q (q (q (q (w 0x3e42bf8c7709ca 0x3600285170e52 0x21744628179003d 0x209c4554025801a) (w 0x1cc7ba402f9ee6 0x231400f802510ba 0x5a45224025801a 0x53405c842300f2)) (q (w 0x14246b682e300c6 0x29446ec80f3012a 0xec1158b3d151e 0x6040988151009a) (w 0x564394820d05d2 0x9c5bb8f748063 0x231400f80050062 0x3600680251152))) (q (q (w 0x1ca4028807709c9 0x3d4c01f869c804b 0x1d9439e86291ab2 0x41c01940318cfe) (w 0x17426380310c7e 0x33a018c005004e 0x251c1148019013e 0x138c26089e907d2)) (q (w 0xc428a80fd004a 0x2b4099805100ee 0x34002801f0e52 0x92c08380a48063) (w 0xc4028872900ee 0xe6002800d0266 0x3c22681731541 0x11d41fa89990082)))) (q (q (q (w 0x13a428a89d30796 0x94083809f0496 0x9c028807700ba 0x1340c080c90e52) (w 0x2b401c8031124a 0x1b4002801f001a 0x2da449b400583a6 0x3637a873f19ea)) (q (w 0x8fa007c0e90055 0x2154049401f81ae 0x22ac41388a8804b 0x217403b8f7302a2) (w 0x7240de80968057 0x1b6c0348dc88063 0xe639480f10a1a 0x90428c817b09c9))) (q (q (w 0x10633f8854807f 0x256c33f8a070921 0x355a027c05d004e 0x15ec047829503fa) (w 0x842028b2d02ce 0x19fc01980390c7e 0x24c2bf81070e52 0x6402780f10082)) (q (w 0xfc013800500ba 0x10404987290afe 0x9c002805d01e2 0xda42a881188067) (w 0xf44097863f199a 0x1a0433c8118807f 0x22741e8812f007e 0x2fc45b1403f9302)))))))) (q (q (q (q (q (q (w 0x194c08389411266 0xfe01f899900ca 0x84c3f7815714ed 0x194c30580c10096) (w 0x13b401b899900ca 0x24940ac800705d2 0x13c0788093007e 0x9c002805d0032)) (q (w 0x8745b140078066 0xe401084050416 0x41c4a0857f1332 0x17400c80f1000e) (w 0x13c0198027000a 0x90408a8030806f 0x249201ac065006a 0xdc01084050296))) (q (q (w 0x15fc01a89990072 0x9c0788033000e 0x14027801900ba 0x2cbc7a98504800f) (w 0x1d940fe86f50056 0xce33f863f165a 0xd6459887b0879 0x142c12284ad09cd)) (q (w 0x22ba01bc729097a 0x2cbc08c83bd0602 0x360c3b286f50de6 0xe633f8d3d1c26) (w 0xd401c87e516f9 0x24c39480770066 0xcc2019c67f10aa 0x94a01ac09300be)))) (q (q (q (w 0x18a434e85490796 0x2a8201cc0350c7e 0x148c43780e10252 0x54409d81fd040e) (w 0x22cc48980ad0192 0xd439480770072 0x29c03180d4806b 0x1bcc09c40398c16)) (q (w 0x21a448d8765083e 0xd5415d82bd014e 0x6d45108a070756 0x23c01b803f84ea) (w 0x4dc34e403780ee 0x80439e873b0aaa 0x19fc43787650ed6 0x9426380370c72))) (q (q (w 0x19fc01980350816 0xd541d080ae804b 0x860da8021074a 0xe92019c1590071) (w 0x24940268033024a 0x6d401089990802 0x1c01288c5015a 0x140138019009e)) (q (w 0xf0a002c06d00ba 0x74c002400785da 0x266416a803c800b 0x148a010c019011e) (w 0x12012c71d02b6 0x9e013867f15f6 0x74c00280030111 0x6a40e34003804e))))) (q (q (q (q (w 0xedc00486410bae 0x9f4121801d0fe6 0xccc16a87b3093e 0xdac0238012800b) (w 0xec43340099282 0xe001805c8027 0x205a004c0091249 0x1ce43928215141e)) (q (w 0x21b4282401d8006 0x2232013ca071252 0x2434649803f0236 0x19d408383ed004e) (w 0x2c7410a88170c22 0x4cc04387250a06 0x67c16540338006 0x184414a83ed011e))) (q (q (w 0x1c942818215102e 0x10140018167010e 0xcc0288b1b0496 0xc02e80770e4a) (w 0x42200ec1d3003a 0x4fc11684d90156 0x191c6f583ed05fa 0x2c7410a8611019a)) (q (w 0xc04387250a06 0xbf200ec01d0266 0x8b413988b105de 0x140c58e82151bd6) (w 0x2c6c00180870e4a 0x2a6c19540338006 0x140c58e8215084e 0xc07c80870e4a)))) (q (q (q (w 0x7600e8033006b 0xc20481470109 0xc39282528067 0x743928032806f) (w 0x1c9400140338006 0xee1f380028073 0xa01ec7270005 0x193c001403f842a)) (q (w 0x11e0f480028083 0xa025c5eb0005 0x1834001404d8c1e 0x17e1f78002809f) (w 0xa031c3ed0005 0x1a4c00140678c06 0x1ae10d800280d3 0xa037c6110005))) (q (q (w 0x235c00140758d0e 0x1ee224800280f3 0xa03fcdf30005 0x35440014083998a) (w 0x25e72e80028123 0xa04dcadf0005 0xc3c00140a385fe 0x29e0918002814b)) (q (w 0xa054c4990005 0x7e400140ab8216 0x2c62218002815f 0xa059c6bb0005) (w 0x262c00140b98c8a 0x31632380028183 0xa043c0870005 0x2fc00140c99206)))))) (q (q (w 0x3365878002817f 0xa067c8590005 0xfcc00140d190fe 0x356213800281a7) (w 0xa06cc8b50005 0x4400140e1822e 0x3a61a280028023 0xa005c00b0005)) (q (w 0x6fc00140ef8372 0x2ee05d800281e7 0xa07bcae30005 0x9c400140f98822) (w 0x3f60e1800281f7 0xa081c1210005 0x4d40014085810a 0x213))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,9298122883533953269857),(1,228),(2,8892235973164501090400),(3,108313909018756),(4,5111694643030110508097396628488288),(5,132501419892839),(6,623986464194189560489871654937),(7,89070643617857),(8,1153054011530281062),(9,7859177755599166390404),(10,14227611673),(11,116558434132033),(12,240),(13,2150192940648630472857040875757634),(14,1135024216300372034),(15,8634071639125399175320),(16,9298028277155251404872),(17,8892398118149148360800),(18,41543324335836401767066720400428744801),(19,3894683195378651679422669123854361),(20,8892375604550803562701),(21,7859051649310430601240),(23,5608373184098944090118),(24,11678261401),(25,1135024217038569538),(26,14295441510),(27,66498779292607692693209185),(28,2007253),(29,14295834821),(30,245),(31,165),(32,1974505),(33,3837251568588969656337),(34,13423403111),(35,16175177772),(36,1076488965479981159),(37,1859747),(38,129757942939812),(39,1099008067021586596),(40,14832803936),(41,633863385114819247494014689302),(42,122610244370528),(43,16980353237),(45,14228119617),(46,44),(47,14295801989),(48,1126025815219691622),(49,14295867589),(51,15906660549),(52,16175177933),(53,1351813),(54,253),(55,1099005867595432100),(56,4888650044669473167813821923639392),(57,4611978784842451361798),(58,16175177963),(59,1745045),(60,140754468872412),(61,16980517090),(62,9445859000902036996222),(63,135805525622948),(64,1067470223769706658),(65,129757943062724),(66,1108019662175002726),(67,1859686),(68,12885917760),(70,963886881375977558),(71,132507191197798),(72,132507057733756),(73,14228652116),(74,968391031161602144),(75,128657491927237),(76,954873085051469896),(77,15839592611),(78,1319067),(79,11678261344),(80,42540367076656659825509152104693678176),(81,132505446981676),(82,16174841900),(83,1044955524368883891),(84,1153054011731583177),(85,140753663295532),(86,12013019161),(87,16174678152),(88,1499284),(89,1099010816068583526),(90,77379370009135229238321248),(91,77379369959565393478533216),(92,118210990227558),(93,972894078013317222),(94,1135023667216056444),(95,139104395493478),(96,990910679573143700),(97,1085493418573504608),(98,117111478583398),(99,70125077059526878655873173),(100,135255903486054),(101,4686035998006391038007),(102,1099010816002031812),(103,127555161235589),(104,116559373869158),(105,100615582711910),(106,1253523),(107,14832853205),(108,990909029500092564),(109,130307497607292),(110,17181605972),(111,1044961021927170211),(112,16376537323),(113,1085493418036633764),(114,633898146676459638310974324833),(115,127555631186083),(116,15973408870),(117,959372284619038784),(119,77380255551942605093486797),(120,1253525),(121,2072827),(122,141303418437728),(123,129756667912294),(124,8892321552557503971476),(125,14295834787),(126,9224480056517621899427),(127,1908838),(129,134153908559974),(130,460545734469137488663927832592),(131,187),(132,9445831976555493564518),(136,9445858996502446194784),(141,1130515666857607233),(150,1135007169977524287),(158,9297996782744185086015),(160,117108324352147),(162,38388006895668355785924614),(172,16577388670),(176,16846119038),(177,105563317854232),(178,14698111123),(179,16576921702),(181,141303418986622),(184,132507191599230),(190,131403384602726),(191,9076897086833690034331),(194,20937876475001057692959566288476381200),(195,122610245099646),(209,1153052361390276734),(213,1126025815018365030),(221,9445859000900962992254),(230,1157563655585259617),(231,1157563658806485089),(233,193),(235,14832853088),(247,552179290609664534924084453440),(249,105563989123136),(258,1098998720098902164),(262,1351724),(275,9261337509270549151846),(278,11208515686),(280,11745419366),(281,12282290278),(283,75566756128536620809830496),(287,1053962173263904920),(293,9003002018100078084192),(305,74357498213433237096063031),(311,7896161326732772384852),(319,604181237950603217842424029248),(324,1135038513643356337),(328,1015875),(329,16174686252),(330,9076870068534930620518),(338,495452590436966473),(357,9298240007368015970349),(359,1053944579265749037),(399,954868686333870134),(404,1099010816002007204),(421,77380144830940816575168608),(422,5192841618348624176098336503431264),(441,311980235037580650697946431494),(453,35737819275309),(481,108312768168068),(514,14362935495),(516,16577388646),(522,38085258972452033805811718),(554,120407396073604),(561,38388006841625159854907437),(578,32040076413534074370097218),(584,524346),(591,132505178546272),(596,941364485729419361),(615,15638012006),(650,119311307448416),(654,977398781112287329),(655,10201563160),(657,977398780306587745),(687,121510733455456),(701,16175145062),(747,9445732885816805687392),(758,16577650790),(778,67626139820100),(823,563003834994483255),(847,70126147164364328548991108),(993,68725986992187),(1000,5192893612737263701714228334493792),(1042,69827377856604),(1055,33249297426088228964196377),(1066,68726725288021),(1077,1031434278112796774),(1105,117112149655684),(1200,1053962173800874068),(1244,572010483352526873),(1255,16174686366),(1283,8389492795),(1296,53330676531225),(1345,125909316288644),(1405,8523849836),(1485,8523849820),(1497,15369388180),(1526,563017030879158357),(1559,15905841277),(1560,74356833937019841417511061),(1574,141304223744064),(1583,2072640),(1584,2147688455),(1658,1135009372893569078),(1694,8389402715),(1698,3800421139085892444185),(1699,391851654649405465),(1702,9076798001593970114583),(1703,3800421132487614578713),(1708,8389484589),(1732,4161200135),(1754,9003002016999425630355),(1766,16979787800),(1974,102266796236867),(1991,391847256401567769)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2480436 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0xa085c34b0005 0x2ecc001406180c2 0x44e1948002821b 0xa06fc0df0005) (w 0x36c001411590d6 0x30e061800281b7 0xa014c0290005 0x6ac00140e381c6)) (q (w 0x46634f8002822f 0x1ba001ca830005 0x47601c805f00d6 0x115429d8db50281) (w 0x228c11f811702fe 0xe401d80df019a 0x47401482e90812 0x212014c0870af6))) (q (q (w 0x8fa066c4090072 0xa4066411d8a4e 0x19a41654029806a 0x83445181170102) (w 0x31426780df0206 0xd6066803901ee 0xd2009c0ed0025 0x40400940298052)) (q (w 0xd620480848027 0x7600e80330051 0x148c0b281870a8d 0x58406b820508aa) (w 0x62014c8a30072 0x1d7c00e40338082 0x19bc083892a8103 0x20448783bf0782)))) (q (q (q (w 0x7405f80188103 0x61c202401d807e 0x39403e829501b6 0x23c2bd8109044e) (w 0x59c04389ef02d6 0x740408290810b 0x18607980608103 0x25f4059c03f0165)) (q (w 0x260401c8afb0cea 0x760408061003a 0x204074808f0031 0x8c4064401d803a) (w 0xf4059801880c3 0x1d6c175871c8103 0x258449a84c30167 0x73c0348075140e))) (q (q (w 0x21c39c8bed01ba 0x19d42f6803d003a 0x2cc4a040bf8102 0x15ec04882630986) (w 0x642f6803d010e 0x24604080bf124a 0x154c41286750101 0x24400e826f0002)) (q (w 0x16e02d895a8003 0x1ee043807b0031 0x5f403040018002 0x215449a406182ce) (w 0x102c0424091940e 0x19d419980910042 0x401e8081003a 0x154c30a8bec8043))))) (q (q (q (q (w 0x1bc02783cb0cea 0x861a48020810b 0x24c04380850179 0x13ec14a4085803a) (w 0x3c401881530512 0xf4043806f08e6 0x2ec02c80cf0a3a 0x35411683c30206)) (q (w 0x1bc040801d01a2 0xf407f8087007e 0x3fc01f8061010a 0xf4010800102ce) (w 0x3d4050400180f6 0x860b38087011e 0x23c07a80ef044d 0x860108701010e))) (q (q (w 0x127c054801100e1 0x23c2bd80f50042 0x30bc0404011810e 0x46401680ae8043) (w 0x1bc00e800505aa 0xf401f808701fe 0x74010805b0032 0x3c0f940058002)) (q (w 0x140088018801f 0x34a000c06d0002 0x30c2002c11500ca 0x8cc01a80b10172) (w 0x4174803d0812 0x228a000c001000a 0xe406c84e900d6 0x302002c0fb0076)))) (q (q (q (w 0x4628a805100ee 0x762eb86d100fd 0x10c110819506e5 0x43c6a78d4709ee) (w 0x3e3c08780528043 0xb6000863d07fa 0x122018c55f0a8d 0x44c37384a90116)) (q (w 0x83414980a300c6 0xe402380ab014a 0x124201ac0010066 0x1dc058890d0196) (w 0x3db201dc1d3128a 0x2c40a28043820e 0x1dc3af81cd006a 0xec0da8c6103a6))) (q (q (w 0x22401ac1d302c6 0x26e4492403b83a6 0xec03680770162 0xd60e98163006a) (w 0xee05880c70025 0x149c05880430909 0x13404d80970026 0x2bec6ac86750d06)) (q (w 0xd4263805d1736 0xf40708033007e 0x41c004401383a6 0xfc01980130076) (w 0x74c01a80c300da 0x26c00780b08013 0x2bec2318675063e 0x2244a280930922)))))) (q (q (q (q (q (w 0xcc02e8009002e 0xb3c0fd400983a6 0x41c025822b01ce 0x2400c4013801e) (w 0x3e4071801e8013 0xa404b401783a6 0x2404d804d00be 0x41c013401f80ee)) (q (w 0x243400b801f0cea 0x1dc070803f0162 0x74c01c88ad128a 0x313402b8078802f) (w 0x5a013c1d312b2 0x24013895b0066 0x5e0e9805d12b2 0x18f4438802d0041))) (q (q (w 0x860e9800107fa 0xe4041827f0099 0x27c05b402783a6 0x1bbc014c2c7139e) (w 0x9c1e58413091e 0x25441fe863d01ea 0x30c4a48045012a 0x9e0e9800100a2)) (q (w 0x1c74075806709d1 0x58425f80a701fa 0x9c0348075047e 0x5644ac80390066) (w 0x24340e980510012 0x11404a89510042 0x5c07a80c31292 0x400488ad12b2)))) (q (q (q (w 0x1f0c248401783a6 0x24c0e98c5f12b6 0xa2010c1d3002e 0x27c3e8402781ea) (w 0x8fc0b88055016a 0x1bbc08586ed00ea 0x2407a849f004e 0x75c11f402783a6)) (q (w 0x9e0e9802701c6 0xb7c1848d4d0119 0x1aac4868491054a 0x3c03e83550162) (w 0x177438887170376 0x24027807f0136 0x40e9803f007a 0x1b4404f834c801f))) (q (q (w 0x2401180f502e2 0x24346a2808c8047 0x58401182370222 0x7bc0078069047e) (w 0xfc0138099008a 0x22b4019803d01c2 0x8407a80170126 0x74c00089590012)) (q (w 0x2c4009805c801f 0xfc01e82e901c2 0x94102401383a6 0x7c11f8067097e) (w 0xf401f803301c2 0x3c031811b00ee 0x1401b81d30012 0xaec15e81850a92))))) (q (q (q (q (w 0x288469e83ab0032 0x6d402e80770012 0x4b2002c00f015a 0x1400783a50162) (w 0x1dc00781b500da 0x3c01f802a800b 0x1428f8005002f 0x68c04e801c800b)) (q (w 0x12fc02a80310376 0x384085811b047e 0xcc15c835501ea 0xf41d583a50032) (w 0x3c002800900a2 0x244a00ec1d3007e 0x7e43d892f00e6 0x42c341811d0209))) (q (q (w 0x362415c876500e6 0x3d46ac83a3001a 0x74c007838b0012 0x10541fe883e801b) (w 0x341ab886d126e 0x3c6ac80090716 0x1d9a004c0010c7a 0x243c67a891b0036)) (q (w 0x22006c0010c7a 0x6401e80e10082 0x6cc0d7801f001a 0x92c26380b1003a) (w 0x446ac803d00ee 0x1740028051020e 0x3e3a004c00f00da 0x2c44a08925027a)))) (q (q (w 0x1b4125800913a6 0xf403b8051020e 0x147a002c00f000a 0xc7a002c005002e) (w 0x230c0198013005e 0x3c002801510ba 0x373405e400983a6 0x1400780150012)) (q (w 0x1c037400583a6 0xfc0198003021a 0x1400c80d50016 0x3c400240018002) (w 0x3d0002 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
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
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h26 h28 h44 h56 h58 h59 h60 h64 h84 h90 h92 h94
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480436 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3500,(R u1 Z6 1),(R u1 Z6 1)⟩,Z883,Z1791,Z2568⟩,⟨⟨(R u7 Z315 7),Z3919,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R Z1100 u30 30) u150 150),(R u37 (R u7 Z1971 7) 37),Z2772⟩,⟨⟨(R u90 Z486 90),Z4011,(R u90 Z486 90),(R u90 Z486 90)⟩,Z1352,Z2219,(R u121 Z2931 121)⟩,⟨⟨(R u94 Z698 94),Z4099,(R u94 Z698 94),(R u94 Z698 94)⟩,Z1588,Z2380,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3644,(R u1 Z41 1),(R u1 Z41 1)⟩,Z935,Z1853,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u7 Z340 7),Z3937,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1149 7),Z2055,Z2799⟩,⟨⟨Z526,Z4045,Z526,Z526⟩,Z1393,(R Z2273 u124 124),(R u121 Z2978 121)⟩,⟨⟨(R u71 Z745 71),Z4116,(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R (R Z1627 u28 28) u30 30) u160 160),Z2412,Z3292⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3752,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u84 Z1002 84),(R u37 Z1880 37),Z2674⟩,⟨⟨Z386,Z3955,Z386,Z386⟩,(R u84 Z1209 84),(R u121 Z2100 121),Z2847⟩,⟨⟨Z573,Z4063,Z573,Z573⟩,(R u94 Z1535 94),(R u101 Z2317 101),(R u57 Z3116 57)⟩,⟨⟨Z788,Z4134,Z788,Z788⟩,(R u37 (R u1 Z1678 1) 37),Z2463,Z3319⟩⟩,⟨⟨⟨Z185,(R Z3897 u14 14),Z185,Z185⟩,Z1058,(R u37 Z1907 37),(R u37 Z2716 37)⟩,⟨⟨(R (R Z465 u14 14) u26 26),(R Z3974 u14 14),(R (R Z465 u14 14) u26 26),(R (R Z465 u14 14) u26 26)⟩,(R u57 Z1250 57),Z2164,Z2902⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z4080,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,Z1559,Z2358,Z3166⟩,⟨⟨Z811,Z4153,Z811,Z811⟩,Z1749,(R u57 Z2493 57),Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3519,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u84 Z894 84),Z1817,Z2583⟩,⟨⟨(R u71 Z320 71),Z3923,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u94 Z1117 94),(R u101 (R u71 Z1997 71) 101),Z2781⟩,⟨⟨Z497,Z4016,Z497,Z497⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2250,(R u121 Z2935 121)⟩,⟨⟨(R u7 Z710 7),Z4103,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1592,Z2386,Z3246⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3665,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u84 Z944 84),Z1859,Z2632⟩,⟨⟨(R u7 Z344 7),Z3943,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1165 71),Z2059,Z2805⟩,⟨⟨Z535,Z4050,Z535,Z535⟩,(R (R Z1471 u30 30) u157 157),(R u37 Z2278 37),(R u121 (R u90 Z2982 90) 121)⟩,⟨⟨(R u71 Z751 71),Z4120,(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2420,Z3299⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3810,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u84 Z1009 84),(R u101 Z1889 101),(R u84 Z2680 84)⟩,⟨⟨(R u1 Z396 1),(R Z3961 u14 14),(R u1 Z396 1),(R u1 Z396 1)⟩,Z1217,Z2122,Z2856⟩,⟨⟨Z579,Z4067,Z579,Z579⟩,(R u94 (R u90 Z1539 90) 94),Z2329,(R u57 Z3124 57)⟩,⟨⟨Z795,Z4139,Z795,Z795⟩,(R u101 (R u65 Z1704 65) 101),Z2475,Z3324⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z3905,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,(R Z1070 u69 69),(R u37 Z1913 37),(R u101 Z2734 101)⟩,⟨⟨(R u90 Z472 90),(R Z3979 u14 14),(R u90 Z472 90),(R u90 Z472 90)⟩,(R u121 (R u90 Z1265 90) 121),Z2168,Z2908⟩,⟨⟨Z637,Z4085,Z637,Z637⟩,Z1565,Z2366,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨⟨(R u1 Z828 1),(R Z4158 u56 56),(R u1 Z828 1),(R u1 Z828 1)⟩,Z1753,(R u121 Z2519 121),Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3548,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u84 Z903 84),Z1834,Z2591⟩,⟨⟨(R u71 Z330 71),Z3927,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1129,Z2026,Z2790⟩,⟨⟨Z509,Z4037,Z509,Z509⟩,Z1384,Z2256,(R u121 Z2939 121)⟩,⟨⟨(R u7 Z722 7),Z4107,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1598,Z2394,Z3255⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3689,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z950 84),Z1867,Z2644⟩,⟨⟨(R u71 Z363 71),Z3947,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u71 Z1172 71),(R u57 Z2070 57),(R Z2829 u56 56)⟩,⟨⟨Z545,Z4054,Z545,Z545⟩,Z1499,(R u37 Z2287 37),(R u121 Z3039 121)⟩,⟨⟨Z768,(R Z4124 u56 56),Z768,Z768⟩,(R u94 Z1636 94),Z2434,Z3306⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3823,(R Z162 u20 20),(R Z162 u20 20)⟩,(R (R u84 Z1020 84) u92 92),(R u101 Z1895 101),(R u84 Z2689 84)⟩,⟨⟨(R u65 Z415 65),(R Z3966 u14 14),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1224,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2888⟩,⟨⟨Z590,Z4071,Z590,Z590⟩,(R u94 (R u90 Z1545 90) 94),Z2340,(R u121 Z3138 121)⟩,⟨⟨Z799,(R Z4143 u56 56),Z799,Z799⟩,Z1726,Z2482,Z3351⟩⟩,⟨⟨⟨Z288,Z3909,Z288,Z288⟩,(R Z1075 u69 69),(R u101 Z1936 101),(R u101 Z2742 101)⟩,⟨⟨(R u90 Z478 90),Z4003,(R u90 Z478 90),(R u90 Z478 90)⟩,(R u121 Z1274 121),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z2923 57)⟩,⟨⟨(R Z649 u69 69),Z4089,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1572,Z2370,(R u94 Z3200 94)⟩,⟨⟨(R u65 Z843 65),(R Z4164 u56 56),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1759,(R u121 Z2532 121),Z3443⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3613,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u90 Z908 90),(R (R Z1844 u44 44) u164 164),Z2610⟩,⟨⟨Z334,(R Z3931 u56 56),Z334,Z334⟩,(R u7 Z1139 7),Z2049,Z2794⟩,⟨⟨Z520,Z4041,Z520,Z520⟩,(R Z1389 u92 92),Z2264,(R u121 Z2943 121)⟩,⟨⟨(R u71 Z736 71),Z4112,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1603,Z2406,Z3260⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3743,(R u65 Z71 65),(R u65 Z71 65)⟩,Z969,(R u37 Z1873 37),(R u60 Z2649 60)⟩,⟨⟨(R u71 Z367 71),Z3951,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1182,(R u57 Z2083 57),Z2837⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4058,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,(R u94 (R u90 Z1531 90) 94),(R u101 Z2307 101),(R u57 Z3106 57)⟩,⟨⟨(R Z780 u14 14),Z4130,(R Z780 u14 14),(R Z780 u14 14)⟩,Z1659,(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z3313 u124 124)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3866,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1041,(R u101 Z1901 101),(R u37 Z2703 37)⟩,⟨⟨Z440,(R Z3970 u14 14),Z440,Z440⟩,Z1228,Z2152,Z2893⟩,⟨⟨(R Z596 u92 92),(R Z4075 u56 56),(R Z596 u92 92),(R Z596 u92 92)⟩,Z1555,(R Z2351 u14 14),(R u121 Z3149 121)⟩,⟨⟨Z804,Z4148,Z804,Z804⟩,Z1732,Z2486,Z3373⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3914,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1083,(R u101 Z1940 101),Z2760⟩,⟨⟨(R u90 Z482 90),Z4007,(R u90 Z482 90),(R u90 Z482 90)⟩,(R u121 Z1280 121),Z2201,(R u57 Z2927 57)⟩,⟨⟨(R u94 Z688 94),Z4093,(R u94 Z688 94),(R u94 Z688 94)⟩,Z1583,Z2374,Z3225⟩,⟨(R u65 Z856 65),Z1763,(R (R Z2562 u58 58) u178 178),Z3469⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3501,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z885 u20 20) u26 26),Z1799,Z2573⟩,⟨⟨(R u7 Z316 7),Z3920,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R Z1102 u30 30) u150 150),(R u37 (R u7 Z1973 7) 37),Z2773⟩,⟨⟨Z488,Z4012,Z488,Z488⟩,Z1355,Z2220,(R u121 Z2932 121)⟩,⟨⟨Z700,Z4100,Z700,Z700⟩,Z1589,Z2382,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3645,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z938 u20 20),Z1854,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u7 Z341 7),Z3938,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1158 71),Z2056,Z2801⟩,⟨⟨Z529,(R Z4046 u56 56),Z529,Z529⟩,Z1447,(R Z2274 u124 124),(R u121 (R u90 Z2979 90) 121)⟩,⟨⟨(R u71 Z746 71),Z4117,(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2414,Z3293⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3754,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u84 Z1003 84),(R u37 Z1882 37),Z2676⟩,⟨⟨Z387,(R Z3956 u56 56),Z387,Z387⟩,Z1212,(R u121 Z2102 121),Z2850⟩,⟨⟨Z574,Z4064,Z574,Z574⟩,(R u94 Z1536 94),(R u101 Z2320 101),(R u57 Z3117 57)⟩,⟨⟨Z790,Z4135,Z790,Z790⟩,(R u101 (R u65 Z1692 65) 101),Z2464,Z3321⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z3898 u14 14),(R u84 Z186 84),(R u84 Z186 84)⟩,Z1060,(R u37 Z1908 37),(R Z2722 u181 181)⟩,⟨⟨Z467,(R Z3975 u14 14),Z467,Z467⟩,(R u57 Z1251 57),Z2165,Z2903⟩,⟨⟨Z626,Z4082,Z626,Z626⟩,Z1560,Z2359,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨(R u1 Z814 1),(R Z4154 u56 56),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1750,(R u57 Z2497 57),Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3522,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u90 Z899 90),Z1818,Z2588⟩,⟨⟨(R u71 Z321 71),Z3924,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u94 Z1119 94),(R u101 (R u71 Z1999 71) 101),Z2783⟩,⟨⟨Z499,Z4034,Z499,Z499⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2251,(R u121 Z2936 121)⟩,⟨⟨(R u7 Z713 7),Z4104,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1594,Z2388,Z3247⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3666,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u84 Z945 84),Z1861,Z2641⟩,⟨⟨(R Z360 u136 136),Z3944,(R Z360 u136 136),(R Z360 u136 136)⟩,(R u71 Z1167 71),Z2061,Z2806⟩,⟨⟨Z538,Z4051,Z538,Z538⟩,(R (R Z1472 u30 30) u157 157),(R u37 Z2281 37),(R u121 Z3036 121)⟩,⟨⟨Z754,Z4121,Z754,Z754⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2427,Z3300⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3818,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u84 Z1012 84),(R u101 Z1890 101),(R u84 Z2683 84)⟩,⟨⟨(R u1 Z398 1),(R Z3963 u14 14),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u84 Z1220 84),Z2126,Z2858⟩,⟨⟨Z581,Z4068,Z581,Z581⟩,(R u94 Z1542 94),Z2330,(R u121 Z3132 121)⟩,⟨⟨Z796,Z4140,Z796,Z796⟩,Z1712,Z2477,Z3325⟩⟩,⟨⟨⟨Z284,Z3906,Z284,Z284⟩,(R Z1072 u69 69),(R u101 Z1932 101),(R u101 Z2736 101)⟩,⟨⟨Z473,Z4000,Z473,Z473⟩,(R u121 (R u90 Z1268 90) 121),Z2169,Z2909⟩,⟨⟨Z644,Z4086,Z644,Z644⟩,Z1566,Z2367,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨(R u1 Z830 1),Z4160,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1754,(R u121 Z2523 121),Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3551,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u90 (R u84 Z904 84) 90),(R (R Z1839 u44 44) u164 164),Z2592⟩,⟨⟨(R u71 Z331 71),Z3928,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1132 7),Z2029,Z2791⟩,⟨⟨Z512,Z4038,Z512,Z512⟩,Z1385,Z2258,(R u121 Z2940 121)⟩,⟨⟨(R u7 Z723 7),Z4108,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1600,Z2395,Z3257⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3690,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z952 84),Z1868,Z2645⟩,⟨⟨(R u71 Z364 71),Z3948,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1174 71),(R u57 Z2074 57),(R Z2830 u56 56)⟩,⟨⟨Z546,Z4055,Z546,Z546⟩,(R u94 (R u90 Z1527 90) 94),(R u37 Z2290 37),(R u121 Z3040 121)⟩,⟨⟨Z775,(R Z4125 u56 56),Z775,Z775⟩,Z1641,Z2435,Z3310⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3824,(R Z164 u20 20),(R Z164 u20 20)⟩,(R (R u84 Z1021 84) u92 92),(R u101 Z1896 101),(R u84 Z2692 84)⟩,⟨⟨(R u65 Z424 65),(R Z3967 u14 14),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u84 Z1225 84),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2889⟩,⟨⟨(R Z593 u92 92),Z4072,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u94 Z1550 94),Z2341,(R u121 Z3142 121)⟩,⟨⟨Z801,Z4145,Z801,Z801⟩,Z1727,Z2483,Z3352⟩⟩,⟨⟨⟨Z289,Z3910,Z289,Z289⟩,Z1076,(R u101 Z1937 101),Z2748⟩,⟨⟨Z479,Z4004,Z479,Z479⟩,(R u121 Z1276 121),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z2924 57)⟩,⟨⟨(R Z651 u69 69),Z4090,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1577,Z2371,(R u94 Z3202 94)⟩,⟨⟨(R u65 Z845 65),Z4167,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1760,Z2537,Z3445⟩⟩⟩,⟨⟨⟨⟨Z35,Z3632,Z35,Z35⟩,(R u90 Z910 90),Z1845,Z2613⟩,⟨⟨(R u7 Z336 7),(R Z3932 u56 56),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u7 Z1141 7),Z2051,Z2795⟩,⟨⟨Z522,Z4042,Z522,Z522⟩,(R Z1390 u92 92),Z2267,(R u121 Z2944 121)⟩,⟨⟨(R u71 Z739 71),Z4113,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1605,Z2408,Z3261⟩⟩,⟨⟨⟨Z88,Z3745,Z88,Z88⟩,(R u84 Z997 84),(R u37 Z1874 37),Z2650⟩,⟨⟨(R u71 Z368 71),Z3952,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1184,Z2086,Z2839⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4059,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,(R u94 (R u90 Z1532 90) 94),(R u101 Z2310 101),(R u57 Z3110 57)⟩,⟨⟨(R Z782 u14 14),Z4131,(R Z782 u14 14),(R Z782 u14 14)⟩,(R u37 (R u1 Z1666 1) 37),(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z3315 u124 124)⟩⟩,⟨⟨⟨Z182,Z3868,Z182,Z182⟩,(R Z1046 u5 5),(R u101 (R Z1904 u69 69) 101),(R u37 Z2710 37)⟩,⟨⟨Z444,(R Z3971 u14 14),Z444,Z444⟩,Z1232,Z2154,Z2894⟩,⟨⟨(R Z597 u92 92),Z4077,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1556,(R Z2353 u14 14),(R u121 Z3150 121)⟩,⟨⟨Z805,(R Z4149 u56 56),Z805,Z805⟩,Z1734,Z2487,Z3382⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3915,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1089,Z1957,Z2762⟩,⟨⟨(R u90 Z483 90),Z4008,(R u90 Z483 90),(R u90 Z483 90)⟩,(R u94 (R u90 Z1331 90) 94),Z2205,(R u57 Z2928 57)⟩,⟨⟨(R u94 Z694 94),Z4094,(R u94 Z694 94),(R u94 Z694 94)⟩,Z1584,Z2375,Z3226⟩,⟨Z859,Z1765,(R (R Z2563 u58 58) u178 178),Z3470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3505,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u84 Z891 84),Z1813,Z2577⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3921,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u94 Z1104 94),(R u37 (R u7 Z1974 7) 37),(R Z2776 u56 56)⟩,⟨⟨Z493,(R Z4013 u56 56),Z493,Z493⟩,Z1358,Z2221,(R u121 Z2933 121)⟩,⟨⟨Z705,Z4101,Z705,Z705⟩,Z1590,Z2383,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3661,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z940 u20 20),Z1855,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u7 Z342 7),(R Z3939 u14 14),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1161 71),Z2057,Z2803⟩,⟨⟨Z531,Z4048,Z531,Z531⟩,(R (R Z1469 u30 30) u157 157),(R Z2275 u124 124),(R u121 Z2980 121)⟩,⟨⟨(R u71 Z748 71),Z4118,(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2415,Z3294⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3756,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u84 Z1006 84),(R u37 Z1885 37),(R u84 Z2677 84)⟩,⟨⟨(R u1 Z389 1),Z3958,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u84 Z1213 84),(R u121 Z2106 121),Z2853⟩,⟨⟨Z576,Z4065,Z576,Z576⟩,(R u94 (R u90 Z1537 90) 94),(R u101 Z2322 101),(R u57 Z3118 57)⟩,⟨⟨Z791,(R Z4136 u56 56),Z791,Z791⟩,(R u101 (R u65 Z1698 65) 101),Z2465,Z3322⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3901,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1062,(R u37 Z1910 37),(R u101 Z2729 101)⟩,⟨⟨(R u90 Z469 90),(R (R Z3976 u14 14) u56 56),(R u90 Z469 90),(R u90 Z469 90)⟩,(R u57 Z1253 57),Z2166,Z2906⟩,⟨⟨Z632,Z4083,Z632,Z632⟩,Z1562,Z2361,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨(R u1 Z823 1),Z4156,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1751,(R u57 Z2499 57),Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3524,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u90 (R u84 Z901 84) 90),Z1819,Z2589⟩,⟨⟨(R u71 Z327 71),Z3925,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u94 Z1120 94),(R u101 (R u71 Z2000 71) 101),Z2784⟩,⟨⟨Z500,Z4035,Z500,Z500⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2253,(R u121 Z2937 121)⟩,⟨⟨(R u7 Z714 7),Z4105,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1595,Z2389,Z3251⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3668,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u84 Z947 84),Z1865,Z2642⟩,⟨⟨(R u71 Z361 71),Z3945,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u71 Z1169 71),Z2064,Z2817⟩,⟨⟨Z540,Z4052,Z540,Z540⟩,(R u94 Z1475 94),(R u37 Z2284 37),(R u121 Z3037 121)⟩,⟨⟨Z758,Z4122,Z758,Z758⟩,(R u94 Z1634 94),Z2430,Z3304⟩⟩,⟨⟨⟨Z141,Z3820,Z141,Z141⟩,(R (R u84 Z1017 84) u92 92),(R u101 Z1891 101),Z2685⟩,⟨⟨(R u1 Z401 1),(R Z3964 u14 14),(R u1 Z401 1),(R u1 Z401 1)⟩,(R u84 Z1221 84),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2886⟩,⟨⟨Z583,Z4069,Z583,Z583⟩,(R u94 (R u90 Z1543 90) 94),Z2332,(R u121 Z3136 121)⟩,⟨⟨Z797,Z4141,Z797,Z797⟩,Z1723,Z2478,Z3327⟩⟩,⟨⟨⟨Z285,Z3907,Z285,Z285⟩,(R Z1073 u69 69),(R u101 Z1933 101),(R u101 Z2738 101)⟩,⟨⟨(R u90 Z476 90),Z4001,(R u90 Z476 90),(R u90 Z476 90)⟩,(R u121 (R u90 Z1270 90) 121),Z2170,Z2910⟩,⟨⟨(R Z646 u69 69),Z4087,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1569,Z2368,(R u94 Z3193 94)⟩,⟨⟨(R Z833 u145 145),Z4161,(R Z833 u145 145),(R Z833 u145 145)⟩,Z1755,(R u121 Z2525 121),Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3608,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u90 (R u84 Z905 84) 90),(R (R Z1842 u44 44) u164 164),Z2593⟩,⟨⟨(R u71 Z332 71),Z3929,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1135 7),(R Z2035 u56 56),Z2792⟩,⟨⟨Z514,Z4039,Z514,Z514⟩,Z1387,Z2260,(R u121 Z2941 121)⟩,⟨⟨(R u7 Z725 7),Z4109,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1601,Z2401,Z3258⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3704,(R u65 Z69 65),(R u65 Z69 65)⟩,Z958,Z1869,Z2646⟩,⟨⟨(R u71 Z365 71),Z3949,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1175 71),(R u57 Z2076 57),Z2833⟩,⟨⟨Z547,Z4056,Z547,Z547⟩,(R u94 Z1528 94),(R u37 Z2291 37),(R u121 Z3041 121)⟩,⟨⟨Z777,Z4128,Z777,Z777⟩,(R u94 Z1647 94),Z2439,(R Z3311 u124 124)⟩⟩,⟨⟨⟨Z178,Z3825,Z178,Z178⟩,(R (R u84 Z1022 84) u92 92),(R u101 Z1898 101),(R Z2694 u124 124)⟩,⟨⟨(R u65 Z428 65),(R Z3968 u14 14),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u84 Z1226 84),Z2145,Z2890⟩,⟨⟨Z594,Z4073,Z594,Z594⟩,Z1553,Z2343,(R u121 Z3143 121)⟩,⟨⟨Z802,Z4146,Z802,Z802⟩,Z1728,Z2484,Z3353⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3911,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1077,(R u101 Z1938 101),Z2753⟩,⟨⟨(R u90 Z480 90),Z4005,(R u90 Z480 90),(R u90 Z480 90)⟩,(R u121 Z1277 121),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z2925 57)⟩,⟨⟨(R u94 Z681 94),Z4091,(R u94 Z681 94),(R u94 Z681 94)⟩,Z1579,Z2372,Z3205⟩,⟨(R u65 Z847 65),Z1761,Z2541,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3633,(R u1 Z37 1),(R u1 Z37 1)⟩,Z917,Z1846,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u7 Z338 7),Z3935,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u7 Z1146 7),Z2053,Z2796⟩,⟨⟨Z523,Z4043,Z523,Z523⟩,(R Z1391 u92 92),(R Z2270 u124 124),(R u121 Z2945 121)⟩,⟨⟨(R u71 Z740 71),Z4114,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1606,Z2409,Z3262⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3746,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u84 Z999 84),(R u37 Z1875 37),(R u60 Z2655 60)⟩,⟨⟨(R u71 Z369 71),Z3953,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1196,(R u121 Z2093 121),Z2841⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4060,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R u94 (R u90 Z1533 90) 94),(R u101 Z2313 101),(R u57 Z3111 57)⟩,⟨⟨Z785,Z4132,Z785,Z785⟩,(R u37 (R u1 Z1672 1) 37),(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z3316 u124 124)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3895,(R u84 Z183 84),(R u84 Z183 84)⟩,(R Z1049 u5 5),Z1905,(R u37 Z2712 37)⟩,⟨⟨Z455,(R Z3972 u14 14),Z455,Z455⟩,Z1235,Z2158,Z2900⟩,⟨⟨(R Z598 u92 92),Z4078,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1557,(R Z2354 u14 14),Z3155⟩,⟨⟨Z808,Z4151,Z808,Z808⟩,Z1735,Z2488,Z3384⟩⟩,⟨⟨⟨(R u7 Z311 7),Z3916,(R u7 Z311 7),(R u7 Z311 7)⟩,(R (R Z1097 u30 30) u150 150),Z1958,Z2770⟩,⟨⟨Z484,Z4009,Z484,Z484⟩,(R (R u90 Z1338 90) u92 92),Z2217,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u94 Z695 94),(R Z4095 u56 56),(R u94 Z695 94),(R u94 Z695 94)⟩,Z1585,Z2377,Z3231⟩,⟨Z864,Z1773,(R (R Z2565 u58 58) u178 178),Z3472⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3506,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u90 (R u84 Z892 84) 90),Z1814,Z2578⟩,⟨⟨(R u71 Z319 71),Z3922,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u94 Z1107 94),(R u101 (R u71 Z1988 71) 101),Z2780⟩,⟨⟨Z496,Z4015,Z496,Z496⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2222,(R u121 Z2934 121)⟩,⟨⟨(R u7 Z707 7),Z4102,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1591,Z2385,Z3241⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3663,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z942 u20 20),Z1858,Z2630⟩,⟨⟨(R u7 Z343 7),Z3941,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1163 71),Z2058,Z2804⟩,⟨⟨Z532,Z4049,Z532,Z532⟩,(R (R Z1470 u30 30) u157 157),Z2276,(R u121 (R u90 Z2981 90) 121)⟩,⟨⟨(R u71 Z749 71),Z4119,(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R (R Z1630 u30 30) u64 64) u160 160),Z2418,Z3298⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3757,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u84 Z1008 84),(R u37 (R Z1888 u5 5) 37),Z2679⟩,⟨⟨(R u1 Z395 1),Z3959,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u84 Z1215 84),Z2117,Z2855⟩,⟨⟨Z577,Z4066,Z577,Z577⟩,(R u94 (R u90 Z1538 90) 94),Z2325,(R u57 Z3123 57)⟩,⟨⟨Z794,Z4138,Z794,Z794⟩,(R u101 (R u65 Z1703 65) 101),Z2470,Z3323⟩⟩,⟨⟨⟨Z189,Z3902,Z189,Z189⟩,Z1067,(R u37 Z1911 37),(R u101 Z2732 101)⟩,⟨⟨Z470,(R Z3978 u14 14),Z470,Z470⟩,(R u57 Z1254 57),Z2167,Z2907⟩,⟨⟨Z635,Z4084,Z635,Z635⟩,Z1563,Z2362,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨(R u1 Z825 1),Z4157,(R u1 Z825 1),(R u1 Z825 1)⟩,Z1752,(R u121 Z2516 121),Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3545,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 Z902 84),Z1822,Z2590⟩,⟨⟨(R u71 Z328 71),Z3926,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1125,Z2011,Z2788⟩,⟨⟨Z503,Z4036,Z503,Z503⟩,Z1378,Z2254,(R u121 Z2938 121)⟩,⟨⟨(R u7 Z716 7),Z4106,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1597,Z2392,Z3252⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3670,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z948 84),Z1866,Z2643⟩,⟨⟨(R u71 Z362 71),Z3946,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1171 71),(R u57 Z2067 57),Z2824⟩,⟨⟨Z541,Z4053,Z541,Z541⟩,(R u94 Z1477 94),(R u37 Z2285 37),(R u121 Z3038 121)⟩,⟨⟨Z764,Z4123,Z764,Z764⟩,(R u94 Z1635 94),Z2432,Z3305⟩⟩,⟨⟨⟨Z159,Z3821,Z159,Z159⟩,(R (R u84 Z1018 84) u92 92),(R u101 Z1892 101),(R u84 Z2686 84)⟩,⟨⟨(R u1 Z402 1),(R Z3965 u14 14),(R u1 Z402 1),(R u1 Z402 1)⟩,Z1223,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2887⟩,⟨⟨Z587,Z4070,Z587,Z587⟩,(R u94 (R u90 Z1544 90) 94),Z2335,(R u121 Z3137 121)⟩,⟨⟨Z798,Z4142,Z798,Z798⟩,Z1724,Z2479,Z3328⟩⟩,⟨⟨⟨Z286,Z3908,Z286,Z286⟩,(R Z1074 u69 69),(R u101 Z1934 101),(R u101 Z2740 101)⟩,⟨⟨Z477,Z4002,Z477,Z477⟩,(R u121 (R u90 Z1271 90) 121),Z2183,Z2911⟩,⟨⟨(R Z647 u69 69),Z4088,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1571,Z2369,(R u94 Z3199 94)⟩,⟨⟨(R u65 Z840 65),(R Z4163 u56 56),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1758,(R u121 Z2529 121),Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3610,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z906 84),(R (R Z1843 u44 44) u164 164),Z2594⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3930,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1137 7),Z2048,Z2793⟩,⟨⟨Z515,Z4040,Z515,Z515⟩,(R Z1388 u92 92),Z2262,(R u121 Z2942 121)⟩,⟨⟨(R u71 Z733 71),(R Z4110 u56 56),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1602,Z2404,Z3259⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3742,(R u65 Z70 65),(R u65 Z70 65)⟩,Z961,Z1870,Z2647⟩,⟨⟨(R u71 Z366 71),Z3950,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1177,(R u57 Z2080 57),Z2834⟩,⟨⟨Z551,Z4057,Z551,Z551⟩,(R u94 Z1530 94),(R u101 Z2304 101),Z3105⟩,⟨⟨Z778,Z4129,Z778,Z778⟩,(R Z1657 u92 92),(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z3312 u124 124)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3854,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1028,(R u101 Z1899 101),Z2700⟩,⟨⟨Z436,(R Z3969 u14 14),Z436,Z436⟩,(R u84 Z1227 84),Z2150,Z2892⟩,⟨⟨(R Z595 u92 92),Z4074,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1554,Z2346,(R u121 Z3144 121)⟩,⟨⟨Z803,Z4147,Z803,Z803⟩,Z1729,Z2485,Z3372⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3913,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1080,(R u101 Z1939 101),Z2758⟩,⟨⟨Z481,Z4006,Z481,Z481⟩,(R u121 Z1279 121),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z2926 57)⟩,⟨⟨(R u94 Z686 94),Z4092,(R u94 Z686 94),(R u94 Z686 94)⟩,Z1580,Z2373,Z3211⟩,⟨(R u65 Z849 65),Z1762,Z2551,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3635,(R u1 Z39 1),(R u1 Z39 1)⟩,Z932,Z1848,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u7 Z339 7),Z3936,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1148 7),Z2054,Z2797⟩,⟨⟨Z525,Z4044,Z525,Z525⟩,(R Z1392 u92 92),(R Z2272 u124 124),(R u121 Z2977 121)⟩,⟨⟨(R u71 Z742 71),Z4115,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1614,Z2411,Z3263⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3749,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u84 Z1000 84),(R u37 Z1879 37),(R u60 Z2661 60)⟩,⟨⟨(R u71 Z370 71),Z3954,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1205 u20 20) u56 56),(R u121 Z2096 121),Z2843⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R Z4061 u56 56),(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R u94 Z1534 94),(R u101 Z2316 101),(R u57 Z3112 57)⟩,⟨⟨Z787,Z4133,Z787,Z787⟩,(R u37 (R u1 Z1677 1) 37),Z2462,Z3318⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3896,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1050,(R u37 Z1906 37),(R u37 Z2714 37)⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R Z3973 u14 14),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,(R u57 Z1248 57),Z2161,Z2901⟩,⟨⟨Z599,Z4079,Z599,Z599⟩,Z1558,Z2356,Z3158⟩,⟨⟨Z809,Z4152,Z809,Z809⟩,Z1737,(R u57 Z2490 57),Z3385⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3918,(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R Z1098 u30 30) u150 150),(R u37 (R u7 Z1962 7) 37),Z2771⟩,⟨⟨(R u90 Z485 90),Z4010,(R u90 Z485 90),(R u90 Z485 90)⟩,Z1341,Z2218,(R u121 Z2930 121)⟩,⟨⟨(R u94 Z697 94),(R Z4096 u56 56),(R u94 Z697 94),(R u94 Z697 94)⟩,Z1586,Z2379,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z871,Z1788,(R (R Z2567 u58 58) u178 178),Z3495⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
