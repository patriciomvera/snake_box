import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2480437 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3318163) (lf 155653) (lf 155653)) (lf 87045020344130017658339344) (lf 12953575585) (lf 1062977070778040516)) (node (node (lf 112710479126669) (lf 98966515908636) (lf 112710479126669) (lf 112710479126669)) (lf 56628540137507) (lf 1695949) (lf 139104127639781)) (node (node (lf 29138736029701) (lf 123158187999296) (lf 29138736029701) (lf 29138736029701)) (lf 7449485359) (lf 50583239802900) (lf 8523849851)) (node (node (lf 1270064574955225115) (lf 139653278580836) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 34088551858214) (lf 1135030266232520908) (lf 3162383))) (node (node (node (lf 1409359877) (lf 11543830572) (lf 1409359877) (lf 1409359877)) (lf 123708011454617) (lf 46734143692805) (lf 131407143297191)) (node (node (lf 1302663) (lf 100067101294636) (lf 1302663) (lf 1302663)) (lf 11879637129) (lf 7315497029) (lf 69826438291503)) (node (node (lf 702645114753925252) (lf 15301640259) (lf 702645114753925252) (lf 702645114753925252)) (lf 35737416622125) (lf 9076770979996205891734) (lf 68727664902236)) (node (lf 88521223397525) (lf 9076653868811560468630) (lf 140202833862871) (lf 3178785))) (node (node (node (lf 13221666949) (lf 688135) (lf 13221666949) (lf 13221666949)) (lf 12013887651) (lf 56630687899719) (lf 1908967)) (node (node (lf 2951695242168969035784) (lf 12080144436) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 15772000427) (lf 909391) (lf 1941713)) (node (node (lf 118207768879251) (lf 139651399532616) (lf 118207768879251) (lf 118207768879251)) (lf 12953460881) (lf 14967087323) (lf 17114718431)) (node (lf 4228128799) (lf 69823350956087) (lf 15101321433) (lf 3178801))) (node (node (node (lf 84122371432581) (lf 98966247473176) (lf 84122371432581) (lf 84122371432581)) (lf 99517413499043) (lf 468418346611163204) (lf 15772442795)) (node (node (lf 3025491222364862709779) (lf 12214460470) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 97318390292621) (lf 1728595) (lf 2023603)) (node (node (lf 17593863929864) (lf 15033172052) (lf 17593863929864) (lf 17593863929864)) (lf 1466515) (lf 53332555767837) (lf 3162371)) (node (lf 14966579351) (lf 12819292335) (lf 15772475619) (lf 3195211)))) (node (node (node (node (lf 1106053) (lf 3244399) (lf 1106053) (lf 1106053)) (lf 123705863954589) (lf 565315) (lf 1062975421309026468)) (node (node (lf 112711552835717) (lf 13087506460) (lf 112711552835717) (lf 112711552835717)) (lf 10847144912193109417990) (lf 1794255) (lf 15906676941)) (node (node (lf 46731190509573) (lf 139650862661696) (lf 46731190509573) (lf 46731190509573)) (lf 7449600047) (lf 47834326425623) (lf 8523833435)) (node (lf 10537361555) (lf 105015642841255) (lf 1826911) (lf 3293455))) (node (node (node (lf 4630618117) (lf 12214919222) (lf 4630618117) (lf 4630618117)) (lf 1335331) (lf 55531042021381) (lf 9076843046387410583718)) (node (node (lf 1695919) (lf 109962706092076) (lf 1695919) (lf 1695919)) (lf 127555161342116) (lf 14832771277) (lf 17114718443)) (node (node (lf 30238247673875) (lf 16912449603) (lf 30238247673875) (lf 30238247673875)) (lf 106114751783085) (lf 119311441666201) (lf 8389492828)) (node (lf 121506572230797) (lf 16845889691) (lf 8265145767599913156766) (lf 3178789))) (node (node (node (lf 73735) (lf 15033171975) (lf 73735) (lf 73735)) (lf 29140078338083) (lf 127008023060679) (lf 15638241481)) (node (node (lf 11879456905) (lf 13893009460) (lf 11879456905) (lf 11879456905)) (lf 1053937981860438178) (lf 1958095) (lf 1908913)) (node (node (lf 100615985488019) (lf 14362992726) (lf 100615985488019) (lf 100615985488019)) (lf 3557187603) (lf 14967070875) (lf 9408965512754617893054)) (node (lf 6375596059) (lf 69823216672799) (lf 15101272273) (lf 3309875))) (node (node (node (lf 13490004101) (lf 13087473688) (lf 13490004101) (lf 13490004101)) (lf 11611185285) (lf 468418346611146760) (lf 68726792478821)) (node (node (lf 14161191059) (lf 123157516910646) (lf 14161191059) (lf 14161191059)) (lf 130303739125901) (lf 6107619411) (lf 1859795)) (node (node (lf 88520954929289) (lf 17046683732) (lf 88520954929289) (lf 88520954929289)) (lf 3557179412) (lf 68725718556749) (lf 3252619)) (node (lf 35736342749213) (lf 17114325151) (lf 1876069) (lf 3342667)))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (lf 88521223381137) (lf 1614019) (lf 61029808365639)) (node (node (lf 253959) (lf 10469670940) (lf 253959) (lf 253959)) (lf 12282355879) (lf 1925339) (lf 15906480301)) (node (node (lf 83418980732527781374738436) (lf 1597519) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11745452199) (lf 47834259308566) (lf 2072827)) (node (lf 14698111123) (lf 135802505322663) (lf 69825498701911) (lf 3227925))) (node (node (node (lf 9463472261) (lf 1597447) (lf 9463472261) (lf 9463472261)) (lf 3422871587) (lf 112713432342661) (lf 7047274597)) (node (node (lf 3288473613) (lf 117659287601196) (lf 3288473613) (lf 3288473613)) (lf 127555161325704) (lf 13758931085) (lf 140203773485287)) (node (node (lf 30238650327059) (lf 13422420040) (lf 30238650327059) (lf 30238650327059)) (lf 11879686289) (lf 123159866572952) (lf 69827243663455)) (node (lf 121506572181645) (lf 137451705614506) (lf 53332690051105) (lf 3211559))) (node (node (node (lf 1122439) (lf 15435874311) (lf 1122439) (lf 1122439)) (lf 55528894341157) (lf 1646665) (lf 7315742819)) (node (node (lf 7674638256168252833928) (lf 125356405981236) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 26941055082509) (lf 53331750363153) (lf 1007667)) (node (node (lf 6715326495144419672198) (lf 15302516836) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12282405043) (lf 53332555817045) (lf 2089185)) (node (lf 3468267126628559306774) (lf 12953575599) (lf 7181475939) (lf 3178821))) (node (node (node (lf 13490135177) (lf 10201235480) (lf 13490135177) (lf 13490135177)) (lf 15369281669) (lf 7969930299079227113608) (lf 68726792429613)) (node (node (lf 1220629) (lf 139650191573046) (lf 1220629) (lf 1220629)) (lf 1062946280693907620) (lf 14698602707) (lf 17114783975)) (node (node (lf 119307817394325) (lf 138552827412566) (lf 119307817394325) (lf 119307817394325)) (lf 12148162724) (lf 105180088500219139439820828) (lf 3326211)) (node (lf 35736342732825) (lf 1581121) (lf 59930162274341) (lf 3178845)))) (node (node (node (node (lf 1597603) (lf 10201653272) (lf 1597603) (lf 1597603)) (lf 123705863938193) (lf 1613893) (lf 495453140528414758)) (node (node (lf 1187975) (lf 126454307012636) (lf 1187975) (lf 1187975)) (lf 8486322024707295297670) (lf 6241787981) (lf 9298226494919463764140)) (node (node (lf 86321931657349) (lf 14362001475) (lf 86321931657349) (lf 86321931657349)) (lf 16040452263) (lf 122609976533143) (lf 2056427)) (node (lf 144131132739452940) (lf 1107989974220161190) (lf 69825364418591) (lf 3277079))) (node (node (node (lf 10000375941) (lf 13422878792) (lf 10000375941) (lf 10000375941)) (lf 11208532131) (lf 918844288368394372) (lf 15638257893)) (node (node (lf 5435957257) (lf 138550008840236) (lf 5435957257) (lf 5435957257)) (lf 1342130966160039970) (lf 1695823) (lf 1958121)) (node (node (lf 84023517438318590189256710) (lf 123158724870216) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11879686289) (lf 8255152219) (lf 69827176546398)) (node (lf 990878240020267148) (lf 1126004372394033306) (lf 436900847076114464) (lf 3326247))) (node (node (node (lf 1122313) (lf 17046683655) (lf 1122313) (lf 1122313)) (lf 10773348923200854310916) (lf 57729796874309) (lf 7449960491)) (node (node (lf 5570207763) (lf 105565330604086) (lf 5570207763) (lf 5570207763)) (lf 486415151055323148) (lf 15101206729) (lf 67076786634802)) (node (node (lf 18143619768341) (lf 16913129596) (lf 18143619768341) (lf 18143619768341)) (lf 1499315) (lf 51133398294557) (lf 2072769)) (node (lf 10671579287) (lf 106115691372703) (lf 7181459491) (lf 3227975))) (node (node (node (lf 9887797121270329483268) (lf 126454038577176) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 125906229436549) (lf 8560262142083443753096) (lf 13429788191944845393964)) (node (node (lf 46731190509587) (lf 12885549120) (lf 46731190509587) (lf 46731190509587)) (lf 1062946280693858444) (lf 51132995624981) (lf 16577781943)) (node (node (lf 972861642219094152) (lf 138553498501216) (lf 972861642219094152) (lf 972861642219094152)) (lf 12148048020) (lf 139103053766813) (lf 3326217)) (node (lf 53330676293661) (lf 35738289045536) (lf 486444291670442020) (lf 3162463))))) (node (node (node (node (node (lf 286725) (lf 3342687) (lf 286725) (lf 286725)) (lf 87046200935750735069642768) (lf 12953460897) (lf 1062977070778040484)) (node (node (lf 112711552868493) (lf 100066027552796) (lf 112711552868493) (lf 112711552868493)) (lf 56628540203047) (lf 1679555) (lf 130307900350637)) (node (node (lf 46730922074117) (lf 125357211287616) (lf 46730922074117) (lf 46730922074117)) (lf 4228243499) (lf 46734747664404) (lf 8389615723)) (node (node (lf 1270064574955216914) (lf 138553901154406) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 34088551858198) (lf 1135030266232520860) (lf 3211535))) (node (node (node (lf 2483101701) (lf 12080021511) (lf 2483101701) (lf 2483101701)) (lf 123708011454609) (lf 55530236715013) (lf 9076870068535266394310)) (node (node (lf 1433735) (lf 105564659515436) (lf 1433735) (lf 1433735)) (lf 15637733513) (lf 7315628109) (lf 13503516619794991923246)) (node (node (lf 810731505810817156) (lf 15302418532) (lf 810731505810817156) (lf 810731505810817156)) (lf 35737416605713) (lf 9076798002144061472918) (lf 8389607532)) (node (lf 88521223397517) (lf 12819259547) (lf 123710025162911) (lf 3211553))) (node (node (node (lf 13221798021) (lf 1106004) (lf 13221798021) (lf 13221798021)) (lf 15235113123) (lf 98530627489893313900199942) (lf 15638257865)) (node (node (lf 9731940489) (lf 13087703092) (lf 9731940489) (lf 9731940489)) (lf 11745452195) (lf 1712335) (lf 1941681)) (node (node (lf 100615985504407) (lf 688207) (lf 100615985504407) (lf 100615985504407)) (lf 1466419) (lf 16846135515) (lf 17114718399)) (node (lf 6375612447) (lf 69823350956079) (lf 15101321425) (lf 3260721))) (node (node (node (lf 9731907717) (lf 100065759117336) (lf 9731907717) (lf 9731907717)) (lf 125905692565667) (lf 360328107062231048) (lf 16846250155)) (node (node (lf 10134659219) (lf 13893025846) (lf 10134659219) (lf 10134659219)) (lf 130304007577771) (lf 5839167571) (lf 2056419)) (node (node (lf 88520954929301) (lf 15301640276) (lf 88520954929301) (lf 88520954929301)) (lf 1482805) (lf 68725987057741) (lf 3187075)) (node (lf 14966841503) (lf 12819292319) (lf 15504007331) (lf 3244363)))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (lf 106113677910169) (lf 581699) (lf 1062977070777794724)) (node (node (lf 112711552966797) (lf 109961632350236) (lf 112711552966797) (lf 112711552966797)) (lf 11745419427) (lf 1925327) (lf 15906676909)) (node (node (lf 46732801187861) (lf 13422362691) (lf 46732801187861) (lf 46732801187861)) (lf 11879702695) (lf 52232641372183) (lf 17114833147)) (node (lf 14698127515) (lf 105015642841239) (lf 53332690034775) (lf 3326223))) (node (node (node (lf 2483200005) (lf 12885426183) (lf 2483200005) (lf 2483200005)) (lf 2617548835) (lf 97926090784102505085681668) (lf 9076870068535266164902)) (node (node (lf 927837191354318982) (lf 11543371820) (lf 927837191354318982) (lf 927837191354318982)) (lf 1044931881714614408) (lf 15906513101) (lf 16040943791)) (node (node (lf 30238650343447) (lf 16913031292) (lf 30238650343447) (lf 30238650343447)) (lf 12953460911) (lf 123709622395033) (lf 16980599021)) (node (lf 88521223348365) (lf 12013887643) (lf 9371954918371161129118) (lf 3260709))) (node (node (node (lf 188423) (lf 15033491552) (lf 188423) (lf 188423)) (lf 55528357404707) (lf 7896134315035445444742) (lf 1908937)) (node (node (lf 11879587985) (lf 12080283700) (lf 11879587985) (lf 11879587985)) (lf 1417261) (lf 1712209) (lf 1071986469257216176)) (node (node (lf 118208171532435) (lf 15033172047) (lf 118208171532435) (lf 118208171532435)) (lf 3691405347) (lf 14698569883) (lf 2089213)) (node (lf 4228112407) (lf 11732417495893667069982) (lf 8302034753247350751392) (lf 3211583))) (node (node (node (lf 10268844169) (lf 109961363914776) (lf 10268844169) (lf 10268844169)) (lf 15369347237) (lf 128107668906183) (lf 59930565189677)) (node (node (lf 10403111059) (lf 125356540198966) (lf 10403111059) (lf 10403111059)) (lf 130304007577741) (lf 5839151123) (lf 1859763)) (node (node (lf 119307817394327) (lf 123159664394326) (lf 119307817394327) (lf 119307817394327)) (lf 29140413874196) (lf 51132995575837) (lf 3260675)) (node (lf 35736342749209) (lf 140200551833775) (lf 59930162520133) (lf 3178833)))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (lf 106113677893785) (lf 1630403) (lf 61029808365607)) (node (node (lf 385031) (lf 117658213859356) (lf 385031) (lf 385031)) (lf 15503581351) (lf 1053962173398220994) (lf 139104127590605)) (node (node (lf 86321931657363) (lf 1695939) (lf 86321931657363) (lf 86321931657363)) (lf 12819226795) (lf 51682885550102) (lf 17114816747)) (node (lf 981871590655615122) (lf 135802505322647) (lf 53332690001951) (lf 3277077))) (node (node (node (lf 10000343173) (lf 1105987) (lf 10000343173) (lf 10000343173)) (lf 6644097059) (lf 125907571875973) (lf 57731273498697)) (node (node (lf 5435957261) (lf 123156845821996) (lf 5435957261) (lf 5435957261)) (lf 1400875) (lf 15906611405) (lf 140203773452463)) (node (node (lf 47832446984211) (lf 13893173320) (lf 47832446984211) (lf 47832446984211)) (lf 1450157) (lf 1794139) (lf 69827243663423)) (node (lf 720662262378037388) (lf 137451705614490) (lf 53332555735073) (lf 3227943))) (node (node (node (lf 1237127) (lf 15436144742) (lf 1237127) (lf 1237127)) (lf 55528357404677) (lf 44535120453701) (lf 7315742763)) (node (node (lf 1204243) (lf 126455917625396) (lf 1204243) (lf 1204243)) (lf 59926672416805) (lf 12396576851988690042896) (lf 811091)) (node (node (lf 7895918115861830975622) (lf 15435874383) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1482931) (lf 68725987057755) (lf 2089153)) (node (lf 10805829787) (lf 12953575583) (lf 6778806307) (lf 3227973))) (node (node (node (lf 7379382255801213173892) (lf 117657945423896) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 99517413499013) (lf 8560226109437932765320) (lf 59930162339885)) (node (node (lf 29138736029715) (lf 12885450816) (lf 29138736029715) (lf 29138736029715)) (lf 8707655931444491223180) (lf 14430134419) (lf 17114783959)) (node (node (lf 720660063086346376) (lf 139652339056726) (lf 720660063086346376) (lf 720660063086346376)) (lf 12148162708) (lf 105181121531399715726917660) (lf 3350935)) (node (lf 53328528777241) (lf 35738356162593) (lf 486445941139456068) (lf 3195229)))) (node (node (node (node (lf 873787397950718084) (lf 10469212167) (lf 873787397950718084) (lf 873787397950718084)) (lf 123708011454621) (lf 46734412161093) (lf 468430992672604198)) (node (node (lf 1302673) (lf 138548935098396) (lf 1302673) (lf 1302673)) (lf 11879637157) (lf 7315529805) (lf 1957999)) (node (node (lf 99516339658901) (lf 14362894422) (lf 99516339658901) (lf 99516339658901)) (lf 16040583343) (lf 9076798002144061571270) (lf 2056411)) (node (lf 3394345040695296950284) (lf 1107989974220161174) (lf 105784551419033653416149022) (lf 3326231))) (node (node (node (lf 11074117765) (lf 1695751) (lf 11074117765) (lf 11074117765)) (lf 11476967587) (lf 1026930679425286276) (lf 128108608659657)) (node (node (lf 3288604689) (lf 139649520484396) (lf 3288604689) (lf 3288604689)) (lf 96218878664867) (lf 663631) (lf 1958097)) (node (node (lf 84023517546408279781031942) (lf 125357748158536) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12953460881) (lf 6376087635) (lf 69827176546366)) (node (lf 990879889489035404) (lf 1564735) (lf 53332622835744) (lf 3195179))) (node (node (node (lf 40133852274697) (lf 17046757502) (lf 40133852274697) (lf 40133852274697)) (lf 11611185315) (lf 44535120437257) (lf 4501501009324950700074)) (node (node (lf 3422740499) (lf 12214362166) (lf 3422740499) (lf 3422740499)) (lf 486413501586505740) (lf 123709085524113) (lf 2056439)) (node (node (lf 17593863946260) (lf 17046683727) (lf 17593863946260) (lf 17593863946260)) (lf 12282388643) (lf 68725718605853) (lf 16980385985)) (node (lf 12819095707) (lf 140200686117047) (lf 15504023779) (lf 3260743))) (node (node (node (lf 86321394720901) (lf 138548666662936) (lf 86321394720901) (lf 86321394720901)) (lf 8412526040113556504708) (lf 876621) (lf 15906726117)) (node (node (lf 46732801122323) (lf 13893107776) (lf 46732801122323) (lf 46732801122323)) (lf 1433647) (lf 46734814781461) (lf 16577650871)) (node (node (lf 972865490711134344) (lf 139653010145376) (lf 972865490711134344) (lf 972865490711134344)) (lf 1499191) (lf 123709890863261) (lf 3178765)) (node (lf 35736342700049) (lf 35738289045536) (lf 486445941139210276) (lf 3211615))))) (node (node (node (node (node (lf 286739) (lf 3309933) (lf 286739) (lf 286739)) (lf 88521357631641) (lf 106115624206496) (lf 8707908163813707907236)) (node (node (lf 95118293049477) (lf 105563585773596) (lf 95118293049477) (lf 95118293049477)) (lf 10846928735012479320070) (lf 1794253) (lf 139104127639725)) (node (node (lf 46732801155093) (lf 126456722931776) (lf 46732801155093) (lf 46732801155093)) (lf 4228243495) (lf 50583239688212) (lf 8389615707)) (node (node (lf 87421711769747) (lf 139653412798566) (lf 87421711769747) (lf 87421711769747)) (lf 30239925518358) (lf 1135028616763637916) (lf 3244303))) (node (node (node (lf 4630585349) (lf 12080701492) (lf 4630585349) (lf 4630585349)) (lf 8264866511433774596240) (lf 55531042086981) (lf 9076870068535266394278)) (node (node (lf 1433759) (lf 11543273516) (lf 1433759) (lf 1433759)) (lf 11879620745) (lf 3984911095072614285324) (lf 13503584176538449985582)) (node (node (lf 810733704834072708) (lf 15435874371) (lf 810733704834072708) (lf 810733704834072708)) (lf 1369121227842879504) (lf 9076798001593970114710) (lf 8389607516)) (node (lf 121506840682651) (lf 12819194011) (lf 140202699612375) (lf 3244321))) (node (node (node (lf 7231862348606289805445) (lf 14362001415) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8338730055520019054755) (lf 98531217785703672605851654) (lf 15638241481)) (node (node (lf 10805715085) (lf 109963242962996) (lf 10805715085) (lf 10805715085)) (lf 15772016811) (lf 1695943) (lf 15906513073)) (node (node (lf 118208171548823) (lf 1695828) (lf 118208171548823) (lf 118208171548823)) (lf 3691421747) (lf 14832853147) (lf 17114587327)) (node (lf 2080595991) (lf 69823350956063) (lf 15101305049) (lf 3309873))) (node (node (node (lf 10268778629) (lf 105563317338136) (lf 10268778629) (lf 10268778629)) (lf 125906229436579) (lf 468414498119122952) (lf 9224444023324234498218)) (node (node (lf 10403094675) (lf 12214501430) (lf 10403094675) (lf 10403094675)) (lf 95119232770189) (lf 6107603027) (lf 2056403)) (node (node (lf 84122774184073) (lf 15435874388) (lf 84122774184073) (lf 84122774184073)) (lf 29140480991253) (lf 53332555702301) (lf 3195139)) (node (lf 8191210140627843104918) (lf 17114325175) (lf 15772442787) (lf 3260747)))) (node (node (node (node (lf 1335429) (lf 3309935) (lf 1335429) (lf 1335429)) (lf 123705863954585) (lf 680003) (lf 1892455)) (node (node (lf 918820095555379332) (lf 10469629980) (lf 918820095555379332) (lf 918820095555379332)) (lf 12282290339) (lf 1794243) (lf 16980484301)) (node (node (lf 46732801122309) (lf 13423370312) (lf 46732801122309) (lf 46732801122309)) (lf 12819243183) (lf 51682885648454) (lf 16980599019)) (node (lf 10671579283) (lf 100617327796375) (lf 69825498701915) (lf 3178773))) (node (node (node (lf 4630683653) (lf 12886007872) (lf 4630683653) (lf 4630683653)) (lf 6644080675) (lf 97926681079912863791333380) (lf 9076870067985174806694)) (node (node (lf 1187857) (lf 13892943916) (lf 1187857) (lf 1187857)) (lf 127554490237064) (lf 14832738501) (lf 17114718439)) (node (node (lf 47830836387863) (lf 17046683715) (lf 47830836387863) (lf 47830836387863)) (lf 1450159) (lf 123159866687688) (lf 139105000063196)) (node (lf 121506840682645) (lf 16845725851) (lf 1843297) (lf 3309861))) (node (node (node (lf 319495) (lf 15301640199) (lf 319495) (lf 319495)) (lf 55528894275619) (lf 8486430125394151096454) (lf 1925227)) (node (node (lf 14027071633) (lf 117659824472116) (lf 14027071633) (lf 14027071633)) (lf 26941055131685) (lf 53331750395977) (lf 1007715)) (node (node (lf 118209782145171) (lf 15034081376) (lf 118209782145171) (lf 118209782145171)) (lf 3691405331) (lf 9224371956933029675162) (lf 17114833121)) (node (lf 6375596055) (lf 11732696719070564040734) (lf 1859683) (lf 3277119))) (node (node (node (lf 110511187435657) (lf 10201194520) (lf 110511187435657) (lf 110511187435657)) (lf 12148056197) (lf 119311039013061) (lf 68726792478765)) (node (node (lf 14161240211) (lf 126456051843126) (lf 14161240211) (lf 14161240211)) (lf 130303739076749) (lf 6107586579) (lf 1728691)) (node (node (lf 119307280507017) (lf 125358687682646) (lf 119307280507017) (lf 119307280507017)) (lf 29140413874196) (lf 68725718556701) (lf 3285391)) (node (lf 53328528793625) (lf 140200551833759) (lf 59930162520101) (lf 3342673)))) (node (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (lf 123705863938201) (lf 1728707) (lf 61029808136231)) (node (node (lf 385055) (lf 123155772080156) (lf 385055) (lf 385055)) (lf 15503646887) (lf 1679437) (lf 139104127590573)) (node (node (lf 99516071190675) (lf 688195) (lf 99516071190675) (lf 99516071190675)) (lf 16040452267) (lf 122610110881991) (lf 17114816731)) (node (lf 1286173) (lf 135801968320663) (lf 69825498701855) (lf 3211543))) (node (node (node (lf 11074084997) (lf 1597575) (lf 11074084997) (lf 11074084997)) (lf 3422904355) (lf 125907840311429) (lf 7047274569)) (node (node (lf 2214731785) (lf 125355869110316) (lf 2214731785) (lf 2214731785)) (lf 58826892337187) (lf 14832738445) (lf 9372022478413690945710)) (node (node (lf 47832447049751) (lf 13422461000) (lf 47832447049751) (lf 47832447049751)) (lf 106114751766673) (lf 6376104027) (lf 69827243532351)) (node (lf 990879889489084564) (lf 137451705548954) (lf 53332622934096) (lf 3260711))) (node (node (node (lf 1368199) (lf 16912449543) (lf 1368199) (lf 1368199)) (lf 55528894275589) (lf 40136939708425) (lf 7449960547)) (node (node (lf 1543675923) (lf 138550545711156) (lf 1543675923) (lf 1543675923)) (lf 216197523944275980) (lf 15101206733) (lf 811059)) (node (node (lf 7896026205551422750854) (lf 15436734566) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12148170915) (lf 53332555816989) (lf 17114603713)) (node (lf 10805829783) (lf 17114341567) (lf 7181492323) (lf 3342661))) (node (node (node (lf 42334217805837) (lf 123155503644696) (lf 42334217805837) (lf 42334217805837)) (lf 125906229502117) (lf 8560262138234951729288) (lf 68726792233005)) (node (node (lf 46730922074131) (lf 13087801408) (lf 46730922074131) (lf 46730922074131)) (lf 1062946280693907596) (lf 14698569875) (lf 17114783927)) (node (node (lf 7969714099905612644488) (lf 125359358771296) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 99517749035156) (lf 105181121517887267174711324) (lf 3178761)) (node (lf 35736342732817) (lf 4362584112) (lf 486445941139456036) (lf 3244381)))) (node (node (node (node (lf 1089541) (lf 10470088732) (lf 1089541) (lf 1089541)) (lf 106113677861009) (lf 55530505183301) (lf 495453140528185382)) (node (node (lf 1433745) (lf 139648446742556) (lf 1433745) (lf 1433745)) (lf 11208532105) (lf 5436448781) (lf 69826438324327)) (node (node (lf 99516071190661) (lf 15033172035) (lf 99516071190661) (lf 99516071190661)) (lf 8781505959783715651750) (lf 8191327264458147414166) (lf 2072701)) (node (lf 414348759850500116) (lf 1107986125593821334) (lf 105785658228184424664121374) (lf 3244315))) (node (node (node (lf 13221601413) (lf 1105999) (lf 13221601413) (lf 13221601413)) (lf 12013838499) (lf 1026932878448541828) (lf 15638257893)) (node (node (lf 5436088337) (lf 100067638165556) (lf 5436088337) (lf 5436088337)) (lf 11745468587) (lf 647239) (lf 1958065)) (node (node (lf 87421443301523) (lf 126457259802696) (lf 87421443301523) (lf 87421443301523)) (lf 1581233) (lf 8255168603) (lf 69827176415294)) (node (lf 1302559) (lf 35738356211759) (lf 53332488618016) (lf 3244331))) (node (node (node (lf 9739988966106397196292) (lf 85772107743256) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 12148056227) (lf 57729259970569) (lf 15906726059)) (node (node (lf 5570224147) (lf 13087719478) (lf 5570224147) (lf 5570224147)) (lf 486415151055273996) (lf 14027399313) (lf 2023651)) (node (node (lf 13745371906056) (lf 17047347326) (lf 13745371906056) (lf 13745371906056)) (lf 12282388627) (lf 53332555767885) (lf 1843393)) (node (lf 14966579355) (lf 140200686117039) (lf 15772459235) (lf 3342663))) (node (node (node (lf 95117487743109) (lf 139648178307096) (lf 95117487743109) (lf 95117487743109)) (lf 1368103) (lf 876635) (lf 16980484331)) (node (node (lf 29139004497941) (lf 12885590080) (lf 29139004497941) (lf 29139004497941)) (lf 3288719399) (lf 51132995510293) (lf 1144050110474928310)) (node (node (lf 972865490711117960) (lf 126459138850916) (lf 972865490711117960) (lf 972865490711117960)) (lf 34638307680279) (lf 139103322218653) (lf 3195149)) (node (lf 53330676293657) (lf 4362469408) (lf 125909316706469) (lf 3244383))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3211631) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 106113677910173) (lf 1597507) (lf 1044961022799544484)) (node (node (lf 112710479093893) (lf 10469531676) (lf 112710479093893) (lf 112710479093893)) (lf 10847144907794593103878) (lf 1925325) (lf 16980484325)) (node (node (lf 29139004465157) (lf 138551351017536) (lf 29139004465157) (lf 29139004465157)) (lf 7449468967) (lf 1761367) (lf 8523833451)) (node (node (lf 10671595675) (lf 139654889193596) (lf 10671595675) (lf 10671595675)) (lf 34088551759894) (lf 1135030266232406172) (lf 3260687))) (node (node (node (lf 2483134469) (lf 12214255623) (lf 2483134469) (lf 2483134469)) (lf 8265006124671624773776) (lf 46734412128261) (lf 8781695141208057757862)) (node (node (lf 1695903) (lf 13087637548) (lf 1695903) (lf 1695903)) (lf 96768164659336) (lf 14027432133) (lf 16040943847)) (node (node (lf 1237015) (lf 15436636262) (lf 1237015) (lf 1237015)) (lf 11879702701) (lf 123709622509721) (lf 68727664902236)) (node (lf 121506572230805) (lf 16845889707) (lf 140202699579551) (lf 3277089))) (node (node (node (lf 1105927) (lf 14362402902) (lf 1105927) (lf 1105927)) (lf 1351717) (lf 98531217821735768159698950) (lf 1908965)) (node (node (lf 10805715081) (lf 12080242740) (lf 10805715081) (lf 10805715081)) (lf 15771984035) (lf 1827023) (lf 1908945)) (node (node (lf 118209782161559) (lf 14362001487) (lf 118209782161559) (lf 118209782161559)) (lf 3557187619) (lf 14967070931) (lf 140204578693311)) (node (lf 4228112411) (lf 69823216672815) (lf 15101304993) (lf 3326257))) (node (node (node (lf 110511187370117) (lf 10201096216) (lf 110511187370117) (lf 110511187370117)) (lf 12148121765) (lf 468418346611163144) (lf 1941613)) (node (node (lf 12013707411) (lf 117659958689846) (lf 12013707411) (lf 12013707411)) (lf 130303739125925) (lf 5704933395) (lf 2056371)) (node (node (lf 119307280507029) (lf 16912449620) (lf 119307280507029) (lf 119307280507029)) (lf 3557179428) (lf 68725987057693) (lf 3227907)) (node (lf 1318945) (lf 17114325167) (lf 8634112179769926238370) (lf 3293515)))) (node (node (node (node (lf 1597573) (lf 3342703) (lf 1597573) (lf 1597573)) (lf 123708011454623) (lf 811075) (lf 61029942616135)) (node (node (lf 253969) (lf 13892812828) (lf 253969) (lf 253969)) (lf 15503515811) (lf 1925315) (lf 16980484269)) (node (node (lf 83417800140907063963435012) (lf 1695811) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 16040468655) (lf 51682885648406) (lf 16980599003)) (node (lf 14698143899) (lf 105015642742935) (lf 53332690034719) (lf 3195157))) (node (node (node (lf 4630814725) (lf 548871) (lf 4630814725) (lf 4630814725)) (lf 2886000675) (lf 125907840344261) (lf 1908841)) (node (node (lf 2214731789) (lf 11543412780) (lf 2214731789) (lf 2214731789)) (lf 127555161342088) (lf 15906480325) (lf 17114718383)) (node (node (lf 47832447000599) (lf 17047249022) (lf 47832447000599) (lf 47832447000599)) (lf 12953460909) (lf 123159866687640) (lf 2089087)) (node (lf 121506840682637) (lf 104465551409306) (lf 53332690051153) (lf 3326245))) (node (node (node (lf 581639) (lf 15301927012) (lf 581639) (lf 581639)) (lf 29140078338053) (lf 8486466157489704943750) (lf 7449976939)) (node (node (lf 14027202705) (lf 123157382692916) (lf 14027202705) (lf 14027202705)) (lf 59926672416811) (lf 53331750395921) (lf 1007699)) (node (node (lf 118209782210711) (lf 15301640271) (lf 118209782210711) (lf 118209782210711)) (lf 11289650596080848748562) (lf 1810525) (lf 17114833089)) (node (lf 6375858207) (lf 12953575607) (lf 6913040483) (lf 3350935))) (node (node (node (lf 13490069641) (lf 13892780056) (lf 13490069641) (lf 13490069641)) (lf 15369412773) (lf 128107668906181) (lf 68726792429645)) (node (node (lf 7748434236364146507923) (lf 138550679928886) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 792728653582860428) (lf 102157552558725185994768402) (lf 1126035161941164210)) (node (node (lf 88520954912905) (lf 126458199326806) (lf 88520954912905) (lf 88520954912905)) (lf 3557064724) (lf 68725718491165) (lf 3293443)) (node (lf 53330676293663) (lf 9371810785588483047582) (lf 59930430971973) (lf 3293523)))) (node (node (node (node (lf 1597587) (lf 10200743943) (lf 1597587) (lf 1597587)) (lf 106113677893777) (lf 1859779) (lf 495453140528414790)) (node (node (lf 9961593105864873607174) (lf 125354795368476) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 127005875298467) (lf 5436448837) (lf 139104127393965)) (node (node (lf 99516339626131) (lf 1597524) (lf 99516339626131) (lf 99516339626131)) (lf 12819226791) (lf 122610110881943) (lf 2089211)) (node (lf 51129505521685) (lf 855784546461073558) (lf 69825364451415) (lf 3227927))) (node (node (node (lf 13221568645) (lf 13422362631) (lf 13221568645) (lf 13221568645)) (lf 3615787041520735256611) (lf 1026932878649893058) (lf 7047258185)) (node (node (lf 3288473609) (lf 126455380754476) (lf 3288473609) (lf 3288473609)) (lf 1342097980676988962) (lf 8707854109071898083468) (lf 1958125)) (node (node (lf 84022336846697872777953286) (lf 117661166649416) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12953460909) (lf 6241869907) (lf 69826438225983)) (node (lf 990879889489084556) (lf 137450900242586) (lf 53332622934048) (lf 3309863))) (node (node (node (lf 1630343) (lf 16912539772) (lf 1630343) (lf 1630343)) (lf 10773132750418740527108) (lf 44535120453641) (lf 8255299691)) (node (node (lf 3422724115) (lf 139650057355316) (lf 3422724115) (lf 3422724115)) (lf 486415151055323172) (lf 14027432081) (lf 679987)) (node (node (lf 1253401) (lf 16912449615) (lf 1253401) (lf 1253401)) (lf 12148170899) (lf 68725718605909) (lf 2072801)) (node (lf 12819112095) (lf 106115691372719) (lf 6913024035) (lf 3211591))) (node (node (node (lf 9887797112474236461060) (lf 125354526933016) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 125905692565637) (lf 8560262142083443769480) (lf 13429720636300764741676)) (node (node (lf 29139004465171) (lf 109964048269376) (lf 29139004465171) (lf 29139004465171)) (lf 1062944631225090188) (lf 981902380672499858) (lf 16577781975)) (node (node (lf 972865490711134356) (lf 126458870415456) (lf 972865490711134356) (lf 972865490711134356)) (lf 99517749035156) (lf 123709890977949) (lf 3211529)) (node (lf 53328528777233) (lf 4362584096) (lf 468429893160960036) (lf 3277149)))) (node (node (node (node (lf 872488965) (lf 11543085063) (lf 872488965) (lf 872488965)) (lf 123705863905425) (lf 55531042054213) (lf 495452590436827174)) (node (node (lf 1695889) (lf 98967589650476) (lf 1695889) (lf 1695889)) (lf 15637733541) (lf 6241755205) (lf 69826438324271)) (node (node (lf 99516339626117) (lf 15033983072) (lf 99516339626117) (lf 99516339626117)) (lf 1450033) (lf 9076798002144061571222) (lf 68727732019293)) (node (lf 414348759850500108) (lf 1107989974220062870) (lf 105785658223678075989245982) (lf 3277083))) (node (node (node (lf 11074183301) (lf 1695879) (lf 11074183301) (lf 11074183301)) (lf 11476983971) (lf 1630279) (lf 15638257865)) (node (node (lf 5436219409) (lf 105565196386356) (lf 5436219409) (lf 5436219409)) (lf 11611234467) (lf 778319) (lf 1941737)) (node (node (lf 100615582834835) (lf 138551887888456) (lf 100615582834835) (lf 100615582834835)) (lf 1450129) (lf 6107586587) (lf 69826371108926)) (node (lf 2214846487) (lf 35738356211743) (lf 15101321437) (lf 3326251))) (node (node (node (lf 9740205138888510980100) (lf 94568200896536) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 15369281699) (lf 57729796874249) (lf 16040943787)) (node (node (lf 5570256915) (lf 109963377180726) (lf 5570256915) (lf 5570256915)) (lf 97318390292645) (lf 15101206673) (lf 2023635)) (node (node (lf 17593863946248) (lf 14362001492) (lf 17593863946248) (lf 17593863946248)) (lf 1466531) (lf 68725987057749) (lf 139654889996480)) (node (lf 12819095703) (lf 140200686117023) (lf 15369789603) (lf 3162443))) (node (node (node (lf 95118293082253) (lf 94568469331996) (lf 95118293082253) (lf 95118293082253)) (lf 30239724199971) (lf 12175328519692063703106) (lf 15906726061)) (node (node (lf 46731190542357) (lf 117660629778496) (lf 46731190542357) (lf 46731190542357)) (lf 4228259887) (lf 50583239802948) (lf 2056315)) (node (node (lf 1269787) (lf 138553766936676) (lf 1269787) (lf 1269787)) (lf 34638307581975) (lf 139103053652125) (lf 3326221)) (node (lf 53330676293649) (lf 12953575601) (lf 130307497435301) (lf 3277151))))))
set_option maxRecDepth 524288 in
private def p2480437 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d7a3f4c7e908fd2d7e4f688d716d62274102887d03ce01645af4b6b96d6079c02c8b5c96eb199c3944b738cce1cb25b8c34516df04141b44b6d868a0e125b5c07110f92d6e268846694470e741cd8317144527b65ad89ed006a2da61a9837496cf197c36549ed96b6216c49789ed06e52d961cb829d06e92d6e0f3805916b621f25b1c35106e92d8646b8b5f96b225a25aec0fd02c12d6e078816096b304140b04b5782c20dac02c8247054d2d5608c811300352d4e20f850296a31b841b84b4f80e211d22eac5d50bae26aa5a6c55f0a012d2e3678500969304ac09489b4963b107c58e4b4786d62d1636b850096871c6438d8492968304bc1c14b3f8882186a59ec335065202aa59dc1f30b791e0e3c180969673173c30b4b3784a228ca59ac08b05ed2cce0a3817896631a5c5794b2f83f20ff2596c4e30a012cae1378370965309d41bb4b278c72180a592c12716470eec1cd47e38fc611fa590c1f107ed2c7e27184fe963b173c2f94b1b828e148258cc105162f07f40ad4b1582162c3a589c41f142b28542fb4b11883e2862587c561161b107c2824b0b87760e62584c26b0c052c1e0ad8b05824e0e6a581c6e30c92180a580c0f103752bfe04581ba95fb05341ce4afb820a140a57cc14707352bde0f383fc95eb0a341cc47e58fee1db623f876d0fc92bce04582f895e310cc3034aef85820bda01bc271006d2bb61a8839c806f0ab43018607095e00dc21c49df841a277a575c147073918ee2ed86f7089218ec3144ae98c7a0aa2573c04b009a0e12572c5f50d9a1c8a571c3b1075e1c6c0ec819295c304141b74adf86b20f3c1d94add896619742494adb81ca15140c94ad9812e0f3456bc78710161f3256ac27105591e3600381110ec2204c3c64ad384ee098c00d4ad183ce0fda567c32d01552b3635682950c4928761a08a1c8fbf032c18780aa8ec71d8c3ef847e9597173c2fa4ac987060e040998283050226d2563c8150ec92b16227864308952b0e1d985490e912b063808722957f02dc05a83fa957b193c32a85f283bb07742a485aa9577138c2874ab988ca02e42304ab7820a2ad61b486d70a052ace368873c95631d5c4b04aaf842608544804aad864e0a9a541c52b15052aae34e87389553138428f4aa78da21c92552ca9501562a8e0c383e307652a5615e8a9495130af45444aa1862e0aba54fc0e506e52a7637d839a95370af40554a998bbe180a54bc7e108fd2a561f083b095270ba40db4a9187c602aa547c64312092a361a8837295171bd41cd41e5830e07924d7c3e7135d27a61ad89e89513061c0554a87857e0eda542c3bb078229fc1d94a83842a05d2540c18b092529fe3888717130d29f61ac818707c629023b9c79b08fe1dcc3f44a2b87a228aa53dc5910e7929961d983b703ae299253cc3270155194e1f2839a85bb0a441f0839685730b5416e8653057129de08b837294eb192c53943dd87ba0f7c0554a73855e08e41584a71879e0e6a537c291015529b615f82f094d70ccc13582b094d30eec1d94a6786c20d7c00d4a65862602aa531c25f055929862ed860094bf09841b84a5d8d0e180a52dc0b707f929661338a5786660ac252ac6f507da0e6a529c295055929462a68492949f14ac2948961143225aa3edc80b0fb5293608a837494971c5c1dc4a4988921bdc2904a478e0219c43914a458d9e1c92521c6dd0c0529061cd8a3f8db60eca51ec32f04ce0ac251dc28b055528e6146835b073928de50782b0946b0a2c1534a338b9e18c42fb4a31803628be208841308e928b61a8837094570f4c0554a21852228841eb839f8dc20e7a514c01b144f0a341ad8396944b0c34511c1d7015528861eb8396943f0cac14882ae943b0cac055427b85620abc11c827a931327b44c44a1b84ba0dc2253c35506e110f623b8475094e10f250cc4e30a05285e2b68728942b1b4c2814a1386ae284608a8372941f0ccc19e88a2941b0cbc13382a6941709ac32482aa9413158428247bb902a1eea503c32f054d2816373872c9407099c45a4a0186a60dc248bc917003527fe26c847693fb210c4a280aa9333243441c899893f7192413782ac8f6b202c3da49f983ba064a4fbc09708fe1e0c40a87e093eb0f041fa49f38ac207e42db49f18e221bba4f7c5db0c7a18924f6c35706aa006a4f5c5910a1d27a61ae801a93cf15ec2bb849293cb199c39149e38ada1c924f0c367048e0ac24efc21f0155277627189db8ada14024ecc09700be1e04409877493af199c2a7872893ab01fc17c478b812e1dcc3c549d38c8e24ea4e8c5670b6d273e1238366939b01fc06849cb84a20d9a4e4c23f0531271e19982a8938b083c11180aa9387199c39349c18832140a4dfc68b04ea180a4dec33f00d60aba4ddc1fd07ed26e61378374936f07e41fb49b5800e025c3b288150f051da61a283e511bd1d9e00387690ecd26ce1a2836693630d141b449af87d202aa4d6c34506d526ae003847f0ece20443f149a981e20dd24d3c4910b09269618f83f48ee3001c3b98770934702ec4d0c097064a1e0440987c0933f099c1b8499d874a0bd24cdc219041202aa4ccc25d04da006a4cbc641052a0aba4cac23b0592123e247801a93271b541c04991825e14424c7c1350b260efc4c6c50f0dae0e0a4c5c5550b1616da4c4c37106e6045408e825d0035) (ReplayFast.packedGroup 6 0xd645484add857e006a548caa50db629bc1f08a90895312a438e875e895320b438e84a902951616345860a89532f8c5d083590e2e0f9455283b10766150c19c807f057e2b740d281890b020be400d84a9006a16120a5c9e102962f54451452380d605ca0a5c14b0eba148a5f2c64712a1148e291854f17e22192291c52317ab1d740a549e78b32165c4fb45238296148c2a788f511f620b447b8b61110a279c10a82c10e322f545f2867f05ed2f9641688f5048e2d1c07881b303122b4c4818637083e2eb627d84fe829727842a7814b11422eb445988a110be04142828419135a091c5cb88b5169a1b3c3908667178d2eb64f088a3067a27842a7871d11462f0c5cb88b5068a20845f18405077628ac323838100d609f415741ad842e06b45fa47a18f42025a0d7c5b508a614320a5c14b065e06ba25ac8470b1214720d7c52302961c745f181af0a6212d402980570142212c40c8105169a138427188470a3a14842a086f30b5512d638e858317e62e845d68bf5042e01fc5f281b30b0206245c584b315e609a400d41af829612d40d78828896b1c742c18bf317862e8425a8bad8e3a2f8c5f68a2a835f1c742c18bf3068a2f0c5f1840507760f4c1e88bed070602ac0938bac8297148c4f0854f105a236447b8901035e219408289ad169a091c27086cf09c61c8447f8667141e1c742c18be317422fcc17c82f100fe06a404282bd057e299c00d80ab029603ba100c09704021e863c088130f412e7612389b2835f2784507871d0b06153c5f98b9d035e1b3c27f8419083e240c54dc68b04d6182a0d7c71d0b0620b45f1854f0e42199c5fe81af0422081454d82f497fb160c4168be317422ff425ac4b517ca01ac2c084a90b092ff6416875f07d20f9c055807f133a06ca5cec64713af2e5c481452393c22e744eb451d8a3a1b7c2914bfb8dee11242914bf7824e05da5f8c10517252fb638e8583042e0cd403f8bf3036615142c084b313392d560c383b5057e0b845aa81b295af2b5c04b478790161e1a5cec54f0eba2e745f88bed00a22fec037833717ed2fee2a7875d173a2fc45f680510e3a2f8c515854f173a2fc40378bec97e3228442f8105135a091c28085050d9e106439086670be222d4322860a97db1d745ce871d17c6160c5f68bf10e3a160c5f683370a9e192c5fb805510320aac0828bf9848e2d1a5fbc71d0b062fcc5fac58317c612d40d2820701560af41dac3b50dce0eba5f9c54f01e206c45a38501048e1b3c4e1c9c305f12fc619b864b145601544148819055604145f7c24713592fb619b821713992fae12382aa973b01c45ce44b59742160c5f284b517d312cc2c044b597c62e842c18be50b0212d40d98be795120bd25f2c5450a8606cc0428a668a87150c2a283b297c712042448580939b13744e64b9d8a9e0cf432582b1048e2e725f0c07f0365161606884b500fe16125efc54f17252f7613482b097b7041442e4bd980a6014440e8a8310312f4e08589b093af192c46c854f13ae2f3a5bac7190925275e4eb89e1114620b447d88f50e2e2dd44d8810b020a2214432857b0aee01c42498bd30582299c5ebc08504d20bda5eac0850352299c1db4bd3868a23ec47a80f1021622142bb8a830926049c160838307760ec25bac54f13ae2784451871d172e240c135860b16ea106443281050a092e5e1a28b9697a31b3c3904b978e522e9c2f8836696eb153c135860b083212b427f858109c215142a08b7489f71b4c27d85f696eb1c5c41688f504d6182c20c843309fe299c27183b711fe0afc29486f30036050428f460584d6176c30249e1972e2dd44f0854f179f2e6c48449e193c22f262a78b9a93c327842a7887d12822f24478871d17862f3619e8bcb879e1012537c39b0732050c5374bc9868a2e9c20c841f13021ca41b38667048e2f1e323860a93c3153c55387250e521c04338887d13021914038833d13c12f1614883989787084c1108582978300fc09243d787b20f5c0554bbf87d60fb40554bbd965a23fa5ddc14702f52ee627184410a212ede03580d0976b042c59649a7890e269a5d9c647176319ec5d5c5dd0c052dd62a78bab0c8e2e745d3824708322dd43054baf80a62eb602881729757153c3a9890304a22e725d4c419174f1c945d2c6cf09fd2e8e27185109743120c2468580973f12442c04b9d954e0d9a2c3c6450c01160e2c384850b052b560348ad497371c043924b99824e147a542c5db15092e5e2a78b95820a2d125c9caa706d12e4609385890a3d2e3e32f82c8971b09c43014b8b84b62e2615f82ee970f0afc1224b85848e096c13489ad003603c45c1c18903692e0619f806f055d2dfe1c782ae96fb13a42c5850c96f71c0439e4b7980fe08440dd4b6b90261d8400347d390221f4a5afc2fd07012d7603882ae950b1bc4356862293db148429184f10b5526265af894103a6075c0ea81bd03ce2164496895b16d625ec5ae890913da05bc102889d00ca26242b383fd07ee1c942de82ff0e0a1c0c26684d113ed262644e890910b624bc4c488d707ee2a141a18369021625a2542c85b125e2a14478839b144e1b7c077801a96c3042c5a2cb4506d127b60f3805910fa27b45b04b5d83ce081c105889d16ba21f25bbc5670e492dae052820d12ba216c4cd889d10fa079c5aec05913da2d7446b4b5f80e2)) (q (ReplayFast.packedGroup 6 0x272618889c88533015414c45ab898e16aa27bc41509ed10de20884368877104421d45e7882e179a2d4c4c70b51113e209844e8897104c22546b589921ad2226c41308992abe18a8b8e8f4f069c56d41dd898e07721d3cb4b0e4904f61d3813d14ce223a09ec13d17960e9c533888314ce0e9c3d38b7110b9188e37b84490c452a4e2718a91825e143a3d3c13d17960e9c3d3813c950311245a747a794ce220c1a28405077628ac1c0838300d609f409382a70f4e05ca4e1c7990f0f1e1c04b4765800e2b1c3ca44ab8dea1c5c3a443cb95ae0f2a1d3c3a7179604f21d3c4ab11c60e9c437813d029604144d687650eba25323b2c247098a244c263855f169a141427086cf09c6106436089490cce17c417882f912a20afc042801b031206d407185250dba1822309c765000d12ae255875d027912ae1d3813d029612aa2c1c063054d12ae1b1858313860d8c46e886311d212ac082861293870d8c4e18017001e247c43481230abe04140dd81b51742140403f8187048e02ac15e86cf05e2289633386c093870d8c5c284aa8fc31c0436045838b0628aa1d3c13d02960e9c3f08bcb11c51f863ae894d0abe0d144898b85080a0eec1c0827d0552191c5cb8950874f04f41d384048ec316243a446c18abe1c82309c247075d0e9e09e814b145601fc0db83a713390ebe2af8b46874f1b045db40cb8196289209ec333027906862ef8244827b1d8409e88651502221430983a7105a23ec47a835917da06842af89010432266c55282bd0e360ebc24981a30d220bd23e1c6d50be906861d3813d10ca2a04442876117da0d64309882d11f623d45d082470f86199c3f082ef057e1c9c48487170766062c0c481a10926006c2578045018e2a923b0c61303ae04f44328a81110a0e9c41688fb07ca0f8448480ab13361c0406289010abe2e8412389c28c2704f443283a7105a23ec47a814b06c62a0444287610c252a260a6839a8c270d645f684ab0c26022c172849303160eba255c7c30fc212aa540c10514f315b45c94761827a0e9c41688fb02960d8c1f083e30156160e03f85830c2706ec0db803f0312048a0b1c00704b21d8440987a8827b0e9c41688fb027a29e4442856d02162ef447d882d14f222142b6835911ea184c537839b07320314063813f02c60a3400d82691752011253cc2111521299e2b68c00827b0e9c1ac882d11f623d40a5813d110a15b40858bbd14ce240453c8399073629bc146813f09be006c03e8bb694f322142b6861294cf2ef41ac86130736051c47f8a5189c62d32309c3e5179d04f609e83e107c602ac03f8add036e1a4433f8a80874f23641d38bd311090e9e46c8613074e0ccc4328105105a23ec47a814b06c626b412387c30cce1f8417784ab057a266c48089d78abe2f445a647e181162dd2255ca89037606dc177818b031219740918493006612ac06847c385e22bcc17c82bf0582021400d849314ce062438d83b2874f20b447d88f502960e9c18687c2874f0eec43283a703ce04141a2838104fa2d5a1d3c865077604141a2882d11f623e447988f51056052c5a08381070626b409582470b06022c03f89af12121c0439d8b7b0b120e9c2af87e0874f1c84280866709c20bc41d283a7058229423f0c3070456155c2b4859b0ffa1fec40888150f661f8423f869d050d184e46c861311f620b44eb8a930196081453c4a9391f620b44eb88f516aa28a619c8a78827b28a409e49d7905a23ec47a8a93155e0844102855f01560af41da81a303120bbc56989d696870afc1d8413d827a2b745c4808b010a0b945a14b8997ce06da56ec07f16f20bd4089811915b92a4e41688fb11ea052c5498b851512022c09e8a8916eb02141748b4394ce0ed41d8818b16e92a260db8a8905dd2a4e03f8b7901e2044c08c89ad0036091c5c44a298d2219fc249818b15260ed209ec2f900fe04f227ac719076104f617c82f115e6021415e82bf0582299c055801b0926061c089813d09ea03ba4e6c06d1399184e309814b061a20b447d88f50f871f0c19880aa8f87075c0ed81b701160b840428a6716860eda309c82d11f61c743098215042226bc3af461391b21f0c3a883bb11b22424380834502960e041c18b7b0e76049c30947c3905a23ec0a5871d0ebe1f0c4d746138b12278430949e988fe1a8c3f08815100d278629584d90b95184e34d827d105a23ec47a86130a4e14742e5844d0d8e1bdc28f86e90c49184e34d827d105a23ec47a88ff0896138c36c85cd0c26241432086268f8701fc5bc85830f4f03c45f74583836e0e9417742a18f86202c3d341ad80ca05ea0a5c9e1029606b445182a110fe042c5ef42a18a9e27a42c18403079e22b441088a706760cac15080ab022604640a18a288b07153c2c189e997e2217a2c1c3cf0e3a2f0c20242a186760cac055814302e6019415089e9072d06b60a581ad17e60cbc2c145c78df6053c1cd4583879e1c742e385829807014c02a885b0dea0e822e3c5c7080930060858b92977b1bec5de4bff803a1d9a5f9c1ad110a12a62a78b60835b052c0d684a9065e2fca5fec1470a392fd60558bd586b22f525f9c21b17952fb61ac8be38e320b041d844a9895206b2393c7010e4d12a62a78751179d06b6254814b06b20f3c0d68bd580a601541cb4ba1820a2d1a0d6c32f0e3a0f3c0d684049523) (ReplayFast.packedGroup 6 0x226408f8ca69963220c08f8888995f045c1bb4cad8caa1b62655c56d173532a62af87249917252c6454ca79132045c4094ca58bb626fa651c4e70a05328603f81ba993f06fc0e685b6993b047c08b881c99370c044f44c998ba217ca64bc6d30c3532563f185d30ecd324e40d888713ed324637c85e3052e189233bc677100b11fc4024c8f8d3e1cea646c859125a27da645c849123a27da644c1fb07f91f964ba8751130115c63f2857095170f6c5454c87912a045c08f801a990b12ec25f85b499070d5c4444c81881a102427f4c7f95ce209a63ec15d189227da63dc8ab103e22944fb4c79929e248442689f698ef13c43774c7583f61dba639c5df082d31c6322843898df02140224c6d811612da635c9590032003c00b88a698d3162439e4911928a2442386c70d0e1e2f2a5efc68712a21a3400c800f17bd319e1e483c70f05319651f87e298c7072c0ad4c3d987a1404627cc51189d318608b811f10d1317e2a885b698bb012c024815e98b71d2c3ab897a98b3126424b850498af105420b86ee98ab12ec25f85ba98a712842824c518a02127c2814c4f8eda1fdc2b947f1987a1e043c387f10ffe166c2718a190a02127c2b94c4d805e184c3d84c4b987a166a624c40d0812140a623c757129531163ac874b1211310e34a872c98831fec2cd4c3f83d607340ad4c3d89ca14d42804c3b8b2204ea61cc4e309ce1d963b2813a986f1e043c187d10c26139c2808503093e10b261ac1c103861cf2619c4c1097e1ce2618c40d081e1b62617c27306f1309661284d2985b07640db4c2b81ca048a614c12702b5309e27285510a01161e2178586984b1e6c3f64c2380b20582610c70d0d021cb2488c00f1221307e60f896e979723ec5e54c1f89c6303a5c2c00f17090576025804902b930762ca813a98370f0c1e2876e9833134c3b187ea8d271a4c3408bcf91922f3a60bc12702b930561cc839d03be038c0a94c1383fa07c444a4c1191c6006400780171111303e07f8c0d8ac21402605c41f0bed30263b88c078aa215743f44c0589a213340944c018ede2fce3ec844497df173c30d41298b1a16544fb40e189ce04a40704be7915a1a345c7c00f171d2f7e00b880a97a3139c2804bcf8032005c00788309797006400b800f10852f0e04b880d0d452ef61aa88a6972f047c0dd4a7786ae29da5c7c01700321fe25c4c6e90a352e1600c801710212aa62c48aa8922300644884b818b1216da257c6070c0612bc21c4b7580fe0bba5abc91d129621244da4b558e022dec1fb83f50e4a070c29a859b01761e2c4014b4f86b20afc12d828d048a1b741ce839902860f84055806b06620a9a5a4c32f08092bbe15f84f500312b761b08be3002d2b6e38d854c95af147428f86f70899292e1ac83e514952b161b0835f09192a5e03684dd01a128fe1a383490ecd272638d891707650cd603180d086530ca419a892a925f1b8451f492b945602ac0c383b49237151438d891b124f0d7c1db4923868a0e0a48fc3450701246e38d848d122e0d841db46278c4e1b74315491783221232489c945057e0b040078911802e2072486c2bd057e1fbc05548f5807a0232461cb6b0ece1ea43f1866f04b1006e425801a914f215c4614869903221a2444c829114d210e416888890632094418481d9086245a40ac8471029204e429881290232074408480b909e202a400c85b10011fe641087f88fe720e43f948dd898a2b12249c83f09251f9e41e87e68f9f011c3e7441380ae104a203c833080d20d602a89c8889f1314227444b898a112a226c4c508991fbe41f87ee888f12f42234445897a1112221c4bd0885111e2058446888b102c22244438816110a249c8350925006600c8492801f003c2494017802e124a00dc91f0035230e495801a90d321a400d48a791ba006a444c8f5003520c6461801a902b246c00d4813924e006a408c8890035202e491801a900324bc00d47f9914e006a3f9c90d00351fbe489801a8fcf244400d47cf9062006a246c48d0035104e209801a880f101c00d4415882a006a241c48300351046208801a882f105c00d47c78f9e1f1a3dfc7cf0f7d1ee63e787b88f5f1f3c3d7479b8f9e1e6a3bfc7cf0efd1de63e7877889df2004277447f900211fa04bc801012d001e40080068ed7202c3b547ab90161eaa3d9c8110f651e5e40887968f2320443c847d990221f623e4c815152d184e40a86128f1f20543f94789902a1e3a3bec8150ef91e0640987808f0b204c3fc44ef8fde13ba23fc7e708fd0d3e3e4834e812f1e2404b47818f02025a3b7c785012d001e3b780068ed71dac0034ac380962d2201bc00f006d2a961ac8aa493d313044f445d5881e1752517c71b158510f6517843c93b301244ec4a4186b22902569c64b1701181631e860495971a145774ac78c622b2a562c41315892a561ac8a9485bb0d6416e4a6b8c8e29aa4fdc07113f50a160268284826f012c09b4287809a0a1a144c04d051113be20684ee8d4b130435244d38976134a216c40908591a8e26086a28b3f12fc2cf459b897e166a2cec4bf0b3910ae204842a80bf012402f405d80920172223c04f088d111602784448887013c221413b809604ea09cc04b027112ae1f284aa8fbf13243ef4a5f86aa297a21cc411087101ce028807282a7014c0a9415580a605520a8c05302a1))) (q (q (ReplayFast.packedGroup 6 0x4a2664c4bf19912c2631c8b08992710246b24c39809630e2646c95b19192bbe4468c9295ab0d7c5774a239b82288a01bcad5006d26260638988970b18f45c24d458d22351265ac705196903861a680e093931c6c4e445838662160a58ec633163936d63248db49b5719246d54dbd8dea36f258dc6fb16352c9e2ed8b26995f0d5c6574e1b8d12161a5f3c68f17cd2bf637d8afc9bb71bec6ed4a618d0e2982630c11b18c12e3e4568b8e9aff1c646bf48f5896223d246ec05711b9113e02b844e889b015c2264e198db61b8466989950761385e36d86dd06260c6c3324e15837606d40428189100137f64ae800f1bf9384e2958cc49c231b6430c86570d49383e07881789c1b1b742574e0b823a382613683749c0f0b041db49899312089a702c12f19b9380e19986ca9c0311044a04dff884609542fb4dfd92ba006400b88009bf700ac0884df9877626ea6fbca771436367c40044b78b9e18cc2fa42df80fa002c021803505be0b9c1d980d1096e06940c94df583c6151c2d54d9187a20edc11d82c8939306441b08015001612444e48d91076d339e67385109be70a5437c8cda9be30cec6c54b53820a2d4a6f7c3cf06b20e622c1c2690b0537b637d815288d71494235851e999316442c68cc895ab192456a4cdb8c7a336a225c057089537ae1eb85c7015537a66c380730559379e1ac829107c20e626f2c00d0066342402082b10c0e0c2c2ed82989bc703fc5874de18bc60a3c3124bef8c662fba6efc2950c4e1af41544c6998d214926eec7010e75376e279814d0a49302e31985cf1815376626881ff0b79375e26885ba9bab06240dc4dd38c662cfe2e78b3e9ba335e46904dcf883a108c4d54dcd8b2229ec367850c9b970e740ef83989b93078c2924dc78e021ce26e2c07b0365370e12e826d082937060298055073936fe2b387289b7b0a441f583989b770aa401a82ae9b730cc40318bdc95eb0d6c57a4c97992e14426dbc4dd08e536d6034843308e536ce14a839c9b6309243b3415381d6054a6d7c5cf0e0227dc3b786690d3a196c3d9861f045e0a126d6c3c30d421cea6d5c0691b5309c41584da78ac216da6d2c6671581368e12e826d1001368653b8d9f0036286e1aa8a1a9b3f047c6cc4d9d910a0dc41bc8a7706aa047c4214d9b8e22223a6ccc26d06f1365e34d86269b2b350c2024d93885227626c8c3130591319e63387831b1f165439e4d8d86ae210a6c5c06f0561054e0ec8152852f0d6c14b839c9b130d6c2094d87855203241564d85821603f44384d838e022dda57ec35d15f92e162ed827104be104c314488f86a60eca1cfc88f17090e5e1cf83968c571bdc32184490c55360627086cf18d215326bfc7110e3631aa6bec313062e091263bc7150de631da253c265094d054624980170032105420988150b421bcc292851b0a4e05426bdcb4b0e4135e638186690e4535de33882511a2535d628186d30be535ce1a289ca9ae315542c685b69adf08fc1534c958ba232526b6cb93049a095407b88c29ad7159c07e8b929a47107c2b68ba68ab7156c6914d1186de0d9c07b81070da20d1c55387670e46156c2b78d109ad309443388d6786ce1b443914d6596d61f442154d638ac22d826b0c0b715b1357e0a1817a9abb05f40ea81789ab70a54157817d02f207545674d5985fe16f42db80bf039e1dba6abc30105fa18626aac2950df20e626a9c41f1569354603882b09a9f03dc1b44d4d86ce1b542fb4d4b849a1d9a530c63914c135260858b10994b18e46524d478afe1a343964d43842e350a353c6a70bc218926a2c33315e5350e10380aa9613176c3458b08950b18e45424d199a321c8a693cd391a861c9439487030cea349a6a1c5530ac634726a0c0b9016a16ea69fc06f08e534f61248d149a7708ac1b34d37877a0efc3c587810f8234dc2a985630fd20c9469cc7030cda1c8a69bc7810f821c9439487030e0a27dc33a83249a6b07f41fe4d338abe2fc2522c55f148a2d32698c24d06cd34be22085129a5b157c2db4d2b81ea040c3094d29892e27da693cd231a3934962a98d238e0a1c92690c7250e46128c2a987e29a3f0eec0f384049a3b0fd41fe8cd9077a07fc4fb41e183fe0ff20aac1e102a9346e2c9858b13ed346636685f29a2f0dbc1b38101147d34563c1876f0c2628fc07983689a271f0c1b34d118cd21f8a687c27d0c3d3436123836e9a170f0c1e289f69a1300cc01f82ac9a0f07cc4e84d0584fa1872681c0d5026d34063cb813699ff195c36c4cfd8b22164c56c4cfb824e079c0bd4cf98e5a1b8c3014cf78a42146c0f080e302a127b628e852113da1bb40f185c699eb1e043bd807699db1c1c6764cf389c61432678cab3070133be2118a3e99db1c244fb4ceb82360dca674c31f054d339e3698616968304bc5a086d70a1d339620c86870c15338e28786cf14f53386220861699bf09441b74cdd83e6056a66dc5db0c5129763238a5c99b30efc66bc1ef07ed33461888cd099ab09541b54b4386be2d0a669c36103120eca668c23f05912b3e19f8ace999f0d141e08382999b099c5004ccb883211c2538c35914e133262218cc78fb21f8a662c4d908f1330e368873a99830d6c1ae8410997f0d2c1a68612997b0f0439e4cbb8b221ce265cc2750b0932de2f986d309fd32d62ab8724996721fc53b87f8994f) (ReplayFast.packedGroup 6 0x4467368d2311920b2c2858241121e20fc41d84b90912029c04f848b090225342a985630ace157c1cf8d770da21bfc3818a8706ce0da43f188e3048e00ac3c88d1d063e0bc417c8085121a034c6698df9022135de736862f1a4623244a6850b0c8e1904325895112aa24cc2e78dff1aee399a285c62f1c22253426384c917261ca43928b9b154e1bfc36787050e062a1c4ae836711c6336473283bb077a1d2437886f312aa2524285837f0a22110432589329ccb00ac487883b0972247c491822b01aa230a708c75117362572691ce6d1c2225346918d6f11c52e265c4862c8f831d8c3e083249adf243c41d84b90ea2257438083c113ea1cf439d8ac117360fdc3278301094614d461a80bb13ed348e1a882410912122c24086470c9625444998e6f12ba399452388ad04ce0dd46b7839f1a4625126b7c267013e046c08b811f00e61fbc6b782f09cd318bc328864f0cd225443228639126633844aa4e119cda39a473a450b907612e43928aa70d9a1b3c1c2861b1c22142c40785b71cef07fc3c54e7592ba18bc32386410c9625444aa89331cde238c2e7890f107612e46bc8cd91cea154c2b18d1d0fd21f246ab87fb100e1e2c35281ff017e185c2dd84410b3d39d666c8d790b9e243c41d84b90e521c946ec866f0e0a27dc6ab8d1c9ce7157c738c41f174d39be26384c90955399632383331cca2542736c8fb0ea61d743ac895d129a39a44ac4e6b848e0de2734c70119522512722c2691c89399e487883b0972374451f83689ccb291c4564d778aa6173c487883b097235dc6ff8dd11af21c8c51f83670db2093406c88c29cbf099c1bc4d7d8a12186a68fc26104e61fba5efc59114f6347c2db4a9f82362a32395c41f0bf50b9e220894884830904173868b12a2199c35f8d7d12aa0ccc39582a8950f131c264870109562572395c247158d0b9e12082e7199a2322173c27d04821a2c4a884890d1e387c3338a87121e20ec25c84c709921d444a687230e5235e436887050ac60d9c1b487e9049a0954255877111c603541c2424185ce397c13e88ad0482199c244848b1cca25645ef874b0e5609f47338295153e2b1c4aa4e6792ba23ec05480a711c60fbc1e0838106860ec2732c8fb115a199c487883b0972131c2648ac10e4634e4394895d0da21c143a8894d0956158c471838119b234741de8e63864627da72fc75312ba1d646d289588d330d141e0838085cf22b4245848105ce256434c8e5f04de232412386671acd397e24584810d32191c72f4e5d8f920c84191878285cf35f44aa82410912122c1738bde97cf107c4994a9f848e094451688c885cf199c73088c906a60dc412e87110b9e18c417388c906a60edc1b8826d153e1fba173c2510be90b8e39783ee84831224054848b05c61a3c5f38bdf05923344120823b05ce3972730c251158d0b9e3338ac704a20dc446442e38152122c17182c919a208ec1734e5f8d860aa2173c6c30d7e0aa2171ce5f0d7e0b8c4ac82e70c1a199c26384c91582257425588350551397e4aa8e5f1c3b190414a8e1c9cbf238c4ac89550cce19045438e1d04fa131c26487170de21d241dd8e5b0e4539764aa8d7d8c823872543cac112b9249e2bf85790031179607889b08967372c6f380aa85db249c00982bf05da2a1c5c580cb04b6179417b818709652a1e15f82ed1afa0ed2493c013001a2a1c15f82ed003235f44934e5b8da20e023d2c7a5040539660a588fc95ab0bb45c58013057e0bb456a835f0bca061c1da83b7019635fc259c4b3036d2e465c8873c9caf320407d861295ab0afc176825b05ed0bb6009800d150e022c1768ad4970f0a3c5c34d7d830e17960098a2917150bb615f8013001a2a1c1af808b00fe006451589af0bca249c38c81db154a0fbc6be831b05da1992502ca0506ed395600480130fe52e7e2438b9e9ca70d4c1b94e51820e28fa543c18b0e362b145434e4f820a1402724c0f517a138fe1e883b49c7313842804cc99992185a1d4c2bb05dd086e47787010751030e061821b0ea623c43ac88ef0e0223a41d4cca911c9030e0618337080a030c19b8e391052238c515807f036e26740c586910cfe3042061ce491c7238fc0dd80c3010206d47178341080a062c0c483a50752304444485e514e61afc35c86649c7f22843ac88ef0ea623c43ae88e90e0203c4470882711b638fc72788bc9c7f047c08b888911ca129c71f86c09c9f0da41b78d391a42093c51f4e4d8c6e35d620f8d749c97157c2824e499052238c5158e47867a1012722c08505f1320e1aa8c829c871cf418487389c83025c4064e3f8ce223aa71ec71907a20b141d84e3b8eb223ba71cc7530a9e23c43ac8e37973623ba638c6090c0612b463849278e32249a71ac2bd05dd38ce38d8e3183160eca27ac65d09e938be10b8e2d80f606ea715c35506e52e0e08a8215170538a64c083c111d5389e3378e258ac61ca2711c6890cf631aa3d0c7a1040538861308273114d2e1e1af85e304b62e1a70fc6910cfe31aa56dc18b15b530f66248c3c93b703fc4ed4cc98816332261cc40d18712d3e0098b4e81c303d407049c98022272270ec4c50992189a6e7c55f173530de6248c368fe312fc3f84c3d897e30f26accc551ab1356e3208d5a9acb10246e74c05897e301267ec4bf19f9346e25f8d1a93cf12fc4f34129897e)) (q (ReplayFast.packedGroup 6 0xa34531406d80da37aa6f6c06d015537ae108817c9a13019414a8397073a350c68480cb02e537a631e80369b2f01940d68179019600fc1534c9b8c9e326a6cac27d087e365a6c8c1131085362618f82a891bb18b446e86248d63190435686268bc31ac42f0862c9aef15e42bf8c109adf0cc434b89d49ab71a043044d438dd60a543148dbb18e134c61f283590741349e14a8c7119b5347e14880aa992318dc5894c7186ba3622612c00f002e006440a465386b2194a5fac44d0a352f9e17f8d1497cb09f41dd8396977f10642344b4f8d5a189259ec1fd02bd2be6401859e932326442cf4927849e34f2046c08d124d12ce04684b285db02341764ad5811a2b52574c08d1b290546046815095bb02346f549ed811a27b2567c08d1ab52a960468d42950f0234567400f811a003a00bc08d002d29be0468adc94d3023459e4a65811a2d3a194c08d065124ae046892a8033023400c43d7811a0f5a065c08d019528ae0468bbe935f02344d743dd811a0f72514c08d14dd288e0468bf4943b023451449df811a288a4e2c08d143926d604689de933702344e2495d811a29924acc08d154925560468a2a815702340554951811a266a4a6c08d0a86005c007849318ad25265c28ae8928b18f42ed8b85006e37a2499c4f115b5243e0938a70893316dc24c85ba91f7049c471c3590739232637d835915f122b60858500911f09f4093839690df084c5a4483f84da0b9a41dc4550c2d1fbe197813c8f4f11042864773845626d2285c085037113266c883b2898f153c5b944c5873237b41cb44c38426101225cc5911575122e728836e8913021408c81ba89031c44396439f8b2227ca173c11d06f1090608d83788153049c28940a784de2972046c0a910de13242618241011a1b2c053894d09020c7c69a40a7815221bc05389590992130c120808d0d960c7c487883b09721d743a888fb12ba0b9c4568b9b07fa07ec0f583f5158234e41e18675150e27da054c0a712b213242618241011a1b2c054875d0ea223ec4ae839f0a4e14ac4a48933128a132426182410d960c7c19988ad0e02243c41d84b917360ff42b48557186a0fd44fa8d390786238c4fb80b5017a38744aa84410c6a119a1cfc95912ba23ec18f84c3098e2e6c1fe854f03ce172a054c0a712b213242618241011a1b2c05488e305ce0e7c240c33d11f50e7e456894d063e243c41d84b91a4d0b9e0468241098613247014111827e0e72054c4c709920cf4255875e814f023412084c309921b2c3ac8757129a23ec18f80a71a6a21ba053c4c9098609043a5895d0eb223ec3ab86cb0e22253418f883b097202a424583fd03fe0fd41dd83c10786306c47187b306b20ec419982c919a208ec15680711266238c054848b09920b24152822919222bd4521828512aa1bec4a882e717dd027e37d8af8811b04444ac875702222564736850b011a027c46480a70e962572053c3f10152029c39783ef04821c4439680a7111e1e9c72f4263878226da04fc11112b21c44240848909162534736811112b225146b1839f0a1602341f882410152029c364874b07de334c5a18e450fdd02364ac8241098a131c5f288c90e220234123809f1bb61bec13189510e5a153c3b9886f028e2514292851d09c214a45f384fe8ee7153c5d0894484c709dc13187ee813f02344a6874b12ba0dec4a485910ee616dc0fe809e8ee71c44120812d8a9e1cb204fc94d1292164412385b703fe07bc04f86d706cd027e2da82470a1e25145a38b1f1a06125c0d78c24811b25343a5895d06b20dec41f89490d921c441208489014e027c24082f9025a02340058d1f032629a2096c24105e20afc17c85910e22243c25c80850fde062466983bb14f61cfc36787070e12143c093812d10de044c07789450dd21cb42a78c710a0213fc64f89511a0610943b9412d921e20ec25c81fd025a0fec2db85bb06021264691c0bf13ed20fe26384c51bb60d643888241107e1224053809f1a3e0eec1d883b3121a064c04286c905f1347e41f8489014e027c245848107ea0fdc18f81f905e20be41cf808512192f964ac874b12ba25644a68241107e1314053809f098e1c4439686c90a9e2f942db85911292376c68f8b6905e20be401c890c97cb0d44244848b090207f40fc886f19d60e7a285cbe5129a39b40888959115a142c4648d3103fa21bc2408489091607e41cf811b06f2091c6914d318152122c1fb83bb0e220d4c1d88a1b0591348e32589330c822554519841f1289142e4a6862f121e20ec25c84c70992142c471864712a209441b3836f0da21b543e185f70ce619ac255802d12ba28fc3f1858d0e7a1ff660d81e186460782285c9b304a22f92088cd23119204444568d6917c904467368d2311920b2c28581110ffa34c41b7810d128934c612a8be4950f155c4a247fd8ea2257456084a30e0235bc47186c90b5a18bc120890f107e20ec2628489014e027c24584c7090234c41b4836f0daa0d1c1a48a3f048e001c40487b70ffa11f42ad8535073e390c39c86a3050a0bc417c864b0c3602144998441121a376c4a447fd8ffa1c0448784b9150d34c63a8895d1582128c2a782cb121e20ec25c84890916130c2638481128a042c07d81050aae0e7c43782150b96149c4a48e690fc619dc51f8d310ecd2a1e3f1864f1cd21cec39c83c50b35) (ReplayFast.packedGroup 6 0x3a2c294895f12ca250c42089150b223cac44881f91ae20ff41fb85bb0932335c555c3c3017e33b455589f69e570b7453e89fd1e1a3a441468ad29d170e447458f2b0a593cbe55983689e5b126462a8845112633b43c58d710e721a743f44f2b912207e4794c3f71e470eec4644e8b9d3211341c88e8b0a593c36035821102e53a2e37d8a391d223c32568cdcf13050e461c88ad10a523c8c79285911d163c9e0938aba9e4b373c4b84f239d56358c790cdcf11a93a2e745807105ba3c6c6db8f1f82e63c761028e509e370b7478cc28d144e0f8c78c4e8b9b9e215a6dbcdcf1d291a8608c8dc887270d7474543918722049c5688529072612e4772439395a20e44029813f028614a4093816b1dc20e4c36d86e102ce36dc2c88f170d42288a6dbcdb7157602ac78bc3b30762062c16182c5184a3a9440a4ee7897225ba770cee10b22379c35080aa9dc336dc6f380aa9b6f2aec350c0710c962a1c54b8a73056200ec40a43919b6e2b4403885291d320dec0ab83911dca3c4c2c884e30d420f143e081e703fe07e40b98881103622340788c1b06d21e5c1a481370a1d1f0677285910f82369c44047c189c616446b1881b111a143c2db8ee70a9e3b8a350c4e30b221f040f781ff03f2221c40d888d0a1e1cf439f86a11dc11f0627185910b6e16ec2b087c11dbb02fc1fd43919b6e2b440388edd07760e5c36d8a7d19a6347c108817302320e4276ecdb70db62b4429484511d323b74469892512a625bc2c88eb30a9e3b8c7788ab3116e272c4be4edd95a201c476e81730232044c0788db70a520b7453e83911e2e164478d881487231b6c370805507220a3424783b1076633440d38ee29e2f3c5c4188f1b80263c6656980aa9e2f2acc1b582471e1f192c1564edd9b6e2b44294815703ce08441028e8d86f60b7405580110012004c023883d102a20c42c884e30b6e153c771850f1dba1fe26dbcad11d320d646db4d1f97aa347c1cb4db78a52113c03881571b820e6c1ce828d062e3a347728f131e1e05cc07883e30156286420c864b1b6d3c3e1cd83bb0b22138c1bd81e713be16dc05685610f831644440888710362234287873d0e7e0fec24c8edd0e0e1c2435087c09d1b37047468173022604643888c5695a30d6474c8f0f15a203c429681470df60e6c1dd844d18d214042b0888106d23c561fb85b1156531a627086cf18d12b461ac8ad082531cec6d6869d02512b4629681470df60e6c1ce828d07763a642268e8b1e1e3b5c0328ad102e53c4e4698d6311313c3e2968147089a3c3c788c11302320d6437d8dc107360e741468415091a14941f185aa9e1f14b42268f0d86b23722785c00900ca05cc0f38211040a02ac1488e69072d37260a386fb1b820e6c1ce8e8d1d160a3418b817300ca01ac20a8dc901553c2613c826500353c1e2d883f69d930d441b9837102ce2bb411c8ec89e0b1a2c781ca1d05f1080605e82009e03224477fcd8312cd3bf6205840d123216442864efb8f921e5475e4ef999da1b6277bcdd90b6e16d439e873f03de13343508cec9deb1e6409b4ef3840a06ca778c6870e593a1e2bc8e869ddf02d43d04eed91323bae220888a9dd3012c02785129dcf358c44c8edd10fd3b9646688931ac6257a771c6db1d4d0b1e38883b30762062c1638d4700313b86676878718a21e646814edd99ae3af43cc87970ffa3b7276fc32307f93b7666b873f07ee1a840ff87869db70f841cb8311076137b60288dec97c300440c48be101553b661d0823f07613b5e40888311ac6207276ac5790369237618d88dc9da7045408e88429da325c425c89669d9f0fdc0fc8eab11213b3608a811d1d9726dc4084ec986a237043888a8d1d8f045408e8c56976b15845da48fb91fe164414a86f91d861b3c47d850e9d37112c74d4ec5823220c2761c591052a1be453d873907761a6c1cc86eb11b93a6637c829506b2238c6e08e9896170a5437c80710c86294c1578247063e0d9c1fa8343161507de0fb8dd69d8307a40fa876e9a9f0d246a74ebf8aa6158c32789e899af0f1466b4ebd9a0604dc06d83689d7716446794c01897a300275cc69709013ade2058dcd12313ad6025804f17462112759c59114f6373458f85b50e0e1c242228497198d3ac61a481369d5f1c1c3f14ead9ac63aae6e7889a8917122c1b34ea9810a2072753c68f0e590a5e37c82969d4b15fc04381ba975b107c5d68b0c9d47108427f4ea183de16da74fca610d0e10e40218b269d3b373c4f9889a9d370a5437c86410c521bac1ce8e999b9605b4708439f92da0e7c44b4e979c8627a439c4e8d82d63a3274ac1130232229a749c11302322052748c11302322072747c1bb008a15fc21b4e8d8422277a745c4f3029a03bc0ee8dda9d1300d402184729bd306240774d278dd60a546f48d269ccf003c00c8e669d0f15fc0074e858232018410881749d070a546848cdb18e20e72740c0f10a0139fe0a18a548e2b1c542d287489cfb1c5c66944ad895a160273dc295072d39e6035817a9ceb087410580aa9cdf05040bc4e6d83f21d24734c3bb07ed31be032811918dd399e00b88689ccb05dc0be814500d602aa728c2110155387600780170032202a0a8c00f02a11d1e37386e507361d1c28f4e11950e265a359c6b311b9273610889cc8b8f02ac51585c69c0737045158a2894c7)))) (q (q (q (ReplayFast.packedGroup 6 0x27b476e8179089a019c63840c786b205e40bb8edb018e02aa77bc95915aa018440a4edd8df6051c0bc8177018e277a555c4a11925262e0fc859107fa335c1fb85bb0932262c5554ec98e0216445cd85630aa636b46e38cd70d3a27dc0ff83fd1d3302fc2dd4c5f9b9e241a606cedd0b752ea62c68c5e87271bb46388b1a82cf35fc4ae40b181623a64484839312e625ec0b388d712d2138c5d480f10236303444e4ba98162059c46b8351175204fc704cda306e92ea6058816711ae3a644c28909072625ec1a8852d12d201c4228897312b624b40b981e7153e22742b08ba90dbe0dd4123826704de368c45d898101de05fc0e98227015a067c56385bd131612743358c18975302c44bd8e9912120e4c0b388d706a214b44b48071153e22742b0844f13be033476489870c962ea42394a4f900e1a920b3c0b102ce25a23eac4eb01aa14420b3c0b1121225ec74c8393089e216c6b1852d113a1f540b3811902263c6c40047d580e224241cf81430faa0e545274a7584b628741534a4f90b622b63258a87055d1f564848071073e04fc3ea880115ea0eec1fa831f14e91f5642d864b028601c454382af05620e3c1c68e8909ba28a21cfcf0d02e6079c102839e872725ec37d81470a5228e44b4844d07260d44456889d13e616246ed88011b4634ba1c9c97b028e235c6b1889d1e221bec0a38a3910b60e4c786880100ca348c0b980a503ce0e7e7348d1e87230e7c4b1416d85220a9a058c39101620d440b6813f02ce1e741ba416d81620e4474c816d00e21f5408a811d0f3a006c1468f0e8fab2a34058479d84ba09b400d416d889a14b437d8a3902da0454350c11d003505b61a883931c12006a058c3911202212448e894b1d3225dc46786a1024e051c09f814302da25ac3ea896109c62aec2cb85991dee22540858d4f06d20dbc52786d1068e00bc6d6876716ae1e74760818307fa02c40cc4ef79a0a212c317863112ea298c6ab801a9a0b0d640ca8901109621244a5837b02ae341400d828d14ca22cc75f83bb15ea1b6c77b8f19950e0a9a77bc23b07613afe1fb83f501760c843d04d05832a212c424891d003a34141e187370e6a355c4ba85cf0db218641a38349152d355e5438daa9a0b21244a583f707ea0c7c05d8dab0f4225d42e78d568fab25ac467884b127218d422085110dae1b4c30d827d150e273c15346a1909224744a5897706f61a844b58d0501e214b42288a4f12c2138c2808c511d16369c44a8d4f0ab20da41b786d10daa0d1c0178dad0ece1dc430987e30faa1ec434e842d050a18c430c4da78232369a745c2dd10963c62682c96b1096212448e894b0a5a01c44b0817309c6079c16e8bff112a042c5b083f707fa293c1b4836f18a215641dd831f005e1b5451f8247072e0ac43f1827d0c5e1a7430c4bff9e1a2ffa634c3bb0e6e34141cb4a978c261ec414246a1909621244a589770df614a451c8961089a24e431a8a9701e20d6416e88c907c602ac1dd80ad18d214042818c5108421a8444a8d4f0ab20fdc1fa83690baa07a46ab834716ad1a863508da78226006a54bc6fb14720e4c00d806502e6079c794439187220d4454b8da7027e059c1ba8dfb84ba09b44214da7952e0e446fd88ff0a5a23f42718da701e2046c60688849b4f23f4038859102e6079c54f8da7110937ee74c83510df614a41cd88fd089a23dc1dd88ad110a1584634850109fe03c420f89b912052a5e1c88a97024e051c09f81671baf0d446e184b906ea372612e826d1039370e1ba8d9184ba09b440a4a9787222a5c6c88591151a286c08a811d1029364654f8a8d1436045408e881113e6207254bc3511d321bec2948a391b820e6c22688ad152e16242928ddb1b861054697c11d06e92a5e1dd8a9712ca24d444889151082250c77b85671d92259a54bca970e7a1c047648982952f3b2439f84c116f624a442a893f1136158477b48ad86a2046c6e443919d320e4445f882d152e16242c888ff0df6051c2948a3911fa11342928ddb0dda138420a86a111592a5e1c88a97024e051c47e8abb11fd2a5e1c888bf1a5e221454b8d9111f92f9628686cf0da61cf45f2861a9b232ed447f4a97952e23f2697c39111fa0e4445f8a970a5a01c44e683bb144e0e5c148882d1a46210c0898f1e939b01c4416873f16f61a6c48382dd0c96348c53e8a870156273413d84dd0d0e1b2a54bcf23152d348e03281191e3d2ffe10280aa952f3a64294844d0df631a454b88ad910a15844564a978df60d646e082dd11920f8c0558a391e1a1a846c847c583ee06543e288d3118a34bc46647c59dfa1f144c187011736371c5608e431d7d1f1677e87c50a1e144c36b86cf09d612f42208739127e1a74690836706d21e446fd47c5928e25c442289370e022e6c6e38dad19ae158c2a9869d13ee07fc6eb439187223a2c0938053028e04fc0a1816b02da14b44af85910a1e1b3c39e83590776192c54382b1055e29cc1ca881d145200ec54b44e9923221142458247054e09f41468619102a175c5ff41f789d2234c428892512a624f44b7889903f2353c1fe850f19ae0fdc0fb86d70786306c04b836906ce1f140838db1064913a677e8f2b1dd2143c28986cf09d212f4776873d0e7236b40fc83c50d3a0ff42dd84991a453cae49b889303f207dc66b83f707863cb2745c3911d32) (ReplayFast.packedGroup 6 0xe4444989a9161d0e461a8811b1e7a370a14bcf3912d901b6058806d119e1e9442581f7052e25ac14a86f912020e4444a8b0b1272112c66d89751a9225821c8c84b11c6050c7084297852a1be4425806500d60a5c09f8143003602ac1c88af4852f1be414b839d06ba006a3d2c06d119e1e9444a89771202212448e894b06f625846a7810b16c20da41b7856b0ab21b4436a86d7068e36b4281802f16d61dc40038a3f0f521fa43db8ec10d3a0a141fe83f70c32306c318832304b11e96058816900da25ac4bb88cf1096258427187c10b321e944a38d5712e9251e318807111c6050c79e8d048f4b02c40368901119e25843e0859909c606541bd8157127218d42208511024e31a4471805908ce0fdc75e80bd0f2e1e92471c84b02f205ec6d38211040a289c1f080aa8f833cd455d8939024e01c40bc8e8b1b4d01b603687c10f8b241c6e788fc82d31bec0b447c180da02c43e286f91e7e07dc4c588e3024e1f02471c2950df239ec14b839d1b2e0d7440e88dd9b9e229a3e2c06d11ba01b447180b102ae251c028806b00e21f1409382dd015608141f18177144e27324a3c06d11c6262c4a381270b222b4477e8abb1da23ba44a18ec88f8b262c2c887c51dce3cd45f2494780da33ec0588a7d0026251a67dc06d11c602c44c5859115a23bf479a8ee917ca01c467d81271da2144c25e8ec899f728e453e4be5927e373c49a4a7d82f227366db8e9093173c944af48e381621bec0b488dd91ba22046c188d491bb3ab4780406d816201b441688dd03ee23ea46ec8bf0162241446e88ff11c622145da88fc91c7164447e8f270b223cd447b807102f608441028d1f0776273246ec90501621bec63889ed02d2113437d81470162238c13e89ed087e3cac456cf4712051f062c8850f0d9e3b0a274c2950df218f45c28a528723178c46e406d80da1be479f82950df20d642598dcb00d638420fbc2950df2051c4f68afd1cf628e46cb841282d331c40898f40818f192c157406d8722031c03686fb1dca3c4c2c8863101523bf477484bd03ee01b437d80c702d201c4772859101620dec0ab87c119f62aea1cac88b1dda18d40544391818e01b437d844f01620dec0ab8ee51e260e440b480710c9211d453184331dae04fc0bd81e70f82210448a894303ef262c44841699dca164478981f700962f9477e81f918aa262a063c06d09d21bec0638071016205a44b28ee7024e214c4a34169818e01c436d86e11ca22a8c02983951159031e37d86db016205a44b2896f127a107c7738a19024e29f407880c7166f01440bc4169966e1644612812702d2394259bc6fb1e861b6c38e80b1126e257c0b4841f1e7a394459b805305da3a4c6f544e980da1bec22780b11d1a01c479e8f17016201c479e86fb0db61b7476d84e89e2f25f4324847514c610cc4094edb8b2202c40388f3d0dba394409380531576258c3248687171a298c5184601971a10e43004e8d80da1bec36d8e8d12ca25f44b7893d0b223c442a78ef09d1b3a340b4c06b00a21bec36d86e1154602ac16e83e1024e04fc0b281691e2e16446124e8d8df61b6c36e80b11e7a13a42c88c25024e3946058817b0422079c37d86db0dc2055c5518edb1d1a27f2612cabb0a26110449a49478db61b84551817b1db63942274c96d1de215e42bf8c250d02191c5c68a63102901b6058894709d201c40368f491e993cb63258f2c9e9b3b942c88f130c6202a47748efd097a262c4488abb06b2049c0bd839b1e97079c7344f4980da051c05888e304fa251c4f6843f1e263d1e2e78ce38c62186a036c4e900e2251c79f80b11e7a3d0422780710bd20d646f38711154602ac03681190c9610f2274cf3f016211344f684e9128e02c422689ed1e7e338a59bc96f166e22c2671cce31e87234c46288cd1e5318c4770c4410b2202a2671c3591bce1c4455180ab00d6084479e817d02f603c408c81271e52315c57a83bb1dc216446714ee1926e25bc4af88b10c6a107c1288a14928f3cfc0588ee1128e3d0c2278f4512fa253c4268921112e262c4b64f4580e21924531847708ea10cc5188cc1027e05ec06689de9e8702c46388f2b1e63225c4688d6312c53cae79f864900e2051c0bd83590e2223244ef80cb019a36ac1588479024a17f407486ee928f3cfc058844d13da13a627483590b2207dc093839b077637344db8eec89d3233449b896f128e211448c88930c6a2cbc0fc8d4f063e0fdc795835907761cdc514839b015a01ac09f84e918353b8679f80b11e6201c479e8d571e820d646f38711154602ac108817b12c6049c7704f41828e31c44f68a390232104a6abc0711e7a19245318a31023235746ab4f3f80a601544714f3d827e044c0bc4f31816211344f68f311e7725b44be8f3992763cde2c88f358c6a11040544f3384d6191c5358d450b0a019421c4f318162191c1ac8de70e22370455180ab150e01ac1088a73056205ec138813f18ad2f964488eed1d7502a60548be49e5b137423b49ed828e27b2794c3590e220bb46e08c569e470d4437c81471dba27b414b8f1f822a152e08e841289ef152c27b4ad195a22592789cf1312c93c6e2818501083e153c77888d09e23138c0d78b1e9def02b44ac4df59bea0eca6f5c3591dba256477b8dea9de7061c7794f0f81e2046c44288fd0ac22cb2638c6fb028e)) (q (ReplayFast.packedGroup 6 0x15742d88ced0e79395e5a2810d1cae246e51f824906cd0b960d981b501160b9448d858097232e444914de9876237a41db480f8b220f0465e86d10d9e1c1c3848381131e143439f85bb060e1854267c6a313d2203c267878a9ca31c041e08b9b1e0e32f2707c4330c1537d627184e702712f4607d8bd09bd70d1436c8699050633b26f4c1db032530be08e8c2e9b2b247c75d8d950e7d0fbe388811306c2062466983b705820af41f781b3036a022c2bc80169bbf0d840c48e07002d310e3888c430af215fc04282771596003a6ebc11b1ca5294e2a7855f14a5370e2ca8db719870bf41808cc3070136de05f89a094db09845364d4987822cfc39f84c11a9119e62e786310b1a28cc20f842519921cec094869d0cf2369e0ff8d5786460fea664c7070e6233225ccc6e1173135261e0873d15661cfc37f86cf0e0e1c241c08ef1060e153c2da85b709fe125c5f287e89a0b1b4436a834b069a1f0c39d85f70c9e35925ccc3430dda2e641c14b8988922fec0938b8899f709cc1bb4cdb967e37642c98783070632fc36b8ea298e3099413c881297131bdc1c3838304fa1b44559873b0b121a6c5c4480597f629240ee86ed1be9142e08c850a8cf32b1c5198425100a19e214bc113052d31a61a987111d8e0dca5fbc0f11ca52f960f78e7697870d4c13a837096c32e9439d4b3f809601341c34ad184e6207253eca3311c5294e4838a118e223bc2100c5b7040216d214bc36102820a5a4f8c361052d0fbe0eb83ee93db1dac3c9810e8b27376464f87830ede164c3cb8001027127360c58ed4932702f43d0498986a627c247dc0bb1d31238e20f85fb175a17dc25185510d9a17442e989930fc61cec18387b3050d1e962838eb71d7629ec25e84450e0e1c2475987d70aba1f22350c0851d1d16be65e8ab30e7e1c1c63f84c1178512b604281bb036601142a284ac8b2732043098cbf09ce0e0c06a85008a9722d420f88a88a3f1b643998618873f062466986e501dd0e5630a873e8723373c477429789e637a20fbc2511a9902c61a383490f1901b603680b112d105a66058980816301b4484897b10b602c40b488d706a20e5444e81f90ac207dc03580711312250414b85b70b120e444b984e3088214045d180f117ed07de03680b102d2235c4d48da303ee190452941f780da05a446b80b1135225ec1ca889d0ac20e7c4b984e31d0201b40b488d7016207da1cfc6fb0a950e5654f88d6852f0e544c241f786a226a4704416980da25ec42d895b125a216405881690df20a540fb8973052e01c44a0844b19b6260431b841f16222c7c07d810d0aba154464a85f70c82091c6ef429780da02c442d816903ee25cc484897b1ac6227479e84e913020a5c0788b111616250214bc0b100da216c567416980da25ec6b1889d10b6256c42c80b106f6055c4c2816912e6138c14b805900e2250431a84410a1a2e8c2338593024e16bc268850101e2340c0bb879917fe0bec3c3429780da02c4484897b1ac622740b4897309c6261479e82970a9e157c4c38711073e03c408c880114ca22ec7788cdf13010e7e42d839f02fa357409381e70422144405584410522250432582af063e0ff214bc4e3163e1404078841902f205f409381e70a2216f421f8453052d0e4637d81471dba147c0788e38852f132c238894080db0a5c480806d01620e4479188fa87230a5c48080b1120a0e4403888f7089a3cdc47f86fb13d90e4614b890100da0d4405889a907221bec70588ff108609747878374872302c403689a9052e2414480882d0a96113c47f85911e6a1a8447b429780da0d4414b805100d60e441cac6f9052a12ca1c8c29700da0d441c88a110df601c40328059139a1e9479d835111c60e5450d8812872b164479a839491c7257c49b8d9111c60dd24e6c6dd00e20d443e04391852e01ac036835101620e4408a813f13be05da1c8c0b1052e01c422689ed00b201b44a383910f4b25dc4b0893912d625d43188441083e11921c8c07100d6019402889cd0b220e444b28f3512690e461a8839110260a3425943918b223cd43f983910f4a28e24e6c06506a2205451c81651b85251e1a88b2a852f01b41a882970df20a5479f8dcb1c21238e078811b161e224a14bc0b100da0d4414b88e30df6113c705864b087b26a423a843d13f6298c21980550821238e14b80b100da26a479f854b089e1a867a283510c96251c21e826d0561152e0a38c7113da28e42a54297816201b44d483510d420a5c3ce83708723046c4f9888a852f1bec36e8351072216443e0829712fa2594471893c852f0a5c3188ee1072b16441a8893513e633ac1ca47c184de191c1ba811d095d0e4637d89a906a236441c8837512da04743238e0c8d431134058806d135227b43e0897712c224e44b584411746049c0bc8a390d411f06058844d13da3cfc3e0806c872325bc31885cf07211f064d483510f82251c1588a7304da09bc6c8881310163ca43f949a9822a04fc0bc4947950e0cfc0a189df1abd1f0632387c112fa25bc4b2893d0b22238e20f8abb1432049c70747c18c8e18bc14b85cf072216443e088e3111627cc49a48e3928e04544d481431ba62a1c47149a995da09f459f49479aba05e4543813f1ba6238e13e82a7048e302c6e447c182363cf40bc87a5824e375a1c8c35112be24dc20f85f7048e) (ReplayFast.packedGroup 6 0x286c509883f10851a565b08b7907820dac34a852d08a21e944668c6704ce297c4e6469596c233345bc83c1157e2cfc5b082cb06d61a5444081f90ac227cc1fd8dc30b791a56294836b118a23045bc83c1157e2d84036839511a2107c53e82470d2a019408c86a102d61eb234ac71d15aa0fbc41843958d2a09ac1ca85790afe2ab45e74b6196f20dac5b0852d08a20f043d288cd18ce26dc4494c67823629dc6c883788f4b0f042c887a51d761cfc559861507012d865bc836b0a5216ce1e085b316c21a4c50d8a0104da0d4c1b981151d95310e1a18e0b0dae286c1b980f1022a14042b0881096c3141c1e0815716c2375c55f8b3f1182227c46288d1083e29f41258253178e139c06a850296c30f040ab8383068633ac1e0838707061b4439d8307156616542c6834b0daa2afc59f88c1113e23144688b610c6e336c20f85f3157a15741698d1c96c3231446886371a0916ce1e085b30d2609bc50d89cd9d9a0de2349c9b7110116ce2838157032a16cc23789cd0a9e3bc41ca86e70e1e0dc434949cd87822afc59f8c81193e27343c483810dae0d2c1a684ff0a0200b45e349cd83fe37641fd832311511e2655f87890a021b3c6fa873b0f320c1c3c34789957e035409c87950f321e243c3810f060e00b45b045b387822afc283838707060d0c36886d706962acc39d8595060e055c3888ef10a9e320466d8501118a03c41b9446f84de09c412f829710610dae5bc871d00da0dac2d988fd108224544a183c1199e1a644db812704fa224456a83ef1d2220740328269010a310c0228acb0f5a14a42378431101e24440f389cc8f5b09a40328085008a00243d686a08b670dac5bc871d00da055c2d988f91056319c29688ff00e216445da8ebb157622145478135078e08042a78ad507de210c1348119010a142c0228acb031610c45e54c67905623cc47c82cb068a1c7403681570a0e14a447b8367048e2efc481841f162a093412a888517fe001c5e387b712460e141e3828715aa0fbc58e88430cce021450782f897ff03ec6514bc78ee21dac3098799027202540478c9f18ce1c1c6034bbf8d2a2b24442810b141210645e34ac98d2a09ac1ca85790afe2f2c556c5dd14b916ce2d9852d00e211445bc83c1068a2b9c1b5806d1d6e1a6455f827d098e2b244d68b5b155a11be1b1871d1dca11bc56a8e9295931a6413e83c1157e3adc228834515ce03c4086846f155b203c3d2898f03fe2b22237c07106c61c747728ad507de20541348085008a11bc15644c78c92131a3d6cbff086e0c9c59845b38a52141c5bc836b0e3a01b40ab8d63199e1a64093827d0a2a26cc5ad85b311162ab456a83ef02321fca2d9c2470d32333c1e082cb06c6055c2d987ad01a603ec27385030832107c7988ad518de202a2d9c40b08122484640863707ee16cc2304b5b86c61c7400e82551e622b541f7880a8f5b08ac1e08abf167e1eac00386370f5a096255fc4c1097e1cfa556c71d11162b541f78e550fe6019413486a1155a2ffa3d5c3c1167e1e3404a808f0b2a07bc64f8cbd07f61c1c19287c7180d1e3609c87950f321e5c30987db04fe0a04223876f157e2d6a28ac699199e0b2c1a285e9136608ac1b48cd9021a03ec09c82590f561e621cac64719f10dae5bc834502ae0dac47e8841122a22bc1e08369199e26dc4d980d50492093c3c6436b96f20d140ab83950a2a23e4479882b177e14b447f84510b222ed475d8abb026a04cc6ca890304a20dac0868a8f078e08042ae855109fa325451985f9088a19ac6634a8f8b22247c39f8d890c2a2a3a6cac591157604d45da8ebb105623e43248d89078e294c1004d898b22247c39f8d950c2a24125dfc82b11e623e429488f7016a240c1288637083e26b439585f7175a043407d86730aa2325205acd890e220f1c1e4882b11e623e41a288ab1ac60da41b38385110a043407d82470492294c00387671de21edc3b785790afe0a1c2688bcb0c6a16f42ee8d5b016a2efa6c4c8f311f20d1449188ab120609445f5c41f14f922ae283882b11e6055c1b48367021a03ec124876b0f3204e45298c9e8a2b145429680710c96131a28ac50702ae14542c9c3c1068a0fdc1b481ef021a03ec59f8ccf136604e412482510f2a248430945158c8e0f044d982470d320fd413e8d88898f0f0434c83f5136609f418f8bea872b2de40ab88a307821a641ca85291152228c1e08699072a141c13e8d6310fe22ac40f88a50e22333c35388b50a9629f412684c70b2622dc278857915b61cb428a86410d6e189a353c8a91146358c43f88ab103e22943888699199e352477885950a9e15fc5e88dd902721e643c382831d3e22da1cac52d116211442c88ebb072a1e922c9c50704fa22ac40f88a3098e22dc37b8d470c821a9c5c744c785062c74263859294fb18dc53e4d7784d2096c4444b8d84d6290a5bcc06d11ca2de47144ad7822a13cc0a0817900e22b5a5bcc06d10521c746b18b8d1106228456a83ef111209a408c8085159635dc0dd8b79040a39dc0554e8182d62ffc73bc3271c6938a645e835314360dcc705811511112e3646c88e111b6209c6b1888319ae1c4472b83bb0786334c5c68e2904a20d9c1b78347069204340f0c61303c21e0a5c6cef11aee1774340864714ba2e3412f88889caf335c1fa83f706420c8c3b787831cae))) (q (q (ReplayFast.packedGroup 6 0x286c5098e0b00350806000890112c201b447483c11092252c0ab834512461a641fa83f706d20bf405d81bf02161e820cfc30719d904ce13688a6812b004456b40798b7a356405f848b0f0e1e043cf877b030606740cf8107093a0b4403c400180da000404a88e511fa39444b34095800201b462f81330722098c1c8809507823adc1418f24812b141c1c883c102ae2cfc55f82b705960254790826708de0de403880f10a162d342af86d70b2502561e08ecf1b9e333c42b8201024e019408c808504d23a1404a84ac856f0adc1f78f2100e2373c285c89b02360de40bc825d04da0504453413382660e441318bd30f590dae1e083f68267317c1c8813306d614a41f7446f9e42099c1bc80f1022a046c08e88111136222c253855f161a225a1f7ceab1e42046c1bc8f2104de091c1e08dcf157e24a449f8beb12fd04ce75582b706d608040048065023202141348e8102650dae29684510f4a262a099ceab056e04cc10042b78782373c494885512ae395c45c4201852e0bb446e413384d212b205ac18b0af2142a000c001139a2de41b5800111fa02d42c883c112862454420806d1196248c407813503fe1a646e6873f0c2a16ba05ac9cd12be0f044a188410e3a055c4658345199e26dc0938891052e02d4457851501aa0da205acad5103a3a44004806504d202147428175012b079c10283fb01560c7c71a400180021eb40008b79068a20ac47988f902ae02541dd83c9078e02d42c884e3176a2aec75d813304020fbc2ae855114a6228c48186a704a232544d686d909fa1c1c51985f70fc618dc5f940b580022de41b58095078e0f241dd8345105623cc47c8157016a228c1f7856102162f444d68a09184e1404123802f0d9e1b4c5df8903049a10942f88bc70ee21d9c30983850fd21ef43d882b7050e10de34e865a87df1c445a1888519a62b2442183ef0a9e3a9a1f7c26900ca221408c8085008a10645658711105623e40ab820109fe162427083ef08622f2c0c585790a990fbe1348065023202140228d45086d02d66b188ff012a1c441a2882b11e623e40ab8885016a240c3538251135a0fbc07d84fd0a9e15742a88c9516e617e21f7c25111fe0f1c1e48345105623e410085890e6e1cd42378131070a23dc09383ee816b0d1477880b50af215fc1b388f71796091c32485dd0d02180a237cbd111fe0d1441588f30d4e094409888f708de1dc430987dd0f62110c1ca828688df0a0411989050db21bdc22484e10a350fbe28e8bfb087e24141cac631167104c631b8bac812b20ac47988f902ae247c49180950b222ed475d8a7b026a1cfc5478d890c2a1c1c18388f70c5e2414100863d180e240c3dc88e304560a1a04ac923123e20ac47988f902ae025409883950ac2042c5e889ad141200bc5e3439591460d1441588f311f2221456489030d4e131c5e34131868a34ea04ac8ff12460d1445589cb120500065bc800100da0d8c0ab8131012a158413fca131436375c408826d140102561e08b3f012a270c3c689b70f1104c61a18ceb1885001600280958506102458f4005868a0da4086827e80032de41e0836b0e3a01b40ab83ef11820a0c4668131059611bc2a785611dc622041ca88d11e2a233446388c110460f041c08383024e16cc603879b0f5e025409c8df5000a000406a82570a06107c46286930b1219e45ad46938e7e0c1c3d54095812a16543d545b38e0e174465e8aa90db111be16588c71182208c1e089c308de23442c986d1069a1cec34981f91009164e1e0878d13860e043c481f907f6164c2de446f93860b2c463882307820e5444081f907f620142de873b0b26396a141c3c10b221f1c67841318782227c6d388c71182208c0ab85b308de157453e88d116c20e041c18b8901aa139c098850308320a0c469864315010a0e2e782831df12e26283889f118e208c1e0851496c3230441183c10da22acc094858916b72e244694a7d87823c1c6a4446f8a0e0f0444f8da7136e2304411815713861e241a6869308de23423c4c3810f120e0a349c6d70696140427f842913d911be2d9850707821a4c44f88c71046055c3248515070611bc36b8ce509fd270e2ca8ea0900b0fec2de83011b6d164e17e8db68a2b0fd466c83230642270c09c44c781f60da21f7cb7907820dac38e806d02ae2cfc6678699157e049c2638eb71cae1f1c4588ee515aa0fbc28a85931d26205413f806504d202142a78175159606e40f3818b07f6003c18f8b308f8f0f0455f8b3f0b22203c3d2898f1d761cfc0ff84410b5f0c1c2d747ab957e301c3e38be507f623ec19244c78a0e2de41e0836b00da055c26385150b2609fc2a78ee31d4e1b9437f8b9084ff0f0455f8699199e2cfc6408bd1193e04e45e3879904fe1e1c3c6c1ff07f61a5605f85bc8b2704345ad89ac898f141c5bc8ccf024e0f0455f8699167e0d141b581570d2a114403884c70b2622d44528711100a22dc31885cf05021a9c5e380fb09ce04c46288deb0db207fc6648c0c8d4f043466a469587822afc34c8ccf0d2a164c45a854b114a22a431b8bff14fa09543d546958d2a153c1e08abf167e0d143538ef11cae1bfc618469587822afc34c8ccf167e32045e88c9f1cae22a435388b50c6e2c34086878c86d70dac34a8aad9196273650d8a13103a3724173469586d61a543d6c8bf0d43) (ReplayFast.packedGroup 6 0xeec0fe8c551a6a0c8c3c0877b088e058400f82b4888f0eec0818077056b1c441a983b10e5a0acc33382da803f007c67a413b884e023c26381fd18ba3b7c0fe85b70e6e16442de8c551c9232041e183c50782306c3c187970f6604ec58b815f020634ac4ec845b180a115c22f84ff056a176430b86d7051208da213c08d098e16cc2a785510aba023c0fe8c5d07860f141e0800118aa15cc2fc80bf11f602dc2c4859102c2057c078810301ea13f409d87990fb6111c21384630d1e099c5024463914a1c44285444788c611a431a84468bf334d404745b3811e07f462e8593098d16be1a8899e8b2707f42de8593017e0ff22c9c1fd18aa0f0c1e2857393420ff22a6c3011341146e61182aa8a173a9c39688b50cce32542fc44c79376023a213cef118421b8c37286db0e1e109c3228e1b137e2e3a213c531115224dc6528bf4811b0014467808f03fa023444080ff058f15845048161004a017a046c005119e023c0fe8001011a231432583f707760f0445e83590e22334c1d883b303ba04c421388cd0a5e164475d82c70b7610fc41884cb00d211da213c54f0e2204a433e872c826320941ac871115462a1c32585b70b7a164426588cd026204a220dc3150d6904c633e8b6682531c440948d47179d04a62bc8932811b233c0fe88c71182208c20d83bb07820f0c45e8711011a153c7788128811b0d6438888c11046233c2db85bd0262164460288d1119a193477886fb011a351c4a6441b9376233a094c8d1083e18dc2fb8a150ba6174408180f51811023e000800510c221d4213808f07760f0443183511b360dc4072841a811f04a42b0808f10b904a6078881710ce21b438e878d0a0204a436b86cf09c621dc39e873b10e604c433c869b10d621e4315827d052a0e0443144278002394c430441b84ba09b4434412981e21404367873d0a0a10644e1881710ce21b42f48a6110f204a46d6841b18b2109c2de8c3703f208a4630885c811f286c630400580020014432890111fa023c6998906811f001448088fd0002142c123808f077621943888b950ac222146698a53120609444518a0f0d1e2d0c26382f88a2b0c1430c450b800a23f40008ae110c9023e0028001120223f44328105105623cc0478001172a219202fc5050b7a058405c8c5908b6134c02f87790fd9131e0428842811f0da44d88ab30b62294c0ad8161011e240a237cd391cc50b7e69c82de881b32ac44a433992b20ce44ea42df97260da42ab8c6484b31094282421b8afe1a5c39640058002001412c887112c2210448a894312ce07f472883fd1e02086c18f835919ae26ec560840d0cce0b4c12388af05e22bcc4ea82bd122627f438d8aa284b3001400082df10ea252c48e884912f204141b48bf10dae0d1c1a485570ad20dbc57d8ac1005e17c451f8b6b0fc61ea469c825885bf0b9c69981051252215416f855d16890b9e6e7887a800b00040028875129624744248961020a0da44d8836f168a1b5c4748c5115f600bc51f82e718260fdc1fe8161016e306a173c7f50a9e1c44425884912961c740ca85731de214d44ba8ab304a2306c77b88b280f31b3c3838c3c800b000417383ef19ae00142a7807910e2250c0fe89bb07fa0eec1e083c3063e23941ac840d08de224407e836902c20d1c24ec0b700463452237c7111de2258c128851b115d10361e081fd06ce0dbc68b83470692040460d8613016e23ec3ca8c3b02bd01e60008d630aba0b7c03c885c85bf07f45ac89bb16de2c641e0808f0a2901e62a780010e223bc443b807904a2142a03cc00110da26cc1b3836f10c60d1c1a480f1021a1d9c2a6840d10bd00160008cd707de0b9c642800505be21c444881fd1376353c1fe8d71078601e216fcd6317b62d12002c00107de0b9c6428cd7000a21c40fe89bb0e220ff42de83bb07820f0c18f8d59017e132c47283590766062c16f88af124e345a002c00107de0b9c6428b4517a203c4082810d093a164c42f840d000a218a206c40d0e3a2b54388835915462a542378f4b098d164e12487670a9912760008b45020a0b9c1f78c85021a1c441b38a3f0a9a127442f454d8ffa395a28dc71d15aa1c441d98cd30762062c40e891304d22cc2285c0010a9e1c4428545158dae0d1c1a48afb004a184c5b587950fa210b422d84550b763aec60e408f8dae0d1c1a48b5315f610a430987770f2a017c0478c3b1a81142e753885e898f0d643888bed0766062c75c8e6685bf0d643888aa3152a27f438e8ad517da334c1d88911103a1a5c16f89d4893b1034753446f97c206ec0428868881b1c7456a87110afe15e46ef8e6710d21a141608bd687df1034204891515f6219a173c04b10822c6440b420199b2397468e40b599b234e47318d1c80db00ac49180d504010006000806d11e225ec05a896905ce24244c3855f12b624b442c8345098e2d144d98ca9174e3364394810d0e061c1425082010f9234741de83f30d2a1e0a1c8c11d04f20de205ac001016a0b9e46b82639436284c6d182e7100102d60008969000224244bd806d11e20d1438e895b125a21643888d63113a0da466c89b3021a03ec123820107760ef466981e111762b5405a880083c309240f0420187ea0fdc48f80bb05fa1dca05ac085159602d46a28dfc800300041008263119d0ade1ab8a4c850717746ad426386a6)) (q (ReplayFast.packedGroup 6 0x10542278eb504ee15cc31a8dd71126142c1b5443d8c1a1c0420a844f12e209dc49f8635088202a213bc7730a56192c13b843c972b32ac5168b919426176613685d89713013c026861a929b21ec4a388770e02219c4368817000e1c8c23786710776278c4a64b7992e2051c43d4b738df20a541d04b6b8376021444446618df236ca0a6ca9d0df60dc41b98a1b17aa053401f8c568bcf198412185e696cf1c441a983b11b362d9c1b8837314362f5401f80e5091d2d9e2d78cd1072d13de4a88ca081db03b427b4b61801e006462b4b5b81ea0de20e4c1bf186a1b441c141c583920714559838291bb0fdc1fa80bb11b9078612781e0887b01c421e472b8c6e1caa59cc6f9167118f637c863c89670d642594a818dea380a321c6431501115e380845694fb102453e44cf8982133a223cdc1088d264e25d89928eef14ac3bb4b5786b63b625aac40f19292d4e0048d9696730024684463d8c7a3a0a259cdc109652cc61768e14963309c46f2408d80120232586c0091a4529d60098a74873f0d841cf4b078dc2350a3a3c6f50e8d2a062948a8082930d740a44aff809e300257dc06f1e592bae38883b295af1b846934523843a148a340c11b0d011c56379871495ab1bd469846538dea194a2f0c6f10bc12b2e3478e1e95931a1c7114aa986a2320a551c06b054d04c60988a008913334c5a1848911112a6607d8a8f86920da20a7c053029e02aa53ec48b0f7a0da2530ccbf0705294e0f880ff02b51eae66783f713621eac4d947358a561cd2447c34f111e0b9a4d1c7370c9e3bec55d446f8e021cec00385ad08de0fd41808b5488df2e6c2ab85690e022dec39d83f507ee1664180846f134529366aa8924940b217c46488b093ff138c1b4836f0daa0d1c1a48619050a31342814789982202143c449d99bae333443f473580e21cd24a6c359011e066c440889f042a38cc5328bed0d022532047c86110ba217c133808e88af1c1c38486cf08ad267e44d835305da2fb40cf87c7131715ec57f494d929a1ff2024c0491ddd25362bd8bce926715a43378720924f1bec575491395b6022c5e748fb80c20342471c30713d123760e187a0915707ac63a419f9136045c0cf480f8812103c2f94805876a0af44a881b68ffb0bb40dd81b5010a062441847db83121ed40da47c79afe38c463547bd805e28fa3dac5770af61ebe6ef8719002d1eae0df806c8f4b049c0a38bb912e11e6600787898af606ea0c2c64b150e1de414882a8829305240c280ee8ef3192c5438d8b01551dde2938e9a8ee714ac038853f02f2051c2274735842a046c0be4731889e14fa387c64b00e214ac15682b106162a1c4da86a7828a05ea34fc06b02f91a4e0bd82911369164e2e7844109c60dec36c869317de36b41a387990f6a0a12054c6cd0b2602a2349c4e306f602a436c8ba30b323ac2340c1131d8919e6380897d13c62264523840d116d18761378a008bf3284c50d87f28bb30974453441586a2149c37d81471dba105451c8f1e8b6707d46ab45978c1a113c49f852b00e214fa20ac3510a4e1bec0a38edd16363cfc51c811d022a10522c9c7310c2d15ce49d888b148e1034454453f8c9627fa285c897110e224c20f8b1d0882165c2cc866f157236ba206c26704810dae27187a6869f3cd431a84410e6e339a173cf350c6a110439b861c84ef00cc0208cc4830714fc273818283370d441b88131942603d6133825d04da1fe200fc32108dd001e00383f10e5e001446780f5003d04a660983f681eb001c39783f1000a233c6d0840c803f25e413b801e80f307ec3f8402984ca2a62003c72f07e20014000836b10c226ec1b5872f07e20014000886103fa231c4128dcf11aa01e412383bb07820f0c1e288bd0e220d641d983b102fe00a44408aa30336227c003815b02c2016401182e70a9e3bc4468824b18723c6c46289d9015a02ac19683110c960aaa003c36b0e5e0fc40028079048e373c46a83bb078222f400088611046231c3888359076605fc01488810336227c0ee81fd1752230407a81030252153c2ae84f91de223441258c950ece001c1a78eaf0db104a61dd83c1117a1c441ac83b1078607f446088230b6e16f42c88131119a2314602864d0251066e388835907662fb4285402983fa03fc2b0819b141200a4173450b8e2220940c589591ade2f3a263c2e90769067e0cf889a86d709dc03c42e783fa017a13bc2471401056601e843880f31cbc1f88078811b09dc78240798002001400f8f21011a0eec1e0807905960b9c6e7885711de0d440ac89711da216440938e9d07360b745a88e19007e0dca0acc3510df60e6c57a8127029a2c5c45380f11b3101e60ac8dcf117201e4133856111360de41768117033f047c453415990f6217c655826710ba023e1bc82ed18c102364dd82e680f307f462e8592803f007c047808d00f207c41a983f70776366c729837101ca1e7203cc01f011e212448e894b011a1c7423188e907820dac0fd81eb02b201e439d873d0fe20c1c34f83810dae30f203cc6d10d9e01e41c08c51033e1cfa0acc10301ea05641c183870da20d2c39d830716ad0dae1b588e888c70d4450d8c8706e5115e6278b4a888f372c78c44278df62c1a15ac0f10277286c1bc837304da099c1ab87f8803f131c04781fd011a3174213813b0aba15842a783c3078a) (q (ReplayFast.packedGroup 6 0x10d65cd85570ad2007c54c8ac11a720ff45f889f70fc61efc05782970006093c15c429792361d9a09bc81905da25342bd8bdb011610d409b8482826710bc6024095995621ea047c0950336023c2d68ab0811f02544b38701052e023c0cd85ad054202540994297812a023c0cd875712c62454420894312ce04cc14b88cb07ee34445cd819717d50a5e66688ae84c3192c14b413392ce02a65238962812b023c0cd80a9012a23ac244813304c1122604a819b195609863ab897e812b0d3c04a41c9907e17e204ac573011e12240cd80950b5a04cc1fb889b10aa24a44ab87ab11aa072475f840d117104ce2d68701167e2afc5bd873b04c20fd204ac0950c5e18c431b83f71956260c49f852b00e214fc7098449083225c458f81971431025604a8abf167e0fd41fb81f503d2330c4d04095995624a455f8b3f0b661eac1fa83f711aa0c840f48787012e1e0c3ff880d0266025439d41338d9a33b421286730be5025649485ad0e7a162404a86a308fa174455e859b0852138c65f86d8812b0c7c42b8325127e165c295864b00e21c3c04a8a73026515ce04780a903361d5c47788db104e2384237448983361d5c24440a9869e02a2192cb1d05a6302a054c0a912fe253c490884d011e11ba130c30111b902a633c8573011e066c2d68773064a226c1fa831f015218c431b8983161624fa054c21510ae0d8c05483e107c602ac26f806b176e01fc03d88b904f6192c13040a986b223243988d5512e202a449f43258e02291c150c73b07ea0fdc18080bb186a0c9415082028ee7023c3b988d5118e208c460846e8ee719e42b9837b033609dc1d688571136260c08d87728cf315cc0cd8679195625fa33cc3590cf2042c6a98cab127e215c29587310c962dfa33cc593195623522c9c35906f609dc6558857130619043bb8b7f1aa915ce0478489902e219c436846f10f510ee008800910d110c65ea8a9f1ca6366c5098a1b023a245c5b381430325023e047834f8eae066a047c19b011e153c1a78b9b12cd0d3e0cd808f0a9e0f0471b819b011e153c1a78b9b12fd0d3e1a7819b07760d64398834f0336023c2a783bb173624fc20f8b1f119225c21d6c6790ae50d3e0cd808f179221ea0cdc72f07e200040038870811f0f041dd808f033621dc5df88ea8337023c0cd83c107760d3c5df88e4869f0f041dd834f11de291c4508cab1106085417684890e321c6c608808b17b606ec218811311110d3e1dd8bbe852f01c452c419b90e221ec1e088630776291c42f8cab10ba2534176808b17b610c44348011026f0624402408f878a0f041dd808f10ee24ec4bf896311d632ac44b819b11a20a5c09b88b4852f08541ac8bed1c6638740458bdb0376046421d413795322e6c2ab8ac111d60d644a7892110ee0eec5f8879b026e23246aa896d069e25f20cdc8eb10ee0d8c13b867912f9023e04783c107762b440cd886311be239445e88e1104e23bc4508637083e299c3808b9b17fe32d44418569042a12244ff87190e36239c60882971aee35120cdc3bb075a21c449a819b06b223246aa895f12ca173c22085931e690eb60478ad1075a0eec0cd8359126624fc46a88c91aaa25c4054c0a9130524ce1dd819b07860f141e087011af22b045cd89e3186624cc2ab8b3515322dac28384e31d6a268c4ff890b0f921f5c3ca8445026e14424ffc4e3083e2c440868b550db20d942fb49a38a0e3ad42718a991866173c56786d912160d1c3f489a30ee204344ff4b6b8e0230cc1ac85ad16d6293461987c918823a5a5b5c19b0b9e2e245b588c9126d2dae2e78c0b1bfe093446188c912312cd644f8881042a0bb434087fc875b023c56883bb102e219c436887b10be21843808a670e4632d442e86670cde19a44a68d0b01162f6c056843b0012010c0208959075a2cd2568c3c107763084130863711be066e1ac819a84c3291c49f88d5083e07da0cdc6310c6e355449e408f87823034047886311ca23bc4508cab1106085408d8b8305da2daa047cc0d011e21c44578a13145a0984568408f86c6066c43d8cab011d30361e08c21181a291c4774c0d87820eec1a88c0d148e35544c14c21948e259a60ec351013d30361b18276968316445a04c09878a0f0c4d04c079b3e29dc50d881c8cbb19741db4c058d12182a600cac11736128c29a8c9a97f734f468b4bf58aa62fc21d6c3ad03712fce5608b9b1a72128c2b84bf18cea19b43f44acb8aae139428047c79c661f1c5658af297d7093412a825106d22b046bc855b0692230a5edc4d50d2231b252bc0710c96295a5ebc20d1abd2dfe1f183e1150e26d4055806b16fe05ea5e3c04308212efe1ac87318a5601c44648d550e61019e32280670866384a5d4c249135507960a181e4972b0eec2208ba306d6049c39b8d0f072d1dae3b58ef4959f11041b585938e6e185a054c4410152164a4a6c35917da38cc73347a58dda0dca33cc6790df23cfc3b9c6f90eee0a54567806b096519e637c811b022a04744088641052a09746c384b28ae70d4444c811b137219e2285c11d04f20dd220ac5271db909de1a88007129a2e5413b889b082a046c10a873512e224fc22086350f4a05cc02c8465083e26e44bf443d8c6a18c449d4277929a001c21e8b9506a209dc6eb8ac10cce191c1378e0b00520dd408a881084ef001c3068dad1866) (ReplayFast.packedGroup 6 0x56c724847f0fc6008411987b7101a1f4c21682890d4a117441d42db88ae34e465a83bb0ad2064c0e582da88af1bfc38b872311e210d6338845685b7056c2b4855f196a03c40818d39073e0b6c3918671086a23c422bc947130110d6338875111d210564a3897485b71c7c16d439f923a1d4449642db8ec61dec03b835307620acc16d824706ed064e1e68ad903261f2a192c3bf18ba32d469c8325174e320439484a1003d0c9619180bb0abe15a46458751191908de17b823686030bfc1fe42f793c61b3c4ed42e7879a060c3e64159996a35e40ac89f6846f333450d8cb31b3e21fa119ccb5154e08dc4d54183996a1c943948ba719021c0c250876c82cf0d4c0748b290fc905662b48425174d03a645d8751116502ee20a853f000e16b407483f507ee02ec0f881eb02ce060c42a88d512520564082832108ae0e7a0c1c16701d20fdc0f581f103ce0fd405d84150a7e1c045cd8ac10e76153c2ab85690602193c63e810505ce208c460801e82cf105407483f703e2060c42a81eb03ce0fd405d80070b5a059c45c832117ee10d20b3c89b04ce0bb46a2819f02ce1f6c248867f05ed060e07483f703d607c40f383f50176105429f80070e022e6c560873b0a9e155c2b486670602193c63e8aef01e206d40c3818906a6060c52389b918f1060e18f89a118f603d40238e4504660bc2074c3c50786060c0ac8cab078a0f0c0c180e902b3105429f885511aa24a40828ae116de2ad41a3802f064a345445583fd016e2d62074c18307860f1420a853f1736155c2b480e91a7205640fd8c7d020a208c4608d0a82b32e6c2b485571582105429f83fd18ba0b4c00f8ae1118103a65608667173615a42ab854f0e02060c1e183c5082a14fc00385ad02b2079c0fd82e71892057463e88ab0f0e194432787ff0e72312c2718a190db20c9444f80e911010c963de8ae085cf03c408288810ffa227a0accac10cce060c20a853f000e0ff4192831f01e20414440889f05da39140ac883083070f041dd841506a6060c17388ef151a067c12e8b5115e90b9e1738353082a14fc1e183c507822e6c69c8a470aae15a427b81fb18fa31e407889b889ef34e41fe8c5d0646007c63c894711b50b9e1a98183082a0f0c1e283c10776001c17381e703f613dc5cd85570ad233344508c7b128e35e445a42e786a6060c20a853f07860f141dd83fd18ba0b9c4d080f1016e057c0938e5f10fe0a845ad453f98661c044ab44f791de267c45c44b196aa17da173c3fd063e0f041dd8353030610540ad812705ce0c943808c32864b0ff40b080b718ba3022173c353113623bc45c82a117da38843e34183882a07c407f8cab14a60fdc1fe8c5d02c2255c09383bb07820f141e180b711de306c3c387d30f3e060c4d08d55153a0e5c4c1897104fa28641738025064a10b20c1c56b18a2060c0ce4435957e312421a446f983622ac76f4325816e0c946c9443588ae1fc439e44158eae001a1cfc73b073e1cf2207c26706ed0a2e1458244875b1c6432e439f987e15321a7c7191c0d059e176835310ae067c63585770316059a17bc2ed18d6388445382c1010a0bda0b3c1b9036a022c03f81668543045c1cf42779baa022c3d74233857a13dc4864203801202141398f0281d30bb441283330e761ce41dd83c10b1222f41ac8bed1c662f3c2bd8bdb1a8a022c02182f510620af40c489510f6a05640db80e912250566412836103121ed43fe8dd504322574045871b0f5d04de258815880cf066c3ab8095011e066c10181371172019c1198bc311a908ce323826b0b0a106455a810b1e66226a033c33300e2019c1308a0b11de235413e8698826f080c09b819b0b5a1c0465582a08407080c42b88551252255c09b8095011e08cc47782770f562354137835306ea1f04705811518e509de101823311de0254047864700e2080c42a892912ae04dc3d583f511aa0c7c13782b08467080c42a8957026e02540cd835907ea0fdc191832104663b0413b859311a909de0858a7d156908ce1fb88551252255c2d687a111ba06fc61a8abb08ae25c40788414840704dc3808c33033616b43808cab1736155c2b483f507ee34e41918321186a080c3d087a3032720bc3e440678c8e14ac03380710a7e2f5c5318057150e28c4157813f0d2504de0cd8095078208cc09b87010776023c323872f186609dc41488a10d1609ac1998585032632ac4418d4505f2021421c4193866609ac34586470a5613640388b030d9614fc50583190c4226d414c86b5089e20d400a835f05da12444d383b913c2168c0c9427787762efc1ac83bb1aaa17a45cd85570ad22b04333834f04ee28121a7cbd50c8e09ac5358a4300d628a213bc8a5115222dc33b8651172908ce1dd88ef06b223245df8d5512e224fc4478982826f1c041e08095033630cc09b8233117a375c655888284670eec3808c3306b223245df8d5507860f046558b9b0aae2b041198277075908ce46088cd118a234c5f88b9505ce1ee41198284826f066c04a83c1026e0eec026882706b223245df8d55108a20dc1738850826f02540cd83c3078a0f041dd8435081e236c1ac88c90e62293448c8b95121502561a7886d10ce205c43d846f012a217443d886d10ce205c047819b07760f041e283c310c604dc42f8947086a21822cbc2970ae70434244c24f06dd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dc1fb419d87ca0e62094c129059e1d44231417f86a23702094c71700ee05fc0948667032601dc3a881a7046e117c167891d109626bc1fb83f5196a1ca439180ad03d615a4368870316be27da094c17f00ee04a40c9c3f703fa064a094c0770ea2067409441a780ee069a0cec35300ee117c11b82cf123a212c4d783f707ea079c0f5831f00f20672167c0771375069e4dd88e8833b22cc17680c900fe2754643899d05c905fe0bf8077082a0fda0bfc07702fe26ec3a888e882ff0d4c669807702fe2d0c06483f703fa1d4400d417f80ee02ec1fb83f503d607ec0fe8b3f01d202ec190839f02fe064e3a8897882ff0b5c65a8d391916064c167412d87ea01e616b8cb5003d01de03c80bb025a235c05d807900ee261c5b882e718b504b609680ff03e201e405d8077130e0eec6cd817f084e316a096c079017601dc4c3812d113a0eec1a98e3309ea1a346fe412d80f202ec0ce88d7020a02ec03b8079130e1c440968b44833b01e405d8077130e1c441dd8d9b06a612040bf854f033a227466981a71c1106760f880ff03390b9e05d807912b621640fe82e680f31d2c03c42e7820a02ec22e407985ce0dec03b895710aa01e408280bb0ea225e40fe845d87fa0bfc21a8d6116b1115e4d888ee85cf01dc4778b7100f31d2c03c42db89260b9a03cc2db00ee235438b807700f21bd428383bb02ae1d444bc852f03fa115c55d8ba302be162421f80590e921ae435d86ad08ee260c220893e88af0d44592407980ee23bc1a9812f077e0ef442a83bb08ae16b455d8a53113639f42ec837701e201e40ad445780ee23bc1a9812f077625e45298b17113603c423f42e7802e2d820a9c15316cd0b6e3a882db05cd109e2b0819c85b701dc22e807705b603c4546845685b701dc16d81fd07760d6421342e780ee11743a8845f046e0b9c07880ff08ae01dc1dd874b06a6226c23fce7d0bb20dda22fc84903fa317222ec74b12e10b9e3a8807708ba3124173445d8e9623ba173c07705ce115e3a588d485cf0efc1de807705b60b9c22b82598aba096222bc1fd01760ff40b08c27016e1e1c3c089f713421ffc3f5866b0b3e16ec269845f1ae90b9e03b82db03fa0b9c22b835304de1d2c3238bb100ee0eec63583fd0e2a31dc18f86af0d5a177c14c851a85cf1bcc17384578e9625fa173c48502ae09bc3238ac9164e180c30586e9085e14c42268c290a410b6e3a5897880ef02ec16d807711ae0eec16fc0bb1a6625ec082892d12b621645c98b6f0a9e155c2b4856d06860d1c1a4889d15c22ad4017841905be26ac45d864d17b638cc6fe42db8e2e1d4416d82e7067334cc424891d1096252c082836917261b442b4856d112a2b8455a8723048e00bc33382df067222ca173c0770ea2233c46382db06f60b9a21ac1c118c50c9665a89aa85b701dc3a88303077a0efc5b888c71046230416d88ce860722f469988e885cf07f469a82ff05ce073c69642e78abe02ec1734301960a2aea16dc1fd0abe16f469a8cb50e4a2e9c05f87031a510b3e69c801f191227da144c26d16c501de03b8193046f252c101c1fd18a9064e05d81678ea2256a0acc54913f1054617680c91002099c65740c9823e33ea040c691040501de1a983bb0176064c0f381f103fa020416783b100ee0d4c1dd80bb0326079c0f881fd01020b3c1d981fb03d6055c0ac816715b20bec064850702a60544329888282a30d4c16783b11c66334c0a88b430582194c4748cb10f1222220a8c3530766061c66983b11166228460186f515aa2d5c0558289064a1fe2064c1e703e207f405d8157082a0d4c16783b107661c747198cd3030e08dc5a182c102a2300c4ac807f0ea2321c00d81bb04e62fa425680c913a9054647481511962262a11bc353116622c445086f30b421d2414484c482cf0d4c1d88047103e206c413884916860b044ac8e3319a61f3c03f811f0f310566040819307760ef405d81e703e207f40fd81eb046e0b3c5a18751123a2124643815902cd08de05d80e88103064c0fd81eb0176020438b87190e3621644968dfd092a115c1de8783196a34e43e4408183260fcc0fe81fb03d60eec05d80810a0e3ad465a8d3905ae08dc56c82fb06060b5c69c8cb503f607c405d82db125a10d447842db83fa07c420a81570a0e0d4c1d9815307620b2c0f3871d19a6061c3a8884b11d202ac37a8b5705b50206040819307e607ec0f88353077602ec1d882b3060224b44788cb51a720b5c21ac7e90efe10d401343018102064c1f981fd03f607c418044158ea2304a192c4ab023e01ec2df81ba86030d4c1dd83b105661d4448e88e9196a34e416b87e90efe009c338841485b70b24643801b173e38b2040c2cb032607f40fd81eb03e2079c1a983bb01760dec1de8cb51a720b5c6458aef191a0b6c71983b30762061c04042db923221144fb42d78ad208ca040c6f30b421d2418a865f155e054400984950af602ac63e808116010b3e38b87190e3625ec45d889d1bfa0bb42bd808b166206dc072811f100101de4bd88bb113a2d0c1608e3319a637f4400857b01162e5a013c2d905ae009c03b42898cbe33420c9c2f7032508de05d83bf152604bc2ce8ba30ff6102c3e442338cea1ca20c9c30107fa08dc05d8323064a32d469c82db0e4a1ca436686750ce20b4c1678193174e02440e5840902be) (ReplayFast.packedGroup 6 0x1c142a98720817302e44b287b502de0394476875d12ee07cc4a9892510a216cc01240b981721d644c140b992ca02e40d583030eba25dc2af86c1075219c40788e5f116d0c0e181855f0eba25da181c0e511da05bc195889901720eec18180f106f2091c27d83d5070e0e04093812f0f8625bc33889f101e90f5627f8303020606ac1dd892510a21d4c4c287270e7619e42f583070d461b6465f8806860706ac1dd892510a62cb4280850512de138436b84e5084a107c1c18381127a049c13e83d5130a0f7c37983dd138a01bc3a28303055d0f5639d867911c50cae0b780ff0ada039447680b907760cac28085050dae107c1c0893d04fa2b4a1d4c6c10bde1412195c85312a906ae38083d5130905be43c8a13143620fc40940b982de25f405c887914261e6a05cc16f0f6a259472381e701ca23b44a9892510a206ac4bb8c1f0a0e00962b080ff02c2056c5048c27169616dc2fc845b017204ac0128497085a1f443c287810ec6167c1e38c8e83571d6c3aa843082df0cf40b7887912ca391c0f3885303562a944cd889912ee03fc2b085050852017a0d5c16f1c8e027405287c706f20cac45b81ab0eba08920d5c19503560ea4653432b8f8e05bc723832b032a1e223e3c16f1c8e099c136825d116e204c53b832b814a0274112875b0eaa260c523898482df391c4298e75065605bc136825d1426204a0b7c379023a04540b78a3510251ed64be88990f1229dc638479b98e2129c3cd45f98ac22cea2d7c4290ecd10c64c18cab130903961a885f9079e039436d8a01151a0e6c24a803f01c6204a072c5f9079e0d444298adf076210c41488a01151a16bc13680e5132910c62fc8adf079e0d441cb84c5027e1ed4516414d88621c440a647bf84ce25f433888b68f7319c468c45f98bf225dc3df874d120a259403b88790f7e0d443e3811b0f711f1e482898312ca01dc43c87bf06a222642b683e50ca6307409f896f165a03c43da83748f83019c4b247bf930a24144b287bd80ee019a2fcc9050b5a17e400389648bf3214c4c286f50f7a17e43df801518d11efe1a88a8100d6382c37a87b510260a3422345f98bf226123dec9050f0e1ef444c811b06a21ee63dc83748f7b260c2b387bf04de099c3de897c8f7f0adc48281f906a21efc69788128f7f1bd457a87af07760c7c1fc440b881626da3dec4b7116d1ee608d87ab04ba09b440947b59c16097440947af86b60a345518a808f5704fc1ae8f0d15011e8e66c806c8f370de408e88128f33046c3c3478986f20dc41aa8ca68f0f259403b88788eff17f40db477b8cf61a2400747778e4a2fd4391449d83e203f4590836907fa0f141e1834706de12740b0477394b60582398c3c10f551c7e0c98d1681e703cc547432595320c92387c5370db11ba639486710e4a1c0c2ad8d6c85af34e416b8cb50fc51ace3248e0e828313cc0a0852082730e141c081cb02711ac60a386528d33091c1288a368d270014484468d81ca0eca341c885145a29dc6fd46798e0619a4390465f8e022dec39d8c0107e907062c88512812b0254438419d8dea0672024c1c10091197669c86218e52158c3f145fd954a0af471f45f98e220f940a645c786a226e22dfc6f507322b4c51545b381fe38122d1c6f1169d167637185dd05920c4c1d9459b8a1e143409a8afe8b270a3453a454d8dea1904566440b83fa159c5cd8d3505fe31742ad87290e4a341c2de8c5509361b3c38181cf017e27dc3c38ad908161ffc4c8452f883e18dc50a80fb021a05445d6451b8ce22b9227ec053166d13de14986b289eb35e469c88b4896f19c439444b18bfa1bba256c26f0933191c1584495847208f41cc447f839a248a20ac21f1cea00021dcc4410c6a186a16fc4c11c821a92167c1fb1dbd056600a824302b20ee20dec2cf049e345a0bfc3bd06420fd2031c72f00ee055c4a18841122a22bc4b3847f11ca1bd43a8896103fa05fc465835100c636f44af852f07fa0c8c19089bb077635541cd8965089e049c1dd8ad919fa06f46128afb144505fe0fe83fd06460c844dd8d3915b207f40e78435093216dc16f810101e6154c5d4406383fa1bd403b817f06a236f42e3833f01361bd41f286531aaa118c57a8399024e25946e4881d04fa06140318935056218d43238963082a057c2e78bef08aa17ca23fc077115e2454420894308fe1d444b0447f83fa0ff41918d37137511ae3418baa88c70d74544445f852a1ac222ec0fd1c09115e12f82a8884f2bd43fc441592ce19c44b1439f8fc61c1469042cf947e0b3a16fc3671a2e1b443f185530e490b3e1b480f3052d069e12884b6832709546a54153823e32ca0a6c359076605340a941518aba154427e84b0825b15ec2bb8492825306e406281b48177018c134804480ef02ec09482cf00ee316c4c34077825202ec0c9889d10b6256c42c807702a2235c5b783f5034e04b43688345063e07ac0fd88bb11e2268416f8ae10e460bec1f182470cce2754055412d817604a4496895b10b201dc0d381eb0259054609480bb03262274496895b10b201dc0d381eb06a60fd403c815111750ce666688ba8253064c09443038a4a11ac226419383e2069a094c74b00ee04a40c942e791aa041422b412982520b9c3a882cf119e1c5c19c42e782521d4416788cf16e20c0a172c1051aa508de5b88882834f)) (q (ReplayFast.packedGroup 6 0x4402488470b42207428e8b710a4e2062024c05700aa178403380a3014202640d289fd08ae031c412834506d203c41b38183032a035403c85ad106620f40238b7117b220e41b584410c6a070c03683bd0092264c23341a588ae031c412834506ce091c06a83fd063e015402882a68307115c06388250146028404c8013001200444088bd313f905460df83f6818f026405180a1018e27f206ac0d51059031e00980090022035442187bd018e215c0098011001201e43a68800818f004c008800901aa210c03b881900f2014402980c71022318410a8172818f01e40a888390ada0d4c5d3841f018d054603b881900ae01440098009002214ac0a888110ada2e9c26c8cca82a32064028801300a6318454140d58eba01e2063cb2b109d01e600980110012207403c8457018e2f4c41240c786a6004c00480110036031c40e80790ac207741b9837101e22cb4423852910722c3c33c407980260044004881d018e204406a84fd00f2215c22b8345106620f402383d506ce0ea412384e10ff1035600980090022006c40e807910ae157c22b8833107a011c42180d5077a0efc0a88ca9196a1ca438184a11a3a27dc1f9869482a3004c00480110372006a06ac45700260024008801b00f2215c40e855f018e055c0a881a50706086c06a802d0305086e00980090022006c03c8857037320742af8ba683070e9c42b40d590ae157c1d3885702ae20f406a810f03061e4a0d2c4571066011c36b834b069a140427f802d13d9054622b8013002200244218833107a011c1a283690f460d9a03cc0090022004c40880c700f21a042f2845680f3115c2a080130012004400d884310222074419883d008e17540f3815110420fdc1de83bf1ca620941a28a9900f1054606385d503ce115c00980090022006c421881d00aa014441e80470596103441281a51246247c1fd82fd063e0a9c157824704d618bc4d6884f021a03ec0a8878d193e26820d2c0c70baa000438583bb04360694249857903161cb426381b8834b1a141608481034a0ed22eacbaf018d1506004801100262044063845709fa084c02880530bca05ca27ec21300a2004c029868102e5138602a8051140d10ee0dd81b50116062c24940c780260024008843b103a07742988077018d12d60168464818f20b402a8051067a031a22cc6bb0e91077627084fd0026116421d80090022006c050805700a603c42ea85f9108e14742c485b703e61ba440886f3193a216c0ee85ab0a02150425a46e981e2115c1bd8057002600240088cf71c7220722fcc0f108ae004c00480111c0a2cb464e88108bab03c42fc845689c313f4009845908760024008801b0142015c02985d5108e14742c485b703ce07cc4088721104a138437986e889c3015c009800900a60044290881d09c2393a390c0090022004c00d8459087613f402b80530a3a16242db81f31022079c05086e90de61e9429046e983ba16ac2a081b48bab028c050809913fa004c22c843b0012004400d8077105a115c009800900222a4c2c8858b8ea6200227ec01308b210ec00980090022006c40e80770abe20b43ac8856896b1b6c6c083bb125d1166028805308b21ba40ba445988ae004c0088009103a13f441283450036015c0288833107a011c02981e70e422f4425a85b70b7a043408585890996204428e8213108e210c00084e3163e162c20c849708e220e420f845908a6213c3238a851536019c41085d50c2e33fc100472180260044004881d003615842af881110ae084c3a580008dd3115c27e85e5104913f600980110012207400d805100a61ba40bd84fd03ce084c07888110ac212d602b8053165a12d42db46e986c6004c0088009103a006c02b805100a6210c374817501e21a0440889f30ac21624596851d108d1ba6009836301420264113868109f917e64d8882488af20a4029805515aa115c1e7885b0026004400485f9108519e6137884e8bf3004c004801109131ef440e445797aa20a2033c06712ee122422b43a995320ea22f8c369021a03ec1d444898912055c2f880670ea225da2f8c7c1130916ce6bc855b136226cc08380f70dd209342b789aa891321e4033897712ca01dc22bc75d120910c603881470656288473a43df879e0d641d843dd84d239da0b5ce7502d628821eac10d156a00bc1b741d9836a10140ec89c487530a5c16b438783261f8a195c52917750c960c38aea84931a641b341cb879e130a0d5c0651b510396146845680cf259403389050eb2260c6e78753130902e6080848880cf019c46983f10b5a02e439780048173261403388d312a6249442889650e96260c654855f196a1b443818b4b174e1ca41b3802b094217c419282490ced02de1b4834706de07f40ad816107ee0ff40e580b700462f9a03cc1e106cd019e05c890500f2260c4b2807700ce1d2c4c2407981ca226405c89050f320de44b281ab01ca226403c897706a6091c5958735081a25f449e88b70ce21caa0d5c0b90f0e2412072c9650ada0e9c39480f116d209bc3df40798172241407288ed12a6249442881ab065622dc4b28cd900f10cae05c8905178625f44b2807710f239cc130893c835702e448280e511da254c4928851035622dc5e1897d12ca157c65487030e0a2e9c2128d1c835706ac3da867112ca0c0e2af8728835702e4597890482df) (ReplayFast.packedGroup 6 0x1d6411288f88753256c3a8895b000e0ea4436820311f21d4c4ad43a98c8e01c41c388f916ba0c7c597888d055a091c12f827113660dbc3f388e101e21eaa1c3c33d16b90cbe3a8895b065e1d7447c432f8f7a250a112c0771285087625e84c10c2d07566bc8620833703cc31580fd03e60da40b0836f13621b441a38023033618e42c88a7b1a82390c1e5419b886a363a05bc1fd07fa26ec17f8cd718aa317405b846e820301dc4b340b783fa0ff41918c5518ba02dc0808bfa800b00043498005033621f20e9cb9b0aa6158c66b801e800b1a4c03b800512d1006e1c38676800f0ea40038ccd119d001e20689010752006c1e883dd079e0d6400381d3044a02ac33086db1529074e0ea81d31481001e20689010036225410e80c510ea03f4402800707521034480832f1582199c68682f887bb23a400d889517a625821e8c007081a24041d4832f0efd006e1d4840d12020cbc0ca801b07a2101200dc3a905da1c842fe818903460f7400d4129825218fc0da440d8f8621d41d480070b66233c206826112c222545e189390ada39c44ba47b593aa19e473e45b38f6a0ea42d9868b04d60fc43e1887500020ccc3fe844d0fb6035417847fd875216cc13586470b0a1a2c3e18875066629ac1d4806500d6006c17682bf11ea0bca3dac3a90b6609ac32389c68b6716cc4ba406d868a26cc1b4806d070516ce1f887c310ea00041d483330f6a1e7449c85b311d20d641f2819d013e181413e8dd312d516ce3da83f10f8621d400080070752252c48e8849068a26c42d980f1112a0bb43fe812712460e141dd827d1cfa0a9c032801a8ffb0ea41768f0d0cf239f400d8b0d010a39da3dac3f10f8621d400083a9048e096c134801b0f6a1f6e09f86528f3b192c6a8411186ba04421d4c79d10ea0ea43e189008f83060c6f743a98ffa0ea4467833d0f8212b459580330fb51ff64ba8007116619c43fe88058ea625ea3fecac1000d1e761d488cf0f82047408a801b0ffa25d42ef8f090f3a191c257479d8752233c3e0811d022a006c3fe89750bbe3c240038961023622543ed80f10f3a191470d8bb1003231dc4ee896a8ffb001c45986710752233c3fe87c08fff1924578469f843a1a7a3e0c3a90f811e761d488cf0ffe22541208a130f391ffe003897b0e021c94003856d12c1148e1a88a210a461d141eb8b6502e51ff608d8895142e25823f8c45f0b4201c422543a99166001c4a5891d109225841ea83a88fdf0d640ce47e586121a923efc5df082d168e00980550b450f4644a863d042e0f4c1e882ed00fe1f7c0d98be1074a006c1348b748fbf225417680070c7a085c1f88c87119e1dfe09e89608653015437742e186521aec17081870efd1f6e1aa835700351f46343843a8a170d4428547cd8c2a1f1e0d280a08f8701dc4b047c1919e0dcc1bc83570f391efe3a2817a8f6b26cc47447a58de20eca2eac1c303061754023839d00b2305a3d1c63d0765001e4bc80070eb224021ffc3ff0c761e6e0a183968f3310141d981870c75001e4b08979000e316a3c9cb0d02a3050c055406d82a201b2161cbff021a2d52145c35f05860a2a3c6c015057e0bb46f447898c761012218c4c309890026004843082d700240b541d9801207623bfc0090efd105600484148bfb00242fe478780123c722dfc0090b7d1e160048bc68ef300243f7476580121de20c2c00903091d6e0048f448e9b00246344745801239d239ac0091cc9168600485a089c30024270473180122ba2395c00915b91c860048aa48dfb002466046f980122a1a37bc00918ad1bc600489168dd3002456246bb801229a235ac009121910460048410882f002420b448d80121232356c0091461123e004848e8653002419444838012120a342c009125504f6004813c87af00241eb40cb8012032a340c009145519e600489ae8cc30024514464380122872320c0090fbd18fe004895c8c7b00244aa40ab801202aa31dc009138918e602587648187236406188828c5b165461a85b68c5703f466e46298012222455486f518ad183643480771039179e32584dd1a7d106e306841a89ef18342f3406789ee019a2a6c54d00cd168e2d1806688bf117c033462796e6019a312cde100cd188e33080668c0b355403345f99be6019a274c4e900cd178e74f80668bc327bc03345db95ae019a2eacb0700cd168670880668a8339ec03345018c86019a27ecb3900cd138631e8066898f25240334493928a019a233cb8700cd115e3158066889f2e14033444d9612019a224c62300cd10ee593806687f7181403342998c76019a14aca4900cd0a4e1498066851f0a3c033421b8892019a0eec5e300cd070e14a8066837f1bc403341b98dee019a0d2c64100cd060e37c8066825b18fc03340d58c1a20d2063c60d0531028e31680668143189c03340998c4a019a03cc62900cd015e356806680ab176c03340538c1a113a028c60d0d690126306844c808f265c03340138c72019a008c60d0df9002622b8833107a011c0098009002201e40638825068a03540c18049025a0da41b3873101e200ac400805108761d3441080a301420264419883d008e215c1d489fc80a3115c063882501aa0d141b3824700aa01440f38ce907f9012606a8457018e2094419883d008e0124398885a8093115c063882500f2015c009800900a6))) (q (q (ReplayFast.packedGroup 6 0x61c31d84c3152221ea308c2131c8d166e00888d50a1f373c465401180060f04008850f0eb200143d641af817a138c27f81af0b35147e0da8039036d143e3ac886488d30a3c24640e781ce1a321bec2710ffd02f605e85b6850f15d42db40118b2204bc289843f000604d41c2827d0022143c3678cbb0d361f1a09ac6d706fa143a050c0a1070902ce2c886d301da1432050cd7d0a3d0046397837b0a0e004400183c1077600140508353165602ca076c6cd0c2232ea059c71106a6366c1d884f701da1bba050c759117d017646586310c3a240c3ac897e80072d042c88507167e3bf44c68a7b0e7e2acc09a86cf0e121c1c34d83810a1a09f4183843f0c2a0284267862f0b6a02cc2f080970b361e2c3ba87b7093e11a402e8003050d02ce2c88a7b0e122cfc2838efd0e7e1c1c4c6813515660e0418386cf0a1a185426785b504fa1a6c21f80a10c5e1a8c6a08469093e27a2057c0af016616ea05ec0bd0b691a8e2c88a7b0e7e1b3c383850d088a1f64351487d878201b243cc70107e21b042af8671141e2f7a1cfcd670cd20d9c6a68cef073d1f060e187c08983130421c487586c21e8c0c680aa8e570014395476f8e461b4436687030e0a0da42f98729142e03dc24f876f1925006e33786690ab6353c00d486d820a26b242dc07112811cae13188d688630f3c2188ade8043098c46b892d06f6060c37d863512e611041b386d5068e0dbc41e861b060e00842d945a180d6168219cc6fb07ae2f14395426392d2098c30e898084c7098c43e8077067215ae62289868673098c43e8df7113a03fc2b68d7b0ce20ce21b5c4410b9e107c1b58ba31ba6185c55c81cd060e2af416f45598656051c20a89de89f70d440e18dcb0b4103e631b841f0be635d42fd8c990da6174c01580f909fe1dc42ac856b0c41042627f850509ca139c08484fb04961f9a42bc639149d214e137800d00ca06ac28582ad065a031a291c115027e148a428c2470f39052609f81131e1a0524055484f805e00b41b7459785ae2a642cb43d580ee21f44968859000a261c54c83d51092153c2b6889d042a213c0788851052e0b5a428cb311175213e1ea807710fa24b442c8369147e0b5c45d82ed1662212e08c81131001212654c8cb50e4a2e9c3948aa70e0612841b385f10035211e1de83f489d3138409f84e8907b18d4670483b828605ca10cc21901551fa63f48e24907309bc6d2843a829b0eec1e0814d11c920d61a88e7e9067099c0e181a5138d038e0718b22905f18243758b2a84472cac047420f841e088c055482d87ba05f2414c05504de004c4fd8037095d11de26c8476904b1a4433f891080df01bc15547438e861b2a410c1930bda0d2436c80d906d112d674888208253060c25a40c985da0d4c64e812904ee032440e482185da06d40dd81891d511a8e40486a29033128c327867683430a340d041298e36062c09448138e321c6c488480d843e277a2a4c5490b51201621581d58fa61752000c00103a90e7e000839e833700040cd41d38002074a00dc001003501b6000806c8be300042f842c380020b0a3bbc0010eed1276000849c804b0004012465d8002197216bc00105ad1ff60008c188fd300045f847e7800226aa3f1c00117e51f260008d0a8f87000445541e18002078200fc001003d1e8600089a08403000410040b5800202d23c5c00119d91e0e0008be48f030004760477f80021e823bcc0011ba11dbe0008d648edb00046884763800234823afc00119e91d760008d1c8eaf000469b47558002306a3a8c00113ed19de00086768ae300042b8469380021d8a31fc0010ed918e600087c88c4300043f4461f80021e2a2fec0010f05025e00080968bc300043c045d580021f8a2e5c0010edd172600088c28b8b0004561453f8bf2070c57e844a896b070c2f0436d820a0db2244cd8511222dbc42e432f9796005c00c800f0911008601084b4843b217c03b88a2840709bc50141dd84de0ada000c1dd000208720eec1dd097a256a0eec0010a7d059e1378bb08003311c000820310d900060b38001118e286c509883f0fcd059e19781dd02ce0d4c46341dd957e0eec30288e107821d6447c407983ba0a3c03c42038eb2080c47c402583e600922e1c1a50ba914be0b3852e8b830fc43bc45b3809a2a5a1c3c64b070d105604e84148b5b191c54d40058eb200122d5c5ad0ebd14b62d6852c8a6316b429842278b5a089a2c0c5ad0b0116a62d685aa8afb16b42d440078b96001a10fc21f000d088e111800684130824003420d841a001a107c20f000d15de2bb80068443088400345278a4e001a295c52b000d137e26f80068af7172400344db89b6001a26cc4d9000d13562e180068983135400344bf8af6001a25ec751000d085610a80068433086400344bb8afa001a237c5c1000d10363ae800687bb171400343d18eae001a1e5c755000d0ea6052809b0d0900163a58757000901e60dc821b00f10cbe3a5895a844b09ac21d4167844a001c0b38225188e14fa112c5ad044a1cbc00287590a7d08964ad874b043b08744ab4197832e0da210ec4bf097616d42af894280030cbc00384bf0976250c00089570abe16d2000c0010b9e253c36a85cd139e2972000c001129e18c410e40018c8e130425e821d0c3e18d413e893107521cbc29f8225065e0e1c000422590da) (ReplayFast.packedGroup 6 0xd0c1dd8324847b002447b81690fe606ac18f86f9065a2cbc0a18b0d111508ee004862f0c6a18c447b893b02d2072c11d87f304e206ac18f86f9028608f457b8172847b0104361860a847718d400488f702d61f6c4a041cb80d601940b487f306ba2a044a0800902d623da0bbc291015505ae3de893482d30a3407286f902860f8c1cb40098f8205ac004807102d2097c21e87c1001201c415d8127028e05ac152806b07ae05a411e825b04be0a7422280ab1b7a05dc11d831d0d36091c0e584ad181625b20e5cce70882126a0bbc95f12c625a424b88ae82d305ac00482bb028e04fc093803500e21f0440a87f308822e8c40e400982d61f041ff844502d200240a386fb124e2bf4024837f070a0e5c51c86ed0a4a00fc29383db091a16a20b4c17702d6130c1c28127027e072c1e58169007e205425c858a82d30f2c0bb81cb09860e1409f816b02fa084c0b4826f04e220c440a8bb5102105a6261817d04260f2c0bb81cb070a04fc09383ff0f8205ac12383870ea60e7c136816887970ffc222863b055e192c0b5825f047605dc0e584c3070a049c1ff84450c760abc31787c1048e1d4c35c83cb02fa03c42008ba309723802200c96d162624da1e5c74508020c720b4c169119a224c08583ca82d312d479b8168896b12e44a041cb898612d41ff84450c7605ac110817d070a04fc12e81cb178112d60b584c3044205f401f8385027e1f041ff84450c760abc0bb8247102a133c4058c0b0969133e0bb816b007e04fc09383ff088a18ec15787c10c922ee43f944c387fe0e1c296840c896b192c3f943ff879e05ac1488745053610121e5c561168d05de1e583ff02ee20741ae813f06fe044c4488a8b081a25a43ac8efe82ef0f2c50f874502d61f04021803f00760dfc0bb8143028e18ec0558053066a15ec2f3852c893722a449d8941092f291c24b43ff82d608e41ff8a72888b0f643cd43cb8c9605ac14f87c1126a126c1e5803f06fe1d4c0a38444879705ac14f87c1103a08f4493895f0ea60f2a24dc7c106ba04fc57e8a8b088b257c1e5c44512d10f1e01f87f2870b28843df437f94421d140b942bb82d60a7403583d7072d0a8e038852b02f505ae1ac816b05760a443a2837f070a0a8c3a9897286ff051c73c833885470e140b582bb052205dc07882a306fe25041e5874f126a291449f437f82d60aec14883590e8a0e14151837f028618ec3ce437f9516216c0bd42a3870a1f040b582bb05221d1413e835908a218d41bf804b024e2a2c0bd81ad00d60a8c1eb866112d238341b58980870b1f040b582bb052205dc13e849b096a049c0a181650c760ac431783850882325a1c2c16b05760a440bb84b502ca050c31d82b10c5e1d1405587c109360a3413e83850f3a24d21c2c13f024e03c40ab8c97157612e459685890eb2153c00384db0fe60e1408c83c6896b126c0b582bb052205dc3a2828d02f606b403884b50fe6148c08988c5126a222c5da840c896b12d424d44ad80e201ac19c8936893705ac15d829102ee1d141468359093605ec03583391d26224c4af8cab0eb225c224dc16b05760a440bb8745051a04fc0a1814702ca18ec0558815056200e4363833482ef1d1434f815102ed0aee1ac87c102ae0ffc1548927054e01c4032806b15020f5c33083970dba04fc0a180ab093612b42618815048a0aec4588a470c8e25b2261c7c106b20ffc15482a700e201940358a8107ae198436e8397027e050c0558157093612b425a87f3048a0aec4548a4713a512d622287c0895b0a2c400449b87e215ac24b875916f1125e222847b8eb224fa222cf3708190f1e4ee8eea82d705ac5e6439f902a1fcc79b8800870b049c5bc893f06ff11041dc86d30a21053e2fc84e9025213842ed8605089601ac18d814e8543186c28042418e4a18dc2b187230cd20e7c41087628423087c10680aa80371db412a824d003507062af8848835f0c8c19085ca8037006c3b74135824e248a097c7170226334c33c83e707d208445f040ed867a12b2008c18f0769000e050805d0022000c1e080ed120e259c5da889b04260eec72340ed8142000c1e083bb1b06373c47e8611112102ce17684b4814301742c880a11b8e1a6c0598871025e2db4289827d087e1f32059cdcf014300442c8887b1526259a02ec59101662a4c001859b00ba00441dd8cf315760284093889b10f60a842ec8240816701742cd801112ce02cc438812f01420702059cdd7112102862c88dc7000604d42838efd0e02166c26180a1017a158c2a980b30a121b640768655088a1f642ea40b3870a185422287d70c72193c391405d802206bc02e856712cd01760d780110b2201746e3896680bb000c1e485910b363ba41e380bd0bc21fac2da81af0a0e3bf426183c1014207042868b7d06fe1b4c269847b0936133c393805d0c3502862c88135078e0f2457f80b30c1e185405041af8b22000c09a8ee90a0e3bf41e383c909c6158467981af09fe02f42da80ed092e1e2c36c44c38986164434685611e211a8e22985b48d1b130c008800307820eec2c888fd12ce391c0f389d08987004434684c311360d4c595889710f22242261c68d0006130c399801107761644723833d04262f7c6038a930abe21ea346c003078200443e244c380060f0400883bb0b2232ec6e386ff0d9e241c44d83530766)) (q (ReplayFast.packedGroup 6 0x241a88623153a3b4c76e8529009200547058842802b3b74293814709e603bc6ed81db0ca61522005c1e900160d6c146819c8017002c0f486f5002a04440228785055a1b241534015808e00544b6831d001602ec208801d0386011c08e80b11c162332058c015016225b208ec1e91502026c00580bb0f0a061205dc7db03d1011e0f487db00161e1420888b103d201140058041083200544b681e9001223fc19980470f3a08ec2e785f30cce02ec449816b16c6233205dc33302da27543c9400b83d21bd400581a50c960c94458829d01760a7c1348111102902ee0f4829d017623341a88a81078e047418540bb83d21cbc00488ff051205ac0228815112605b4749808501761e4a14ec25b05390c96005864b126e069400a896d06620cd44af8c0b048e0c9219ac1e906b60672058c25101610cc649b828d053e257c192c1e906f62c74605867104a225c4466870b056e2d8c1c28628861701f405d400b83d21cbc00488ff06160cd4540809b00d6002c2c983311b720ac440a82670649002e1bf81e9150222c41cf83cb00160e321e5c1e9078f1f6c40a439f83d22a04035833f14e50e36035809b003a1be415882471b222334058c01512da24dc0f4800911fe2464422815702d6337c1b38c0b01610e16078811d19be23321bfc1e91502026c3f8433586ba0d6c40a833511620ccc15d4335802a25b418ec351119a0d0c4e5430b83d20c2c54085bf0bce014c0e1430b80e207a4375834306a20d741ad854d119a205402984750bce257c29583671ac6091c44982b1055a0c2c3c9401583d20054038864909d2298c029831d0bce2a04375835d06fa205218ec1e90dea01c427480530eb6192453184330dfa11b440a8a811b7a04fc04d833f07361d942ff8742802b07a437a831d002a0d6c146825f008a111a18ec1e90e5e002447f831d102a0774192c28911990c7618e81e9150208f4466844b0bf2002447f816b1126191c37581ab006e0c2c1c68b0c863b09c4032833f0931033e6d580cf1b6907a600488ff03d225ca152c6470355083603580aa83d31ef44af416b8d621cbc144823b02d60da4085895e82d7011437a83430da21b5454083e5033a2bd413e88150c321c5c1f286f50d361d240b581f9097905ae1fe831f02d6087c23784d502fa00e419a416b96ee00144b8404580ca01ac0b5881480430dec4968045054a25cc2208d4f041a200401081270a220c9436b810706d1008614682291a9e1104496885902ae0dec5138a39077600841fb83f5048e07a418f82a700b21194427876b064908366a78441125a0dec00e8065041a0c94093817301e20da436a834706390c9664b8ce70a220c1c192420d9a9e1104496837b03ce0ff41fb83bb05fe08340938c970a220c962d986d71a75083620a8d1f041a358c4b442a5828e1bec4b48a390216358c40083690a4e0d0c40681ac808b22740228973028e1bec51c880110963c2a022c89d06f6110402282a5125a03c4425836906de08a436a8349049e0c7641e83b905f70c1c2d942a590b20bec18e832500ca20041528a2705ba0c9e1f180aa85f70dec0f38787042a0ff41fb82fb05ba0c8c0938cfd0a250c961528172863b3c34152c127174625a2022c441113a22ec5328801109601941348085008a05b477984190f0e02ac321846109960cd2144c35d063a2a04144835d063a04fc16e82a5015603bc1f186df07350c7609f806b0fb610540b98289822625a444e8d6307a9072e0b28289039622a2152c18d05ba02aa0e5c00911ee055c3ed8941011e17a44e981cb14d50a260b2835d001223dc0ab828900d62a044a082a5118a077404742a5801223dc0b28289027e08ec152893b13a6072a144c16506ba002447b823b0512055c0478941150224d449d813f00920a9446289a9022a05cc3d581e7043e222c29685611702376a144c935001223dc0ee88c5027e0d743de89410dea0e6c3b4836901e2042c3d5888a82db0c9c0b6416b86b62a020b2c00911ee055c0b28647051205ac3f98325053b0d6c3d7833f150105ae144800911ee05ac462816513a6191c0ab832500ca0a744548333054e08ec358893704fa173c30c869b126a1bd43298127071e2aec2c487490dfe1c4425e8ca9127d0a7611d82511a2619c414e428982d623140b28647048e0a7c18e894105120d0c1b3431d801223dc0ab808e85131bd41cc876906cd05ae4cc81650c8e05ac1a8800911ee055c5b1811d011e1fcc131828d0dea111a0b5c351001223dc0ab806b06fd059600488f702ae0594462835102d601ac0e5837e82d705ac3f9823d823a0a220b5c28d04ba0ab20b2c00911ee0e1411e80f102ca0c7437c814302d6250452a834306d10c761588a73078d059611d800911ee0e1411e8065039605943f9893b051a0a94454833306390e16035833f056229cc3f9827104d224ec4548d69053b001449f423d801223dc0ab823d070a050c106817300ca0a721c2c00911ee055c37c80ab05220abc6dd829d83960e1211ec00911ee055c11e829d0df202ac1488dbb070b1fcc1ad837f95020c960478940853b002447b823b047a24ec0a1829d054a22a415d87f3051a0c7612d82a8857701945ee42a5906e094466f81f706ce2b1c427834701ae12843298c930f7a250214ec31f06662cbc454888b04a235a41b383f5127e) (q (ReplayFast.packedGroup 6 0x33a08ec03511523cdc0e140f5806a22a40c186fb1e6e22c201ac037023a22bc01a88b109c6054c09180eb01ea0e5c11c8147181e05020a3c0eb048e22bc0918105075e001445c40f5915e00d445884e3024600dc093875313d622ea01ac15301d61bec23184950ff200fc01a814701ea217a0b2c7110651051e2948b3281eb054c37d846301d6048c12388af006e03d444f836d06861b5c1cc8c0f05360a44398887e8247103401b40eb806e0f3c091835d145a059436d8399073605b407583b4824728b40b286e70db60e641cd816d15c628b40b286e70db60e6401b889f073605ac0a3812282db198c6684123880a00240ec863b024600e4616416b806e049c14887450e42083c42f862b10fd059644f8165115e21fc085803714f21d6445c4165806e0d643cc83df06b2100c39083110861054e1e780368287060c0e185db0731011e30b861b060e0a1201bc037043a22ba01bc359008e22d401b828d0286054c45d87db15021fe419f81aa82a7228c3de88ae8287011c32388b4806f011c45a8647008e22d40a986dd006e26f40b28143027e02ac3fc825f0515059616e8327072d054e08884b300d6361c53182710ff101e60c1801303860444259844f1b0d011e03c88a9008e05460c181c3025a03364de84b2808f17a40ab88a3008e023c45d409f86ce353468983470692213c55540478016141c0298079115201c42f48359008e0d8c5408dbd0136027a03cc047001618dc1ac837b114a01e436a8347069237fc0668183038612cc6e585a0819b374c17d883c80f3011c005837b114a0da41b3802b048e093403c85cf1ba6110441e87d505f501e61ac88a30306070c30284b3077601ac4d282a6808f011c4574067825a01e2023c89f1146087402387bd117620d40a883eb0d0237b40a9838f051a08f43fc8115056e26a42e38173048e14a445a80cd03860a7c029806708e5054e45187bd11761bd410e8111106a03d40c2415191461ef445d86f5043a0d441cd813f1c16109a023c89f1152228c3de821d117620d4005881f02a2011c00585070fe105461a88b2b1169051e44f88af07e2052c45c854f028e21fc2bc857f09762e3c08e8bd10c9a229440f81051742309c282824708320a0c45a8259032617520a3c4a9115d050644f887f02a62a3208ec00910bd034632482b0819f148428e85470b51032e1ac8def0177131449740b18b7e112a04fc64b0df21d94055809f04f50076325801c813f13747444067883228ca022c1c30306002c2838a810d021bac1cb806702a1010e52388d480431bb436f8660802b005425e80a2803b01c42958476802b232c00a8157008a023c00e838f013d007600a800b024e008409f8af51062007404e8157002a232c0058045011e235c46881431046141c3f880530c620dac46285e700861d9204fc8d7002a002c02288d1028604fc4118507071616fc3f88165008f18cc1b5401d802a232c0228143003a02aa022c143027e049c0058507008a01c432484e914c6014c4188271019e05dc15640458a0e112c4628bb90bf1008646586f50972235a00ec157011e235c37a8de6802b194c051400b8016051c37d809f0a52005402481c314722bf420981a509f900560058021008a0d7400a811501e2051c37d80b10a4a16241dd801d008e028c79782888147232c3de88d6808f1ac40054021808a002c0a386fb016214940f180471472008424686530b5100860058147008e00740108b0d017607e444887bd0ca62272010c00b028e1bec032809f0a52011400e815705220fac186831b124e2bb415782a70dd618bc13880a3011e072c01088d68177007473480448163002c04f86ed09e61bec0a38a390dca1bdc705892705222c340e18529008e01141dd801d039608ec1fb81f9112222043de86530041027e022809f03ce39a400e409f808a002c0a3817b035a01c40358393124e0a440e180b10155011e022800b0df6051c29380470726249c14881c3013e277c05582a30163078c0248bfc813f01ac10f817a808f002c29380450df6051c0d68b53043e0e244ef40459192002a00ec00b0df6051c51c8009003a22fc02280b11086046444288fd017623dc04f8527008e032c46440478012011a065c3bb0012002c02286fb028e28e405888430232221447e809f0a4e15840b880bb007201940788049019614942c48b4b0e7a16d448484cb0d020cfc06840cb8012149c02280f10196221204fc00900161bec0a38a390162210c05d804511fa0464442806501e205ec04f8b5303ae0a440e180ab0092087c58d80cb8ac238e204fc147013e15043768049163502ee0228041007e019400485290176240c6d586490d661b1423c40bb80ca0cac02280410a0214a401f81470b9e02ec04f83970dda09f458d843f19c502ee0328b530196075c13e8291056202ac31780cd08e210fc30d40b18016002437d814706ba2bf4279846304fa070c0588071065614a42ac89df019605043a380cd087e22b432482b1096211e2058c0090016011447e8113110a2bf40e1827d0df613cc1ae80f1028e23dc0248b1b0a4a149c2c485610476291448387110dde173430d86a31411011637d814714720024022884306ba2bf42318edd038614a40248014808f138458a8902808b0d640a3806502e61bec4ef86530829007637d81471472) (ReplayFast.packedGroup 6 0x235a00fc3c10e022b045bd89f517360fdc61a86750a6a007a0bdc3030cea19b46928200826b34940bf80b5816a158c11940df8e2e19e43a440bd9c8602f42fe40dd8b0a00d206dc53f0386124a06cc07710c1035e19b803481830f9c1d8409781fa337a023c0151179009e33586730c71000600089b701b60c8400081f90c6e05ec211841d0812173c013809719ae33640e781c70b76114c5f78617008e2b1c3358639100e1f92023c24b05a20a142d981990f62035c06c81350c71009e31b85cf02de011c01340978b9e18dc5c4817b0812108c06d83210646172c3d985fd000207e406081cb0c3e200c20e87510cd62b1c12582d1050a1d9c04b83c10b3e16ec2298617026a036406f81988183173c31b8b8901b60c8c190861f100600040fc817b17de374c30c8453018216ec39b859e81b72cbc0004015802a2182013c4530c2d000631b80010642173c0e2400182f6107420f84090b9e18dc5c480270c2e186422980010f6202bc2de816f01b615d43fb863f0cd62b1c1258285015e0ff466c83230bf9036e3388ae5016a092c14240018c6e05ec2e780270c2e115422986190002108c20e841f08122e240d681a70f6e037436c82310c260d2406d81d082df05bc2de40dd839a13bc06c80dd19be074659e81d0834f18dc2e78b8902f6102420f841d0002009c30b8453035a186421181cb0db2073431c866b0cb6069c56382cd1a6a07420d6c78f035a18e438187070aea16f42da81ef0f062be20e6c53b0a6e16d20e5c231197e0a120d6c53d0a7216d2013c63702f61074211841f0b9e2e24013847d018207bc0ff81fd015e0b7c3af87bb0b1a1c2439e83f3035a09440e841ad8b9e0ae416a8235045e1b645f785370d4503060bd83f7008f18dc0d6847d0b9e2e240e587b301820b7c39b8733078216dc2dd853708a61b645f78231008d030631b85cf0b1e03042db85bb0a7214dc22986d904622fba0e5c8090eaa1a920d6cdd909a205be29a85ba8183073c1df85bb08a6011a057c1ef03fe17f2013c63702f6102420e816f083e173c5c481ad0cd618dc2e78b8902f6102420f841d02de06b432c869d0002108c563824b015e1df43c785751bb2009c06081ef039616da060cdd917121024309869d0c3e172c40187b30b3e16dc2da83f308a6011c65f8a6101ba04d2057cb890f621fec0e6859f0bfa02bc19181ff09a2350406041cd83de336402384530b76072e0e783f6835b18e431f81ad100e1fdc19186a50aea270c3a8416f859617a43388a4702de13d442b400182f6107420485cf0c6e2e242208dd30c2e2df418381cb0ce202d4563800104961ecc02341cb8c6e374c2e784410c2e0c1c5be817b0846107420f84091712072c191809704562b1c335863f0c42346c3fb8783050d025e2208617060e2df45c48097131e08042fe8613197e13ac09a40978882185c1838b89008e16cc3db84eb012e14440e687a6839718dc6e985cf0882185c1838b7d02f6108c20e841f08122e240d6866b0cb22b1c16c824b039616cc275813501b614420e5c98f07fa07fc3af41ad8c7218fc31088070fee1e0c352857507f237643e4417b8b9e18dc5c485f70be60944129824b05a619ac339817b035a07f40e586390c2613b40e881d58aa213fa0e8caad10e1072e0ff81ef171217f40e2c3f5061214520d6c5cf0c6e17cc2fb82d307f90676182828482f719c4333892902f6153c240417b990224520bbc6730cd618dc20f8c81021105c632e8723052e1b44127836682db082410c416b89b21302050c0a110e5054e00288be828f257c00188e4824722f402e88cc806b22bc01a81230eb2228a01ac035117104ae0f683c902550506295822102f904e63808ac10cd219bc1b38b9b104217b438785d4826302fc3fe41238262048c45c41358cae32b2098c005115e0fc410e8131113d04ae09581c50b2a0742091c035115d034603880d0823b01dc047410d92460eec3c440fb80d618f207ac13502e5033e2f4835304060dd201bc0570e9100d601a88bb023a157c25e403581ea00d445080cf113e00dc1a2870106ce2e6c11684f90db103d6067889f114a207c07a8569109103d601b80cf113e03ec452810d103e1d9c01a88a1068a03a407a811d819e227c452881f109103d627c85570db21754328872281d7075421640e98e061c142ea40cf97ee00de01b89d7097a22ec5608037806e19a445a80cf10be199c01a88a101d203d4323802910a607743fc40e9806e19a4075403781d2033c01a88a11596229401b86770bd2023c451881f0baa048c3cb885f023a10341c38003169a09f42738138823b03a40678acb114a00dc33b85e9011e228c2a5811c81d303a42af88bb019e217c452881f159600dc7258b4d165a175433b8419083e10a42f785eb09ce22c43ec88a90ece110c1508035114209f4140805708ad048e36b834b069a16bc281411d9c961032067c157043a10346e780cf117503ae01a88a1116a199c07580f59362227a075c2030875033e0ab8753043900de2b48c52806b048c01b80350ea622ea01ac03701ea37bc0758153092a033c09380351152091c45784b91162118c3fc81c304e2302c45a40cf806a22a40758247115e207c067835106ba0d6c44f87f90a5e09c445a40cf806e03d4397803507360e741ec811d116200240e185310092))))) (q (q (q (ReplayFast.packedGroup 6 0x55c56d81bb010e00ec01e800f00ba19ec304405d8dda2b6c0dd8087001e01ec370808f031a1aa406f404981320a9408c8ea502e60d4c1ac86ed0dc20d0c0ab82c5031a023c00288bd00ba0f044668b99070614a409385e300921492162c74b054b0fc40b981ed013204641a983590dce1b8405a82a5031a0a5c3a486b90d6e0d0c3758c7f13960d9c123860312c625fc4908596854b1ef44b38841122a074a0b9c09902320d841ac8172840b081431e417380ca05560be81730a2e055214bc679040b0e8c6e241ed810a046404c81b307563bcc09ac2bd046207b204cc78705fe026410a821306b2081414b890311d62134490813512fd0a5e1ac8353016a094414b89b311dd0a5e1ac83531ad202d2102c2050df20a9213cc8e512ce0996420891502690266109835302a602647438a110e96099205ac8bd016a2352132c157011e063204cc78704ca09e437086eb0526069404c4279852e06343a58787058a085413286e70dd61994109835306b209e217fc08504620c2213cc667092208e43bd827905fe25fc73088d485ff02d46b4830312c50a5e3c382c50dce1bac13286650cce124410a821302ae19f43bd808f120e1f8447e4279917a398447542658d561e1a131c55b1a7219c425b851b0e4615bc12986cd100a17ca0fac1f50ea105de3e48675158103e60bb80f8846f03c408d8b0f0059088600488ee84330854016418d84c6235c0c6840d12120f544b4419184be28ea07ac0f5080906360c6872b130d063613188d7125a21640e0896881b717e422585070016036a086c0fd005902e607980b9021905c624f842b100a1f4c3fa8d390ae9043e0788b6881d31f0c3b940cf95821c0439d8b7b0a6a2062041c36107620ecc1018191031a02ac16a82bd0106093a01fc77f037a172a016c02d1121008e01181e7027900b601f88850f7a00b444d874b113900b60b88303110e206c110802d10922202016c221007e221403b885d005a0e9c07880cf112e39c4130888a805b08843388675112e0d8c01f888500ee21744438725174e03a41d3802d08421e44078810f01a608dc441850b04322d8a11bc03f110a1ef444e8887103605ec25e42218abe05c601f88850f7a12f444e403f807e1d6444d8ac102e108661328810807f199c10c8881044208dc44b84a7007e0de41b9827906ae204201fc219110200fc0908357165500fe01f8041105d08de11086670eb2226c10c88810ce204ec10c8881043e035c440824f007204841ab83708443199c3ac889b0432220411088970ce20cc406b8237022a017c4084237843204ec4404221894e284c1c8881081db01c407642198eb2226c443881b0b2e1d6444d821903ce088442e82370046083a11bc75911360864110885d020a079c0ad8127144208da110c75904423aac0b8c7531139058619e85c2821b05c469c8297021a1d8a02dc2ff02c210d402d87a0864b0be430642cd81e60b3217dc2b91c66005a166c71f055d0b261f8834501850abe3bc8e2701d106b63c181ac833b135c2c04101820221ea0ccc199055d00660ce8618802f006400b423d87660b2419482f90762061c16641a986a60bec19281a9030e0af411e43418b52149219bc8d911ca01dc43141c7838e258a081c4290206285200bc017001e18320e3c1c7120500d6437803480fb01f401a41cd839a00d215dc2bb00690cd652b80348193032401a40b3816600d2199c825006904be097803484ef09dc01a42cb906600d2031c2cb00c50b861708034866330bc01a432b8f1a00d2194c7b5006908961128034864f0fec01a432597c600d218eca5f00690c6e23380348623164c01a430d85961672185c40f00690c2673b8034860f11ac01a43058b5a00d217dc34f00690be672280348103020401a426184c200d217acbc300690bce226803485db0bb401a42f1968600d2177c58300690bae16584c885d30b2c4e442df8596334216cccb900690b56537803485a72d2401a42d18d7600d2166c6b500690b264ea8034827b04f401a42c1971600d215fc2cb155d0af6321803485732fb401a42ad95e600d2150ca9500690a7e5358034853b28f401a429b94b200d2144ca0b00690a1e506803480ff01fc01a428585d200d2141c2eb006909ee1608034810b021401a4275857e00d2139c2cb059109ae179803484d30bd401a408b811600d2044c0890069020e041803484cf1a5c01a425b85e200d2127c2f9006908f64ce8034847319fc01a42358d2200d2119c68f006908c61348034845f096c01a422d84e600d2115c3330069087e1338034843b37b4239410d8cea0a5c074405f94da00d2011c105075e157c5ac802300bd03ee0938145021903d61dd80fb01e908662e0803484070af401a41ff839e11fa0f6c2ef006907a630f87ec831f0d4c4c484f7076d023604a886480fb1c5c1d9818f0de202ac03e808c83c709d401a41db8ac60fd41fe81ff0b621f243278dc683a7076438081d30eee1e0c1fe41d98e0236b41e1865e83af0cfc26f86ca83a314d42b840eb8d1600d2016ccb50e4a1ca45d383a70e06128401680ea802b232c03b8014839b191c5c6401187a600420e5c3410d95071e03b8876838b26fc01a41ad9a721ddc38287e90eb9069e1358034833329cc06340b5917e05fc46088230332349405a4199904622fc460801f097a) (ReplayFast.packedGroup 6 0x314199826a808b1bcc05585a701bd00e6115881d00ca08c4153833504fa03540638935013a029418c83171ba6257c37984bd0e2a0ccc135808500720224113891102aa1c4c3a440418456173c0058041103a019411882a7066a09f41dc893480831bd4117835b051a1ebc6e582bc803718c400c818d00361f6c472401b80ba2e7400c818d122a210438b812f005a006c4b3806d04660eec041403f803e21c44b1804100ca011400c818d007e2394069805d0032063448a8841000a259c4d98193055e12f2020c019031a00fc472822b034a0ac414d824700810176465821f056d011618d881c808326cc465403f837e070c0228111013601ac17783111039007e00c818d003e00863a58966803f258c07488cb0e3a00640c684bd081600b46fc82ed01921c5c1a98e7d0a860ecc40e8581030e020200cc0f30032258c04780e9004203cc054801980ba24540798019003e055c380803f13762ddc05b83bb078200b407581a704560104472405d922a0764079403f90822454079801f0bd221f403c803f00ba1c04067872480bb210448a8019003e21f44728079007e08ac0d380eb02ae0eec02e403f9082245400c801f007e06f43aa403f9082245400c801f007e0fda03cc01903f60fdc472801902ae0eec03c802d016603ac0d3822b008102ce167801880f300644208915093a007a02ec05d00830d6415682fa807f2c840f5803e80430fc4079871d0e5e008200fc0f3119600640ab85e90e022454420864704de1c8c33380290c06182c52186eb003e23942e38c9d008200b409080e31641007e38087250782007c0674019812a0064317805b01e62454420887d11ca002c28380b30776050c11d805300e201e400e40b381e6210448a862f00b621f4472816907ea0fdc18f81e70356207409f84e1047601c4151807983a60a7a02dc8cb04de016c42981ab0d8610ea02dc8cb04de077440e85df005212bc36180d0803303cc38e872f122a21041f8801911ca0f04036801f004316ac02d4019812a17a40798701122a210439181d90cce1c9400c8021019e0d641dd83c50f420734056866080430c7c07987010e461c942518667122a0764420866d0646002c32389e701ca06ac5bd8739103a0eec0bb869b027e156c69281d705ba00b40108148803303cc38087230e4a128c48a81d9012a21041fa83fd078a006446582f51bae19b4059802c803303cc1fa83c507fa1c043918725094624540ec80951082006433680790167156c0fa407981e61c043918095003219b41fa83bb07fa1c942518915108202cc07e8d250a6e002c03c88c90f4e014c00e893481fb1c0439281db0fc502ce2d881d0803303cc1fe81e70e021c942a780b301e60fd41fe87010e4a24540ec872306f617a4420855b032e1e0440c86d5068e1ecc00c8078816702cc01640f392ce0f444b380f3000a232a079c0f3139a26ec04a40f3829a259a02dc4bd031a0f444b3870113ca232c1a984bd031a088c4658157021a00b40f884bd031a210459083fd078223940798935056a016a079c3d112ce12f40c6870111960d4426c80f3011e03f4392410d819215dc25f81a9002d03f62a780c9005a07c459083fd07760c7c325821f05960ae4365841b04b503ce38089150bd2191401481e30c060c1c39282d902661b8c067843312220eec3d240e980ee245407481fd18ba0b32074c15707de03a41b48195021903a66bc80770da22a9c391854f0cde03a41b780fd0ae214cc391836f01fa00b407886671ad2055c11582ed04ee0c92074c6d10e462a9c1a38d791ad203cc12a836502ba1c7c2e48535097a06340ec8b7b01d21d520cac19500ee0d9c10a870100f508566bc87250e4619bc2f6870f0ae107b60f682058ea6063208ac1151cdd07b620681e99b9e258a0e5c7ef05be292a0bec1bb005905ce0f484d2829725c400188ee81f713740e540998af200b2043c101120d018607f80fd1195017624e802c807708442938734806b240c08e89628063174433585f4801f0d7c1b0800f103a00ec0c680310f7a210a018c36106be003c01d818d006201741a98831103a08543e78407068617c41f8814b00690176241848f091a229c3ac832e807700c425e403585c204f2018c36106be003c40e835306c20d7c007883106b222243e78407006200ec0c68003102a00d443e8842806b0d4c1b0835f001e20c4209848d06b2222437686e1042600d407d83d3068100ee1b0835f001e1f3c203835310621d2c0e088a680630d4c1b0835f001e20c43e78407068617c400288a6801f003c3ac803b001e0d4c0a9400f807605cc04c811906a600c4007805d040a012202ec119013205cc018800f00760d4c7238049917e3964483400f8dda2b6c0dd8087001d00c608c809902e601240c6817d1b4a018402e811901321b9c37580310cc905f60308119013207b4018c3ab0a3e06cc1ee803102f907b601d89070232026410283a90f11018608c809902e6012424884870b0216ac10281b5030e1e2202ec35f03da0afc08c809900760d4c1a1805d00c2081414b40618922121c08c80611c5e160441642978d0a0c3c202405d91e620ac45f89070be223f2024c6e70dc20a5c35487488077055c024803b011e01ea01dc049007615dc25f805d001d01ee25e818c80bb09c45d9403b8dda05cc04c81190dd6)) (q (ReplayFast.packedGroup 6 0x133403a414d86c20d7c418407780ee011a0a0c03711fd04ce10183b0825f002443d890f0c5504860908b6e81770d6414880bb1bcd049600488ef135a03c40388141000625c42948179024e2db413e8386810325fc006890710aa04940408367013e2b841a2822110f50206483892910aa094412a824d01ae04bc1a2834911de1dc40048081079e0a443ee887b080a083c0448132825f04bc483414980fe021431e82f1114e0d8405987a2825f094449f8247025e259a0a1c07f0c7904ce12880d7048e24fc32582a904fa04cc079840507760f6448f88ee826709f449f8765030a0a4c47785cf0c36000c221412f81ae2dbc3ce887a824b25fc006890712ce0b9420f8d5310f63534078810b0012094406788ef01ae03d2090c3450f8223ba08fc04b081a241a04ac0370129029649f897f12ce18dc20f8cb6802f005c5e5401189220294139801080eb19cc2b28075083a1292013c5fd0ea2009c64c411d8a52014a060c07f005901e613a8079017e0eda04cc0c10131046e69988648233022c127411780420edc1d9831301aa02b405582bd00dd044e06f80c91085026604c8bca8197038c0658842805b06dc0164111836a00b2086c209005903f625f802c81ef15dc01640f3840e00b203fc07f005903a60d8802c810b021401640e3823200b206fc11f0059034610b802c819f084c01640cb822600b2064c1170059031608d802c8117022c01640c18afe00b205fc18b005902f60c3802c816f068c01640b3831200b2028c72f00a102c63a4818c815f0f9c0c640ad87d20632054c3eb0319028e1f6818c80af015c0c6409d87ca063204dc1bf0319024e37a818c812318b405e408f8e22063a044c0370335020e27281d481030f3c065407d84860c3203cc35f0655018e323816880bf09bc068405d8c8e059a02dc6450265013e07581cc809b0d44302400d823a0032025c7bd0019011e00688fc807f0f44483403b82da00b201cc761031900de03b800c8037004c1e840198c76082c3534015809601345b688268027003401c800f8036003400c8d63005a004c03b887b10aa24a400a85730f7a2a640c6800f006e00ec477403799b200da01dc6f507ca0c04005401580260064006807710f6358c00a802c80370064009803b0035007e1d281348037003403b887b1ac600b400f80158f7a0bb474a800f031a29fc097801b114e1e1c04280150375007e4948855001a15cc3de8a99003e23bc0ff80379366078401f8846803f29fc0c6807710f616246b1802d0dea0f942558459006e1a6c35786b90d7a1e1c0f2804712fe05a43ed801e808f18c400081f7072a24fc20c843f043900ee002801880731d2c3de818c803f06ac4534019802623543a580a2802b1e1c0428ef3036602ac15e818b033a23ea009c00d0abe32043de87251a4a0c0c5d38aa70e06128400986390f96005400c809101262b9c1e640198abe32040e04015801a157c3928703190234941818ba7094218840098823002a22f466c83bd0eba1e0c34a861e8027157c03b87251a4a0c0c5d386d10e060e9c20484a107ee0fd431c81ef0f2a004c6818019009e205c63f8ba30015006603b81c1008d004e573838105fa02ba006c01306a62cac00640138026232c0068019031a001401d801f01d608ac176832905f2207200fc8cb000a00e4472896704ca007a01dc039003e003413c81a68027210448a8013003e00e447288cb005a0d140068b2f136e33644d889b3063e0ef424480f7020e091c01f803b0c6a1e8449a80eb060a02b403888f50512011606a826a807f36c40d7403b8072239400f88cb005a26cc4d8810701ee26dc5978841122a004c00c818d0e2e00342f481630bae0a0430c869b007600144b3403b8776007c0fc803911ca003400c818d122a21042b387570e5202fc33385b9039a1d8201cc359003e00640c68039063e0cfc5408d3510e100e601d800d003206341f283590e2e007c01c8689007e21c43a58967008a102c0d3823d005900fe32387db02d206ac40e403b803206341f283590e2e1bd400f800d0922177433d86a90cca12ac13d874b008a21c433088c9013615f201cc00d0c8e00640c683e50e2e1bd4488874b007e1d24357803900760114438816903561bc2022c01900c6063201cc3e506b200e403e404190e235ac465403f803206341f283590dea1d04517403b8032072c0c64039834e0d6413a81a0802700640c684bd001a004c02a8019031a245442085a305e6153413e88e500720c8c3a5896700c621c43ab891f00b500e600c818d122a21043a5896702fe06b41fe40218e2e0632006c021001a00640c6803904f212f201cc019005f1d2c0c64021801a00640c68021001621c43a58062804300640c68507004215340e1845f0dd602c2010c963001a00640c689150c62007c00080210ce21ee457284b71a4a098c0178170803f006403d401b84060302006c963003e21c401f83f10c6200640c6801b008208ac2e78039045e0cd449a82ed0e2e09d41af804512be1bcc006809d05160f9c357803a808b0d7c38b85cf1ba620f413e869b054e091403586dd0cf200ee0ac80de801b08bc115800d0d36186413e86b90551003613a8019031a00340358044801b08ac11782b1001a00b401d81250d7e017a01dc019031a1bcc115803b0e2e011473681550b4a) (ReplayFast.packedGroup 6 0x1c3409980e90e5901de3d68759127e098446a407580ea00040068035011e057403b810500ce030c0b08631000a0202047c15d001238ea03ac02100020034507803506f6005403a802b0cce057404782e5014900ae01a86370042203c015408f806a0dec00a852f048e2c54010815d019e10140a1824e80eb01d41a28b6f00ef001443d40758002003404f803508f601c43258699000a02ba028cdf10671010e0558203076900c618a8050804300d40668021004f0004006840d007d00860188021021200d2010c02100ea011c010c03100ce00c40008d830086029402180310042000401a833d001220fc3ac8855125223bc0138003127e25c432580710a5229cc08a86ac808700c4021806781fe07cc1634031816200c47298020806300c40108a1b033d00c63ac802100020034483809700621a0c0614031808e00d40188077048e092c1298b690002000c47f8035025620ac47980f10226309c12c806711ee393433580ac80ef00c40008035000623fc72980f10226019c64888f6806300c47358031006a000400188ff06f62b1c333835309020ddc04c8dfb09e602cc6cd80ef011e385c0ef82e2806300d4000863100ee173c095882b11e603c40898c2704520d5401882530e2202b4383869d0e760eec1d8866b056610da018c0350062040c056c63f0fce1e7c0c080e0812f010c04b80a58eb221ea04bc02100861d640628b9106f1010e000800d00421a840464021800200d4010809707a2010a04bc0b1016e029401080ad012e00d205bc0b100420004006803f014a00241e880e68043000401a8a47016e029401080919b060002010c001001a029401080910eb202a642a8929011221ea048c8f3105602240464021814a00846b180758eb2259a010c001001a029401a825111e620ac054802100ea353c1b3836f091600c43688347020e1754309858d0aaa0242054c0350c6202a2071c0bb0099029601a80a5019b19c45608000814b029405bc001001a22fc3ac88d480ef15743398076814b0294058c001148e00d2052c0a500020034071809f0f82030a052c0350c620294000825101621d6404040b1800202345708046815f215400080350a5e049449f40a9800200340d280e311b2070c0c180cc814b027c00482c9139600d204fc001001a057204dc13b0192037c18e881c81072764438406d816e0ed202bc093025d01360798162807300244724001840a0002013c56101f10006000807b006a02bc036802f0212241a010cd63013d000601c807b020202bc03681f9006a020c01780a50002069402b80210cce19cc338866b10aa24a4597831f06420c8c36589b7099616ec0b781cf0ea10086000809b0c6e07e45978321064601d44db880f1b7e0eec42a887b009a23bc01083bf016216242db85bb0aaa08040138031084604c2052c93f081621aa041c03900f600d408080af00da07e4041811d034a015c05480a50cce19cc338866b10aa24a447783fd063e1b2c10084cb02dd02a604d835109f6181405480a30419029602380af00f6158401a806d020200e4041830301490476000893f021319c46df40838106026c0d280570c4a1d32041c001039100e603d803500da00bc041803500f601b40578101005e192c22881f900e2011c2b080390ce619c433588550212026c27d88ef0b7a0ff41fb83bf023900e6038864b03f215840ac809b00ae00e208ec321064605ca01cc9b7077627cc0108038821315842e78631171232042de81090996106408e41598c6232dc20c85bd09960472098c24b08b617140af411d88f20474239410f95420662057c02f015d0406009807a815f01b403d8035015e043c041c0830201043e03d80af04fe003a057c06d00f600d448380838ce202ba036c02f00d900ae20f8083196e15740154079824e189a03bc425196d01b603c807700da21ec03c807b006a011c007821f02b2098449f810f161d01b603c807b006a011c00780af0cce19a4337821f045639cc036855f190207e459785bd1a4a04c2057c303008d01e603d8035120e01e40574135868a092203cc07b008e0bdc0238a0f004601e445f41339c5636341bb40af90ca011c483855f022209840574111917e241c479882b03810276064809c81fb0304615817c81cf23bc5e9896681c735cc01a40a981260a4405440af9ce223da036c24f00fe0d4c0364079827601e408940ad87a221ea04ec0df0c1900ae20f86371c9a17ec2f98c990056174c16186930f52095a03cc02100f101b605780ad015500d64b1813311a205dc4bf8a6712c604cc468817712fe00d4490884d0b2d00d60368133002600d2036c90302ee07b44bf403582ce00dc43b83f1006a01b410c802105e2038c04e80fc81c7039c071880a81fb04440be80b302d9027607b80fd1c3a0b5413d880b076a021405e813480db0eec1f8803502662344490884d013a01b447541778eb2240c099801a81eb033c08880bd0c7603d203cc35f00f10466133811882e302fc060802d0c7a0a141da413382e225fc0998759120505c60998903081a07a40998205120502be1a980ae82db021440541698f4602f40554167881a240a0b1c0d1015504ce1f881c71402284c136825d101502a60548398815b00840568162815f0084057813282c702f41d9415d800a241a0acc0c506f105561ab8bbc80eb))) (q (q (ReplayFast.packedGroup 6 0xaac06382df1c7d00b605f871b092201d4048828b06be05a419d806f05be0eda006c073005a0034001807501ae04ac02182c1061235fc06382ab00de01a443a88a6805b007c06b812b0086000c03a80c50dba1b8c375802d017e016200fc133003e259c43888cb1082245405c8072803f000c42089151196259c43880b900ea035c09580431026007c2a785810a8a01543758059876e1e8c06a806e80ab000c09580750212026c37486670e4e045a00fc0431026015436e86eb003e00b2021c12b00ea08d4050401f817e010c1d98059003d0156095807501de02b404d807700862442016c6e30dd6023c16d4003800600b402a8078805b02ac016801b117e0014016c00300aa00b4001807986a2060c0e180db151a03f460a402d800600b402ac151026900b6016807b0156011c01980870026046a020cd63005500b604a802d0156011c4838a67117d00b60208095000602ac0238907117e0124479882b0b2e01540e18119034a00b4095810d0c820aa202ac003008e02341ac81c30232015407e869b087e05046ee8ba3077601e2055c7c10005010600187c1015500ae02089668007000c1e8802a813b0274089406d86ae0324185402b800601ec001811f00da00aa05ec085018100ae001802b00f5029e46c88f31056029a019c0d9117d00ae0158047006602d402588d911e620ac48380a7868a17c2016c13d057a02f40168137050604a2015c40d0007000c05380dc8007037400181a500fe03b40d2802b00fe02b408a8a13051e20fc20840ed808e00ac062808681bb000c06e80e18026054a06ec0030026236445f8345105623cc023802b120e17c40d2812b018b02b404d84190cce157c5d286c0815f02dc7298a1b06ae031420840a180ee025a001c2050142000c053c02b014d000e05780a10026236400188ff0372040405480a5108613cc1b08124815f1d64050c0a1015e012c48340af815602bc02340ab808e003c48388f3105622fc380859701da1b02050c0a10156051c0a580af8abe052439340ab814202ac05781b90056038406e40af8156199c0dc80a100561c04360809f015e2444070c4f10e360d4c37740ab8286028605080ab1b4a0372055c0ab01c2259c47788d51ac6033c0d280e99c8e0eec31e891f04fa26f2070c50f1b9e23941a28d8317360da42a780f101e902ae05580e112ce21ec47788d5020a053c4d640e19b9e034648a884102b2232a055c0a1024e199c11a823902aa1f8448840a1814202ac33380e901c206e4174833d01a103a604280aa81c3051c3f0814a8157028405581471b9e052a055c4f10156121401581a501d103460d2810708d20382055c02b0a5204b4224821b01fa0a5418c81451bda3cb405540a18142199c0688ac112ce048443d40d191961f8446a4043817e05c406880f30c7a010a050c12701f202820acc597017221c2050c0a102463bf400a80b9029503e638d81b9005613c437780f9014a1ba2060c0c1026e093a0aac235047231aa0a7c24701f10526333814380fe03e2050c0a110c502e669280b881db199c09340db8306036a000c0ed000104e63ef800080b7016c0004135829e0002099c61d000104c60c880008257069c0004129864e0002027c04f0001049e112800081b7036c000406380c6000202fc05f000104960b28000823b3bc400041198252000202ec05d00010456414800082130df4000410783560002081c587000104063e8800080ab17e4000402b80aa0002012c02b004903f614c800081cb039400040f98876000203ec07d000103be183800081d70c1400040e98c020002071c947000100a6014800081c3131c00040dd95920002066cdab0001031658c8000814f029c00040c181ba000205bcb2b000102c614f8000815f19ec00040ad8c0e0002054c25f000102961388000813f1a24000409b8c06000204bc60b000102462ef8000811f1774000408b838a0002042c0eb0001020e323800081031a1c000407f84de000203bc42f000101d6324800080db20e4000403385e60002015c5e9000100866c180a8800300ac01989670042024400040218066011c0198915004200ae38e802b000100d66148a70804301b4010803502ae01ce1e780e305a501b6010803300da026c465406d8066259c420807511c9007e31e83d3003d016607980d105a218f4055820300da09a201ac03310e201cc00040338066000200fc07f0182007c07e4001800210340234027845a037c1bb400d811601da000c001004e0214006840d117e02040108035141e04f40f382190076023408282e511ee192c5ac815b00b2049c047835905220a841f08082811f22fc19b869913590216000800d081a0204010821f1b39020e36d83a081031034000800d007e0004655804680ef35fc0a44075800200d41a2813880e700840198047000200ac3808157007201cc4658b77010501ce000891510821c0401a8073048224d2039c001001a00d43258071026900ce0158dcf000100ae01589670eb2011a015c001001a01d40108035141e00cc228807701021d6442a887b11aa00ac6f1813b043e199c0cf80df049e096c11f807f00e60a1a03bc021006a1eb43ac88d5046e04ea019c02100ee02043ac893f11aa192c09d821f053a00cc0aa8370810300845078001120e22fc0468233043e093c0338119010a) (ReplayFast.packedGroup 5 0x2a3419b400f800a006c007800c80231bac08440058012001403d400d801201ea002c001001221940068047000a0bdc483808101fe020c008807f012e106450440118002011c0048865001a00146b188be800b00040418005188a01fc48380c50dd6009a002c001117e0044002400d8002003443280eb0832011c07f8a090a0a15b401f400d80022194023808301d6005420c8ab7117d00260008095001a00fc0238cab00020024041801500ba01fc00680470032005c04f802906a602741bb401981ee01fc1a9871b017e0ddc1db83b301e201f41dd80ad1b02270200ac01f01150036000800d010e0254023808d0012017403380010e22026408e400d8002373c0234009800202340238095006623cc4158009007e299c2cb8001010a00fc095822b027a096c101803a80130034002c005001100360068011800223cc41580b9117d003611580228013000401b8906800304cc20682050eb2003400080091e42373c4778d63019e020c074400d802a00340108010802b000400683ef002a00942cb8d6310f60b245b7400d9e4200063ac800d0002002419e896710822454465887101720062006c75912ce232c6c18025001a0342012c00101ae006609580830179003619e8083019e0fc40618e470776247c13e8b9d055100063ac840d004a0004015801912e2003446a8bb512cd00ae0128001004a00240068019005622f447388e502162942015c00d003208140918bd3028d0066012802b0032002446a80e7001900ae012802b003314a4038801900bd00ae1028dcf119600e44d9833d10a100960998025005621ec4b888d512522154006845d11de022402b402b801a0094015802d10c221cc6c28a50805b159c6b58061165a2332012c02d10f6010449488550a0e003401a80248083235402086fb025e0032020c00d10f624a442a8507004b23bc0128966806b0d4403a807f00a100b6099802d001a159c03a802b006a36146b5833d01ca0334434835d06722fe46f840358df621840f980ff006900b600685070082230441188611196009445e400d881a003400480cf000601d40388e47067a043a006c00d01c601d403f80af016e1bac056402786ee031406480df0271007e03686eb0122009c20b400d801a00461e780bb009a391a006c00d003e00b4123801110f6235443688ee80230294054801100ea157c6408043106205340598055179e0bac37186ff144a040a02ac7191c7a0eb40b483b7057e03ea016c02d05ce21ea016c55f190200b4021c01502b100b6008805b00ea2f3c04780c480230ba400880a9014a1232008c003017e0ba42488075005a0044246863b00d2)) (q (ReplayFast.packedGroup 3 0x41c19686f9042220ea008c00d0002001448380070106002c03185071b9e210c0498065020e1be419f80a31aba1984008852c800f001c009c013009601ea003c001000e02d4483800d0002029c003c007000a020c11580eb00c60aec20840078002001c00ac0e107a1001e001800500020214041812b045603ac0078015082205ac365807b002e01c4295801d0262014c10881750a32012c0248006802f000c09b843904d6121c0184015800a000c0958065007a0114155400f801a00040098110801b0004023400982ae00160008009000a00bc0434005801a00040028037102e219c023800f0abe0e9c078813b02f6) (q (ReplayFast.packedGroup 2 0x241c4798f350b322e8c68082d6802f000400688bf014e0034002822b027a299c10c4011801a0014115804f016204f403589de801f00340008110800f000400a8013000200340028011001e241c0038063019615b45cd807a8023000445f88d90bca001e00080150026001c0088001000a020c031884300ca) (ReplayFast.packedGroup 1 0x4cc00080150026000c0008005120e22fc00380d3001e005c09f835d0016141c029801d11ee004403d800100060034004844106f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2480437 : (runProg 6 (evenMask 217) (s2480437,get4 s2480437 0) p2480437).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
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
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h28 h30 h44 h56 h58 h59 h60 h64 h84 h92 h93 h94 h106 h120 h122 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480437 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,(R u1 Z5 1),(R u1 Z5 1)⟩,Z779,(R u128 Z1642 128),(R Z2588 u122 122)⟩,⟨⟨Z288,Z3962,Z288,Z288⟩,Z932,(R u101 Z1889 101),Z2784⟩,⟨⟨Z454,Z4072,Z454,Z454⟩,(R u7 Z1139 7),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z3106 57)⟩,⟨⟨(R (R Z623 u5 5) u29 29),Z4157,(R (R Z623 u5 5) u29 29),(R (R Z623 u5 5) u29 29)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2376 u106 106),Z3382⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3902,(R u1 Z37 1),(R u1 Z37 1)⟩,Z803,Z1727,Z2639⟩,⟨⟨(R u71 Z327 71),Z4000,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u84 Z1002 84),(R u37 Z1911 37),Z2824⟩,⟨⟨(R Z488 u106 106),Z4091,(R Z488 u106 106),(R Z488 u106 106)⟩,Z1184,Z2220,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z679,Z1393,Z2414,Z3469⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3921 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u65 Z854 65),Z1773,(R u120 (R u84 Z2680 84) 120)⟩,⟨⟨(R Z360 u136 136),Z4020,(R Z360 u136 136),(R Z360 u136 136)⟩,(R u93 Z1058 93),(R u37 (R u7 Z1974 7) 37),(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨Z523,Z4113,Z523,Z523⟩,(R u120 Z1228 120),(R u101 Z2304 101),(R u128 Z3245 128)⟩,⟨(R u7 Z713 7),Z1560,(R u128 Z2467 128),Z3545⟩⟩,⟨⟨⟨Z178,Z3942,Z178,Z178⟩,Z895,(R (R Z1839 u44 44) u164 164),(R u101 Z2745 101)⟩,⟨⟨(R Z410 u137 137),Z4039,(R Z410 u137 137),(R Z410 u137 137)⟩,Z1105,Z2064,(R u121 Z2938 121)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R Z4133 u106 106),(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R u121 (R u93 Z1280 93) 121),Z2342,Z3317⟩,⟨(R u71 Z749 71),(R u93 Z1590 93),(R u121 Z2525 121),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3821,(R u65 Z19 65),(R u65 Z19 65)⟩,Z788,(R u37 (R u1 Z1666 1) 37),(R Z2592 u122 122)⟩,⟨⟨Z292,Z3967,Z292,Z292⟩,(R Z942 u20 20),(R u101 Z1895 101),(R u120 Z2791 120)⟩,⟨⟨Z458,Z4078,Z458,Z458⟩,(R u7 Z1149 7),Z2185,(R u57 Z3117 57)⟩,⟨(R u93 Z631 93),Z1378,Z2382,Z3388⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3906,(R u1 Z42 1),(R u1 Z42 1)⟩,Z811,Z1732,Z2644⟩,⟨⟨(R u71 Z332 71),Z4005,(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R u84 Z1018 84) u92 92),(R u101 Z1933 101),(R u120 Z2834 120)⟩,⟨⟨Z496,Z4099,Z496,Z496⟩,Z1210,Z2258,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z687,(R u93 Z1489 93),Z2430,Z3488⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3925,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z869,Z1799,(R u84 Z2689 84)⟩,⟨⟨(R u71 Z366 71),Z4024,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1072 u69 69),(R u101 (R u71 Z2000 71) 101),(R u128 (R u120 Z2903 120) 128)⟩,⟨⟨Z531,Z4117,Z531,Z531⟩,(R u57 Z1245 57),(R u101 Z2317 101),Z3263⟩,⟨(R u7 Z720 7),Z1572,(R u128 Z2478 128),Z3560⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3947,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u84 Z902 84),(R (R Z1844 u44 44) u164 164),Z2758⟩,⟨⟨(R u65 Z422 65),Z4043,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1112,(R u57 Z2076 57),(R u121 Z2942 121)⟩,⟨⟨Z577,(R Z4139 u106 106),Z577,Z577⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2346,Z3322⟩,⟨Z761,(R u93 Z1595 93),Z2541,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,Z795,(R u101 (R u65 Z1692 65) 101),Z2606⟩,⟨⟨(R u7 Z311 7),(R Z3971 u106 106),(R u7 Z311 7),(R u7 Z311 7)⟩,(R u84 Z948 84),(R u101 Z1901 101),(R u120 Z2795 120)⟩,⟨⟨Z462,Z4083,Z462,Z462⟩,(R u71 Z1167 71),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 (R u93 Z3138 93) 121)⟩,⟨(R u93 Z644 93),Z1385,Z2388,Z3415⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3912,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u1 Z825 1),Z1751,(R u60 Z2649 60)⟩,⟨⟨(R u7 Z337 7),Z4009,(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R u84 Z1022 84) u92 92),(R u101 Z1938 101),Z2843⟩,⟨⟨Z505,Z4103,Z505,Z505⟩,(R u84 Z1220 84),(R (R Z2275 u106 106) u124 124),Z3225⟩,⟨Z696,(R (R u93 Z1495 93) u94 94),Z2439,Z3500⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3929,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z882,Z1818,(R u37 Z2706 37)⟩,⟨⟨Z386,Z4028,Z386,Z386⟩,Z1088,Z2029,(R u57 Z2925 57)⟩,⟨⟨Z540,Z4121,Z540,Z540⟩,(R u121 Z1265 121),Z2330,(R u128 (R u120 Z3298 120) 128)⟩,⟨(R Z728 u143 143),(R u93 Z1581 93),(R u57 Z2493 57),Z3632⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z3951 u106 106),(R u84 Z187 84),(R u84 Z187 84)⟩,(R u84 Z906 84),Z1866,Z2771⟩,⟨⟨Z440,Z4049,Z440,Z440⟩,(R Z1124 u94 94),(R u121 Z2102 121),(R u121 Z3036 121)⟩,⟨⟨Z585,Z4145,Z585,Z585⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2351,Z3327⟩,⟨Z770,Z1606,Z2560,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3896,(R u65 Z33 65),(R u65 Z33 65)⟩,Z799,Z1712,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u71 Z319 71),Z3975,(R u71 Z319 71),(R u71 Z319 71)⟩,Z969,(R u37 Z1907 37),Z2804⟩,⟨⟨Z477,Z4087,Z477,Z477⟩,(R u71 Z1174 71),Z2214,(R u121 (R u93 Z3149 93) 121)⟩,⟨(R (R Z673 u30 30) u142 142),(R Z1389 u92 92),Z2401,Z3427⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3916,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u65 Z840 65),(R Z1760 u106 106),(R u120 Z2674 120)⟩,⟨⟨(R u7 Z341 7),Z4015,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1049 u5 5) u29 29),Z1958,(R u128 (R u120 Z2890 120) 128)⟩,⟨⟨Z515,Z4107,Z515,Z515⟩,(R u120 Z1224 120),(R u37 Z2284 37),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z703 u94 94),(R u93 Z1499 93),(R (R Z2459 u64 64) u176 176),Z3506⟩⟩,⟨⟨⟨Z141,Z3937,Z141,Z141⟩,(R Z887 u20 20),Z1830,(R u37 Z2716 37)⟩,⟨⟨(R u1 Z396 1),Z4035,(R u1 Z396 1),(R u1 Z396 1)⟩,(R (R Z1100 u30 30) u150 150),(R u120 Z2054 120),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z547,Z4129,Z547,Z547⟩,(R u121 (R u93 Z1274 93) 121),Z2336,(R u128 (R u120 Z3305 120) 128)⟩,⟨(R u71 Z742 71),Z1585,(R u57 Z2506 57),Z3645⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3955,(R Z270 u5 5),(R Z270 u5 5)⟩,Z910,Z1870,(R Z2777 u56 56)⟩,⟨⟨Z447,Z4068,Z447,Z447⟩,(R Z1128 u94 94),Z2124,(R u121 Z3040 121)⟩,⟨⟨(R Z596 u92 92),Z4151,(R Z596 u92 92),(R Z596 u92 92)⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2365,Z3359⟩,⟨Z774,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R Z2566 u58 58) u178 178),Z3750⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3757,(R u1 Z6 1),(R u1 Z6 1)⟩,Z780,(R u128 Z1652 128),(R Z2589 u122 122)⟩,⟨⟨Z289,Z3963,Z289,Z289⟩,Z935,(R u101 Z1890 101),Z2786⟩,⟨⟨Z455,Z4073,Z455,Z455⟩,(R u7 Z1143 7),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3110 57)⟩,⟨⟨(R (R Z625 u5 5) u29 29),Z4160,(R (R Z625 u5 5) u29 29),(R (R Z625 u5 5) u29 29)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2378 u106 106),Z3384⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3903,(R u1 Z38 1),(R u1 Z38 1)⟩,Z804,Z1728,Z2641⟩,⟨⟨(R u71 Z328 71),Z4002,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u84 Z1006 84),(R u37 Z1913 37),(R Z2829 u56 56)⟩,⟨⟨(R Z490 u106 106),Z4092,(R Z490 u106 106),(R Z490 u106 106)⟩,Z1196,Z2221,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z680,(R u93 Z1485 93),Z2415,Z3470⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3922 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u65 Z856 65),Z1787,(R u84 Z2683 84)⟩,⟨⟨(R u71 Z361 71),Z4021,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u93 Z1060 93),(R u101 (R u71 Z1988 71) 101),(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨Z525,(R Z4114 u106 106),Z525,Z525⟩,Z1235,(R u101 Z2310 101),(R u128 Z3246 128)⟩,⟨(R u7 Z714 7),Z1562,(R u128 Z2469 128),Z3548⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3943,(R u84 Z179 84),(R u84 Z179 84)⟩,Z897,(R (R Z1840 u44 44) u164 164),(R u101 Z2746 101)⟩,⟨⟨(R u65 Z415 65),Z4040,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1106,(R u57 Z2067 57),(R u121 Z2939 121)⟩,⟨⟨Z573,(R Z4134 u106 106),Z573,Z573⟩,Z1288,Z2343,Z3318⟩,⟨(R u71 Z751 71),(R u93 Z1591 93),(R u121 Z2529 121),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,Z790,(R u37 (R u1 Z1672 1) 37),(R Z2593 u122 122)⟩,⟨⟨Z293,Z3968,Z293,Z293⟩,(R u84 Z944 84),(R u101 Z1896 101),(R u120 Z2792 120)⟩,⟨⟨Z459,Z4079,Z459,Z459⟩,(R u71 Z1161 71),Z2188,(R u121 Z3132 121)⟩,⟨(R u93 Z635 93),Z1379,Z2383,Z3390⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3909,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u1 Z814 1),Z1734,Z2645⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4006,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u84 Z1019 84),(R u101 Z1934 101),(R u120 Z2836 120)⟩,⟨⟨Z499,Z4100,Z499,Z499⟩,(R u84 Z1213 84),Z2267,(R u128 Z3186 128)⟩,⟨Z689,(R u93 Z1490 93),Z2432,Z3493⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3926,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z871,Z1813,(R u120 (R u84 Z2692 84) 120)⟩,⟨⟨(R u71 Z368 71),(R Z4025 u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1076,Z2011,(R u120 Z2908 120)⟩,⟨⟨Z532,Z4118,Z532,Z532⟩,(R u57 Z1250 57),(R u101 Z2320 101),(R u128 (R u120 Z3292 120) 128)⟩,⟨(R u7 Z722 7),(R Z1574 u29 29),Z2483,Z3608⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3948,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u84 Z903 84),Z1852,Z2760⟩,⟨⟨(R u65 Z424 65),Z4044,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1118,(R u57 Z2080 57),(R u121 Z2943 121)⟩,⟨⟨Z579,Z4140,Z579,Z579⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2347,Z3323⟩,⟨Z764,Z1597,Z2547,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,Z796,(R u101 (R u65 Z1698 65) 101),Z2607⟩,⟨⟨(R u7 Z312 7),Z3972,(R u7 Z312 7),(R u7 Z312 7)⟩,(R u84 Z950 84),(R u101 (R Z1904 u69 69) 101),Z2796⟩,⟨⟨Z467,Z4084,Z467,Z467⟩,(R u71 Z1169 71),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3142 121)⟩,⟨(R Z647 u69 69),Z1386,Z2389,Z3417⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3913,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u1 Z827 1),Z1754,Z2650⟩,⟨⟨(R u7 Z338 7),Z4010,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1023,(R u101 Z1939 101),Z2850⟩,⟨⟨Z509,Z4104,Z509,Z509⟩,(R u120 (R u84 Z1221 84) 120),Z2276,Z3226⟩,⟨(R Z699 u94 94),(R (R u93 Z1496 93) u94 94),Z2450,Z3501⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3930,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z883,Z1819,(R u37 Z2710 37)⟩,⟨⟨Z387,Z4029,Z387,Z387⟩,Z1089,(R Z2034 u56 56),(R u57 Z2926 57)⟩,⟨⟨Z541,Z4122,Z541,Z541⟩,(R u121 (R u93 Z1268 93) 121),Z2332,(R u128 (R u120 Z3299 120) 128)⟩,⟨(R u71 Z733 71),(R u93 Z1582 93),(R u57 Z2497 57),Z3635⟩⟩,⟨⟨⟨Z189,Z3952,Z189,Z189⟩,Z907,Z1867,Z2772⟩,⟨⟨Z443,Z4065,Z443,Z443⟩,Z1125,(R u121 Z2106 121),(R u121 Z3037 121)⟩,⟨⟨(R Z593 u92 92),Z4146,(R Z593 u92 92),(R Z593 u92 92)⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2353,Z3328⟩,⟨Z771,Z1614,(R (R Z2562 u58 58) u178 178),Z3743⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3897,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z800,Z1723,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u71 Z320 71),Z3978,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u84 Z997 84),(R u37 Z1908 37),Z2806⟩,⟨⟨Z478,Z4088,Z478,Z478⟩,(R u71 Z1175 71),Z2217,(R u121 (R u93 Z3150 93) 121)⟩,⟨(R Z674 u142 142),(R Z1390 u92 92),Z2404,Z3430⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3918,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u65 Z843 65),(R Z1762 u106 106),Z2676⟩,⟨⟨(R u7 Z342 7),Z4016,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1050,(R u37 (R u7 Z1962 7) 37),(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨Z519,Z4108,Z519,Z519⟩,(R u84 Z1225 84),(R u37 Z2287 37),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z704 u94 94),Z1553,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3519⟩⟩,⟨⟨⟨Z159,Z3938,Z159,Z159⟩,(R u84 Z891 84),Z1831,(R Z2722 u181 181)⟩,⟨⟨(R u1 Z401 1),Z4036,(R u1 Z401 1),(R u1 Z401 1)⟩,(R (R Z1101 u30 30) u150 150),Z2055,(R u121 Z2935 121)⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4130,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,(R u121 Z1276 121),Z2339,(R u128 Z3306 128)⟩,⟨(R u71 Z745 71),Z1586,(R u121 Z2516 121),Z3647⟩⟩,⟨⟨⟨Z284,Z3958,Z284,Z284⟩,Z915,(R u37 Z1876 37),(R u120 Z2780 120)⟩,⟨⟨Z450,Z4069,Z450,Z450⟩,Z1129,Z2126,(R u121 Z3041 121)⟩,⟨⟨(R Z597 u92 92),Z4152,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1341,Z2370,Z3372⟩,⟨Z775,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2567 u58 58) u178 178),Z3752⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3816,(R u1 Z15 1),(R u1 Z15 1)⟩,Z785,(R (R Z1653 u92 92) u94 94),Z2590⟩,⟨⟨Z290,Z3965,Z290,Z290⟩,(R Z938 u20 20),(R u101 Z1891 101),Z2788⟩,⟨⟨Z456,Z4074,Z456,Z456⟩,(R u7 Z1146 7),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z3111 57)⟩,⟨⟨Z626,Z4161,Z626,Z626⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2380 u106 106),Z3385⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3904,(R u1 Z39 1),(R u1 Z39 1)⟩,Z806,Z1729,Z2642⟩,⟨⟨(R u71 Z330 71),Z4003,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u84 Z1008 84),(R Z1931 u166 166),(R Z2830 u56 56)⟩,⟨⟨(R Z491 u106 106),Z4093,(R Z491 u106 106),(R Z491 u106 106)⟩,(R (R Z1205 u20 20) u56 56),Z2222,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z682,(R u93 Z1487 93),Z2420,Z3471⟩⟩,⟨⟨⟨Z87,Z3923,Z87,Z87⟩,Z859,Z1788,(R u120 Z2685 120)⟩,⟨⟨(R u71 Z362 71),Z4022,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u93 Z1064 93),(R u101 (R u71 Z1997 71) 101),(R u120 Z2901 120)⟩,⟨⟨Z526,(R Z4115 u106 106),Z526,Z526⟩,(R u57 Z1239 57),(R u101 Z2311 101),(R u128 Z3247 128)⟩,⟨(R u7 Z716 7),Z1563,(R u128 Z2473 128),Z3550⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3945,(R u84 Z181 84),(R u84 Z181 84)⟩,Z899,(R (R Z1842 u44 44) u164 164),Z2748⟩,⟨⟨(R u65 Z418 65),(R Z4041 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1108,(R u57 Z2070 57),(R u121 Z2940 121)⟩,⟨⟨Z574,(R Z4135 u106 106),Z574,Z574⟩,Z1296,Z2344,Z3319⟩,⟨Z754,(R u93 Z1592 93),(R u121 Z2532 121),Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3824,(R u65 Z22 65),(R u65 Z22 65)⟩,Z791,(R u37 (R u1 Z1677 1) 37),Z2594⟩,⟨⟨(R Z295 u69 69),Z3969,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u84 Z945 84),(R u101 Z1898 101),(R u120 Z2793 120)⟩,⟨⟨Z460,Z4080,Z460,Z460⟩,(R u71 Z1163 71),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3136 121)⟩,⟨(R u93 Z637 93),Z1381,Z2385,Z3412⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3910,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u1 Z821 1),Z1735,Z2646⟩,⟨⟨Z334,Z4007,Z334,Z334⟩,(R (R u84 Z1020 84) u92 92),(R u101 Z1936 101),(R u120 Z2837 120)⟩,⟨⟨Z500,Z4101,Z500,Z500⟩,(R u120 (R u84 Z1215 84) 120),(R (R Z2270 u106 106) u124 124),(R (R Z3209 u94 94) u122 122)⟩,⟨Z691,(R u93 Z1493 93),Z2435,Z3495⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3927,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z873,Z1814,Z2700⟩,⟨⟨(R u71 Z369 71),Z4026,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1077,Z2022,(R u57 Z2923 57)⟩,⟨⟨Z535,Z4119,Z535,Z535⟩,(R u57 Z1251 57),Z2325,(R u128 Z3293 128)⟩,⟨(R u7 Z723 7),(R Z1579 u29 29),Z2488,Z3610⟩⟩,⟨⟨⟨Z185,Z3949,Z185,Z185⟩,(R u84 Z904 84),Z1855,Z2762⟩,⟨⟨(R u65 Z431 65),Z4045,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1121,(R u57 Z2083 57),(R u121 Z2944 121)⟩,⟨⟨Z581,Z4141,Z581,Z581⟩,(R (R (R Z1313 u30 30) u58 58) u154 154),Z2348,Z3324⟩,⟨Z765,Z1598,Z2548,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3868,(R u65 Z31 65),(R u65 Z31 65)⟩,Z797,(R u101 (R u65 Z1703 65) 101),Z2613⟩,⟨⟨(R u7 Z314 7),Z3973,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u84 Z952 84),Z1905,Z2797⟩,⟨⟨Z469,(R Z4085 u106 106),Z469,Z469⟩,(R u71 Z1171 71),Z2201,(R u121 Z3143 121)⟩,⟨Z652,Z1387,Z2392,Z3424⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3914,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u1 Z828 1),Z1757,(R u60 Z2655 60)⟩,⟨⟨(R u7 Z339 7),Z4011,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1030,(R u101 Z1940 101),Z2858⟩,⟨⟨Z512,(R Z4105 u106 106),Z512,Z512⟩,Z1222,(R u37 Z2278 37),Z3227⟩,⟨(R Z701 u94 94),(R (R u93 Z1497 93) u94 94),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3503⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3935,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z884,Z1822,(R u37 Z2712 37)⟩,⟨⟨(R u1 Z389 1),Z4032,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R Z1097 u30 30) u150 150),(R u120 Z2051 120),(R u57 Z2927 57)⟩,⟨⟨Z545,Z4123,Z545,Z545⟩,(R u121 Z1270 121),Z2333,(R u128 Z3300 128)⟩,⟨(R u71 Z736 71),(R u93 Z1583 93),(R u57 Z2499 57),Z3641⟩⟩,⟨⟨⟨Z267,Z3953,Z267,Z267⟩,Z908,Z1868,Z2773⟩,⟨⟨Z444,Z4066,Z444,Z444⟩,(R Z1126 u94 94),(R u121 Z2109 121),(R u121 Z3038 121)⟩,⟨⟨Z594,Z4147,Z594,Z594⟩,(R (R Z1338 u92 92) u122 122),Z2354,Z3351⟩,⟨Z772,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z2563 u58 58) u178 178),Z3745⟩⟩⟩,⟨⟨⟨⟨Z35,Z3898,Z35,Z35⟩,Z801,Z1724,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u71 Z321 71),Z3979,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u84 Z999 84),(R u37 Z1909 37),Z2817⟩,⟨⟨Z480,Z4089,Z480,Z480⟩,Z1177,Z2218,Z3158⟩,⟨(R (R Z675 u30 30) u142 142),(R Z1391 u92 92),Z2406,Z3445⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3919,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u65 Z845 65),(R Z1763 u106 106),(R u84 Z2677 84)⟩,⟨⟨(R u7 Z343 7),Z4017,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u93 Z1051 93),(R u37 (R u7 Z1971 7) 37),(R u128 (R u120 Z2894 120) 128)⟩,⟨⟨Z520,Z4109,Z520,Z520⟩,(R u120 (R u84 Z1226 84) 120),(R u37 Z2290 37),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z705,Z1558,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3521⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3939,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u84 Z892 84),Z1834,(R u101 Z2736 101)⟩,⟨⟨(R u1 Z402 1),Z4037,(R u1 Z402 1),(R u1 Z402 1)⟩,(R (R Z1102 u30 30) u150 150),(R u120 Z2056 120),(R u121 Z2936 121)⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4131,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,(R u121 Z1277 121),Z2340,(R u128 (R u120 Z3310 120) 128)⟩,⟨(R u71 Z746 71),Z1588,(R u121 Z2519 121),Z3651⟩⟩,⟨⟨⟨Z285,Z3959,Z285,Z285⟩,Z917,(R u37 Z1885 37),(R u120 Z2781 120)⟩,⟨⟨Z452,(R Z4070 u106 106),Z452,Z452⟩,(R u7 Z1135 7),Z2135,(R Z3050 u124 124)⟩,⟨⟨(R Z598 u92 92),Z4153,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1353,Z2371,Z3373⟩,⟨Z777,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2577,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3820,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z787,Z1659,(R Z2591 u122 122)⟩,⟨⟨Z291,Z3966,Z291,Z291⟩,(R Z940 u20 20),(R u101 Z1892 101),(R u120 Z2790 120)⟩,⟨⟨Z457,Z4077,Z457,Z457⟩,(R u7 Z1148 7),Z2170,(R u57 Z3116 57)⟩,⟨⟨(R u93 Z628 93),Z4167,(R u93 Z628 93),(R u93 Z628 93)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2381 u106 106),Z3386⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3905,(R u1 Z41 1),(R u1 Z41 1)⟩,Z808,Z1730,Z2643⟩,⟨⟨(R u71 Z331 71),Z4004,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R u84 Z1017 84) u92 92),(R u101 Z1932 101),(R u120 Z2833 120)⟩,⟨⟨Z493,Z4094,Z493,Z493⟩,(R u84 Z1209 84),Z2256,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨Z685,(R u93 Z1488 93),Z2427,Z3472⟩⟩,⟨⟨⟨Z88,Z3924,Z88,Z88⟩,Z864,Z1791,(R u120 (R u84 Z2686 84) 120)⟩,⟨⟨(R u71 Z365 71),Z4023,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u93 Z1067 93),(R u101 (R u71 Z1999 71) 101),(R u128 (R u120 Z2902 120) 128)⟩,⟨⟨Z529,Z4116,Z529,Z529⟩,(R u57 Z1244 57),(R u101 Z2313 101),Z3253⟩,⟨(R u7 Z719 7),Z1571,(R u128 Z2477 128),Z3551⟩⟩,⟨⟨⟨Z182,Z3946,Z182,Z182⟩,(R u84 Z901 84),(R (R Z1843 u44 44) u164 164),Z2753⟩,⟨⟨(R u65 Z421 65),Z4042,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1109,(R u57 Z2074 57),(R u121 Z2941 121)⟩,⟨⟨Z576,(R Z4138 u106 106),Z576,Z576⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2345,Z3321⟩,⟨Z758,(R u93 Z1594 93),Z2537,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3825,(R u65 Z23 65),(R u65 Z23 65)⟩,Z794,(R u37 (R u1 Z1678 1) 37),Z2600⟩,⟨⟨(R u7 Z304 7),Z3970,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u84 Z947 84),(R u101 Z1899 101),(R u120 Z2794 120)⟩,⟨⟨Z461,Z4082,Z461,Z461⟩,(R u71 Z1165 71),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3137 121)⟩,⟨(R u93 Z641 93),Z1384,Z2386,Z3413⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3911,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u1 Z823 1),Z1750,Z2647⟩,⟨⟨(R u7 Z336 7),(R Z4008 u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,(R (R u84 Z1021 84) u92 92),(R u101 Z1937 101),(R u120 Z2841 120)⟩,⟨⟨Z503,Z4102,Z503,Z503⟩,(R u84 Z1219 84),(R (R Z2272 u106 106) u124 124),Z3211⟩,⟨Z693,(R (R u93 Z1494 93) u94 94),Z2437,Z3496⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3928,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z881,Z1817,(R u37 Z2703 37)⟩,⟨⟨(R u71 Z370 71),Z4027,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1080,Z2026,(R u57 Z2924 57)⟩,⟨⟨Z538,Z4120,Z538,Z538⟩,(R Z1256 u29 29),Z2329,(R u128 Z3294 128)⟩,⟨(R u7 Z725 7),(R u93 Z1580 93),(R u57 Z2490 57),Z3613⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3950,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u84 Z905 84),Z1858,Z2770⟩,⟨⟨Z436,Z4048,Z436,Z436⟩,(R Z1123 u94 94),Z2086,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z583,Z4142,Z583,Z583⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2349,Z3325⟩,⟨Z768,Z1604,Z2553,Z3704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3895,(R u65 Z32 65),(R u65 Z32 65)⟩,Z798,(R u101 (R u65 Z1704 65) 101),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3974,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z958,(R u37 Z1906 37),Z2799⟩,⟨⟨Z472,(R Z4086 u106 106),Z472,Z472⟩,(R u71 Z1172 71),Z2203,(R u121 (R u93 Z3144 93) 121)⟩,⟨Z665,(R Z1388 u92 92),Z2394,Z3425⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3915,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z833 u145 145),(R Z1759 u106 106),(R u60 Z2661 60)⟩,⟨⟨(R u7 Z340 7),Z4012,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z1044 u5 5) u29 29),Z1957,(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨Z514,Z4106,Z514,Z514⟩,(R u120 Z1223 120),(R u37 Z2281 37),Z3231⟩,⟨(R Z702 u94 94),(R (R u93 Z1498 93) u94 94),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3505⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3936,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z885 u20 20),Z1825,(R u37 Z2714 37)⟩,⟨⟨(R u1 Z395 1),Z4033,(R u1 Z395 1),(R u1 Z395 1)⟩,(R (R Z1098 u30 30) u150 150),(R u120 Z2053 120),(R u57 Z2928 57)⟩,⟨⟨Z546,Z4128,Z546,Z546⟩,(R u121 Z1271 121),Z2335,(R u128 (R u120 Z3304 120) 128)⟩,⟨(R u71 Z739 71),Z1584,(R u57 Z2503 57),Z3644⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3954,(R Z269 u5 5),(R Z269 u5 5)⟩,Z909,Z1869,(R Z2776 u56 56)⟩,⟨⟨Z446,Z4067,Z446,Z446⟩,(R Z1127 u94 94),(R Z2112 u106 106),(R u121 Z3039 121)⟩,⟨⟨(R Z595 u92 92),Z4148,(R Z595 u92 92),(R Z595 u92 92)⟩,(R (R Z1339 u94 94) u122 122),Z2359,Z3352⟩,⟨Z773,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z2565 u58 58) u178 178),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3901,(R u1 Z36 1),(R u1 Z36 1)⟩,Z802,Z1726,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u71 Z322 71),Z3999,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u84 Z1000 84),(R u37 Z1910 37),Z2821⟩,⟨⟨Z483,Z4090,Z483,Z483⟩,Z1182,Z2219,Z3166⟩,⟨(R (R Z676 u30 30) u142 142),(R Z1392 u92 92),Z2408,Z3446⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3920,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u65 Z849 65),Z1765,(R u120 Z2679 120)⟩,⟨⟨(R u7 Z344 7),Z4019,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u93 Z1054 93),(R u37 (R u7 Z1973 7) 37),(R u128 (R u120 Z2896 120) 128)⟩,⟨⟨Z522,Z4112,Z522,Z522⟩,(R u120 (R u84 Z1227 84) 120),(R u37 Z2294 37),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u7 Z710 7),Z1559,(R u128 Z2464 128),Z3525⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3941,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u84 Z894 84),Z1837,(R u101 Z2742 101)⟩,⟨⟨(R u1 Z405 1),Z4038,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1103,(R u120 Z2057 120),(R u121 Z2937 121)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R Z4132 u106 106),(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R u121 (R u93 Z1279 93) 121),Z2341,(R u128 (R Z3313 u124 124) 128)⟩,⟨(R u71 Z748 71),Z1589,(R u121 Z2523 121),Z3661⟩⟩,⟨⟨⟨Z287,Z3961,Z287,Z287⟩,Z928,(R u37 (R Z1888 u5 5) 37),(R u120 Z2783 120)⟩,⟨⟨Z453,Z4071,Z453,Z453⟩,(R u7 Z1137 7),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3105⟩,⟨⟨Z599,Z4156,Z599,Z599⟩,Z1358,Z2375,Z3380⟩,⟨Z778,(R u128 Z1641 128),Z2586,Z3754⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2480437 ok2480437)
