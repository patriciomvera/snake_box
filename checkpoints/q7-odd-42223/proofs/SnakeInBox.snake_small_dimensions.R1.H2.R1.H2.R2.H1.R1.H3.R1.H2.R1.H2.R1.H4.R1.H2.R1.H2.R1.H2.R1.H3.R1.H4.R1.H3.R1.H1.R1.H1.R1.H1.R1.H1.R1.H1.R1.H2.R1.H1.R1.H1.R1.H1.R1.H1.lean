import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2480437 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 94568200896536) (lf 155653) (lf 155653)) (lf 7084274890716363292816) (lf 125908377215173) (lf 486445941139456068)) (node (node (lf 1216014783430770704) (lf 102266795671606) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 127554490237064) (lf 15906513101) (lf 16980484325)) (node (node (lf 30238650343447) (lf 139651399532616) (lf 30238650343447) (lf 30238650343447)) (lf 1450157) (lf 122609976533143) (lf 13946306040904549089338)) (node (lf 51129505521685) (lf 549471593488007194) (lf 139103053652125) (lf 3309867))) (node (node (node (lf 2483101701) (lf 94568469331996) (lf 2483101701) (lf 2483101701)) (lf 8338730055520019054755) (lf 127008023060679) (lf 495453140528414790)) (node (node (lf 5435957257) (lf 13087752250) (lf 5435957257) (lf 5435957257)) (lf 1053937981860438178) (lf 53331750395921) (lf 13503516619794991923246)) (node (node (lf 118208171532435) (lf 126458065109076) (lf 118208171532435) (lf 118208171532435)) (lf 3959840803) (lf 123709622395033) (lf 140204243271902)) (node (lf 2080595991) (lf 140200686117039) (lf 123710025195735) (lf 3260747))) (node (node (node (lf 1122313) (lf 139648446742556) (lf 1122313) (lf 1122313)) (lf 15369347237) (lf 128107668906181) (lf 7047258185)) (node (node (lf 1204243) (lf 116561118134336) (lf 1204243) (lf 1204243)) (lf 1062946280693907596) (lf 5704933395) (lf 15906513073)) (node (node (lf 119307817394327) (lf 139653412798566) (lf 119307817394327) (lf 119307817394327)) (lf 29140413874196) (lf 14967087323) (lf 3211529)) (node (lf 35736342749213) (lf 532512) (lf 53332622934048) (lf 3342687))) (node (node (node (lf 24740957888517) (lf 139649520484396) (lf 24740957888517) (lf 24740957888517)) (lf 15503515811) (lf 1794255) (lf 7449960491)) (node (node (lf 15944596496389) (lf 15301640259) (lf 15944596496389) (lf 15944596496389)) (lf 16040452267) (lf 119311307530437) (lf 2023603)) (node (lf 87421711769747) (lf 100617327796375) (lf 12839352759550854397980) (lf 3277079)) (node (lf 88521357631641) (lf 1614019) (lf 1859683) (lf 12214919222)))) (node (node (node (node (lf 1106053) (lf 105563317338136) (lf 1106053) (lf 1106053)) (lf 1335331) (lf 117111747289221) (lf 486445941139210276)) (node (node (lf 1302663) (lf 109963377180726) (lf 1302663) (lf 1302663)) (lf 32438747504683) (lf 15906611405) (lf 16980484269)) (node (node (lf 47832446984211) (lf 15033172047) (lf 47832446984211) (lf 47832446984211)) (lf 12953460881) (lf 9076770979996205891734) (lf 16980476124)) (node (lf 414348759850450956) (lf 104466155454634) (lf 1826911) (lf 3309873))) (node (node (node (lf 4630814725) (lf 105563585773596) (lf 4630814725) (lf 4630814725)) (lf 55528894275619) (lf 1646665) (lf 128108608413863)) (node (node (lf 2951695242168969035784) (lf 116560715481146) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 26941055131685) (lf 123709085556937) (lf 16040943791)) (node (node (lf 7895918115861830975622) (lf 125358687682646) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12148170915) (lf 1008925627905540248) (lf 1148553160883421374)) (node (lf 10805829787) (lf 140200551866551) (lf 140202833862815) (lf 3342673))) (node (node (node (lf 1188989885118226436) (lf 105564659515436) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 125906229502117) (lf 8560226109437932765320) (lf 15638257865)) (node (node (lf 1812127763) (lf 126456722931776) (lf 1812127763) (lf 1812127763)) (lf 3288719403) (lf 14430150867) (lf 130857723101360)) (node (lf 972865490711134344) (lf 1482930) (lf 14967070875) (lf 3162383)) (node (lf 18143888220177) (lf 106115691323553) (lf 123710025212113) (lf 3244399))) (node (node (node (lf 95117487743109) (lf 12080144436) (lf 95117487743109) (lf 95117487743109)) (lf 127005875298467) (lf 1925339) (lf 15906726059)) (node (node (lf 46730922074117) (lf 2064451) (lf 46730922074117) (lf 46730922074117)) (lf 1450033) (lf 118761551708356) (lf 135255098540210)) (node (lf 120407060603027) (lf 135801968320663) (lf 139103053766869) (lf 3178785)) (node (lf 123705863954585) (lf 1613893) (lf 7181492323) (lf 1597575)))) (node (node (node (node (lf 1204359) (lf 10201194520) (lf 1204359) (lf 1204359)) (lf 3422871587) (lf 8412634141899923931268) (lf 1044961022799544484)) (node (node (lf 1695919) (lf 117659958689846) (lf 1695919) (lf 1695919)) (lf 10994736874783114616866) (lf 778319) (lf 130307497500845)) (node (node (lf 10256777044239291965458) (lf 15436734566) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 1466419) (lf 119311441764553) (lf 69827176546398)) (node (lf 990879889489084556) (lf 855786745484361882) (lf 53332690001951) (lf 3211591))) (node (node (node (lf 11074117765) (lf 10469629980) (lf 11074117765) (lf 11074117765)) (lf 55528894275589) (lf 468414498119122952) (lf 8781695141208057757862)) (node (node (lf 14026940557) (lf 126456320278586) (lf 14026940557) (lf 14026940557)) (lf 59926672416805) (lf 15101206729) (lf 140203773485231)) (node (node (lf 13745439023113) (lf 125359358771296) (lf 13745439023113) (lf 13745439023113)) (lf 12282388627) (lf 6241869907) (lf 3227907)) (node (lf 10671579287) (lf 140200551833759) (lf 9371954918371161129118) (lf 3178845))) (node (node (node (lf 110511187370117) (lf 11543371820) (lf 110511187370117) (lf 110511187370117)) (lf 1368103) (lf 630851) (lf 1908965)) (node (node (lf 10403111059) (lf 13423370312) (lf 10403111059) (lf 10403111059)) (lf 7449468971) (lf 14430134419) (lf 1007699)) (node (lf 118757994471560) (lf 1499191) (lf 53332555817045) (lf 3293455)) (node (lf 53328528777233) (lf 106115624206496) (lf 123709890961569) (lf 3252619))) (node (node (node (lf 95118293049477) (lf 13893009460) (lf 95118293049477) (lf 95118293049477)) (lf 11208532105) (lf 6241787981) (lf 1941613)) (node (node (lf 46732801187861) (lf 13422420040) (lf 46732801187861) (lf 46732801187861)) (lf 1369129474381430800) (lf 52232641470487) (lf 16577781975)) (node (lf 120409073901723) (lf 1107986125593821334) (lf 139103322218709) (lf 3260709)) (node (lf 123705863938201) (lf 46734143692805) (lf 15772459235) (lf 14228185172)))) (node (node (node (node (lf 1597603) (lf 125354526933016) (lf 1597603) (lf 1597603)) (lf 11476967587) (lf 56630687899719) (lf 57731273252903)) (node (node (lf 3288473613) (lf 16912924726) (lf 3288473613) (lf 3288473613)) (lf 102816082649251) (lf 1827023) (lf 69826438324327)) (node (node (lf 100615985504407) (lf 17047347326) (lf 100615985504407) (lf 100615985504407)) (lf 3557187603) (lf 119311441666201) (lf 69827176546398)) (node (lf 120957017759884) (lf 140200686117051) (lf 69825364418591) (lf 3342663))) (node (node (node (lf 1122439) (lf 123155772080156) (lf 1122439) (lf 1122439)) (lf 12148056227) (lf 114912455614601) (lf 1908841)) (node (node (lf 11879587985) (lf 13087801408) (lf 11879587985) (lf 11879587985)) (lf 130303739076749) (lf 8265082710607389065360) (lf 16040960209)) (node (node (lf 13745371906056) (lf 126459138850916) (lf 13745371906056) (lf 13745371906056)) (lf 1482805) (lf 8255168603) (lf 3293443)) (node (lf 14966579351) (lf 9371806279240076607646) (lf 53332690051105) (lf 3211615))) (node (node (node (lf 13490069641) (lf 123156845821996) (lf 13490069641) (lf 13490069641)) (lf 1324087980348203042) (lf 12175328519692063703106) (lf 7449976939)) (node (node (lf 46730922074131) (lf 14362001475) (lf 46730922074131) (lf 46730922074131)) (lf 12819243183) (lf 50583239802948) (lf 679987)) (node (lf 50031738724379) (lf 30239925518358) (lf 53332555767837) (lf 3227925)) (node (lf 53330676293657) (lf 565315) (lf 1013431976714764448) (lf 10201653272))) (node (node (node (lf 918828891648401540) (lf 125356405981236) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879620745) (lf 7315628109) (lf 16980484331)) (node (node (lf 83418980840616371454885892) (lf 123158724870216) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1450159) (lf 51682885550102) (lf 8523833435)) (node (lf 981886983952629915) (lf 32438948806682) (lf 139103322218653) (lf 3260711)) (node (lf 106113677861009) (lf 97926090784102505085681668) (lf 15772442787) (lf 15436144742))))) (node (node (node (node (node (lf 286725) (lf 98966247473176) (lf 286725) (lf 286725)) (lf 8264866511433774596240) (lf 117111478853765) (lf 486445941139456036)) (node (node (lf 1187975) (lf 105565330604086) (lf 1187975) (lf 1187975)) (lf 127555161342088) (lf 14832738501) (lf 15906676941)) (node (node (lf 47830836387863) (lf 14227767375) (lf 47830836387863) (lf 47830836387863)) (lf 106114751766673) (lf 9076798002144061571270) (lf 16980476124)) (node (lf 144131132739452940) (lf 549471593488007194) (lf 9298167940976811344076) (lf 3178801))) (node (node (node (lf 4630585349) (lf 98966515908636) (lf 4630585349) (lf 4630585349)) (lf 1351717) (lf 7896134315035445444742) (lf 495453140528414758)) (node (node (lf 3288604689) (lf 109963645616186) (lf 3288604689) (lf 3288604689)) (lf 1053944579064430763) (lf 53331750363153) (lf 13503584176538449985582)) (node (node (lf 118209782145171) (lf 16913170516) (lf 118209782145171) (lf 118209782145171)) (lf 3959840787) (lf 1008925627905638600) (lf 140204243271870)) (node (lf 6375596059) (lf 140200686117023) (lf 140202833862875) (lf 3342667))) (node (node (node (lf 40133852209157) (lf 98967589650476) (lf 40133852209157) (lf 40133852209157)) (lf 12148056197) (lf 119311039013001) (lf 15638257893)) (node (node (lf 1543675923) (lf 117660629778496) (lf 1543675923) (lf 1543675923)) (lf 1062944631225090188) (lf 6107619411) (lf 130857723298000)) (node (node (lf 119307280507017) (lf 17047715966) (lf 119307280507017) (lf 119307280507017)) (lf 29140413874196) (lf 14832853203) (lf 3227913)) (node (lf 35736342749209) (lf 4362469408) (lf 53332622835744) (lf 3195235))) (node (node (node (lf 42334217805837) (lf 100067638165556) (lf 42334217805837) (lf 42334217805837)) (lf 12282355879) (lf 1925327) (lf 4501501009324950700074)) (node (node (lf 29139004497941) (lf 15302418532) (lf 29139004497941) (lf 29139004497941)) (lf 12819226791) (lf 121510599237829) (lf 1859795)) (node (lf 102815008792731) (lf 105015642742935) (lf 123709890978005) (lf 3195163)) (node (lf 106113677910173) (lf 1630403) (lf 6913040483) (lf 12483354682)))) (node (node (node (node (lf 1204357) (lf 10201096216) (lf 1204357) (lf 1204357)) (lf 2617548835) (lf 125908377182341) (lf 130307497435301)) (node (node (lf 1433735) (lf 12214460470) (lf 1433735) (lf 1433735)) (lf 58827026571307) (lf 14832738445) (lf 15906480301)) (node (node (lf 47832447049751) (lf 15301640271) (lf 47832447049751) (lf 47832447049751)) (lf 1581233) (lf 9076798002144061472918) (lf 16980476124)) (node (lf 121506840682651) (lf 104466155454618) (lf 53332690034775) (lf 3326257))) (node (node (node (lf 2508919334607006007301) (lf 10469531676) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 29140078338053) (lf 44535120453701) (lf 131407143297191)) (node (node (lf 9731940489) (lf 117660227125306) (lf 9731940489) (lf 9731940489)) (lf 59926672416811) (lf 14027432137) (lf 17114718439)) (node (node (lf 7896026205551422750854) (lf 126458199326806) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12148170899) (lf 1008925627771322520) (lf 3162371)) (node (lf 10805829783) (lf 140200551866543) (lf 140202699612375) (lf 3227987))) (node (node (node (lf 84122371432581) (lf 11543273516) (lf 84122371432581) (lf 84122371432581)) (lf 125905692565637) (lf 8560262138234951729288) (lf 1908967)) (node (node (lf 3422740499) (lf 16913006656) (lf 3422740499) (lf 3422740499)) (lf 3288719399) (lf 14698586323) (lf 130857454665904)) (node (lf 118757994471574) (lf 12148162724) (lf 14698569883) (lf 3211535)) (node (lf 35736342732825) (lf 106115624206496) (lf 123710025212065) (lf 3285391))) (node (node (node (lf 95118293082253) (lf 13087703092) (lf 95118293082253) (lf 95118293082253)) (lf 127005875364007) (lf 1053962173398220994) (lf 16040943787)) (node (node (lf 46732801155093) (lf 2064579) (lf 46732801155093) (lf 46732801155093)) (lf 35737416622125) (lf 120960574963908) (lf 17114783975)) (node (lf 120409073885339) (lf 855784546461073558) (lf 121510733455517) (lf 3244321)) (node (lf 123708011454623) (lf 46734412161093) (lf 6913024035) (lf 13422878792)))) (node (node (node (node (lf 1335431) (lf 116558433779736) (lf 1335431) (lf 1335431)) (lf 6644097059) (lf 8412670170696942895236) (lf 1062975421309026468)) (node (node (lf 927837191354318982) (lf 123157516910646) (lf 927837191354318982) (lf 927837191354318982)) (lf 102816082665643) (lf 909391) (lf 139104127393965)) (node (node (lf 87421443301523) (lf 2064463) (lf 87421443301523) (lf 87421443301523)) (lf 3691421747) (lf 119311441764505) (lf 8523825262)) (node (lf 120957017759898) (lf 106115691405495) (lf 69825498701855) (lf 3227975))) (node (node (node (lf 13221601413) (lf 13892812828) (lf 13221601413) (lf 13221601413)) (lf 10773132750418740527108) (lf 468418346611163144) (lf 9076843046387410583718)) (node (node (lf 10805715081) (lf 16912957498) (lf 10805715081) (lf 10805715081)) (lf 59926403915789) (lf 123709085524113) (lf 140203773452463)) (node (node (lf 18143619768329) (lf 126458870415456) (lf 18143619768329) (lf 18143619768329)) (lf 12550824099) (lf 8255152219) (lf 3252619)) (node (lf 12819095707) (lf 7084410014100092207262) (lf 9371950412022486253726) (lf 3195229))) (node (node (node (lf 13490004101) (lf 13892943916) (lf 13490004101) (lf 13490004101)) (lf 30239724199971) (lf 745539) (lf 15638241481)) (node (node (lf 945853788618670227) (lf 1597519) (lf 945853788618670227) (lf 945853788618670227)) (lf 7449468967) (lf 1744981) (lf 1007667)) (node (lf 1269787) (lf 30239992635415) (lf 53332555816989) (lf 3326223)) (node (lf 53330676293661) (lf 106115624206496) (lf 123709890896033) (lf 3187075))) (node (node (node (lf 112710479093893) (lf 116560312827956) (lf 112710479093893) (lf 112710479093893)) (lf 15637733541) (lf 7315529805) (lf 59930565189677)) (node (node (lf 46732801122309) (lf 13893173320) (lf 46732801122309) (lf 46732801122309)) (lf 11879702701) (lf 51682885648454) (lf 16577781943)) (node (lf 120409073868947) (lf 1107989974220062870) (lf 123709890928797) (lf 3309861)) (node (lf 106113677893777) (lf 55530236715013) (lf 15369789603) (lf 14362402902)))) (node (node (node (node (lf 873787397950718084) (lf 126454038577176) (lf 873787397950718084) (lf 873787397950718084)) (lf 11476983971) (lf 12027664488512367419458) (lf 61029808365639)) (node (node (lf 5435957261) (lf 139650191573046) (lf 5435957261) (lf 5435957261)) (lf 129205167055019) (lf 1958095) (lf 61030076833839)) (node (node (lf 118208171548823) (lf 117661971955796) (lf 118208171548823) (lf 118208171548823)) (lf 3959873587) (lf 123709622493385) (lf 140204310388959)) (node (lf 1302559) (lf 106115691372719) (lf 105784551419033653416149022) (lf 3162443))) (node (node (node (lf 1237127) (lf 125354795368476) (lf 1237127) (lf 1237127)) (lf 15369281699) (lf 128107668906183) (lf 7047274597)) (node (node (lf 14027071633) (lf 109964048269376) (lf 14027071633) (lf 14027071633)) (lf 792728653582860428) (lf 1728595) (lf 16040960177)) (node (node (lf 17593863946248) (lf 16913301604) (lf 17593863946248) (lf 17593863946248)) (lf 29140480991253) (lf 6376087579) (lf 3326211)) (node (lf 14966841503) (lf 1581121) (lf 53332555735073) (lf 3244383))) (node (node (node (lf 13490135177) (lf 125355869110316) (lf 13490135177) (lf 13490135177)) (lf 1324114368627269666) (lf 1679555) (lf 7315742763)) (node (node (lf 29139004465171) (lf 14362894422) (lf 29139004465171) (lf 29139004465171)) (lf 16040468655) (lf 50583239802900) (lf 67076786634802)) (node (lf 10404368998033204142098) (lf 3691298838) (lf 53332555702301) (lf 3277077)) (node (lf 53330676293649) (lf 581699) (lf 1013431976714698912) (lf 10470088732))) (node (node (node (lf 918828892453707908) (lf 126455917625396) (lf 918828892453707908) (lf 918828892453707908)) (lf 96768164659336) (lf 3984911095072614285324) (lf 15906726061)) (node (node (lf 1237015) (lf 125357748158536) (lf 1237015) (lf 1237015)) (lf 12953460911) (lf 122610110882003) (lf 8523833403)) (node (lf 981886983952621714) (lf 67074169126954) (lf 139103053717709) (lf 3309863)) (node (lf 123705863905425) (lf 117111747322053) (lf 8634112179769926238370) (lf 2064519))))) (node (node (node (node (node (lf 286739) (lf 100065759117336) (lf 286739) (lf 286739)) (lf 8265006124671624773776) (lf 125907571875973) (lf 468429893160960036)) (node (node (lf 1302673) (lf 12214362166) (lf 1302673) (lf 1302673)) (lf 127555161325704) (lf 15906480325) (lf 15906676909)) (node (node (lf 47832447000599) (lf 14228774996) (lf 47832447000599) (lf 47832447000599)) (lf 12953460909) (lf 8191327264458147414166) (lf 2072812)) (node (lf 414348759850500116) (lf 105015911276699) (lf 8265136760400524181660) (lf 3244337))) (node (node (node (lf 2483200005) (lf 100066027552796) (lf 2483200005) (lf 2483200005)) (lf 29140078338083) (lf 8486430125394151096454) (lf 468430992672604198)) (node (node (lf 5436088337) (lf 12482895930) (lf 5436088337) (lf 5436088337)) (lf 1053944579064422562) (lf 12396576851988690042896) (lf 16040943847)) (node (node (lf 118209782210711) (lf 139652204838996) (lf 118209782210711) (lf 118209782210711)) (lf 12282405043) (lf 1008925627905638552) (lf 140204243140798)) (node (lf 6375596055) (lf 105015911309487) (lf 140202833862871) (lf 3178833))) (node (node (node (lf 40133852274697) (lf 100067101294636) (lf 40133852274697) (lf 40133852274697)) (lf 15369412773) (lf 8560262142083443769540) (lf 128108608659657)) (node (node (lf 1812111379) (lf 123158187999296) (lf 1812111379) (lf 1812111379)) (lf 1062946280693858444) (lf 5839151123) (lf 130857723297968)) (node (lf 119307817394313) (lf 3557064724) (lf 14832853147) (lf 3326217)) (node (lf 53328528793625) (lf 4362469408) (lf 53332488618016) (lf 3162479))) (node (node (node (lf 9887797112474236461060) (lf 102266661453876) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 15503581351) (lf 1794243) (lf 16040960235)) (node (node (lf 46731190542357) (lf 15435874371) (lf 46731190542357) (lf 46731190542357)) (lf 16040452263) (lf 990910679573217476) (lf 1859763)) (node (lf 120407194837147) (lf 135802505322663) (lf 139103322218715) (lf 3244315)) (node (lf 123705863954589) (lf 1728707) (lf 7181475939) (lf 12886007872)))) (node (node (node (node (lf 1335429) (lf 13087473688) (lf 1335429) (lf 1335429)) (lf 2885984291) (lf 8412670172896167502018) (lf 1062977070778040516)) (node (node (lf 1433759) (lf 13893025846) (lf 1433759) (lf 1433759)) (lf 32438613270563) (lf 663631) (lf 139104127590605)) (node (node (lf 10256632915856673923090) (lf 15302516836) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 1450129) (lf 9076798001593970114710) (lf 2089087)) (node (lf 121506572230797) (lf 104466155389082) (lf 69825498701915) (lf 3350935))) (node (node (node (lf 11074084997) (lf 13087506460) (lf 11074084997) (lf 11074084997)) (lf 55528894341157) (lf 44535120437257) (lf 9076870068535266394310)) (node (node (lf 10805715085) (lf 123157785346106) (lf 10805715085) (lf 10805715085)) (lf 59926403964965) (lf 15101206733) (lf 16040911023)) (node (node (lf 1253401) (lf 16913186902) (lf 1253401) (lf 1253401)) (lf 12550856883) (lf 1794139) (lf 3187075)) (node (lf 12819112095) (lf 140200551866527) (lf 140202699579551) (lf 3277139))) (node (node (node (lf 9731907717) (lf 13087637548) (lf 9731907717) (lf 9731907717)) (lf 125906229436549) (lf 8560262142083443769480) (lf 15638257865)) (node (node (lf 5570224147) (lf 139650862661696) (lf 5570224147) (lf 5570224147)) (lf 7449485359) (lf 14295916691) (lf 129757943038128)) (node (lf 118757524684936) (lf 12148162724) (lf 999920078253867162) (lf 3244303)) (node (lf 53328528777241) (lf 12953567408) (lf 123710025179297) (lf 3309935))) (node (node (node (lf 112710479126669) (lf 109963242962996) (lf 112710479126669) (lf 112710479126669)) (lf 8486322024707295297670) (lf 1679437) (lf 15772442795)) (node (node (lf 29139004465157) (lf 17046683715) (lf 29139004465157) (lf 29139004465157)) (lf 35737416605713) (lf 120960776315076) (lf 17114783959)) (node (lf 102815008776339) (lf 1107989974220161190) (lf 139103053766813) (lf 3277089)) (node (lf 88521223381137) (lf 55530505183301) (lf 106993846205060452603936802) (lf 1105999)))) (node (node (node (node (lf 1335443) (lf 117657945423896) (lf 1335443) (lf 1335443)) (lf 3615787041520735256611) (lf 8412670172895966150788) (lf 1062977070777794724)) (node (node (lf 1187857) (lf 125356540198966) (lf 1187857) (lf 1187857)) (lf 102815948431523) (lf 1712335) (lf 9298226494919463764140)) (node (node (lf 100615582834835) (lf 2064591) (lf 100615582834835) (lf 100615582834835)) (lf 3959857203) (lf 123709622509769) (lf 8523825246)) (node (lf 990879889489084556) (lf 106115691405487) (lf 69825364451415) (lf 3260743))) (node (node (node (lf 13221798021) (lf 116558702215196) (lf 13221798021) (lf 13221798021)) (lf 10773348923200854310916) (lf 468418346611146760) (lf 9076870068535266164902)) (node (node (lf 11879456905) (lf 139650460008506) (lf 11879456905) (lf 11879456905)) (lf 486415151055323172) (lf 14027399313) (lf 9372022478413690945710)) (node (node (lf 18143619751945) (lf 16913268832) (lf 18143619751945) (lf 18143619751945)) (lf 12550824083) (lf 6241869851) (lf 3260675)) (node (lf 14966579355) (lf 9371810785588751483038) (lf 1843297) (lf 3244381))) (node (node (node (lf 10268844169) (lf 116559775957036) (lf 10268844169) (lf 10268844169)) (lf 56628540137507) (lf 876611) (lf 1908937)) (node (node (lf 15944596496403) (lf 14227767363) (lf 15944596496403) (lf 15944596496403)) (lf 11879702699) (lf 46734814781461) (lf 811091)) (node (lf 32437673631771) (lf 3691397158) (lf 51133398294557) (lf 3178773)) (node (lf 35736342700049) (lf 12953452704) (lf 1013431976714764496) (lf 3195259))) (node (node (node (lf 112711552966797) (lf 117659824472116) (lf 112711552966797) (lf 112711552966797)) (lf 11879637129) (lf 6241755205) (lf 59930162339885)) (node (node (lf 83417800140907063963435012) (lf 116561655005256) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 106114751783085) (lf 51682885648406) (lf 16577650871)) (node (lf 837756402579759250) (lf 9076653868811560468630) (lf 139103322218701) (lf 3211559)) (node (lf 123705863938193) (lf 55531042086981) (lf 15772475619) (lf 15033491552)))) (node (node (node (node (lf 1089541) (lf 16912678936) (lf 1089541) (lf 1089541)) (lf 12013854883) (lf 12027736546106405347394) (lf 61029808365607)) (node (node (lf 2214731785) (lf 105565599039546) (lf 2214731785) (lf 2214731785)) (lf 129205167022243) (lf 1712209) (lf 69826438324271)) (node (node (lf 118209782161559) (lf 123159530176596) (lf 118209782161559) (lf 118209782161559)) (lf 3691405347) (lf 123709622493337) (lf 140204310388927)) (node (lf 2214846487) (lf 106115691372703) (lf 105785658228184424664121374) (lf 3195211))) (node (node (node (lf 1368199) (lf 126454307012636) (lf 1368199) (lf 1368199)) (lf 12148121765) (lf 119311039013061) (lf 57731273498697)) (node (node (lf 14027202705) (lf 12885549120) (lf 14027202705) (lf 14027202705)) (lf 1062946280693907620) (lf 5839167571) (lf 16040927441)) (node (node (lf 17593863929864) (lf 139653278580836) (lf 17593863929864) (lf 17593863929864)) (lf 3557179428) (lf 6107586587) (lf 3350935)) (node (lf 1318945) (lf 4362469408) (lf 53332622934096) (lf 3277151))) (node (node (node (lf 7379382255801213173892) (lf 126455380754476) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11745419427) (lf 1794253) (lf 7449960547)) (node (node (lf 46731190509587) (lf 15033172035) (lf 46731190509587) (lf 46731190509587)) (lf 11745452199) (lf 46734747664404) (lf 2023651)) (node (lf 10404369013426501156891) (lf 105015642841255) (lf 51132995575837) (lf 3211543)) (node (lf 87045020344130017658339344) (lf 680003) (lf 1013431976446263456) (lf 11543830572))) (node (node (node (lf 253969) (lf 16912908340) (lf 253969) (lf 253969)) (lf 127555161342116) (lf 14027432133) (lf 139104127639781)) (node (node (lf 30238247673875) (lf 126457259802696) (lf 30238247673875) (lf 30238247673875)) (lf 12953460909) (lf 122610110881943) (lf 8255266875)) (node (lf 1286173) (lf 67074169126938) (lf 121510330736797) (lf 3326247)) (node (lf 123708011454617) (lf 125907840344261) (lf 1876069) (lf 17046757502))))) (node (node (node (node (node (lf 1161964990027153412) (lf 102264782405656) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 8265006124671624741008) (lf 125908377247941) (lf 486444291670442020)) (node (node (lf 1433745) (lf 13087719478) (lf 1433745) (lf 1433745)) (lf 1400875) (lf 13758931085) (lf 16980484301)) (node (node (lf 30238650327059) (lf 14362001487) (lf 30238650327059) (lf 30238650327059)) (lf 11879686289) (lf 9076798002144061571222) (lf 2072796)) (node (lf 414348759850500108) (lf 105015911211163) (lf 9298154428528259072156) (lf 3260721))) (node (node (node (lf 4630683653) (lf 102265050841116) (lf 4630683653) (lf 4630683653)) (lf 55528357404707) (lf 8486466157489704943750) (lf 495453140528185382)) (node (node (lf 5436219409) (lf 13893058618) (lf 5436219409) (lf 5436219409)) (lf 1417261) (lf 12396644407632502292496) (lf 17114718443)) (node (node (lf 6715326495144419672198) (lf 123159664394326) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12550840499) (lf 977398781112287384) (lf 140203706269886)) (node (lf 423355959239458838) (lf 105015911309471) (lf 123710025162911) (lf 3211601))) (node (node (node (lf 1188963496839159812) (lf 102266124582956) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 15369281669) (lf 7969930299079227113608) (lf 15638257893)) (node (node (lf 3422724115) (lf 125357211287616) (lf 3422724115) (lf 3422724115)) (lf 1433647) (lf 102157552558725185994768402) (lf 1071986469257216176)) (node (lf 87971199107208) (lf 12148162724) (lf 14967070931) (lf 3178765)) (node (lf 53330676293663) (lf 4362469408) (lf 123710025212121) (lf 3211631))) (node (node (node (lf 86321394720901) (lf 105565196386356) (lf 86321394720901) (lf 86321394720901)) (lf 15503646887) (lf 1925315) (lf 15906726115)) (node (node (lf 29138736029701) (lf 15436636262) (lf 29138736029701) (lf 29138736029701)) (lf 16040583343) (lf 120960776315090) (lf 1728691)) (node (lf 102814874558611) (lf 135802505322647) (lf 123709890977949) (lf 3277083)) (node (lf 106113677910169) (lf 1859779) (lf 6778806307) (lf 1105987)))) (node (node (node (node (lf 1597573) (lf 109961363914776) (lf 1597573) (lf 1597573)) (lf 2886000675) (lf 7822338331541218279556) (lf 1062977070778040484)) (node (node (lf 1695903) (lf 116560447045686) (lf 1695903) (lf 1695903)) (lf 58827831877675) (lf 647239) (lf 139104127590573)) (node (node (lf 10256777031044749778962) (lf 15435874383) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 12953460881) (lf 123709622509781) (lf 69827243663455)) (node (lf 87971467575436) (lf 102816283967642) (lf 69825498701911) (lf 3178821))) (node (node (node (lf 13221568645) (lf 109961632350236) (lf 13221568645) (lf 13221568645)) (lf 55528357404677) (lf 468418346611163204) (lf 9076870068535266394278)) (node (node (lf 11879456909) (lf 125356808634426) (lf 11879456909) (lf 11879456909)) (lf 26941055082509) (lf 14027432081) (lf 17114718383)) (node (node (lf 18143619768341) (lf 139652339056726) (lf 18143619768341) (lf 18143619768341)) (lf 12282388643) (lf 6376104027) (lf 3195139)) (node (lf 14966595743) (lf 140200551833775) (lf 8265145767599913156766) (lf 3342675))) (node (node (node (lf 10268778629) (lf 109962706092076) (lf 10268778629) (lf 10268778629)) (lf 8412526040113556504708) (lf 8560262142083443753096) (lf 15638241481)) (node (node (lf 3025491222364862709779) (lf 13422362691) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 3154468903) (lf 14698602707) (lf 1007715)) (node (lf 972865490711134344) (lf 1482916) (lf 1810525) (lf 3260687)) (node (lf 35736342732817) (lf 12953567392) (lf 123709890961617) (lf 3342703))) (node (node (node (lf 112711552868493) (lf 12080242740) (lf 112711552868493) (lf 112711552868493)) (lf 11879637157) (lf 5436448837) (lf 1071986469458690218)) (node (node (lf 46731190509573) (lf 17047249022) (lf 46731190509573) (lf 46731190509573)) (lf 1369121227842879504) (lf 1761367) (lf 17114783927)) (node (lf 120407194820755) (lf 1107989974220161174) (lf 123709890928845) (lf 3178789)) (node (lf 106113677893785) (lf 55531042054213) (lf 15504023779) (lf 1695879)))) (node (node (node (node (lf 1597587) (lf 123155503644696) (lf 1597587) (lf 1597587)) (lf 11208532131) (lf 1630279) (lf 1892455)) (node (node (lf 2214731789) (lf 126456051843126) (lf 2214731789) (lf 2214731789)) (lf 129205167038635) (lf 1695943) (lf 1957999)) (node (node (lf 118207768879251) (lf 17046683727) (lf 118207768879251) (lf 118207768879251)) (lf 3557187619) (lf 123709622509721) (lf 8523726942)) (node (lf 120956816408716) (lf 106115691405471) (lf 52232909938719) (lf 3293511))) (node (node (node (lf 882795696314450053) (lf 117658213859356) (lf 882795696314450053) (lf 882795696314450053)) (lf 11611185315) (lf 119311039013063) (lf 9076870067985174806694)) (node (node (lf 14026940553) (lf 12885450816) (lf 14026940553) (lf 14026940553)) (lf 486415151055323148) (lf 15101206673) (lf 16040960233)) (node (node (lf 17593863946260) (lf 139653010145376) (lf 17593863946260) (lf 17593863946260)) (lf 6863008549520194945170) (lf 6376087635) (lf 3285391)) (node (lf 12819095703) (lf 9371810785588483047582) (lf 53332690051153) (lf 3277149))) (node (node (node (lf 110511187435657) (lf 117659287601196) (lf 110511187435657) (lf 110511187435657)) (lf 56628540203047) (lf 876635) (lf 1925227)) (node (node (lf 29138736029715) (lf 14228676692) (lf 29138736029715) (lf 29138736029715)) (lf 11879702695) (lf 51132995510293) (lf 811059)) (node (lf 32437539397651) (lf 3691397142) (lf 53332555767885) (lf 3195157)) (node (lf 53328528744465) (lf 1597507) (lf 8302034753247350751392) (lf 3219847))) (node (node (node (lf 918820095555379332) (lf 123157382692916) (lf 918820095555379332) (lf 918820095555379332)) (lf 15637733513) (lf 7315497029) (lf 15906726117)) (node (node (lf 83418980732527781374738436) (lf 117661166649416) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12953460911) (lf 47834259308566) (lf 8523833451)) (node (lf 981871590655615122) (lf 1531963) (lf 123709890863261) (lf 3227943)) (node (lf 123708011454621) (lf 55531042021381) (lf 15504007331) (lf 15301927012)))) (node (node (node (node (lf 1409359877) (lf 139648178307096) (lf 1409359877) (lf 1409359877)) (lf 15235113123) (lf 12027736550504854511682) (lf 61029808136231)) (node (node (lf 3288473609) (lf 12482797626) (lf 3288473609) (lf 3288473609)) (lf 837765199746654370) (lf 53331750395977) (lf 69826438291503)) (node (node (lf 100615985488019) (lf 125358553464916) (lf 100615985488019) (lf 100615985488019)) (lf 3691405331) (lf 119311307448473) (lf 140203773386943)) (node (lf 6375612447) (lf 140200686117047) (lf 105785658223678075989245982) (lf 3244363))) (node (node (node (lf 1630343) (lf 16912711708) (lf 1630343) (lf 1630343)) (lf 11611185285) (lf 114912455598217) (lf 7047274569)) (node (node (lf 7674638256168252833928) (lf 13893107776) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8707655931444491223180) (lf 6107603027) (lf 16040927409)) (node (node (lf 88520954929289) (lf 16913317990) (lf 88520954929289) (lf 88520954929289)) (lf 3557179412) (lf 4501428942933745877018) (lf 3178761)) (node (lf 18144022470681) (lf 532528) (lf 436900847076114464) (lf 3318163))) (node (node (node (lf 24740957921293) (lf 16912842796) (lf 24740957921293) (lf 24740957921293)) (lf 12282290339) (lf 1925325) (lf 8255299691)) (node (node (lf 46732801122323) (lf 15033983072) (lf 46732801122323) (lf 46732801122323)) (lf 12819226795) (lf 50583239688212) (lf 2023635)) (node (lf 10404369013426501148690) (lf 105015642841239) (lf 12839366271999406604316) (lf 3227927)) (node (lf 87046200935750735069642768) (lf 811075) (lf 1013430876934635680) (lf 12080701492))) (node (node (node (lf 385055) (lf 139650057355316) (lf 385055) (lf 385055)) (lf 1044931881714614408) (lf 14832771277) (lf 139104127639725)) (node (node (lf 47830433718291) (lf 16913072200) (lf 47830433718291) (lf 47830433718291)) (lf 11879686289) (lf 122609976631447) (lf 8255135803)) (node (lf 18143888236565) (lf 67074169061402) (lf 139103053717661) (lf 3195179)) (node (lf 123708011454609) (lf 112713432342661) (lf 59930162274341) (lf 85772107743256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x17024a2c40109c9 0xd5a4a3c5530b16 0x16444a4c4f50db2 0x41427b494b8216) (w 0x119e233801a929b 0x253e32582670505 0x254611c82430035 0x254e0fa81e50125)) (q (w 0x23fa4aac23d068d 0x1f4c3c149578e0a 0x256604082ef0e92 0x23fa4adc3010d89) (w 0x1cea4abc9570d12 0x1b2a39dc0070e7a 0xefa4aec4b7061a 0x15c4381495f85d2))) (q (q (w 0x1cc43e8879e92c3 0xfd44b1c00708b2 0x8b41a6886c92cb 0x23ec2f186030446) (w 0xeca4b3c6710d02 0x1c124b4c085010e 0x1bac47e86e112ce 0x23fc4ab884f0e42)) (q (w 0x103c2b884b892af 0x1b0c123847d061a 0x183c30687030d8a 0x18e431d88fb0d02) (w 0x1bac47e88ff12ae 0x23cc46887210dba 0x15942ba846a91e7 0x259e189834092af)))) (q (q (q (w 0x23ec4b5c6810e09 0x23cc35588fd0c76 0x25be189833e92db 0x14324b8c2e904fd) (w 0xc5419e4973899e 0x1cc6399873092eb 0xea44444733800e 0x25de18a83131146)) (q (w 0x20439787d70e95 0x74c1e04979800e 0xa1405b86cc92f7 0x9f24bec651061a) (w 0x188c30182510446 0x23ec35d86b70bc6 0x1a5c38286710d02 0x23cc35588fd12da))) (q (q (w 0x25b625b85da91e7 0xf024bfc2450695 0x864152498183b2 0xcfa10cc2c50582) (w 0x1541414983862a 0xc2c13e4985861a 0x7ac0ff8092930f 0x262e18283d09313)) (q (w 0xcf24c6c21b04d9 0x1ac05f498f845a 0x264e111833c9323 0x23fa4cac65111f5) (w 0x1cf43a948f391e6 0x1d4e3cc873d8102 0xf4a4cbc0410275 0x24a4ccc30b03ce))))) (q (q (q (q (w 0xc9c1a3499b83f6 0x267e26684e6933b 0x11aa4d0c4c90a05 0x1c224d1c5770ace) (w 0x132428349a58afe 0x26a60e583c6934f 0x26ae2f786470c5d 0x15644d6c1d30b81)) (q (w 0x26c61958348935f 0x139a4d9c4c90a11 0x15fc38349b58ae2 0x1b8c2708610936f) (w 0x1d2c3eb879c89c3 0xd224dcc08108b2 0x6d40bb49bb8dc2 0x26fe3728610937b))) (q (q (w 0x1b2a3bcc7cb0ef1 0x147c0a649c18616 0x271618586c49387 0x271e45087e30035) (w 0x254646887eb12a1 0x24a4e4c4cd01a5 0x18124e5c7f1120a 0x11324e6c5e30c76)) (q (w 0x235c00d49cf8962 0x1dfe3eb877e91af 0x9fa4e8c55909bd 0x1c124e9c2410ca6) (w 0xc2c42449d58d1e 0x8f413d49d78602 0x1f5c3b149d985fa 0x276e25886cc8ec7)))) (q (q (q (w 0x13a24eec4bd09b9 0x11f420a49df8dc6 0x139a4f0c44d0896 0x1a2438249e38996) (w 0x279e194834693cb 0xd1a4f4c3990715 0x85c12749eb8472 0x24a4f6c2850506)) (q (w 0x98c14149ef85ee 0x6b404949f185ee 0xdaa4fac2d913e7 0xdca4fbc25f065e) (w 0xe5c04949f98dc2 0x27f6192834693f7 0x249a4ffc31306a9 0xf8c2254a0193ba))) (q (q (w 0x281600d8a0387c2 0x281e1cf86ef0e45 0xdc2504c9d70509 0x9fa505c25f065e) (w 0x10043084a0d84ba 0x28464e688c6941f 0x284e1ea81ad0799 0x285621086f10a11)) (q (w 0x24723cac7cb0f29 0x280629085191402 0xa0250bc6ab0e45 0x120c3814a1984ce) (w 0xec41b74a1b890a 0xc041424a1d8dde 0x1a243664a1f847a 0x153c3814a218602)))))) (q (q (q (q (q (w 0x183a512c6711447 0x1a3c3074a278d02 0x28ae2f7860c9453 0x24a516c23b0501) (w 0x9041424a2f85be 0xbe41414a318602 0x28d613180929467 0xa1251bc39306dd)) (q (w 0x24a10bc283042e 0x85a51cc3a10746 0x14842ef4a3b8caa 0x15e40f88a3d8962) (w 0x12a625485de947f 0xdaa520c6e309cd 0xdba521c263074a 0xbcc0494a458752))) (q (q (w 0xe3c0d68a2e948f 0x29260d48a2f8716 0x248a525c58f0e29 0xe544fd4a4d93a2) (w 0x280628f8a0093f7 0x293e0b183a70715 0x13242734a51865a 0xe3a52ac57f14a7)) (q (w 0x1bb43924a57852a 0x7c1a24a598b4a 0xeac1d6809294b7 0x297e32688c894bb) (w 0x1162530c3a50711 0x59c4e44a638f3a 0x299e210850c94cb 0xa0a534c6f506dd)))) (q (q (q (w 0xc2c1424a6b85c6 0x29861498a6094db 0x29be5308a4f0125 0xf52538c2f304f5) (w 0xb6c1414a7383fa 0x1b4c38a4a7585ca 0x29e637d837a94ef 0x29ee19f86d909b9)) (q (w 0x29f621880a1085d 0x16c253fc4bd09e9 0x1802540c1b50a92 0xf12541c6590cba) (w 0x18ca542c09f013a 0x2a1e2108a150dc6 0x1ca2544c3150685 0x108a545c38b0a92))) (q (q (w 0x1cba546c4270c9a 0x9544bc4a8f8fae 0xd5c1aa810904ae 0x2a4e2f186029523) (w 0x1cb6396879b08b1 0x1e6e05c82db0125 0x1b324f7c30f13dd 0x99c3174a958caa)) (q (w 0x100c2254a978d56 0x17c43064a9980a2 0x24a54ec6771537 0x6f41e04a9f85f2) (w 0x168426785029543 0x1a942fa862c9547 0x2a9e33c86c2954b 0x102c3084aa98d4e))))) (q (q (q (q (w 0x19143084aab848e 0x13aa556c5ef0802 0x101c2724aaf8996 0x1cac3e987549563) (w 0x24a07bc00701ee 0x91c14047558172 0xcb41c9838a9567 0x2ade0758344956b)) (q (w 0x9f2557c569155d 0x19143194ab98c8e 0x2aee2f786f10842 0x266a55ec11d06e1) (w 0xbc207499b83d2 0xa043078611090a 0xb0a55fcaab048e 0x10143084ac1852e))) (q (q (w 0x17c44ab87029587 0xb7410d82a492af 0x2b1e03a82c4958b 0x1cde22c87370f41) (w 0x12a23d0c25f06d9 0xc2c36644a98a42 0x2b2e0de83c69593 0xdba566c0eb0681)) (q (w 0x3c44c14acf823a 0x2b4e07584dc95a3 0x137a56ac6470c1d 0xfbc4ee4ad787de) (w 0x2b6e2c485be95b3 0x2b7630286d509b9 0x3c456fc55915ad 0x2b8e08e850895c3)))) (q (q (q (w 0x1362572c5e30c01 0x72c1e04ae7897a 0x1e7e3cf845895d3 0xd32575c12306e1) (w 0x12f426d42498492 0x2bbe0e983c695db 0x2b1a578c31b06a9 0x88c1a34af38d26)) (q (w 0x2bde08e814c95eb 0x273257cc1b502f5 0x8b44ba4afb845a 0x2bfe2f1862095fb) (w 0x24a3a5c74b0101 0x189217ac30305ea 0x4141ab43038832 0x2c0e36c84da9603))) (q (q (w 0xfbc5724b058682 0x40407e8978960f 0x2c2e189833c9613 0x258a586c6d109b5) (w 0x112a587c5e90bd6 0x1b841a34b1180b6 0x2c561f784dc9627 0x13a258bc0eb0279)) (q (w 0xd3258cc34b0dce 0xb8c4f94b1b8dce 0x10ca4f9c37106de 0x14442734b1d8946) (w 0x38c19f4b1f8992 0x2c8e2bf84e69643 0x1c22592c31306b1 0x1e8c22c4b278ce2))))))) (q (q (q (q (q (q (w 0x13b426485288f47 0x2c0c19f4b2989d6 0x1da595c0f11607 0xbf41e64b2d8916) (w 0x142c26785b0965f 0x1a1c3814b318a12 0x1bac355862c9667 0x1d0e3e88742966b)) (q (w 0x13da09cc0fd0271 0x16c1414b3781f6 0x2cee16583549673 0x2cf63e9872b000d) (w 0x2cfe03581ed0331 0x2d06261858b09e5 0xa0a5a1c3630505 0x2d1e1868b4580b2))) (q (q (w 0xaea5a4c2950441 0x183a5a5c237052a 0x19ac1504b4d848e 0x3ec2c48506969f) (w 0x2d4e0758b0296a3 0xf4a5aac7e30125 0x17bc59a4b578616 0x2d6e07d850696b3)) (q (w 0x2aca5aec47f0d99 0x193c3064ab380a6 0x2d8625e84f696bf 0x1b2a5b1c6d109b1) (w 0x183a5b2c49b092a 0x19445b3c6770be2 0x2dae078833e96d3 0x20625b6c0f115d9)))) (q (q (q (w 0x15405f4b6f845a 0x12f420c84f696e3 0x2dd618483d496e7 0x230a5bbc11d029d) (w 0xec40494b7995da 0xf8c2224b7b875e 0xe6c0494b7d87c2 0x11fc2224b7f873a)) (q (w 0x15042814b818906 0x6dc0494b838a86 0x1224332846a970b 0xdb25c3c6cb0d9a) (w 0x4540a34b8984c6 0x2e3608e814a9717 0x28d25c7c6510c29 0x28d61b7836d0232))) (q (q (w 0x141a5c8c25106a9 0x13543024b93822e 0x8fc16144d58daa 0x10422642c380e2) (w 0x2e5e078896e972b 0x161a5ccc059017d 0x1aac365458782fa 0x268c4134b9b8c92)) (q (w 0xf8420a48a19142 0x268e07587fe882b 0x2e1a5cec23f0509 0x1ac0c74b7d96fa) (w 0x264625a8990970f 0x22b445a858f1155 0x2e862a2838a973f 0x1d3a5d1c6710589))))) (q (q (q (q (w 0x3ec0a5474f8f96 0x1bc4210850a974b 0x141436f850a974f 0x21c04283b88a0b) (w 0x2ea634b86c48a17 0x2eae34282410c29 0x1da25d6c6f11355 0x7745d7c7490fa6)) (q (w 0x1b8428641dd8102 0x16f421584f29763 0x2ebe5d780809767 0x26e25dac4d509b1) (w 0xd5a5dbc5990b2a 0x19443664ba5974a 0x2eee37083889773 0x1ba25dec055028d))) (q (q (w 0x2eec391421d843a 0x18525dfc6650cd2 0x3ac5824bc18d0a 0xec01e836a9787) (w 0x11fc24486c8978b 0x2f263538722978f 0xf525e5c05b02a1 0x229c5aa4bcd83ee)) (q (w 0x24c1968bc496ab 0x4742824bc596aa 0xec01c8146979f 0x122424582c097a3) (w 0x2f562a0872497a7 0x49637a812506dd 0x1db25ebc54f1605 0x1f1a3b6c7870f96)))) (q (q (q (w 0x1164350879d0fae 0x1c398876488b3 0x24a3c3c15b0e63 0x15c4c8479d85fe) (w 0x2f6614a83889323 0x1752523c307148d 0x2f6e2d284b10a2a 0x8d439587d30edd)) (q (w 0x48c1b7472b800e 0x2f7e36b860297bb 0x27d25f0c5f30441 0xfbc21749f58172) (w 0x2f962c4872897c7 0x1a5f3c6970c45 0x3ac4c1472f8e5e 0x2fae377872897d3))) (q (q (w 0x2a3e0038a8f0eb9 0x1d3c0404bed821e 0x2c425f7c7610e9f 0x10843164b118842) (w 0x18fc4514bf18de2 0x178c3114bf39162 0x2fde1cf83d297eb 0x2d3a540c4991501)) (q (w 0xf8c2124b4f85c2 0x1ad624d86b4884b 0x109a211c3e30845 0x12642d7442787c6) (w 0x16ce24c85b28b5f 0x104a2fdc3e70bf5 0xf84208441387c2 0x10361f0840c8823)))))) (q (q (q (q (q (w 0x9b22d8c4990b61 0xb744c6426d807a 0x49e01d8126931b 0x4a2095c03b0255) (w 0x125425c41298076 0x17601c805c8973 0x1e6a207c3e1081d 0xea45f5479b8936)) (q (w 0x129e24684a697f3 0x16721fcc3d907f1 0x12442cd459d8922 0x167e248859e8b37) (w 0x1292350c4930d41 0x124c35144a5891a 0x17b61ef85ec8d47 0x28c2263c3dd098d))) (q (q (w 0xc6c1ab4a318ca2 0x2ff61968a4297f7 0x2a32530c32d14c1 0x18ec5494a8d87c6) (w 0x2b0633f8ac097ff 0x228254cc51f1531 0x19545a348a1914e 0x2a1e3788a86968f)) (q (w 0x27824abc3e712ad 0x23c52449e19406 0x29261ef8b0e9407 0x29ba22cc49308b1) (w 0x3c55f4a6f865a 0x2c3e5b28b7c957f 0x1a39ac735000d 0x1d3404040078e72)))) (q (q (q (w 0x1d263a480808e73 0x131a040c7510101 0x1ebc263474d8f5a 0x131e3d584c68ea3) (w 0x1c022f6c7c30bd9 0x1f4c3e247018faa 0x1d263e987488f57 0x1eca3abc7d70ead)) (q (w 0x1f5c39747ad8fae 0x1ebe3eb8a628e5f 0x1c022f6c7d70bd9 0x1f443c947018fae) (w 0x1d663e887588f27 0x1dda3afc7d10ebd 0x1f4426347778fa2 0x1dc63e58770898f))) (q (q (w 0x1e5a39ac7cb0e69 0x1efc00347978f7e 0x2063df8080800f 0x1df23a2c78d0e89) (w 0x1e343c5477d8f1a 0xf9e1f3801a8f17 0x6a1f0c3e10035 0xf9400d445b88b6)) (q (w 0xf5e1eb801a87cb 0x6a1f1c3e30035 0x234c00d446588ca 0x1ece468801a8f1b) (w 0x6a3dfc84d0035 0x238c00d47c391de 0x1f2e416801a8f8b 0x6a3e8c8e70035))))) (q (q (q (q (w 0x21ac00d47d391b6 0x1f5e45c801a8fab 0x6a416c8870035 0x23ac00d480d901a) (w 0x6e46f801a909b 0x11aa00bc01708d5 0x64235400f801e 0x11ae3f4846a8033)) (q (w 0x107220dc3db0835 0xf6c20f441d87b6 0x106e247841a883f 0x107a20ec48f0839) (w 0x125c212441f891e 0x108e24b8422884b 0x2632213c497084d 0x1f9c1eb47e9807a))) (q (q (w 0xf8e01f83e287af 0x11aa3c6c7ed0f19 0x125c546446b8fde 0x1ece3f587b28fdf) (w 0x1f0a3dfc7dd0f7d 0x1fdc3e247c38ffa 0x1f2e3ed87ca8f8b 0x1f4a3e8c7f90fa1)) (q (w 0x1fc446b47d38fe6 0x1f563ef87d48fb7 0x20b23ebc7e50fad 0x1f6440647dd8fc2) (w 0x20363fd884c8fe3 0x280a00dc7f50035 0xf84275482d8112 0x21ae3738333109b)))) (q (q (q (w 0x1192443c0170fb5 0x1b7431a48b982e6 0xc4c1ab46318c62 0x234e37384ea91a3) (w 0x34a46bc333071d 0xcd4266811302da 0x237e370838a91b7 0x2fa471c5e50db5)) (q (w 0xea41c448e7809a 0x22e41c548eb865a 0x122424284ea9173 0xc5c18c873291df) (w 0x15c25a80be931b 0xcd419984649407 0x2a362f886e894c7 0x141428386f10849))) (q (q (w 0x2ff402a809296fb 0x236e08a88db028e 0x24c02a82ff04f5 0xdc41b68119074a) (w 0x8dc12f82210dba 0x522600c32d052a 0x25e2601c8d101f6 0x177a602c3d70f1a)) (q (w 0x24244bc4c07896e 0x12142074c0991ba 0x107a605c6110c1e 0x25e23a9c48f0ea6) (w 0x162439242898512 0x303e1478458981b 0x1f2a443c019110d 0x271a608c019002e)))))))) (q (q (q (q (q (q (q (w 0x140a609c019002e 0x643df4c158dc6 0x1e041484c17802e 0x30663308781800e) (w 0x203260dc0fb17f5 0x1f343504c1d8652 0x30863308c1f8102 0xdea611c0eb067d)) (q (w 0x14ec0ad4c258dfa 0x5c00787d6984f 0x3c3ea4c298032 0x136a615c019002e) (w 0x5c3e24c2d8982 0x305e0078c16985f 0x33a618c8530d0e 0x852067c4c101fa))) (q (q (w 0x26e2619c28d0bd6 0x1c2a61ac58d0b26 0x6ec2a64c378d12 0x3c6094c398366) (w 0x30ee1f78adc9827 0x107261ec5e30c49 0x30d261fc7390f26 0x1e8a620c4a3093e)) (q (w 0x1cec621c5510aae 0x311e5258890988b 0x292a126c24d1585 0x156426d4c498df6) (w 0x5c3ee4c4b81ca 0x31364468019001e 0x313e0ec81cb1071 0x19f4615c8711855)))) (q (q (q (w 0x3c6084c518d1a 0x314e25e8c4a9823 0xbd2614c8bf1851 0x31561ea83cf073a) (w 0x221a1c0c1570701 0x19f43844887801e 0xff4322860c98af 0x12fc2a884da8c8b)) (q (w 0x316e1ce89ee98b3 0x1cba62ec6970c5d 0x164c38a4c5f87ee 0x1b6a631c6fb18c3) (w 0x1e1a632c3dd07be 0x67c38a4c678192 0x319e29d8c6698d3 0x442635ca8f0221))) (q (q (w 0x14bc26d41118b1e 0x69409b4c6d897e 0x1a3c3844c6f8386 0x31ce0e183c098e3) (w 0x31d61ee83d909b9 0x5642aa8c6d0a7d 0x1cbc3ba453f897e 0x136c23a855e98ef)) (q (w 0x1ef42cd84bd13ba 0x31b43a4874f0f62 0x1cdc3db855e8f63 0x136c23a84dc98f3) (w 0x123424885c298f7 0xf941f386e898fb 0x11c423784de98ff 0x320e19283489903))))) (q (q (q (q (w 0x3196632831b1109 0x31e2642c2cd0e25 0x31b426d8c7998f6 0x322607d836e990f) (w 0x216a645c6811075 0x1a0443c4c8d8d02 0x640078c2e991f 0x176a617c90d0d0e)) (q (w 0x1a1c6144c91895a 0x30be3408c2e9927 0x221a64ac6810e05 0x162438a4887920a) (w 0x3c00b880c920b 0xda64bc9150032 0x31ec3d14c9980e2 0x326e36886fd0dfe))) (q (q (w 0x1ce264ec64f081d 0x316c1e74c9f83aa 0x1bc45334c5b87aa 0xf741ec84d894cf) (w 0x328e19587dc9943 0x329624684910b79 0x1bcc2fb82690c5d 0x179c3994ca78c92)) (q (w 0x1a9c3904ca98f3e 0x32b636a86249957 0x32be18d810106ad 0x1b6a658c5e50c01) (w 0x1702659c3230982 0x137265ac19d034a 0x14542ef4cb78982 0x24dc480892f0962)))) (q (q (q (w 0x32ee32e86da9973 0x32f630086d509b1 0x1c4265fc30507a9 0x1a5c3104cc18b1e) (w 0x331635887229987 0x2f261d486ef1791 0x331e20089df0c21 0x332618e831f0e5d)) (q (w 0x332e3cf85970e71 0x3336197833107c1 0x258a667c29d0441 0xdc2668c4c3098a) (w 0x1b4c3894cd3864a 0x335e258844e99ab 0x106c66cc7930f3d 0x28de1968a3699b7))) (q (q (w 0x2a7a66ec6fb1165 0x86c1504a9f861a 0xcd40b3838a8437 0x2f661998bd899bf) (w 0x86a670c2310681 0x71c1e0421b85ba 0x339620583e099c7 0x289a673c51f09d1)) (q (w 0x9141a74a278ca2 0x33ae2bd8c1299d3 0x2df2676c6e709cd 0x18ca677c0fb0b12) (w 0xca46724cf18bde 0x2c661a58b190656 0x271a661ccc30e41 0x4da672c2430472)))))) (q (q (q (q (q (w 0x15a46754cf3839a 0x1c1c33f8ceb914e 0x7cc5ba4cf58e0a 0x19e4675870699ef) (w 0x163c2de4ceb8e0a 0x33ee2b4870699f3 0x308a67ec4190c41 0xb6c35a4cff8626)) (q (w 0x185216dc6cd0d86 0x13d2680c3e90d02 0x4145808d038db2 0x341e20184e89a0b) (w 0x1ba2684c56909cd 0x1b543104d0b8bea 0x343e37c89b89a1b 0xd52688c4c909c9))) (q (q (w 0x12f42794d1394ee 0x343e37b8d0e9a2b 0x1963a4874700c9 0x2cc437381bb0249) (w 0x53a3a3c5050a12 0x432598c0fb037a 0x19a41524d178186 0x8fc03882c50576)) (q (w 0xbc01a8280854b 0x346e32b89629a33 0xcf268ec1af0e49 0x35c19f4d1f97be) (w 0x1d2c39c872f131a 0x348e2c48cc29a43 0x34962c8858b1371 0x4aa693c1bd028d)))) (q (q (q (w 0x76c1e3412b8372 0x34ae36f84e89a53 0x1cba696c25113fd 0x13da697c0d901d2) (w 0xcac4e34d318db2 0x6dc3924d338652 0x140c28284d1024e 0x1ee42ce4d358b4a)) (q (w 0x34e620c84f89a6f 0x34ee3cf820b0e65 0xa0a69ec20b0679 0x1642244d3f85d2) (w 0x350e32a8b0e9a83 0x170a6a2c6550d95 0x1c8a04ec0a1013a 0x1aac37587210376))) (q (q (w 0x35262d287209a8f 0x1e6a5acc64316b1 0x1bbc1e783cd1a3a 0x1604609479b873e) (w 0x35360f783d49a97 0x2ea633186551751 0x17bc34282410c1d 0x354625886ca9a9f)) (q (w 0x64c0c7848b00f1 0x35560f180929aa7 0x352a563c301158d 0x18ba6a5c8a70ada) (w 0x2fc26abc6a50bea 0x35526acc6a50bea 0x16045994d5583e6 0x35760788ad89ab7))))) (q (q (q (q (w 0xbba6afc6431455 0x8a43994d61845a 0x359636b86049ac7 0x36c19f4d67867a) (w 0x8c44c6872f1ad3 0x1b5c5b54d6b8452 0x35b467588a89adb 0x1bac50b4ceb9166)) (q (w 0x35b602d8284942f 0x2c526b7c64b1669 0x12ec26488a901e2 0x35c61f78a7a962b) (w 0x26d44544d7381e2 0x26d628b8b151ae6 0x99c6bac6f306d9 0xc4418988811aef))) (q (q (w 0xfa459386009af3 0x22a428e857109da 0x201c4da88ab1aba 0x22b467583c70396) (w 0x26d6459864115de 0x73c5aa82c70e71 0xf0408c80550382 0xc44452837104f6)) (q (w 0xc4c44086f304ce 0x35ee57488069abb 0x227c19f898d1aba 0xcbc02789c69abb) (w 0xdcc1b6827b022a 0x99c13e4d7d84ce 0xb2c4ff864b1102 0xf040e081cf0e96)))) (q (q (q (w 0xba46ae80db0e5e 0x227c45288b1136a 0x8c411482231146 0xb341658622936b) (w 0x1ccc4c68d689abb 0x7040e78d5d0e72 0x14d40af4d7f8782 0x73c04c81830312)) (q (w 0x1d943c28d6100fa 0x8c419f8319131a 0x35746b04d819aba 0x13a26c1cceb0c82) (w 0x10644558b150a26 0x27c21a843307d2 0x201c3c48d83014e 0x360406d80e3000e))) (q (q (w 0x8a43208ceb113e 0xefc6b988a90462 0x22ca4dac8a3136a 0x2c5628e84ed0ae2) (w 0x201c58a897b1159 0x3c407183e91152 0x190467583450c0a 0xfe24dac9b51146)) (q (w 0x134c302860308ee 0xa0c08c8a9e962b 0x99c02d86f306e2 0x2c5431c863b1162) (w 0x220459e88070f1e 0xc5c18c80e301da 0xcf41a283110626 0x33ac45387e3113e))))))) (q (q (q (q (q (q (w 0x54258ac9b50852 0x2204133828313ea 0x229c3f183131af2 0x5340d58a9e9ae7) (w 0x3606133828302a2 0x360e0a881ab0299 0xefa6c2c119029d 0x229431d8d7f9afe)) (q (w 0x8c41148ceb113e 0x2a846014d87962a 0x16c50c88810a3e 0x26d43268ae9100e) (w 0x2c541118d871162 0x300e2ac8b2a962b 0x22b42908d73067d 0x2c5445480f11806))) (q (q (w 0x35ec4da805b0c9a 0x8a41188d7e936b 0x33ac44f88a5068a 0x26d4458863b01e2) (w 0xfe24dacb151152 0x281a1fccb3d0f1e 0x162c5d9478f8d4e 0x12fc1fa8d1a8b17)) (q (w 0x136c26f8c130982 0x22942a785750aca 0x22a438388a7113e 0x8a4118884719ea) (w 0x2c560718345045a 0x258217ec2fd14e5 0x3c430188a90ce2 0x8b419e83450dae)))) (q (q (q (w 0x26d444e82fd108e 0xbf458a880685fb 0x3c428d88a885fb 0x26241a285650bbe) (w 0x1ab4343822d1826 0x35444ed88470d4a 0x22c4258830b1442 0x18e4320863b1146)) (q (w 0x227445387e305fa 0x57a17ec8b3136a 0x33d445447318e62 0xcfc11680f1108e) (w 0x26264598313067a 0x47437a85131365 0x10942c588ab13b7 0xfe439984290f3e))) (q (q (w 0x1b6418b831901da 0xcf41a284770ce6 0x22941168bff139a 0x2cac45487e3113e) (w 0xbf445689891102 0x4544e1458b8c2e 0x162c67a884694e7 0x162e59588a91166)) (q (w 0x2dfc049811906e5 0x253c1b9c30905ee 0x162c45882670de6 0x26d444e89891102) (w 0x35f258ac7e3114e 0x1545bf8d791326 0x99c3798373162a 0x2624440858b1162))))) (q (q (q (q (w 0x26d444e88a70fc6 0x32d429d873086e7 0x170418b83190462 0x2c841a28137030a) (w 0xdcc40380e3039a 0xbf617e88ad113e 0x22cc1b9c54f0e0d 0x179465442fd85fa)) (q (w 0x1d3437b86da8b17 0x16342e047318f3e 0xc4c4c7474d8aa6 0x137436a86008fc7) (w 0x26d61168d1e9313 0x3c235833718fd 0x49a58ac019002e 0x1bb428685030a2e))) (q (q (w 0xf941f187d30b4a 0x32a623580170032 0xf8c01d86ed12e5 0xee24b9c4650fa6) (w 0x882675c08f0122 0x18d267ac2df05c6 0x18d6378864d0842 0x1c423aac1a90ea9)) (q (w 0x10642c786210d9e 0xdae4fc836a9a37 0xe2a419c8331821 0xf8c31949f9864e) (w 0x30462f782470476 0x1e72575c33115d5 0x38c409479d85b2 0x2d41404d5181e2)))) (q (q (q (w 0xcbc1f14d7384fa 0x35ee01784149af3 0xdc26bec6290849 0x1c926bfc32f04d2) (w 0x6c40944d878b46 0x83416489789b13 0xa126c5c1db06f6 0x199435a4d8d80b2)) (q (w 0x126c24c87209b1f 0x364e19587d69b23 0x1c8a6cacc610e95 0x36661d08d978d5e) (w 0xa826cdc3930799 0x1a5c3184d9d85be 0x368624284149b3f 0x1f0a6d1c32913d5))) (q (q (w 0x17026d2c2390486 0x91c1424da78ab2 0x1c4a6d5c0531b53 0x3446c44dad8d3e) (w 0x3626112873281a3 0x11226d7c26706e1 0x13da6d8c053080a 0x1b8c2754cad995a)) (q (w 0xcbc3d04db39556 0xbfc0268b9c8f43 0x9f401682829b6b 0x98c1d7836c9b6f) (w 0xec01e83709b73 0x139c24184109b77 0x15ac0074dbd89d2 0x102c6d985f10afa)))))) (q (q (q (q (q (w 0x90c1f24db39556 0x133458d8dbf8472 0x1c840dd85ae9637 0x19c0c74dc18e46) (w 0x4a619881289b87 0x14326e2c3a90e45 0x6dc1b64dc78376 0x1b442794dc986e2)) (q (w 0x258a6e5c58f1496 0x10d26e6c3ed07e6 0x26fc1a54dcf8946 0x178c18149bf805e) (w 0x59c0cb43038c7a 0x374e25185c29ba3 0x375625181db0b89 0x375e26881230a19))) (q (q (w 0x30f26ecc28f0cc5 0x9843174c3d8c7a 0x39456f4ddb8bee 0xf3c17b8d5495bf) (w 0x1b9c2814d55879a 0x98c1d2836c9bbb 0x1741404ddf865a 0x4940494de19ae6)) (q (w 0x1744f84de396fe 0xfc2114de5810e 0x3794016827c8847 0x37964f8826305ee) (w 0x379e37383610a19 0x1c126f4c54f15ad 0x191c6784deb8cfa 0x355467b8b7e99e3)))) (q (q (q (w 0x10043298a9a99ef 0x2ace3298ab29537 0x336e2c7858d19b5 0x10ee286843b0a0d) (w 0xdb2068c6f501a1 0x33c26aac393065a 0x183a6f6c2670de6 0x343427b4def8dba)) (q (w 0x22e46ce838e9a1b 0xcd400a800b08d2 0x151c2d8417382e6 0x18f430148b98376) (w 0x5c3e14d9d8bc6 0x18126f8c9190032 0x33ca6f9c3f30462 0x19fc3824df5820a))) (q (q (w 0x37e614b838e9bef 0x18126fdc2430695 0x37f62f1863d07de 0x37c266bc52119ad) (w 0x1f0a6f8c919001e 0x6640c9807102ce 0xb7c173866e9bff 0xfc2124e018dba)) (q (w 0x109e01f8426884b 0x34ca3f7c03f0fdd 0xf46be4d33864e 0x304e4538c129afb) (w 0x323260bc853182d 0x1a046af4c8d8d12 0x35663248d589abf 0x2baa6ebc6f51bad))))) (q (q (q (q (w 0x2144164aeb8dea 0x30c63448c30905b 0x333a322c5ef0c89 0x17bc56a4ccf8666) (w 0x2b8e37a8ae295ab 0x36e26a4c6ed1a91 0x194c6d54db98dde 0x36c63298db09b57)) (q (w 0x379a583c63d160d 0xcd44354de78dc2 0x33e18f80ce90d7 0x2c82619c3211865) (w 0x1a2c5634e03862a 0x34761d88d1c958f 0x2afa608c6471821 0x36ec4f94ab39566))) (q (q (w 0x2afe1ee8cd093e7 0xfe2152c00d0549 0x190c6a743f987b2 0x336e2488cda99a3) (w 0x14fa61ac4911869 0x12445db453f8dfe 0x332e2488cca976f 0x3102692c4911a49)) (q (w 0xf646e64c418922 0x36063258d809a9f 0x1ec2643c491190d 0x126c31847b18922) (w 0xfc3184dcd892e 0x17e46674e05807a 0x5ce0088172999f 0x3472067c0d9019d)))) (q (q (q (w 0x4c6004d1d8dde 0x336e1ed8cda9803 0x321a46dc01111b5 0x8b44304c8798ea) (w 0x381e33886890c06 0x277a704c5690e05 0x1832705c4010a3e 0x1b8c3064e0d93be)) (q (w 0x38460b5854c9c1f 0xa5c33d86a50cdd 0x1a2c33d8c969c27 0x31761288c5c9c2b) (w 0xccc2fb82371691 0x2ebe5d781de9693 0x385e3418677192d 0xdb411082df0769))) (q (q (w 0x13445c94e199b92 0xb6405a8b849727 0x2d601c83d5079e 0x31325c2c6790e09) (w 0x356c2b68e1b8cf2 0x1c1a70ec7070e0a 0x90c1a74e1f8ada 0x388e0b5838a9c43)) (q (w 0x2f0a712c2930575 0x184a713c2230a9e 0x120c64e4e298cee 0xf5264ec6130c1e) (w 0xc3c51c4e2b8616 0x1f72716c3d5079e 0x2043e64e2f8486 0x328e1948ca29c63))))))))) (q (q (q (q (q (q (q (q (w 0xd32719c0710589 0x19e43854e3591a6 0x38e611683449c6f 0x26220cac16b0329) (w 0x38ee320898987de 0x263271ec6a70d91 0x387444c4e3f8456 0x1b2c24086c49c3b)) (q (w 0x390e20588d29c83 0x1c1a66dccdb0c41 0xe541c64e458af2 0x39261cc83889c8f) (w 0x315c384868d1899 0x393607584da9c97 0x295e0b58a6314ad 0x3132727c0ed1319))) (q (q (w 0xd22728c5690af6 0x4c3d94e53864e 0x12243834e558012 0x311c4494e578e0a) (w 0x1a4c33f8018988f 0xb9c15c866e9cb3 0x6cc53783b719ea 0x27ec52e85f911ae)) (q (w 0xccc03a806b0032 0xa54009800d14ae 0x295e1898b008573 0x2d2a46bc29511ad) (w 0x4c46b81b30f3a 0x88c30142b98572 0xae615c8bd88f3b 0x345a46bc2611691)))) (q (q (q (w 0x2a3e07980df151e 0x2d2665080df0e5d 0xd525a8cb510e29 0x12f44a64cf58dae) (w 0x1dae3b581de9cb7 0x24a72ec6d306a9 0x6272fcdc91bbe 0x3732730c5810ada)) (q (w 0xc2c5b24dcd8c96 0x8b45ff4e638ca2 0x399e38683b69ccb 0xd1a734c22d0c05) (w 0x21c4193879d8f3a 0x39ae2f1863b1cd2 0x39aa736ce6510e1 0x178c7344e6b8ce2))) (q (q (w 0xc946c88cea9cd3 0x21c41e6879d0dc2 0x18e43cec5e31cd2 0x125424d89c10616) (w 0x33ae6e689110ce2 0x36461df82a917fd 0x1c9c48c86fb06f6 0x126c1a8831b0766)) (q (w 0x22fc048808f0932 0x88c5ff408f914e 0x19c46418e6c8933 0x2232453cdcd1222) (w 0x39ac67588a7011e 0x19c42308463185e 0x1d2a453cdcd1222 0x24663d782eb05da))))) (q (q (q (q (w 0x33ae3288245130d 0x229e42988a71229 0x9b2589c26f1625 0x1b9419283290c5a) (w 0xd1c24b80910936 0x2465b2826f1626 0x39ac04789fd1119 0x19c432582731222)) (q (w 0x2d92047c0910776 0x2ffc488864b12be 0x19c40478871045a 0x30bc70b408f90a6) (w 0x1184231808f121a 0x39ac3ce408f914e 0x243431c864b1222 0x22fc1858e630d96))) (q (q (w 0x19c424a849b011e 0x1a2470a408f90a6 0x23e04784610123 0x1822230c6ed1a69) (w 0x144c4d0446387de 0x125e11e834e892b 0xd3a24dc23f1c65 0x76c39e479d8446)) (q (w 0x21c660a863690a7 0xd22446c2ed1a51 0x3146c548a791a6 0xdf401283bf0782) (w 0x318c4ba89830df6 0x15e438548bf862a 0x24540478704921b 0x244637a8ace811f)))) (q (q (q (w 0x1d2a48ac11506e1 0x9145134b139a5e 0x305626683e496cb 0xd12694cd2f0f61) (w 0x163c53f4d359c9e 0x38560f783ca9b9b 0x3461b680d106d5 0x25e2719c071032d)) (q (w 0x10642794e4f8416 0x1c3b982329cc7 0x35c073873a9cd3 0x39b607884da9cd7) (w 0x2b3a737c0350821 0x1122567c6f5065a 0xc944bf4e7187d2 0x39d61f78ad29ce7))) (q (q (w 0x3ec73bc32d06e1 0x15a42bd88329cf3 0x15ac64b4e7b8afe 0x39f6491883f0afa) (w 0x11c62e084710b85 0x24fc42f85f51c25 0x3234342885e9c27 0x39fe20283e0991b)) (q (w 0x2512740c0fb146d 0x2f41414e838a22 0x2acc6f04e85816e 0x378632385ef1822) (w 0x13b255ccc111571 0x13b2303c60707d2 0x15140bd44098812 0x254a743c18f0332)))))) (q (q (q (q (q (w 0x23c0494953811e 0x27ee04789fa8127 0x28ba537c08f14dd 0x23c4cd4a2f811e) (w 0x255e04789569337 0x27ca4f7c08f13dd 0x23c52349f3811e 0x2f160478bc4948f)) (q (w 0x28e251ac08f1469 0x23c52e4a39811e 0x2dee0478b7a94bb 0x2dfa4fac08f13e9) (w 0x23c00c4b7f811e 0x30060478c008033 0x236a17ac08f05e9 0x23c00b48db811e))) (q (q (w 0x3e047800e802f 0x316a62ac08f18a9 0x23c54f4c5b811e 0x36060478d80953f) (w 0x33da3a3c08f0e8d 0x23c6d94cf7811e 0x378e0478de29b67 0x32a258ac08f1629)) (q (w 0x23c3aa4ca9811e 0xae604782b88eab 0x3962716c08f1c59 0x23c05a4e59811e) (w 0x397e0478e5e816b 0x3a0a047c08f1cc1 0x1f042cf4e618992 0x3a262bd8c289d07)))) (q (q (q (w 0x275649189d510a9 0x221a745c6ab0c5d 0x1c1c33f8e8d8ada 0x24dc2bc88409d1f) (w 0x24742bc88349d23 0x3a56332846a9d27 0x3a5e01d803d06d5 0x24a3cdc79b140d)) (q (w 0x1c8c2d68e998d5e 0x142274dcb7b0e4a 0x324a74ec03b007e 0x643d94c938cf2) (w 0x1aac32486c29d3f 0xcb45224ea18962 0x3a8e3558d48948b 0x1852204c57d0811))) (q (q (w 0x1c0a348c4070d22 0x3c3e84ea58d1a 0xf82753c0170032 0x11ac754c0170032) (w 0x6a755c40b080e 0x3ab600b800f0032 0x3c00b80190fa5 0x3ac62ba8ea49d5f)) (q (w 0x35e2759c4cf0a99 0x13443744d798662 0x3ade2b48df09d6b 0x24a75cceab0c21) (w 0x39ec73e4ebb84c6 0x35e46784e7b89a6 0xcb41ba4ebd84ce 0x15ec75643758752))))) (q (q (q (q (w 0x2aac75e86e89d7f 0x35e2760c6470bde 0x1b9413386331b6e 0x3b1633e86129d87) (w 0x3b1e2b685811899 0x18c270ece1d1049 0x3b2e3258ec98d56 0x1fbe31b87ef0c5d)) (q (w 0x3b3611182e904f9 0x367e12884171b3d 0x2aca767c04f0299 0x27d40a34ed18c8e) (w 0x99c1b583711d86 0x7b40a84ed3809e 0x3b5e02b80929dab 0x3b526c5c1c71b15))) (q (q (w 0x4640494ed980ae 0x2dec1b6836f04d6 0x21c102426b9b76 0x28b612f8a2c9db7) (w 0x3b766dd8b7b1469 0x1b12309c68f0c25 0x3b863618edf817a 0xc1c4c8c1ed1321)) (q (w 0x3b962bf84ec9dc7 0x253a359c6b30fdd 0x3c6544ee7953e 0x5c00c87c49953) (w 0x31407b4ee9801e 0x3bb60f680929dd7 0x23c447d8d630e71 0x15404948f1919e)))) (q (q (q (w 0x3bbe0a581510236 0x28a2778c0170fe1 0x13c64c4a298482 0x3bce2d587209933) (w 0x36f24adc64b12b5 0x24a77ac4e9005e 0x160a77bc1f903ce 0x1ac7434ef98906)) (q (w 0x2e6e25a8b9a9d0f 0xdc277dc26706d5 0x99c7698cf11af2 0x12c0f681489dfb) (w 0x3c062c0800e9dff 0x3bc600780191de1 0x3146c54f038af6 0x99c7688ebc9e0b))) (q (q (w 0x192c7694ebd8dca 0x3c1e3eb8ed18012 0x3c262188a7d008d 0x532785c16701a5) (w 0x276c2128f0d80b6 0x1122787c11d0a26 0x36f2016c02d006a 0x375a788c34b0486)) (q (w 0x134409180d31502 0x3c560f689f29e27 0x66401b85810819 0xcb408a8a649e2f) (w 0x3c560a08f1494cb 0x3c6606f80f31b15 0x3c6e6e481431dcd 0x192c31986e506e2))))))) (q (q (q (q (q (q (w 0x2b5278ec2670de6 0x357c340840f006a 0x3c860e385c09e3f 0x2b5a1f8c3f109b1) (w 0x6625dac3ef176a 0x35fa791c58100e6 0x31244594d7f8de6 0x120c78f4f25925a)) (q (w 0x20dc62488268907 0x34d669a833c9e4f 0x3362794c3190219 0x1bdc37c841d08de) (w 0x292c6e58ae70b7a 0x372c46c4cd98b1e 0x243e94f2b87b6 0xae47718a6f0022))) (q (q (w 0x30fe2478c3e9dc7 0xcfa796c58f1a29 0x3cbe68b810d0196 0x2eba3cbc7970ef5) (w 0x35a2798c3bf0146 0x73c39c4d698632 0x7446e94f338382 0xba43258ec283a3)) (q (w 0x1bcc08e8371077e 0x257c1414dd384ce 0x3cd6133805b0c9a 0xcb473b8dbb1e35) (w 0x3baa79bc6f304ce 0xdf41148eeb804a 0xc5437d89751306 0x3ce646c88ab1252)))) (q (q (q (w 0x13d411480c301ed 0x1b4419f833d1be6 0x190452586d30d9e 0x312445788a3113e) (w 0x33c479b8f390b1e 0x374c291842309a6 0x3cd413386f3025a 0x3ec73b8864913f)) (q (w 0x3ce62c78a7f1892 0x3b443ea4f3b90e6 0x1bcc08e8aeb1afe 0xbf44574ed184ce) (w 0x227e4bd889e9e7b 0x108c44f87fd1e39 0x21d244fcdd31e6a 0x21947688dd39892))) (q (q (w 0x227e44f887f1e6e 0x3b461e0804f1a4d 0x2bac6bf8f3f8036 0x3c727a0c267023a) (w 0x3cd47a08f1d8846 0x3c1a44fc89f0fea 0x1bcc08e8aeb1afe 0x312444e4f0784ce)) (q (w 0x3c1c4618f371e83 0x227e44f88c5119a 0x1bec27a8e791139 0x99c3798a4b0da2) (w 0x2db273cc8c30b1e 0x74c41f4f078ab2 0x37344914f378782 0xb9c3f74f43925a))))) (q (q (q (q (w 0x99c78d8cd29e8b 0x1bcc44f83251b76 0x3c6e2b68192913f 0x1f2c3ea8c030fb5) (w 0x3d263438c2a9e8f 0x440b38b870125 0x3b5e01c8ed6970f 0xf0434f81db0e9d)) (q (w 0xf1a7a5cce30e2e 0x3d2c3b04f4d85da 0x246a7a5cce31e5e 0x3d3e43a88371806) (w 0x3d466018f4b1079 0x20f47a9c419105d 0x3d5e2c08df09eab 0x63a780c56d1e01))) (q (q (w 0x1d840864f5983c2 0x127c34f8d0e9eb7 0x16f438a8717038e 0x1b6a7aecdd50b82) (w 0x3c641df4f5f9a1e 0x3c664c183c112ea 0x3ab20eec0a503b9 0xf027b0c6790ada)) (q (w 0x10647964f638b72 0xf946e380929ecb 0xb8c0a3804f00aa 0xdc478a8f1304be) (w 0x47437a8dbb06de 0x32846528f5c9b8f 0x3d9e37d87149ebb 0x3d9c4514f699162)))) (q (q (q (w 0x51a7aecf691eba 0x3d9c4e34f6b9542 0xcb428685891da2 0x371c3738331065e) (w 0x148c08e86f5084a 0x300c41e4f6d89a6 0x3b447a34f6f90f6 0x227c2128f131eda)) (q (w 0x47437a837104be 0x188a7a3c4d30a46 0x30d27b8c6cf0e1e 0x30d63898dad0d32) (w 0x3d742ac8ed10f95 0xcbc196850d0b12 0x10947a386e70662 0x134c291811d0dea))) (q (q (w 0x14327a3c89f1eda 0x12ec3688905920a 0x3c5678a81469ebb 0x20c47b6cf4b09e9) (w 0x17042ac858f1046 0x163c25e8351037a 0x3c547a78f6f028e 0x146402d84d3025a)) (q (w 0xed416c82829ee7 0x3dde196835d1eeb 0x3aee74b8ebb06d5 0x78475d86551eed) (w 0x16c0a3805b03da 0x163c4d78f269eef 0x3dcc1968f771e9e 0x3d1c28c84d3113e)))))) (q (q (q (q (q (w 0x3db625e8f6c9ee7 0x1fb43e987d50b1e 0x24c00880090026 0x3dd27bcc35117fa) (w 0x3aec1b28f790caa 0x146409681ed03c2 0x3dce7b98f4700b6 0x3dd611186550501)) (q (w 0x3d1c02d8f73028d 0x21744c789389ee7 0x153c61b8c9514ee 0x243c495858f19b2) (w 0x227c7b9887b11ca 0x3dce7a385190852 0x17027bdc1ed028d 0x29c1e24f7d9a4e))) (q (q (w 0x3e062a78c369eff 0x300c4188f5109e9 0x208a7a8c4bd0b1e 0x3d3c2c78f511b4e) (w 0x3dcc6938da789a6 0x146444f8351025a 0x1f4a693cf4700b6 0x280c10b82850062)) (q (w 0x280e02d8655153e 0x3d9c4554f5194fe 0x24c53f8ddf1ee7 0x280c0494f839ea2) (w 0x3c627c2c58f1bbe 0x3e1445586fb062a 0x3e0c248858f10ea 0x37344954f199e56)))) (q (q (q (w 0x3abc79187d29f07 0xe240b582990536 0x24c7b98f858716 0x2f127a8cf5114fe) (w 0x280e1bb8f851406 0x280c4558f7512e9 0x1b847a8858f10ea 0x50478c836706d2)) (q (w 0x45408c851901f6 0x3d1c02d8d270076 0x280c6e68f4e9407 0x3ec7a3851909a6) (w 0xcc47894a039a4e 0x349e0f08eec978b 0x19541414f13828e 0x3aec1b289f51ea3))) (q (q (w 0x1fec0a381e103da 0xd967bb805b1e2a 0x3c5641f8c0310f9 0x163c1b280fb14fd) (w 0x3d1c28c8f15125a 0x3d9c45443659406 0x280e2898dc7065a 0x213278ac0551ef5)) (q (w 0x1064218484d87ca 0x3dce20c8dca9e8f 0x148a6e9cdd310c9 0xd945018f75936e) (w 0x20d27bbc89f084a 0x3e1e2898f7b92f6 0x27dc3d98f730fa5 0x13c02a8093074e))))) (q (q (q (q (w 0x3e267b58bfd0072 0x3e2e4368f7310e9 0x3e247c6caa111b5 0x3e3e4bd8f269f13) (w 0x3ddc7c385231f12 0x25ec41e4f7786ca 0x3ddc49089b71f23 0x371a7bbc365113e)) (q (w 0x3e4e37a850d0dce 0xdf41e08f05077d 0x3c1601283150df6 0x227c2128f931ee9) (w 0x20da7bacf770b12 0x163c7c38f9592f6 0x3dd61b28f771eea 0x2ff45288f151395))) (q (q (w 0x246c62488a91ef6 0xd947ba85190a3e 0x1bec27a88aa9eeb 0x22fa7bbc7150da2) (w 0x12442c7887511b2 0x1c525cfcf77173e 0x3e5e27a8f778da2 0x163c7ca4f999f2a)) (q (w 0x3e6629189b71f32 0x246c7cdc58f1f2d 0x3ec08e8f990a3e 0x280a7bac3651eea) (w 0x280e7c38f930b12 0x3e1e78a8a511d75 0x24fa7c9c41911fd 0x24b27c4cf251f12)))) (q (q (q (w 0x3e242914f998b1e 0xd9444f84251406 0x147c4914a039eea 0x24b47c984f89f3b) (w 0x4747cccf99127e 0x3dd47ce8a0301f6 0x24a1b2c365113e 0x3c545fe8f87074e)) (q (w 0xe9c78a80929407 0xcb46dd8bfd159e 0x15647364f758dea 0x22747ba8e6d9052) (w 0x1bd438a8f5d0df6 0x3d7644f8519084a 0x3c4a7bac1e10125 0x1a043634f13809e))) (q (q (w 0x24c4c889ed096a 0x19547898a51153e 0x227434b88cb17fa 0x16c3f28c490e2e) (w 0x134c7ae88c30a46 0x230a363c36510ce 0x23042898a031e82 0x1b1e1b287e50d8e)) (q (w 0x26462898f5d1181 0x13ca7aecf071185 0x3e1e20c8f779eee 0x3d74460851f1176) (w 0x1b1c41489911186 0xd94433889f1192 0x264653f88c28d8f 0x230428f8d391175)))))))) (q (q (q (q (q (q (q (w 0x3ec08e88c31322 0xd9444f88c90d8e 0x12ec6e38e6c8d8f 0x2304212850d0dce) (w 0x1bd408e85130a32 0x1b1c2c4858f1186 0x320c44f836510ce 0x8e412187d286cb)) (q (w 0x1f6a4c8c34f0d8f 0x34e61a782390486 0x371e11c82430fad 0x1bd45058bc51e7d) (w 0x3baa736c519084a 0xdf44c1837b041a 0x22b437d831512ea 0x2374096817d1406))) (q (q (w 0x962775c4d30fea 0x189479fc72f0eea 0x1b4c36b83171b5a 0x35a41a2833d01da) (w 0x3e761d389f69ebb 0x35747cfc20b1811 0x11bc0148a490c4a 0x51c02084330862)) (q (w 0xf041df81bd039e 0x3ddc2ca85991eba 0x106477588391ad2 0xd4447c85230c7e) (w 0x3e8649388dd1212 0x3daa7bacf151ee9 0x24cc7368fa100b6 0x2a7c4c9827a9cdb)))) (q (q (q (w 0x1b6436a862504a2 0x23e431f841909ee 0x3e8649388770fea 0x2ebc49885e31ab9) (w 0xefc17480a31b56 0x36aa7d1c9090782 0x5f47d14fa5953e 0x28c1758bae9f47)) (q (w 0x9ea7d3c3c1077e 0x3e9c42c4fa9953e 0x4b47d1801b1802 0x3e8e0be88c51212) (w 0x24c45168fa50035 0x3e8c3fa86390c76 0xf046d68f309f47 0x5f47d188ad0df6))) (q (q (w 0x3cc64628909025a 0x57c1e380990305 0x1ccc60487651e66 0x1b4c18b80291b5a) (w 0x260c19f83451402 0x3cc441c80f11ad2 0x247453f85950b32 0x50c4938fa10a3e)) (q (w 0x3ec08e81150232 0x227c49988771cda 0xd9446288dd1212 0x8e4121801a8133) (w 0x266641809882bf 0xed21b2c26304f5 0x1f0a500c1ad1db6 0x282c5e28e6d9da2))))) (q (q (q (q (w 0x146421286f5023a 0xb425a8a34978b 0xa0c142836306c2 0x3b4608c805b153e) (w 0x28ea76dc7fd0caa 0x3b6c3e183bf05d2 0x233402d8f6b022a 0x195454f82829477)) (q (w 0x9ea798c7fd1db7 0x3cc27d0c237148e 0x3dac08c8a3b06d2 0x134c291805b119a) (w 0x233444f8bc5084e 0x82c3124a3b8132 0x13da798ca4901ee 0x3cc47d1c4c50186))) (q (q (w 0x25d44c1846f0052 0x10445a84310866 0x4b40be8f6b1406 0x10643fe891711da) (w 0x280c4bd88409407 0x280e20c8b410c7e 0x9444c987fd1f51 0x13dc36c86d50c4a)) (q (w 0x18fc07d81190286 0x249428f89010832 0x147c4808a031282 0x24bc4a08a3b124a) (w 0x233449b889f178a 0x1f1c351489f8132 0x28ee641887e9327 0x260a04cc099113e)))) (q (q (q (w 0x22bc470890b1e0a 0x1b9c6bc8ae2913f 0x3c1624e85c4978b 0x170a798cf7f0b85) (w 0x11dc1fc4f7f814e 0x27ca7d6c3171f57 0x4740a6814b0166 0x12c3e94faf8dea)) (q (w 0x24a7d8ca6f0572 0x5340a58a430166 0x1446bc4fb3865a 0x100432784449af3) (w 0x5346bc84249f6b 0x1bd408e87471f5e 0x3d660b18f589af3 0x3ebc5378fb11da9))) (q (q (w 0x22e41c54a6f865a 0x20ac41888be9173 0x3cba7d8c823104e 0x2ecc5734fb78ec2) (w 0x3dbc4904bb3897a 0x3ee634489a49edf 0x1d1a744c5691d11 0x12d42264747823a)) (q (w 0x20d47aa8f2c9f77 0x91c08a8c7e9f7b 0x7b410b8285029e 0x293c0498a9f00aa) (w 0x19441968ddf1b76 0x236445f88aa9f7f 0x3d2c5cf4fc1920e 0x3f042c78d1b0926)))))) (q (q (q (q (q (w 0x3f0e62488a29e97 0x2fca7a5cfc11e96 0x3da47e08f4b1892 0x3efc6e98fc10b1e) (w 0x10943a38351025a 0x13c2074bf38132 0x19445188ac71782 0x3dcc47d4ac78482)) (q (w 0x1d1c5f989291272 0x5325f9c099084a 0x39dc1da4f4b822a 0xf4044808b1d2e) (w 0x360c7d24fbf8076 0x3d2c3298a2d140a 0x3ec78c4fa580b6 0x293c76c80929e33))) (q (q (w 0x22bc7e2c32d1bbe 0x21e448588e1117e 0x3efc04c8bf31f4a 0x3d3c4bd8fbc97e7) (w 0x372c4bd8f549f4b 0x3e2e7c5887a9eab 0x1d1c7aacf551f29 0x270a7dec099084a)) (q (w 0x2646bc49c3823a 0x53c05d89f29f8f 0x10145028ccd022a 0x194c516844d0896) (w 0x25ec41d4fc980b6 0x3ef47e384271f92 0x2fce7df809917e6 0x3ef61f7822d15b9)))) (q (q (q (w 0x3b5604980551da9 0x3f2e1968ddf149e 0x31247b48f871145 0x3e2c7e58fc10b1e) (w 0x24ac57d88569ed3 0x1d1c7df8f6895f7 0x1d1c7aa8099084a 0x53a7aac099084a)) (q (w 0x293c04981ed1e32 0x246c7e0832d1bbe 0x53278cc05b1e96 0x22a453f8f6981f6) (w 0x163c6248fc51f97 0x1f5278cc05b1e32 0x97c13180fb1e26 0x21cc2c78f3914fe))) (q (q (w 0x16c7a58f1910ea 0x3ce61f486089e33 0x19bc31c86711dca 0xb7c173822313da) (w 0x28d400c8e1913ea 0x132c63f82631bbe 0x100c1fd80930dce 0x360c0a884e71482)) (q (w 0x15fc7728fb91db2 0x2647a58d791e32 0x16c5f985fd1f7e 0x28041b54ed99eaa) (w 0x18ec3124a019cee 0x1d1c20b8f6f0bc6 0x28041288bf31386 0x2647aa805b029e))))) (q (q (q (q (w 0x53a4e1ced9023a 0x29fc07d8bf39542 0x3d3c2c7897b106a 0x3dbe10b8a049e33) (w 0x46432a8a9f1da2 0x25ec7d88bf31f1a 0x3eea5f9c42700b6 0x3efc5f94ed18caa)) (q (w 0x16c76c89c31e32 0x1f4a4e1c0991eaa 0x19f43288b4d145a 0x32542b685811d5e) (w 0x290c7764bf39252 0x3b663708a4f029e 0x29fc27c841911e9 0x290c7bc89ca9ddb))) (q (q (w 0x1bd4370812d149e 0x290e04c814f03da 0x2fcc2c78f691dd9 0x1bd436e80991e96) (w 0x3e142c78eec9e33 0xe9407d8115027e 0x1b84527809317fa 0x3d5602a80390dea)) (q (w 0x31244548f651145 0x1bd478c8f551f82 0x3d962a78c949e33 0x24ac47e858f1766) (w 0x1bd478c89211272 0x103c3064bb39386 0x2ecc7c54f19969a 0x270c36f8b230dea)))) (q (q (q (w 0x28b45024bb38132 0x247c3298681169a 0x290c07d803b14fe 0x26402d8f4b0dba) (w 0x22947b64b4d8b1e 0xd440968b4d1152 0x1f425a6cc490b1e 0x194c2258a2d080a)) (q (w 0x28b473f4f699272 0x2fca73fc6530896 0x2c8c37a86dd169a 0x26402d8f4b0dbe) (w 0x1f7c73f8878969b 0x16c7a58f69169a 0x1bd421380991766 0xec5374b4d9386))) (q (q (w 0xfbc7a58a4315f6 0x23dc7e0891b1eaa 0x29be37a8f8b0132 0x10644518f551485) (w 0x3bb46248f7701f6 0x532537ca6f0b1e 0x29447d98bb38072 0x22fc7c188b101f6)) (q (w 0x3cac537890f1242 0x294637a8f8b0132 0x2bec1f486550895 0x109c04c8fc11dc6) (w 0x29be37a8a5100b6 0x293c01d83691db5 0x290e02d86e11486 0x29bc2c78c491f96))))))) (q (q (q (q (q (q (w 0x29be528805b0132 0x22c407d87f91db1 0x243c49088bf1f06 0x16c04c8f2b14de) (w 0x374a537c6f514a2 0x1bd4537887b1486 0x2645918b4d14a2 0x3e52521c9c30dbe)) (q (w 0x194c2254a518dea 0x29fa537c05b0802 0xd440968da71662 0x16c7a7858f0132) (w 0x270c37a8a431f4a 0x36f257dca431ef6 0x29444e14b31809e 0x2a647b74a519486))) (q (q (w 0x4645a6c655153e 0x16c786803b022a 0x3ddc20c897b105e 0x29442138f910b1e) (w 0x270c37a809915f6 0x16c5a649c39486 0x21e4601883a9487 0x3b3c1f14a51923e)) (q (w 0x4743a38aeb1416 0x3b9a3a3c2670de6 0xcb472f8dc900aa 0x2bee13386f31f82) (w 0x39dc7678331138d 0x13d407d8a0b06e2 0x163c5258c490da2 0x2bee13386f315f6)))) (q (q (q (w 0x1bcc57d8f3b10e9 0xb9c76a4afb84ce 0x1b9c3f78dc906da 0x2bec2bf8b231482) (w 0x3efc3a382670de6 0x1fbe04c89c30de6 0x13d407d8a010295 0x1bcc1338a4b0da2)) (q (w 0x3d12500c58f0132 0x28047ca4afb8bee 0x2862500c0990e8e 0x99c37986471822) (w 0x1fbc50089c2969b 0x230425d8b228fdf 0x53407d8a7f09ea 0x163c7c388bb00b6))) (q (q (w 0x45408c8a429387 0x3c1c4608a019e1a 0x163c7c388bb0fca 0x109c46189c31052) (w 0x219c04c88c91f8e 0x270c3a38e789387 0x3d0a3f7c0990fde 0x16c0a689c381f6)) (q (w 0x163c49f8f8711fe 0x33342744a43925a 0x3c5402789f30dce 0x3c925f9c14d0296) (w 0x5440f680931bbe 0x2e7a6d3cbf30232 0x369c02a80931bbe 0x290c5f980fb0232))))) (q (q (q (q (w 0x1fbc7e380991f7e 0x270c04c814c9487 0x52a4e1c7ef1f8e 0x3ec5fe809303c2) (w 0x15402d8f251f32 0x3f1c04c89c30072 0x237c79249c38fde 0x5340a883670316)) (q (w 0x333a0c5c6df09ce 0xda45cf83e10476 0x3aac7c480fb022a 0xe4027805b1b7a) (w 0x139c274856b0316 0x26452186df1386 0x1fbc79b87ef1f8e 0x3b3c198880c8317))) (q (q (w 0x99c3798d7f06e2 0xd9c07d8f9a86cf 0x2640c58747125a 0x62e3f788cb0fde) (w 0x29fc47c80fb1e19 0x1d7c3b543679f0e 0x10cc1e08f2f014a 0x13dc07d814d0082)) (q (w 0x4b447c863f0832 0x166425e817d06a2 0x231443b891d06ce 0x542052c0990316) (w 0xda602d83679542 0x249c49980a5118a 0x29604c8d790316 0x12ec27a85991f4d)))) (q (q (q (w 0x3bac591885901f6 0x242409680a51f72 0x249c0be8877118a 0x2960c580991af2) (w 0xa44c68f330781 0x1b4c36c8dad09ba 0x1dae078833f068a 0x188431286991a75)) (q (w 0x10cc23780291492 0x16541b380410862 0x18fc20c8f871eba 0x23e23f7cd6906a2) (w 0x249c21387ef1402 0x2643b5891d1af2 0x23143fa88dd1212 0x21dc05288391266))) (q (q (w 0x2960c589350316 0x35fc1b883310035 0x2bec3d0476b8de6 0x45408c801b0126) (w 0x1fd402780550ed6 0x23123b5c2670de6 0x2943a3876b06ce 0x1812052c0990316)) (q (w 0x320c052418b95ea 0x36fc1f084e8814b 0xd2c6fd803b0472 0x30546de4367829a) (w 0xe41a58239048a 0xd9a3b5c05b009e 0x1fbe192876b1e96 0xf1a4e1c22312e9)))))) (q (q (q (q (q (w 0x240432a828305d2 0x13dc049841904c6 0x360c07d81bd03da 0x25043fe8f6b02a2) (w 0x21046bc892f097a 0x26446689371806 0xb1c3a74a43814a 0x345c0a587611eea)) (q (w 0x3ec2db84a309b6 0x13cc5b084330b22 0x16c480863f0832 0x24bc25e8a430082) (w 0xd4409689411af2 0x21043fe89170132 0x16de05289371806 0x26405287fd1b01))) (q (q (w 0x381c3814a438b6e 0x155c2a8858b1286 0x2b9c06f80f30a9e 0x24f432083ef15b2) (w 0x16c480842319e2 0x99c3a3892f1486 0x23b404c85b70de6 0x16de0528937122e)) (q (w 0x28ea521c7570eb9 0x29449280a50b6e 0xc5c18c80f68b6f 0x9410580f69477) (w 0xcfc19e862515f7 0x13dc36c86d5098a 0x18fc20c8a0301f6 0x2402501c8ed025a)))) (q (q (q (w 0x24bc2138a031402 0x134c3fe89411af2 0x5f43f7887f126e 0x280e1168d669403) (w 0x3ee4772886107d2 0x33c449e86411286 0x1d1c79a89010846 0x21fc50086f304ce)) (q (w 0x233404c85b70fde 0x25ec49b4099814a 0x233404c85b79082 0xd42744099814a) (w 0x134478540a59b7a 0x280630f87168e8f 0x2e7e42d83ef109d 0x13041ab80c309b5))) (q (q (w 0x2fce650872f1992 0x63c01b85451df1 0x307a60ac0710332 0x1c5438b86f70926) (w 0x33c60388f16983f 0x34cc1f186fb1209 0xca419586e70dc2 0x1e442ab87ae920b)) (q (w 0x107437b86f919b2 0x3cac7968a4b091e 0x9443184cd989de 0x1ddc12d4d178d2e) (w 0x33d43cf871305a6 0x154436785e50bce 0x18245da860508f2 0x31042174d3b87de))))) (q (q (q (q (w 0x369e0518f7e9af3 0x19fc00b800f0f65 0x36fe19386e89b7b 0xd342f082230c09) (w 0x3c6a6e9c3271b7e 0x11e43044e0782d6 0x43a73bc3f515ce 0x1ce45f9875f0002)) (q (w 0x66ea8cb50e96 0x2fce39a875b01e9 0x1d1a1dbc1ad076d 0x16f23a3c335022e) (w 0x232a0eec5c103ba 0x273469d4e79992a 0x179c2f28c449cff 0x3b560198410988b))) (q (q (w 0x214a5b1cb630e25 0x15a475f4853838e 0x37763708ddc9d7f 0x285454086e71171) (w 0x1a5c43848b9974e 0x1b4c53b87130b12 0x1bc41ad835704a2 0x332436c83f090e3)) (q (w 0x3754000874b06ae 0x2e9c07d887087e3 0x337438a48718842 0x1b9c5ad8356974f) (w 0x19646a74b5b8622 0xc7c5ef87130c0a 0x2f7e36986d7063a 0x27864f080350895)))) (q (q (q (w 0x136423788530f45 0xb4c2a785bd0b82 0x1bdc37c8355192a 0x1c5453b87170da2) (w 0x2d6e3708b5a88df 0x336e37b870f19b5 0x11be38b849308dd 0xd5266ec0a712b1)) (q (w 0x3b6616582cd19aa 0x39e276dc59319ba 0x2b040074e798a9e 0x15b42c080710496) (w 0x37e400b424b98e2 0x30c26fcc33502ce 0x15b400b4c318cf2 0xedc0c7819300ea))) (q (q (w 0x337c1c782970526 0x1c5a1dbc33502ce 0x367e4ff8f2d1b3e 0x221a771c6791855) (w 0x1c142b68ee58cf2 0x1412775c7071cae 0x6cc0bb4eed8236 0x27fc12b8d0e82ef)) (q (w 0x30b277cc3130db6 0x13040874c2d81be 0x101430a4f0b897a 0x3c5e2b48eaa9e1b) (w 0x325260dcc1b0a0d 0x128439e4f1b8afe 0x128635084590f9e 0x1c5c2e182d30c3e)))))))))) (q (q (q (q (q (w 0x1be41aa894b09e6 0x1c5436986d10dee 0xca41f04f258b1e 0xe240bb838e9e5f) (w 0x102414b800e82ef 0x132c26683e50712 0x1c52204c2b90dce 0x2d444684cef99de)) (q (w 0x3ab633c8eac96a3 0x2d244c682250679 0x1c5279dcb0301e6 0x3cec2ab85b91a1e) (w 0xbac17687390e96 0x3cee67183bf0782 0x3d0e397888d0e95 0x220c44588851e75))) (q (q (w 0x38be11c8e2e9e8b 0x218c7aac34f1362 0x3da604c8f451ebb 0x3dd47b6c2f31c49) (w 0x3b1c0cc8f6f8282 0x1f7411f80711582 0x22fc44082b9076e 0x222c4428c03104a)) (q (w 0x218a7bcc8830fc2 0x3da44228f79092e 0x3db40494f698132 0x3b1c0cc8b3f03c2) (w 0x1f7411f80711582 0x22fc44082b9076e 0x300c7a28825108a 0x220c3f0888b110a)))) (q (q (q (w 0x16c5be4b3f8132 0x3b1e2688117029a 0x9ec6ee86551af9 0x35f60278dfb050a) (w 0x22447638e2f069d 0x1bec38a85890b1e 0x2cfc4318e531102 0x26444787e11ed2)) (q (w 0x37be1208dee967f 0x2717c6411cfd 0x612b8b07144a 0x356c3258d57182d) (w 0x2124000885d0de2 0x6277825110a2 0x163c7968a0119b1 0x280629188570852))) (q (q (w 0x1d3c12b8f1f10b9 0x30b46ea810f0ec2 0x32542c9854f0b02 0x212c4ff88d108de) (w 0x2124601882110a2 0x387c0004e7f909e 0x216c5cf8e2f0452 0x214442588d11cfe)) (q (w 0x28042778c031042 0x280428c884f13fe 0x659f812d13fe 0x27fc1df825112e1) (w 0x3b32428cb0b0446 0x27fc1df8b0b04a2 0x238439749718ca2 0x43c112822d0eba))))) (q (q (q (q (w 0x3cc06f88d11616 0xc4c1e0833f038e 0x13bc09689711403 0x16c32a885092e3) (w 0x32d24b8c9710a46 0x1cd43b0810f1cf2 0xcf407980df044a 0x13bc45b812d067e)) (q (w 0x3c7e1f78e2e9d9b 0x234476688c7045a 0x22ec45b88bd0626 0x187c4644f458a32) (w 0x163c4ff87171b3e 0x367c30f8a5e9b3f 0x297e2c789ff0e2e 0x3da629188c31e5a))) (q (q (w 0x2cfc00089711e8a 0x89411580f68003 0x23444bd8b0b0186 0x230446a8855067e) (w 0x2cfc189812d0002 0xf1466e85c48003 0x2d24129874f03b6 0x32d4087875d0ec2)) (q (w 0x37c384854f194a 0x2344189834101e6 0x1dc43b0497193fe 0x3cc06f810f046a) (w 0x25c4105833f19c6 0xa9c18985fd0d1e 0x2c723b8c9ff11a2 0x95420f8739150a)))) (q (q (q (w 0x1d7c397879504a6 0x1e56087875d0ec2 0x1bdc177878b1885 0x71c65a8715078a) (w 0x1e5403f807d0b26 0x33c45388f748f17 0x39543d9804f047e 0x20bc45182b9076e)) (q (w 0x124c248871692e3 0x19043b9823494e3 0x82c538878b000e 0xae41db87c4846b) (w 0x741188a51113e 0x16ec21747738672 0x238465086410782 0x1f122ddc3db07b2))) (q (q (w 0x294444f82b91932 0x130426e83e907de 0x16ec11a80c101be 0x23441538339025a) (w 0x25c211ac22313fe 0x1dcc11a88cf117e 0x9443b88a711616 0x300c46889ff01f6)) (w 0x2cfc0008099025a 0x2bca11ac51909de 0x16ee7ba840d05e6 0x227e3b8858f08dd))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,345768926170837258118445978055356174835765),(3,1823994135250616324),(7,128657491853445),(11,128657491853459),(12,128657491853475),(13,1008895386771816544),(22,8560226109437932511365),(46,900803498022609028),(50,193141617416327579002919297028),(64,1824000733125787664),(71,1139539363417579677),(72,15906586797),(73,95668115996806),(76,1144037463540818073),(78,53332622319625),(82,8412688192243150422181),(90,106113610735753),(103,382836206641291283),(104,7010587004609114628248),(123,207993875130472238561800372228),(136,688333048816540419273290604562),(146,968378385771675807),(147,819742003801809042),(148,7896030720696392024215),(149,1004420376862843026),(156,247711724743057416),(175,1008905833407463520),(185,120409074008211),(187,8043622687135627444370),(197,6678523052597913075780),(202,8117553783565672751244),(232,436900845800628241),(238,1967626492089769514082201051037720),(267,127555161317512),(268,71335257271255916770336908),(269,128654404575399),(270,1108009767241310371),(282,23204159841824758382100439489819406564599316095029),(292,125906229543085),(293,9335083928427649278085),(294,8560320698774204096645),(309,77078097838949006170071184),(310,1035927981531652258),(324,12961311744027297408778765592864882692),(338,6862981524623493144709),(348,102815948365981),(353,1062944631225032837),(365,9372008967614943248592),(378,869292046472691846),(382,837725059920863261),(385,463926292795432998),(434,824255500577439880),(435,65289853387414775060906120),(436,118760745934913),(437,104465886920854),(441,2072669),(442,9408947465916823945366),(448,4501271293853754957843),(475,628950011599455802446010622099),(491,89070240825411),(496,887298196832829572),(497,109412279795844),(498,950348591616016516),(499,1022406185653944452),(504,8861379627668990200741104384173782220092161114136),(508,25390246441303525124358148),(516,534854480056560543610554261638),(518,1026937276964864197),(519,954875284611965060),(520,1026932878649892996),(521,1026937276696404100),(522,1026937276964839556),(525,179226167279687),(526,179227241021511),(527,179227241136199),(529,14362935495),(530,15436677319),(531,15436792007),(541,74357535088955371766227094),(556,33551602663466231138893870),(557,923326993851793540),(560,77077323008161509486805144),(561,3984965149813551734820),(562,986377388634980484),(563,1058434982672908420),(565,128657491853447),(567,5132016644648839185924432970915895),(568,53332622811168),(577,76473081517833174044442821),(586,9076798001594171441305),(587,1482925),(588,90716957892709),(589,1062946280693801093),(592,18445188629502782599727259929853411358),(594,1513254010118275088),(595,1513262256791060496),(596,8302025737800751775897),(604,1008921229187940496),(611,14647120165776485146642),(618,3837377677628765667349),(624,8560320693827207323812),(642,999917878962077846),(645,1144019321196298385),(671,409874299294556180),(707,9298154428528259072029),(709,250093812170447533426222448644),(717,12913153249393756520478),(718,12913288357932669026334),(719,12913288357382577635358),(727,1008928926708973726),(728,1144037465621479582),(729,1144036915530088606),(731,1144037461124431937),(733,2821354640361354581304615496563055111533936774),(758,14499618279578013556770),(765,1053968771944571042),(771,66498890031570548171751460),(777,9335083949869669654692),(792,1071984270166769830),(794,1071983719337238694),(802,1062976521022054601),(840,8560320691627646886052),(848,1648378493627318318),(849,1648386740300103726),(857,77078097838972648086167718),(858,1144045712696983726),(867,963869837133758550),(896,14499708363115835637818),(917,30225580658762185879732228),(918,14352044320389790793794),(919,1769950939722170372),(920,4460688068078809726915169061851819083729092626),(921,1787965338231652356),(922,1805979736741134340),(923,14794766178158820032578),(924,1783468336479453200),(925,1842008533760098308),(926,1842015131635269648),(929,3252489),(930,3350793),(931,968376734759198867),(932,1751943139087859728),(933,1765453937969971216),(934,572010485097168925),(935,1805986334616305680),(936,15052948535398095282194),(937,3763523139640452431888),(938,797232802361991302),(939,3219733),(940,3252501),(943,3252503),(945,3219739),(949,7969952806080905158793),(950,2498849),(952,42041480466853773930200034458682695704),(953,23204159847268445018768386303110283849909573820421),(955,3252519),(956,3285287),(958,3350823),(959,3219755),(960,262463237301822896466661883908),(963,222849155601905811259270512644),(965,6378172953889741701412706425770509781274119005036146854084612),(966,89070240825423),(967,140203504705719),(969,3252551),(970,77830900497310460953291809218439065893359782109265924),(971,2679079),(973,140200686051462),(974,1482789),(975,14610298737421724516418),(976,135252682399907),(977,15053020595190753755202),(981,3187055),(982,3219805),(983,14499618272979467206722),(984,237713202667162534831567568912),(985,900808995714924616),(991,774708206148550700),(993,1144003375592931454),(994,1026909785281298532),(997,729668911339962396),(1000,1035916984536039526),(1001,963859390498111574),(1002,810737003167514676),(1003,864780198695960640),(1005,954852191243370580),(1006,819744202422255670),(1009,55529028624429),(1012,126456052408487),(1015,972894629782790297),(1016,729666712316706840),(1030,138549337931908),(1046,102816283893919),(1049,1053962173263609884),(1062,8117526748223073468548),(1064,1044909884703170613),(1065,15089873544343584096289),(1077,8117526761969183408260),(1080,69823657410009292382134327),(1091,1053962173800874068),(1094,53330676391953),(1103,344403807984540395763101813551350141067288),(1104,8634089657920746111004),(1107,120960574849205),(1116,628943363688170165235975938198),(1119,38386973792431835131109429),(1128,3691421718),(1129,120960574849203),(1131,127006143783075),(1133,7859155249146639884435),(1135,135802438246554),(1137,549497985189953586),(1139,7674638256168252833925),(1141,140200283398314),(1143,130306423800013),(1144,37887054540070218333315048551659732996),(1145,140202632347720),(1154,7932915201644019351679),(1158,139104060448925),(1160,968378385771675801),(1162,9076622340864584392851),(1164,2150158270771006118245676060352542),(1186,8449599696438547857609),(1187,436899197472735261),(1188,51682885427222),(1189,53332152868895),(1190,391858252256043033),(1191,127005875372168),(1192,900819442350571592),(1193,1013405584475791494),(1194,12148162733),(1195,1139540463466602721),(1196,2877912777172151681040),(1197,130857723289773),(1198,130857454805137),(1199,1450049),(1200,139104060448981),(1201,262470492037476332791580999684),(1202,17614319690375003757726382732043501572),(1203,30240126828564),(1204,864796144299327633),(1205,2072805),(1206,1013431976714305681),(1207,3691421716),(1209,77077212341178725563400278),(1210,3959857188),(1211,9408740302525538148403),(1212,193138595101796557928137883652),(1213,6510092317),(1214,129757741351057),(1215,15369412786),(1216,6510092313),(1217,3959857172),(1218,127554490146961),(1219,127556302192804),(1220,3984965149813551734804),(1221,106115624181920),(1222,1787965339506991108),(1223,55528894382125),(1224,117659892072534),(1225,1765480330611736622),(1226,128106527227976),(1227,75318694191126),(1228,106115624067225),(1229,1013405584475758726),(1230,12550840484),(1231,120960776315027),(1232,9076798002144061595846),(1233,5756068744873541599253),(1234,139104060350621),(1235,9076798002144061595798),(1236,35737349365785),(1237,1108016365720871078),(1238,436900847075991581),(1239,436900846606229533),(1240,1482899),(1241,9076770979996407218326),(1242,486445941139087405),(1243,16980287645),(1244,262470492037476332792386404368),(1245,2023605),(1246,1004422574141300882),(1247,8560320674032709083269),(1248,130857454665921),(1249,11073445941),(1250,130857723297985),(1251,837758600931737658),(1252,959364587500781715),(1253,954858789118541908),(1254,56631627382820),(1255,8560302678878136615048),(1256,436895897662758932),(1257,8449514106052710547592),(1258,125908309147692),(1259,11878793260),(1260,869294245496012936),(1261,968391031162069145),(1262,47834460618772),(1263,124809067012292),(1264,574473094970082794893888233608),(1265,120960977666261),(1266,2072749),(1267,12148048035),(1268,1148524020402372762),(1269,12148162723),(1270,70126110063690805182267524),(1271,106114751643782),(1272,1044941228704391304),(1273,9076622340864248823952),(1274,105015240040582),(1275,104465886896278),(1276,104466155479194),(1277,869299743993495686),(1278,12282405028),(1279,3691421734),(1280,4624629575995243581404577509253144),(1281,468429891147571245),(1282,574469467638996418572978274436),(1283,140203706032311),(1284,1044925282630762540),(1285,135252212474006),(1286,8560081979953923776648),(1287,8560320698775009566884),(1288,8412580045369423429668),(1289,12953452703),(1290,8523368657784919367830),(1291,17114652862),(1292,1044962119425228936),(1293,16980222149),(1294,1148518522240098454),(1295,127555496943752),(1296,139103791874221),(1297,16980475997),(1298,16979435613),(1299,139103590695076),(1300,1139538264443338925),(1301,1062977070912282820),(1302,1044961019913592968),(1303,6899884012822066233478),(1304,15369347208),(1305,127555094233224),(1306,74355948493304302486552710),(1307,1107991623756079254),(1308,1148524020670529670),(1309,207993875831552098353417461764),(1310,1013430875927609497),(1311,1139534414273028249),(1312,124809335472341),(1313,2285845),(1314,1148553157460549782),(1315,97318390186118),(1316,31133492715770148257153028),(1317,69827176439895),(1318,9298113829601494147092),(1319,842273747578904733),(1320,8412670159699074383969),(1321,120960776331477),(1322,1139529467410686109),(1323,47832447229977),(1324,140202833797310),(1325,29139474128901),(1326,1148522920890466438),(1327,33400747931206002067158108674401427509),(1328,102816619552941),(1329,986391134744920196),(1330,7859155249146438557843),(1331,8523395679382683590806),(1332,968378385771675798),(1333,1044940128723001480),(1334,127556302176392),(1335,8449581680389965529241),(1336,1040463),(1337,7859218299540953260168),(1338,131407210209416),(1339,8523595827),(1340,69822948196394),(1341,46733808017428),(1342,468414498119122961),(1343,51682885672982),(1344,139653010940059),(1345,499958389490360388),(1346,4362215433),(1347,70126220906306276448059542),(1348,32439150084116),(1349,77078097870493995576549554),(1350,1108014716319056050),(1351,1724168240718031729039991730528277),(1352,2089303614319446410262867207127044),(1353,486445941273698340),(1354,129756332368048),(1355,9408947490659057287351),(1356,8560248627436069265541),(1357,1062978720045375689),(1358,129208187396292),(1359,11879563398),(1360,1318977),(1361,9076811514592278274246),(1362,1108014716520554694),(1363,1139541563380924624),(1364,1148557008972873936),(1365,1044961022799683717),(1366,1040457422299799716),(1367,139102919499972),(1368,8449599696438547857613),(1369,1044961022799298693),(1370,106115422937242),(1371,46732801245209),(1372,9076838541684915880082),(1373,1040457422434017446),(1374,9076766458802244731033),(1375,32039744327098153717481476),(1376,9335110950025413558412),(1377,8560320698774203957381),(1378,128655344099495),(1379,8449563658842751082649),(1380,129757943038145),(1381,10805059632),(1382,382835108740366361),(1383,968378386040152217),(1384,46733204037661),(1385,382851052867067929),(1386,129757876101284),(1387,454914145604149268),(1388,454911396825079828),(1389,1004356049392238624),(1390,3837377677627759034388),(1391,3726679198787327729689),(1392,3726679198787327926301),(1393,7969961829224420925593),(1394,486445941273698372),(1395,50583374045252),(1396,4362313753),(1397,118209782268051),(1398,50583374045204),(1399,53330676416541),(1400,3959873574),(1401,9334975835989278490781),(1402,12148162597),(1403,972895729294188680),(1404,1004422576154566802),(1405,207993875314980213894766829586),(1406,55529297059885),(1407,495453140528439366),(1408,47832447205401),(1409,50583239565332),(1410,414377898519330836),(1411,486445391383535689),(1412,1582191373794443236556237485244420),(1413,3691421732),(1414,67626139820052),(1415,70125851980432551737630896),(1416,70126220906306276448305305),(1417,1724197954905493782593444966998032),(1418,74357571964423071751127220),(1419,382835107532316680),(1420,8449581680388623073414),(1421,117112149811334),(1422,3837359656632313847816),(1423,120960709206217),(1424,29140413816857),(1425,1139529467276443805),(1426,30240126844950),(1427,16980344941),(1428,8265132254051312369816),(1429,50583239565341),(1430,995381289220677764),(1431,12953567405),(1432,68916741670855888258408585),(1433,16980345037),(1434,1148545463832297670),(1435,83018967040070),(1436,1044945626281066649),(1437,30239925608495),(1438,1751936541212688388),(1439,5152358504695070872783437035216950),(1440,53332421566534),(1441,8560149538347186053256),(1442,1044945626281066641),(1443,13490241681),(1444,118780356360881986638880772),(1445,842269898952695948),(1446,1040457420286083208),(1447,131403183644834),(1448,609131789255712062669834346549),(1449,50583239565337),(1450,837765198806908986),(1451,12953567392),(1452,140203236565190),(1453,999917878961922103),(1454,1062977070240997552),(1455,1062975421309067460),(1456,47834460635158),(1457,572017631990292548),(1458,139103590695093),(1459,129208187396260),(1460,15772459172),(1461,46732801359901),(1462,414379000178581533),(1463,8412399873894994190360),(1464,7674638256168789745804),(1465,463918596079820822),(1466,12953321617),(1467,7969961814378463568008),(1468,7896071205259382882324),(1469,1148522920622030982),(1470,67103352950441143751065734),(1471,869299743725060230),(1472,8560284664479895593158),(1473,9076793500193768792262),(1474,2072811),(1475,56523702313132271911280787),(1476,1107989974220161199),(1477,824246703007883400),(1478,972895729294246041),(1479,129757741613220),(1480,11207630898),(1481,9076798002144061104275),(1482,8560262142083443769353),(1483,46732935602205),(1484,7674750854956036792460),(1485,1148544912062808209),(1486,1044931882184147077),(1487,8412616112100734443564),(1488,995415926924337330),(1489,792728653180010605),(1490,972865490710356018),(1491,138550948388958),(1492,584368453558938537349526339626),(1493,127558718357677),(1494,1071983720276877478),(1495,237708063293524588113074257936),(1496,8191322758108935512214),(1497,118757524684935),(1498,3837377681477190885412),(1499,314468810017979606455774724112),(1500,129757741711536),(1501,135802438246570),(1502,87971199107217),(1503,1148548212879507643),(1504,1044961020786090148),(1505,414377898519330841),(1506,7969961814379738636420),(1507,130856716443824),(1508,140203504656567),(1509,118760745992345),(1510,123708011577501),(1511,8191327264457341984921),(1512,10738671751),(1513,995408229403304106),(1514,1148553159742546110),(1515,121501739556884),(1516,104466155413667),(1517,1148541614803312841),(1518,9076766462650871070867),(1519,2576123541720631213462041112502308),(1520,8449410519962276364451),(1521,3837377677628564643910),(1522,1148553160883159135),(1523,1076417492459208742),(1524,46733204037657),(1525,1148548761762906295),(1526,212945635287622766860785827844),(1527,1256547180077105168),(1528,8781695141208057897161),(1529,163423802475829897463320428548),(1530,495453140528439334),(1531,1148524020133920928),(1532,1148548761762881719),(1533,3959873558),(1534,102816619552918),(1535,59380540940324),(1536,842273747243393177),(1537,53332018634781),(1538,3286111874179291240596150509764612),(1539,1013430876934242449),(1540,554626153516774707917492453380),(1541,70126147164364328548991108),(1542,140204242878559),(1543,2251600032976984778332598683672619),(1544,9076838541684244783250),(1545,1053962173263855674),(1546,5111721881337272548901022252204165),(1547,1053962173263740972),(1548,274842637694676699215653126148),(1549,74357129233564152390705207),(1550,1135006623913361540),(1551,4685932413564351660048),(1552,33551454981403058934890512),(1553,46732801359897),(1554,58827831918634),(1555,10404391516031340994578),(1556,1053962173263904832),(1557,1053962173263806516),(1558,50583239565331),(1559,1139541013557887076),(1560,139104127500332),(1561,3800295016303744548899),(1562,314473646016451016594131795984),(1563,16980345005),(1564,990912328639176863),(1565,3837377677628094578708),(1566,463926291855884326),(1567,3763460089245669244944),(1568,314468810091802614296880889902),(1569,123314344747336099095494722),(1570,2048768511416479821014423579017220),(1571,8265105215406218362934),(1572,69825498636347),(1573,436895898602283033),(1574,1053962173263822902),(1575,1008892082800304153),(1576,9335119980317432512564),(1577,436896998315237401),(1578,869295345007591558),(1579,139103993372892),(1580,53332421550100),(1581,106115154313350),(1582,9076843046387409870887),(1583,118780688402284111651422226),(1584,69827176439839),(1585,69825498406943),(1586,100063745957947),(1587,235228555994759614008261795844),(1588,69827175915551),(1589,212945636025510547506212257796),(1590,52232909922324),(1591,427877700808679444),(1592,139103590645933),(1593,4362330137),(1594,5704802324),(1595,1328598176239861764),(1596,17614218285756137150674033357957070868),(1597,46734747738132),(1598,6510207008),(1599,9076599814069012185220),(1600,46734680629268),(1601,1499317),(1602,69827176046639),(1603,32040076422538524711157780),(1604,1107989974220161047),(1605,1139541008322428956),(1606,130307496640556),(1607,1139541009933041716),(1608,1013431976714674336),(1609,1139541012483932224),(1610,16980418780),(1611,138554170360012),(1613,123314971882583162079371284),(1614,71335072983983906331328644),(1615,119686534126683053747322905),(1616,6174711875),(1617,819754649997312054),(1618,6510313551),(1619,1071983718397567139),(1620,631420150498008126055739801686),(1621,140204243247326),(1622,3837386685926659637270),(1623,32439284260889),(1624,486447590608248900),(1625,549493036313698323),(1626,53332488216599),(1627,46733807747091),(1628,76774906833566600851537992),(1629,549500184615862322),(1630,3984965149814021595204),(1631,12953428128),(1632,572024230268117079),(1633,77078097798373173780824134),(1634,1148553160681832623),(1635,8560320693277451428004),(1636,1769950941131726852),(1637,980480551153514194351503556624),(1638,887309743919513732),(1639,1058448727910678691),(1640,15504023725),(1641,1107986125795147926),(1642,8523726899),(1643,8560302670631463493768),(1644,4685932415216371015752),(1645,2576170584349298128054564980097096),(1646,2988723847653004509214),(1647,104466155282579),(1648,454892702778163205),(1649,6510092319),(1650,837769047567384634),(1651,959382182841319577),(1652,1876149),(1653,125907034874022),(1654,120960776315059),(1655,534855084482621869633850785815),(1656,42041460281034626392733654084484137093),(1657,436865108451442708),(1658,6644228134),(1659,106115154288774),(1660,572010485164728400),(1661,16980336853),(1662,4058752127208774099017),(1663,46732935602201),(1664,1139538264442830917),(1665,51682885394454),(1666,51682885427225),(1667,972894631594893445),(1668,1139531116745236690),(1669,1108014716453273778),(1670,4058752127208035762198),(1671,314473947325474125028840947728),(1672,990910679707459780),(1673,69825297047590),(1674,51682885673030),(1675,1044962120431427623),(1676,127556570628229),(1677,38387453524891685003911241),(1678,140200014782623),(1679,486445941139087396),(1680,1582191373189980326751671811178500),(1681,77078097266947867659722822),(1682,262472608284899501994368417808),(1683,783714856385847430),(1684,534939833462704065657460210724229261500432),(1685,135804183290052),(1686,11207630901),(1687,14499523684190199685141),(1688,47833453846550),(1689,99517815881786),(1690,1787965339506868253),(1691,14462814860124271362078),(1692,116560380444756),(1693,172880724428837816125735503593466799513636),(1694,29140413898787),(1695,127554490007601),(1696,8560226109437932765329),(1697,8154442784059604672688),(1698,130855843995824),(1699,17114652831),(1700,140203706294487),(1701,9335106465118356217914),(1702,106114684526745),(1703,262473817026211141840735059986),(1704,954846687443263509),(1705,6346400623618463760516),(1706,1107991623756079270),(1707,1108014716520554662),(1708,129208120172745),(1709,16980222109),(1710,468430992672432175),(1711,139103724937412),(1712,91882088771732427979923472),(1713,119989614136321549866778628),(1714,468429891147554852),(1715,468429891147571236),(1716,3557007379),(1717,120000387192493731102367773),(1718,1044945626281050265),(1719,140203236540614),(1720,454910296507981844),(1721,127554490237073),(1722,1040435979809603750),(1723,127006345191602),(1724,21103644626024374687107802692175020078),(1725,1026937276964839561),(1726,549710667369883232026336895109),(1727,127005875265686),(1728,8523368640188907585670),(1729,118757927362696),(1730,7969817686545936883848),(1731,1148553160010981566),(1732,119988322805685196995837956),(1733,1360477499630045094644311982873188547338321924),(1734,1044945626281050257),(1735,1144045712898310318),(1736,3984960646212581957675),(1737,7084364974254185283648),(1738,118479416344720867435331600),(1739,140204242878639),(1740,140204242903215),(1741,106115422937264),(1742,486445391383437348),(1743,38551506414872551074660361032987762741),(1744,1067478470241067140),(1745,1482915),(1746,1144013822228578430),(1747,53332622581777),(1748,1044961019443609733),(1749,125907571703941),(1750,69827176489007),(1751,1108012514208530582),(1752,1031438677367636101),(1753,1044961021926809733),(1754,127554959843461),(1755,127555161342085),(1756,140200014921903),(1757,135252212596871),(1758,626469296776913846301680222280),(1759,1108009767241474229),(1760,9408947493957122343126),(1761,720662262378012805),(1762,1148553160883134647),(1763,864790645331607616),(1764,1107986125593821343),(1765,69825498636358),(1766,572010484829167638),(1767,3837359656632179630088),(1768,990894732896002188),(1769,74356686381083295356854340),(1770,436899746289295377),(1771,999917328065290387),(1772,36876296268389996135145517),(1773,1108016365787996323),(1774,999917878962077875),(1775,135252481073327),(1776,74357461333496025029214354),(1777,64986884071755370049175686),(1778,8560190076241860485272),(1779,8191322751510859112615),(1780,995351048690933780),(1781,16980467941),(1782,127008962560183),(1783,1112518865903722669),(1784,1144042962843959422),(1785,3837377684774920298501),(1786,3579060193705750372372),(1787,16980467885),(1788,8043699253277296402579),(1789,12148162693),(1790,463926292661215268),(1791,628940037776913479627451900030),(1792,1112518866104737967),(1793,32439150026777),(1794,130857454854279),(1795,1139531114798645405),(1796,139104060399829),(1797,1031449123533430937),(1798,8707908163813036957892),(1799,1062977070777917636),(1800,8191345281055680061597),(1801,1135036311263821868),(1802,869299193499590809),(1803,138554371776730),(1804,42207978898540510334966603661945634979),(1805,9335119974269179052086),(1806,12214255644),(1807,16980336797),(1808,1482885),(1809,986392784549593245),(1810,6899875013320668119180),(1811,995386233062858777),(1812,1058471821681655972),(1813,1581216),(1814,140200685863046),(1815,21103543196641568474112215614036041764),(1816,1652863947285708816),(1817,990887036314665093),(1818,990909029164687524),(1819,16980467932),(1820,55528894341140),(1821,486444290798067732),(1822,1148547663123841200),(1823,14647012061241271492645),(1824,130857454641328),(1825,1031445275242553477),(1826,16980385949),(1827,869297544165146778),(1828,1148524020402372778),(1829,9335083946572611239990),(1830,414377900465627161),(1831,1582191371074101901519837234069508),(1832,9335106465120168362038),(1833,1532085),(1835,2072781),(1836,1139541012483776675),(1837,391859901523484697),(1838,8254840870),(1839,74355837812839861101658246),(1840,1031445275377049801),(1841,463922444504809545),(1842,486445391383273517),(1843,7084410011900531949695),(1844,19949194683203774027284484),(1845,15089733919009159716885),(1846,76772766979742050647261249),(1847,1026932878649893029),(1848,8560226109437932273733),(1849,15369429173),(1850,3726625153942532038681),(1851,3837377678728411848740),(1852,125906967044160),(1853,128657693253660),(1854,1135035763789561884),(1855,189337996199631387803192900259360165460891279934455832),(1856,1107991623756079127),(1857,15053110669932885622814),(1858,127557375934609),(1859,56221433906192572463857809),(1860,9335106465120168443968),(1861,9408947490659057287334),(1862,76473192162263870943240276),(1863,76473302802191516427329620),(1864,9372085521654668328988),(1865,9335047913369357680668),(1866,1076490617700843655),(1867,12752183431),(1868,1148549307223376006),(1869,9408947481309986553990),(1870,1108004270019068039),(1871,70730204146716229030150216),(1872,1148547662855545033),(1873,140203236532439),(1874,139103590645965),(1875,1053968771273293926),(1876,8634058123378244501636),(1877,1053968221517553861),(1878,9335119977568653639776),(1879,1053962173935091798),(1880,139103590686925),(1881,999920078253908122),(1882,1108009767576944787),(1883,76776124651994072762384510),(1884,70730720768154582065520804),(1885,855784545118765200),(1886,1108012517295579315),(1887,9335106466769972928608),(1888,9076838541687399268535),(1889,9076843046384524746928),(1890,9335110973118714773668),(1891,8191327264454321791110),(1892,1148545463832068262),(1893,140203236311206),(1894,311734374996567835019264838391040770940951),(1895,118757524684933),(1896,972888033719361672),(1897,609136625549164748650830676101),(1898,1026932878649893005),(1899,905319193217540233),(1900,69822679752751),(1901,314466089934858453041140867116),(1902,9408947463717465038992),(1903,1071986469257224337),(1904,130857723297937),(1905,9335119974269179035700),(1906,9335119974269716103252),(1907,1040432129840840838),(1908,1053967671761666148),(1909,139102449279060),(1910,8191327264457341788313),(1911,7969961809430661243014),(1912,1053962173263577112),(1913,1148553160883396823),(1914,8412688192243150422153),(1915,869290396399902854),(1916,172880558194161657132422125855441735106576),(1917,127006345191574),(1918,609136625549371930726565593222),(1919,7969700589106730508421),(1920,1139539363417530501),(1921,76473192162267170082062360),(1922,114905475416096),(1923,436896998315434013),(1924,79792941346134117385961476),(1925,10256772556582583205911),(1926,8707908163812029923461),(1927,1035946126090887321),(1928,68916741670855888258638002),(1929,6420174086915128082565),(1930,86321931665553),(1931,9335106469518751998149),(1932,71335183677961896250147016),(1933,139103590588573),(1934,69823472933553108486922374),(1935,2576116112871285214125026185764900),(1936,436900847075991583),(1937,1139523416405287045),(1938,38386973832970828914286624),(1939,7896044218848809590812),(1940,84022336950295508084260887),(1941,117656267792451),(1942,572010484829167686),(1943,7268832414990207074436),(1944,436900845263781905),(1945,14610172622886114959389),(1946,1040442027123351617),(1947,138548934877249),(1948,887268507200036900),(1949,314466089565910054171669078061),(1950,1026922973514604573),(1951,19949268479188367631859716),(1952,7084387463660657369152),(1953,16118471640268921716793797960494366724),(1955,3837386685926861209608),(1956,9335119983066211582004),(1957,972878135094829192),(1958,35737148063761),(1959,7896161325635206914134),(1960,110512731111560),(1961,7379400247656378327068),(1962,12215296054),(1963,76776124651994073097543806),(1964,842260552030036108),(1965,14757638469841804517394),(1966,12214255668),(1967,21103482312272440646536698535075889168),(1968,76473302856244059884986464),(1969,53332690051137),(1970,16980418653),(1971,8523595835),(1972,304929060411507128897475887379463432233013),(1973,84122706968641),(1974,842269349196890252),(1975,4401745925859198169774116278730886),(1976,4686026994657910317094),(1977,572013784035156041),(1979,69825297309766),(1981,954848889419759681),(1982,5645379301272529387612),(1984,16979959901),(1987,572013783833829449),(1991,7896044218848809590849),(1992,1035913683048079425),(1993,1135017064173068359),(1994,963856088674517057),(1995,69825297309718),(1998,842273746572271766),(1999,4543497449609602906232629869281284),(2000,6383321136662450339974),(2001,47833453600787),(2003,29017097655585315687202840),(2004,747687708701294726),(2005,32946327961800136819097604),(2006,269896318663066731269622743044),(2007,972895729294393497),(2010,8449581680390435315910),(2011,14757638482486590898199),(2014,31435797935129351929831444),(2016,64684394110188565561876533),(2017,7379535368840010195016),(2020,609135718301478805002182140038)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2480437,get4 s2480437 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2480437 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c401b84410501 0xae41db87d3047e 0x16c19c8f4f1f82 0x252c0ed8a908883) (w 0x25c62208f2519b2 0x3cac214831301e6 0x2a464ff825114e2 0x2a444b3877312e1)) (q (w 0x27fc5388251113e 0x404c812d1e56 0x148c2148b3f0626 0x17c45134235846a) (w 0x15b42c08c29113f 0x25c634782410e12 0xfbc5da8c450c09 0x20a44b888c70c82))) (q (q (w 0xd0407880f301be 0x2e3a548c8b7117a 0x20a407889d107d2 0x310a5c7c68f12e2) (w 0x1f465a8d950dee 0x1cbc3b0810f00fe 0x32da622c73b0e6a 0x31144684c9981be)) (q (w 0xfbc11482311932 0x2a441118b8f118e 0x4b427785191176 0x3da445b88bd0626) (w 0x8d60008b3f046a 0xdc00485bb19e1 0x16ee11f804f00e2 0x3c9444381bd1c0d)))) (q (q (q (w 0x16ec28c844107fe 0x1c412580371582 0xedc3ed804f047e 0x3ec12888350572) (w 0x22a446889ff12f6 0x230446a8903117e 0x2cfc04c8001046a 0x21943a387d48003)) (q (w 0x8d612282470476 0x32841f8834910d9 0xb4c0968c950a9e 0xc7453b87130b26) (w 0xd6c1ab83110da6 0x2d8a220ca7109de 0x1d3c07a82d3004e 0x43c3ae87610eae))) (q (q (w 0x1d3a5b1ca710186 0x3c2c389876105a6 0x29c45b184db0da2 0xf14176884e96c7) (w 0x31125c7c1db1baa 0xc7c26c84db004e 0x2d8c1aa86d9063a 0x29c46508cb5171e)) (q (w 0x4b40be84411eca 0x25ec411444189de 0x11062208ce9171f 0x21b443c864117bd) (w 0x180415883be97bf 0x2f7c32083ef196f 0x29c4421886d10f2 0xd5c53b858d0dae))))) (q (q (q (q (w 0x2f7e1ab83110692 0x311426080c309b9 0xfbc7178227045e 0x21a4421886d10f2) (w 0x90c4824d9594e2 0x3654482c349069e 0x13bc0968bdf01f6 0x3656188834897bf)) (q (w 0x2f7a72ac0fb1209 0x428c84418882 0x187c1aa4bdf967e 0x3364796871714ee) (w 0x26c44c84cd98b1e 0x33647a2c8751323 0x45ef85230852 0x227c6154bdf967e))) (q (q (w 0x904384856d0b02 0xedc3ea489f8d1e 0x2a1439e4f698572 0xfc46208c43086a) (w 0x1c4c10582d31506 0x1bec5788c630e2a 0xfc632083ef14e2 0x13c67881410b75)) (q (w 0x88c1f888651ed2 0x227c43c83ef1c5e 0x29c45ef8099025a 0x21b443484ef167e) (w 0x17120a0c5190002 0x15644d783c51db6 0x40a0882303a6 0x2cfc5388bdf054e)))) (q (q (q (w 0x21d20a0cbdf092e 0x148c2148cd9092e 0x2f7c59f80010282 0x26c471087d68283) (w 0x16ee43383f19b46 0x34e20a0c0010282 0x2f7e4398a859362 0x1e52000c0010282)) (q (w 0x216c3208ad701e6 0x32d479d884f1cfe 0x27fc4688ca1185a 0x1e2a0a0cf6514e2) (w 0x190464c8e2f0462 0x216c5cf884b109e 0x27fc46881411402 0x194c428414194e2))) (q (q (w 0x1e560798ce08f17 0x1b6c0ed8cdb1e61 0x13040838c7b1df2 0x9543ca8c4501be) (w 0x22e442e863b0bc6 0x216c42588bf108e 0x10a402d878b1402 0xc4c000812d0282)) (q (w 0x234407d8a7113fe 0x259a0a0c4ef167e 0x17123b9c0f30ee6 0x29e0ed83c5014e) (w 0x31143b082530e9e 0x32846168cb5021e 0x94e53889ff11a2 0x5043b887731f02)))))) (q (q (q (q (q (w 0x13bc59f8099025a 0x1e2e1698c1e8283 0x3cb438b81db0832 0x163c7928cd91296) (w 0xba4579485194e2 0x6f40b583c5001e 0x153c0a48ac1032e 0x94c027823f00e2)) (q (w 0xedc3b887730fa6 0x3f0442b8f4f0572 0x5047958f3b10a2 0x23444ff8a7101f6) (w 0x2cfc0008099025a 0x94e06f833e8283 0xbb41758bef021d 0x2a1a1dbc3bf19c6))) (q (q (w 0xb2c66e47718c9a 0x17141668cdc8ee7 0x164c79048b9878a 0x1b6468084d89403) (w 0xedc5fd8357046a 0x210c437812d0ca6 0x8d622084ef171e 0x136c26c83f717e5)) (q (w 0xd5a543c6d9063a 0x21e2560c35516c6 0x2b0418f8a87046a 0x25ec434812d1402) (w 0x8d62778843111a 0x21ea237cf6308dd 0x29dc61a858910e2 0x2732438c8690da6)))) (q (q (q (w 0x21bc1db4af3845e 0x3d7a5b1c4ef1086 0x2c425f7c5e304ae 0xfa45f7887b0c9a) (w 0x30c260810709ba 0x21c41aa835716c6 0x8d42ab846f10f2 0x21bc434812d0882)) (q (w 0x344a083c843111a 0x397211ac58f10a2 0x22e42e287130ee6 0x227c41181d3078a) (w 0x110650082a710de 0x74c1e287730b89 0x29c50083551582 0x2a1c0e988b888df))) (q (q (w 0x11bc369831f0e26 0x21a4500844110f2 0x41c7c082a710de 0x504434823510ea) (w 0x41e59f8001025a 0x1f2a0a0c9051321 0x3cac11a44419c42 0xd5c07d814109de)) (q (w 0x41e59f81071b2a 0xc4c766898f118d 0x22ea0a0c8c311a2 0x95454888c90ee2) (w 0x11be12883130416 0x231c3ca82531889 0x22dc45e882912e2 0x3112129c8490626))))) (q (q (q (q (w 0x30b44b389d10052 0x11bc129855901e2 0x4b446181411092 0x3ec4ff88b7117a) (w 0x82c12d414191a2 0x310c463877d1a76 0x18e446481dd0c8e 0x187c37b82d31176)) (q (w 0x42c38b8a5f1b3e 0x163c7838f2d1496 0x4b44ff88d10282 0x2ed20a0c8b7117a) (w 0x18ec57f41dd8c82 0x2cfc000814084a7 0x41e08385bb020e 0xf1404982e91c49))) (q (q (w 0x5240a0c1bd03c2 0x13c11f80711dfe 0x52615c87db0012 0x21541db80c3067d) (w 0x3ec41a87470292 0x22fc45488d112f6 0x235409688730626 0x526542891b1206)) (q (w 0x372c38b861f0f15 0x3c9408581db13fe 0x240c46a887311a2 0x41c46081490b1e) (w 0x41c5428b3f0002 0x5ac2b68e328003 0x52611f8c14820f 0xede3a382b91019)))) (q (q (q (w 0x23a448988bf1165 0x244c79d885e878b 0x5241db446f91d2 0x52641f846f078a) (w 0x148c2148cd91259 0x8fc7b7814889bb 0xedc004804f00e2 0x20fc23784dd078a)) (q (w 0x23fc78f893a8293 0x9141118a7111d2 0x1dc643e834f10fa 0x1dc23b9c49710f9) (w 0x22640a484dd0a32 0x2e5c2dd41499196 0x5260a4889912f6 0x8e412181171019))) (q (q (w 0x21f402d834f029a 0x3052237c46f0ee2 0x1c411f8eff0282 0x1fec1db80fb009e) (w 0x1dcc79b83c511a2 0x24b20a0c89908de 0x22640a08f2b046a 0x404c88cb0292)) (q (w 0x360c05c82048283 0x504491414982a2 0x1d3c7db40018002 0x1b441668da709ea) (w 0x222c6238717077e 0x50667188910b1e 0x2640008513025a 0x8d632089b4840b))))))) (q (q (q (q (q (q (w 0x1d2c39c8d6b1a69 0x29544bd8824876f 0x50404c8001040a 0x2bea0a0c099025a) (w 0x25ec102cb0b0186 0xcfc79589ff11a2 0x4b428983c58626 0x11be0a0800109a6)) (q (w 0xb2c105802512f1 0x2c2c061882b03b6 0x338c4bd83c1077e 0xcfc4ff88d114e2) (w 0xf1452a84dd8626 0x50400084d3025a 0x3124440414188de 0xf1643188911ca6))) (q (q (w 0x19e4237ce071855 0x6f443287091ab6 0x21a44378f251892 0x234c6ad84108b77) (w 0x15fc2dd47718486 0x144c04c83c51e8a 0xd221e2c0010282 0x15fc78d834f0ee2)) (q (w 0x428f83c50b77 0x208c7298f26878b 0x40a08513078a 0x356c77143c592f6) (w 0x2c8c2bf84cb0e12 0x2e3c0a08001078a 0x45c79741418282 0x52c01c804f0ed6)))) (q (q (q (w 0x914788477182a2 0x6bc2d847738696 0x21460088ec68f17 0xa121b3c76b06cd) (w 0x52413d84250c52 0xf8409f82431a0e 0xca46ee85071d3a 0x1e2c42883670dc2)) (q (w 0x13a427385690ee2 0x3e3a09fc4c914aa 0x394c1e2813f0b76 0xf141b481410002) (w 0x27fc10288d0827f 0x4b4189833f11d2 0x5f426e414189a6 0x26409f88990282))) (q (q (w 0x50609f887d0002 0x90c3708e9d07c1 0xd3c1a489b11b46 0x52628984c909d2) (w 0x368c102c2431019 0xd3c1b4c9b106cf 0x163c7298ba6878b 0x4fc0a08149125a)) (q (w 0x32d45f6413f8002 0x5064ff88d10416 0xcf20a4c73b0ea1 0xcfc6b480ed0282) (w 0x13bc18988b7025a 0x29542a788831052 0x144c273813f0132 0x1d2a0a0c0010992))))) (q (q (q (q (w 0xb4c07b872f03a2 0x1c5c10581090216 0x942c789ff11a2 0x134c096833f067a) (w 0xc4c45b88bd0002 0x26444181411186 0xb4c6874001827e 0x16ee3208a8289bb)) (q (w 0x18c432680011175 0x13cc20b861f1192 0x1c5c12886d10d2e 0x220c2c789ff1496) (w 0x4fc0a088c30132 0x5062658d088003 0x4fc43380011195 0x2eba000c13f07e2))) (q (q (w 0xb2c051819d01e2 0x4fe1df83c1067e 0x249c4498e5517f5 0x26c46fd801a8c53) (w 0x3b123a8c3271b46 0x257c142476b8be2 0xd2a3b8c243009e 0x4fc4ff478b8656)) (q (w 0x2314484812d11a2 0x44498313123a 0x9473b413f8132 0x1ebc39785ed18f6) (w 0x96c31887750c72 0x1874109865d1266 0x1a5c16984230db6 0x12f408482510b2a)))) (q (q (q (w 0x2fec38a871309de 0x2374484862915e2 0x1d44456831b0df6 0x57c1a742139126) (w 0x94469f415f9362 0x195402d8af1077e 0x21dc3a888ad0426 0x231404c8893027e)) (q (w 0x3e7a09fc001123a 0x2c2c01282cb0146 0x42c19f83bf0782 0x249c46889ff0212) (w 0x3ab2109c3130a26 0x15fc0a087090d0e 0x28c0768c088b2b 0x30c10582cb0382))) (q (q (w 0x27fc1df83c1067e 0x17b61898b0b11a2 0x20e230ec2231615 0x4fc10985950bda) (w 0x446280991126 0x57e0af8876827f 0x2eba09fc001027e 0xf0405182cd18d2)) (q (w 0x409f89348427 0x28c1658e4e8003 0x4fe1df83c113fe 0x4fa2cac2251e85) (w 0x338c58580f301be 0xc4c48b88ed067e 0x233449b80991136 0x9409f45ed8002)))))) (q (q (q (q (q (w 0x23444a58b0b0212 0x144c314c33f125e 0x1976189891711da 0x23b432e8a550c51) (w 0x233449b8313122e 0x17b449280991136 0x446685b70002 0x26c46d2834e8133)) (q (w 0x2642f6c87f0b6f 0x600089430002 0x9446880c3027d 0x338c48c83be8133) (w 0x2354569880a827f 0x1c52314c3dd07b2 0x1d4637c865d8b1a 0x1fc433f82970585))) (q (q (w 0x16042b68df91de2 0x1c43f842c38572 0x30da3bacb870332 0x30dc400486f8586) (w 0x1f4088809c90e3 0x1cbc3a0875d0092 0xc6473a8ad307ee 0x21c2088c6d9062e)) (q (w 0x2002438c0010a9e 0x22fc4038f3b10de 0x2c0c0758629194a 0x2a843ba486f8002) (w 0xae41968a4f14c2 0x260440942c38586 0x21be000886f0eeb 0x1dd460189a31605)))) (q (q (q (w 0x2002437c00110de 0x2c2c4028f3b0586 0x440888bf100e 0xb0c11688708587) (w 0x153c0008c951032 0x460189810ffe 0x4314886f0eea 0x1b4437b8c868587)) (q (w 0x157c2978a768eeb 0xf023dac7b502fa 0x26343da8811989e 0x1b6463d8ad30052) (w 0x3ac19f83451606 0xb0c40b88dd123a 0x260440e42c38002 0xb0e1618001126a))) (q (q (w 0x16043dac6930e11 0x21c633c8ef090df 0x356c38387050ada 0x16042b68ef0911b) (w 0x6562b681949123 0x227e33f82970579 0x22e625f84c102b5 0x120e64a84831abd)) (q (w 0x131e4c684c70db5 0x231a45ec3f71319 0x44609b813d0222 0x24162c0856d1851) (w 0x1ea248cc22912c9 0x10b425280490e8a 0x171409e80a11902 0x2d4c404442d89be))))) (q (q (q (q (w 0x39e408847a98002 0xcfc4b78a770b72 0x202407588b70f52 0xb0c00088c51182) (w 0xb0e1a788028223 0x8e412189b10fe1 0x1fc2161c8030586 0x1ea61a782390486)) (q (w 0xb0e08880010585 0xb0a4b2c98110ed 0x44443b89719302 0x4f4011842c8223) (w 0x256243bc55913a2 0xc944aa4979990a 0x26466e48fa892ab 0x30224d1cc791619))) (q (q (w 0x1b4c18e871305a6 0x364097835706b6 0x137438b4a4f81d2 0x1b443ba835518f6) (w 0x1b6464344dd8da6 0x1ec4169869d06aa 0x293c26e87130e2a 0x224c1e081d50386)) (q (w 0x237448481111906 0xb0c57489710586 0xb0e2c08ea48223 0x122c5e382e10431) (w 0x125c42f421997a6 0x1a76641889889bb 0x4423bac6850d99 0x44638683bb09a6)))) (q (q (q (w 0x137a4b8c033081d 0x31743894a4f8052 0x7543a54a5595e2 0x2a1e166895894bf) (w 0x8f411c82430f7d 0x2b0612187ca9523 0x289a569ce710c01 0x398a4abc68112ae)) (q (w 0x19544e74afb897a 0x1c3e3878620939f 0x23fc290805b139d 0x3d3257fc617084e) (w 0xfd426c4b11839e 0x1a645888bb70aba 0x12f43898dad0e2a 0x23ec47b882f109e))) (q (q (w 0x145c7d74b23919e 0x26c46d187b2967f 0x2d8e3388bfe96a7 0x2e3e2fb8dfb18fd) (w 0x1b6c5b085991e51 0x2e9e25e83511eee 0x1c3e367870f1eed 0xc5c3b0877904b1)) (q (w 0x1b6c5d38c3d1b5a 0x178c20c84bd06a2 0x53c131899a8ec3 0x2e9e02a81508ef3) (w 0x266c5e3c11b029d 0xa0414282d7153e 0x2f4e32a805b0a42 0x368420a845f05b5)))))))) (q (q (q (q (q (q (q (w 0x335c2138bd30486 0x148432a84b1139e 0x109c4e742db80b6 0x2fbe4d88a9097db) (w 0x192c1428d83153d 0x3c725f9c05b0a42 0x9144ab4c098a2e 0x307e12f827c982b)) (q (w 0x195454f8d8d0125 0x47c0b080d2986b 0x30d4131827c823f 0xaa61ec655153e) (w 0xae030822f0086 0x262622ca1b0829 0xa44c64c47833a 0x1c40b387d4989f))) (q (q (w 0x317615c81990326 0x31e61ec83df0c01 0x32161bd820f04b5 0x2eba643c1c3193d) (w 0x1d46fc4c9f833e 0x12c05f40759ba2 0x336e2b2883299b3 0x395c33c85651de1)) (q (w 0x3ba266ec7050e0e 0x1c1c72b86790aca 0x1a4c6264cf18e0a 0x34262ba87b49a03) (w 0x344e4278e591b79 0x34e600b800f1d3d 0x2c1a52fc1c314bd 0x199c2fd4d3b8ce2)))) (q (q (q (w 0x2af637a8abc8ccf 0x268a69fc54f15cd 0x268e37b86f90da2 0x2c2a6b5cbef13f9) (w 0x23441e0896f188e 0x34fe1f48d3e988f 0x36360e580e5026d 0xcfa6caccc906ad)) (q (w 0xcfa6cfcd35189e 0x369e06f8da58632 0x9ea6d6cc510e11 0x17bc5144dbd80aa) (w 0x328e1928ca29453 0x385a6e5c4871da9 0x17f46464dd18d02 0x29163778a44991b))) (q (q (w 0x3bca1bac6ef06e9 0x15c475f4ddd8dda 0x2ef60fc8bbc9c2f 0x3af2712c56d18e1) (w 0x147c6834e2f8dc2 0x47e198811e9c67 0x9aa727c6e11d85 0x4c7d0426b8de6)) (q (w 0x39760048f129cab 0x37fa738c9b71dd5 0x36ec72f4dff8572 0x39d63238efc9cbf) (w 0x3a6a73bc0091da5 0x1bcc7604e798dde 0x162e1ef858a9cff 0x2642604c5211811))))) (q (q (q (q (w 0x1b745c749919b76 0x38661978e18971f 0x12826bec2431af9 0xfcc01544a18926) (w 0x367e1ec8d9e8057 0x11fe23f84810e15 0x3b72124c3270491 0xcb472f44818dde)) (q (w 0x39d63798e749cbf 0x118a73bc6f31ced 0x3cc5a444638c82 0xae070802a9693) (w 0x327a070c22b0b29 0x16561e083bf0146 0x28a264fc5171719 0x394c43146478c8e))) (q (q (w 0x68453b83569453 0x32145784e9b8346 0xd5a642c31b0df6 0x3a760ce8c690da6) (w 0xd3a672cce5069d 0x2a461a4832b1522 0x31fa223ced7088d 0x2c0274fc00f0032)) (q (w 0x87c2fd4cd599aa 0x1bcc6d745fb8cda 0x1a843be87ce9b5f 0x1c4c1698661190a) (w 0x3a9618d8af114f2 0x1c4c350866114f1 0xda61b489fc9d7b 0x360475fc0551cbd)))) (q (q (q (w 0x30263798c0904ce 0x2cc26c0c6e70691 0x15ac6fc4b3180b6 0x3964384457d8afa) (w 0xcf41f48d649cb3 0x106438787609acb 0x1d86344890c8e1f 0x335a760c7351eb5)) (q (w 0x1463278051080a 0x16c5678d7717d9 0x2f4c2134bed8a42 0x148402d89cf1432) (w 0x3b0e01a83e09433 0x24c02a8b43029d 0xe9c1d28a9f1336 0x2d0e0f48d849337))) (q (q (w 0x3b1632a8a9f042d 0xd6a763c653198d 0x345e0828cd51a2e 0xa5611082951c31) (w 0x13b2698cd311601 0x33bc5fd4e199b96 0x4146984cef8df6 0x3b36341860c9a63)) (q (w 0x3b4e3a487a5094d 0xf8a76ac6830c29 0xc6c5804edb866a 0x34162c78d049dbb) (w 0x2c22771c3730b81 0xd541ab825704aa 0x3bce19289109dd7 0x18ec3208d7711f9)))))) (q (q (q (q (q (w 0x21f41f78a029df3 0x1c3c49f4efd91fe 0x287e02d8a1e8e1f 0xeec00081111025) (w 0x3c4e66e8f118e1a 0x211278dc9e5109d 0xd1411686551442 0x3c46b888890962)) (q (w 0x4400487f09e3b 0x3c861b4887c9e3f 0x14845f686551335 0x3c46b888ff0ff6) (w 0xbf24cdc32d1e42 0x24ec4cd8f2115a2 0x77a4cdc81d1e22 0x23fa3b6c2ef0eda))) (q (q (w 0x2fb46bb892d0e1e 0x3bf2387c32d159e 0x19c42f89ed0caa 0x12dc02a8b7100d6) (w 0x1c3c1d283a70126 0x1c3e0f887fb0672 0x190449f8f3511fd 0xefc174870f0c76)) (q (w 0x20747888f21107e 0x84c389470f9336 0x29c41df88b30df6 0x266c78885b50e1e) (w 0xac46fe42139276 0x1b4c634470f960e 0x8b47d383c1067a 0x2fb678982129337)))) (q (q (q (w 0x1e0c0ef807f05dd 0x8c41168b3d0ed2 0xf046b380a30452 0x2f9c36241df877e) (w 0x1a5c61886c885df 0x17742b285890e2e 0xf0417481bd147a 0x1da62588521077e)) (q (w 0xfbc56c818115cd 0x2f9e33c8cda8f07 0x3c2476980ef1901 0x3ccc3a98743085e) (w 0xfbc320870f05d6 0x35ac640c1c1039e 0x3bf653885b50f06 0x3c4e1928dfb16a5))) (q (q (w 0x148425885651a85 0x3bf47898d43947a 0xefc1e082e9037a 0x1e0c64f88749dfb) (w 0x93a789c3c1037a 0x2d0c66b8ec5006a 0x195402d8a191442 0x3c4c43685210962)) (q (w 0x2192127cefd0fbe 0x1bcc1338ee71d7e 0x66c634887b0df6 0xefc1e08fa70e1e) (w 0x21b442187df14e2 0x208c2bc8a3f186e 0x93e2da824f1906 0x213a50cc0f10689))))) (q (q (q (q (w 0x23c275fc82f0ec2 0x7043b48713059a 0x8c411686d3039e 0xefc1e08da71ae2) (w 0x23c60788a19067e 0x359c116884b03bd 0x1c2c4868cda9d8b 0x77a44fcd09113e)) (q (w 0x16d476287611056 0x77e32083ef1932 0xbac19e859514ed 0xefc53885b5045a) (w 0x3b143b48ebe9d8b 0x3c4412788f103be 0x2562127cbed0426 0x1c4c1668f331c7e))) (q (q (w 0xf0436981cf0382 0x3c450c833f077e 0x242c4708c8310f2 0x327c4944769849e) (w 0xf040cf819d14fe 0x15e461b885b1f4e 0x242c3b4883b03e2 0x16d41098bed049e)) (q (w 0x337440e42139e22 0x11e426c424f9e22 0x279442247698c02 0x1c3c16d888897db) (w 0x317a16dc7e10c2e 0x3af454183230642 0x1d2c3e682db0d42 0xf0416681c10102)))) (q (q (q (w 0x222c3868b11077e 0x1bec5f68863110a 0x226478e8a291102 0x335c1218da085b7) (w 0x12c402d8bf30d86 0x18ec32088971112 0x1f8434b82db0c72 0x1c4c44c8f1d10c6)) (q (w 0x3c7451488810df6 0x77c7ae42db9132 0x209444c8a3f1112 0x84c1278f1105b6) (w 0x214410b820483bf 0x148432a805b17a6 0x1fec38788ff15fe 0x332436d420585d2))) (q (q (w 0x2a0c2cd83f7097a 0x81435084570bca 0x23a42da87150b12 0xfd433a8600840b) (w 0x1c4a109c6cf1a1e 0x1ef43e68213040a 0x7043a780810e96 0xefc1e0887d05d6)) (q (w 0x23a45388b11188e 0x70476c8958840b 0x29c41df83c1039e 0x2772102c20505b7) (w 0xfa44968ae70302 0x16c4e78cd70842 0xf0449f88ff0a42 0x81431c863b0c82))))))) (q (q (q (q (q (q (w 0x31a4166876c840b 0x13722cdc0a30e26 0x311c43e8e9d1f4e 0x16d41e088e91226) (w 0x77c1278f11040a 0xf043c18c80840b 0x28f42b28b0e89bb 0xefc1e082e9037a)) (q (w 0xefc53884dc8edb 0x145c6be8b5289bb 0x84c38a8b230b12 0x29c4153886d119e) (w 0x6f40e08d430c76 0xf0458882e905d6 0x84e0be88f1077e 0x3a923c1ce531145))) (q (q (w 0x2e5c43647cd8df6 0x1db23c1c7cd0f06 0x1e0c32a84b10a42 0x3c442da84dd0426) (w 0xb6c10281df049e 0x3a747d3420583be 0x3c442da8a710782 0x2eba109c20503be)) (q (w 0x166c74e86d31676 0x29c41df83c10146 0x77c78885b50426 0x394c67241df840a) (w 0x1d8442142059362 0x33c449d42139046 0x287a0efc1df1e22 0xaac6ce42db8caa)))) (q (q (q (w 0xbac79942a98552 0x8b41df83c11a6a 0x23544818a8510e6 0x302449042ab923e) (w 0x1c5c37d8f7105fa 0x256416582cd0e26 0x6f40e781c117a2 0x240c43983bf0782)) (q (w 0x288425888f4839f 0x223a26ec6390c82 0x21cc26e81cf188e 0x240c1558855150a) (w 0x3c44491891f11aa 0x248a0e7c1df1026 0x16d44cd42ab83be 0x21cc48f89031e22))) (q (q (w 0x13760ef81cf150a 0x15e426e8c3710a9 0x73c41a8f110556 0xff476a41cf83be) (w 0xaae115834483bf 0x39143ff43fd81e6 0x200c1118a191e22 0x73c7888c1512ae)) (q (w 0x159464a44dd903a 0xa0c08a87788b37 0x28b401f8a9f140a 0x14402d89cf1686) (w 0x24b2028c6510a42 0x16540ce8a7f167e 0xf0448985b5175e 0x3c46cf8a7a833b))))) (q (q (q (q (w 0x6747998f210edb 0xefc1e082ed05d6 0x244c26e8f11065a 0xba41228284833b) (w 0x244c62383bf10fa 0x73c328805b11d2 0x26723bcc89909ba 0x2264623887d048a)) (q (w 0x23a448981cf033a 0x3c440288778833b 0x302a3bcc1cf09ba 0x25fc12286e50ee2) (w 0x3e9c799876d10fa 0xefc1e0819f05d6 0x22cc37d87790e2a 0x3c442da8913033a))) (q (q (w 0x6760e7865109ba 0x274c44c8d2d10f9 0xc0402d805105b6 0x3c4563883e80a3) (w 0x9045e083e914f6 0x92443e419f8ca2 0x31a4543419f833e 0x67c45986fb0e26)) (q (w 0x1441df83c10146 0x3c440ce891310be 0x2112028c4dd039e 0x25ac0e7419d8572) (w 0x121c4b8405180a2 0x1c2c713889e833f 0x2082124c6890602 0x28ba16dc2491c8a)))) (q (q (q (w 0x13760cb819300d6 0x20ca3b6cc6f150d 0x97411047718cf2 0x1c4c3b6871484bb) (w 0x395c7228be68edb 0x1c523bcc7050e0e 0x84a3c1c9a30f62 0x4441538ae90492)) (q (w 0xb6c42142499ca6 0x38dc343846e85b7 0x11be4118579121a 0x11bc07586290f05) (w 0x6f40e182db05d6 0x29c41df83c10146 0x4b4729824915d2 0x92608885b509a6))) (q (q (w 0x279442386fb12f1 0x31d43c142db94e2 0xa3453c446f94e2 0x320c44047b18642) (w 0x3a46978d950f62 0x114c2af8ca090a3 0x11bc097885108a2 0xbac5388a5f0f5a)) (q (w 0x28c0e185b505b6 0x2ba41df81110782 0x255c45742db8492 0x2adc4238223045a) (w 0x114641388650ec2 0xb343c187b11625 0x1c4c43482130146 0x31cc53883bf0782)))))) (q (q (q (q (q (w 0x2ba422886fb17d2 0x4442da824905b6 0x9262c586048427 0x2ada16dcc5d1085) (w 0x27c58b4451989e 0x11446908c87078e 0x308c53d83170052 0x21f447480eb156e)) (q (w 0x1db204fc2131226 0x27c07582eb1346 0x70c729887d11d2 0xefc1e080a30396) (w 0x84c48981110b6a 0xc84613837c813f 0x36407487330ec6 0xb342378c8714be))) (q (q (w 0x23a437d87130e2a 0x244c08885b51166 0xefc051809f0426 0x27e1e081c30396) (w 0x20e441e8ea3106d 0x15244de42139082 0x11460918a688643 0x3a62229ca9f1731)) (q (w 0x11be39287230b52 0x25b22afcc8914fd 0x149a3b6c9530aee 0x1e0e0368c0708a6) (w 0x1c1c33c85651d5d 0x29644968e570e0a 0x227e1b3834c90a3 0x24d2478cd4b0e0d)))) (q (q (q (w 0x3a7a4b8c83f0aee 0x12fc26d4979802e 0x325c2bb87829337 0x12dc3918d870d4e) (w 0x134c237808503ea 0x1e0e37787fb09de 0x25e24decc0d14fd 0x386c382497988d6)) (q (w 0x36343bc49cf9cae 0x19944bc49d3820a 0x180a4eece570e0a 0x16244d74a19845e) (w 0x28a64b78898943f 0x28aa51eccff1131 0x2ada50dca1b0d1a 0x214449a4a2b845a))) (q (q (w 0x32a2428c3c103b2 0x25b42b3876d0d4e 0x15dc648476d92a6 0x16943b68720950f) (w 0x24b449a8a5d0dda 0x7641d583ad0ff6 0x1db6428883f0782 0x2a1c4508eb31825)) (q (w 0x169439088270d4e 0x25a45aa48518dda 0x214452c82e70366 0x22b41e081bd1a92) (w 0x21461dd88ab1302 0x2142450c9811269 0x14d426d476d8eda 0x326c1be815b1172))))) (q (q (q (q (w 0x75452f873d0ec6 0xefc07e812f0596 0xd5c1aa8caf0782 0x244c47488990636) (w 0x34a452f45358eda 0xb2c0e181d503b2 0xd6c1e083bf063a 0x22640828a7f1602)) (q (w 0xda429a891311d2 0x14d61d4836c86d3 0x16723b1cd3b1251 0x3ac6b8476d834a) (w 0x1ef63de859c90a3 0x24b245cca3d10f9 0x22cc1d4878314b2 0x22e40968c23062a))) (q (q (w 0x198410a478390fa 0x228210aca490c46 0xda61b4883f0f06 0xfbc4c48a2509bd) (w 0x105c23047838c82 0x18ec41786210a2a 0x20ca3c1c7830bc6 0x39a22cdceb10b36)) (q (w 0x20bc1de8dfd0e1e 0x1184697851514be 0x3a420b825704aa 0x1e0c310862301b2) (w 0x166c41d85e30c76 0x16946a48cab0d2e 0x274c41b82130dda 0x20c441585b5025a)))) (q (q (q (w 0x27c1b48e45104a 0x1e0e2ba8cda88c3 0x22862d28bdb1956 0x2c1c33887830e05) (w 0x1694655859b1076 0x84e2da88370426 0xfbc2318a2509b1 0x30541a5883b0446)) (q (w 0x391410984bd064a 0x1c82109c6ef013e 0x20cc41e85a30d56 0x166e338868717fe) (w 0x1b3421382790891 0x90c622859b1d42 0xd2c41d8aa90446 0x12c41928c150caa))) (q (q (w 0x84c41786ef1142 0x11841b48e4509a6 0x9e60d683b28427 0x3ab22cdc679185d) (w 0x15b472b87051302 0x204410983690e0e 0x254c2ed42138426 0x168c39086af0d72)) (q (w 0x1f7c6ad86791856 0x118437785790e06 0x2594109882306d2 0xc5444042138426) (w 0xdcc58144618626 0x2ba410980eb06d2 0xda632a8aa88427 0x11ba0bacdd702e9))))))))) (q (q (q (q (q (q (q (q (w 0xa0a237c6ef16f6 0x2a523c1c9f50166 0x3a143654811896a 0x2286355864b153e) (w 0x22e642786931a25 0x254e0498a5d1b2d 0x16ca4b2ca2b10b9 0x391442049d38a8e)) (q (w 0x26041e089370396 0x27e04f82131286 0x136026823f006d 0x84e0cb80ad0325) (w 0x155c2a884d70491 0x28ae1188d62944b 0x234252cc20b0e55 0x8ec13e4a5f81f6))) (q (q (w 0x2a561338eca950f 0x25ba554ceab1d99 0xbfc1524ac781c6 0xcc45ee4aff810e) (w 0x21bc74787049607 0x2c4e34186cc961f 0xefa58bc09f1245 0x7547a64b2385d6)) (q (w 0x124c71886a29677 0x2d0e192836c967f 0x2d4e20c863f0c49 0x2e660fd8ef70001) (w 0xa125d7c1a511a1 0x2f6e1228bd38ca2 0x5ee26684cb02f5 0x2f763e8863b0f89)))) (q (q (q (w 0x1aca5f3c3251bf5 0x13c42646b384ca 0xec5d94bed8072 0x114619284509767) (w 0x37c0798a251769 0x2ed61f7864115ba 0x2a5e377864b152d 0x39523bac6510ee9)) (q (w 0x15944b64bf384be 0x42c61f496d8b46 0x1a52603c4f509e6 0x3a2a604c45d08d2) (w 0x1c4a606c64b0dd6 0xe22609c37b05a2 0x3946fa4c15853a 0xdb45a38b7a984f))) (q (q (w 0x15a47814c3f8dde 0xdf40d18714989f 0x14d637785348347 0x347a62ec32d1ae9) (w 0x25ec3ff4c5f8c82 0x31be2c784f898d3 0x181e19e86d70c0d 0x241263ac4b50d95)) (q (w 0x259a482c8290cf2 0x8b45044c8181d6 0x75c09d4a098446 0x1aac6e24c89808a) (w 0x326e37d87129923 0x348214ac32f0529 0xf942724c9f804a 0x64007801707c2))))) (q (q (q (q (w 0x380c42344e588d6 0x8ec1f14ca99042 0x3b1c3298a6f1556 0x100c1fd8ea899af) (w 0x336e230833c87f7 0x306266ec32b0ee5 0x29e438980c30416 0x304c0128bfb15e2)) (q (w 0x834062878099cb 0x29e41be87130cc2 0x298a062cc13004a 0x5ac0cb84dd00e2) (w 0x5540ab828889bb 0x55637d837d14f2 0xf541e681f913f5 0x134408b85088513))) (q (q (w 0x192c7278d76822f 0xcc243841499e3 0x2be62a48af8890f 0x2689c6531e19) (w 0x133c2818aa30b56 0x16c2898af69547 0x16c326828095ef 0x34b606b8da49a53)) (q (w 0x34be33b8683001d 0x120269dc0710331 0x350e08a83311e2a 0xcbc12f8dbd0901) (w 0xa9402783649a93 0x1f42152cd490fa2 0x19c479c4d4b9cba 0x15c62b887069ac7)))) (q (q (q (w 0x26c46d18e210fa1 0x35d637687228fa3 0x3a9a6bec30b0799 0x1b743924d878aca) (w 0x4040df81369b1b 0x365e0ab80ce837f 0x16ba6cfc3271c91 0x91430a4da5836a)) (q (w 0xcfc04c8b0a9b7b 0x338c189890f11ca 0x24e204cc7d110f6 0xea45674df595fa) (w 0x217411689389c37 0x21ec2bf8c37192a 0x25d47c8893f0fa2 0x1daa713c7d110f6))) (q (q (w 0x15b426c8ea707d2 0x356e64a8d5b0a9e 0x263c42e8d430549 0x24fc3688d5b1272) (w 0x389c4908da71b16 0x243c47282e90782 0xc547c88099112e 0x260c4ba80250446)) (q (w 0xefc3e8887b1162 0x388c5678da4854b 0xcb4377838b0e4a 0x16d47c882a50752) (w 0x206a04cc099112e 0x250404c82a59302 0x1c3400082a48133 0x2661dd85b50132)))))) (q (q (q (q (q (w 0xf4a152c96b127d 0xa9449c48e59dee 0xaae07382aa854b 0x356e264851309cd) (w 0x36a2543c25f150d 0xe4c70a4d8b809e 0x1545bf8e149b4b 0x264464830b0ff2)) (q (w 0x23241858e149b53 0xd8c5de4e278132 0x36a41418e2716fe 0x264464830b0ff2) (w 0x375c5058d4a977b 0x24ac2c486f5023a 0x38541cd8a4b0e2a 0x1bec5de8655084a))) (q (q (w 0x36945fb88b11282 0x264464830b03de 0x196414782b4977b 0x217435082f1045a) (w 0x20459787cf0f12 0x318c6098cc10e7a 0x232448783150df6 0x1f4443d82a50132)) (q (w 0xbc66cd88b0856b 0x24ac2c781d1056a 0x21ec57089211e1e 0x264464830b0fa2) (w 0xa9447e8bbd107a 0x1bbc6cc8ef6856b 0x23923c4c30b17ee 0xc2c02d865513e2)))) (q (q (q (w 0xad43fc80991192 0x23243fc87891282 0x308438942b58132 0x243c1bd8c130346) (w 0xc543fc8b7f012a 0x22c437d87d110f6 0xad41cf89410726 0x204215ac0991192)) (q (w 0x21c32a86cb1b1e 0x1fe467b4789896a 0x21ec70182f091cb 0x264464830b0fa2) (w 0x239441e82b51036 0x217215ac0991192 0x24844c7857f186e 0xcfc07180eb107a))) (q (q (w 0xa963e8887b054a 0x7e451c87cd1281 0xa241e683d51162 0xc2c152881b0ff2) (w 0x21ec18980991192 0x24fc15a88970fa2 0xa962b48c308133 0xe2a15ac30f13f5)) (q (w 0xad41ea42f182c6 0x14645bb47cd879e 0x29ec014834491cb 0x147c537490f81e6) (w 0x184e12086129257 0x3392062c6fb0189 0xe7c39249f18df6 0x361c3834a6f8dde))))) (q (q (q (q (w 0x2644998df71a12 0x21ec40d893912ca 0x2adc43d49658fa2 0x24fa40dc81b0fa2) (w 0x255c49f496592ca 0x255e4b280991266 0x24844ab82231035 0x2642b889329037)) (q (w 0x206e49f881b12af 0x266c61682311231 0x248248ccb0509be 0x1a2441e896115a2) (w 0x21743e8887b0ec2 0x37d23b0c0991266 0x21ec45887610d02 0x118a3b0c7050fa2))) (q (q (w 0x28fc49c88fd045a 0x24cc3e8887b0d02 0x2586338881b0132 0x25963e88b9710f5) (w 0x26449989611219 0x23f477c8fbc921b 0x15d475884a91272 0x2f240fd896d1d4e)) (q (w 0x1fe4237832d0752 0x243441e80f11036 0x1f4443d80991266 0x11bc4b2889688df) (w 0x25043b0890d107a 0x248440d812d00a2 0x279442e446f92ae 0xf3a237c93f08de)))) (q (q (q (w 0x20f215ac289056a 0xc5419f80f11c8a 0x1fe449f82b51162 0x11bc46481fd10f6) (w 0x264499851d1242 0x52a254c7d11036 0x7f42548151016a 0x232404c89331036)) (q (w 0x3a5c3f0409988de 0x14604f8050816b 0x24008846f8fb6 0x6a254c5710026) (w 0x4400487d712f6 0x243eb84a90026 0x12a63fe80130022 0x6c00089811e3d))) (q (q (w 0x4c00880090fae 0xe4c3fd84a90ef2 0x22c5aa8375016a 0xec01e80890106) (w 0x328c6dd40b58fc2 0x9ea254c7e10012 0x25d4111857192be 0x334c3ef80b50072)) (q (w 0x1d8601e87e10076 0x51c52581fd0fe9 0x1f5a3bcc0390076 0x4c00880090ec2) (w 0x2461187da8ec3 0x2d418a80130022 0x1f2a3e8c4a90fbe 0xcfc078814703de))))))) (q (q (q (q (q (q (w 0x1f6c01c87d10fb2 0xc5400980110012 0x1d8425487df016a 0x1de43f947d18076) (w 0x1f2c59087d913b6 0x4c0048011136e 0x1f843e887df007e 0x12a43ef83150ff6)) (q (w 0x12a605a86fb0ec2 0x12a43e1839f1d2d 0x4c00480110ec2 0x196c4b144a98fc2) (w 0x367407683ed041e 0x1fac1a189cd0606 0x194432a82230fee 0x1fb4185828304f6))) (q (q (w 0x1bd43f980390fce 0x55c53c86f30132 0x1bec18a837d02b2 0xf425486ef0ffa) (w 0x1c12107c0b50fc2 0x1bcc04c865b96c6 0x1fdc11187e10952 0x12a43708e73068e)) (q (w 0x83c3ef87fb0fc2 0x2400880130f96 0xd1e33c846a841f 0x292c3fa830b1799) (w 0x1bec10786f50fe6 0x12a405a86ef0ffa 0xed474b420f8fc2 0x12a43778089041e)))) (q (q (q (w 0x1f8404580b506ee 0x18e43408dbc816b 0x12a638387fa841f 0x15b41a347618a9e) (w 0x12a43fd87050b02 0x4400d8c270f96 0x2ecc78f80b50012 0x15ec1a344a98026)) (q (w 0x1fec0a087050e0e 0x22c04484a91396 0x39c67044a98106 0x1f2c4db87fa8ef3) (w 0x16c42a081928fa3 0x360428447d99502 0x6f404487d90dda 0x16242e081cd0f96))) (q (q (w 0x1d8401f803b0a0a 0x4c00d8bb31e3e 0x39323f0c0090022 0x26cc28487db0976) (w 0x4c004803b0022 0x1bb43ec44bb807e 0x1f2c3f087df0976 0x16242e081bd039a)) (q (w 0xec25487f30a0a 0x4400d8089007e 0x4c5d98f1f0012 0x193470244a98ec2) (w 0x330430f86970ff2 0x13d436c86d106b2 0x2d4082858f18de 0x1f7c67487f68977))))) (q (q (q (q (w 0x8401189670c0a 0x1f42011c0b5003e 0x4c0048011039a 0x2d436c8b008a0b) (w 0x1f7c10787fa8fa3 0x186420083590626 0x4c004801117ba 0x3b22107c617016a)) (q (w 0xf412b87f90c9a 0x96a1acc0b5007e 0x171230cc41d0f2e 0x30140eb80a10ec2) (w 0xd6430c820f0046 0xd6c36b831d063e 0x12ec3e184291602 0x1f4427a8591129a))) (q (q (w 0x12a427785290a4a 0x6c05a8f1f020a 0x8e00980090022 0x41401185050275) (w 0x3c7c25484ef0a4a 0x2400880b50036 0x2be45d840238026 0x27646a98e530692)) (q (w 0xe4004803b0022 0x1324041803f007a 0x7643f281bd03af 0x2d2107c1cd0f96) (w 0x4bc4b7435986ae 0x2d40098f1f06b2 0x1954185827e825f 0x3d421acc03d0072)))) (q (q (q (w 0x1f9401e80390616 0x4400d81d90977 0x13d60098f1f0012 0x14ac01181d70fe5) (w 0x1f940e687cb0952 0x24008801b03b2 0x13d40de80131e3e 0x9ea097c12f0fbe)) (q (w 0x9143fb41d78616 0x10c2282c64109eb 0x273427a4619804e 0x104455744f58446) (w 0x19e4343868108d6 0x144400487fb0e0a 0x193601187f30952 0x326c34b86551381))) (q (q (w 0x1c8437389dc8f2f 0x1f0c37689730a1a 0x4c004803b0022 0x1e5c3e8c7f3007e) (w 0x17042e28589093a 0x271c1b9809f0fca 0x14ac09780231ca6 0x3c7c32687db0952)) (q (w 0x4c00480110036 0x88c1ac412f8ff6 0x3ac4b3809f0fca 0x14ac09787df016a) (w 0x24008864d0fb6 0x4be0098f1f0952 0x134c295809f0975 0xd660098f1f0952)))))) (q (q (q (q (q (w 0x30144b1869b0e25 0x7342e284a3093e 0x4439a875b01f2 0x1f9c3f680130012) (w 0xc7c18e83130da6 0x13d44ce4373816a 0x13d41a644bb804e 0xdcc2a78b2907d2)) (q (w 0x1f7c1888f1f0976 0x4bc18d8b550626 0x6c2c9858d016a 0x26400980090022) (w 0xec264850d0de2 0x14443f5803f0b12 0x22c04483591396 0x8c3f984a90106))) (q (q (w 0x1c4c34f8c0486e7 0x4409e8043008a 0xc7436980130012 0xdcc10780b5063e) (w 0x14343f586f10132 0xd644e584c90a22 0xfc01d85890b26 0x12a400480110036)) (q (w 0x8c3f980131e3e 0x2d409783130fbe 0x1c5404480830116 0x1fda107c12f0da6) (w 0x26742f785050c0a 0x9401384bb0ff2 0x7343b085c086b3 0xd6439a875b01f2)))) (q (q (q (w 0x132428686e90b12 0xec3f5852b09a6 0x12a400d803f0fce 0xc7436b83111e3e) (w 0x1bb418987df063e 0x83c3e180230fe6 0x2d5400980090022 0x22c05a812f0636)) (q (w 0x1fea07cc0890106 0x19b423582a110de 0x4c3e5808b0dd2 0x312c18880090022) (w 0x1f443fd431f8db2 0xe64711831f09f6 0x312c3f287cb1b3e 0x3e428887db013e))) (q (q (w 0xc4478f84a90036 0x1bb418987df0db2 0x83c3e180230fe6 0x2d5400980090022) (w 0x22c05a812f0636 0x136a07cc0890106 0x26dc190431f8ec2 0x764771432193d2)) (q (w 0x2400883210fae 0x14343fd85890026 0x3e418f89cb0992 0x2d5410787c30dda) (w 0x4bc18886d90636 0xec78f80230fe6 0x22c0448083007e 0x24008801b016a))))) (q (q (q (q (w 0x3a546e040238026 0x15a438387050af6 0x1fec62487c30e0e 0x6c4dd83491a66) (w 0x8c25485130fe6 0x20e00480110026 0x442bf897b0f95 0x6c38380130012)) (q (w 0x4c00880090fae 0xe40eb40898ff6 0xcf41118089007a 0x2d404187df0626) (w 0x8c0f78bd08107 0x2400880130f96 0x2a845e880228113 0x4c00480110fae))) (q (q (w 0x1612044c0890117 0x1c1c38285ab0912 0x14342c48f670f86 0x44004803f0076) (w 0x1adc141403f8026 0x2f542a083c90e42 0x51c38284890b0a 0x1fcc62487c30e0e)) (q (w 0x1b9c69987fb007e 0xe401d83490dc2 0x2240be8023007a 0x4400480830036) (w 0x1f7a011c08b0026 0x22405a8023172e 0x4400480830fb6 0x15941a340098026)))) (q (q (q (w 0x2438287071cae 0xc2c5dc40098ff6 0x4e32180988023 0x1092011c94f0131) (w 0x185c35a40398c2e 0xf630b84268077 0x26201fc5ef0131 0x1aac04c40838bea)) (q (w 0x22e31680988113 0x26205ac6330131 0x18c404c40f98c5e 0x75e31b8098825f) (w 0x1fa2107c61704d9 0x192404c426d8c2e 0xc863798098863f 0x2621a3c64b0131))) (q (q (w 0x1bac04c43598de2 0x99e133809886e7 0x2621e4c5f70131 0x1ab404c44258d4a) (w 0x10862108098884f 0x262134c2690131 0x18ac04c426184c2 0x996132809888d7)) (q (w 0x262254ca150131 0x2ab404c44bb9576 0x141659a809889eb 0x2622f7cca70131) (w 0x2d6404c45f58c8a 0x18ae6a380988bef 0x262316cd5f0131 0x2b5404c462f942e)))))))) (q (q (q (q (q (q (q (w 0x18ce6ab80988c63 0x26231bcd590131 0x334404c464397e2 0x192660880988c8b) (w 0x26231ac6350131 0x299c04c464b91ae 0x1a966f080988c9b 0x262355cab90131)) (q (w 0x39dc04c46ad9cea 0x1bae75180988d6b 0x262378ce7f0131 0x3b9c04c46f39df6) (w 0x1d864ad80988eb7 0x2623cbcb9b0131 0x26ac04c47d19c5e 0x9ae13580988fb3))) (q (q (w 0x2623efcd0b0131 0x2d3404c47e19afe 0x120e24180988fcb 0x262323c6470131) (w 0x35dc04c47e79bda 0x1fae6d780988fd3 0x199a3f6cb8f0131 0x376c04c46678c2e)) (q (w 0x1fd668b80988fe7 0x2623fbcaa50131 0x2eb404c47f994aa 0x1ff650d80988ff7) (w 0x26240dca950131 0x303404c483d9142 0x21be54b809890bb 0x26243dccf10131)))) (q (q (q (w 0x1acc04c48979a52 0x22866b780988d67 0x262458cc910131 0x185c2fd409998ba) (w 0x185e30b87888bf7 0x1e2635783a10e4d 0x2d238cc5890e31 0x23261a3832104ce)) (q (w 0x235e32a84b51a81 0x1f2a47ece7b1099 0x1f5c04f87db136e 0x1392486c7d715d2) (w 0x13962da851d1c2e 0x24361dd890d1019 0x119423384e508dd 0x1fc4386800108b6))) (q (q (w 0x600483bb121a 0x11be004846711f9 0x1fc4272801b12f6 0x119422d8467121a) (w 0x1bbc63f401b8012 0x139600487dd1946 0x140a47ec0e319e5 0x67441249218a22)) (q (w 0x2c8c64f419d9102 0xcf4112833f18e6 0x27ba499cb3b062a 0x2404949398012) (w 0x24fe00489fa8127 0x291a4a0c009145d 0x2451a494d8012 0x255e0048a38929f))))) (q (q (q (q (w 0x2dea4adc00914b9 0x244fa49618012 0x25b60048b7e92cb 0x116a4b9c00916f9) (w 0x241f2445b8012 0x119e004846687cb 0x11924cdc0091409 0x241f344658012)) (q (w 0xf8600483e087cf 0xbd2435c00910d5 0x2453142f58012 0x26ae0048c54933b) (w 0x31fa4d9c00918b5 0x2458c49cb8012 0x27a60048a9e93bb 0x33da4f7c0091999))) (q (q (w 0x246f149f58012 0x1d56004875493f7 0x1ab2502c0091c59 0x2473c46ad8012) (w 0x1e6e004879a942b 0x3bba3adc0090eb5 0x2477b4a178012 0x2136004884c9437)) (q (w 0x2c6a517c0091f91 0x242044a358012 0x1fb600487ec8813 0x30d251cc0091879) (w 0x242294a3f8012 0x20f6004883c88a7 0x1e0a4a9c00912a5 0x2414447838012)))) (q (q (q (w 0x291e0048ec28513 0x30fa52ac00919dd 0x246934a5d8012 0xfee00483fa94c7) (w 0x2e6226ec00909b9 0x243e64a678012 0x2600482b48f9b 0xad626483590dd1)) (q (w 0x976199829904b9 0xb5c0d580b90125 0x11458e4a7b879e 0x3264079858a9503) (w 0x13ee27d8efe8b17 0x120453180851d0d 0x24a54acd431b72 0x2a7e72e8a978232))) (q (q (w 0x247244bc267112d 0xc2c6a68839172e 0xf341cd8a1a954b 0x224c1cdc30b1366) (w 0x23e2552c817154a 0x17941f785ff1752 0x246426f8b0d050e 0x30dc344854f057a)) (q (w 0x25ac498822d10b2 0x237448489670446 0x24fc1c542878616 0x6dc0d583d08bff) (w 0xa1a093c12711bb 0x380c456428781d6 0x224c4fa88391b36 0x247449a830b050e)))))) (q (q (q (q (q (w 0x288c5824287954a 0xb644b083b29213 0x1b1477081bb12b6 0x1c1a1d9c7230e42) (w 0x20e449a86871ec2 0xeca41cc91d01e2 0x1c121d9c089068e 0x22b241cc9351072)) (q (w 0xc4c18a88931c36 0x24dc04f8817067e 0x249c48e88c50222 0x2474385854f15da) (w 0x256c4f48796902f 0x18ec47c862f0c56 0x8b44568d1f08c6 0x1a0442c893115fa))) (q (q (w 0x247408889370d12 0x231441c88170ce2 0xf02088c935050e 0xdcc1d942878382) (w 0x205e5c28e1688c7 0x44449a88398e0e 0x21663778dc48223 0x224e57b803913b5)) (q (w 0x2fec12d80fd18ed 0x147c66b48ad95e2 0x5563d88154918b 0xc2c33c84250d89) (w 0x2466354809291f3 0x2a6a47cc34711f1 0x1334355491d8cfa 0x249e19082670de2)))) (q (q (q (w 0x1d52498c4010c59 0xe4c55a83cf05ee 0x4440af42f79b36 0x57e28884a88223) (w 0x187c3aac347025d 0xd6c20b869704a2 0xd6e0828d3119aa 0x18c249ac0890e41)) (q (w 0x108408b49378d02 0x2a9601f86e893b7 0x100466384e109d5 0x2ab62f983e689c3) (w 0xf455ac4c909d1 0x24a55cc4011256 0x8ec5234abb8536 0x2a345b3860d099a))) (q (q (w 0x2a3632886770be2 0xc2c5a3896d10f5 0x16c211487b84ce 0x51a56ac81b0eb6) (w 0xc2c1444b1994c6 0xf340fc89568513 0x7e45d34b1b940a 0x2b0e3298ac2963b)) (q (w 0x1382594c69703ad 0xd1c4c344e18c9e 0x283a59ac23904c2 0xc846aa4a0f8c9e) (w 0x245619889149677 0x35b25a6cac5057d 0x4545224b558caa 0x84c4a0819296b3))))) (q (q (q (q (w 0xaf417086c48427 0x1a1612086850ca2 0x1e5e4088b630f2d 0x846308a4b18d5) (w 0xd144b786d3062e 0x38c0e6833f027a 0x3ada010cd2d11fa 0x250672b87070cfe)) (q (w 0x1882204c40909cd 0x2ce2249c48f0926 0x32544894b638616 0x244a5bbcca50a9e) (w 0x18ec2494b7b92d6 0x242a249cb7b1216 0x124e24985e312d6 0x244a55cc51f1571))) (q (q (w 0x60419f44938926 0x124c31689128303 0x242c3208be296f7 0x2dee247848d16f6) (w 0x60441889b71225 0x12342de8b7b1206 0xdd20c0cc7d0922 0x99c40d8bf90a02)) (q (w 0x13cc452888b120e 0x123c36c83150626 0x60424980890922 0x12342174181922e) (w 0x6060c083e9091e 0x6043208b771215 0x18ac049418194e2 0x1bac211812f04ca)))) (q (q (q (w 0x29c448b808912ba 0x4442148493068e 0x108405a41818302 0x3c3c640b586b2) (w 0x2a9a247c019002e 0x146c0884493884a 0x7de0fb81108a03 0x44228dc51d0221)) (q (w 0x15e4088451d8b8e 0x7d60fa81108af3 0x4420f8c1f10221 0x15d408845738ae6) (w 0x15de2bb81108aeb 0x4422b7c56f0221 0x169408844ad895a 0x168e2d181108b4b))) (q (q (w 0x4422d4c5a90221 0x172408845a78b4e 0x17262e581108b8f 0x442258c4b10221) (w 0x12dc08844b38966 0x172e2e78110896f 0x4422e7c5d30221 0x145408845218a42)) (q (w 0x145e28b81108a2b 0x442287c50f0221 0x7f408845cd8b9a 0x17462e8811083fb) (w 0x4422b1c5630221 0x159c08845658aca 0x16862d081108acf 0x4420f5c1eb0221))))))) (q (q (q (q (q (w 0x79408841e983d2 0x7fe0ff811083cb 0x4420fdc1fb0221 0x175408845d38bbe) (w 0x17662ec81108bab 0x4422edc5db0221 0x177408845d78bae 0x16be2da85ae8223)) (q (w 0x12e22d8c5b50b61 0x16d429444b98b6a 0x160e2da85828a53 0x81a2c2c5b50b09) (w 0x16d410142078b6a 0x14962da85248407 0x148a295c5b50a55 0x205c74945238b6a))) (q (q (w 0x17763288baa8b6b 0x276a2efc08714cd 0x19545b146eb8a32 0x114e04284528f1b) (w 0x20f2418c45d1551 0x6045da483d810a 0x68e37d81a28303 0x852445c6fb1825)) (q (w 0x7f42e94005800a 0x109c36542158a42 0x7fc452c0931272 0x240e2ea85d3035e) (w 0x123a483c5a50e41 0x2e143838e570aca 0x1c1c2a785bc891f 0x1236248848f091a)))) (q (q (q (w 0x1134225847d001d 0xf2413080b4891f 0x12462d28bce816b 0x1b32485c6710e09) (w 0x15d438549178962 0x176405d85d492bb 0x299e210892093b7 0x1752246c48d1225)) (q (w 0x2d9a489c4ad0ade 0xfec2224a71848a 0x14042d084210c6e 0x10943f94aa78962) (w 0x133426583e507f6 0x1e2a554c4030dbe 0x7fc0884b63848a 0x1abc04944b38966))) (q (q (w 0x200404f884896ef 0x152e2a586e896f7 0x2d4a2a3c5470dd1 0x18625bec6d706a6) (w 0x3c000401f803e 0x186661480170032 0x20d45bfcc230ffd 0x6860d08ec0971f)) (q (w 0x1f625ccc1ff12d9 0x2bac21147d984ce 0x2c225cdc7e704ce 0x12345244b09891a) (w 0x1ce624687389493 0x1d223cfc48d0f3d 0x12340404749891a 0x1d2e246874a8103))))) (q (q (q (q (w 0x1cf23a7c48d0e9d 0x12343d1473d891a 0x1ebe24687ae8f47 0x1cb239bc48d0e6d) (w 0x12344dc472d891a 0x2afe2468abe9373 0x3482032c48d00c9 0x12346214ba7891a)) (q (w 0x2eae2468d4e9753 0x22fa398c48d0e61 0x123442948bf891a 0x2eb62468d0e90a7) (w 0x4fa5d8c48d1f4d 0x12344ac413f891a 0x38624680e092b3 0x16521dbc48d076d))) (q (q (w 0x12344d14595891a 0x2ece2468c869347 0x9225dac48d1dd5 0x12347694249891a) (w 0x258e24689629773 0x12512c48d1449 0x12344994005891a 0x162e246858a9267)) (q (w 0x311a0aac48d02a9 0x144439448d891a 0x19fe33f8d00977b 0x299e1ac84c914cd) (w 0x2f3662b82c3002d 0x1ba249ac3731269 0x6125e8c3250642 0x2a9a5eec15701aa)))) (w 0xd642108921063e 0x9218992 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9334782164709875376193),(2,17780534069264881301672475809391337476),(3,1823994135250616324),(4,106115422748825),(7,128657491853445),(8,129757741711553),(9,15638241382),(11,128657491853459),(12,128657491853475),(13,9335011857087903858753),(15,468414498118737925),(16,4685909880173521772569),(17,100617126215782),(21,3726571090403085459461),(22,8560226109437932511365),(28,13423403111),(29,1144045712696524903),(30,14362927207),(31,15369789542),(38,882800644452352133),(40,116556756066369),(46,900803498022609028),(50,22971287808256118655918084),(58,8117549279966917795987),(64,222654191878160),(65,15772442726),(68,17114718310),(69,9076870068534930620518),(71,1139539363417579677),(72,15906586797),(73,11678236816),(76,855786745819873382),(78,53332622319625),(79,5704785945),(82,8412688192243150422181),(83,53332488495121),(90,1044953324540158054),(98,38385830008722074716381205),(103,382836206641291283),(104,7010587004609114628248),(112,1967557159286397832119031714529298),(123,207993875130472238561800372228),(124,9076870068534930358374),(131,9335038892431375573125),(136,999917878492004448),(139,9076770979995400216723),(143,945856537733341331),(146,968378385771675807),(147,7121262964351293382802),(148,7896030720696392024215),(149,1004420376862843026),(151,1071984267951915110),(156,247711724743057416),(159,32040113293503725117644845),(160,139102919524565),(164,222855202075917003447540531204),(170,314456719431451236625813733380),(175,7933059333877948137574),(185,120409074008211),(186,549710364511261551708943384731),(187,8043622687135627444370),(189,959382731590189211),(192,3726679198787327926308),(197,6678523052597913075780),(202,9335038892430503157900),(206,6715348961458999623708),(207,116561655931021),(208,163424406938735201178414628868),(209,69822948196383),(223,247715023881969684),(231,1026937271796375576),(232,436900845800628241),(235,9076870065234516426854),(238,454914145604149284),(239,1044961021390299300),(242,88521357631584),(244,88521357598816),(245,106113677910112),(248,88521223381088),(250,88521223315552),(251,106113677893728),(253,88520954880096),(254,106113677860960),(255,106113677795424),(257,5940563246247708852321),(258,1482810),(259,7084274890716094791777),(263,819750800901554279),(265,990894734305370266),(266,8117504251668567629920),(267,127555161317512),(268,71335257428897847452237997),(269,128654404575399),(270,1108009767241310371),(282,486444289992597549),(292,257522056869060610790890029060),(293,9335083928427649278085),(294,8560320698774204096645),(295,954846692409614360),(297,60480052568134),(302,1017916331868324003),(304,11208515686),(306,11745419366),(307,12282290278),(308,100616522457190),(309,9408663734190483832934),(310,100067035111527),(316,7084410014100092207265),(323,4362330141),(324,12953542809),(330,5152341174138245876982555740504227),(338,1139541012685430828),(340,3800484182881995169835),(341,29140078239749),(346,1017931727581364326),(348,102815948365981),(353,139103590523037),(365,66497819971824076374573100),(375,71335183439204038474481702),(376,855786745484271773),(378,106114751766686),(379,12953542839),(382,837725059920863261),(385,463926292795432998),(399,15638012006),(400,16577388646),(419,1908838),(428,16577650790),(429,69824827285529),(434,824255500577439880),(435,138550613155986),(436,1148557008972677321),(437,104465886920854),(441,17114783846),(442,1148520721598955670),(448,4501271293853754957843),(461,12953510041),(473,1148553160748957798),(475,30527812154203187353722896),(482,2064565),(484,15235047526),(491,89070240825411),(496,108312768168068),(497,109412279795844),(498,116009349562500),(499,124805442584708),(504,12886384704),(508,25390246441303525124358148),(509,1053962173867958469),(510,46732801318917),(516,66498890031615633920467101),(518,1026937276964864197),(519,954875284611965060),(520,1026932878649892996),(521,1026937276696404100),(522,1026937276964839556),(525,179226167279687),(526,179227241021511),(527,179227241136199),(528,118210990497894),(529,14362935495),(530,16040943718),(531,16040452198),(534,29319845709387882234544132),(541,74357535088955371766227094),(544,815240603466088476),(547,534852968530387177594783252633),(552,968378385771700371),(553,936859234150260876),(556,33551602663466231138893870),(557,112710814679172),(560,102266795630643),(561,140203571806310),(562,120407396073604),(563,129203489095812),(565,131404995551334),(567,959355790870741020),(568,53332622811168),(575,16980254925),(576,1148518522240049296),(577,1139536614034833510),(579,125358554259597),(582,36288246243381),(583,579426064126848921316006887557),(584,77076990962255236231798880),(585,1139539913911959654),(586,9076798001594171441305),(587,1482925),(588,90716957892709),(589,1062946280693801093),(592,2251609940124851391568268228935710),(594,1513254010118275088),(595,1513262256791060496),(596,7969961829224621981798),(598,14027432032),(600,14027399264),(601,8191327256760424734816),(603,14026940512),(604,941364485729419361),(605,1031442525658071142),(611,65965413987461547400737329301910863876),(618,3837377677628765667349),(622,990912327095525533),(624,1031445275242733732),(626,9408654718194666209334),(634,1031441426146426982),(637,552186245069317037292784853125),(640,119311307448416),(642,1148545463496523878),(645,1144019321196298385),(647,119311441764448),(650,119311441666144),(651,119311441272928),(653,119311307055200),(654,122610379333728),(656,119310501748832),(657,977398781112287329),(658,977398781111894113),(660,977398780306587745),(661,977397680794959969),(666,1148520721599053990),(671,409874299294556180),(675,1108009768114151602),(677,1108009767845380251),(687,74355948493304298526662741),(689,121510733455456),(690,139103053766752),(691,121510732996704),(695,121510330736736),(696,91270472073281),(697,121510330343520),(698,139103053652064),(699,121509793472608),(700,139103053258848),(702,8154420250116200046739),(705,9298154428528259072097),(706,8154442781860312612961),(707,9298154428528259072029),(709,250093812170479058623748546581),(714,3542202739854049247256),(717,139104127500388),(718,12913288357932669026334),(719,12913288357382577635358),(720,122610245099616),(721,140202699612256),(722,140202699579488),(723,122609976205408),(724,140202699120736),(727,1004422578033639521),(728,1144036915529629793),(729,1144036915530088606),(730,1139532208202743836),(731,17047134334),(733,499958389288804420),(739,122610379268192),(740,122610378874976),(741,121510599204960),(742,122610110439520),(743,121510061940832),(744,121510598811744),(745,990910679237263456),(746,999920078052524128),(747,8191345279406278180960),(748,999920078052130912),(749,999920077515260000),(750,15369535661),(751,139648782508177),(758,17046683700),(759,1071967224515027046),(762,1062975419899781222),(763,140203102093414),(765,125359560679527),(767,869297544366342288),(771,66498890031570548171382820),(777,1139536614974324909),(779,1144024818083045479),(780,9335106463470297022591),(782,11073413173),(788,116558433640501),(789,17114062950),(790,139103590449254),(791,17114316902),(792,129757741351014),(793,1108014716520022118),(794,1071974922304405606),(795,129207046316134),(801,8781695138458540515430),(802,15369347174),(803,139103590260838),(804,9076829499850306502758),(805,102815948365926),(806,8191322758109136601190),(813,139095133954084),(814,69827176439899),(819,1067478471247413351),(831,9335119974267702583350),(834,125905893974189),(840,8560320691627646886052),(846,16912916534),(848,1648378493627318318),(849,1648386740300103726),(850,74357387415896648360018022),(853,9076829505347931750502),(854,1031424930250670182),(857,9408947487359381135462),(858,8560113493055747694694),(867,963869837133758550),(885,9076766468696171503718),(888,1031441426750562406),(889,104465886789734),(896,14499708363115835637818),(903,3800484189480675581997),(908,122604070322286),(917,30225580658762185879732228),(918,1751958535203815490),(919,1769950939722170372),(920,544517586435401577992574348369483201396754),(921,1787965338231652356),(922,1805979736741134340),(923,1806001730732261442),(924,217706389553168),(925,1842008533760098308),(926,224853215133712),(929,3252489),(930,3350793),(931,968376734759198867),(932,213858098855952),(933,215507366297616),(934,572010485097168925),(935,220455168622608),(936,8523620443),(937,3763523139640452431888),(938,130855172620390),(939,3219733),(940,3252501),(941,100615918256230),(943,3252503),(944,130857722814566),(945,71637267491291341035053129),(948,31435797993682746101833796),(949,1139539913710534820),(950,12913288357932669026327),(952,9335119974269178839068),(953,7969952822025300385970),(954,125908041466029),(955,3252519),(956,454892702778204165),(958,3350823),(959,3219755),(960,262463237301822896466661883908),(961,1044940128051798161),(963,222849155601905811259270512644),(964,140202632290479),(965,12148048019),(966,110513871962265),(967,140203504705719),(969,3252551),(970,454910295165779973),(971,9408744797883727650852),(973,17114341559),(974,1482789),(975,1783483732595408962),(976,135252682399907),(977,1837526928123854914),(980,99516004057112),(981,3187055),(982,3219805),(983,1769972933713297474),(984,69822948155427),(985,900808995714924616),(986,139102986543277),(990,14757962765303624187934),(991,774708206148550700),(993,1144003375592931454),(994,1026909785281298532),(997,729668911339962396),(998,12953542816),(1000,125906363768934),(1001,963859390498111574),(1002,810737003167514676),(1003,864780198695960640),(1004,1108016365586276454),(1005,954852191243370580),(1006,819744202422255670),(1007,1108014715043725414),(1008,100616253915238),(1009,55529028624429),(1010,1031424929780793446),(1011,125907370434662),(1012,104465887019110),(1013,100617260548198),(1014,1022416633161990246),(1015,972894629782790297),(1016,729666712316706840),(1017,1108016365787439206),(1018,70125003020314914723389465),(1019,1108014716520284262),(1020,609136625364445089288950341687),(1021,1071982619825324134),(1022,1139538264443166822),(1030,138549337931908),(1032,129755862401169),(1035,139103053717600),(1037,140201021595750),(1046,102816283893919),(1048,8634121187518869840077),(1049,1053962173263609884),(1052,16980287584),(1054,140198873800806),(1062,990909026882699396),(1064,454910296507981849),(1065,1842025578270933025),(1068,140203705983159),(1070,140202900504678),(1077,990909028560691332),(1079,140202900643942),(1080,9335119974269178806296),(1083,3579051173862111911956),(1085,110513872101478),(1091,1053962173800874068),(1093,69822948196399),(1094,139098758250520),(1096,9335106465116410019864),(1097,968391030155190375),(1099,905324141422518374),(1103,138550613262482),(1104,140202900766822),(1106,8560226105037201473638),(1107,120960574849205),(1110,252559717467204741429085806596),(1112,1148553157460549734),(1116,9335119974268909715500),(1118,119989614221898740826284083),(1119,4685909880174327324725),(1122,8449626716386238865554),(1124,124258102992998),(1128,3691421718),(1129,120960574849203),(1131,110514207752337),(1133,7859155249146639884435),(1134,106114684543127),(1135,135802438246554),(1137,549497985189953586),(1138,7933005275836261277832),(1139,7674638256168252833925),(1141,140200283398314),(1143,130306423800013),(1144,1139539361068720186),(1145,140202632347720),(1148,139103993077862),(1150,436878302859436054),(1153,70125815077932806009831520),(1154,9335119975917640220700),(1155,1148553160883363936),(1156,9335115397541893799956),(1157,2072685),(1158,729663412841750553),(1159,5704687621),(1160,968378385771675801),(1161,999917878827917408),(1162,1107986124788408467),(1163,1062977068898582624),(1164,131407411396752),(1166,1139539913710674121),(1168,968391031362732128),(1171,1031441424938565734),(1173,1031441426146705561),(1176,1139536614101950566),(1177,2435262984144590053401),(1178,17114579046),(1179,139103590187110),(1180,12953460894),(1183,106115691405456),(1184,9372085530456600453246),(1186,8449599696438547857609),(1187,436899197472735261),(1188,51682885427222),(1189,53332152868895),(1190,11879686302),(1191,9076653868811560362128),(1192,900819442350571592),(1193,1148553157460344976),(1194,12282405037),(1195,140200686117008),(1196,220701673461628944),(1197,140200551866512),(1198,139104060285024),(1199,1450049),(1200,140200551833744),(1201,32039854976030798694727684),(1202,12819243169),(1203,30240126828564),(1204,864796144299327633),(1205,2072805),(1206,106115691372688),(1207,3691421716),(1208,1135028615890337820),(1209,8191327264458147430550),(1210,3959857188),(1211,9408740302525538148403),(1212,1108014165824995506),(1213,6510092317),(1214,129757741351057),(1215,15369412786),(1216,6510092313),(1217,3959857172),(1218,127554490146961),(1219,127556302192804),(1220,3984965149813551734804),(1221,106115624181920),(1222,1787965339506991108),(1223,55528894382125),(1224,9076622340864584482952),(1225,1765480330611736622),(1226,128106527227976),(1227,75318694191126),(1228,106115624067225),(1229,70125667436400930001584260),(1230,120409074065540),(1231,120960776315027),(1232,9076798002144061595846),(1233,38387933104198906747781140),(1234,139104060350621),(1235,9076798002144061595798),(1236,35737349365785),(1237,106115154419872),(1238,436900847075991581),(1239,436900846606229533),(1240,1482899),(1241,12953510048),(1242,486445941139087405),(1243,16980287645),(1244,32039854976030799500132368),(1245,2023605),(1246,9408947467559648272406),(1247,8560320674032709083269),(1248,130857454665921),(1249,11073445941),(1250,130857723297985),(1251,837758600931737658),(1252,959364587500781715),(1253,1107983375740846212),(1254,56631627382820),(1255,139102852137014),(1256,436895897662758932),(1257,1144036915261628574),(1258,125908309147692),(1259,11878793260),(1260,869294245496012936),(1261,999920078052008032),(1262,1031443076219314340),(1263,124809067012292),(1264,574473094970082794893888233608),(1265,120960977666261),(1266,2072749),(1267,12148048035),(1268,1450142),(1269,12148162723),(1270,70126110063690805182267524),(1271,108314177724548),(1272,314456719431473757373736460309),(1273,9076622340864248823952),(1274,12953510045),(1275,104465886896278),(1276,104466155479194),(1277,7932969247040450445456),(1278,12282405028),(1279,3691421734),(1280,572010485164548127),(1281,468429891147571245),(1282,17114341536),(1283,140203706032311),(1284,8559901795280186941477),(1285,135252212474006),(1286,8560081979953923776648),(1287,1031448573777617060),(1288,8412580045369423429668),(1289,12953452703),(1290,140202162446480),(1291,972895728690266265),(1292,3984965149814423920645),(1293,106114550341785),(1294,1148518522240098454),(1295,1004356048922353693),(1296,139103791874221),(1297,16980475997),(1298,2109620691987591973784272165289988),(1299,139103590695076),(1300,138550679347220),(1301,14647169694375189192722),(1302,1044961019913592968),(1303,74357387487973486938742937),(1304,15369347208),(1305,127555094233224),(1306,14295916725),(1307,1107991623756079254),(1308,110513200857246),(1309,207993875831552098353417461764),(1310,1135007167360180249),(1311,110512596877470),(1312,124809335472341),(1313,2285845),(1314,140200283398294),(1315,108312969625746),(1316,3800475185030400983044),(1317,69827176439895),(1318,9298113829601494147092),(1319,414377897445457925),(1320,8412670159699074383969),(1321,120960776331477),(1322,65289927305007551975219255),(1323,47832447229977),(1324,30225580658763285592686596),(1325,29139474128901),(1326,1148528418180448422),(1327,10133889077),(1328,102816619552941),(1329,95668317429913),(1330,7859155249146438557843),(1331,999917329072070758),(1332,968378385771675798),(1333,1044940128723001480),(1334,127556302176392),(1335,140202632290487),(1336,129208187396277),(1337,7859218299540953260168),(1338,131407210209416),(1339,8523595827),(1340,69822948196394),(1341,869299193566781591),(1342,468414498119122961),(1343,51682885672982),(1344,3837359656632313913361),(1345,499958389490360388),(1346,14228562004),(1347,1044961019913699491),(1348,32439150084116),(1349,77078097870493995576549554),(1350,1108014716319080626),(1351,1724168240718031729039991730528277),(1352,1482796),(1353,486445941273698340),(1354,77075884013484629795512473),(1355,824254399589310608),(1356,8560248627436069265541),(1357,1062978720045375689),(1358,129208187396292),(1359,6752292043634789974149),(1360,1318977),(1361,74357018553099709329178777),(1362,1108011416508842086),(1364,8560248632933829091430),(1365,1044961022799683717),(1366,125909316288644),(1367,139102919499972),(1368,8449599696438547857613),(1369,1044961022799298693),(1370,118761685950660),(1371,46732801245209),(1372,1031441426146336871),(1373,1058448728246173840),(1374,968374537145335961),(1375,3911101602428839280644),(1376,6678464537692285845532),(1377,1031448572972007557),(1378,128655344099495),(1379,30240126771225),(1380,129757943038145),(1381,10805059632),(1382,382835108740366361),(1383,968378386040152217),(1384,46733204037661),(1385,4706034071859358215387355275894882),(1386,9408803348528047005798),(1387,454914145604149268),(1388,454911396825079828),(1389,1004356049392238624),(1390,3837377677627759034388),(1391,3726679198787327729689),(1392,3726679198787327926301),(1393,7969961829224420925593),(1394,486445941273698372),(1395,50583374045252),(1396,4362313753),(1397,118209782268051),(1398,50583374045204),(1399,53330676416541),(1400,3959873574),(1401,463926291520135173),(1402,12148162597),(1403,968391031363395737),(1404,122608030015634),(1405,463922444504834121),(1406,55529297059885),(1407,837764648983994501),(1408,47832447205401),(1409,1108003718585311379),(1410,414377898519330836),(1411,486445391383535689),(1412,163424709612943488351884935172),(1413,3691421732),(1414,67626139820052),(1415,1139527265568399444),(1416,35737148039185),(1417,1044961021591658672),(1418,74357571964423071751127220),(1419,138552692711449),(1420,783712657094131848),(1421,140200685994137),(1422,118760209064081),(1423,120960709206217),(1424,29140413816857),(1425,4362461229),(1426,30240126844950),(1427,16980344941),(1428,9076816006643677257830),(1429,50583239565341),(1430,995381289220677764),(1431,12953567405),(1432,8412688192243150037129),(1433,16980345037),(1434,106115020120166),(1435,83018967040070),(1436,1044945626281066649),(1437,869297544701984870),(1438,1751936541212688388),(1439,4649079464410648657936),(1440,53332421566534),(1441,1107989974220185766),(1442,1044945626281066641),(1443,13490241681),(1444,14499555219834226884629),(1445,842269898952695948),(1446,584378427566128469632441680012),(1447,131403183644834),(1448,609131789255712062669834346549),(1449,463924643527991334),(1450,110512731095193),(1451,12953567392),(1452,1148520721598849171),(1453,999917878961922103),(1454,1062977070240997552),(1455,1062975421309067460),(1456,47834460635158),(1457,15369412755),(1458,139103590695093),(1459,129208187396260),(1460,15772459172),(1461,46732801359901),(1462,414379000178581533),(1463,8412399873894994190360),(1464,7674638256168789745804),(1465,463918596079820822),(1466,12953321617),(1467,140203772854416),(1468,7896071205259382882324),(1469,864785696656367660),(1470,3800421132487614685207),(1471,5756068744873541779484),(1472,8560284664479895593158),(1473,9076793500193768792262),(1474,2072811),(1475,56523702313132271911280787),(1476,1107989974220161199),(1477,824246703007883400),(1478,972895729294246041),(1479,7822122132361160572956),(1480,11207630898),(1481,9076798002144061104275),(1482,8560262142083443769353),(1483,46732935602205),(1484,869299743725199456),(1485,1031434278112747622),(1486,1044931882184147077),(1487,8412616112100734443564),(1488,995415926924337330),(1489,792728653180010605),(1490,972865490710356018),(1491,163424105150033683786210869252),(1492,15053020599040051159106),(1493,32040260867454665727688722),(1494,38387933014116467497746448),(1495,52230493741087),(1496,3542067620869038112792),(1497,1783461189653897241),(1498,31132275073019899883421700),(1499,314468810017979606455774724112),(1500,3542139695506580029456),(1501,135802438246570),(1502,954862085572403252),(1503,1148548212879507643),(1504,1044961020786090148),(1505,414377898519330841),(1506,7969961814379738636420),(1507,7969961801734012739720),(1508,140203504656567),(1509,118760745992345),(1510,9335083946572611035283),(1511,8191327264457341984921),(1512,1017928976789053542),(1513,125905893884040),(1514,1148553159742546110),(1515,121501739556884),(1516,104466155413667),(1517,125906229526664),(1518,3394466639534704762899),(1519,14227767348),(1520,8449410519962276364451),(1522,1148553160883159135),(1523,12282404997),(1524,46733204037657),(1525,1148548761762906295),(1526,8117526748223543328905),(1527,12148056108),(1529,824253850504642696),(1530,495453140528439334),(1533,3959873558),(1534,102816619552918),(1535,59380540940324),(1536,842273747243393177),(1537,53332018634781),(1539,252568180981081323446043262992),(1540,1135037413527871660),(1541,70126147164364328548991108),(1543,2251600032976984778332598683672619),(1546,1058450378587521187),(1547,1053962173263740972),(1548,274842637694676699215653126148),(1549,74357129233564152390705207),(1550,1135006623913361540),(1551,1044935730676400291),(1553,46732801359897),(1554,58827831918634),(1555,3579060210200169652249),(1556,1053962173263904832),(1557,1053962173263806516),(1558,50583239565331),(1559,1139541013557887076),(1560,139104127500332),(1561,3800295016303744548899),(1563,16980345005),(1564,990912328639176863),(1565,3837377677628094578708),(1568,314468810091802614296880889902),(1570,1139536064278995076),(1572,69825498636347),(1574,1053962173263822902),(1575,9335106465120168116248),(1576,9335119980317432512564),(1577,436896998315237401),(1580,53332421550100),(1583,486444289992597540),(1585,69825498406943),(1586,100063745957947),(1587,235228555994759614008261795844),(1588,702645111263600664),(1589,212945636025510547506212257796),(1590,52232909922324),(1592,139103590645933),(1593,4362330137),(1594,1071984268153323665),(1596,59380608049219),(1597,46734747738132),(1600,382836208453320729),(1601,1499317),(1602,10847257528572945293358),(1604,436889297707253777),(1605,1139541008322428956),(1606,15906676780),(1607,1139541009933041716),(1609,1139541012483932224),(1610,16980418780),(1611,138554170360012),(1612,46733808017427),(1613,8523726907),(1614,71335072983983906331328644),(1616,6174711875),(1617,99517815881782),(1620,6862963500321325023257),(1621,140204243247326),(1622,3837386685926659637270),(1623,32439284260889),(1624,486447590608248900),(1625,549493036313698323),(1626,53332488216599),(1627,31435797993673399111884837),(1628,76774906833566600851537992),(1629,549500184615862322),(1630,3984965149814021595204),(1631,12953428128),(1633,77078097798373173780824134),(1634,1148553160681832623),(1636,1769950941131726852),(1637,980480551153514194351503556624),(1639,1058448727910678691),(1641,1107986125795147926),(1644,62870636594534725597626501),(1645,102266795630628),(1646,7969952822025300385939),(1647,104466155282579),(1649,6510092319),(1651,959382182841319577),(1652,1876149),(1653,125907034874022),(1654,120960776315059),(1658,6644228134),(1660,572010485164728400),(1661,16980336853),(1662,4058752127208774099017),(1663,46732935602201),(1665,51682885394454),(1666,572010484828921881),(1667,972894631594893445),(1670,4058752127208035762198),(1672,990910679707459780),(1673,1062975419631042693),(1674,51682885673030),(1676,127556570628229),(1677,38387453524891685003911241),(1678,140200014782623),(1679,486445941139087396),(1681,77078097266947867659722822),(1682,262472608284899501994368417808),(1685,135804183290052),(1686,3556974611),(1687,130307497607301),(1688,47833453879321),(1689,99517815881786),(1690,1787965339506868253),(1691,14462814860124271362078),(1692,1053962173263970376),(1693,990887036516016261),(1694,29140413898787),(1695,121509256028245),(1697,1148518520830763155),(1698,130855843995824),(1700,9408663733091710558361),(1702,106114684526745),(1704,954846687443263509),(1706,1107991623756079270),(1709,120960709206169),(1710,468430992672432175),(1712,91882088771732427979923472),(1713,1067461420562292772),(1714,887266307975061540),(1715,468429891147571236),(1716,3557007379),(1717,12282404908),(1720,454910296507981844),(1721,127554490237073),(1722,140203706212542),(1724,21103644626024374687107802692175020078),(1725,1026937276964839561),(1726,1581246),(1729,118757927362696),(1730,7969817686545936883848),(1732,119988322805685196995837956),(1733,1044961019443748997),(1734,140202968072382),(1736,3984960646212581957675),(1737,7084364974254185283648),(1738,1769950941131489284),(1739,3136212235147154759699),(1742,486445391383437348),(1744,1067478470241067140),(1745,1482915),(1747,5704687635),(1749,125907571703941),(1750,9335083946572611223604),(1752,1031438677367636101),(1753,1044961021926809733),(1754,127554959843461),(1755,127555161342085),(1756,140200014921903),(1759,1108009767241474229),(1761,720662262378012805),(1763,864790645331607616),(1764,1107986125593821343),(1765,125357748953229),(1766,572010484829167638),(1767,3837359656632179630088),(1768,15906676954),(1769,74356686381083295356854340),(1770,436899746289295377),(1771,999917328065290387),(1772,36876296268389996135145517),(1774,140203706245335),(1775,135252481073327),(1778,8560190076241860485272),(1779,8191322751510859112615),(1780,995351048690933780),(1781,16980467941),(1783,1112518865903722669),(1784,1144042962843959422),(1785,3837377684774920298501),(1787,16980467885),(1788,8043699253277296402579),(1789,12148162693),(1790,463926292661215268),(1791,76774906955189633609343102),(1792,1112518866104737967),(1793,32439150026777),(1795,1139531114798645405),(1796,139104060399829),(1797,1031449123533430937),(1798,8707908163813036957892),(1799,1062977070777917636),(1800,8191345281055680061597),(1801,1135036311263821868),(1804,8412706208291128672397),(1806,12214255644),(1807,16980336797),(1808,1482885),(1809,986392784549593245),(1810,1139536614504374429),(1812,1058471821681655972),(1813,1581216),(1817,959382182840967301),(1818,990909029164687524),(1820,55528894341140),(1821,486444290798067732),(1822,1148547663123841200),(1824,130857454641328),(1825,1031445275242553477),(1827,869297544165146778),(1829,9335083946572611239990),(1830,414377900465627161),(1832,9335106465120168362038),(1833,1532085),(1835,2072781),(1836,1139531666634940579),(1837,391859901523484697),(1838,783712657094131845),(1839,1107988324952621200),(1840,1031445275377049801),(1841,463922444504809545),(1842,486445391383273517),(1843,7084410011900531949695),(1845,15089733919009159716885),(1846,76772766979742050647261249),(1847,1026932878649893029),(1848,16979828820),(1853,128657693253660),(1854,1135035763789561884),(1856,1107991623756079127),(1857,15053110669932885622814),(1858,127557375934609),(1860,9335106465120168443968),(1862,76473192162263870943240276),(1864,9372085521654668328988),(1869,69822679605275),(1870,69822679621663),(1877,1053968221517553861),(1879,1053962173935091798),(1882,1108009767576944787),(1884,70730720768154582065520804),(1885,855784545118765200),(1888,163424406938748711977296740356),(1895,118757524684933),(1896,972888033719361672),(1899,905319193217540233),(1900,69822679752751),(1901,896319142197739652),(1902,47832715681817),(1903,1071986469257224337),(1905,139094731243552),(1906,9335119974269716103252),(1908,1053967671761666148),(1910,8191327264457341788313),(1912,1053962173263577112),(1913,968378385771700377),(1914,8412688192243150422153),(1920,1139539363417530501),(1922,114905475416096),(1923,436896998315434013),(1924,79792941346134117385961476),(1925,10256772556582583205911),(1930,86321931665553),(1931,9335106469518751998149),(1932,71335183677961896250147016),(1933,139101643276332),(1937,1139523416405287045),(1941,117656267792451),(1950,1026922973514604573),(1951,19949268479188367631859716),(1952,7084387463660657369152),(1955,3837386685926861209608),(1956,9335119983066211582004),(1957,972878135094829192),(1961,7379400247656378327068),(1962,12215296054),(1963,76776124651994073097543806),(1964,842260552030036108),(1970,16980418653),(1971,8523595835),(1973,84122706968641),(1974,842269349196890252),(1976,4686026994657910317094),(1977,572013784035156041),(1981,954848889419759681),(1982,5645379301272529387612),(1987,572013783833829449),(1993,1135017064173068359),(1994,963856088674517057),(1995,69825297309718),(1998,842273746572271766),(2001,47833453600787),(2005,32946327961800136819097604),(2006,269896318663066731269622743044),(2007,972895729294393497),(2010,8449581680390435315910),(2017,7379535368840010195016)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2480437 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a9e2b785631be1 0x2f8e2008e61153a 0x251626585631289 0x22925f8cb671d71) (w 0x12c4452c1ff03d6 0x2fe62a485b097ef 0x221a602c1fb13e5 0x15d430c4c0d8aca)) (q (w 0x5ac1094c118aca 0x1a863e486a08427 0x1b2a3ecc3210fb1 0x16a438f8c1393d2) (w 0x16602c827e9843 0x1f6c4b08331129d 0x3524142804f00aa 0x1694392494f8dde))) (q (q (w 0x195448b4c358dda 0x30f616f8092922f 0x30fe345867b110d 0x310e0fb85670bb5) (w 0x1b12623c4b70221 0x24c44386a90cf2 0x1132625c4ad096e 0x19543624c558962)) (q (w 0x395c33c8c0c98af 0x3b92606c7050e0e 0x1c1c4914c5b8d0e 0x24d44c085a298bb) (w 0x7ac0ff809298c3 0x31de4a686c898df 0x2b461ec1ad1879 0x1d8263ec2c5057a)))) (q (q (q (w 0x7ac49c4c7f8112 0x258a643c3cd079e 0xf520acc15702b2 0xe8c4ab893903fe) (w 0x327e6ba85ae9923 0xf341e7882d1271 0xc2c58d482d864e 0x42608484f69637)) (q (w 0x329611783f30c09 0x2e664d98b99190d 0x26b62c489ad0b49 0x248a653c0951769) (w 0x25b41e64c0d981a 0x185e18686169983 0x221a663c25104f9 0x312a666c5650aea))) (q (q (w 0x18ac2d18c2113d2 0x18be1a3862f126a 0x30860f1839707a1 0xe22625c5a31269) (w 0x11f43614cd1927e 0x7d40494cd58c1a 0x2154180894e99af 0x247c39782250ca2)) (q (w 0x88c46a83b70e96 0xedc1648378876f 0xc5446a848d111e 0x36c6a88975004a) (w 0xede54288731306 0x2494670c6fb06f9 0xf04051817f076e 0xa1c18a8983077e))))) (q (q (q (q (w 0xa1e4548a8510e6 0x127421a81350781 0x21542ee877507d2 0xcfc47a88d51266) (w 0x4d65428873062a 0x68c45f8bb10189 0x123444743b7862a 0xedc492894f1763)) (q (w 0x25d411181351026 0x235447a863f067e 0x19445428873062a 0x45458c413592be) (w 0x362c14187db04c6 0x204c02d8bb1145a 0x1944542887311aa 0x4d609a883512be))) (q (q (w 0x2a1443988d51265 0x253e45f8924876f 0x4d609a83b713a9 0x215441a8b0f1245) (w 0x22a409a891f15fa 0x4d61438a8510e6 0x1b22143c63f19f9 0x12c478c43b793d2)) (q (w 0x316c0418493039e 0x159466683471c06 0x249462e85b50aea 0x20e54288730c5e) (w 0x99c372883d04d5 0x20c491426b90de 0x21cc46a848c8107 0x30fc63f45b5950a)))) (q (q (q (w 0x204c630893310aa 0x23542da888f04d6 0x20c4a78a8510e6 0x20e542887311aa) (w 0x18be35681150fc9 0x8345d980250e65 0x25d44c18d2d0592 0xc541bd83bf0782)) (q (w 0x22a409a8082841b 0x4d640b87028107 0xd12356c96b1285 0x24a014c029004e) (w 0x1f9608a8f15023e 0x258a41ec22316a9 0x3bc26a8933844e 0x136426f84bf0982))) (q (q (w 0x27561698b3e929f 0xacc1138159030d 0xd1c1338632830f 0x2c663ce8608961f) (w 0x1cec2aa855d0f45 0x179c01280dd09b2 0x26243048cb10daa 0x155632083ef0c02)) (q (w 0x157633a86731265 0x24a499c2651465 0x12c422749898bbe 0x2a0c59f4a338caa) (w 0x188453e81a505a6 0xfbc57d8b610606 0x2ffa5d8c4190bc6 0x1ab449e4bb38f3a)))))) (q (q (q (q (q (w 0x30fe2b988408d5b 0x1bd44b68b8913f5 0x1f446e489e893f7 0x249e1908267124e) (w 0x3cfa5c4c0550eb5 0xa1c31282d3003e 0xcf436b8317068a 0x1bd431f892f0832)) (q (w 0x21fc47683510642 0x15b47ab401f8b6e 0x3c6262ecb850e0e 0x25043824c618ca2) (w 0x17fc0b680929283 0xcac75a4c7f866a 0x103e256840e99cb 0xf3259dc2671675))) (q (q (w 0x1e4c3504cef9272 0x1b4437b84f3083a 0x10762c78a4b0e2e 0x25e04b809b0b85) (w 0x27421a847508b1 0x105c0978639083a 0x12842de82510d2e 0xb4c36884f30c3e)) (q (w 0x25240858a7706aa 0x13bc79587170dee 0x26e2c78a4b0df2 0x10d4023800304b5) (w 0x2eb439f877b08ea 0x26c3a48081180e 0x4bc25086390b7a 0x94416984170c3e)))) (q (q (q (w 0x1bdc34b835509e6 0x29dc08586d10df2 0x3cac4a48a4b0e2e 0xe682858f09de) (w 0x26e02d851f02a1 0x10764078d4d105d 0x11d6401828910cd 0x1c143838679189d)) (q (w 0x13ce2b085c08943 0x1192350c2471585 0x394c459471784c2 0x1e4e1b3834e8e93) (w 0xbec1a3826504f9 0x292e25886c29293 0x38aa0b8c1710719 0x14845e5438d83fa))) (q (q (w 0x26c46d1844094ef 0x146c40b899e8883 0x2b0e40b84ec933f 0x176c2d9816b0325) (w 0x2d5c610893f096e 0x2eb62b981f70616 0x174e28084b10ba5 0x2f2e266840307c9)) (q (w 0xeac1d681ed170d 0x1ce25c3ccdf12b6 0x1c0a603c2ed05d6 0xb9c13c4c219ac6) (w 0x1c84392896112b6 0x33ce0fd809299e3 0xefa67bc4d300a1 0x8943998cfd980e))))) (q (q (q (q (w 0x34164ba8ce31a03 0xf9227dc4ff09f5 0xf431744ff899a 0x24ae02d8af71256) (w 0x7ec57bc1e90125 0x11dc239842e9a13 0x342e37d820c88e7 0x662303c22d0c0d)) (q (w 0x1b5427b4d0f83ee 0x16ba36ac41916a6 0x10646564d178a82 0x16c290814e9a43) (w 0x34a636786229a4f 0x146a6a0c65110f1 0x27546864d479892 0x2d9c15149d5995a))) (q (q (w 0xc0408c836b074e 0x2f8454382d513d2 0xa8e197825f0476 0x37240d986df01a5) (w 0x45419889e904ea 0xb5602888f484eb 0x9f45f0c2630125 0x9d602a82750366)) (q (w 0x3aec36e816f17e1 0x1544e4827506de 0x22ec16a81150662 0xcc424089010736) (w 0x15402782a30f66 0x9d618a8ce082df 0x6cc04983a51146 0xdac16a89c902a6)))) (q (q (q (w 0x1204480816f04e2 0x2d8c198811510da 0x22ec02780550f66 0x177a0b7c2a30736) (w 0x25d404988a316b2 0xa14141822304c6 0x27240a381a913d2 0x454198863902de)) (q (w 0x18ec47d8b6310da 0x270c14242718c7e 0x2d6450e88a313d2 0x21b413882d51202) (w 0x22ec5b18331022a 0x23ec31c816f0736 0x51a138c63f0c76 0xba44f481191596))) (q (q (w 0x5bc13887b31b16 0x18ec45d88fb0546 0x9c61cd86390c7e 0x2bbc08c8e5d105d) (w 0x362c17489e905f2 0xe6c45d82a30f66 0xfe467b890085ab 0xc5c0638477148a)) (q (w 0xcf45ff88a30052 0x8b471c8afd1406 0x2b2e0278b9c9387 0x1ecc12f823704f9) (w 0x257c4e1884f1596 0x9c416a88fb0232 0x73a5cec39b1176 0x240436f8143014a))))))) (q (q (q (q (q (q (w 0x228c2408ddf17fa 0x88c3d98975065e 0x98c13e82831b6e 0xb545ce89e90126) (w 0xb561cd88bb025a 0x146c47f83e91585 0x120448081cf139a 0x5bc3d988fb065e)) (q (w 0x9f41418db70446 0x4b44f4809304c6 0x2b0e16a839b1176 0x73c19784811201) (w 0x13c0b7851b0f66 0x4640f481470296 0x22ec09682d51586 0x19c417742d58736))) (q (q (w 0x91c47d85e317fe 0xa0c11187b304a2 0x1541868285042e 0xa0216ac27105aa) (w 0x1eca177c25f0472 0x1eca177c2ef17ce 0xc94177804f13d6 0x27f216ac2d510da)) (q (w 0x25dc19e42ef92a2 0xcf24a8c6ef06da 0x9c23b83f90632 0x38e45ff89cd09a6) (w 0x213c4a88901039e 0x4b4104832f046e 0x11de111839b1176 0x4d419e858f1a05)))) (q (q (q (w 0x23fc07d867111ee 0x73c4e18bff1126 0x213c1118271025a 0x27ae1cd88bb047e) (w 0x24044a883110679 0x9cc23b87b313d6 0xb5432889950446 0x23ca23bc2ef10da)) (q (w 0x280a4a8ca7f0b12 0x8b468f867507f2 0xdbc47b80fb12a2 0xc5c18c89771222) (w 0x74138898f0622 0x2b4445143f98dde 0x254672e8a45105e 0x25de449811d11ea))) (q (q (w 0x3ec1b18be514fd 0x254613186ef12a2 0x151c2d7813511fd 0x19c415f85fb17d6) (w 0x1a401b83e90c02 0x4641b083630126 0x1a5c42786ef0bc6 0x1a5c4a888f51ed6)) (q (w 0x23dc12885e30c46 0x9ec131827112ee 0x13c1fc884f0602 0x3eb21fcc39b1176) (w 0x263c5018bff018e 0x23fa063c22d1c72 0x134c06385479e36 0x741fc8901039e))))) (q (q (q (q (w 0x26543288271025a 0x22ec177886d05aa 0x31a1fcc4770736 0x38e44e684d3004e) (w 0x1202063c22d039e 0x25461978d49061a 0x254448080c70a8d 0x21b423b83f90f66)) (q (w 0xb544ca865105de 0xe6c45d8271025a 0xb561978480818f 0x20ba177c2f306c9) (w 0x22ea179c0f11a86 0x31c08a839b1ed6 0x23ec4ca816e86cb 0xd9408a82711386))) (q (q (w 0xfe61cd88bb018e 0x51428d88db1f85 0x73c44987ef11ee 0x24041fc886d16c6) (w 0x4b41b280550902 0x31c198839b1176 0xbcc4c188a2828b 0x5bc51842f396b2)) (q (w 0x24040e785fd132a 0x22ec09688f505e6 0x2ff4049416f8736 0x236c2ef816d82da) (w 0x54c38682751146 0x54e19881151392 0x240424080551ed5 0x454198816f02a6)))) (q (q (q (w 0xe6c45d849710da 0x5160638145109e 0x1540a9c1151ed5 0xbce2ef814682df) (w 0x5bc2408afd0d59 0x1b7c1b743658662 0x5b404980d3074e 0xd9445a816d97fa)) (q (w 0xcc40b78481022a 0x5b6198816c86cb 0x2d4c18185eb0e55 0x6cc16383b487f3) (w 0x944105836b1e7e 0x224c4e4892f07f2 0xd4407880ed124a 0x45419880c10736))) (q (q (w 0x98c3f2447791da 0x125e1988abd09a2 0x82c3958bb101ed 0x125c497854787f2) (w 0x25d423b80251082 0xd940b688b51306 0x4540b7848111da 0x9c409680c10662)) (q (w 0x942a3416f828a 0x23b44c189751f46 0x127447343658832 0x298c049894d085e) (w 0xdc1778f5907d2 0x1f0c027823f00e2 0x21841b288b51802 0xd9620c8841025a)))))) (q (q (q (q (q (w 0x13dc36c898f0d59 0x125e78a847781f6 0x249223bc477028d 0x3ec0a18b6109d2) (w 0x1ab61d380928a8f 0x1b7c2a389f717fa 0x1f0c1f4825f1cbe 0x11dc020804f0862)) (q (w 0x11de45a8aa1092e 0x43224bc2d31e7d 0x1d7457d8b61034a 0x94112872f01ee) (w 0x11dc4c189751f46 0x4b41a8841906ca 0x39b207bc84111da 0x24bc08e86f51416))) (q (q (w 0x30140a540f781ee 0x300c19f85170622 0x47437a892501e2 0x1b6469e43659126) (w 0x343427b82d31e7e 0x3ec0a34477995a 0x740278aa108ee 0x35a420c88ed06a2)) (q (w 0xa476084768a8f 0xba413d80410862 0xf041df82230382 0x4b41a88a0b003e) (w 0x8246b4841911da 0x3b419f401f84be 0x3ec27b84770db2 0x35a42a387c3003e)))) (q (q (q (w 0x3dc1b2892f0832 0x33ca00fc35111da 0x13c13d815104c6 0x3de4f489510fa6) (w 0x13c02a82d50fa5 0x3de28d80f68383 0x944311869710b1 0x1b5c18a88ab0a6a)) (q (w 0x25ec07b42d58622 0x151e522811906cb 0xcf4111808506c9 0xd9619f80f11236) (w 0xd840498d1d028d 0xba442b827b05de 0x70446c8aef1a0a 0x151c45580db01da))) (q (q (w 0x3c448d833d0446 0x5bc1b28481067e 0x360c07b43658e1a 0x88c1b281c10a36) (w 0xcfc078891b067a 0x9c416a870d02de 0xb5628b849081ef 0x291416a8c030105)) (q (w 0xe407b8893023a 0xb56028891a81ef 0xd961e081bd0295 0x1b7c110823b1661) (w 0xcbc6ef82990dba 0x5fc4c1422184be 0x24a0bfc3c104ea 0x544110827580aa))))) (q (q (q (q (w 0x22ac16a83c1037a 0x291c695422182fe 0xba41318ddf04f6 0x6f42ef83c70126) (w 0x8843e9804f02a2 0x22ac16a83650232 0x5b2110c92f02fe 0x45446d814d0166)) (q (w 0x5fc45582d50442 0x3e743e94221925e 0x299478a8e5d0126 0xe6c4618f9517fa) (w 0x52c02a8af686cb 0x2ff41b2851b029a 0xe6c11088c286cb 0x8844bd851a8443))) (q (q (w 0xe6c461892f05aa 0x12463288d8a8443 0x8861108c8310e9 0x17f40e789b71259) (w 0xe6c461892f025a 0x16522a3c221106e 0x1bec45f87151116 0x19446d94595862a)) (q (w 0x24c3288d7290b3 0x97c11d85f304ba 0xd9408c88590fa6 0xb542ca88ab14ca) (w 0x320c43a85471252 0x4b44978221106e 0x8861cd88c311b2 0x2f66d580bd1b61)))) (q (q (q (w 0x91c027830d17a5 0xb5c1b08e5c85ab 0x19443728d8b1566 0xe6c46180f7106e) (w 0x2f9c43a84230fce 0xb5616a82210902 0x2d8c1b0c16f10e9 0xe6c46182d50fa6)) (q (w 0x108c3f382210e1a 0x8ec0e0899085ab 0xb5400a832f04be 0x21d216ac2210dde) (w 0x182c366436592ea 0x36e4042830d147e 0x10144f7843d0902 0x18bc01e8a2f0ca6))) (q (q (w 0x10f611086ef00b6 0x1b9419886a10fa5 0xf421e88d70902 0x16c329862f145a) (w 0x2a7a16ac22105aa 0x20dc142828105ae 0x148419e8c030446 0x38cc22588d71236)) (q (w 0x21bc43a87d3007a 0x1b9c1928331065e 0x16c11086e50622 0x235c01e826685af) (w 0x88416b848114ba 0x21d4188898e85af 0xb54494843d864a 0x215c1808aca8a8f)))))))) (q (q (q (q (q (q (q (w 0xcc419787d30a8e 0x12040428ad48a8f 0x37f451d48598442 0x4b407b8e39067a) (w 0x8841cd88c311b2 0x22fe16a892911ee 0xa1411186c710ea 0x154042801d13d2)) (q (w 0x154186821691cf 0x5e24bbc2210902 0x1b344e486670a96 0x51c0fd80bb0a46) (w 0x4545ac8f4b1a86 0x27a402a86ef0fa6 0x152e1108481010a 0x25dc2a5800b11cd))) (q (q (w 0x88424082d510ae 0x8f41b0454b90b2 0xbfc6da82850fa6 0x15442c854b17e6) (w 0xb5c2a38481010a 0x884386839b1186 0xd866a1822085af 0x2a7a2a3c34f10e9)) (q (w 0x1f4c41b803700ce 0xd3c43a816f01ee 0x98c12f827704e6 0x884386839b1186) (w 0x152e11688be84ef 0x195400e8be710ea 0xb5c16a8929068e 0x1b1c1b288aa90b3)))) (q (q (q (w 0xcbc4a885350446 0x22fe11086ef122a 0x245445f88590fa5 0xb5c1a3865504ee) (w 0x254213bc2210dde 0x13454f4859846e 0x1f4c41b82ef00e2 0x230c0b780f70382)) (q (w 0x136110870d0736 0x2164026895510e9 0x24543e9404d8442 0x21640268273047e) (w 0xd1c32a827710ae 0x13611086ef05ae 0x9c42f18ba30c01 0x24a4180802316aa))) (q (q (w 0x13401983e905aa 0xf8442b82210382 0x2d320b7c04d148e 0x1be22f848500de) (w 0x2c2088a730829 0x88c11e836484ef 0x15417f827700de 0x2d6448a84811156)) (q (w 0x1bbc42b816f0662 0x5be02682d50442 0x1214139826f0d99 0x120402a827708fa) (w 0x13416a82210662 0x272451c8412847b 0x9dc22e8179047a 0xd842408a1d00aa))))) (q (q (q (q (w 0x2c198811516b2 0x8f602682d50442 0x13411e8a471471 0x9be1108481010a) (w 0x151c16a854b1251 0x291c133816f04de 0x13411e83e1003a 0x5bc16a8929087a)) (q (w 0x1afc4b0872282df 0xa0413d86ef061a 0x5bc48a81c1148e 0x13602682210dde) (w 0x264411186c706c9 0x97c0e085351156 0x1bbc0268015065e 0x3c5441140158442))) (q (q (w 0x2fe45228178809b 0x34c6eb81b30a92 0x145c08e84d10fca 0x37ec3eb416f9f5e) (w 0x3ebc28c803902de 0x1fac6698a6904c6 0x474505839b064a 0x1bc20641c18dea)) (q (w 0x88c11680371092 0x227418a88c70686 0x177c0568a450922 0x2af448889f312ca) (w 0x3c428c81470dea 0x144c46081c110ce 0xe6c08e804f029a 0x886649870480df)))) (q (q (q (w 0x24c2ef85ab0736 0xe428681af1196 0x53428c81470dea 0x20a403786e7009e) (w 0x1be1cd811d1cba 0x1bc11ec3470d69 0x3264512406f823a 0x231c1f781dd0686)) (q (w 0xa0c11182470c72 0x3aec18882d904f6 0x21c046826313e6 0x144c45d88c100de) (w 0x51c0a685170a32 0x1bd408e801d009e 0x1be1cd81c110ce 0x99c28c803902dd))) (q (q (w 0x2bac5818faf04c6 0xe6c03787d70662 0x5437a811d1416 0x91c513883e80df) (w 0x7064d787cb1076 0x325c68286130f7d 0x116c3e28da7121e 0x271c1f0846708ca)) (q (w 0x70472e83d70faa 0x1f6c72e8f7a8383 0xe46f385890382 0x2b3c37a8b031416) (w 0xdac13189110dca 0x4743798ef31126 0x29420e0c06f002a 0x14645318bc50d42)))))) (q (q (q (q (q (w 0x1b94779805b11ca 0x224c1b582631222 0x70400a811d0de6 0x397407b88348383) (w 0x282c3ed8873124a 0x73c13186f51606 0x105c5718519025a 0x3bcc44985fd0c4a)) (q (w 0x178c1b5825100de 0x70408e86f30c76 0x3de00a89110dce 0x3aec5d480551ef9) (w 0x326411485ad0e76 0x1bd4581801f1be6 0x16241ed812d039e 0xfbc5418dfd1bce))) (q (q (w 0x2b8c28c814501ee 0x24443738625082e 0x1bc44985fd0c46 0x18ec2f1836b04a2) (w 0x70400a811d0de6 0x1f5472e8822803f 0x162407b89af003e 0x18ec31284171bce)) (q (w 0x1bc50581c10bc6 0x244437a8b031de6 0x1bcc1b5826304a2 0x3aea00fc015023a) (w 0x141c0a585a703f6 0x2444373801f0a2e 0x7e00a86f5023a 0x5428b811d1d9d)))) (q (q (q (w 0x1540fd814e81ef 0x6ec01c8bce8383 0x7044f980931a4e 0x2f1455e826304ce) (w 0x1bd408e851701ee 0x5207bc01f002a 0xf04037426f971a 0x1ba137c26f037a)) (q (w 0x272c139c04f1ed6 0x134437a811d1416 0x16da16ac0150dce 0x26b443f42d7935a) (w 0x1bd416a850d05ae 0x9bc2898051023a 0x15640378c03002a 0x474139406f81ee))) (q (q (w 0x3c544b04273802a 0x119403785b10f96 0x3dc50582730fb6 0x14340dd826f0a26) (w 0x5408e86f505aa 0x14443f406f803e 0x98c0b7427390e6 0x1bc00f833115d6)) (q (w 0x8f41f1401f802a 0xe41338a0b15d6 0x1bd41378519003e 0x219200ac015023a) (w 0x177c04983a51a8e 0x9cc43f8147035a 0x7e767804f002a 0x217420c85e31985))))) (q (q (q (q (w 0x291c43c84eb1a2e 0x1e0c13d8639048e 0x147c436814712ca 0x3b3c027800b09de) (w 0x2d1c291406f801a 0x1b9c76784ef00de 0x25841d883710dca 0x7e00a801f0dde)) (q (w 0x21fc037cc4910c9 0x21b211ec01502df 0x177c0a7851f1ee6 0x8f41d3809300aa) (w 0x1f84377827310fe 0x236a0a7c0151416 0x6cc04983b50bbe 0x1bbc139826f9392))) (q (q (w 0x53c3ea8331122a 0x5ba00fc01f0736 0x5400f83a5075e 0xe9c4c48146803f) (w 0x98c3ea823d009e 0x9cc137801f04be 0x7c1ae82630736 0x2abc64a8276829f)) (q (w 0xdfa0b7c45d10fa 0xb2411ec3790da6 0x5e42a2816e84df 0x29141d8835d1392) (w 0x2584026817d00aa 0xdf20b7c01f029e 0x9de5a986d70d9e 0x55c0d085eb16a5)))) (q (q (q (w 0x147c43686d504ee 0x5bc3ea801d029a 0x21a400a812d06a2 0x2914432826704a2) (w 0x53c4b0804d00aa 0x235a0b7c01f04be 0x2d4c0a284d907d2 0x12f44b084ef007a)) (q (w 0x99c128801510e6 0x1340b788730ab2 0x68600f814f12c2 0x251c07780dd1491) (w 0x74c2ac84bd09b6 0x21b46478b5e84ef 0x17841f4827707d6 0x136443e85e310f2))) (q (q (w 0x21cc25e85590342 0x53c4b0804d02de 0x7e00f8267002a 0x52c0a3805b0a45) (w 0x1f54266811e829f 0x208c0268e5d0126 0x1a640cd89b8823f 0x3aec23881d10d3e)) (q (w 0x21fc2ef858f1a36 0x544a386f310d2 0x1ca434b862682df 0x18fc00a8419035e) (w 0x91c01b419b8dde 0xc0c43c41a18816 0x66c75d80ad0342 0x147c436863f02de))))))) (q (q (q (q (q (q (w 0x9440278147029a 0x5400f86f306d6 0x154179416f83a6 0x66c0b6806e8337) (w 0xcc41b786ef10fe 0x7c4fb816f0faa 0x13bc0a7406f802a 0x18ec5fa414f802a)) (q (w 0x53429186a110f2 0x1ca43ea8697009e 0x1bbc24086e50662 0x13bc0a781af04e6) (w 0x1bcc1b5825113ee 0x7c75d806f002a 0x1a5c50f872882df 0x21e431d85e30c46))) (q (q (w 0x1f5443985231b56 0x2e4377836f0662 0x1540a7819b029a 0x9444fb806f02de) (w 0x7c37984ef06d6 0x298c0a7406f802a 0x98c0378823023e 0x7e00f89f706d6)) (q (w 0x73c43f86ef1379 0x21cc00f80fb025a 0x373443f406f802a 0x1f9a05cc8730dde) (w 0x13bc211886d16e6 0x2f45f08280823f 0x28b401e87d5048e 0x47c02d86530c5e)))) (q (q (q (w 0x45407d801509de 0x2584037411f8232 0x21cc08f81cf10fe 0x2ec2037c12d003e) (w 0x297456a80c70c7a 0x46408a84ef06be 0x7c00a811f10f2 0xd451f40c790fe)) (q (w 0x2ec4436814f91ae 0x13bc56a803d0c76 0x73c43f88790232 0x7c4398015023e) (w 0x1f540378087025a 0x3ec05c81150f42 0x31a037c01f002a 0x47c0e7806f06c6))) (q (q (w 0x1be439801f025a 0x2e637789610e51 0x275413d86590931 0x164405c809500aa) (w 0x343427c86970b12 0x27a4181841904a2 0x3ec277886d15aa 0x1c3443c801f0232)) (q (w 0x31e32a80150c72 0x11343ea825f1d09 0x47e02a851f1532 0xc0c128830d0505) (w 0x13bc01e811f10da 0x54037801f022a 0x13bc56a805510f2 0x31c00a801f0232))))) (q (q (q (q (w 0x13ac68b80b8823f 0x1f540278d1914ea 0x120413187a10dce 0x31c08f809312c2) (w 0x45400a84ef0dde 0x1be037801f0232 0x163c00f80fb1f2d 0x1be00a806f10fe)) (q (w 0x27a41518d8b0fa9 0x8ec6b984808173 0x194405c40c7865e 0x7c08a811900de) (w 0x1f546a080c6803f 0x21fc37785fd122a 0x35044f48b1280df 0x1ec05f40c78bfa))) (q (q (w 0x12dc4f48a31018e 0x1540fd804d02fa 0xcc408a8a1d0902 0x21fc037825f0faa) (w 0x146c5de404d803e 0x3152037c01f0382 0x5e2063c05b0a42 0x5b40f881e90ac6)) (q (w 0x13344e4814b09ce 0x1f541988bbd0a36 0x17f400f8d410546 0x2e2026c04d00de) (w 0x13408a81191a82 0x7a40a3404d8bfa 0x7c6a080b90232 0x134027800b0bfa)))) (q (q (q (w 0x1be3d78d36809b 0x21f205ccc7b18da 0x2dda08fc01f1072 0x258439187250b52) (w 0x73c43f86ef003e 0x5b6026812d023e 0x21b420c8b37028d 0xf405f848711ae)) (q (w 0x13bc56a89e9096e 0x21fc00a8873097a 0x134096811f039e 0x5b40fd8055010a) (w 0x3e8c23b401f803e 0x1f6c07d8983003a 0x397c197836b1152 0x2494377848112c2))) (q (q (w 0x13600a835111aa 0x1b941b586b3152d 0x54277848112c2 0x13205fc2670642) (w 0x50c20c84e916c2 0xdac138814501f6 0x2fc48a86e713de 0x1c34377848112c2)) (q (w 0x154027805b002a 0x47e25885d6809b 0x13b40a1c3e91399 0x75a0b6c51b102e) (w 0x15942ed416f8846 0x19f400b41798b46 0xc045aa419b8d1a 0xb625a802c8343)))))) (q (q (q (q (q (w 0x3022063c655018d 0xb44f641c1955e 0x19544f48a3f0126 0x25b449c8b44805b) (w 0x6c42a641d1873a 0x34606888de8363 0x114a0ebc32d1aaa 0x31bc1e941e9896a)) (q (w 0x9de329828484e7 0x210a164c1bb1a2d 0x1be438a42d59906 0xbce2f98a0e85af) (w 0x175205ac31f0169 0xa9438242ff8962 0x2f2c27642a58e0e 0x2e9c3c3826e8687))) (q (q (w 0x1bfc1e083bf03aa 0x35c0738ae9041a 0x35e6398315067e 0x8a0eaca5907f1) (w 0x2fe31d80bf061a 0x752106c2a510bd 0xcf44c18da701e6 0x212c42784230fce)) (q (w 0x13bc16a8847062a 0x83442a8b7b002a 0x2f454f426f90b6 0x350c14087bf04c6) (w 0x300c4ba88210446 0x28b401e8a2f0a42 0x9bc02d86530c5e 0x2184377884710b6)))) (q (q (q (w 0x13bc42482d500a2 0x83442a8b7b002a 0x9be23c8600817b 0x1bf43d183f50ed1) (w 0x178c39d86db0dfe 0x88c11488971b4e 0x212c02d80bf067a 0xb5418a84bd0f2a)) (q (w 0x206a05fcb7b002a 0x213c21186411762 0x5427780bd017e 0x21540288b7b10c2) (w 0x2f64248847041a 0x99c72f80550ae1 0x2fe05e88490642 0x10641438fa3092d))) (q (q (w 0x8a405f85e30606 0xcfc19e80250446 0xb5400a83511096 0xc0c24b8286817f) (w 0x397c6e48b8886bb 0x37cc1ae832104ce 0x2fc36b83170632 0x2f419683511096)) (q (w 0x2fe16a80150c82 0x12046dc80850059 0x2f419682d50672 0x2fc427805b0bfa) (w 0xb600a84ef007a 0x97c3df86551531 0x29cc00a84ef007a 0x88c6b2435d80b6))))) (q (q (q (q (w 0x3eaa140c2810896 0x347c18b83190052 0xa02014c33d1ace 0x73c28f835d0caa) (w 0x18ec01e802d10c2 0x13bc096884905aa 0x213c02d85fd002a 0x261472f402d817e)) (q (w 0xb41908267063e 0xb605e80bf109e 0x245472f86491ae5 0x2fe190801304ce) (w 0x35cc51682470f7d 0xa0648a8e5f00aa 0xd765fe86ad06d5 0x24c3df823b04b9))) (q (q (w 0x26141ae8119022a 0x2f414086dd1566 0x216c328802d10b6 0x194442d4281805a) (w 0x2aac3df435d805a 0x14442a435f91b6 0x2d4c2f0835f06c3 0x2fc00a8f731a12)) (q (w 0x94405e802d10b6 0xd74140826304be 0x24ac1b040bf9092 0x216c42480bf109e) (w 0xc346c540bf805a 0x21845ac84810f7e 0xa0412f835d017e 0x2f4196802d10b6)))) (q (q (q (w 0x3cfc18b8d3c805b 0x2ba441040bd9a5a 0x2a3475540bf9ce2 0x194436f84cb1c1e) (w 0x2dec05f885e8503 0xb6424802d1002 0x188431282d304b1 0xd7616683be817f)) (q (w 0x1a8a1afc50f1a21 0x2fd4133435d86ba 0x31bc2ed436184a2 0x32a440043638f12) (w 0xb41cd82f713ea 0x99c18f81d0805b 0xb601682d483a3 0x54216aca7b0799))) (q (q (w 0xf5202bc52100ae 0x1484088436583fa 0x36412443718962 0xde62c48e628493) (w 0xdfe01f80130c21 0xe962f983330dd1 0xd321d3c3e909d5 0xed627588ef1cde)) (q (w 0x210a1fcca5f028d 0x50c274440d9ca6 0x10462bc87068287 0x1e02209c09f039d) (w 0x3bc26a837b0416 0x137c16586d10982 0x2e7c320835509b2 0x211418d884b10b6))))))))) (q (q (q (q (q (q (q (q (w 0x20846f5884f005a 0x1b22077c8550cae 0x3bc61886a70962 0x305c42a805110c2) (w 0x15942ba88170af2 0xefc17487070a9e 0x3d4105897481df 0x136c01380c30e66)) (q (w 0x1d643af8f0b09b2 0x27c0538cb50e72 0x30e5488842814f 0x82c4878da70e55) (w 0x212c2fe80c3067a 0x10f601688450636 0xf0451580a30e71 0xc6c6d3833d19c6))) (q (q (w 0xb2c21e885b0186 0xc6c425885506aa 0xb442280ef077e 0x3bc4bd8821136e) (w 0x3be02d82768187 0x69a061c0c310bd 0x4060808e9b0b26 0x211a0d3c2a510a9)) (q (w 0x30c2061c0c3081a 0x69c60188211c3e 0x208213bc7050186 0x211413b8411172e) (w 0x30e06181a7005a 0x259a0d3ccb506ad 0x30b43978b49149e 0xb2e32f8cba84ef)))) (q (q (q (w 0x139a206c5011289 0x217a21ec4c90a1e 0xd645a840c38186 0x114e2348c308897) (w 0x11de40b8bf70ba5 0x16ba23cc9d718ad 0x11f62a481b5836a 0x121629081fd02a1)) (q (w 0x2002080c1c50201 0x2e5c67f88211a9a 0x210c106885513ae 0x212401688451522) (w 0x99459c402d8186 0x7161998c148187 0x1c2a106c4c90a51 0x1bec3fc44879bd2))) (q (q (w 0x151e132827a8a6b 0x836275820d09d9 0x32429d822b0f0d 0x1ec438a8c63067a) (w 0x1bec1898bfb06fa 0x242c6ce88f88193 0x15b42c08887045a 0x221c6f5891f0e0e)) (q (w 0x2f7c383856d0b02 0x37ac746453b9182 0x14ea2a5cc950586 0xc40a453b936e) (w 0x8ec1794571903e 0xc842f7816e85e7 0x12e20b7c3c904d2 0x12c420742699dbe))))) (q (q (q (q (w 0x7960f28cd6881f 0x1bec1be87b102b1 0x169e2878a548b27 0xd1c1d989390d89) (w 0xece31583730112 0x253a2d6cc9f0e4d 0x19cc32083ef1942 0x26dc3ff45af8cea)) (q (w 0x154426c45d79026 0x190465b86048bbf 0x214c1e145ef8bc6 0x76c03243c38f46) (w 0x13da032c94b078e 0x3cfc26282cb0196 0x2ffc15b822700ca 0xf641e186730cc2))) (q (q (w 0x2d042f783f307da 0x178c20c862105a6 0x398a032c6410606 0x204065c4f7034a) (w 0x2fc79f877b098a 0x20620c862105a6 0x1cbc66484c50595 0x2044a5813f0e96)) (q (w 0x106431082d31682 0x1edc42984f2856f 0x19cc39b87a31a4a 0xbb415b820b17fe) (w 0xfb41f783d900ca 0xb4c5a085ef07e6 0xc0c2f184190c42 0x28044dc40658c82)))) (q (q (q (w 0x1edc17686a30ac2 0x1ebc39b83c30f8e 0x128c04e80a8856f 0x1d2c04b82ed03b6) (w 0x25e3dc8ce30b3e 0x33246ca80cd0595 0x167c2de842b017e 0x1cf439c87c10eee)) (q (w 0x37541ec872f0d32 0x25c3d6856119c6 0x1941f98bff044e 0xfbc1f682b70d32) (w 0x19042f185ef07b2 0xfb41f782b70ce6 0x1d2a04bc5ef07b2 0x170a04ec1c703b6))) (q (q (w 0x1d4459f40a98a5e 0x115c1e081c703b6 0x14cc2de4097812e 0x332412c40bf8a72) (w 0x14c42de40cd8422 0x214c74142118a6e 0x15842e285bd038e 0x1eb405f87af0dee)) (q (w 0x19cc6c88662817f 0x1b6c10887af056f 0x2fc31183f3019a 0x19404b86210856) (w 0x17bc1ec83ef07da 0xada066c6410bc6 0x2a42e242118bc6 0x71c0ed87388153)))))) (q (q (q (q (q (w 0x1df410887a30152 0xf6405f80cd0eee 0x10ac03283ed07de 0x17bc2f180970c42) (w 0xbb43a540658c82 0x25e04e83c719c6 0x1964bd8b2300ca 0x1eba054c6411949)) (q (w 0x268205fc6730cea 0x1445d840cd8a1e 0x165c16b421189a6 0x2ee433980bf0d46) (w 0x178c320862117fe 0x1e9c1ec82eb0832 0xfb425387a50f56 0x130c73142b780ca))) (q (q (w 0x1d043a180bf1996 0xb5e33983ed07b2 0x13e426181031371 0x2fa1e1c4191cc6) (w 0xd7459f87c70b2e 0xb5c02383c3176e 0x18845ff84330ce6 0xbac20c85e30c82)) (q (w 0xadc1f983ed07b2 0x3fc27b42b7939a 0x11e3a18733008e 0x2afc0238ccb1cc5) (w 0x11e1f683d90832 0x1314399810b0e71 0x3fe20c8e6309f2 0xb5e36c84f106ad)))) (q (q (q (w 0xb5c1658b7d09ed 0x1064310804701fe 0x178c1ec83030102 0x36543d340478c82) (w 0x2ee407f84a7034a 0xfb404080470866 0x1904181841907b2 0x89c15886010bc6)) (q (w 0x190417582b7045e 0x2ee2023c0650bc6 0x16ec33a8abf0196 0x19043108601085e) (w 0x89c03284190bc6 0x19042f1862105a6 0x190453e83030832 0x20657989cd0832))) (q (q (w 0x130c36d85391cc5 0x24ec4db883a8197 0x11d443240ff923e 0xade0718e388563) (w 0x21fc62e8e031081 0xe6c2db881f116a 0x3cf216bc2f70f36 0x13242d3435d9c06)) (q (w 0xa7c16e80f88787 0x83c3c1429f969e 0x368c6be89570742 0x141216eca050f36) (w 0x90c372832b07c6 0x368c16e834f0692 0x10ae16c872285bb 0x2cca217c3ab0711))))) (q (q (q (q (w 0x19e47a444338af6 0x11d6182802c88af 0x129e20c8d2315f5 0x130e5cd82670d49) (w 0xb2278c9ab0059 0x256c39444f39782 0x141618d8a7889f3 0x1fa2297cd090221)) (q (w 0x15e441945318fa2 0x15d44b84533992e 0x85c10745338a66 0x3a1404380b7042f) (w 0x2de3658e410972 0x246a120c2410059 0xf9a29bc815013e 0x27c40c45618792))) (q (q (w 0x3c00b83e28b2f 0x389401645a78032 0x85625882148b77 0xc143448c7d0799) (w 0x325478b8482860b 0x159c29945ef8c5a 0x5c61cb81708c0b 0x198a1cbc6511bdd)) (q (w 0x1c0a145c69b0516 0x7c43146218af6 0x14be258852e8c4f 0x8f64ff82cf0479) (w 0x1b32315c99d0dd1 0xb2316c2e91e0a 0x20e4127463d98e2 0x5fe0bf85948c93)))) (q (q (q (w 0x31a22cac6491039 0x20742ca824f136e 0xd540538356849f 0x192618f86428b2b) (w 0x3bc232fc5a51269 0x37741d986790d0e 0x108c40d46638112 0x198e40e84290cc6)) (q (w 0x19f6009868319a9 0x325420c82531031 0x3bc42d58bd5102a 0x1e3c50386971cae) (w 0x198c377839f14de 0x1a6e20c82528d33 0x3bc4352c5650e0d 0x1ab638286790d0e))) (q (q (w 0x88c6fe46b3903a 0x269403582c51026 0x25841838c690d6b 0x2024032802d0d12) (w 0x207435986630d32 0x1ffc4d788128d7f 0xc1c77886b50c42 0x106440a8a150b56)) (q (w 0x162434b86a704a6 0x1a2437787250e46 0x1a644048065005a 0x1afc40e86b30cc6) (w 0x1941168028860f 0x12b41db40658c76 0x12c418f88a48cc7 0x7460e885308d33))))))) (q (q (q (q (q (q (w 0x321a298c31b0db5 0x25ec35646b59922 0x32545b7802c8d7f 0x1ffc2bf8975186e) (w 0x1afe64188030d7e 0x3414367c9e50059 0x204c19f80df01e6 0xc54356880b0d7e)) (q (w 0x162079cc831006 0x254c32a87970446 0x9441ba81b913d2 0x18ec2f1880f0c46) (w 0x1a5c39288b1060e 0x93c40f83a90e46 0x1ffc6018812860f 0x206464a8891189e))) (q (q (w 0x1ab439186a7060e 0x201c1d48c831006 0x3ce127881f01e6 0x3b40aa80c50679) (w 0x1ffc4b68095067e 0xc5418589f5079a 0x207c17b88071016 0x200c07988090f36)) (q (w 0x185c43d40f39906 0xc1e1f489d082ab 0x2ca21bac24f1011 0x185e578871304a2) (w 0xfbc4a785af1961 0x26c43d446bf8c82 0x143421b89c08da3 0x1c4c07d86970876)))) (q (q (q (w 0x1bec386857117f6 0x1ab429580f3100a 0x395c2c285411836 0x3cc40285710e0e) (w 0x161221bc6ad0e1a 0x1c1c72b8437099e 0x3cc4028571111a 0x128421bc6ad0e1a)) (q (w 0x128619080f28877 0x6d654581b50e51 0xc9c6df85fb071d 0x1c8435b82dc8a57) (w 0x14ac4038437103e 0x15a42a085430a8a 0x3bc216ec7050e0e 0xa8221bce57170a))) (q (q (w 0xe3c1ca821f13ca 0x11a41938ba11b7e 0x207a10fc5450a86 0x25ac16e843b126a) (w 0x1c1c10f88070a82 0x15bc64b421f886e 0xe561ff8c4485bb 0xffe2b285a305fd)) (q (w 0xb221bc6810269 0x15cc204443b997e 0x544414409805a 0x16161f084e88ae3) (w 0xc7c05a8a991335 0xd64375842100b6 0xaee15d802c8bf7 0xb236ac2d313fd))))) (q (q (q (q (w 0x79c50b42938526 0xc946dc46dd811a 0x1be62a782768de7 0x112a3a1c6e50fd9) (w 0x24fa225c4c90a26 0x105c3fa4759994e 0x36409c47699a62 0x4e6376890681b3)) (q (w 0xb23bec56d0425 0x8dc01643018602 0x8fe11f802c846f 0xb2347c68f0059) (w 0x1a2c01646898d12 0x19ee33d802c8d17 0xb2162c2c50059 0x1a4c01642bd857a))) (q (q (w 0xb06160802c8d27 0xa8215fc2bf0059 0xa9c03c42a1854e 0x1c6038802c80f3) (w 0xb234ac2a70d29 0xa9c03d4297852e 0x1a6034802c80f7 0xb2035c06b0059)) (q (w 0x2884016478193b2 0x1e1e518802c8f07 0xb23c4ca610059 0xa9c5a7478f929a) (w 0x1e965a5802c8f2f 0xb217ac2f50059 0xa9c10d47a99316 0x1eae597802c8437)))) (q (q (q (w 0xb20b9c2a702e5 0x37fc01647ad97b2 0x246048802c8f6f 0xb215cc2b90059) (w 0x1a4401646458c8a 0x1efe6fc802c8d23 0xb2125c24b0059 0x191c0164107820e)) (q (w 0x126e24d802c8c8f 0xb22eec5dd0059 0x2bfc016457d8afa 0x1f1e7b6802c8f83) (w 0xb23bac7750059 0x39640164295852a 0x137626e802c8fa3 0xb23f0c2a71811))) (q (q (w 0x34ec01646138c26 0x1d863b0802c8fcb 0xb23f4cdf70059 0x1a14016464b8c96) (w 0x1fae54a802c8d0b 0xb23f6cc7d0059 0x2504016407580ea 0x1ed63da802c8feb)) (q (w 0xb23fccb870059 0x19fc016480198ee 0x86610c802c8cff 0xb20d0c1a10059) (w 0xa9c0e042ef85de 0xa7e153829e8383 0xb2153cacb0059 0xe5c0164305860a)))))) (q (q (q (q (q (w 0x84e1098074805b 0xaea1cbc597118d 0x129a16cc2df05b2 0xd0c27345978bc6) (w 0x1fc648687f08687 0x2b72403c017001e 0x247a074c3f701d2 0x27c4024397872e)) (q (w 0x136a405c883111e 0x30a240ac4c101ba 0x1a344ae48218aca 0x201e00c88068d1b) (w 0xf046ae80a31ac1 0x20de31d85e3077e 0x204446b814f1b41 0x414592414f810a))) (q (q (w 0x85e10b82829087 0x201a422cb171039 0x160a310ce090c42 0x42c1ab4583895e) (w 0x211e6468e0c8217 0x1f3649f81ff0f99 0x17d2424c3131c39 0x2a746f8803d0d06)) (q (w 0x10047da840d17c6 0x17d628084b10c9e 0x1b0a425caa709d9 0x1404258884b084a) (w 0x38c61f84ec9097 0x1a2c33d8df0909f 0x212c4278345045a 0x1a2e2fa893d0a02)))) (q (q (q (w 0x139a425c321161d 0x25bc0718aa9187e 0x1a2c1fd884b1136 0xc0448b468b8a02) (w 0xfec4e6822d0cf6 0x12c401e844507d2 0x1a2c2fa893d0a02 0x1a2433886068d17)) (q (w 0x1a2c2b189431c12 0x181e2fa893d0a02 0x1e4420d8cc70c49 0x8c4116872f0602) (w 0x34b401482230452 0x13bc490863b0bc6 0x17d449e86550c0e 0x17d626988ed0852))) (q (q (w 0x181e287856314a5 0x226a335c66b0579 0x4d2345c96f1732 0x8b468f89430ce2) (w 0x1b3c4a147918c82 0x1e462fa89010f22 0x1ac0d986850125 0x11d43d48d0f0326)) (q (w 0xaf20d9c57303ee 0xe4c3d48c6f0526 0xd1445a889b0446 0x2104071898312de) (w 0x24f464684750366 0xf0446641b38f22 0x1045e941b38366 0xc2c1a28223027a))))) (q (q (q (q (w 0xf044668791127a 0x15cc21e8bac8d0b 0x233434280e31082 0x24644e246858782) (w 0x3aac2ed8677096e 0x2832427c6510b66 0x12dc11d809300ba 0x15240b48c430f86)) (q (w 0xc2c0bd84eb109e 0x10f43288db303ee 0x8ec5f8417b8ae6 0x5940b087c30be6) (w 0x5863288db302f6 0x210a0b2c4ad1625 0x1bc413f889b04a2 0x19dc275803b0c16))) (q (q (w 0x176c36686cb13a6 0x21c04284b70156 0x24bc0b0819100f2 0x15cc0fb8db3087a) (w 0x59409680e31082 0xc5419f830b0ca2 0xf044668685116a 0x17d43c8893d0366)) (q (w 0x2334075868a82c3 0x5860b08925013e 0x25bc45a82f71135 0x317442080e31c06) (w 0x5ec4c088cc82f7 0x5862f6894302c2 0x317442081cd1071 0x295c65c417b82c2)))) (q (q (q (w 0x226c2db887f10a2 0x72c46681bd1732 0x21040e6817b124a 0x23e20c8c16118ba) (w 0x15d43ca8df1176a 0x226c18981910aca 0x7240e688ed1732 0x317442081cb119a)) (q (w 0x24942db887f02c2 0x2f5c64a416182f6 0x16dc43f8161127a 0x21040bd892501ca) (w 0x10944e2416198ba 0x5860b0894282f7 0x1fb4160823f1659 0x2c6c1ea850b187a))) (q (q (w 0x2bf434487070f56 0x209c1cd84411046 0xb8c10741918616 0x279c32a8987079a) (w 0x2bf4111882f1046 0x19c43448bff160e 0x20ec18588270e0a 0x7740aa882e8367)) (q (w 0xf34111854f12da 0x20ec4fe87070f36 0x13c20aac1b30616 0x2b34111822d060a) (w 0x55441141c9862a 0x6443ff81b30392 0x394c0aac83b104e 0x72611686ce8367)))))))) (q (q (q (q (q (q (w 0xbdc3ff8849159a 0x5540d988230512 0x2e3a0aac96b1076 0x6ce18a84d30736) (w 0xbfa0aac155107d 0x2a3c05c44418a42 0x2d840d285eb0bd2 0x3d4c1388e63094e)) (q (w 0x2104377882b105e 0x1ffc4128015097a 0x2e60aa8829013e 0x2e202bc0570125) (w 0x54277803d018e 0x144412809f0ffe 0x2e60aa882909a6 0x1b5c2f58a8f067d))) (q (q (w 0x398c2538b610b22 0x27c41584bd1ea6 0x14442088250dde 0x2e40aa882909a6) (w 0x1ffc00a882f0c7e 0x20940aa8829013e 0x142e46b8092894f 0x2b9c1f481470232)) (q (w 0x4341638a7f0b72 0xf040de81c7013a 0x13bc01e805b0eba 0x369c05c84a7002a) (w 0x20a404f87ff104a 0x1a3c68940b982aa 0x8a40a9883b0f96 0xc5c19e8223044a)))) (q (q (q (w 0x2e208cc05b0412 0x243c25381190e5e 0x27c3ff882b1b4e 0x5544148825107e) (w 0x254591874a8173 0x338c1928d6b0902 0xfdc07a8c588233 0x2ffc4e680c1017e)) (q (w 0x91411c883b1582 0x208c04f882b0446 0x54e3ab81551052 0x54c3c5895109c9) (w 0xc9408c8dfb1ad6 0x2e4411809f0ffe 0x20a426980511082 0x254208cc82502aa))) (q (q (w 0x1545c584e50472 0x37ec37984811a12 0x20a404f87ff064a 0x208c08c882502aa) (w 0x134c02888410172 0x20fa05cc1551052 0x110441741198e0a 0x20cc58385650b46)) (q (w 0x1ffc33c86871916 0x144420883f013e 0x19c40aa882909a6 0x1c3c41d41198232) (w 0x9f45aa8651105e 0x95c04e895902a6 0x76c05c8ce304a2 0x27c3ff82e90232))))) (q (q (q (q (w 0x81204ec1551052 0x208c04e83550636 0x20ac1e083bf091a 0x2760aa88290172) (w 0x1c1472b85410ee1 0x14442089350e0e 0x208a05cc09d09a6 0x20a44138c830366)) (q (w 0x80c34c41198172 0xf34059805d035a 0xc2c6db828307aa 0x25ac41d8191068e) (w 0x4644128af104a2 0x27405c8829104e 0x54e37e88e28233 0xb3c0ad86ff06f5))) (q (q (w 0xd5412d807f047a 0xc4c5bf407f862a 0xa2408c8e531046 0xeca0aac1191052) (w 0x1f8c20988410d12 0x208c04e84d30bfa 0x55408c8377040a 0x88c645863082ab)) (q (w 0xc4c0aa883b067a 0xddc04e82051046 0x2cec41441558232 0x4640aa88250172) (w 0x266a04ec83f013a 0xc7c02d80b50dd6 0x2e6264815e816b 0x18c208ccd0b02fd)))) (q (q (q (w 0x1f346434155991a 0x57e32a8c7482b7 0x1c1438386791cf5 0x20fc04e883502ff) (w 0x64663787a8813b 0x20744968edd1165 0x7de0fb809c8367 0x207a11ec0f118b1)) (q (w 0xb3e1cd825b82c2 0x5440a58055152d 0x15cc04e437b9a12 0x110674887068767) (w 0x5b41bd83211bbd 0x5b644d89430a36 0x5b449280f10881 0x16dc43f8943045a))) (q (q (w 0x3c462e809c82db 0x5b471c4441924a 0x2bf40b088b5103e 0x1eda0b6c5b710fe) (w 0x21fc078809d1d22 0x361402b44a78b6e 0x240402bc52100b6 0x3dc68484a715b2)) (q (w 0xbdc466809f103e 0x5b44a1889b0f12 0x139628d84e6894f 0x1c242298df10996) (w 0x24944a188170f6a 0x2fb2253c16d094e 0x98c17786df052a 0x267c1bd84e71482)))))) (q (q (q (q (q (w 0x11041cd88170a36 0x22d44c189750446 0x5b40b0881f094e 0x21fc49e89431136) (w 0x2db449241618b6e 0x325421b809d0a9e 0x250c2db887f18ba 0x96c44d80f702c2)) (q (w 0x5864bd809c81ef 0xb3c46680f718ba 0x1fd207bc9431136 0x16dc43f8313131e) (w 0x2720b6c94301ee 0x16dc43f8c5d172e 0x5b4492894301ee 0x24fc02a83f881ef))) (q (q (w 0x3dc4b5893c82db 0xd6405a40f79286 0x339a12dc519016b 0xa5620088c5099a) (w 0x13b40f2803505b1 0x139c27f80710fca 0xd62b982b90812 0x2262167c1f10139)) (q (w 0x178c46442d98736 0x2a8c24743f98bc2 0x18dc1ac8421016a 0x2d628c805b0caa) (w 0x1552204cc4b01ed 0x11062ac84378b5e 0x111422683951af5 0x84e2be8212872b)))) (q (q (q (w 0x24b2247c6a914c5 0x399444a44a78006 0x19ec69784a710c6 0x125433c867108d2) (w 0x1b9c3708e330072 0x123c3378327065a 0x16c4531829b0dca 0x11a40f081f10e1a)) (q (w 0x34bc0e788ca83e3 0x7bc09681f10cf2 0x1b94247866f08d2 0x1f1a0f8ca630536) (w 0x256c6624495847e 0x7b437081f101ee 0x1c424a41f194c6 0x9941a380f8894f))) (q (q (w 0x7c42a4c6e10dca 0x1c1a0f8ca63091e 0x12420f8c1f11e02 0x15220f0c1e113d2) (w 0x2c2c44c448f884e 0xc9c248c87d045a 0x7c40f0893b065a 0x370a0f0ca63094e)) (q (w 0xe164ad81f1870a 0x5440a384fd0255 0x129e5df87048257 0x4aa272c57309c9) (w 0x7c449f412b809e 0xcd4196812a83e3 0x345446c412b83c2 0xe1439244fd87b6))))) (w 0x2d6a2aac6e10a93 0x2264001892d0a26 0x4ac0f0855501ee 0x555865a)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9334782164709875376193),(1,69825498636343),(2,17780534069264881301672475809391337476),(3,1823994135250616324),(4,106115422748825),(7,128657491853445),(8,129757741711553),(9,15638241382),(10,12282175574),(11,128657491853459),(12,128657491853475),(13,9335011857087903858753),(15,824257698123489332),(16,4685909880173521772569),(17,100617126215782),(20,3837377677078271795236),(21,3726571090403085459461),(22,135805525598252),(26,7969952809378030288940),(28,13423403111),(29,1144045712696524903),(30,14362927207),(31,15369789542),(35,255046176679795873351557554192),(38,9408663727593414008885),(40,116556756066369),(43,7416415372031298838624),(44,8560194570494498078865),(46,900803498022609028),(50,31133566534274938283925549),(52,79724056453164),(53,86321394720812),(55,311992929976338370547667189790),(56,86321126219820),(58,8117549279965843972140),(60,918813498284212269),(61,918820095353978925),(63,5963726652485533422816395511693330),(64,31133566489232894897692717),(65,116560715481153),(68,17114718310),(69,9076870068534930620518),(71,1139539363417579677),(72,15906586668),(73,11678236816),(75,1765464384605634605),(76,855786745819873382),(77,117111478550681),(78,1277980),(79,5704785945),(82,8412688192243150422181),(83,16118755641045397265518419118892744727),(84,454917443333496837),(90,968384433689403494),(91,71939646457140629971198049),(92,968391031363125350),(94,19949268510717413649752068),(95,14499631789826468495405),(97,8560194570495101968486),(98,38385830008722074716381205),(99,110514207400032),(100,314466088864848204929666752540),(101,3800470681981268074546),(102,9076798001594171441248),(103,382836206641291283),(104,74658179966225108746682520),(107,2435262984144589963289),(108,382836206574133256),(112,1967557159286397832119031714529298),(116,3837377677625611460613),(119,1031434827398938777),(121,1139545957937119256),(123,2080894),(124,9076870068534930358374),(127,125351037141020),(128,572010482681241625),(131,9335038892430301634604),(132,391858252256043027),(133,47832447205407),(136,999917878492004448),(139,9076770979995400216723),(140,571993440922329141),(143,8191345279405808418912),(146,968378385771675807),(147,7121262964351293382802),(148,7896030720696392024215),(149,8228090128421606334597),(151,1071984267951915110),(154,139104060350560),(156,140203706212448),(159,32040113293503725117644845),(160,139102919524565),(161,7969952822018790170660),(162,900820541056540744),(164,222855202075917003447540531204),(167,68916594042853504373342353),(169,481940690969255986),(170,125905088069676),(172,262466260354309245034253475844),(173,12953542752),(175,130855374028945),(176,10469777473),(178,1044961021390094432),(182,58337718294903116244901941),(183,1071974371340607590),(184,986394433816969375),(185,120409073803309),(186,549710364511261551708943384731),(187,8043622687135627444370),(188,9408979008708079255648),(189,1062978720246538342),(191,16980287516),(192,3726679198787327926308),(195,1215534909826863055777139390102380245076385796),(197,6678523052597913075780),(200,869299193364873260),(202,9335038892430503157900),(205,1139541013222342803),(206,6715348961458999623708),(207,116561655931021),(208,110511925698604),(209,69822948196383),(211,436899745081212959),(216,8191345281055679832215),(217,1135024766325030967),(218,5172623587369486694522528514400353),(223,247715023881969684),(224,8744783632064186974253),(226,129205368479907),(228,139094999343141),(231,1026937271796375576),(232,1031434828539945062),(234,2089335803480809228236259997138948),(235,7121298999197706797208),(238,454914145604149284),(239,1044961021390299300),(240,6899888516421895004293),(242,95668317429856),(244,110511657197708),(245,106113677910112),(248,58337718294913562075963525),(250,88521223315552),(251,106113677393948),(253,88520954880096),(254,106113677860960),(255,106113677795424),(257,5940563246247708852321),(258,1482810),(259,7084274890716094791777),(262,8117526769117149986913),(263,819750800901554279),(264,31435871794170939535073345),(265,7859155246397659439148),(266,990902431893364832),(267,8560109002102114680935),(268,71335257428897847452237868),(269,128654337433645),(270,1108009767241310371),(271,9335160492920386289688),(272,139102852218944),(282,486444289992597549),(283,11074297900),(286,436899197338689565),(287,11074052140),(288,15369281580),(292,17282012691428774715708934579229466628),(293,9335083928426575339564),(294,8560320698774204096645),(295,83571407069208),(297,60480052568134),(301,968384431071985766),(302,1017916331868324003),(304,11208515686),(306,11745419366),(307,12282290278),(308,71939794175223253010284641),(309,140200014717030),(310,100067035111527),(311,3837377684776262672452),(312,900820541056557159),(313,869299193499730016),(314,95668116070537),(315,118780356360889134874009634),(316,7084410014100092207265),(320,1062975420436734130),(323,495452590436966473),(324,12953542809),(325,36876222476907902646214701),(329,102816082649132),(330,1031448573777617049),(331,129205167022124),(335,609136625364710828609026965549),(336,1053937981793255469),(337,1044961019913592985),(338,16980287532),(339,1044931880841945132),(340,3800484182881995169835),(341,29140078239749),(344,810683121191518232),(346,1017931727581364326),(347,454892702442692633),(348,102815277228076),(349,792727003912568876),(350,1062946280492531756),(351,8707655929794820931628),(352,1062946280492335148),(353,139103590523037),(354,1062946280089681964),(356,1004424227301351521),(357,61030076661810),(359,88520954478620),(362,106115624132759),(363,139101174423678),(364,138551418363958),(365,66497819971824076374573100),(366,9298212976973085057120),(375,824254950083199020),(376,855786745484271773),(377,125908377215139),(378,106114751643692),(379,12953542839),(382,837725059920863261),(383,999920078052466784),(384,1450028),(385,463926292795432998),(386,1139516819603988524),(387,887262458610425876),(399,15638012006),(400,16577388646),(417,990910679573143714),(419,1908838),(428,16577650790),(429,69824827285529),(430,1026922973178863641),(431,990910129817288800),(432,824250548412547173),(433,9408839397669386854496),(434,106114684493920),(435,138550613155986),(436,1148557008972677321),(437,104465886920854),(440,999909628933513312),(441,17114783846),(442,105563317854232),(444,1004359347591594057),(445,972878136504164448),(447,125907236061286),(448,4501271293853754957843),(450,77076068498940314283909253),(454,12953264224),(458,626467785988628259284350214342),(459,1026937276159164516),(461,12953510041),(466,1108011416508915875),(467,120960574963781),(473,121510329843740),(474,586852495510515058780119933106),(475,130857723101342),(481,64987622018051469314842679),(482,2064565),(484,15235047526),(491,89070240825411),(496,108312768168068),(497,109412279795844),(498,116009349562500),(499,124805442584708),(504,12886384704),(508,108863932899427),(509,1053962173867958469),(510,46732801318917),(511,9408979008708616462432),(516,120404979794016),(518,1031444725486919776),(519,954878033189175392),(520,16979828832),(521,1026937271796539457),(522,1026937276964839556),(525,179226167279687),(526,7379566920973758464024),(527,179227241136199),(528,118210990497894),(529,14362935495),(530,16040943718),(531,16040452198),(533,1148553160883052719),(534,29319845709387882234544132),(535,1148520721263485098),(537,16980287693),(539,30528771529025054149287965),(541,12953321516),(542,120960709206112),(544,30528955996465791244804125),(547,534852968530387177594783252633),(549,532378597837883707995030216757),(552,968378385771700371),(553,139104127639596),(555,1139541012483833908),(556,33551602663466231138893870),(557,112710814679172),(560,102266795630643),(561,140203571806310),(562,120407396073604),(563,129203489095812),(565,131404995551334),(567,959355790870741020),(568,53332622811168),(569,490949539156009030),(570,12953460780),(571,76473118339252731033469024),(572,1071986467175661612),(574,122609909063777),(575,16980254925),(576,1148518522240049296),(577,1139536614034833510),(578,905329638242320480),(579,9335115406340134608916),(582,36288246243381),(583,12013920358),(584,1135007173735915565),(585,1139539913911959654),(586,842269346982043692),(587,33550126707739511895506948),(588,90716957892709),(589,1062946279619862572),(592,1139511321240059928),(594,1513254010118275088),(595,1148557008972529851),(596,7969961829224621981798),(598,14027432032),(600,14027399264),(601,8191327256760424734816),(603,14026940512),(604,941364485729419361),(605,1031442525658071142),(609,9076829518543212183654),(611,65965413987461547400737329301910863876),(618,3837377677628765667349),(622,990912327095394348),(624,1031445275242733732),(626,959382179888177248),(632,106115154313260),(633,1044961020786016300),(634,1031441426146426982),(636,9408947493956987871376),(637,67405547493813114903863429),(638,117654053101635),(639,117112149655684),(640,119311307448416),(642,69822948237354),(645,905332389907382430),(647,119311441764448),(650,119311441666144),(651,119311441272928),(653,119311307055200),(654,122610379333728),(656,119310501748832),(657,977398781112287329),(658,977398781111894113),(660,977398780306587745),(661,74357350567456044032933991),(663,8191327256759149731936),(664,549493036112371767),(665,1053963823470084124),(666,74357498213433237096063031),(667,963886878691082305),(669,9334759612622918123565),(671,409874299294556180),(675,792729752691605606),(676,631423777164646880167186374789),(677,1139536614034481236),(682,623986161999614651775314862177),(686,269901457261869364899290955780),(687,74355948493304298526662741),(688,124804368728166),(689,121510733455456),(690,139103053766752),(691,121510732996704),(695,121510330736736),(696,864775246866546742),(697,121510330343520),(698,139103053652064),(699,121509793472608),(700,139103053258848),(705,76170481078503498654556257),(706,7969952822022749962372),(707,9298154428528259072029),(709,250093812170479058623748546581),(713,2576128485924116453095132333580292),(714,16118755641045397265518424067433414684),(715,631423772810836933517180051529),(717,139104127500388),(718,12913288357932669026334),(719,12913288357382577635358),(720,122610245099616),(721,140202699612256),(722,140202699579488),(723,128657491853511),(724,140202699120736),(726,9408911454162704908385),(728,1144036915529629793),(729,1144036915530088606),(730,116553870221367),(733,1139536614504243244),(739,122610379268192),(740,122610378874976),(741,121510599204960),(742,122610110439520),(743,121510061940832),(744,121510598811744),(745,990909029500059744),(746,999920078052524128),(747,1139494274245820440),(748,999920078052130912),(749,999920077515260000),(750,15369535532),(751,436899197338927172),(759,1139539363954753638),(763,140203102093414),(765,7969961830873889448038),(767,869297544366342288),(770,1053963819376443420),(771,120410953392224),(777,1139536614974324780),(779,609134810942697999217453391927),(780,9335106463470297022591),(782,11073413173),(784,9335115479466248437825),(787,810732049928732724),(788,116558433640501),(789,9076816018191502762116),(790,8707908091236946681888),(791,1031424930250555494),(792,129757741351014),(793,1108014716520022118),(794,1071974922304405606),(795,129207046316134),(798,139103590645804),(801,8781695138458540515430),(802,15368765484),(803,139103589679148),(804,1071980970558169190),(805,102815276777516),(806,8191322758109136601190),(813,139095133954084),(814,69827176439899),(815,140202161782880),(817,1071986467444867168),(819,1067478471247413351),(821,8818606645949653876780),(830,1071982620563841126),(831,9335119974267701608492),(836,16980484140),(838,139103590522976),(840,8560320691627646812204),(841,139104127393836),(842,9298226494919463764013),(844,905329638778912864),(845,495452590638293065),(846,16912916534),(848,125909249630341),(849,1648386740300103726),(850,16980336736),(853,9076829505347931750502),(854,139098422247448),(857,10201333784),(858,17114341472),(863,250091696365786758239549235229),(867,963869837133758550),(871,2072620),(872,12147949592),(874,61026586763311),(878,972895729965326489),(892,118785115620860151938326562),(896,14499708363115835637818),(907,986380137414033510),(908,122604070322286),(917,30225580658762185879732228),(918,1751958535203815490),(919,1769950939722170372),(920,544517586435401577992574348369483201396754),(921,1787965338231652356),(922,1805979736741134340),(923,1806001730732261442),(924,217706389553168),(925,1842008533760098308),(926,224853215133712),(929,124806717653094),(930,3350793),(931,968376734759198867),(932,16912916538),(933,215507366297616),(934,572010485097168925),(935,220455168622608),(936,8523620443),(937,3763523139640452431888),(938,130855172620390),(940,3914978003120861800617744380665860),(941,100615918256230),(943,3252503),(944,130857722232876),(945,71637267491291341035053129),(948,8559861263434839941145),(949,1139539913710534820),(950,12913288357932669026327),(953,7969952822025300385970),(954,125908041465900),(955,3252519),(956,454892702778204165),(958,1139531114798792861),(959,3219755),(960,869294245026005036),(961,139103791874092),(963,15369044012),(965,12148048019),(966,110513871962265),(967,11879563308),(969,16912916626),(970,454910295165779973),(971,131403116462125),(974,1482789),(975,1783483732595408962),(976,135252682399907),(977,1837526928123854914),(978,842269898281418796),(980,106115624075308),(981,12953567276),(982,104466155331628),(983,1769972933713297474),(984,69822948155427),(985,900808995714924616),(986,139102986543148),(990,14757962765303624187934),(991,8043699253276222578732),(992,837755852085567532),(994,1026909785281298532),(995,842269348592713772),(1000,1139531666634858540),(1001,963859390498111574),(1002,810737003167514676),(1003,864780198695960640),(1004,130857253134438),(1005,954852191243370580),(1006,819744202422255670),(1007,1108014715043725414),(1008,1135037413527871533),(1009,55529028624429),(1010,990879889488912428),(1011,125907370434662),(1012,16980467756),(1013,77075884013484628721737772),(1014,8707723487087766544428),(1015,972894629782790297),(1016,729666712316706881),(1017,1108016365787439206),(1019,1108014716520284262),(1020,9408681737044121247788),(1021,1071982619825324134),(1022,1139538264443166822),(1024,1071986467646193708),(1027,1053962173263577153),(1029,954868686333870134),(1030,138549337931908),(1032,129755862401169),(1034,50583239368723),(1035,139103053717600),(1037,140201021595750),(1040,76473192162259472090923072),(1046,106115624296629),(1048,8634121187518869840077),(1051,11216084323106726256677),(1052,16980287584),(1054,110512731004965),(1058,138552693424193),(1059,8560320693277451386924),(1060,100059115315228),(1061,15772082278),(1062,990909026882699396),(1064,454910296507981849),(1077,990909028560691332),(1079,140202900643942),(1080,9335119974269178806296),(1083,3579051173862111911956),(1085,110513872101478),(1091,1053962173800874068),(1093,69822948196399),(1103,138550613262482),(1104,140202900766822),(1107,120960574849205),(1110,252559717467204741429085806596),(1112,1148553157460549734),(1116,9335119974268909715500),(1118,119989614221898740826284083),(1124,124258102992998),(1128,3691421718),(1129,120960574849203),(1131,110514207752337),(1133,7859155249146639884435),(1134,106114684543127),(1135,135802438246554),(1141,140200283398314),(1144,1139539361068720186),(1145,140202632347720),(1148,139103993077862),(1150,436878302859436054),(1153,70125815077932806009831520),(1154,9335119975917640220700),(1156,9335115397541893799956),(1157,2072685),(1159,5704687621),(1161,999917878827917408),(1162,1107986124788408467),(1163,129755862401120),(1166,1139539913710674121),(1171,125908377067622),(1176,1139536614101950566),(1177,127555093987430),(1178,17114579046),(1179,139103590187110),(1180,12953460894),(1183,106115691405456),(1188,106114617475174),(1196,220701673461628944),(1197,140200551866512),(1198,139104060285024),(1199,1450049),(1200,140200551833744),(1201,32039854976030798694727684),(1202,12819243169),(1203,30240126828564),(1204,864796144299327633),(1205,2072805),(1206,106115691372688),(1207,3691421716),(1209,8191327264458147430550),(1210,3959857188),(1212,1108014165824995506),(1213,6510092317),(1214,129757741351057),(1215,15369412786),(1216,6510092313),(1217,3959857172),(1218,127554490146961),(1222,1787965339506991108),(1223,55528894382125),(1225,1765480330611736622),(1227,75318694191126),(1228,106115624067225),(1229,70125667436400930001584260),(1230,120409074065540),(1233,38387933104198906747781140),(1235,9076798002144061595798),(1236,35737349365785),(1240,1482899),(1241,12953510048),(1242,486445941139087405),(1244,32039854976030799500132368),(1245,2023605),(1247,8560320674032709083269),(1248,130857454665921),(1250,130857723297985),(1251,837758600931737658),(1254,56631627382820),(1255,139102852137014),(1256,436895897662758932),(1259,11878793260),(1261,999920078052008032),(1262,1031443076219314340),(1263,124809067012292),(1264,574473094970082794893888233608),(1265,120960977666261),(1268,1450142),(1271,108314177724548),(1272,314456719431473757373736460309),(1276,104466155479194),(1277,968380035039117456),(1279,3691421734),(1284,8559901795280186941477),(1288,8412580045369423429668),(1289,12953452703),(1292,3984965149814423920645),(1293,106114550341785),(1297,16980475997),(1300,138550679347220),(1301,14647169694375189192722),(1305,972888033585070176),(1306,14295916725),(1307,1107991623756079254),(1308,110513200857246),(1310,1135007167360180249),(1311,110512596877470),(1313,2285845),(1314,140200283398294),(1315,108312969625746),(1316,3800475185030400983044),(1317,1071986469257158752),(1318,9298113829601494147092),(1322,65289927305007551975219255),(1323,47832447229977),(1325,29139474128901),(1326,1148528418180448422),(1329,95668317429913),(1331,999917329072070758),(1333,1044940128723001480),(1334,127556302176392),(1336,129208187396277),(1339,110511657263200),(1343,51682885672982),(1344,3837359656632313913361),(1345,499958389490360388),(1346,14228562004),(1347,1044961019913699491),(1348,32439150084116),(1351,1724168240718031729039991730528277),(1352,1482796),(1353,486445941273698340),(1357,1062978720045375689),(1358,129208187396292),(1359,6752292043634789974149),(1360,1318977),(1361,74357018553099709329178777),(1362,1108011416508842086),(1365,1044961022799683717),(1366,125909316288644),(1367,139102919499972),(1368,8449599696438547857613),(1370,118761685950660),(1371,46732801245209),(1372,1031441426146336871),(1373,1058448728246173840),(1378,128655344099495),(1379,30240126771225),(1380,129757943038145),(1382,382835108740366361),(1385,4706034071859358215387355275894882),(1387,454914145604149268),(1389,1004356049392238624),(1390,3837377677627759034388),(1391,3726679198787327729689),(1392,3726679198787327926301),(1394,486445941273698372),(1395,50583374045252),(1396,4362313753),(1398,50583374045204),(1399,53330676416541),(1400,3959873574),(1402,12148162597),(1404,122608030015634),(1406,55529297059885),(1408,47832447205401),(1410,414377898519330836),(1411,486445391383535689),(1412,163424709612943488351884935172),(1413,3691421732),(1414,67626139820052),(1416,35737148039185),(1418,74357571964423071751127220),(1419,138552692711449),(1420,815210913162108996),(1421,17114341529),(1422,118760209064081),(1423,120960709206217),(1424,29140413816857),(1426,30240126844950),(1427,16980344941),(1429,50583239565341),(1432,8412688192243150037129),(1433,16980345037),(1434,106115020120166),(1437,106115422937190),(1438,1751936541212688388),(1441,1107989974220185766),(1443,13490241681),(1449,463924643527991334),(1450,110512731095193),(1451,12953567392),(1454,1062977070240997552),(1455,1062975421309067460),(1456,47834460635158),(1458,139103590695093),(1459,129208187396260),(1460,15772459172),(1461,46732801359901),(1462,414379000178581533),(1464,7674638256168789745804),(1466,12953321617),(1468,7896071205259382882324),(1470,3800421132487614685207),(1472,8560284664479895593158),(1473,9076793500193768792262),(1474,2072811),(1480,11207630898),(1481,9076798002144061104275),(1482,8560262142083443769353),(1483,46732935602205),(1484,12953509984),(1490,972865490710356018),(1491,163424105150033683786210869252),(1492,15053020599040051159106),(1493,32040260867454665727688722),(1495,52230493741087),(1497,99513050914917),(1498,31132275073019899883421700),(1501,135802438246570),(1505,414377898519330841),(1507,7969961801734012739720),(1508,140203504656567),(1510,9335083946572611035283),(1512,1017928976789053542),(1514,1148553159742546110),(1517,125906229526664),(1518,3394466639534704762899),(1519,14227767348),(1523,12282404997),(1524,46733204037657),(1527,12148056108),(1528,8560320698775345209508),(1533,3959873558),(1535,59380540940324),(1537,53332018634781),(1539,1783461189855322142),(1541,70126147164364328548991108),(1542,14227865684),(1543,2251600032976984778332598683672619),(1544,9335106465118758625376),(1545,130857454665886),(1548,274842637694676699215653126148),(1550,1135006623913361540),(1551,1044935730676400291),(1552,9335043401523930112036),(1553,46732801359897),(1554,58827831918634),(1555,3579060210200169652249),(1556,1053962173263904832),(1557,1053962173263806516),(1559,1139541013557887076),(1561,3800295016303744548899),(1562,140202162503776),(1564,990912328639176863),(1565,3837377677628094578708),(1566,105014837387408),(1568,314468810091802614296880889902),(1571,999917875270656096),(1574,1053962173263822902),(1575,9335106465120168116248),(1576,9335119980317432512564),(1577,436896998315237401),(1580,53332421550100),(1581,1139541012484096084),(1583,486444289992597540),(1584,8707894651364618895560),(1585,69825498406943),(1586,100063745957947),(1587,235228555994759614008261795844),(1589,212945636025510547506212257796),(1591,106114550341728),(1594,1071984268153323665),(1596,59380608049219),(1599,869297544097849488),(1600,382836208453320729),(1601,1499317),(1602,10847257528572945293358),(1603,12953567328),(1604,436889297707253777),(1606,15906676780),(1607,1139541009933041716),(1609,1139541012483932224),(1610,16980418780),(1611,138554170360012),(1613,8523726907),(1614,71335072983983906331328644),(1616,6174711875),(1617,99517815881782),(1621,140204243247326),(1623,32439284260889),(1624,486447590608248900),(1625,549493036313698323),(1630,3984965149814021595204),(1632,106115154444432),(1636,1769950941131726852),(1638,9335106465120100548692),(1639,1058448727910678691),(1640,869297544366473360),(1644,62870636594534725597626501),(1645,102266795630628),(1646,7969952822025300385939),(1647,104466155282579),(1649,6510092319),(1650,1108009767576969363),(1652,1876149),(1653,125907034874022),(1654,120960776315059),(1655,12953567390),(1656,9408947485158881370256),(1658,6644228134),(1659,8523522113),(1660,572010485164728400),(1661,16980336853),(1662,217707664744478),(1663,46732935602201),(1664,163427732185796488150196043780),(1666,240180317295729885812147503108),(1667,972894631594893445),(1668,95668317397088),(1669,4685770268035720323097),(1670,4058752127208035762198),(1674,51682885673030),(1679,486445941139087396),(1680,3837386685926860963862),(1684,554003234286264358),(1686,3556974611),(1687,130307497607301),(1689,99517815881786),(1690,1787965339506868253),(1692,1053962173263970376),(1695,121509256028245),(1697,1148518520830763155),(1698,130855843995824),(1699,8006846278831738380347),(1700,9408663733091710558361),(1704,954846687443263509),(1709,120960709206169),(1710,468430992672432175),(1715,468429891147571236),(1716,3557007379),(1720,454910296507981844),(1724,21103644626024374687107802692175020078),(1725,1026937276964839561),(1726,1581246),(1729,118757927362696),(1732,119988322805685196995837956),(1733,1044961019443748997),(1734,140202968072382),(1737,7084364974254185283648),(1739,3136212235147154759699),(1745,1482915),(1747,5704687635),(1750,9335083946572611223604),(1752,1031438677367636101),(1759,1108009767241474229),(1763,864790645331607616),(1764,1107986125593821343),(1765,125357748953229),(1767,3837359656632179630088),(1768,15906676954),(1769,74356686381083295356854340),(1772,36876296268389996135145517),(1775,135252481073327),(1778,8560190076241860485272),(1781,16980467941),(1785,3837377684774920298501),(1789,12148162693),(1790,463926292661215268),(1792,1112518866104737967),(1793,32439150026777),(1795,1139531114798645405),(1796,139104060399829),(1797,1031449123533430937),(1800,8191345281055680061597),(1801,1135036311263821868),(1804,8412706208291128672397),(1806,12214255644),(1808,1482885),(1809,986392784549593245),(1812,1058471821681655972),(1813,1581216),(1818,990909029164687524),(1820,55528894341140),(1821,486444290798067732),(1822,1148547663123841200),(1824,130857454641328),(1825,1031445275242553477),(1827,869297544165146778),(1829,9335083946572611239990),(1830,414377900465627161),(1832,9335106465120168362038),(1833,1532085),(1835,2072781),(1837,391859901523484697),(1838,783712657094131845),(1839,1107988324952621200),(1840,1031445275377049801),(1841,463922444504809545),(1843,7084410011900531949695),(1845,15089733919009159716885),(1848,16979828820),(1853,128657693253660),(1854,1135035763789561884),(1856,1107991623756079127),(1860,9335106465120168443968),(1870,69822679621663),(1877,1053968221517553861),(1879,1053962173935091798),(1896,972888033719361672),(1899,905319193217540233),(1900,69822679752751),(1901,896319142197739652),(1905,139094731243552),(1908,1053967671761666148),(1910,8191327264457341788313),(1914,8412688192243150422153),(1920,1139539363417530501),(1922,114905475416096),(1923,436896998315434013),(1924,79792941346134117385961476),(1925,10256772556582583205911),(1932,71335183677961896250147016),(1937,1139523416405287045),(1952,7084387463660657369152),(1955,3837386685926861209608),(1956,9335119983066211582004),(1962,12215296054),(1964,842260552030036108),(1970,16980418653),(1971,8523595835),(1976,4686026994657910317094),(1977,572013784035156041),(1987,572013783833829449),(1993,1135017064173068359),(2001,47833453600787),(2010,8449581680390435315910)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2480437 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3da2bec0511245 0x15542be85498a92 0x155609581e10dc2 0x3c8c0078385094d) (w 0xe160f085551c0e 0xe1407b8deb039d 0x381c791800f025a 0x6621c2c1e10aaa)) (q (w 0xe142bf88d30066 0x13e21c2c1e10aaa 0x1b840e780f70d4e 0x664039800f00ce) (w 0x3c71486e71c22 0x66403980310066 0x784372812d1c22 0x1b9c1c284e50256))) (q (q (w 0x3c1238b68894f 0xe1425385670aee 0x129c0e78548894f 0x1b84096838509ca) (w 0x4ae09581e10dce 0x232a1c2c17d0c09 0x129e0f0812b16ae 0x78425381f11195)) (q (w 0x381c11041f18256 0x2409581f103c2 0x1f8c617400983c2 0x119c232880d0e0a) (w 0x243ea832d0fba 0x4ae19383350666 0xccc00486cf1019 0x2cca004c12b066a)))) (q (q (q (w 0x15d4757412b8aea 0x1d8c38141e18aca 0x2e140f041f1992a 0x7c609c893503e2) (w 0x19e42d485c7076d 0x198a110c6790e06 0x4e41108eaf0d0e 0x3aba110c5a30b52)) (q (w 0x4ae09c85a30256 0xbfc46185210a6d 0x4e40f0812b06c6 0x134c25883690962) (w 0x23dc11081f08257 0x2302095c1390256 0xfbc04041398106 0x3254346882083e3))) (q (q (w 0x15d46144221970a 0xd8e38382ff8aca 0x14b43de4369970a 0xef41768ee90e9e) (w 0x22bc18d8e630216 0x1a2425e81f1112a 0x2ccc36482c70256 0x33c44b282790e3a)) (q (w 0x1c3464a85db037a 0x23cc4b0895b170a 0xda404f86ad0a42 0x91464e4279926a) (w 0x1f541088ee90b36 0x5c31f8b6d07ce 0x14cc0f08019001e 0x9e42a785650aea))))) (q (q (q (q (w 0x1ab4290851711e6 0x2e142698369013e 0x20e409c4279926a 0x9e64ad8279058f) (w 0x21cc44787e3072d 0xb1c1d48839150a 0x1c2a163c6810d12 0x2e141638621199a)) (q (w 0x7ec66685da858f 0x9e45c282c70a36 0x1b3c1508176858f 0x31345cb8c2b064e) (w 0x5de00b80190752 0x165c774859b18c1 0xf9c0bb89690dde 0x6400780170c7e))) (q (q (w 0x15e42ba853303c2 0x7ec47985db02f2 0x27c35685210a2e 0x24d45c282c709a6) (w 0x149a0bbc279010e 0xb1e043803d029e 0x133c01c81750a99 0x1c0c64982c70a2a)) (q (w 0x2e1417f808512d2 0x5d626989350442 0x22ec1a980431769 0x230c34b85150c46) (w 0x4dc09e81050256 0x3940ba83a91016 0x178c45b809509a6 0x24d411088c70c76)))) (q (q (q (w 0x2302021c09d0d5a 0x25940f280431072 0xbfc2ed81bd03f6 0x2e1413c808702ee) (w 0x22ec0598ad28087 0x15340d482870126 0x18ec61486710d6e 0x176c59987030bc6)) (q (w 0x88417f88c71186 0x1b7c49a803d170a 0x1c1a095c6af0d2e 0x1ec36741758ba2) (w 0x3c403830d16e2 0x176c0bc85790aea 0x1c9c0958b8502ea 0x5d60218c350e4a))) (q (q (w 0xa1c5b285e31dd1 0x14845cb88f31856 0x7844438c4d100e 0x5e42ba8533102e) (w 0x5de49a8b850bb6 0x6a4599854d100d 0x24c0bb85d11a12 0x1a5c357812b02ea)) (q (w 0x1c9c6c686df0dde 0x2e140218c350e4a 0x4ae0f88ee88087 0x10e02185cb0e0d) (w 0x5d6021851d0e15 0x34e462d812b1141 0xf9c1f185210a36 0x3c00b8eaf100e)))))) (q (q (q (q (q (w 0x1a1c3448c930032 0x168c28e8c9502ea 0x10e5c280430b4a 0x5c1f383e31141) (w 0x24d42d18019001e 0x3ba20bac687170a 0x1a1c3408b850d4a 0x5d43388bff02ef)) (q (w 0x201c1f180c682f3 0x7c600c800f002e 0x23ca110cb8507fe 0x168c0a08bdf160e) (w 0x6c58387da84f3 0x6400780171a72 0x5e4116822104f2 0x1a1c3388043170a))) (q (q (w 0xd8c0ba81770d12 0x1594381401b970a 0x6c38141758036 0x1af43068ee882ef) (w 0x34e4088863f0b2e 0x1abc0f0852f1a12 0x201c02187210a06 0xf9c1f083e51852)) (q (w 0x3c00c801707c6 0x5d400d8135110e 0x5e60bb8935170a 0x5c1f38b650255) (w 0x30ac3678019001e 0x4ae4438533172e 0x78409581f11a71 0x5e437786ed189a)))) (q (q (q (w 0x4d4614893502ee 0x4ae5c281750036 0x6c2d4871b076d 0x1b220bcc12b0b8e) (w 0xde20f0c6af0856 0x221c2d28eaf097a 0x7842238d39026a 0x16a42e3801b02f2)) (q (w 0x3c1f083e30256 0x30a440380170032 0x118c5c281750086 0x6e00d87030036) (w 0x1ad400d857502ed 0x8b41a78c2a8037 0x1a243388a930446 0x24ca021c687185e))) (q (q (w 0x1a6463781ff00ba 0x4ae1a3830b07aa 0x1a1c007838d0086 0x3ba40728ad68087) (w 0x153c2998817199a 0x245c69c870b12d6 0x10c1b286ad0616 0xa3c2c941358616)) (q (w 0x4d20bac31b0a0a 0x2422021c04312ba 0x39429f413581d6 0x1794339860282ef) (w 0x786185891682f3 0x19e422f85f118c1 0x886156850483e3 0x34e2021cb850085))))) (q (q (q (q (w 0x1b3447d84ad03e2 0x18fc31d859b03c2 0x7c618580430c72 0x3ba413cc6411a71) (w 0x7843668483095a 0x23e418580430c72 0x31c09542ad83e2 0x5c1f186410f66)) (q (w 0x1a1c6178019001e 0x10c0f888f9055a 0x1a1c13c8c2e8257 0x18e447c84770e16) (w 0x7c609588170086 0x18ec2cd81e111f5 0x205c64a81f10c7e 0x2cca021c0430256))) (q (q (w 0x10c5c286191822 0x157200dc01b01ee 0xd642114043845e 0x7c61a386cc8257) (w 0x258a00dc6a50035 0xbf213cc28d051e 0x38c439428d92ea 0x211446542ad81ca)) (q (w 0xbfe1d9843c858f 0xa4c0c8435381c6 0xd8e1a9833e8323 0x27ea1b2c56f1561) (w 0x185a1b4c8890622 0xde636f86e30df6 0x1e0423a8ac50575 0xede2b5809c872f)))) (q (q (q (w 0x2721ffc01b11fd 0x15b404e4385870a 0x24b400188988857 0x14542d08110888f) (w 0x11de3398dd888c7 0xf3421382e3025d 0x66404e42fb85f6 0x146c2b184e6894f)) (q (w 0x9a436144e58996 0xa3c191838084d3 0xc8e39c89b90e66 0x27215dc4750575) (w 0xe0607180eb0a76 0x17ea27ccb1b01ed 0x1e3c24d451d8a3e 0x149e2d280f68937))) (q (q (w 0x17341498bbb0e49 0x337c3f887e503ca 0xd62b982b9006a 0x170c09d849d1729) (w 0x1084254858901f6 0x1444264831f14ce 0x20c437183648277 0x193c7da8a9d0b4e)) (q (w 0x103428084010962 0x152c4c081ce86cb 0x3322206c92302c2 0x14ce1aa8cf51432) (w 0x1036491840d0035 0xa9a29bc6cf1245 0x1e3a29dc301068e 0xcbc12f8d491b92))))))) (q (q (q (q (q (q (w 0x10ba11bc6ef046e 0x1945ef425f8526 0xa4e48f8537181a 0x206c3728a5d0845) (w 0x13bc149886f04ce 0x22c2149c40d01ee 0x6c5ef808300ca 0xa4c00a8813162e)) (q (w 0x247c20680f70dde 0x16d444742938a6e 0xbbc54f42938526 0x17dc32f842285df) (w 0x2f5464a8922865f 0x103407b83a90dde 0x3da217c8870526 0x325229fc40d1792))) (q (q (w 0x10bc491868316ba 0x10be29f82930ca2 0x1204409896b162d 0x103407b842f061a) (w 0xeec09c832d0526 0x10366c48c068273 0x14da15fc26d057d 0x2c2c06d80ed081a)) (q (w 0x2745778ce312de 0x303409c888f10e6 0x39c4491413991aa 0x25fc14941398272) (w 0x20e0418139064e 0x1e3c0b5858319b1 0x1c47ac818f0126 0x114c24d413994c6)))) (q (q (q (w 0x97c53182db1e02 0x92c7ac81cf01ee 0x27c401800900e2 0x27a4408424b8106) (w 0x21e40ee886d08ae 0x20c43e8223048e 0x3d4521810e8527 0x1b6426081a706ae)) (q (w 0xfa426f8ae709b2 0x256c0258293006e 0x243be801d02fa 0x20c04f88031eb2) (w 0xde431887d0a9e 0x1bb439484fb0dd1 0xe243cb85ac8097 0x1df4006803701eb))) (q (q (w 0x200c7ac824b0012 0xde43e8083013e 0xa6c0da804b0125 0x23ac1c587970cda) (w 0x3c0401b86ef0752 0x3d64125800d0012 0x20c04f880310fa 0x7b44ad80f4806f)) (q (w 0x1df400680370332 0x21f47ac824b0012 0x36041809f1006 0x3407b896b0825) (w 0x2aea006c87d0106 0x256c1c5838902c6 0x30ac3b581cf01ee 0x1cc01880670066))))) (q (q (q (q (w 0x2443e877d001a 0x36041809f1006 0xde23484571c79 0x19bc0b385f907cd) (w 0xdc43e404b871e 0x3dc04980b1015e 0xde041809f039e 0x21f401b877d1855)) (q (w 0x20c04f88030012 0x325201bc09300da 0x19e43e829d011e 0xfa45af852302a1) (w 0x17c443a854f15ce 0x1df43a3819b179a 0x2403387d50542 0x27c4018a63001a))) (q (q (w 0x36b2033c87d0106 0x19c1c7816b031a 0x24c03580ab006e 0x27c401800910fa) (w 0x1efc3ea40378106 0xb0c03c82b90b76 0x337c14c87d480cf 0x3dc4ad806d8712)) (q (w 0x240438067039e 0x1ce041809f1006 0xe2c0e7895b01ed 0xdc042816300ce) (w 0x200c004887d00e6 0xde0068083013e 0x19e049895b05e1 0x1f5414e81951e91)))) (q (q (q (w 0x241c4800d19be 0x27c4018a63006e 0x21f2039c08310fa 0x23c03980798e06) (w 0xe2466f87d5053a 0x27c4018009001a 0x1e2039c87d0106 0x1e643e85810d0e)) (q (w 0x63a047c67910f9 0x1a9c02540ab870e 0x20c04f81cf01ee 0x1e461580ab011e) (w 0xdc5318195001a 0x1cc43e88030012 0x1b2039c083013e 0x73c07b80730756))) (q (q (w 0x20c04f88030012 0xa6c615406d801a 0x30aa039c3891c46 0x32542b686810096) (w 0x2403982df05ce 0x12e161809f1006 0x298c0ca8c510e09 0x3401b806d0096)) (q (w 0x20c43e809f1006 0x1a411f82c4801b 0x58201bc0850f1e 0xbac2ca400d801a) (w 0x21a443183bf0636 0x200c1e081d3003e 0x3c2a025c865013e 0x301c1ab81530ebe)))))) (q (q (q (q (q (w 0x218c1df831b027e 0x155c64a8879003e 0x21a4025854f0aa2 0x338c43e809f1006) (w 0x1b3c041800d10ca 0x2384682400d90fa 0x153c6508d048097 0x1b3c4c7804b192a)) (q (w 0x12e4878da7062a 0x68425e8f9309ed 0xd4400a8a8f04d6 0x1fa034c8e9103a) (w 0x1dec0348899106e 0x28ac00387650f0a 0x23a4111809f0452 0x350c6c5880c800f))) (q (q (w 0x82410583551132 0x1c49d872b0ca2 0x23a468280078602 0x27404f804b103a) (w 0x338c4ba83151806 0x3dc4c1890f1b4e 0x184a025c08300a2 0xbba034c63d1a7e)) (q (w 0x1a43e2804f0f82 0x350c00a87eb0dca 0xcf411286ce80d3 0x33dc07b406d862e) (w 0x25c22a870080e7 0x1c3406f86cf01c2 0x1b6c29c896f00e6 0x1c1a03cc313175e)))) (q (q (q (w 0x12f42cf87b90df2 0x1cc38683dd097e 0x1b3c6d380e080ff 0x2c2c03f807907be) (w 0x162449a8baf04ae 0x72444a407980e6 0x1df44e7407f92d6 0xeec440880b0012)) (q (w 0x1e44ff4085813a 0x1b40258c03010a 0x19fc01b406d8106 0x1f7412f810700ce) (w 0x202c0ce80090ff2 0x3201bc09d1102 0xea4478406780da 0x19c3778cab0e4a))) (q (q (w 0x20c601809d00e6 0x19e006804b0b12 0x162437783a90e49 0x2c2a036c8b301ee) (w 0x22645d780799a02 0xff40288da700da 0x1b6474804b0106 0x298c03881390331)) (q (w 0x3dc3fc825f101a 0x21602882b90012 0x2074601809d00da 0x12c4598083013e) (w 0x272025c00d00ce 0x27c40e8c03010a 0x1c07b40678106 0x3d9c6718da7121e))))) (q (q (q (q (w 0x22cc18a89751306 0x34601809d00ce 0x20c04f881d0096 0x157c00a400791d2) (w 0x1e2033c6ef0752 0x19c44c406d99c6 0x3414459800900da 0xff40288da701ee)) (q (w 0x27c40e88e9000e 0x20c0068c03013a 0x263467e40078096 0x29fc00a4009867a) (w 0x894397875d021a 0x1bbc07983510012 0x369c1fe809f00e6 0xf6c68a801480cf))) (q (q (w 0x1cc37780f300ce 0x19e0418ce3013e 0x1a203cc1c71dc5 0x153c5768a8f0452) (w 0x13f407d8a450e0e 0x5411b84ef14fe 0x3cc1a88c03013a 0x20c04f80730dde)) (q (w 0x12c111807900ce 0x1e7a034c007001a 0x31641a08add117a 0x397452289c680f3) (w 0x98c02640859a86 0x29fc07d8085028e 0x17040de8015046e 0x1a44ba87070a9e)))) (q (q (q (w 0x27c37780f300ce 0x1cc0258c03013a 0x136041800d000e 0x129472581811129) (w 0x170423885c30a9e 0x243d3807d038e 0xc5c442877d0e5e 0xcf45858cdb0622)) (q (w 0x300c04e83fd1b4e 0x2458580368013 0x12c60183bb12ea 0x20c006800700e6) (w 0x1b3c0034009809a 0xff4036807e806f 0x2382025c0831b4e 0x8b40258ca11eca))) (q (q (w 0x1c0268009006e 0xcf2004c083001a 0x361fe8da71b12 0xde49c81e7178d) (w 0x622025c45f1061 0xdba026c0e5039a 0x19e1928b4305aa 0x6140c4806102b1)) (q (w 0x3b406d896280d3 0x1ce19a821280db 0x1f940d484950125 0x1cc4068071032e) (w 0x1ab203fc2b9108a 0x216041809f0012 0x1fa4403857b0f69 0x15a43448702811f)))))))) (q (q (q (q (q (q (q (w 0x20c096808f811e 0x12540f24097813e 0x272055c0710fca 0x2ba44c080af8822) (w 0x1cc055880c81c3 0x15cc07088b30572 0x27404f80831302 0x23a468540ab95d2)) (q (w 0x4b407b80ab011e 0x35a047c09f0106 0x25c47489750452 0x7941d580348157) (w 0x137403a880d0fca 0x15cc05588b30572 0x27404f8083025a 0x2604047809715d2))) (q (q (w 0x24ea01ac0971276 0x2ba404e809f1ce2 0xf040e18c0680eb 0x23a44c7898d077e) (w 0x38e407389810036 0x3da01ac03500ea 0x1cc42640758b46 0xd12039c2b90fca)) (q (w 0x2740718189055e 0x7642a7857f078e 0x20c00d8097192a 0x272047c035013e) (w 0x7d403f409795d2 0x20c2b9812d00e6 0x39c0ea4073813e 0xd8c111892d02aa)))) (q (q (q (w 0x22cc18a89751306 0x17f41b288ff00e6 0x25c474809f0106 0x260401a808f1a5a) (w 0x1b6458080bc80e7 0x348468684f705a6 0x23fc155863f11d2 0x20c01a898106ca)) (q (w 0x1fe039808f013e 0x40c1a2840d0779 0x23a403f81330262 0x23c03982ab1a5a) (w 0x1fe2b9843c80e7 0x24b420c80730861 0x23fc04b863f00fe 0x20c01a898106ca))) (q (q (w 0x2262039c08f013e 0x27c041892706b6 0xcbc07b807f125a 0xd9404b808f00e6) (w 0x27c04180351302 0x3744140407387d2 0xd427588d30996 0x27c04189810ae6)) (q (w 0x306201ac073012e 0x13bc211407385a2 0xa5203fc0150fce 0x6c465408f9c16) (w 0x2ae04188c0812f 0x20a028c0510105 0x323401640d78826 0x38632781de805b))))) (q (q (q (q (w 0x204207ac39b1bc9 0xc043ba4103861a 0x4364b287ec820f 0x29c2087c3471265) (w 0x91407741338ca2 0x4e632882a281df 0xaea09fc30d02bd 0x133466e415397de)) (q (w 0x57e1c981d682ab 0x14ba0b0c4bf0bbd 0xfc33e41858a42 0x6362f4828a8313) (w 0x1320c7c6fd08ed 0x28d43b9404d8ab2 0x11e1768046832b 0x8620ccc07f0985))) (q (q (w 0xc340a7419b88be 0x67628889a6829f 0x3da0d3c6ef01ed 0xdcc07b41b58dda) (w 0x7261d480f68387 0x3da0e7c71f01ed 0x1a9c07b40898112 0x75e35780f683ab)) (q (w 0x3da0efc39f01ed 0x16ac07b41e58732 0x7b61d880f683cf 0x3da0fac3af01ed) (w 0xe8c07b42138742 0x8de1d680f68433 0x3da11fc3ab01ed 0x16a407b424b8d62)))) (q (q (q (w 0x9ae39380f684bf 0x3da140c72301ed 0x1c8407b428b8e4a 0xa4e38685b281ef) (w 0x16c201dc70d0075 0x1c341dc42958e1a 0x59e0b3809c8537 0x2720b4c1690139)) (q (w 0x5ac04e416382c6 0xa762c0809c82d7 0x272151c57f0139 0x7cc04e41ef83de) (w 0x1c6038809c83e7 0x272035c06b0139 0x159c04e41e383c6 0x64e0c9809c8557))) (q (q (w 0x1da04ec1970139 0x5f403d407782fa 0x65e0be820080f7 0x2220bec17d0405) (w 0xa02100c6970d36 0x27a46a2420383ae 0xae61a3808a855f 0x24a15dcb011185)) (q (w 0x396c46142c384be 0x30a2168c4170842 0xa5216ac29d0856 0xb6e28482958372) (w 0x13fa16fcafd1139 0xecc27642ed8fa2 0xbc60e4828085df 0x292a186c3b713c5)))))) (q (q (q (q (q (w 0x3ec326432f863e 0x146401e435b8b12 0x149c0ce897286c7 0x676264850f036a) (w 0x1c521b9c0890ea9 0xe0e37d838318ce 0xb121c3c31f18e9 0x77435f822308ea)) (q (w 0x1c2c2a7848b053a 0x21b443c845708da 0xe6643488731856 0x2b8414ec29d0e15) (w 0x7c21cfc01b0d0e 0x12e20f8c47508fe 0x1a243c182c50162 0xc2c0c08223045a))) (q (q (w 0x2c600d839f068e 0xe7e5118b2b0539 0x120c058859b1dd2 0x223c1cd84a08163) (w 0x235400d87e30042 0x247c62d829d03e2 0x120c1cc80b1110e 0x23d4343839e8163)) (q (w 0x120c1cc80b11a72 0x7c61a385348163 0x2c6214ec3471591 0xfbc32087050ce2) (w 0x2a1472b8ee91a72 0x2c647c84830162 0xf3424781ad0535 0x320c72983d50692)))) (q (q (q (w 0x7bc1ea43998616 0x3c4075841c873f 0x23d4185839910da 0x26cc4b788888743) (w 0xea621587068747 0x203c0598a091785 0xeae1dd8a1b0126 0x21c17384b91381)) (q (w 0x6b41d485590756 0x6c22e83a3079a 0x23d41d0830b068e 0xe8624180b111f6) (w 0xe861d0839910d9 0x10dc111830507a9 0xe6443c830b03ba 0xea400d85591942))) (q (q (w 0x2f7c1d080b10906 0x17fc0f98192860b 0x300c1d4419382d6 0x8d448f43a38036) (w 0x1c1433886890746 0x120c05883a1060a 0x8d6185839e8163 0xc16144839b19b5)) (q (w 0xe86382867118bd 0xe8e2b48c21155d 0x24a21d0c22d0741 0x225437d80030896) (w 0x2064144839b115e 0x23e42f788e10042 0x9a21d4c01b0162 0x1a0400987fd084a))))) (q (q (q (q (w 0x3fa1d5c01b0bde 0xeac05884d30752 0x84182880e81ff 0x8b41d0817f119e) (w 0x3fe058801b01fe 0x1b3a182c90b1a3d 0xfb423d40ff81fe 0x18e33a855b00c6)) (q (w 0x1c1c2b484570e09 0x310403184588743 0x14144458751051e 0xc446998c9b1ece) (w 0x394400187d3056a 0x158427f82a317a2 0x3c00c870707ae 0x166c33c8d39002e))) (q (q (w 0x1b3c00d87050d0e 0x33ec05880ff0742 0x232462640b18162 0xe8207fceaf0006) (w 0xa54533428f8042 0xa3c62740b98172 0xc728839b17a2 0x15841eb80b91d5e)) (q (w 0x5c007801909fe 0x15ec15187050cf2 0x2c400d8cfb0e0e 0x3fe07f801a851f) (w 0x14340dd81af07a1 0xc2c12d8093024e 0x192421388c911ae 0xf8422d80ff06b2)))) (q (q (q (w 0xf94233856107c6 0x1a1c14e40ff8162 0x3a14ec4ab052b 0xa5618f8493052a) (w 0xa542558b85001d 0x6207fc0b101fe 0xa560588b85053a 0x2c45c2829d002d)) (q (w 0x142a07fc29501fe 0x49c0058121082a 0x21ec3c685250c9a 0x109c35d86b9072a) (w 0x25ac18f801b025e 0x1c1422e828f0162 0x3fc38385410a86 0x53c46e80928243))) (q (q (w 0x3c141ca41278616 0x26641e88525037a 0x1c1c2a7896b0036 0x6b41ea412f8616) (w 0x24a097c30b025e 0x49c286812f029e 0x2c44b5831f04ca 0x1c1c2a08543051e)) (q (w 0x87207fc12101fe 0x35ec22641218792 0x284c0494127888a 0x38aa097c4b50d82) (w 0x4bc1ca85251436 0x3fc1ac870505f6 0x2c44b5831f0036 0x2d1c04940ff851e))))))) (q (q (q (q (q (q (w 0x4ba0a7c42708d6 0x53c3658439021e 0xf541e681ad063e 0x1c1407f80b10616) (w 0x23415081708163 0x6e40d840ff88d2 0x1a1c25786c8825f 0x5c2b082b8829f)) (q (w 0x53c47c800f0b4e 0x86449c82130126 0x2c404481c30502 0x53c2a08706829f) (w 0x2c404481c301ee 0x69c0ef828a829f 0x6c60d380f682e3 0x9aa0dcc8071851))) (q (q (w 0x99c13e421d83ae 0x12dc02e428f868e 0x304a14ac6cb050a 0x3dc14085c70376) (w 0x270214ec3470386 0x24a150c6550962 0xf5215cc2190426 0x1a545f742fb83ee)) (q (w 0x2ab46054395848a 0xeb628d89dc8753 0xec10b80550571 0x31bc21d43af85ce) (w 0x13c1d683a88763 0xea61428b550f16 0x122400d8395069d 0x2c1c47f43ad8cca)))) (q (q (q (w 0xdd404f88ca8773 0x5c1f285848793 0x158c28d800f0032 0x6600d8c96801f) (w 0x1fda1edc4890ac6 0x29b21eec3db068e 0x143c2648ef5014a 0xf741a382a10846)) (q (w 0xf761ed8677075a 0x1b8459a8dfb08cd 0x1b2a1edc3db07ba 0xc2c15081950b96) (w 0xeb41ed832b068e 0xdfc0178294832b 0xe5434a83a9050a 0x161c2e784690876))) (q (q (w 0xc2c15082fb0d96 0x6541d684890036 0x6561d682a0805f 0x24ec47f80e51c75) (w 0xd1c0174395903a 0x6c1dc893a805f 0xa521d4c02f0ce2 0x19441228bdb137e)) (q (w 0xa561d683a90616 0x19c46e88bb31275 0xce414a8bdf0ac6 0xbe1c6801b005e) (w 0x158c1558b2b1245 0x87463742958a9e 0x69c178421d8b92 0x149c0da80cc85e3))))) (q (q (q (q (w 0x9642628108819b 0x8bc3e487770e66 0x2ffc10582d30d46 0x24b41818419050e) (w 0xa7401c85e3019a 0x19c400d88e911fe 0x122434a86570cca 0x24400d893b0036)) (q (w 0x6d407b41098ac6 0xfbc65e42598a4e 0x23fc49d89230c82 0x153c00d81090753) (w 0xa5443e41098ce2 0x6c1d682959ba2 0x158c49143b98212 0xf6e084801b1ba2))) (q (q (w 0x6945be82cb00dd 0xfac5248b61050e 0x106401380dd1cc6 0x24b457684bd15ce) (w 0x96447488ff1132 0x150415584090362 0xee42a7801b0a5a 0x19dc244801907b6)) (q (w 0x84c10e40278212 0x1954013406f98de 0x44428082c681bb 0xabc12f826b12ca) (w 0xf4063801b0962 0xa7401384b10d96 0xae412f826a8213 0x1b2c084830f1272)))) (q (q (q (w 0x37601384b101ba 0x372084c1cb0765 0x122400c40dd84b2 0x393200cc0dd0cca) (w 0x21f440e81a5897a 0x204a0d8c54f125a 0x6c45ef888f158e 0x232c037817108c6)) (q (w 0x158c00d83ad0962 0x642a081850556 0x211406e81d7004e 0x642a08563030a) (w 0x6c01380dd03ae 0x1be04f80828033 0x2bb44964083849e 0x12c4637846301bb))) (q (q (w 0x153c00d82ab01ca 0x37607280dc8363 0x3ec1c886e10a0d 0x6f470181371166) (w 0xb8406e851508c6 0xeb443e81b105ce 0x150c2a285410036 0x153c15580e50962)) (q (w 0x6c1e4881d0542 0x158c00d89230032 0xbc595887c8363 0x6c0d889230792) (w 0xaac2b180190a9e 0x232c01782948363 0x153c00d83a900a2 0x8762b180190ce2)))))) (q (q (q (q (q (w 0x232c10e81fd06e1 0x158c02885410036 0x34220d8c1b10032 0x43e02d809b021e) (w 0xd1c3aa812b0c65 0x8762878ab48257 0x24b2127c047077d 0x18041f4824f043a)) (q (w 0x23fc320812b0bc6 0xfa410e412b8036 0x178c1818601125a 0x3a743a5421d8c82) (w 0xefc1e08b1105d6 0x874425424f8a66 0x4ac128824f1132 0x23fc32088e91196))) (q (q (w 0x26d443e412b8036 0x19041d9812b005e 0x19c42a788ff0752 0x374449d80910032) (w 0x12240d88c970cca 0x1994150402f8036 0x6c24481b1192e 0x18ec572412b805e)) (q (w 0x16c22783e9021e 0x35c32a85010962 0x374449d812b1196 0x6c33880190362) (w 0x2ba41ba402f805e 0x232c06b83b3005e 0x640d88dd10256 0x43e362802f8036)))) (q (q (q (w 0x325c212834712be 0x4ae00d856f0ac6 0x4ac46583471389 0x158c64b8425005e) (w 0x1352095c01b0ade 0x137c25f84c10086 0xea432083ef09b2 0xbc2a7832f11fe)) (q (w 0x4ac49185fd11d2 0x78447f41b18036 0x35c4658385086e 0x248c0d88089084a) (w 0x23a4017854f0256 0x1b0a095c01b0bfa 0x6c601784b10caa 0x2072093cb81024d))) (q (q (w 0x376290851501ba 0x105c06e8655024d 0xe140d8869704a6 0x4ac00d85fd0a9e) (w 0x44206ec4d30962 0xb1c06b82cf0a4e 0xf40f0801b1196 0x17f40178655024e)) (q (w 0x11a42c384b10256 0x6c26980dd08be 0x14840f082c681bb 0x6c01784d301ba) (w 0x72c04d881c81bb 0x133444f4127837a 0xecc08f41b18dce 0x26042c481bd0a02))))) (q (q (q (q (w 0x394c4598f670782 0x2a8404d411f903a 0x8e460f411f823e 0x47c09383c0843b) (w 0x372c253411f81ae 0xecc0d884eb024f 0x6f440e89810396 0x6c606b811f0782)) (q (w 0xd9c6a388db1165 0x8e61a787ef002a 0x95433082a90521 0x2bc42828c9b190a) (w 0x1d2c3bb877f0e92 0x226476c8e9d0e72 0x6f405181b10472 0x23fc49d80d70782))) (q (q (w 0x4ea08fc3bf023e 0x20a1c5110286 0x66d189b11c42 0x47a0d8c2a3163d) (w 0x186c13740018002 0x31046bc85c50ea6 0x8e6541873d0f46 0x1f42127c3b50e11)) (q (w 0x25ec0bf426f8282 0xbba148c01b01ae 0x23a408c4127824e 0x1f8c4ac411990fa) (w 0x2264189810b1db2 0xefc17480a30046 0x2d4496805b0782 0xd440e864111fe)))) (q (q (q (w 0xa5643e863b0776 0x99c72f80550045 0xa7619083bf05d2 0x11c7c3859912b1) (w 0xaa404d88fe8553 0x28c14e85e31aba 0x22cc1e083bf037a 0x123444c80150232)) (q (w 0xd440e88e9052a 0x4148893b10fa 0x1a7c05e400181ae 0x28e2f18303050e) (w 0x9cc47e81f30795 0x28dc6ef830901f6 0x20741c9832d13f6 0x2e6205ec6f50736))) (q (q (w 0x8a46358ba71912 0xc5444581a3067a 0x28c49680bd1166 0xd441cd881d1a5a) (w 0x37cc00088cb11d2 0x1cc2051c93b0bc6 0xd4c3a88dcf07da 0x178c6f98bb5008a)) (q (w 0x129a05ec4ef0626 0xecc28781f71c32 0x9ce580892c8233 0x34b45158735017a) (w 0x178c6f9892311d2 0xc4c19e822912de 0xc1c640bd9276 0x1f1c6e584e88523))))))))) (q (q (q (q (q (q (q (q (w 0x144c58e86dd0126 0x2074148892d0992 0x88c4f888b3017a 0xc4c4b7898f067a) (w 0x232c47480a31132 0x248c214893b0002 0x24c77a85468147 0x13242898b1d0dba)) (q (w 0xa4449640bd88ea 0x263c19e8223017a 0x232c1cd88990626 0x31205ec93b0002) (w 0xc5419f833d15fa 0x295c44c8b3b1166 0x446588e9125a 0x28c05e881d1276))) (q (q (w 0x2e9a148c4291246 0x2eaa0d1c88b0346 0x4c438984310dee 0x27fc1ab875105a6) (w 0x2cec44c8101174e 0x46454081a31166 0x4465833f01c6 0x8a439d8799083e)) (q (w 0x248c05e881d1a5a 0x23a449d82310852 0x2f6051829109de 0xc4c4598b3b1131) (w 0x2f419e4131862a 0x446580a30262 0x27c40b688b28147 0x7bc44c84750796)))) (q (q (q (w 0x3c419d839b045a 0xfbc6b8881d1ace 0x232c47480a310a2 0x2072051c93b0002) (w 0x2f623a8c2316aa 0x22ca0b6cb5511fd 0x106a062c93f018a 0x22642f186250006)) (q (w 0x23fc51f8a3904ca 0x27fc44c41a384a2 0x68c0f183cb073a 0x23fc32a827d04a2) (w 0x68e11684750446 0x129c1e5806b0189 0x23a40d183b303ee 0xcfc05e892308ea))) (q (q (w 0x2f611688ff0446 0x203419a81670bfd 0x1ac038893f0f5a 0x39ac3cc80bc818b) (w 0xcfc0b6881d01c6 0x11d4114822311d2 0x68a05ec8cb045a 0x20741e58c6f0042)) (q (w 0x57c1c982630f32 0x22cc44c873b0736 0x2f418a83130632 0x8b4118822908ea) (w 0x207205ec8cb11d2 0xa455b831305b2 0x232c05180bd067a 0x1e32051c93b0002))))) (q (q (q (q (w 0x53407d8b2504a2 0x1214001892d0a32 0x2f61cd889900b6 0xe4c0a6ca571131) (w 0x98c0688dde82bf 0x30c50d40d1865a 0xcd40b3838a8187 0x23f474088b282db)) (q (w 0x68e1cd881d1c06 0xa02038c071094d 0x96421142658112 0xd443e42918116) (w 0x27c1d080aa852b 0xa5601a82950776 0x6a410389690515 0x129c04e850f15f2))) (q (q (w 0x22645808ae9125a 0x1b841888707023e 0x1b9c2738325064e 0x390c46984031b96) (w 0x2ac096832b0fe2 0xa5419483bb013e 0x2ac0ec8108823f 0x47c1e083bb013e)) (q (w 0x47e2b182dc8213 0xdf20ecc5270515 0xa564b181590dfe 0x3072031c49f00c5) (w 0x2a4443e429d8656 0xd2a155c0350553 0x97c77642cb8212 0x93414e42d98a2e)))) (q (q (q (w 0xc2c077424d8dca 0x70c15c826485bb 0x77c0d3828085c3 0x4460fe811085df) (w 0xb0415e803100ed 0x19e41a382688063 0x109422f88cb0036 0x220a03bc6370002)) (q (w 0x232c00d80031096 0x1de00080771186 0xca41958e210f89 0xc0e0fa836c8583) (w 0xdba160c2c10691 0x2dd2187c1a70392 0x7cc04941ff83fe 0x7cc17a8cc08633))) (q (q (w 0x19a17ac4f103c6 0xb82033c1df034e 0xca604486cb096e 0x58e2ff81630125) (w 0x11f2039c0730705 0xcae1358281036a 0x30ca0e7c1cf0bb5 0x33fc43c433b84aa)) (q (w 0xd2e27c88190582 0xb5e1a582d71129 0xd2e3828cfb0b35 0x247a16bc2d7123e) (w 0x3ba440c8cfb1846 0x11d42298693073e 0xb0443c83130e0a 0xa2406488ae86e3)))))) (q (q (q (q (q (w 0x6c160887911c2 0x23ea1c8c37105ae 0x247c1c082a3163e 0xe4440c8c23067e) (w 0xc4c001892906e2 0xb5c1dd82c110f2 0x25b467743718036 0x22544d981f303c6)) (q (w 0x5042cd437186e2 0x2e5c494891f0a26 0x20641cd88950006 0x6c16b83710042) (w 0xb0443c88e10e0a 0x6c1a580088283 0x24ec0a088c70582 0xecc28d81268283))) (q (q (w 0x7dc0f28b56824f 0xc2c1a383288583 0xca60fb8e2a85af 0xdb407d82511a41) (w 0x69c19681c9061e 0x47608e819c861f 0x35f20c2c25f0309 0x72404c432d83be)) (q (w 0x7261c382e08133 0x8ca101c23f0405 0x179c2c5872d0ede 0x18243008cb1004a) (w 0x961f786411c76 0xecc16785d3024d 0x8ce0fa826a824f 0x962046c08d0309)))) (q (q (q (w 0x276c0cb418583aa 0x6e42b1812f0bb2 0x13242878913030a 0x8ca097c527033a) (w 0x1d42ea419783ae 0x200400cc0190122 0x3e2b7800e833b 0x174a119c2f10519)) (q (w 0x80468488ff023e 0x47e00d81d503ae 0xc0a146c6610d45 0x99c3aa426384c6) (w 0x22404682ae8607 0x69c131434b8962 0x4960f6812484c7 0x8443b084090121))) (q (q (w 0x84647f86410402 0x14842588019122d 0x24b410880198602 0x15e68480568423) (w 0x27c35982110155 0x7ec62342118156 0x24c01c82d883f7 0x9640fd81d70112)) (q (w 0x84428b85270032 0x27c3598141012e 0x21f20fdc0970156 0x1b940c542118fc6) (w 0x8041a3808b0bc2 0xfbc21180810386 0x62e49684290c82 0x342425881d7055d))))) (q (q (q (q (w 0x148402d8a771b06 0x12440c588ff05b3 0x80421183028317 0x1d6a181c4291bfa) (w 0x16c063808d007a 0x7c116830311fe 0x1d0c464401f925a 0x108c0408267122a)) (q (w 0x23fa040c42907de 0xc94131808100ae 0x24b40c581a7003e 0x124200fc141012e) (w 0x145c2938b930f26 0x7c2778015036a 0x1acc0fd80ab0282 0x7e04b80ab013e))) (q (q (w 0x7a02bc25512c5 0x39044bc401f8036 0x70c04483470fee 0x49c00f40818812) (w 0x139c2e3819c811b 0xa0413586df04be 0x24c25b819c813f 0x27e04f823f046e)) (q (w 0xa1c351828d1849 0x9441b985e304ae 0x1f3c04f88b315e2 0x8c419f80db0e76) (w 0x108c1008b0b0452 0x23fc4748313125a 0x96401c8088813f 0x23400c809f019a)))) (q (q (q (w 0x7c28d814110fa 0x31e3f18140813f 0x27e0a08211013d 0x172412589bb01ed) (w 0x139c0a8800f1a12 0x7c28d8a351662 0xdec6768262801f 0x125a093c51b0766)) (q (w 0x260c5a9828701b6 0x88c1148231051e 0xbc41fc82fd0466 0x6408f88ff0846) (w 0x5408e81270602 0x7c0a088e91132 0x25c007809f0c4e 0xbc457e82fc8033))) (q (q (w 0x23444c8015023e 0x3c04f86270032 0x207400f80970282 0xbc12f85d4801f) (w 0x12c4044832f055e 0x25c155800e8033 0x10f472981b2811b 0x4b401a887d0766)) (q (w 0x27e04b801f001e 0xef417480470101 0x24b408488ff0846 0xf44cb844c808f) (w 0x140432a84b10032 0x4bc4968105008e 0x7c046809f0396 0x25c007812d0282))))))) (q (q (q (q (q (q (w 0x6434e887c8033 0x6c04b800f006a 0x660fb83d0801f 0xae200fc1d70541) (w 0x3a023c00f03fe 0x22ca007c047190e 0x11d400c404795fa 0x2360da81d88103)) (q (w 0x23fc1ca80431875 0x248c07288e90282 0x4a41b5409f903a 0x241438240db86da) (w 0x22432441058e0e 0x3ce0d380f2823b 0x3da08fc1c304c9 0x49e044811f0592))) (q (q (w 0x4a63828cfb1925 0xd32097c0b51185 0x20320c5cda31b26 0x2a44003419d809e) (w 0x21f20e5c8cb001e 0x7664748a91091a 0x20320fdc8e90919 0x5bc133853b122a)) (q (w 0x5427781a70112 0x76c0e3895882df 0xa1c1e083bf059a 0x88c0d041c78bc6) (w 0x18ec0e388ff0052 0x54548887d02de 0x72c26981d91132 0x232c0078141103a)))) (q (q (q (w 0x5be00788cb1302 0x27320d0c3f51979 0x5ba0e3c3f70462 0x155c012416f8d9e) (w 0x961f78161197a 0x22ca097c12f1175 0x226413389750132 0x134c11680650422)) (q (w 0x232c1e2800710fa 0x1960a0800f02de 0x266402803510c5 0xfea0b0c3e90419) (w 0x220e5c51f061a 0x766032800f02fe 0xefc2a782eb014d 0x221c3838af106ae))) (q (q (w 0xf5c22d846708de 0x3d54188824308ca 0x368c1a4834f1362 0x3c0ec82051906) (w 0x196a053c06502de 0x8fc16f41d9845a 0x4fc07b81bb0126 0x7640e18089023e)) (q (w 0x3c11681811176 0x5bc053886700ca 0xe8a0ecc0ab0282 0x7040e588bb0c82) (w 0x8b43818c930cf2 0xa8c433816f0282 0xfc4053806503b2 0x19e40dc40a7814e))))) (q (q (q (q (w 0x1c1c72b87050856 0x4d2032c0a700ca 0x38d2053cbff0ce2 0x2ffc300822307d2) (w 0x25ec03241358bc6 0x29ac10b41b9801e 0x113c1b184488383 0x76660180288397)) (q (w 0x5bc0dc87e310cd 0x3c1c01441db8282 0x10a400781db0ae2 0x1940b78867045a) (w 0x76e0dc81410c76 0x70c05a81270e0d 0x6e4465800f03b6 0x2d40dc83f0816b))) (q (q (w 0x8b455b8028816b 0x2842df41db8c76 0x1d043dc80490b3e 0x89c12a80048143) (w 0x1b64050872f0f5e 0x6fc40a84db18b2 0x220c1fa83f7027a 0x73445b8c5313a2)) (q (w 0x202407285590c76 0x40c3338ce4800b 0x28e4049821d1b8e 0x19540dc812513d2) (w 0x2de41928263034e 0x219c2ac80e5000a 0x2d4404800f03b6 0x5040b780650852)))) (q (q (q (w 0x4a405540058372 0x232c0dc8005024b 0xc6c15d40058372 0xb8c441889d0c6a) (w 0x6ec04981f5047e 0x70c08f813f01ee 0x2d440480050112 0x11040a040058372)) (q (w 0x22dc032816f001e 0x4940dc80051176 0x160dc88cb0372 0x19659880a50509) (w 0x12052c3a110e5 0x95c4c940b589f2 0x32c5a98253017e 0x32e33984190bc6))) (q (q (w 0xf4414581af0631 0x387208fc1e50406 0xa2092c0f30fc6 0x49405383450702) (w 0xa631d83bb045a 0x1c1c382842b08ad 0x4960ea8c2a814f 0x2012014c029014d)) (q (w 0x3ce15b80f30fc6 0x2c3402f818d0645 0x3941fa817700d2 0x17e0e68559009a) (w 0x1a63628e090249 0x4f40df872f0141 0x2b7c613881518b2 0xe845ef82ad0ab2)))))) (q (q (q (q (q (w 0x21a45ff8227045e 0x3cc4318803039a 0x3c00280b50052 0x2fc05041258282) (w 0x27440bb813d07ee 0x156456f8c2701ca 0x242c09240bf839a 0x4dc21982ac824b)) (q (w 0xdac0f380fb1856 0x7540d7836101b6 0xbbc0b883d30d2e 0x18ec09281a703be) (w 0x3cc1858803039a 0x50400780b50052 0xa643cb4029800a 0x7cc1c4832b02c6))) (q (q (w 0x47c1e886e111be 0xadc06dc30b03ca 0x21f440e8afd1166 0x1400781410052) (w 0x7cc15c4029816a 0x83c24c827a81e7 0xf3415c82130166 0x19c46d1830b07aa)) (q (w 0xa40a0870500ce 0x3cc1ea4067800a 0x10fc27440f3879a 0x1b340eb82170886) (w 0xa5208fc6550d8a 0x49618d85e3031e 0x9aa09bc31b1769 0x794416413f95b6)))) (q (q (q (w 0xae40f183ce82df 0x5c607983091272 0x1845ff822700bd 0x39402680bf09be) (w 0xd32026ccaf0ab2 0xa14029805f853a 0xae409f40618caa 0x1a5c09b80950946)) (q (w 0x2fe0e68bdd024a 0x18c05f854f0419 0x8bc1f4806111fe 0x2ffc3008223044e) (w 0x18ec18588e90bc6 0x47c2668366824b 0xcec05f406180c2 0x19d40e681870056))) (q (q (w 0x60a05fc02b0ce6 0xacc021815901aa 0x154c1d389cd044e 0x24b426480bf0a9e) (w 0x18447f80cb0056 0x49433886750ce6 0xd4418d804d150a 0x207418588e9039a)) (q (w 0x126451c404382e2 0x5542288528809b 0x2b7c5428be7101a 0x19c4026406191fe) (w 0x6ac04980610206 0x1e841b7826307a6 0xc2c0d381df064a 0x10c0b788b2809b))))) (q (q (q (q (w 0x5c440e804d1132 0xa405a8005001e 0x30a014c14100ce 0x23fa021cd831272) (w 0x99410c89390392 0xc62026c0890386 0x10c0a8406183c6 0xf52021c05b063e)) (q (w 0xc2c36582e10176 0x140148089068e 0x19e23a839e8053 0xa4002847501e5) (w 0x2ee01486ce816b 0xfbc582883d11fd 0x11d42ac80f113a2 0x8f405040bf90fa))) (q (q (w 0x8a413b813d037e 0x3c44e88acd07de 0xc4c3ca81a5039a 0x68a050c8e90ab2) (w 0x28444c80c3834e 0x207400780050282 0x2ec43e8923017e 0x140078141016a)) (q (w 0xa4152400f8052 0x12603e80488143 0x3c05084f91039 0x7943d5407d800a) (w 0xa4002807d06ba 0x3c05080b510fa 0x54c3348396801f 0xae408680ad0166)))) (q (q (q (w 0x11d43d583d503ca 0xa4007800517de 0x3e6518348800b 0xa60da81e70515) (w 0x16f43a880571ee1 0x37c26a84d70db6 0x71c2f1831312ce 0x1f60a080050c76)) (q (w 0x1f42b88a2319f1 0x195402d81cb093a 0x28446fe83e91176 0x2ffc33886750ce6) (w 0x6c45b8141045a 0x2c9c5ff407d800a 0x232c03e80ab0546 0x140008141045a))) (q (q (w 0x21244c7814080fb 0x3d0203ec07d0736 0x99c19089851cbe 0xd1c06388830ae2) (w 0x23fa050c0050002 0x140a08181017a 0x13242898064815b 0x24b405689230136)) (q (w 0x3874001830b068e 0x2840f7839b0162 0x1f40028141045a 0x6c11a88ca80cb) (w 0x196002800100ca 0x504000865b1195 0x3ac03c407d800a 0x19cc3148705103a)))))))) (q (q (q (q (q (q (w 0x134c5ff86710cea 0x22a203cc63b045a 0xa8c19e82f7062a 0x2ffc33880a30e16) (w 0x1f40638e1d00f2 0x18ec0328005045a 0x1d645ab40798282 0x2bf44e688b307e6)) (q (w 0x248c1d985d311fe 0x23a41168313159a 0x387203ec1f70036 0x1acc465807d1732) (w 0x40a080790036 0x1c1a032c065000a 0x232c03b807985aa 0x11a03bc0050002))) (q (q (w 0x1dc0588e1d1676 0x1940028141018e 0x1965cc8898808f 0x68203bc0a710f9) (w 0x1da03ec5570cea 0x3440304047808e 0x50431d80a080ef 0x1b4c32e879e8137)) (q (w 0x18c19e8d3502f2 0x8b445b809b03b2 0x1400080470282 0x248c28f80428137) (w 0x18ec32080b111fe 0x1b2021c0050282 0xc5c1ec86750cba 0x359c0bc8d1f0da6)))) (q (q (q (w 0x8b4021898f068a 0x26c0028c030282 0x841ba4043808e 0x8440e406d916e) (w 0x18ec182409b91d2 0x10c036809b029e 0x40238141045a 0x2eac6bc4043800a)) (q (w 0x187c0ab878d10da 0xdf43d8866104a2 0x2bc47b38c9b0ea2 0x1bec18d85051116) (w 0x18ec43480470562 0x4433887d029e 0x10c002812d0282 0x1b41cd886280db))) (q (q (w 0x10c002800110ce 0x1564072842c80db 0x200c11780a5039a 0x10c43e804700da) (w 0x21f40a7865b0282 0x10c002800110ce 0xe3404b40438282 0x10c036c0050002)) (q (w 0x1acc15b81408143 0x11e05080470086 0x11c050c01b10f9 0x21c0be40438086) (w 0xf3472981ad0536 0xfc4021404787aa 0x21e11a80050002 0x395c382842b10e1))))) (q (q (q (q (w 0x21e043881d0e0e 0x32cc5fd82790705 0x33a052c6fb0636 0x1cdc4b1876702ba) (w 0x2bc43a88056814f 0x399a02bc6fb1966 0x34c2958e01036e 0x371c268816713f2)) (q (w 0xc9c384834d05aa 0x3a43388057113a 0xd4445b8bff02f2 0x1f42f180031186) (w 0x2b60a080050c76 0xc9c44e87510149 0x88c113822f069a 0x178c31d807d015a))) (q (q (w 0x140a08101116e 0x2fec1bc835a814b 0x394c44e40ad9ece 0x922059c2d1015a) (w 0x1f40748c3b0aa2 0x22ec32081dd07de 0x50400188c30166 0x2272059c0a5000a)) (q (w 0xd3437283270a6a 0xd641a380b30446 0x1400188c3014a 0x5045938134814b) (w 0x1d4416982388167 0x22747b38c9b15e2 0x25405983591ba6 0x129c0d481bd040e)))) (q (q (q (w 0xfa46e58641013a 0x6c426488a71176 0x4b405280ab0546 0x40400188c3116e) (w 0x3872052c0050282 0x21c05280b39906 0x10c00280011196 0x1e7432d8140814b)) (q (w 0x15c3a440b58086 0x3a40bc80b311d2 0x178c043807d0086 0x2d40a0863b000a) (w 0x1202bc0430f3a 0x29402b80430732 0xce40bf8bde80af 0x15e0218057078a))) (q (q (w 0xfc203ec4210159 0x10c00284d301ae 0x3940e68876810f 0x34e4171878c814b) (w 0x119422d8a1b0882 0xf541e683d708ce 0x38841858da31362 0x21c02b80430282)) (q (w 0x19c457a8bfe815b 0x87c0a787050dc2 0x10c0a080ad103a 0x21e02b80a5010e) (w 0x326c2c6888b181d 0x2b67b3831b0a0a 0xc27485130d8d 0x13fc00783e1069e)))))) (q (q (q (q (w 0x368c3688e211362 0x10c0438005150a 0x2ce37d8530801f 0x50c68382230315) (w 0xd5205ac4c90a22 0x3045d5831d04aa 0x88c6e38a1102f2 0x5d444e8327069a)) (q (w 0x2d445d80a900c6 0x22dc05585e30c76 0x5043a680031186 0x93a054c005039a) (w 0x227419387df1d12 0x4ec45d8063015a 0x230c26480a906b2 0x73402181410006))) (q (q (w 0x21c0558057001e 0x1400088cb116e 0x18c641888280c7 0x18e02180050002) (w 0x4b4641830b008d 0x10c02b8063000a 0xe34359400f801e 0x140078001012e)) (q (w 0x1a5c38c85d4808f 0x12c415080dd0a2a 0x365c36d84bf013e 0x6c18d8b01125a) (w 0x134c00286fb025a 0x1940a0863b0bc6 0x11c00d815b1166 0x404b830b05f6)))) (q (w 0xa6a02bc00f000a 0xeb421385db0376 0xa840f0887b07a6 0x56c18584b10d32) (w 0xc7 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15301861441),(1,69825498636343),(2,1867902),(3,1135023666410299457),(4,116560312934465),(6,14647097636781151371309),(7,15301615661),(8,129757741711553),(9,15638241382),(10,12282175574),(11,128657491853459),(12,869299193499090972),(13,2072672),(15,905329639718633568),(16,4685909880173521772569),(17,100617126215782),(18,267426484283631318524081225772),(19,1067474621144481888),(20,120410953203838),(21,3726571090403085459461),(22,16577765420),(23,15906611296),(24,71334150421572197374328861),(26,4362510361),(27,7969961819877162557576),(28,13423403111),(29,1076488965479981159),(30,14362927207),(31,15369789542),(33,15302295597),(35,15301189656),(36,1188989886124859396),(37,1044961022799683789),(38,1135013217425997896),(40,14228119617),(43,125351238475821),(44,8560194570494498078865),(46,900803498022609028),(47,138550613147780),(48,106114550341660),(49,7416460411873648230496),(50,138551417897014),(51,106113140097052),(52,5132034007547972086205591206215732),(53,79724055724060),(54,15302074464),(55,14227611673),(56,990879887877570588),(57,1416248416444935217364770615717800602465615876),(58,122610244370528),(59,58337681401427613747183644),(60,1139539361470611484),(61,918811848412078109),(62,7933005245046042615863),(63,1031434278112796774),(64,869299188129955868),(65,116558434132033),(66,1139527266038120513),(68,16040050790),(69,9076870068534930620518),(70,118210251702368),(71,125908377215129),(72,15906586668),(73,11678236816),(75,12885688384),(76,819754098429009974),(77,9297843630118472687645),(78,120956614967324),(80,12080382004),(81,1135032458946609205),(82,53332018438169),(83,1182062011298803646118465199213804002602065924),(85,14228652116),(87,16979329052),(88,139101173964902),(89,572011034249224247),(91,71939646457140629971198049),(92,65894390228326215200850017),(97,76169447903162097444757533),(98,9298028310691496427548),(100,314466088864848204929666752540),(102,968391031161602144),(104,855786745819947160),(107,125358553686081),(108,382836206574133256),(109,7121285454857947684892),(112,125907840344228),(119,1031434827734581401),(122,1044945077666242735),(123,135255903944830),(124,9076870068534930358374),(127,8080543201828076249133),(130,139101106339868),(131,15369633836),(132,12013019161),(133,47832447205407),(134,1062954526427062316),(135,1071984269495500896),(136,8191327260608715497568),(139,9076770979995400216723),(140,68916704777362242810937372),(142,1017931726775631974),(144,1108000968262574182),(147,9076793497438948999265),(148,139102516674624),(149,995351599520677933),(151,7084238831128320475200),(152,1135013215814983731),(153,15772459189),(155,31132275091037047171973124),(156,125906363637913),(160,1867876),(162,900820541056540744),(164,222855202075917003447540531204),(166,1135007167494397977),(167,16980123750),(173,12953542752),(175,76169447939224428897280025),(176,8117526769114196746309),(177,7121285483450418200604),(178,1044961021390094432),(179,102814740275228),(180,120406926319644),(181,120409073868828),(182,104466155200540),(185,120409073803309),(189,1062978720246538342),(191,16980287516),(192,3726679198787327926308),(194,129207045701728),(196,130857253314662),(200,7121298999196900917292),(201,8117553786866019745820),(202,8744752096969848430688),(203,122058073038974),(204,1108011415837794406),(205,8707858611020982779948),(206,1134996176808067209),(207,116561655931021),(209,76171403303101243012325405),(211,16577388670),(217,1135024766325030967),(218,16577650814),(224,8560149537797430116455),(225,16576921702),(226,129205368479907),(231,72241435226220261983371360),(232,1031434828539945062),(234,16040943742),(235,16040452222),(239,106115691372670),(240,129755862540384),(241,106113677910044),(243,122610245099646),(244,110511657197708),(245,106113677910112),(246,105015642677374),(247,106113677860892),(248,9076815967606719078455),(249,106113677795356),(251,106113677393948),(253,138542827626549),(254,106113677860960),(262,8117526769117149986913),(263,819750800901554279),(266,990902431893364832),(269,128654337433645),(272,4685963919520893870117),(288,15369281580),(294,9298203974170735714483),(297,60480052568134),(301,968384431071985766),(302,1017916331868324003),(304,11208515686),(305,100617260753022),(308,8781713156154846675041),(310,100067035111527),(311,9335043411976605949996),(312,900820541056557159),(313,1135024757532934169),(314,95668116070537),(324,12953542809),(328,609138438974981339362901147744),(329,1004422578033639551),(331,129205167022124),(335,609136625364710828609026965549),(336,130855374168160),(337,139103053717532),(338,16980287532),(339,1044931880841945132),(340,16911859756),(346,1017931727581364326),(348,106115691053182),(350,1062946280492531756),(351,584362711161498060632718368812),(352,869297540876206108),(353,1004398384079945824),(354,1062946280089681964),(355,138552693751960),(357,99516808699929),(359,88520954478620),(362,9335106465118758109212),(363,106111328632928),(364,110511187279968),(365,4990024949650259334720143267717217),(366,1031434828539928729),(374,76472675639919558419054636),(377,125908377215139),(378,106115153362972),(381,106114684026908),(383,118211794960412),(384,1450028),(387,887262458610425876),(391,56524034142825626179657801),(399,15638012006),(400,16577388646),(404,12952797212),(406,12953510014),(417,990910679573143714),(419,1908838),(421,905307646197547104),(425,7933059271195852218389),(428,16577650790),(430,1026922973178863641),(431,990910129817288800),(434,125908377215072),(436,64987142371189699713089587),(442,105563317854232),(445,972878136504164448),(447,125907236061286),(448,76467251603519573124653077),(450,128657692295196),(454,12953264224),(458,76170739251822745168289821),(461,12953510041),(464,139102516576308),(466,1108011416508915875),(469,139103590482022),(471,4848075321335953630440586065682535),(472,106114549809196),(475,121510733455388),(481,64987622018051469314842679),(496,108312768168068),(509,1053962173867958469),(511,13422559304),(519,954878033189175392),(528,118210990497894),(529,14362935495),(541,12953321516),(542,120960709206112),(547,1135024766056390753),(560,102266795630643),(562,120407396073604),(569,490949539156009030),(570,12953460780),(572,1071986467175661612),(579,9335115406340134608916),(582,36288246243381),(586,842269346982043692),(595,120957017620508),(596,7969961829224621981798),(598,14027432032),(600,14027399264),(601,8191327256760424734816),(603,14026940512),(604,941364485729419361),(605,1031442525658071142),(611,65965413987461547400737329301910863876),(624,1031445275242733732),(626,120410818682976),(633,1044961020786016300),(634,1031441426146426982),(639,117112149655684),(640,119311307448416),(647,119311441764448),(650,119311441666144),(651,119311441272928),(653,119311307055200),(654,968391031363149926),(656,119310501748832),(659,122609975935072),(666,74357498213433237096063031),(667,14227767340),(669,84121565839404),(695,121510330736736),(696,864775246866546742),(707,9298154428528259072029),(718,12913288357932669026334),(720,122610245099616),(745,990909029500059744),(746,999920078052524128),(747,1139494274245820440),(748,999920078052130912),(749,999920077515260000),(750,15369535532),(771,120410953392224),(782,11073413173),(788,116558433640501),(789,9076816018191502762116),(790,8707908091236946681888),(791,1031424930250555494),(792,129757741351014),(801,8781695138458540515430),(802,15368765484),(803,139103589679148),(805,102815276777516),(821,8818606645949653876780),(836,16980484140),(840,8560320691627646812204),(848,125909249630341),(850,16980336736),(853,9076829505347931750502),(857,10201333784),(871,2072620),(874,61026586763311),(907,986380137414033510),(919,1769950939722170372),(930,3350793),(936,8523620443),(940,3914978003120861800617744380665860),(948,8559861263434839941145),(950,12913288357932669026327),(956,454892702778204165),(963,15369044012),(970,454910295165779973),(975,1783483732595408962),(978,842269898281418796),(980,106115624075308),(981,12953567276),(984,69822948155427),(995,842269348592713772),(1003,864780198695960640),(1004,130857253134438),(1008,1135037413527871533),(1017,1108016365787439206),(1021,1071982619825324134),(1030,138549337931908),(1059,8560320693277451386924),(1060,100059115315228),(1062,990909026882699396),(1064,454910296507981849),(1077,990909028560691332),(1091,1053962173800874068),(1110,252559717467204741429085806596),(1116,9335119974268909715500),(1128,3691421718),(1153,70125815077932806009831520),(1156,9335115397541893799956),(1166,1139539913710674121),(1171,125908377067622),(1176,1139536614101950566),(1179,139103590187110),(1180,12953460894),(1183,106115691405456),(1188,106114617475174),(1201,32039854976030798694727684),(1203,30240126828564),(1205,2072805),(1206,106115691372688),(1207,3691421716),(1210,3959857188),(1212,1108014165824995506),(1214,129757741351057),(1215,15369412786),(1217,3959857172),(1218,127554490146961),(1229,70125667436400930001584260),(1230,120409074065540),(1233,38387933104198906747781140),(1236,35737349365785),(1259,11878793260),(1263,124809067012292),(1264,574473094970082794893888233608),(1271,108314177724548),(1272,314456719431473757373736460309),(1279,3691421734),(1293,106114550341785),(1297,16980475997),(1300,138550679347220),(1305,972888033585070176),(1310,1135007167360180249),(1315,108312969625746),(1318,9298113829601494147092),(1322,65289927305007551975219255),(1323,47832447229977),(1325,29139474128901),(1339,110511657263200),(1346,14228562004),(1347,1044961019913699491),(1348,32439150084116),(1352,1482796),(1357,1062978720045375689),(1358,129208187396292),(1361,74357018553099709329178777),(1362,1108011416508842086),(1365,1044961022799683717),(1367,139102919499972),(1372,1031441426146336871),(1379,30240126771225),(1387,454914145604149268),(1390,3837377677627759034388),(1392,3726679198787327926301),(1395,50583374045252),(1400,3959873574),(1408,47832447205401),(1412,163424709612943488351884935172),(1413,3691421732),(1418,74357571964423071751127220),(1422,118760209064081),(1424,29140413816857),(1432,8412688192243150037129),(1438,1751936541212688388),(1451,12953567392),(1456,47834460635158),(1458,139103590695093),(1459,129208187396260),(1460,15772459172),(1461,46732801359901),(1472,8560284664479895593158),(1473,9076793500193768792262),(1480,11207630898),(1481,9076798002144061104275),(1483,46732935602205),(1484,12953509984),(1490,972865490710356018),(1492,15053020599040051159106),(1505,414377898519330841),(1524,46733204037657),(1527,12148056108),(1528,8560320698775345209508),(1533,3959873558),(1537,53332018634781),(1542,14227865684),(1553,46732801359897),(1564,990912328639176863),(1565,3837377677628094578708),(1566,105014837387408),(1575,9335106465120168116248),(1580,53332421550100),(1585,69825498406943),(1586,100063745957947),(1591,106114550341728),(1596,59380608049219),(1599,869297544097849488),(1600,382836208453320729),(1603,12953567328),(1606,15906676780),(1607,1139541009933041716),(1610,16980418780),(1611,138554170360012),(1613,8523726907),(1625,549493036313698323),(1639,1058448727910678691),(1640,869297544366473360),(1652,1876149),(1653,125907034874022),(1666,240180317295729885812147503108),(1668,95668317397088),(1674,51682885673030),(1684,554003234286264358),(1687,130307497607301),(1704,954846687443263509),(1709,120960709206169),(1716,3557007379),(1733,1044961019443748997),(1747,5704687635),(1752,1031438677367636101),(1759,1108009767241474229),(1765,125357748953229),(1767,3837359656632179630088),(1768,15906676954),(1801,1135036311263821868),(1806,12214255644),(1827,869297544165146778),(1840,1031445275377049801),(1841,463922444504809545),(1853,128657693253660),(1854,1135035763789561884),(1860,9335106465120168443968),(1877,1053968221517553861),(1896,972888033719361672),(1899,905319193217540233),(1901,896319142197739652),(1923,436896998315434013),(1924,79792941346134117385961476),(1932,71335183677961896250147016),(1955,3837386685926861209608),(1971,8523595835),(1977,572013784035156041),(2001,47833453600787)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2480437 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1456e82210729 0xfbc32080e5025a 0x18c032814111fe 0xbec459804700ae) (w 0x25c0ad801b0616 0x3c02180050002 0x7ac1af829280af 0x19942e985d507f6)) (q (w 0x7840ca85010fc2 0x10c00284b10542 0x522031c00f0036 0x1ec41be853d01fa) (w 0xc6c58080b317f6 0x3c5cc40878df6 0x178c01580871132 0xbec45988e90282))) (q (q (w 0x23fc023815b0616 0x10c02b8a8500c6 0x6c0028001012e 0x10f4496402b801e) (w 0x11c18d812b1602 0x15c542815b1166 0x25c01581410036 0x10c00780050002)) (q (w 0x14000809700ca 0x6ca007c00f0036 0xc2015c8b30786 0x1eac21d81f9187a) (w 0x1c1c144819b00ce 0x9444f0827e8063 0x1a5c1298623082e 0x16c32a851908f2)))) (q (q (q (w 0x232c45d88c30d12 0x178c00280d7001e 0x228a021c1410c76 0x7041e640478512) (w 0x275c023805b0caa 0x1ca023c351001e 0x32cc5fd8c6304aa 0x2e5c5788c9b18ca)) (q (w 0x178c02180470df6 0xc00780d713ae 0x504002879506a2 0x96c47f40438626) (w 0x4bc0a7853b125a 0xc06b800f0086 0x88c3354043800a 0x2072023c70b05aa))) (q (q (w 0x308c02bc00f0d9e 0x2272021c3130086 0xb5414b8ad713e2 0x22dc38582bd0a9e) (w 0x2b84189800f1196 0x50400281810446 0x504570800f00ce 0x3c63c802480c7)) (q (w 0x15a012c1410c82 0x94338806310a2 0x35c4eb81410086 0x1c42021c00f000a) (w 0x1a5c31d82511a52 0x163c23c80230506 0x15c4344805b0caa 0x3c46588bb1106))))) (q (q (q (q (w 0x702011c0050282 0x2c43d5805b0caa 0x8c1cd88991112 0x2422011c00f000a) (w 0x3ac0528479008e 0x232c45d83750d12 0x11e00789d7000a 0x294031c2f51c39)) (q (w 0x275c011804700ae 0x10c007800501ae 0x15c45118ae68047 0xe6c70e40479196) (w 0xfbc0128671008e 0x121a012c14115c2 0x232c1ba868901d6 0x18c00780050282))) (q (q (w 0x10c0118ae1004a 0x140a080d7001e 0x9634480308047 0xaa4018c00f0d9d) (w 0x8e0118043801e 0x140a012c4750049 0x14da023cb8305b6 0x24b2011c00f0046)) (q (w 0x2442ea85a114ae 0x12c428081e1005e 0x22640078a9110fa 0x10f202bc01b1732) (w 0x88c0c882bd005e 0x38c1ae89670eb2 0x5043bc800f08ea 0x23a413981190626)))) (q (q (q (w 0x21f440e88990626 0x181c64b40638036 0x12b448140738036 0x2440bd40878ade) (w 0x143c043860700e6 0x18c1398347001e 0x2e6444c831300ae 0x3c548887d103a)) (q (w 0x404b838d0036 0xac44c4057800a 0x18e06284a68057 0x15c00280d7012d) (w 0x1acc5cc8a3c80e7 0x284039801b00da 0x27e38388fe810f 0x1eac338810d0875))) (q (q (w 0x30ec00d8223072a 0x3c0a0809f0c82 0x1b435980e500e6 0x4341ea409f8a9e) (w 0x2a65f784750f56 0x321c1d882e70541 0x1cc007809f015b 0x1a9445c80a8813f)) (q (w 0x27c56b80ad11fe 0x50403686b301ca 0x1b60078073010e 0xca403680571819) (w 0x1402b80d7012e 0x134c036c02300af 0x147c137834280e7 0xbb427540878546)))))) (q (q (q (q (q (w 0x1c40438dcb155e 0xa8c00781ef094e 0x1324598815080e3 0x21e0f788750a26) (w 0xc4c49685131749 0x2a4470e8003010e 0x14007805703de 0x8a043c81d00da)) (q (w 0x175c043805700e2 0x20741cd8073010e 0x2132038c00f0d9e 0x248a043c64b092a) (w 0x3c548409f80e6 0x59c04380928153 0x18c04e81e303e6 0x19643cf4063818a))) (q (q (w 0x18c7098e7a810f 0x11cc0434063801e 0x82c20b8603098e 0x22b428686410bce) (w 0x3ec07e858911fe 0x3d9c03e87510daa 0x1bec64d8af117f6 0x1cc1ac80631166)) (q (w 0x1de4001892d0992 0x21f400280570626 0x50404f88990152 0x18ec051406380e2) (w 0x21f4002806300e3 0x1ea2031c1410152 0xbd203bc39300ee 0x8a031c063001e)))) (q (q (q (w 0x8e031805702fe 0x8c46a817f11d2 0x4465402380e6 0x5fc0118063800a) (w 0x8e03980230156 0x2a41d0800f0551 0x1404d805680e7 0x8e02180310046)) (q (w 0x147447f86410145 0xc49680050282 0x504038800500ae 0x3c0128899000a) (w 0x232a007c0730046 0x8a007c00f0062 0x18a007c00f0736 0x3e036800f0062))) (q (q (w 0x600780010009 0xedc73040058bfa 0x2007c0010172 0x33a400040238c8a) (w 0xc6044808a804b 0x4c555824500bd 0x4e43e8001007e 0x662021c5351165)) (q (w 0x15e000832103a2 0x17e00080890fb1 0x2031c97d0001 0x1004000406d8ca6) (w 0x1ce122800080e3 0x203ec6810001 0x323400040878ca2 0x28e2f88000813f))))) (q (q (q (q (w 0x2054c5f30001 0x183c00040b18c2a 0x2d620580008167 0x205cc60b0001) (w 0x1a0c00040bb880e 0x2fe2028000817b 0x2063c2470001 0x184400040cb8476)) (q (w 0x35633b8000819f 0x206bc7870001 0x25fc00040dd9556 0x3a6279800081bf) (w 0x2002c005191d 0x25ac00040f3992a 0x4065b2800081fb 0x2081cdb10001))) (q (q (w 0x2a6c000410d9ba2 0x47e67580008233 0x2092c6ab0001 0x2d9c000412b9d56) (w 0x4d678c8000825f 0x209dc5dd0001 0x34bc0004107820e 0x4fe3188000827b)) (q (w 0x20a0ca870001 0x13d400041438976 0xfe01f80008293 0x20a8c7fb0001) (w 0x2a740004153926e 0x55e55c800082ab 0x20accd8b0001 0x18bc000415d8d42)))) (q (q (q (w 0x5c6270800082df 0x2099c1330001 0x2a94000417597e2 0x3be077800082ef) (w 0x20bcc2f30001 0x4e4000417b86fe 0x5f61d280008273 0x20c0c6910001)) (q (w 0xb400041838312 0x61e3238000805b 0x20c4c91d0001 0x594000418b8482) (w 0x636423800082cb 0x2047c08f0001 0x2da4000418f924e 0x4600880008323))) (q (q (w 0x203fc07f0001 0xd9400041959262 0x12e02580008333 0x2070c0e10001) (w 0xeac000419b849a 0x616e80008343 0x24b445983590c55 0x4c01f80030192)) (q (w 0x620d2c0b50996 0xd4c015892d02be 0x207444c8313067e 0x69400980198616) (w 0xd1c0ba80cf0292 0x8c5908899007e 0x4c44c8313103a 0x55473e820c8057))))))) (q (q (q (q (q (q (w 0xad40be8335148e 0xd6400785351166 0x134c001892d0992 0x62007c347007e) (w 0x2c8444c800f0332 0x2264189881d0056 0x30e45ab400f8026 0x24c089814b09c6)) (q (w 0x98402a8a1b07c2 0x9f414289490996 0xd1c06e8175019e 0x4c30e830b007e) (w 0x232a007c00f1132 0x3c1ba8019806a 0x1234465402b8026 0x3e009800f1132))) (q (q (w 0x219a02ac1530055 0x21d415a8109029e 0xc5858073007e 0xe041a241098446) (w 0x42443180991112 0xdd204cc0730446 0x1540ca8099029e 0xac00d802b030e)) (q (w 0xd402688ca8057 0x108a02ac429103a 0x3dc045810d03ce 0x2241a3818304d2) (w 0xac02a81c3007e 0xd446582d70026 0xae015881d0026 0xac02ac1950341)))) (q (q (q (w 0xac02a88e88057 0x26605a820c8057 0x4fa015c18f0055 0x23a400740f780e6) (w 0x3b6c15a400f831e 0x23c06e87f30846 0xd1c01f808b0056 0x19ba06ec1c30112)) (q (w 0x79c0ba8b150172 0xa7c19b8b9309d2 0x144c26482b50242 0x12c04580f90846) (w 0xac01f8089068e 0xce406e808f0386 0x8c007802b0026 0x4fa007c055031e))) (q (q (w 0x67c16240138316 0x3544526402b81d2 0x5741f4819f013a 0x64c0b5899d02f6) (w 0x88c021800f007e 0x4c407580a50682 0x21f4491881d1132 0xfc2238359068e)) (q (w 0xfa40bd4043801e 0x3ac5e184df0446 0x153c43e8923103a 0x7c2021c00f0086) (w 0x21944318359007e 0x3b5c76880928097 0x50c25482e50236 0x146418f86430842))))) (q (q (q (q (w 0xd1c09a4055807e 0x22e22e800f007e 0xd1c0ac87170249 0x133c02a808a8127) (w 0x22cc60180c880ab 0x12c49188e91132 0x154223404b801e 0x24a02ac09f0086)) (q (w 0xd6402581730616 0x10e0218055088e 0x4e02180910025 0x3ac4b38223027d) (w 0x248c40e889910fa 0x9444c24055801e 0x22e5ab893f13fe 0x21f460181ef068e))) (q (q (w 0x15400789231132 0x2c2009c0130096 0x434009404b87d2 0x3dc009c4470086) (w 0x1560cd80de8087 0x14d42678dbf1165 0xd6401f8347021a 0x111c00980431132)) (q (w 0x10e00388ca8027 0x1444654091801e 0x4e00780130127 0xcd40bb409d829e) (w 0x32c06387d709a2 0xd1c29a889d02a6 0xc4618359007e 0x27400980091106)))) (q (q (q (w 0xfc0804003801e 0x542001c0130006 0x21f418980891722 0x10a421180308027) (w 0xd1c0e1803f009a 0x53c44c80030026 0x49a009c091004a 0x70c01f80f3023a)) (q (w 0xe00180130342 0xa009c00f058d 0xc60ad8003804a 0x14544968b010d65) (w 0x12c40f0802f1206 0x29da026c313068e 0x308c402409183ee 0x21f4230804d111e))) (q (q (w 0x3c00180910062 0x13600780930063 0x4a048cc231039 0xc02680310696) (w 0x25436a8b088027 0x2d5c49f88d10e26 0x259c4d1822b044a 0x2264018c0eb03ee)) (q (w 0x21f449188e90d66 0xe340018023001e 0xd6443a40238006 0x200c43287690a6a) (w 0x1aca026c03f10c6 0xc0268923147a 0xe340118347001e 0x8e00780930006)))))) (q (q (q (q (q (w 0x70c01f80890521 0xd1c0098023007f 0x4c45b540138006 0x14400989231196) (w 0xaa009c00f10fa 0xd2c1634023813e 0xd1c00782d7007e 0x6c01280130006)) (q (w 0x232c02b80038006 0xa007c00f0106 0x5ba007c00f00be 0x2d82009c07f00b6) (w 0x4c007402b8eda 0x13fa001c0fd0006 0x1c40b884eb018e 0x43408c400f82f2))) (q (q (w 0x3e0078e7b076e 0x4e37280a312f1 0x2032007c00f1245 0x9fc02c805318fe) (w 0x62c3d287c7041e 0x314001806d08ea 0x86c1c7403f80ee 0xccc0b1830900b2)) (q (w 0x11a403680a904ba 0x86c723404d82d6 0x24e4029827f041e 0x1b402680ff08ca) (w 0xc0b5817308d2 0x32c0638464809b 0x362026c173009a 0x258c05387450092)))) (q (q (q (w 0x33a024c5571752 0x8ac02484df07d2 0xddc4b38c59044a 0x12632b80a301d6) (w 0x226402480e1192d 0x10a4474881d10fa 0x2262024c04d00da 0x88c40e887d1902)) (q (w 0xfe01f800f0092 0xe4c068806116ad 0x22ca01fc03f0093 0x207443e804d97d2) (w 0x152007c03f001e 0x3e007803f80da 0x16c5ab830b0381 0xe6c0f7800300da))) (q (q (w 0xb9c5ab400f801e 0x3542ed80750076 0x784150802f021a 0x3c0fb80030962) (w 0x226401080c2801f 0x21f4474800f158e 0x3ba010c03f103a 0xde28c805b006e)) (q (w 0x28a201fc06d0319 0x3c047892301e2 0xde01b839b10fa 0x1c401f40538042) (w 0x55c010403f8a3e 0x3c1c49140558006 0x24b4007887d00aa 0x6010800100a6))))) (q (q (q (q (w 0xae404640218332 0x428a85270966 0x176c0f482c280a7 0x40c63780bd00f6) (w 0x2b4007801f03c2 0xea00fc0010962 0x4cc08f82a105ca 0xbc00f403b8006)) (q (w 0x14c01e800103c2 0x4442a08586803f 0x854258806d1702 0xf40008521001e) (w 0x25bc032402f806e 0x3c000881d01c6 0x401d400f90fa 0xbc001801f001e))) (q (q (w 0x607e80210006 0x1ac136805d04fd 0x62c16280b5057a 0xc2c000809f0276) (w 0x32c667400f8006 0x59c0b5880d192e 0x2ec1c4838b04da 0x39c106886b0eb2)) (q (w 0x7e00180010132 0x5540e2816d148d 0x7c3ac8e7d0322 0x324459833f01ce) (w 0x21244748087001e 0x21f440e80031c3a 0x334200fc87d0136 0x1b8413e88b304da)))) (q (q (q (w 0x11c58e822314aa 0x13242898b0b09ce 0x401c8899088e 0x21f400180870616) (w 0x21c011401f803e 0x8600084750316 0x7e07e801f1245 0x48c00b816901a5)) (q (w 0x13ac05d89ef07c2 0x64473e84c90132 0x24b418a833d0446 0x3dcc0a080491166) (w 0x21f4043830b11fe 0xc00f80010736 0x7c1cd887d0136 0x8200bc0fd1246))) (q (q (w 0x2124611401f89a6 0x21f4601881d0047 0x13440e402f802e 0x5c43e809b0092) (w 0x67c15f402f805e 0x62c09d809f04fa 0xc00080870616 0x5c017839b09a6)) (q (w 0x22cc043808a806f 0x226460181ef0192 0xdc1cd887d11d2 0x5e07e802f002e) (w 0x12e2007c00f0041 0x62c08380630302 0x248c04f8001010e 0x5846e7401f803e)))))))) (q (q (q (q (q (q (w 0x64409b8e7d008a 0x22cc58582230456 0x23a4000863f01b6 0x22640018923103a) (w 0x400f88ff002e 0x21f4424809110fa 0x20745638898803f 0x7e00f887d0043)) (q (w 0xc2c1e980f500c1 0x5c0ef8001010e 0x68c43e402f803e 0x5c00f81a7005e) (w 0x2dc0ea83ae803f 0x4043830b07a6 0x75c50d402f8006 0x21c185802f016e))) (q (q (w 0x7c00b80030002 0x5e07e801f0736 0x7e076822b1511 0x19c040896d001d) (w 0x3e08384b7010e 0x282017c191075d 0x5c0074037802e 0xcfc25b8368801f)) (q (w 0x203c071810712de 0x10406b403b8002 0x41c1f4849d086a 0xec01ec63f0276) (w 0x3e001800f002e 0x4007803d11ed 0xf4a007c003006e 0x62c1cd86c5005e)))) (q (q (q (w 0x11d400781fd010e 0x3e0018017013e 0x22cc5cc80311c39 0x207449180eb1306) (w 0xdc17f801b0c52 0x82007c00f002e 0x5c5cc80170036 0x6c4968037001e)) (q (w 0x3e00b838d002e 0x2e6443e814d0d65 0xe3400780170036 0x9c0e7400f802e) (w 0xae425b80110d96 0x221a008c30b0002 0x8606681850052 0x9ca013c0170581))) (q (q (w 0x8c00881650042 0x7dc01c80870616 0x3c01384611132 0x1acc057800110fa) (w 0x28a2000c003002e 0x1acc05080e30036 0xcb2000c001002e 0x2d5a000c001001e)) (q (w 0x3c0fe80870022 0x3452000c0170002 0x94000400f8056 0xfa40208f468003) (w 0x46001813b01ae 0x5e000801910f9 0x66000837501fa 0x40998e8901e5))))) (q (q (q (q (w 0x8600080191196 0xdd401080730595 0x1e2010c0010032 0x6409980a50002) (w 0xb1c04180ab06ea 0x20c04b80010042 0x232a00cc0010042 0x232a010c0010252)) (q (w 0x219a011c001020a 0x8405580231806 0xc1c05840278002 0x394043802700e6) (w 0x2ac01188cb00fa 0x25c00088090042 0x5c40e40238002 0xc31f8010802f))) (q (q (w 0x9e0bf80168023 0x21c079857b00d1 0xd44d482e9000a 0x9a2002c0230032) (w 0x15ec62781d50312 0x64043807d01e6 0x1600b8027000a 0x8c35980350141)) (q (w 0x1c3594005800a 0x8c002806f010a 0x1e0968005804a 0x10c4784822b14b5) (w 0x5fc4654007800e 0x356c49640178002 0x62c0978e7b0022 0x23c0bf88ff010e)))) (q (q (q (w 0x5fc47f4019800a 0x3412011c005011e 0x25d44c1822b1f46 0x10647b9830f1166) (w 0x23a40fd8899002a 0x5c31f801910fa 0x5fc00280030046 0x24b42898aa2802f)) (q (w 0x2cc05d80130022 0x21c016813b0316 0xfc01c809f11fe 0xa9400180050002) (w 0x22cc00f8d048023 0x226400a8f73061e 0x23fc31f8d69091a 0x8443e88e902ae))) (q (q (w 0x1400180170022 0x21c31683c68023 0x1f4079854f03a6 0x9400b80210022) (w 0x5d409589de8023 0x44272851b0322 0x44654013800a 0x4e0438012802f)) (q (w 0xdec17c86a9021d 0x13a40958b0b1132 0x31c43e84ff09ce 0x21c00982230196) (w 0x1400884e50a36 0x4601280110036 0x4e00880010155 0x600080110085)))))) (q (q (q (q (w 0x13c01982bf04fd 0x6600280030316 0x6400dc40f020d 0x21c180813b0002) (w 0x27c3828011013e 0x4e415383e08003 0x1404383010276 0x2fc51940018002)) (q (w 0x266c002804f0a42 0x66002852100b6 0x149c0c283850bb1 0x7e00282cf0a2e) (w 0xfa4296813d0161 0x24b420c8007001e 0x1eec59e873f003e 0x2c2c112800d1b4e))) (q (q (w 0x2e5c189801d018e 0x23a444c880d0c7e 0x21c028801907fe 0x6600880030026) (w 0x12a00ec2d90009 0x1cfc2968007021a 0x398c3dd8b3d0b3a 0x369c25e84190216)) (q (w 0x7c115892d001a 0xc4c31f8b971616 0x74474889907fe 0x21c00c82090196) (w 0x44009800300a2 0x443e80170012 0x6740a340018022 0x65c5b08d0901f6)))) (q (q (q (w 0x51473184190b12 0x5409c801d097a 0x4c002800900a2 0x400b80110006) (w 0x260c459400181fa 0x741388145061e 0x360028003002a 0x56008801b0275)) (q (w 0x1428b81b5022d 0x400580148033 0x2e00880170012 0xfa4296810d0161) (w 0x1cfc3dc8007001e 0x8941158b3d0e5e 0x18fc20c833d0446 0x22641ff892d0626))) (q (q (w 0x7401c801911d2 0x4c02880c1010e 0x2c43e80110006 0x4400b80090002) (w 0x7b413a81468007 0x3c4131836f059e 0x4c00281a7001a 0x454198887d00a2)) (w 0x400b80090006 0x9407e8011000a 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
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
  intro h3 h28 h30 h31 h44 h56 h58 h59 h60 h62 h64 h74 h84 h92 h94 h120 h122 h125 h128
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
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
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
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
  have good : Claims4 f s2480437 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3941,(R u1 Z5 1),(R u1 Z5 1)⟩,Z805,Z1752,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4034,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R (R u84 Z1020 84) u92 92),(R u101 Z1934 101),(R u120 Z2790 120)⟩,⟨⟨Z499,Z4113,Z499,Z499⟩,(R u120 (R u84 Z1221 84) 120),Z2214,(R Z3129 u62 62)⟩,⟨Z665,(R (R Z1472 u30 30) u157 157),Z2375,Z3524⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3961,(R u1 Z38 1),(R u1 Z38 1)⟩,Z859,Z1799,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u7 Z341 7),Z4052,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1072 u69 69),Z2026,(R Z2829 u56 56)⟩,⟨⟨Z532,Z4135,Z532,Z532⟩,(R u57 Z1253 57),Z2267,(R (R Z3258 u125 125) u128 128)⟩,⟨(R u7 Z716 7),Z1588,Z2409,Z3666⟩⟩,⟨⟨⟨Z141,Z3979,Z141,Z141⟩,(R u84 Z903 84),Z1858,(R u60 Z2661 60)⟩,⟨⟨Z387,Z4070,Z387,Z387⟩,(R Z1126 u94 94),(R u57 Z2074 57),(R u120 Z2901 120)⟩,⟨⟨Z579,Z4161,Z579,Z579⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2304 101),Z3352⟩,⟨Z761,(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3757⟩⟩,⟨⟨⟨Z264,Z4016,Z264,Z264⟩,(R u84 Z947 84),(R u101 Z1895 101),(R u37 Z2716 37)⟩,⟨⟨Z451,Z4091,Z451,Z451⟩,(R u71 Z1171 71),Z2145,(R u121 Z2938 121)⟩,⟨Z626,Z1381,(R Z2354 u62 62),Z3427⟩,⟨Z785,(R u101 (R u65 Z1692 65) 101),Z2488,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3945,(R u65 Z19 65),(R u65 Z19 65)⟩,Z811,Z1756,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u71 Z327 71),Z4038,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1025,(R u101 Z1939 101),(R u120 Z2794 120)⟩,⟨⟨Z509,Z4118,Z509,Z509⟩,(R u84 Z1225 84),Z2220,(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨(R (R Z678 u30 30) u142 142),(R (R Z1495 u94 94) u125 125),Z2382,Z3550⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3965,(R u1 Z45 1),(R u1 Z45 1)⟩,Z873,Z1818,Z2630⟩,⟨⟨(R Z360 u136 136),Z4056,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1077,Z2048,(R u120 Z2836 120)⟩,⟨⟨Z541,Z4141,Z541,Z541⟩,(R u121 Z1270 121),(R Z2274 u124 124),(R Z3263 u125 125)⟩,⟨(R u71 Z733 71),Z1592,Z2418,Z3696⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z4002,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,Z908,Z1867,(R u120 Z2679 120)⟩,⟨⟨(R u1 Z398 1),Z4074,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1132 7),(R u121 Z2093 121),(R (R u120 Z2909 120) u128 128)⟩,⟨(R Z594 u74 74),(R (R (R (R Z1337 u74 74) u92 92) u94 94) u122 122),(R u101 Z2317 101),Z3382⟩,⟨Z769,Z1640,Z2463,Z3821⟩⟩,⟨⟨⟨Z285,Z4020,Z285,Z285⟩,Z958,(R u101 Z1901 101),(R u101 Z2736 101)⟩,⟨⟨Z455,(R Z4099 u62 62),Z455,Z455⟩,Z1182,(R (R Z2167 u74 74) u122 122),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨Z632,Z1387,Z2361,Z3469⟩,⟨Z791,Z1712,(R u57 Z2499 57),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3949,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u1 Z825 1),Z1761,(R Z2591 u122 122)⟩,⟨⟨(R u71 Z332 71),Z4042,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1046 u5 5),(R u37 (R u7 Z1973 7) 37),Z2798⟩,⟨⟨(R Z519 u3 3),Z4123,(R Z519 u3 3),(R Z519 u3 3)⟩,Z1235,Z2251,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z700 u74 74),(R Z1499 u125 125),Z2389,Z3644⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3969,(R u65 Z67 65),(R u65 Z67 65)⟩,Z884,(R (R Z1842 u44 44) u164 164),Z2643⟩,⟨⟨(R u71 Z364 71),Z4060,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1089,(R u120 Z2054 120),Z2847⟩,⟨⟨Z548,Z4147,Z548,Z548⟩,(R u121 Z1277 121),(R u37 Z2281 37),Z3321⟩,⟨(R u71 Z742 71),Z1598,Z2432,Z3742⟩⟩,⟨⟨⟨Z182,Z4006,Z182,Z182⟩,Z917,(R u37 Z1874 37),(R u120 (R u84 Z2686 84) 120)⟩,⟨⟨(R u65 Z424 65),Z4080,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1145 7),(R u121 Z2106 121),(R u57 Z2924 57)⟩,⟨(R (R Z598 u74 74) u92 92),Z1341,Z2330,Z3388⟩,⟨Z773,(R (R Z1656 u94 94) u128 128),Z2474,Z3854⟩⟩,⟨⟨⟨Z290,Z4024,Z290,Z290⟩,(R u84 Z999 84),(R u37 Z1907 37),Z2753⟩,⟨⟨Z459,Z4103,Z459,Z459⟩,(R (R Z1207 u20 20) u56 56),Z2183,(R u121 Z3039 121)⟩,⟨Z641,(R Z1391 u92 92),Z2367,Z3493⟩,⟨Z797,Z1727,(R u121 Z2519 121),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3954,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u65 Z843 65),Z1773,Z2604⟩,⟨⟨(R u7 Z337 7),(R Z4048 u62 62),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1060,(R u101 (R u71 Z1999 71) 101),Z2817⟩,⟨⟨Z525,Z4131,Z525,Z525⟩,(R u57 Z1245 57),Z2258,(R (R (R Z3237 u31 31) u59 59) u191 191)⟩,⟨(R (R Z704 u74 74) u94 94),Z1583,Z2401,Z3651⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3973,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u84 Z892 84),Z1851,Z2647⟩,⟨⟨(R u71 Z368 71),Z4066,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1121,Z2059,(R u120 Z2888 120)⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4153,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,Z1288,(R u37 Z2290 37),Z3325⟩,⟨(R u71 Z749 71),Z1605,Z2439,Z3752⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4010,(R u84 Z186 84),(R u84 Z186 84)⟩,(R (R Z938 u3 3) u20 20),(R u37 (R Z1888 u5 5) 37),(R u37 Z2703 37)⟩,⟨⟨Z444,Z4087,Z444,Z444⟩,(R u71 Z1163 71),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z2928 57)⟩,⟨Z609,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2342,Z3415⟩,⟨Z777,(R u37 (R u1 Z1666 1) 37),(R Z2484 u128 128),Z3896⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4028,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u84 Z1008 84),(R u37 Z1913 37),(R u120 Z2781 120)⟩,⟨⟨Z465,Z4107,Z465,Z465⟩,(R u120 (R u84 Z1215 84) 120),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z3117 57)⟩,⟨(R Z649 u69 69),(R (R (R Z1468 u30 30) u31 31) u157 157),Z2371,Z3503⟩,⟨Z801,Z1734,(R u121 Z2532 121),Z3930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3942,(R u1 Z6 1),(R u1 Z6 1)⟩,Z806,Z1753,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u71 Z319 71),Z4035,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R u84 Z1021 84) u92 92),(R u101 Z1936 101),(R u120 Z2791 120)⟩,⟨⟨Z500,Z4114,Z500,Z500⟩,Z1222,Z2217,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨(R (R Z673 u30 30) u142 142),(R (R Z1473 u31 31) u157 157),Z2376,Z3545⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3962,(R u1 Z39 1),(R u1 Z39 1)⟩,Z864,Z1813,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u7 Z342 7),Z4053,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1073 u69 69),Z2029,(R Z2830 u56 56)⟩,⟨⟨Z535,(R Z4138 u62 62),Z535,Z535⟩,(R u57 Z1254 57),(R Z2270 u124 124),(R (R Z3259 u125 125) u128 128)⟩,⟨(R u7 Z720 7),Z1589,Z2411,Z3670⟩⟩,⟨⟨⟨Z156,Z3999,Z156,Z156⟩,(R u84 Z904 84),Z1862,(R u120 Z2674 120)⟩,⟨⟨(R u1 Z389 1),Z4071,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1127 u94 94),(R u57 Z2076 57),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z581,(R Z4167 u62 62),Z581,Z581⟩,(R (R (R Z1313 u30 30) u58 58) u154 154),(R u101 Z2307 101),Z3353⟩,⟨Z764,(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3767⟩⟩,⟨⟨⟨Z267,Z4017,Z267,Z267⟩,(R u84 Z948 84),(R u101 Z1896 101),(R Z2722 u181 181)⟩,⟨⟨Z452,Z4092,Z452,Z452⟩,(R u71 Z1172 71),Z2154,(R u121 Z2942 121)⟩,⟨Z628,Z1384,Z2356,Z3443⟩,⟨Z787,(R u101 (R u65 Z1698 65) 101),(R u57 Z2490 57),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3946,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u1 Z814 1),Z1758,Z2586⟩,⟨⟨(R u71 Z328 71),Z4039,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1027,(R u101 Z1940 101),(R u120 Z2795 120)⟩,⟨⟨Z512,Z4120,Z512,Z512⟩,(R u120 (R u84 Z1226 84) 120),Z2221,(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨Z682,(R (R Z1496 u94 94) u125 125),Z2383,Z3551⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3966,(R Z61 u130 130),(R Z61 u130 130)⟩,Z881,Z1819,Z2639⟩,⟨⟨(R u71 Z361 71),Z4057,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1080,(R u120 Z2049 120),(R u120 Z2837 120)⟩,⟨⟨Z545,Z4142,Z545,Z545⟩,(R u121 Z1271 121),(R Z2275 u124 124),Z3317⟩,⟨(R u71 Z736 71),Z1594,Z2420,Z3701⟩⟩,⟨⟨⟨Z178,Z4003,Z178,Z178⟩,Z909,Z1868,(R u120 (R u84 Z2680 84) 120)⟩,⟨⟨(R u1 Z401 1),(R Z4077 u62 62),(R u1 Z401 1),(R u1 Z401 1)⟩,(R u7 Z1135 7),(R u121 Z2096 121),(R (R u120 Z2910 120) u128 128)⟩,⟨(R (R Z595 u74 74) u92 92),(R (R (R Z1338 u74 74) u92 92) u122 122),(R u101 Z2320 101),Z3384⟩,⟨Z770,(R (R Z1653 u92 92) u94 94),Z2465,Z3823⟩⟩,⟨⟨⟨Z287,Z4021,Z287,Z287⟩,Z961,(R u101 (R Z1904 u69 69) 101),(R u101 Z2742 101)⟩,⟨⟨Z456,(R Z4100 u62 62),Z456,Z456⟩,Z1184,(R (R Z2168 u74 74) u122 122),(R u121 Z3036 121)⟩,⟨Z635,(R Z1388 u92 92),Z2362,Z3471⟩,⟨Z794,Z1723,(R u57 Z2503 57),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3951,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u1 Z827 1),Z1762,(R Z2592 u122 122)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4043,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1051,(R u37 (R u7 Z1974 7) 37),Z2799⟩,⟨⟨Z520,(R Z4128 u62 62),Z520,Z520⟩,(R u57 Z1239 57),Z2253,(R (R (R (R Z3233 u31 31) u59 59) u64 64) u191 191)⟩,⟨(R (R Z701 u74 74) u94 94),Z1580,Z2392,Z3645⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3970,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z885 u20 20),(R (R Z1843 u44 44) u164 164),Z2644⟩,⟨⟨(R u71 Z365 71),(R Z4063 u62 62),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1095,Z2055,Z2850⟩,⟨⟨Z551,Z4148,Z551,Z551⟩,(R u121 Z1279 121),(R u37 Z2284 37),Z3322⟩,⟨(R u71 Z745 71),Z1600,Z2434,Z3743⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4007,(R u84 Z183 84),(R u84 Z183 84)⟩,Z928,(R u37 Z1882 37),(R u84 Z2689 84)⟩,⟨⟨(R Z436 u74 74),Z4083,(R Z436 u74 74),(R Z436 u74 74)⟩,(R u7 Z1148 7),Z2117,(R u57 Z2925 57)⟩,⟨Z599,Z1355,Z2333,Z3390⟩,⟨Z774,(R (R Z1657 u92 92) u128 128),Z2476,Z3866⟩⟩,⟨⟨⟨Z291,Z4025,Z291,Z291⟩,(R u84 Z1000 84),(R u37 Z1908 37),Z2760⟩,⟨⟨Z460,Z4104,Z460,Z460⟩,(R u84 Z1209 84),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3040 121)⟩,⟨Z644,(R Z1392 u92 92),Z2368,Z3495⟩,⟨Z798,Z1728,(R u121 Z2523 121),Z3924⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3955,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u65 Z849 65),(R Z1787 u3 3),Z2606⟩,⟨⟨(R u7 Z338 7),Z4049,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1064,(R u101 (R u71 Z2000 71) 101),Z2819⟩,⟨⟨Z526,Z4132,Z526,Z526⟩,(R u57 Z1248 57),Z2260,Z3254⟩,⟨Z705,Z1584,Z2404,Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3974,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u84 Z894 84),Z1852,(R u60 Z2649 60)⟩,⟨⟨(R u71 Z369 71),Z4067,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1123 u94 94),Z2064,(R u120 Z2889 120)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R Z4156 u62 62),(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,Z1296,(R u37 Z2291 37),Z3327⟩,⟨(R u71 Z751 71),Z1606,Z2450,Z3753⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4011,(R u84 Z187 84),(R u84 Z187 84)⟩,(R (R Z940 u3 3) u20 20),(R u101 Z1890 101),(R u37 Z2710 37)⟩,⟨⟨Z446,Z4088,Z446,Z446⟩,(R u71 Z1165 71),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R Z621 u5 5),(R (R (R (R Z1366 u28 28) u31 31) u59 59) u155 155),Z2344,Z3417⟩,⟨Z778,(R u37 (R u1 Z1672 1) 37),(R Z2485 u128 128),Z3898⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4029,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R u84 Z1017 84) u92 92),(R Z1931 u166 166),(R u120 Z2783 120)⟩,⟨⟨Z493,Z4108,Z493,Z493⟩,(R u120 Z1217 120),Z2197,(R u57 Z3118 57)⟩,⟨(R Z651 u69 69),(R (R (R Z1469 u30 30) u31 31) u157 157),Z2372,Z3505⟩,⟨Z802,Z1749,Z2537,(R Z3936 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3943,(R u1 Z15 1),(R u1 Z15 1)⟩,Z808,Z1754,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u71 Z320 71),Z4036,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R u84 Z1022 84) u92 92),(R u101 Z1937 101),(R u120 Z2792 120)⟩,⟨⟨Z503,Z4115,Z503,Z503⟩,(R u120 Z1223 120),Z2218,(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128)⟩,⟨(R (R Z675 u30 30) u142 142),Z1485,Z2377,Z3547⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3963,(R u1 Z43 1),(R u1 Z43 1)⟩,Z869,Z1814,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u7 Z343 7),Z4054,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1075 u69 69),(R Z2034 u56 56),(R u120 Z2833 120)⟩,⟨⟨Z538,Z4139,Z538,Z538⟩,(R u121 Z1265 121),(R Z2272 u124 124),(R (R Z3260 u125 125) u128 128)⟩,⟨(R u7 Z723 7),Z1590,Z2414,Z3689⟩⟩,⟨⟨⟨Z159,Z4000,Z159,Z159⟩,(R u84 Z905 84),Z1865,Z2676⟩,⟨⟨(R u1 Z392 1),Z4072,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1128 u94 94),(R u57 Z2080 57),(R (R u120 Z2907 120) u128 128)⟩,⟨Z590,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u101 Z2311 101),Z3359⟩,⟨Z765,(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3818⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4018,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u84 Z950 84),(R u101 Z1898 101),(R u101 Z2729 101)⟩,⟨⟨Z453,Z4093,Z453,Z453⟩,(R u71 Z1174 71),(R Z2164 u122 122),(R u121 Z2943 121)⟩,⟨Z629,Z1385,Z2358,Z3445⟩,⟨Z788,(R u101 (R u65 Z1703 65) 101),(R u57 Z2493 57),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3947,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u1 Z817 1),Z1759,(R Z2588 u122 122)⟩,⟨⟨(R u71 Z330 71),Z4040,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1028,(R u37 (R u7 Z1962 7) 37),Z2796⟩,⟨⟨(R Z514 u3 3),Z4121,(R Z514 u3 3),(R Z514 u3 3)⟩,(R u120 (R u84 Z1227 84) 120),Z2222,Z3211⟩,⟨Z687,(R (R Z1497 u94 94) u125 125),Z2385,Z3613⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3967,(R u65 Z64 65),(R u65 Z64 65)⟩,Z882,Z1831,Z2641⟩,⟨⟨(R u71 Z362 71),Z4058,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1083,(R u120 Z2051 120),(R u120 Z2839 120)⟩,⟨⟨Z546,(R Z4145 u62 62),Z546,Z546⟩,(R u121 Z1274 121),Z2276,Z3318⟩,⟨(R u71 Z739 71),Z1595,Z2427,Z3703⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4004,(R u84 Z179 84),(R u84 Z179 84)⟩,Z910,Z1869,(R u84 Z2683 84)⟩,⟨⟨(R u1 Z402 1),Z4078,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u7 Z1139 7),(R u121 Z2100 121),(R (R u120 Z2911 120) u128 128)⟩,⟨(R (R Z596 u74 74) u92 92),(R (R (R Z1339 u74 74) u94 94) u122 122),(R Z2325 u125 125),Z3385⟩,⟨Z771,(R (R (R Z1654 u92 92) u94 94) u128 128),Z2468,Z3824⟩⟩,⟨⟨⟨Z288,Z4022,Z288,Z288⟩,Z969,Z1905,(R u101 Z2745 101)⟩,⟨⟨Z457,Z4101,Z457,Z457⟩,Z1196,(R (R Z2169 u74 74) u122 122),(R u121 Z3037 121)⟩,⟨Z637,(R Z1389 u92 92),Z2365,Z3472⟩,⟨Z795,Z1724,Z2511,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3952,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z833 u145 145),Z1763,(R Z2593 u122 122)⟩,⟨⟨Z334,Z4044,Z334,Z334⟩,Z1054,(R u101 (R u71 Z1988 71) 101),Z2804⟩,⟨⟨Z522,(R Z4129 u62 62),Z522,Z522⟩,(R u57 Z1242 57),Z2254,(R (R (R (R Z3234 u31 31) u59 59) u64 64) u191 191)⟩,⟨(R Z702 u94 94),Z1581,Z2394,Z3647⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3971,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z887 u20 20),(R (R Z1844 u44 44) u164 164),Z2645⟩,⟨⟨(R u71 Z366 71),Z4064,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R Z1098 u30 30) u150 150),(R u120 Z2056 120),Z2858⟩,⟨⟨Z557,(R Z4151 u62 62),Z557,Z557⟩,(R u121 Z1280 121),(R u37 Z2285 37),Z3323⟩,⟨(R u71 Z746 71),Z1603,Z2435,Z3745⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4008,(R u84 Z184 84),(R u84 Z184 84)⟩,Z932,(R u37 Z1883 37),(R u120 (R u84 Z2692 84) 120)⟩,⟨⟨Z441,Z4085,Z441,Z441⟩,(R u71 Z1158 71),Z2126,(R u57 Z2926 57)⟩,⟨Z602,(R (R (R (R Z1363 u28 28) u31 31) u59 59) u155 155),Z2336,Z3412⟩,⟨Z775,(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z2482 u128 128),Z3867⟩⟩,⟨⟨⟨Z293,Z4026,Z293,Z293⟩,(R u84 Z1002 84),(R u37 Z1910 37),Z2772⟩,⟨⟨Z461,Z4105,Z461,Z461⟩,Z1210,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3041 121)⟩,⟨(R Z646 u69 69),Z1393,Z2369,Z3500⟩,⟨Z799,Z1729,(R u121 Z2525 121),Z3926⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3958 u62 62),Z35,Z35⟩,(R u65 Z851 65),(R Z1788 u3 3),Z2607⟩,⟨⟨(R u7 Z339 7),Z4050,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1067,Z2011,Z2821⟩,⟨⟨Z529,Z4133,Z529,Z529⟩,(R u57 Z1250 57),Z2262,Z3255⟩,⟨(R u7 Z710 7),Z1585,Z2406,Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3975,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u84 Z901 84),Z1855,Z2650⟩,⟨⟨(R u71 Z370 71),Z4068,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1124 u94 94),(R u57 Z2067 57),(R u120 Z2891 120)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4157,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u37 Z2294 37),Z3328⟩,⟨Z758,(R (R (R (R Z1627 u28 28) u30 30) u31 31) u160 160),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3754⟩⟩,⟨⟨⟨Z189,Z4012,Z189,Z189⟩,(R u84 Z944 84),(R u101 Z1891 101),(R u37 Z2712 37)⟩,⟨⟨Z447,Z4089,Z447,Z447⟩,(R u71 Z1167 71),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2936 121)⟩,⟨(R Z623 u5 5),Z1378,Z2347,Z3424⟩,⟨Z779,(R u37 (R u1 Z1677 1) 37),(R Z2486 u128 128),Z3902⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4032 u62 62),(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R u84 Z1018 84) u92 92),(R u101 Z1932 101),Z2784⟩,⟨⟨Z496,Z4109,Z496,Z496⟩,(R u84 Z1219 84),Z2203,(R u57 Z3123 57)⟩,⟨Z652,(R (R (R Z1470 u30 30) u31 31) u157 157),Z2373,Z3506⟩,⟨Z803,Z1750,Z2541,Z3938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3944,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,Z809,Z1755,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u71 Z321 71),Z4037,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1023,(R u101 Z1938 101),(R u120 Z2793 120)⟩,⟨⟨Z505,Z4116,Z505,Z505⟩,(R u120 Z1224 120),Z2219,(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128)⟩,⟨(R (R Z676 u30 30) u142 142),Z1487,Z2380,Z3548⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3964,(R u1 Z44 1),(R u1 Z44 1)⟩,Z871,Z1817,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u7 Z344 7),Z4055,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1076,(R Z2035 u56 56),(R u120 Z2834 120)⟩,⟨⟨Z540,Z4140,Z540,Z540⟩,(R u121 Z1268 121),(R Z2273 u124 124),(R (R Z3261 u125 125) u128 128)⟩,⟨(R (R Z728 u31 31) u143 143),Z1591,Z2415,Z3690⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z4001,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,(R u84 Z906 84),Z1866,(R u84 Z2677 84)⟩,⟨⟨(R u1 Z395 1),Z4073,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1129,Z2086,(R u120 Z2908 120)⟩,⟨(R (R Z593 u74 74) u92 92),(R (R (R Z1336 u92 92) u94 94) u122 122),(R u101 Z2313 101),Z3372⟩,⟨Z768,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2462,Z3820⟩⟩,⟨⟨⟨Z284,Z4019,Z284,Z284⟩,(R u84 Z952 84),(R u101 Z1899 101),(R u101 Z2732 101)⟩,⟨⟨Z454,Z4094,Z454,Z454⟩,(R u71 Z1175 71),(R (R Z2166 u74 74) u122 122),(R u121 Z2944 121)⟩,⟨Z631,Z1386,Z2359,Z3446⟩,⟨Z790,(R u101 (R u65 Z1704 65) 101),(R u57 Z2497 57),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3948,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u1 Z823 1),Z1760,(R Z2589 u122 122)⟩,⟨⟨(R u71 Z331 71),Z4041,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1032,(R u37 (R u7 Z1971 7) 37),Z2797⟩,⟨⟨(R Z515 u3 3),Z4122,(R Z515 u3 3),(R Z515 u3 3)⟩,(R u120 Z1228 120),Z2250,Z3225⟩,⟨(R (R Z699 u74 74) u94 94),(R (R Z1498 u94 94) u125 125),Z2388,Z3632⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3968,(R u65 Z65 65),(R u65 Z65 65)⟩,Z883,(R (R Z1839 u44 44) u164 164),Z2642⟩,⟨⟨(R u71 Z363 71),Z4059,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1088,(R u120 Z2053 120),(R u120 Z2841 120)⟩,⟨⟨Z547,Z4146,Z547,Z547⟩,(R u121 Z1276 121),(R u37 Z2278 37),Z3319⟩,⟨(R u71 Z740 71),Z1597,Z2430,Z3706⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4005,(R u84 Z181 84),(R u84 Z181 84)⟩,Z915,Z1870,(R u120 Z2685 120)⟩,⟨⟨(R Z410 u137 137),Z4079,(R Z410 u137 137),(R Z410 u137 137)⟩,(R u7 Z1141 7),(R u121 Z2102 121),(R u57 Z2923 57)⟩,⟨(R Z597 u92 92),(R (R (R (R Z1340 u74 74) u92 92) u94 94) u122 122),Z2329,Z3386⟩,⟨Z772,(R (R (R Z1655 u92 92) u94 94) u128 128),Z2472,Z3825⟩⟩,⟨⟨⟨Z289,Z4023,Z289,Z289⟩,(R u84 Z997 84),(R u37 Z1906 37),(R Z2748 u125 125)⟩,⟨⟨Z458,Z4102,Z458,Z458⟩,(R (R Z1205 u20 20) u56 56),Z2170,(R u121 Z3038 121)⟩,⟨Z638,(R Z1390 u92 92),Z2366,Z3488⟩,⟨Z796,Z1726,(R u121 Z2516 121),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3953,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u65 Z840 65),Z1765,Z2594⟩,⟨⟨(R u7 Z336 7),Z4045,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1058,(R u101 (R u71 Z1997 71) 101),Z2806⟩,⟨⟨Z523,Z4130,Z523,Z523⟩,(R u57 Z1244 57),Z2256,(R (R (R (R Z3236 u31 31) u59 59) u64 64) u191 191)⟩,⟨(R (R Z703 u74 74) u94 94),Z1582,Z2395,Z3649⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3972,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u84 Z891 84),Z1849,Z2646⟩,⟨⟨(R u71 Z367 71),Z4065,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R Z1100 u30 30) u150 150),(R u120 Z2057 120),(R u120 Z2886 120)⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4152,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,Z1282,(R u37 Z2287 37),Z3324⟩,⟨(R u71 Z748 71),Z1604,Z2437,Z3746⟩⟩,⟨⟨⟨Z185,Z4009,Z185,Z185⟩,Z935,(R u37 Z1885 37),Z2700⟩,⟨⟨Z443,Z4086,Z443,Z443⟩,(R u71 Z1161 71),Z2135,(R u57 Z2927 57)⟩,⟨Z605,(R (R (R (R Z1364 u28 28) u31 31) u59 59) u155 155),Z2340,Z3413⟩,⟨Z776,Z1659,Z2483,Z3868⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4027,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u84 Z1006 84),(R u37 Z1911 37),(R u120 Z2780 120)⟩,⟨⟨Z462,Z4106,Z462,Z462⟩,(R u84 Z1213 84),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z3116 57)⟩,⟨(R Z647 u69 69),Z1447,Z2370,Z3501⟩,⟨Z800,Z1732,(R u121 Z2529 121),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3959,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u65 Z856 65),(R Z1791 u3 3),Z2613⟩,⟨⟨(R u7 Z340 7),Z4051,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1070 u69 69),Z2022,Z2824⟩,⟨⟨Z531,Z4134,Z531,Z531⟩,(R u57 Z1251 57),Z2264,Z3257⟩,⟨(R u7 Z714 7),Z1586,Z2408,Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3978 u62 62),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u84 Z902 84),Z1857,(R u60 Z2655 60)⟩,⟨⟨Z386,Z4069,Z386,Z386⟩,Z1125,(R u57 Z2070 57),(R u120 Z2892 120)⟩,⟨⟨Z577,(R Z4160 u62 62),Z577,Z577⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z2299 u173 173),Z3351⟩,⟨Z759,(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R Z2457 u44 44) u176 176),Z3756⟩⟩,⟨⟨⟨Z261,(R Z4015 u62 62),Z261,Z261⟩,(R u84 Z945 84),(R u101 Z1892 101),(R u37 Z2714 37)⟩,⟨⟨Z450,Z4090,Z450,Z450⟩,(R u71 Z1169 71),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2937 121)⟩,⟨(R Z625 u5 5),Z1379,(R Z2353 u62 62),Z3425⟩,⟨Z780,(R u37 (R u1 Z1678 1) 37),(R Z2487 u128 128),Z3904⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4033,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u84 Z1019 84),(R u101 Z1933 101),Z2788⟩,⟨⟨Z497,(R Z4112 u62 62),Z497,Z497⟩,(R u84 Z1220 84),Z2209,(R u57 Z3124 57)⟩,⟨Z653,(R (R (R Z1471 u30 30) u31 31) u157 157),Z2374,Z3519⟩,⟨Z804,Z1751,Z2560,Z3939⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
