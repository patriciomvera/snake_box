import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s1724140 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 123155503644696) (lf 286725) (lf 286725)) (lf 15235113123) (lf 125908377247941) (lf 1044962122311188646)) (node (node (lf 1187975) (lf 123157785346106) (lf 1187975) (lf 1187975)) (lf 486415151055273996) (lf 12396644407632502292496) (lf 16040960233)) (node (lf 87421443301523) (lf 34638307581975) (lf 8255168603) (lf 68727664902236)) (node (lf 2214846487) (lf 34638576148511) (lf 1008928926708908190) (lf 3195211))) (node (node (node (lf 4630618117) (lf 125354795368476) (lf 4630618117) (lf 4630618117)) (lf 125355869642914) (lf 468422745127436356) (lf 7449960491)) (node (node (lf 10805715085) (lf 14227767363) (lf 10805715085) (lf 10805715085)) (lf 4228259887) (lf 1744981) (lf 974931)) (node (lf 119309428007063) (lf 106115288719513) (lf 68725718605909) (lf 572024230805094494)) (node (lf 14966841503) (lf 140200686117039) (lf 123709622460577) (lf 3211631))) (node (node (node (lf 319495) (lf 16912449576) (lf 319495) (lf 319495)) (lf 819750800901554310) (lf 1925339) (lf 15906726117)) (node (node (lf 1677893651) (lf 15301640271) (lf 1677893651) (lf 1677893651)) (lf 1450033) (lf 119311307415701) (lf 8523800679)) (node (lf 10404368998033204142098) (lf 105015911211163) (lf 139103053766869) (lf 3195139)) (node (lf 87046200935750735069642768) (lf 4362584096) (lf 15772475619) (lf 12482723847))) (node (node (node (lf 79174032212100) (lf 12214362166) (lf 79174032212100) (lf 79174032212100)) (lf 10994736881380318601250) (lf 13758931085) (lf 9298226494919463764140)) (node (node (lf 117108525670533) (lf 139653010145376) (lf 117108525670533) (lf 117108525670533)) (lf 12953460881) (lf 794713) (lf 8389615707)) (node (lf 414348759850450956) (lf 139101174472861) (lf 9298154428528259072156) (lf 3211543)) (node (lf 123708011454617) (lf 565315) (lf 1044961022799544484) (lf 15436144742)))) (node (node (node (node (lf 1106053) (lf 139648178307096) (lf 1106053) (lf 1106053)) (lf 55528088969251) (lf 954875284410613892) (lf 7047274597)) (node (node (lf 1302663) (lf 139650460008506) (lf 1302663) (lf 1302663)) (lf 130303739125925) (lf 15101206673) (lf 16040927409)) (node (lf 711652314142883974) (lf 531454995955236886) (lf 16846135515) (lf 8389492828)) (node (lf 4228112407) (lf 69823216672815) (lf 53332690051105) (lf 3342667))) (node (node (node (lf 11074084997) (lf 11543085096) (lf 11074084997) (lf 11074084997)) (lf 30239321546787) (lf 468422745127419912) (lf 15906726059)) (node (node (lf 14027071633) (lf 15301640259) (lf 14027071633) (lf 14027071633)) (lf 4228243495) (lf 51132995510293) (lf 1007667)) (node (lf 119309428007061) (lf 105565532897432) (lf 68725987057749) (lf 572022031244836926)) (node (lf 53328528793625) (lf 140200551866551) (lf 1013431976446263456) (lf 3187075))) (node (node (node (lf 1368199) (lf 105564659515436) (lf 1368199) (lf 1368199)) (lf 57727112241161) (lf 7315529805) (lf 130307900350637)) (node (node (lf 1946361877) (lf 16912449615) (lf 1946361877) (lf 1946361877)) (lf 35737416605737) (lf 990909030104334484) (lf 7986798647)) (node (lf 120407194837147) (lf 9224227824150620029082) (lf 139103322218709) (lf 3293443)) (node (lf 123705863954589) (lf 106115691421873) (lf 1876069) (lf 1597447))) (node (node (node (lf 24740957921293) (lf 116560447045686) (lf 24740957921293) (lf 24740957921293)) (lf 129204227498147) (lf 8707854109071898083468) (lf 13503516619794991923246)) (node (node (lf 954848892909928580) (lf 138553901154406) (lf 954848892909928580) (lf 954848892909928580)) (lf 483379) (lf 53332287332377) (lf 8255135803)) (node (lf 121506840682651) (lf 1135012671898615964) (lf 69825498701915) (lf 3326235)) (node (lf 8265006124671624741008) (lf 1614019) (lf 57731273252903) (lf 17046757502)))) (node (node (node (node (lf 1204359) (lf 102265050841116) (lf 1204359) (lf 1204359)) (lf 2751766533) (lf 843847) (lf 15638257893)) (node (node (lf 927837191354318982) (lf 13893107776) (lf 927837191354318982) (lf 927837191354318982)) (lf 6936768500368374268044) (lf 6107603027) (lf 15638077617)) (node (lf 18143619768329) (lf 105015777091751) (lf 14967070875) (lf 139105000063196)) (node (lf 10805829783) (lf 96114251522628260181950494) (lf 436900846807679008) (lf 3277149))) (node (node (node (lf 13221601413) (lf 548904) (lf 13221601413) (lf 13221601413)) (lf 56628540153895) (lf 1695949) (lf 68726792478821)) (node (node (lf 5570256915) (lf 16912449603) (lf 5570256915) (lf 5570256915)) (lf 12819243183) (lf 414377900465750036) (lf 549504032302579762)) (node (lf 7969822190145161576596) (lf 549473243359494170) (lf 68725718556749) (lf 140204578693311)) (node (lf 53328528777241) (lf 140200551833759) (lf 7181475939) (lf 10469212167))) (node (node (node (lf 1677795333) (lf 116559775957036) (lf 1677795333) (lf 1677795333)) (lf 468400752277372936) (lf 7315628109) (lf 15906676909)) (node (node (lf 5704491029) (lf 123159530176596) (lf 5704491029) (lf 5704491029)) (lf 11215841098488869093392) (lf 531476438982475846) (lf 1900728)) (node (lf 102815008776339) (lf 106115557187757) (lf 139103322218653) (lf 3178765)) (node (lf 88521223381137) (lf 106115557171361) (lf 468429893160960036) (lf 1695879))) (node (node (node (lf 95118293082253) (lf 138550679928886) (lf 95118293082253) (lf 95118293082253)) (lf 129205167022243) (lf 909391) (lf 16040943791)) (node (lf 1677910035) (lf 3959840803) (lf 123709622493337) (lf 16980598971)) (node (lf 6936696433977169445004) (lf 35738356244511) (lf 8523604059) (lf 3309863)) (node (lf 3615787041520735256611) (lf 1613893) (lf 4353927054535982596134) (lf 100065759117336)))) (node (node (node (node (lf 1597603) (lf 10469629980) (lf 1597603) (lf 1597603)) (lf 6778298373) (lf 4765294601) (lf 1925227)) (node (node (lf 5435957257) (lf 126456722931776) (lf 5435957257) (lf 5435957257)) (lf 8707709974640019669132) (lf 14698586323) (lf 130857454665904)) (node (lf 396334361072549896) (lf 855785096552530070) (lf 1810525) (lf 139104060407996)) (node (lf 12819095707) (lf 140200686117051) (lf 123710025179345) (lf 3318163))) (node (node (node (lf 7231862348606289805445) (lf 14227767336) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 88859811120685952352403462) (lf 1794255) (lf 68726792429613)) (node (node (lf 10403111059) (lf 14227767375) (lf 10403111059) (lf 10403111059)) (lf 16040452267) (lf 119311307530389) (lf 1859795)) (node (lf 1269787) (lf 138001528627387) (lf 105181121531399715726917660) (lf 140204511576254)) (node (lf 53328528744465) (lf 1581121) (lf 106993846205060452603936802) (lf 11543085063))) (node (node (node (lf 2751602697) (lf 138550008840236) (lf 2751602697) (lf 2751602697)) (lf 32438613270563) (lf 15906513101) (lf 139104127590605)) (node (node (lf 117108525670547) (lf 139652204838996) (lf 117108525670547) (lf 117108525670547)) (lf 12953460911) (lf 1777753) (lf 15571026104)) (node (lf 1286173) (lf 139100906021037) (lf 139103053652125) (lf 3244303)) (node (lf 123705863938193) (lf 869299194305052832) (lf 125909316706469) (lf 15033491552))) (node (node (node (lf 112710479093893) (lf 13087752250) (lf 112710479093893) (lf 112710479093893)) (lf 1417261) (lf 1958095) (lf 140203773485287)) (node (lf 2080563219) (lf 12550824099) (lf 1794139) (lf 16846250171)) (node (lf 8117414155484147122316) (lf 69823350956087) (lf 140202833862875) (lf 3211583)) (node (lf 15235063971) (lf 5704818693) (lf 131407277777063) (lf 13087473688))))) (node (node (node (node (node (lf 548869) (lf 125354526933016) (lf 548869) (lf 548869)) (lf 8338730055520019054755) (lf 117111747289221) (lf 1071984270166769830)) (node (node (lf 1302673) (lf 125356808634426) (lf 1302673) (lf 1302673)) (lf 97318390292645) (lf 15101206733) (lf 16040960209)) (node (lf 100615582834835) (lf 279253416822489110) (lf 6107586587) (lf 8389607532)) (node (lf 4228128799) (lf 69823216705591) (lf 1144037465621381278) (lf 3244363))) (node (node (node (lf 4630683653) (lf 126454307012636) (lf 4630683653) (lf 4630683653)) (lf 125355399856260) (lf 396360752371892232) (lf 7181459499)) (node (node (lf 14026940557) (lf 14228676692) (lf 14026940557) (lf 14026940557)) (lf 7449485359) (lf 48933972369477) (lf 974899)) (node (lf 101715631349909) (lf 12953526455) (lf 51133398294557) (lf 572024230805094462)) (node (lf 8191210140627843104918) (lf 140200686117023) (lf 1013431976714764496) (lf 3285391))) (node (node (node (lf 581639) (lf 17046683688) (lf 581639) (lf 581639)) (lf 1035923583015338118) (lf 1053962173398220994) (lf 16980484331)) (node (node (lf 1946329107) (lf 15302516836) (lf 1946329107) (lf 1946329107)) (lf 26941189365801) (lf 990910679573217476) (lf 1040503)) (node (lf 10404369013426501148690) (lf 138001260044443) (lf 121510733455517) (lf 3227907)) (node (lf 87046201075363972919820304) (lf 35738289045536) (lf 15504007331) (lf 12483354682))) (node (node (node (lf 83572078723204) (lf 13087719478) (lf 83572078723204) (lf 83572078723204)) (lf 102816082665643) (lf 15906611405) (lf 1957999)) (node (node (lf 702645114753925252) (lf 126459138850916) (lf 702645114753925252) (lf 702645114753925252)) (lf 864788446912544912) (lf 6510288921) (lf 8389615675)) (node (lf 88521223397525) (lf 139100905906333) (lf 9298167940976408625308) (lf 3227927)) (node (lf 123708011454609) (lf 581699) (lf 1062975421309026468) (lf 16912449543)))) (node (node (node (node (lf 1204357) (lf 10469310492) (lf 1204357) (lf 1204357)) (lf 6778298403) (lf 1026932878448541828) (lf 57731273498665)) (node (node (lf 1433735) (lf 12885450816) (lf 1433735) (lf 1433735)) (lf 103915728511141) (lf 1008921229322190992) (lf 16040730801)) (node (lf 819742003734659206) (lf 531458844581478422) (lf 14832853147) (lf 139105067180221)) (node (lf 6375596055) (lf 69823216672799) (lf 53332555735073) (lf 3178833))) (node (node (node (lf 13221568645) (lf 12214255656) (lf 13221568645) (lf 13221568645)) (lf 56627600613411) (lf 630851) (lf 16040943787)) (node (node (lf 14027202705) (lf 15302418532) (lf 14027202705) (lf 14027202705)) (lf 7449468967) (lf 414379549934633028) (lf 811091)) (node (lf 119309428072601) (lf 1531963) (lf 53332555767837) (lf 4686022498755334094910)) (node (lf 53330676293663) (lf 140200551866543) (lf 1013430876934635680) (lf 3219847))) (node (node (node (lf 1630343) (lf 11543273516) (lf 1630343) (lf 1630343)) (lf 216195324652584968) (lf 6241755205) (lf 139104127639725)) (node (node (lf 46731190542357) (lf 16913129596) (lf 46731190542357) (lf 46731190542357)) (lf 26941055115281) (lf 990910679573102740) (lf 974903)) (node (lf 102814874558611) (lf 9224227824150619963546) (lf 123709890928797) (lf 3326211)) (node (lf 106113677910169) (lf 106115691421857) (lf 59930162520133) (lf 1105987))) (node (node (node (lf 24740957888517) (lf 123157516910646) (lf 24740957888517) (lf 24740957888517)) (lf 129205167038635) (lf 663631) (lf 13503584176538449985582)) (node (node (lf 954848893111279748) (lf 139653412798566) (lf 954848893111279748) (lf 954848893111279748)) (lf 417827) (lf 5973385241) (lf 17114833147)) (node (lf 86322065875085) (lf 1564735) (lf 8523620447) (lf 3178785)) (node (lf 1335331) (lf 1630403) (lf 61029808365607) (lf 85772107743256)))) (node (node (node (node (lf 1335431) (lf 105563585773596) (lf 1335431) (lf 1335431)) (lf 6778331173) (lf 113263053914246) (lf 15638257893)) (node (node (lf 1187857) (lf 116561118134336) (lf 1187857) (lf 1187857)) (lf 8707709976289488486564) (lf 5704933395) (lf 130857723298000)) (node (lf 144128933447761928) (lf 105015777091735) (lf 14698569883) (lf 139105000063164)) (node (lf 12819112095) (lf 106115691405495) (lf 436899747296051232) (lf 3342685))) (node (node (node (lf 11074183301) (lf 1597480) (lf 11074183301) (lf 11074183301)) (lf 56628540137507) (lf 1679555) (lf 59930565189677)) (node (node (lf 10134659219) (lf 16913031292) (lf 10134659219) (lf 10134659219)) (lf 16040468655) (lf 414379549934518292) (lf 2056419)) (node (lf 7969822186296669536392) (lf 549471593488007194) (lf 68725718556701) (lf 140203773386943)) (node (lf 35736342732817) (lf 7084410014100092207262) (lf 6778806307) (lf 10470088732))) (node (node (node (lf 2751537157) (lf 123156845821996) (lf 2751537157) (lf 2751537157)) (lf 468400752277356552) (lf 7315496973) (lf 16980484301)) (node (node (lf 5704425477) (lf 125358553464916) (lf 5704425477) (lf 5704425477)) (lf 11215908654132681342992) (lf 531476438982475798) (lf 1769656)) (node (lf 120409073868947) (lf 106115557187741) (lf 139103053717709) (lf 3326221)) (node (lf 106113677893785) (lf 106115288670369) (lf 486444291670442020) (lf 14227767303))) (node (node (node (lf 112710479126669) (lf 139650191573046) (lf 112710479126669) (lf 112710479126669)) (lf 837765199746654370) (lf 1712335) (lf 17114718439)) (node (lf 30238650343447) (lf 12550856883) (lf 14564368537) (lf 17114816747)) (node (lf 8117288054694580748428) (lf 69823350956091) (lf 6376087583) (lf 3195179)) (node (lf 11208532131) (lf 5704884293) (lf 4353900032388126785574) (lf 102264782405656)))) (node (node (node (node (lf 873787397950718084) (lf 13892812828) (lf 873787397950718084) (lf 873787397950718084)) (lf 125905692565667) (lf 5436399625) (lf 7449976939)) (node (node (lf 3288604689) (lf 138551351017536) (lf 3288604689) (lf 3288604689)) (lf 8707709976289488437388) (lf 14295916691) (lf 129757943038128)) (node (lf 396334361072533512) (lf 828762948696850582) (lf 53332555817045) (lf 2089087)) (node (lf 14966579355) (lf 106115691372719) (lf 123710025179297) (lf 3342687))) (node (node (node (lf 1105927) (lf 15033172008) (lf 1105927) (lf 1105927)) (lf 127005338427555) (lf 1925327) (lf 59930162339885)) (node (node (lf 14161240211) (lf 14228774996) (lf 14161240211) (lf 14161240211)) (lf 12819226791) (lf 121510330785989) (lf 1859763)) (node (lf 32437539397651) (lf 103916399648939) (lf 123709890978005) (lf 140203706269886)) (node (lf 53330676293657) (lf 35738356162593) (lf 15504023779) (lf 11543830572))) (node (node (node (lf 2751668233) (lf 139649520484396) (lf 2751668233) (lf 2751668233)) (lf 58827831877675) (lf 14027432077) (lf 139104127590573)) (node (node (lf 86321931657349) (lf 125359358771296) (lf 86321931657349) (lf 86321931657349)) (lf 106114751766673) (lf 6510288981) (lf 2056315)) (node (lf 51129505521677) (lf 139100906021021) (lf 9298167940976811344076) (lf 3260687)) (node (lf 123708011454621) (lf 869299194036617376) (lf 128108474179749) (lf 15301640199))) (node (node (node (lf 112711552966797) (lf 12482895930) (lf 112711552966797) (lf 112711552966797)) (lf 59926672416811) (lf 1712209) (lf 140203773485231)) (node (lf 3691175955) (lf 12550824083) (lf 6376104027) (lf 16846119099)) (node (lf 8117414157133615890572) (lf 69823350956079) (lf 123710025195679) (lf 3277119)) (node (lf 11476983971) (lf 6778560517) (lf 131407143526567) (lf 10201194520))))) (node (node (node (node (node (lf 548899) (lf 126454038577176) (lf 548899) (lf 548899)) (lf 1351717) (lf 125907840311429) (lf 1071983720075411622)) (node (node (lf 1433745) (lf 126456320278586) (lf 1433745) (lf 1433745)) (lf 103915728511147) (lf 123709085556881) (lf 16040960177)) (node (lf 100615985504407) (lf 531458844581576742) (lf 14967087323) (lf 8389607516)) (node (lf 2080595991) (lf 69823216705583) (lf 1144036915530023070) (lf 3260747))) (node (node (node (lf 2508919334607006007301) (lf 138548935098396) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 125355869642884) (lf 468422744456331272) (lf 4501501009324950700074)) (node (node (lf 11879456905) (lf 15033172035) (lf 11879456905) (lf 11879456905)) (lf 3154468903) (lf 51132995625029) (lf 1007715)) (node (lf 119307817394325) (lf 12416639129) (lf 68725718605853) (lf 572024230804963390)) (node (lf 1318945) (lf 105015911309487) (lf 1013431976714764448) (lf 3309935))) (node (node (node (lf 1122439) (lf 100067101294636) (lf 1122439) (lf 1122439)) (lf 26940786663433) (lf 1679437) (lf 15906726061)) (node (node (lf 5704425491) (lf 15435874383) (lf 5704425491) (lf 5704425491)) (lf 35737416622125) (lf 990910679573217428) (lf 8523800631)) (node (lf 87421711769747) (lf 7010609527555859234970) (lf 139103053766813) (lf 3252619)) (node (lf 88521357631641) (lf 4362469408) (lf 15772442787) (lf 12885426183))) (node (node (node (lf 83572548509830) (lf 12214460470) (lf 83572548509830) (lf 83572548509830)) (lf 129204361732267) (lf 14832738445) (lf 69826438324327)) (node (node (lf 954848893111279762) (lf 138553766936676) (lf 954848893111279762) (lf 954848893111279762)) (lf 1466419) (lf 729113) (lf 8523833403)) (node (lf 88521223397517) (lf 864795044787617948) (lf 1826911) (lf 3195163)) (node (lf 7084274890716363292816) (lf 680003) (lf 1062977070777794724) (lf 16912539772)))) (node (node (node (node (lf 1335429) (lf 94568469331996) (lf 1335429) (lf 1335429)) (lf 3020234789) (lf 1026937276495052932) (lf 7047274537)) (node (node (lf 1433759) (lf 13087801408) (lf 1433759) (lf 1433759)) (lf 97318390243469) (lf 1728595) (lf 15906709713)) (node (lf 1253401) (lf 105015777091763) (lf 14967070931) (lf 139105067049149)) (node (lf 6375858207) (lf 96114251527134608856825886) (lf 436900847076180048) (lf 3195229))) (node (node (node (lf 10000375941) (lf 12482723880) (lf 10000375941) (lf 10000375941)) (lf 30239724216359) (lf 876611) (lf 9224444023324234498218)) (node (node (lf 7674638256168252833928) (lf 15435874371) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7449600047) (lf 414379549934632980) (lf 811059)) (node (lf 6789122479188201341064) (lf 67624193450027) (lf 68725987057741) (lf 140204578824415)) (node (lf 18143888220177) (lf 140200551866527) (lf 1859683) (lf 10200743943))) (node (node (node (lf 1122313) (lf 13087637548) (lf 1122313) (lf 1122313)) (lf 468400752277372964) (lf 7315497029) (lf 16980484325)) (node (node (lf 1677893637) (lf 17046683727) (lf 1677893637) (lf 1677893637)) (lf 35737416605713) (lf 6376022039) (lf 15638143161)) (node (lf 120407060603027) (lf 9224218816401005428890) (lf 139103322218701) (lf 3350935)) (node (lf 123705863954585) (lf 106115691389105) (lf 486445941139456068) (lf 1597575))) (node (node (node (lf 9887797112474236461060) (lf 125356540198966) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 102816082649251) (lf 647239) (lf 16040943847)) (node (node (lf 1237015) (lf 139654889193596) (lf 1237015) (lf 1237015)) (lf 417811) (lf 6510288921) (lf 16980599019)) (node (lf 103914654638229) (lf 35738356244535) (lf 6510338079) (lf 3211559)) (node (lf 2886000675) (lf 1728707) (lf 65427854647335) (lf 10200875032)))) (node (node (node (node (lf 1335443) (lf 10469531676) (lf 1335443) (lf 1335443)) (lf 6778363941) (lf 1035941177349128326) (lf 1908967)) (node (node (lf 2214731785) (lf 123158187999296) (lf 2214731785) (lf 2214731785)) (lf 8707655931444491223180) (lf 745555) (lf 130857723297968)) (node (lf 396334361072549908) (lf 101717107859607) (lf 16846119067) (lf 139104999932092)) (node (lf 14966595743) (lf 106115691405487) (lf 123710025212121) (lf 3211615))) (node (node (node (lf 13221666949) (lf 647208) (lf 13221666949) (lf 13221666949)) (lf 56628540203047) (lf 1794253) (lf 68726792478765)) (node (node (lf 10403094675) (lf 17046683715) (lf 10403094675) (lf 10403094675)) (lf 11745452199) (lf 121510599237843) (lf 2056403)) (node (lf 7969822190145161576584) (lf 4501284809600976371738) (lf 68725718491165) (lf 140204511707358)) (node (lf 53330676293661) (lf 9371810785588483047582) (lf 7181492323) (lf 327687))) (node (node (node (lf 22541666230281) (lf 125355869110316) (lf 22541666230281) (lf 22541666230281)) (lf 1400875) (lf 14027432133) (lf 16980484269)) (node (node (lf 86321931657363) (lf 126458065109076) (lf 86321931657363) (lf 86321931657363)) (lf 106114751783085) (lf 531473140044840982) (lf 15571026104)) (node (lf 981871590655615122) (lf 139101174472891) (lf 121510330736797) (lf 3162383)) (node (lf 123705863938201) (lf 869299194305118384) (lf 486445941139210276) (lf 14228185172))) (node (node (node (lf 112711552868493) (lf 105565599039546) (lf 112711552868493) (lf 112711552868493)) (lf 1053937981860438178) (lf 1695943) (lf 16040911023)) (node (lf 2080579607) (lf 12282388643) (lf 15101272217) (lf 17114816731)) (node (lf 8117414157133615939732) (lf 35738356211759) (lf 8523603999) (lf 3244331)) (node (lf 11476967587) (lf 6778626117) (lf 4353927054535982366758) (lf 105563317338136)))) (node (node (node (node (lf 1089541) (lf 116558702215196) (lf 1089541) (lf 1089541)) (lf 125905692565637) (lf 5436383241) (lf 7315742819)) (node (node (lf 5436088337) (lf 139650862661696) (lf 5436088337) (lf 5436088337)) (lf 3288719403) (lf 14698569875) (lf 1007735)) (node (lf 101715631349911) (lf 855785096552431766) (lf 68725987057755) (lf 69827243663423)) (node (lf 12819095703) (lf 106115691372703) (lf 123710025113761) (lf 3342691))) (node (node (node (lf 73735) (lf 15301640232) (lf 73735) (lf 73735)) (lf 127005875298467) (lf 1794243) (lf 68726792233005)) (node (node (lf 7748434236364146507923) (lf 15033172047) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16040452263) (lf 121510599237829) (lf 1728691)) (node (lf 50029725442067) (lf 138001394393259) (lf 139103322218715) (lf 1148555359906676926)) (node (lf 53330676293649) (lf 35738289045536) (lf 15772459235) (lf 12214255623))) (node (node (node (lf 79790579942186610048679940) (lf 102266795671606) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 58827831861283) (lf 14832738501) (lf 130307497500845)) (node (node (lf 117108525703317) (lf 126458870415456) (lf 117108525703317) (lf 117108525703317)) (lf 12953460909) (lf 729173) (lf 8523849851)) (node (lf 414348759850500116) (lf 106115557073053) (lf 8265136760400524181660) (lf 3293455)) (node (lf 106113677861009) (lf 869298094524989600) (lf 1062977070778040516) (lf 15301927012))) (node (node (node (lf 918828891648401540) (lf 13893058618) (lf 918828891648401540) (lf 918828891648401540)) (lf 216197523944275980) (lf 6510223437) (lf 140203773452463)) (node (lf 3691241495) (lf 837769598262853778) (lf 6241869907) (lf 2072701)) (node (lf 1302559) (lf 69823350956063) (lf 140202833862815) (lf 3350935)) (node (lf 15235080355) (lf 55531042086981) (lf 1071984270166999238) (lf 13892780056))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 138548666662936) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 2751766563) (lf 125908377182341) (lf 1908841)) (node (node (lf 1695889) (lf 138550948364346) (lf 1695889) (lf 1695889)) (lf 103915460059301) (lf 14027432081) (lf 16040927441)) (node (lf 100615985488019) (lf 531458844581576726) (lf 14832853203) (lf 68727664902236)) (node (lf 4228112411) (lf 69823216705567) (lf 1843297) (lf 3293515))) (node (node (node (lf 10000343173) (lf 139648446742556) (lf 10000343173) (lf 10000343173)) (lf 1368103) (lf 468422745127436296) (lf 16040960235)) (node (node (lf 11879587985) (lf 15033983072) (lf 11879587985) (lf 11879587985)) (lf 4228243499) (lf 46734814781461) (lf 1007699)) (node (lf 101715094446217) (lf 12953526425) (lf 53332555767885) (lf 572024230268092478)) (node (lf 35736342749209) (lf 105015911309471) (lf 1013431976714698912) (lf 3252619))) (node (node (node (lf 1237127) (lf 102266124582956) (lf 1237127) (lf 1237127)) (lf 57727649128487) (lf 6241787981) (lf 139104127639781)) (node (node (lf 15944596496389) (lf 15436734566) (lf 15944596496389) (lf 15944596496389)) (lf 35737416622121) (lf 972894631594852500) (lf 974951)) (node (lf 102815008792731) (lf 9224227824150620029098) (lf 123709890928845) (lf 3285391)) (node (lf 106113677910173) (lf 106115691421881) (lf 8634112179769926238370) (lf 12886007872))) (node (node (node (lf 1155085) (lf 13893025846) (lf 1155085) (lf 1155085)) (lf 102815948431523) (lf 15906480269) (lf 69826438291503)) (node (node (lf 954846693886673028) (lf 139653278580836) (lf 954846693886673028) (lf 954846693886673028)) (lf 450611) (lf 6510288981) (lf 8255266875)) (node (lf 103914654638235) (lf 1135012671898730652) (lf 6510338139) (lf 3277083)) (node (lf 8264866511433774596240) (lf 811075) (lf 1892455) (lf 17046683655)))) (node (node (node (node (lf 1597573) (lf 100066027552796) (lf 1597573) (lf 1597573)) (lf 55528357437477) (lf 1630279) (lf 7047258153)) (node (node (lf 1695919) (lf 12885549120) (lf 1695919) (lf 1695919)) (lf 130303739076749) (lf 696403) (lf 15906709681)) (node (lf 18143619768341) (lf 101717107957927) (lf 16846151899) (lf 139104127525053)) (node (lf 10805829787) (lf 96114251527134608588390430) (lf 436900847076180000) (lf 3244381))) (node (node (node (lf 11074117765) (lf 12885426216) (lf 11074117765) (lf 11074117765)) (lf 56628003282983) (lf 12175328519692063703106) (lf 1941613)) (node (node (lf 1812127763) (lf 15436636262) (lf 1812127763) (lf 1812127763)) (lf 11879702695) (lf 396363501956268052) (lf 679987)) (node (lf 7969714099905612644488) (lf 549473243359494186) (lf 68725987057693) (lf 140204578824383)) (node (lf 35736342732825) (lf 140200551833775) (lf 6913040483) (lf 10201653272))) (node (node (node (lf 22541666164741) (lf 13892943916) (lf 22541666164741) (lf 22541666164741)) (lf 468396903785332744) (lf 5167947789) (lf 15906676941)) (node (node (lf 5704458261) (lf 17047347326) (lf 5704458261) (lf 5704458261)) (lf 35737416572945) (lf 5570617367) (lf 1900760)) (node (lf 120409073885339) (lf 9224227823600260169882) (lf 123709890863261) (lf 3293449)) (node (lf 123708011454623) (lf 106115557171377) (lf 486445941139456036) (lf 1105999))) (node (node (node (lf 95117487743109) (lf 126456051843126) (lf 95117487743109) (lf 95117487743109)) (lf 129205167055019) (lf 778319) (lf 17114718443)) (node (lf 30238247673875) (lf 3959873587) (lf 15101272277) (lf 16980599003)) (node (lf 121508719730837) (lf 35738356244527) (lf 69825498701855) (lf 3227943)) (node (lf 6644129827) (lf 1859779) (lf 4353927054535982596166) (lf 94568200896536)))) (node (node (node (node (lf 1597587) (lf 13087506460) (lf 1597587) (lf 1597587)) (lf 55528357404677) (lf 5436399685) (lf 1908965)) (node (node (lf 3288473609) (lf 125357211287616) (lf 3288473609) (lf 3288473609)) (lf 8707709976289488486540) (lf 679955) (lf 130857723101360)) (node (lf 396330512580509704) (lf 855785096552530086) (lf 9224371956933029675162) (lf 1139548160517701820)) (node (lf 10671579287) (lf 106115691405471) (lf 123710025212113) (lf 3244383))) (node (node (node (lf 13221798021) (lf 1695784) (lf 13221798021) (lf 13221798021)) (lf 88858040197222780681601030) (lf 1925325) (lf 68726792429645)) (node (node (lf 14161191059) (lf 17047249022) (lf 14161191059) (lf 14161191059)) (lf 12819226795) (lf 119311307530437) (lf 2056371)) (node (lf 7969822190145161560200) (lf 105016045559979) (lf 105180088500219139439820828) (lf 140204511707326)) (node (lf 35736342700049) (lf 9371806279240076607646) (lf 6913024035) (lf 1105960))) (node (node (node (lf 1677860873) (lf 126455380754476) (lf 1677860873) (lf 1677860873)) (lf 32438747504683) (lf 14832771277) (lf 15906480301)) (node (node (lf 117108257235091) (lf 138552693194836) (lf 117108257235091) (lf 117108257235091)) (lf 11879702701) (lf 531476438982377494) (lf 15571026104)) (node (lf 981886983952621714) (lf 103916399599773) (lf 139103053717661) (lf 3211535)) (node (lf 106113677893777) (lf 869299194305118368) (lf 128108474425541) (lf 15033171975))) (node (node (node (lf 95118293049477) (lf 12482797626) (lf 95118293049477) (lf 95118293049477)) (lf 1053944579064422562) (lf 1827023) (lf 17114718383)) (node (lf 3691192343) (lf 12282388627) (lf 123159866671256) (lf 17114816699)) (node (lf 8117414157133615939724) (lf 35738356211743) (lf 105785658228184424664121374) (lf 3309873)) (node (lf 12013838499) (lf 6778691653) (lf 4353927053985891008550) (lf 10201096216)))) (node (node (node (node (lf 872488965) (lf 123155772080156) (lf 872488965) (lf 872488965)) (lf 94569074278532) (lf 7046995977) (lf 7315742763)) (node (node (lf 5436219409) (lf 1597519) (lf 5436219409) (lf 5436219409)) (lf 3288719399) (lf 981901281160872082) (lf 974947)) (node (lf 119307817394327) (lf 855784546461073558) (lf 53332555816989) (lf 69826438225983)) (node (lf 14966579351) (lf 140200686117047) (lf 123709890961617) (lf 3309933))) (node (node (node (lf 188423) (lf 15435874344) (lf 188423) (lf 188423)) (lf 127005875364007) (lf 1925315) (lf 13429720636300764741676)) (node (node (lf 1220629) (lf 15034081376) (lf 1220629) (lf 1220629)) (lf 16040583343) (lf 121510599237781) (lf 137454121795762)) (node (lf 32437673615379) (lf 138001394393243) (lf 123709890977949) (lf 3187075)) (node (lf 87045020344130017658339344) (lf 4362584112) (lf 15369789603) (lf 12214919222))) (node (node (node (lf 84122371432581) (lf 105565330604086) (lf 84122371432581) (lf 84122371432581)) (lf 10994736874783114616866) (lf 15906480325) (lf 139104127393965)) (node (node (lf 117108257235077) (lf 138553498501216) (lf 117108257235077) (lf 117108257235077)) (lf 11879686289) (lf 5973385241) (lf 8389615723)) (node (lf 414348759850500108) (lf 139101174472877) (lf 9298167940976811344028) (lf 3326223)) (node (lf 123705863905425) (lf 1597507) (lf 1062977070778040484) (lf 15435874311))) (node (node (node (lf 9961593105864873607174) (lf 116560715481146) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 486415151055323172) (lf 6510223377) (lf 9372022478413690945710)) (node (lf 84022336846697872777953286) (lf 1499191) (lf 6241869851) (lf 68727732019293)) (node (lf 2214846491) (lf 34638576148527) (lf 140202699612319) (lf 3162443)) (node (lf 12013887651) (lf 55531042021381) (lf 1071984270166999206) (lf 116558433779736))))))
set_option maxRecDepth 524288 in
private def p1724140 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc9c4904a278de21bac44482e911e22364421892109e60c94367887306da24cc51349a58dd623c446c8a43101226944904a438dd61bb437786f1116e233c4d388f111b2243c4d28a4511c206945214a45834a233c45b81b10376209c44e8a1706c20f5c2338177033205ec05a8156934b1bac4d2887306461bac45b88cf134e23c446c86ed121e06944d28873064a202444e81bb11c2290e2778a418d6a290a4d2c1a50dd6233c37688b711e2236448789a705fe26944048a4111c2291441381b5064e2272522c6eb116e233c47888d90dda243c35a80dd09e61312520c6b509e2290a4d2c1a50dd6233c37688b711e2236448789a70d6a04344d2870b1482209c0d888e109de290e2d584550985290650b8328934b1bac46786ed116e23c446c890f134928fe0cd8156947b01ec14c4a3b88b2115c38c4a398592094a51bc6110bbd28d60658a188f071e0c2174a29835e0f02512c5af0b9923c637588b7119e269c32988f0943b162408a4a05819e13a40dd8114933b034451248f18dd6287444e86ed0de2222445b88cf140a239c4ce80d1019e209c40488f10e320d8c42d83f714521b44192884310e60b241b683be9453216c10a8607145128ce0dd8a31908628be16483c4945b0fdc2e88a218d5612ba4cec6eb140a239c510899d0d9e28ae42183f70c0e084c514c5d10b5e289e30a88ea944b14ac50dc4e71435287637586ed116e233c4d38a0511ce285c41380d1143a202451285190a9a289c4704a258dd61bb445b88cf134e28144738a17104e034450e88090e3228841e88a2511c214ac513c4e9121128964ce8a23890616aa4cec6cd1339288636984d9143f0fdc4b94a1d864e1b4c26c84f511c214ac50dc3f70965285e4788a0786c21c62502c6eb0de2222417488b7119e269c3768a17104e23c450280bf019e2024503889d0c2e1bac45b88cf134e1bc444486b30bba118450d86d1034a0c94439836d0781286e37588b70dda233c47886f111121b6c0b981390da20cc4192836d10e528163758a04943306c45084a178dd60344502c617133b1b3c502899c942b185c2ef4a1389d6284602d811a941f0c94506c4f50da5282e1af8718940b1acc1f883f71409282606784ae940f0d840e9871908ce05ea502c5dd11cd280e32f8718940310042f147858f221d1e21787470f0927fe03d829a93fb08b41bf8304920b1acc2de89050e2127ee38386a50b9d27e630385d5042a084c41449f7807e010418449f58b9e1a9438149f38c1627c6118824c93df08c4306824e93db2694389845d134d27ae30b86d093d3152427784ca844b0bcc1c98348844308840068224872301fc1c8877b8eb61e8c3bd49e7814e02424f2c4990991278e33789e18c861a4a4efc66d0b8217f24eec5790e69276e0f085aa93b306941e049d78c8227562de85dc93a7037c26349d18d661cda4e7c6eb131d273617082d90121272e24485a88eff029c15980908e7f1cfc3bf842e93930c1c18280fb046a08cc3a249c78dba1c0a4d2c7190e2a190c32989a48e53123c2694099884a026421047278e521a7439349c58dca0cba354c6a30d521c924e1c6a50ba127060e981d5112926fe3628383060d26f64d980911377051c1d383489367098c4d949b9864e1b4a4dbc4910a4212c24dac781085d26ce1d2834693630eac1d68090935f193444b49ad84ce0d324bfc39512fd26662b5872483270d241a68193133126ae1ad871484c309f4140861f04c126a63758714934f1bb44d2c6ef0885268e2ab83610e290e8e1d083a3012126861c98318933713cc4cd499f8b5e17424cec4d912e5266e06e813293330adc04849978b7617724cac2550c5907962d185ab032a07924c9c3b10631264622f845d0e21263e3398736931b1bac388498b8dee0d3a4c4c6dd130f18e438149858dc61c124c1c1e109ea04d24c0c39f0e6d25fe1cb809092fb0ac44bdc193012125e632a871292ef126426249758e261c64376890e92e7123c25749718ce620224b7c5330e0d25b62e885af11311d963d5876492d7196c38947738f561dca451c8a3003525a63ea88bb0121259e24d80bc92cb21e43e1801a92c71bac39a45eb8bd61c8a4b0c6130d9d257e1b6891692bb16fc2f0495b833605524acc07f085e1d5c3d5878092af1ae425b85e092ab152c26249538c2e1b3a4a8c4c908be1c624a7c5570e29253637587129297184c36846d589e61b524a4c6f10d7d251e2b5858e928b10042ee494389321afa4a0c65105be0a6c051869a927f1a0c2d3493d8c5e1c0a49dc0d70936131249cc2e7126524de19386d08ebf01c414d474d80fe1d343af49338d9224ca498c617126124d6173893384620c12498c6510bbd24be2d7892d846217c2495c2e7060924a626c8908924f0a6c14b81f504ed24960dd83c092470c94490c4f30da5247e24485a6923b01c414a491b8b5e246610785ce922f0b241de491585c61a6a3a2c00700fe1d043d587568e87001c3a2874292270c9427b49118b5e173a487c5410aa6110a486c4d912170344484c48f0959241e1cf83a906c9241629e854d0885240e003842f0e861e9c3c149018a921c4247fc4410ac123f6371870291f70d5c1a0829691f31bcc37a844291ef07640e4809091eb220c43f88f387ee12aa21fc43f003523c62a28559088523be28f85670b1d) (ReplayFast.packedGroup 6 0x2c061148a2495ff083c4f94afd8c2616ec2f085df15f7117c2044af98c2a1b3a57bc20f04a52bd6362830495e720d4418874495e3065c05c810a95df0d5c038829095db1ad42624aeb914a22f43eb874495d312242d54ae789121a6a572c3570ebd1e6e3a6879a95c719e42e0862c95c3099c3d08018956b0bec55a801695bf0bec55285550296005c37c834895bb126c2614adb8df6145a56cc5bd0d7d262e17983a913150bb617d82f908790bae17582ed0e852b4e23084c8953b118c22f84c89537051c1d3834485ab0d4416a82db137b25fc04881470689229e28586fb114e26d617c834c916f1ad426348b38d7a1322457c80b04262082455c2e7060d229e37d843d02a60bec1a6415382a610f2451c8bb04ce09ac007889f802e1eca446c3e90991218e14b82910c8a194400c800f04452136448826b001e2244133826b1067005c3e4481786ae26f23fcc6cb1539006e3ec801a8fab1f9441947d18f5e1fe23e6c7bf102d1f263e387c88f671f5445147ab8fc21eaa3d4c7b30f511e9e3ee87a68f3b1fa43ce47998f6e1e623c6c7bb0f19110e3e884428f0f1f3c3c3477d80761df21efc7cb07bd0fae23a83ea882b11d420a44438f9a110a00cc0190885003e0078442802f005c221401b914e006a419c8b300351fe63fc801a902f218c00d47c9911a006a3d5c8af00351ea640b801a8f4f22ac00d479d916e006a3ccc83300351e36426801a8f0f227c00d477d8f92006a21ec43d00350f7e1ef801a87db0fb400d44338866006a1f4c3e900350fbe1f7801a8e971df43a547698efa1da23a9c77d0ea510be3cc842e80ff1e6403f40078f32001a3a7c7990e9d1dbe3d3876e8ec71e9c3b1475d8f5626d23a0c7ab0e811d663d5878c8eab1ea43aa45b98f3a16e2217c787085d01fe3ae807e8eab1d5403f47498eb201fa003c749000d1d2e3a5800693931b1c4e4441789c2105a540ca811535289601f8a24937b0bcc4de478188e21e02528c3e714a128d62738a3493db0fa44f6491b8c16246a54ec4df15a529062a38a40920b0fbc4824a8185ba2a724d9c2f3136526fe17789be93070c9c4c14239808208e211bc041046d03fe01f80fe8b730f9c2dc466b88e219aa334c4710cd115de237857680bb00f402e448188d612023bfc47915011cf61d4873c8b8f11e43bf440987d21022030c04500c101960228064891711cc2454109808e0422085c0470215090e024824284830124120449f87da127a205c3e9081510361f4840c8b0b0fbc2e3458388ee16122c0c4770b01104e23b858287d70fac209467f88f219fa20ac3eb0829018e022806294ff0ae453f4ad7873e0f6a56aca270e092b4e24780f709a51d6e3ad807e95a314cc382473d8dee1cf23a0c741000d2b3e118824e959b15ec0d1497d814e25f2565c2df05ae0242564c14106652b1e1138308958b099c1a347a18df20d1a3c0c42f0cd21e043d587a095871adc39c45098a12141439c4ac188c6119414b4abf808e012418f4abd8022011c004804501d204b247cc87d11f12aee35c86b50c592ae6179835715692ade1798ab58df209ac1a34ab38cde1cda558c7ed0426200a556c45708c61a5a54dc353155a2a6a557c5750ae22562556c6f707320d4c16c89cd028e0d141a482f914fe1cda555c6730d291dae3b5807e882f163420b84d0837f01fc0df876b8eaa1ea43b54aa98cc61a521dbc08501060eda4e8c6790e6d1e8e23b84730b511dee21884390ac10e361c6877b00fd1d6e3d1875a869719cc4e88a70868b0d2c35b8344954f084c42a4aa58a12142c1a44aa3910215ac4444aa180e205c254fc6570d2d2a761a88a9b87320f6254cc66f152f191434b44a78d56129c2e84a77844e29da54ac47908ea180a549c6dd0e092a460e981e10abd2a3e3318722951b03b418e4a8b873a0e6c0484a8986a6203a543c215041a20f2542c3af0762024247fc43711fd158e24784d48abf158c21a855e950716ec53848f98f86024243cc6f710f223e2540c5bb0b7a19fa53fc62b04e929f624a856709a129ee36e872494f301c40e8817a94ef0dac1824a7581ee045a539c0ed09a929c633985fc94df170c35f4a6d82ea05c428384650ab529ae329871094d31b2c4394a678dc62996297870494c7032408d47898f1210ba530c4e9019e046a52fc6510bc92976113831e94b70b9c1844a5988fe109a4bdc31b06320aec4bd4a5786d60c7a52ac48f09ba294e1fb84ae94a316d42db8902949f14a42564a278d4e12b2512c0f301de1d1250cc2270635285e1fb8a24934f10442f949a585b60b54048497589de1b4a4a2c4ed1431243e37588b7119e23c446c894511c21bb448789a70dde1ad44ba84c3148211542d181950b0925d6375894511c223c427788d8928b1bac4a288428eaf1d5c03f49458dd6289c40489a5119e1bb445b88f111b2243c4d386b5128a117c5274945928a1bac5138809134a23c446c88b7119e269c528840111ce13b402d8a110dd622dc46788f111b225d451388090dda084c0648827142e0d8c44e8a3910b5294637588b7119e23c446c8a2710122694376890f0d6a293e26184c909b2016c526c0bf0235251637588f111b222dc46789a70d66181c421860f11ce19644a24a4b85de29261b68a4781ee1b2c1834a4588aa1a6a513c6eb11e22364513889d1487)) (q (ReplayFast.packedGroup 6 0x2c9e248851b09590e1e1c38724961301d4493413b82b604ec43f87ff10d20ba4584889316f22cdc191860710a208344f5861511a6235402d85af04a6173c160862f04f60f6c388836b0db60cba584c87f0ffe22ec584885105922c541e2836b06e606ec48788d911a21c4439c86430ca615e444fc00f113d2c2645d8b090caa0d8c388881d121e29161b98a28931f11840b9483386d6198c39b413b82b62c9c4c78833148a2e1c09d8617154d04ee303813b0c2e18544418b41110904ee17486170c0e033c5bd82c100b613ac5098b7f049e045c04d886d0fb623044548227053e03b40c083230c2a0c6c18e875707ba2b5c47182f705ea0dac1b088e704561e9c41086e5003a0cc409d8740970f033c424820d0c2e2e1a522c833019e2df41068a4517122de45bf886c971308340678b8796fe225a583c28104fe01b412d873f0ea129165c38b7916be193438886b30dda1b442ee8b07079e29125c3c64d0e321c441b286b30dda1bbc2ef85dd160e00dc2308455043e1a4c34d801505660b8c073808302ae05ca419c0cf1066185c58e8897170b084c5bf4b8386460f741eb839d13492e065a788dc96fb21244228b7986461b42583c6ef0da22d441918a2d91222c1a419c0cf145a20cc1af889704262de2419c71910661c54325865f0dde1b441918b50945b196c38886b30bba1b3c1f884d916e1263e067898f145a185c5538b7d059221545bfc4eb16492df630b8aa716f7181c5bbc05b04a528b60678617145a284a5b7c373078128b630380cf035e195438c8363104222bc2758a2c931f033c5b7898f05820b245bb8aa710aa2de636784d916492dde0678b7714252d3e2478b4e96ef06bc32a87190e220d8c37686ef16a6206c34d8483161b003c586498f96de263c4418b758426016c3078252931f0efc1b5837311e21c4432a8aa700b6263c1294aa7841a2a9a4c7c60d0c1e238c4c788e696df2dbc16082c916ee196c38886b30dda1bbc2ee8b7510fa29144b24b77909e193434d87110d661bb437785dd08aa2c5a5bac65b0e321c441b186b30dda1bbc48785df06e6087410d83c114521ea45a9881b002e2dce241869a96df0f140dd8b6f10fa220432686cf120a13642ee83f116e3123c5044b6f877e0dcc4788b6d8c9a1c425b5c03f007a045a5b4c363161d00865048021089e01b2546c36b044e2a325b3c40f0cc617f25b2c37b06fa1d225b1c5af0c16173a5b0c3f708492d7e38c8b5d8e2a190c32986ef16a12d6e372837313312d66076811696af089c18b831b033a2d56059810896a706ec0d7881e96a3219c00c800f002e1f325a7c4e9019614ac2564b498576090a5a2c6e5133128de2dd8a36964f1fcc3f88b4510062ac459387f506461b44303861516822012593c48f05d22c9c40286c70c1616bc2e786b10c5e1b6c3884b278c2a2d2459383bf0caa0b0438886950db6243c5a6c66316971b0c3914b4986d60dcc40488f1131d2d1e06280d312052d1624786170c9a1b3c36887190e22136419186b3121e1fd42ee837307e22c9c1b187eb01a212ba5a1c607168316bc59fc3f70ba12666361899882b7056c46b8807167b033c26f8b2f81ee016c08b4a1d81ee123c2748a1c965716bc2f94a1d8ff228742564b258c1e28b2524c6510d1f185c34a424583f21afa0adca49048a21d443f87f3164a211c17380cf041a2cd41b58b2f164a211c43d87c110fa1b141c583890d1e0d844088b3d1102056c38886ed0dde25942418b2b0b4d2596007896482b718bc0ad4b3d89d225c40d8852b0eb604542c7815d0ece03bc2b481428d1f0dac38c871507b21acc07b8309044e08c4442868f0d0a17fa59ac2e7148d2c961af8b0e963b0d7c58e497180aa06e408d4245949225c459a836b0706243c388862f048a224c46c8b3710a21cdc326867311a6246c46a42458706243c388862f0e2a0dac17780cf167a0d7c59f820d164a056e36584df01ee056c1848117048a0a02592c3610c5e243c326882112362c920adc4df091e03dc256815b02292cfe596885a967b0bfc194889d0e6e1a043684b3b859601a41404b3995f22372592c827164a208a59bc8bb06be2c2658d8b08966b0bbc5234b33909e194c58bc00f162d2cc600b87a69653124c2564b1387ee183c2ea4b078032005c00787c890671c5437787190cbe192c4488b1b003220ca4b8c7f516261fbc3ff897106d60e0c40488f10e221cdc31786730c9a201448d880292e31ffc1778933100a1ebc30a83eb0d96123c4958227160e25c43014b258c2a19cc36883c70e6d2c4e3fe835f162529261738b25100e29244434b25964a21fc3f98b29108e0b241df836b06f22cbe44488f1165b1ce4595c5650ff12ca65878363102206bc1e0837911e219543884b0f90fa2c3a593cb150fdd2c9617f83b906520b9c524836d05ce24cc591cb1910092c8603f87a50cd12c3e58d8b0e96272c6c5894b1f86c62c7632a871896371c5438c86ed0dde197c0074b198c2a1b4258bc01700321e3258ac2c9077d2c061c186c505de26fc580830496271c5438c86ed0dde197c588c019002e1f42587c7150e321bb4377865f12cb006400b8964961b006400b87a896170ca43694b098e2a1c6437686ef0cbe227e00c889e960f1b9439186630c0a2c162d686b0960308b45804b03948e1fe41b585650e71) (ReplayFast.packedGroup 6 0x1bb454e896498c705b40678a1d1101313607b83088db313cc2ab87f3019220420f2c0cf143905b662686d103ca21fc0b688830db20fdc27a87f309b2181c510882c8db33134369416d8c2e31340f2887f09ba252c44284110d8e05b42478b790db2217427a87f301ee1352626c1e510fe05b419383230fe620b459e885c8bb7194c38c41e582da21f4277854912ea079437786ed0bb6259462683d11481079627786cf02da15244ba87110e2a0f4462a416d82da079443f8c6189de1b3a0f2c16d0d9e13d43f981e50c42220a0f2c64d03c9285e3048a1695ff0b2457f416d82da318443f860718ca221430986d3110620b427a83f718c61fca632c1e518c221fc303862f142e19344414c6192ea05b60f2864d03ca19540b6887f1106079431783f713f105b62a481e50d9a176c0b687148bb721f435a86ef0dda130c22f896482db20b444182130a921b3430381e50c5e21f40b6865f0c96259424c85db098505b644182130a921b3430381e506ca05b462ac68d0b5505b60f2862f02da27a42edc3f10ba9079643e85db189a315443f84ef0a921c4435a86ef0dda2bb426186d312ca100c23084551482048c0b681e501c60d9404280a7002a09dc111829498ab176c4418c5518c23162631c4eb1443033c5104c61905a16bc3038c5f84262cfa62ec5a318b706542c14c598c2a221262bc3f71411315662a8882926b24d44164c558c42312c3f9462189ba1882629c48f0942137447a4c518962313e35585d0989b21f438987190dde1bb42a689648bb7176c626887e940303dc60e45db90fa241427785490e221ad450084c30bb61b3a626c87d120a185c2ee83f1091e1b4462683250d9e1fcc26c8a08989b0ca4625c4f50d9d31260d2813a988f1bb44b24c458dde1c5261ec7130e321bb461b4a0190fa1bbc3768c3d1402259261bc87d0a8230da621c6eb0d7d31060d8811493db193438989ed0d66177261fcc010e6930f643e86470cb2259261dc5bb0c0130d644084d9186930e64878b6c986f154c4b24c359546163a619c85d0dc621c2618c34f068e0d4c0aa4c2f86ee30b60d583c09857033c5274c298376298215ec2bb057a1cda612c2b518492b1617c8ac4984f0bec0a58348984b07ec13a4c238d82308620885ee983f0c8c3694c1d85ce0de418349a185e62682510ca211837084c2e84c19806a102a60bc5471445305629d85790b4922de45b845d15d9031e02780c702352f763198bdc9827125424b8902866b096419a457389aa135c24b87430ae5304617a82f707d115ce3c185730e91303e07a80f10e8930363648c0b846217ca54fc2df090e2a7a604c6b9098d301e1ae83dc8cf719ec39b4c058b4a15942684c038c1a10443638425084e0fc423d85dd0d2616b4600c6630bdd2ffe10689ee97fb0b741ae83d897f71b0c2b5872096cf1b0c2688b670e412fe62948704923318e448c4bf78c0217f415e82408ed30cc4057832f0662187c0a087690f112fd6290870495f716ec30085fd0cfa090400681f3146e2bec2f04bf38a521c025f8c0cf09592fbe429835d103d25ce26f897297db13ac1f283e114112fae26f890897d30e0c5a24be786460e7c1eb4be587020dfc3a44be394be211a5f0c6630d252f2e45e8bca8ebf0b6c3af4bdf892612ba5eec5b1123105fe1b8817f07812f6e15582a3049905fe0bf833093fb0bbc4fe4bb785de03cc5db4bd98d5617ca5ebc66f0de61cd25eac7830b661d0a5e9c5bd0bc52f46163837b077d2f3e3b987568f3f0b3c4ac463f85de24ca169c07f0eee0b4a217c63f085e1e7a5e6c7e7116a25625e5c7d7114a25625e4c2cf036e0f125e3c1a901e604623c2c7850a6d2f161cf8318978706141984bc180b6109a19ac189030a0cd24fbc9f70f7908262d98208977f2dac5c58958977b06dc3a44bbb8d4e1b9c3748b8d0f112ee603d8468976f0e041834bb58cc618b25d9c8cb0032003c00b87d4913f22ec44f4b118dde1bb43fe800f16212ec637686ef14592ebe37686ef1663193459842cb8596094a5d6c65314592eae24185a6975301540d6811a9663230c3298019001e2cc25d3c64d10a92e96326882097470dac39b4ba187160e243ab4b9f85d61e0a104c2090b9d2e761b58a5c973701540db811a96231ff437686ef16212e660da83c0972f2e343a34b9586e62c525c9c03f007a04625c8c3ed07de1afa5c7c46b08de16425c6c4ad089612ba3a3c7470f2214e25c5c3e507c212ba5c4c1a706e20f025c3c2c706de0efa5c2c1a7031604525b8c49109f612b20e1c76b038516e6238846f0e4115be1f283e70d610e1e372856f070d04ee09d85b91081056e41b815a966f198c2ff45b990721fb427585b90d9e185c3acc83d0c430fdc5b845b990721fb406784eb106e07b441d848f095e0fc41fb883d0c2e193448285dc83db161c27b415b801e006400b87988277056c09d887111ae201c44387e51196232445887e3019e0ba459b889b00b613ac5098b7b022e06ec0d381b7035e239446f86170d9e123c07884af095a0fc41f983f90b7223b40f682c10592216432885dd0d362b9c3598599150a1ce20f6c2e9077e0dbc3ab87590e8214e410386e909fe092c0f683328b731b941b986c30e460cbc19883bf0d620a8c31081ef09fe29443a685b896f7033c5c24b37819e0c8c4f58b8511c9))) (q (q (ReplayFast.packedGroup 6 0x21fc30689230fe6016c042887509de1b3c30b888318e608ac11784e508223214408854b18ee069443c848d180931de02d84e5190a204420884ef0f8221dc43d83c502360b3c05f80cd181e255424684d490f306940d78c171022152c4aa84c301c2102a1e5c879079606944168be310fe248c3f9808510ea31dc30a86170c0e2214645888290f32f8c43f89230fe61b4c277888110f220b21e5c82d18ee1b3463b861711061854442860717c621fc49187f300b6021443a887d0f8613946428811191606ec44083cb0a962ba45424c8b80b6084c27284110b5e1f0443b887b02360334643c6c70bde17cc08c825317b608ac1678c0e990b03240d7811a98ef2f8c43f89230fe61b3c277888110f3021443a8879059e0b1c0dd871b05fe1f0443d8ac398ee03d41c883c090f3021443a868983760f121e5c87d09de305c60a887915662592042cbe310fe03ac443887d0f860c8c60f8a4309de1fcc44080850796211c5c1835d102214bc0d88c85073e0b741ed45f9873e273434485d793021cec35b819f13250216042884707970c8c5bc860701d6221c4f58615105a220c636888483cf1cec37a8580810b06945f1887f183e13bc440832314862de40758887190e0f2c1ae88110a5e321456181e7010a32344c087390b0214142eb8319063a0bd464545d789321104084801505ee02cc18b8943099217e42eb8584991b1adc37a8319062e1604084873b002a322e2fc8242990f06945f1887f183e13bc440832301d6221c43e87c318d620442978c85073e0f544d28ac3832206545614c8589de30d2635c1d7038e2a2c6354be3990a136425080eb110e2f8c3f9832509ea2204247852913d623d25f1cc8509b2033c64388750c42220c4168be318c70fc44b94be380b603ac4438c890a62148463180cf0f8221dc43d8a131736069c5f18c8b0c5e194438188470dbe0b244ac824b05520efa645cc030bba16ec4424be3840a08345f14c89819e2b52643cc6316f1321636786d3064a1fcc631c82d16f6318a641c5190959320610985d498ff0dec1be895898fb186c5fd4c7b891e293a615c48f185531e644085291526222220bc417095531de02d84e10b1706ec08c40238c1a1044270858b00b6008c212458b81da08c442e822f044e11fc23e841109c21b1c3f98325063a0dac3e0887710f603ac4438a7d078206ac2c589590dbe1c12011c22b045e107423f84e10f8221dc43d81bb181e008c08d4c758ad615b41c84c738426093a4aec61712b92b0e561831898e30bd411e831e98df222433982270c2a180a636c5af12312f9e1918be7073e071c635c9a507a931a62df85e10bbe19642044c5998d21772551c4d9110213cc3f98aa3187b06ec2c84c378eaa1d440364c2387e2177250cc2e514312d1e24784d09443134435585ee926b170435f46d98a8213120b6c0f709c6291c35784d281d705b444089350fe61b6443f84e901d61b443038617105a288444146d9987a1b6443a89350fe605b444081bb105a0f14164884706c6319c4084a35854e0e42075c0eb121e222451a882d0db221d40b68881126a1fcc0dd87c3168e221462c8b6910fe308c340866f186e1c4262cc6cf126a05b427b8c230cde30dc62c4c2382da1cdc39a81a10b02150462c4b478c2a19cc39b831107d6180a075c82d01d62d1c4424b69819e284a5a3caf909b2185436c887502da220438d89350fe606ec1e282c10592211c55186550d3611ec2c840eb8db221d40b688810e3620b449a87f3037621f42f38b470d661bbc37689650ca603ac38688830b5e182c61186cd078a0b24310884710fe2da45768811017e2512611c6530db221d40b68881126a1fcc0dd83c505821a543318c228e1b185c2ee84550d361a4c159867e81d721f437786ed12ca194c38680ea968f2d1c4164c67819225123bfc69b0d260acc3bf4b478db221d40b688810e3624d43f981bb1546138c5a383c498b32db4388888318a718bc5b1c21316c52d1e36c887502da220449a87f303760b2442386550e2214642c74a358db224d419440eb926a1fcc0b68881187a03ac43f8a35102124d60b688810f861f0443b887b126a221430a8af90da21364279832507d621fc416885d091e0b9c3658c591106183c1fb821313861ac42d985b118a62c9428d8527168d316630a864d0b7628dc623c60103e62fda49acc4710fe2484623887f09e61b6443a8325105a217430686c904621b3c30b88830b5e316449a4c47905a311c441861709421934368832510ba1b6443a860d18ce16b435685dd0bbe00dc204899112660de44874c69806e1022633c6d910ea0c9442e86c904620b9c4998c598be20dac1bc86631112243c39b4c478c1216bc0b6888109ce1b1c208848f188e1342622c1b507892c3e587884694430fdc51046d998ce05b44408c590fe6138c36c86070c2e18544168883110a016c2088c3d16c221fa61ec87d187a190c3298c37188a2592633cc590fe605b44408361102203244a2882c98b31b6463186d918b226e4279887f091e136436384110b5e134436c84110d8e181c0b68c478aca2a8c3758c3e81d721f438c87130a8a156462340e581ca002c0754c658dda1c4a631c61711051b66368882d064e1fcc36784d916f2217443e80f718c621fc02d8117017e1b64064881106c230f438a86b50dde) (ReplayFast.packedGroup 6 0x352e28e89589a9313bc60f42078422081c3a1467d8c0617f435985c3130219f41204d478c9e19045d9476b86420c620e0c76b038135160a5854f00f605da6a1c36b06da1ce437b80229a8316bc36282310c1617ca354c6a9126533ce2628cf319e12bde3078af69a7f0b9c3648231061130fe61f85d09a7b0d5c1a44c0d8c1616bc6064b37844e2cda69dc6570c8a2eca69cc14f02f134de13586450cda18b269ac52b01a2123c26d84ac95b7053c56d4d338d721772604cc090bb934c648785410e211c36327870c9a1b015c6864d2f8a522a4a696c6cb061130fe3068c3e9a1b13b452c4d0b87c23432654c6c31a1531d62378c7498d70d7463543cb88de0f2a075c04101d505b6365816c981f00fc6074aaf88de2aba60ec6c51839322e361872098d3136c63d4c13801a31a25f3c35d17cd2f661f28c12979b23345e649bd86a626f2579c7b515e52b8617c8ae092f72f644bd433589ba322a178c2f106692fd63708bf494930b74524475f86ba1d7a599c65516652e9e3268ca8962f19545d34ae38de62b8a4b2c84f162d21f643e896499871be4661441580961052695c35702f605d403b814b0f390a0e467800f050534a60fd82429a4f14cc2564d258b52348e28285829a4309ac1a64d1f8c961c4a620c0f709c631023a2c05900a61d12144c3fb04321742143c4e502290a0e4678019002e1e72037c5af0c12173a014c06f001600dc014828705060a241a480ad08d205a40aa4d1d87260bcc18b4d1b815211a2112c3930de2089268cc2770529345e30083eb80960faa112c35505e6089405c83189a2b0d842ac87189a27089c3004b2b8c122caa688c6091681343e1ab814b02f1269e30485af134d34361fa83fb1205342e2b589990d4e1342684c62f1551341e36e87209a0b1a5434c84590152122a681c6f707521cda680c3dd07aa0e846514cff8d92308267ec04700920c7267dc80f06ba211267cc69d0e0533de39b873519eb06842c04cf38aaa150c0074cf1898e131422e840a97b3011c024831a832f2f6426a40b98172065a677c6670e4533b60da852b0b1d33ae28c871499d314bc3f54ce787260f52672c3a119c719dc39b4ce188f211dc39a4cdf99be137c27188d099bf1ffc26d880099bb1d6c3b3895902821b9c1984cdb837633120cbc1970211336606680510235335e2bc8cd58dea1ce2669c5c10cda1812668c061026904c609880270269333e2998bea999b002c00a82229997034406487fe99931b745324b0d91ce267446c481b90362c32663c4110d8615ac2f786a50e41279e17486e30661063e0c789e6998b016c276811a99871bc437d8bb285770adc15d82029977006465d4cc1802e003c0714cbf908a08344154cbd84621aba65dc017001e110c17e8b909973289c3804cb78dbe18c438145698a3e15a42c74bd58b622f5247ac52511e919f633e83a10e6d32d62618cb387e21742658c76f0e9132be151829f0be1295e0768a56995b082c3a14cab8caa0d92654c611132d329e2ac86530e2d328e0eb8ca2994b19b42e085fe9947071c0484a838c222a0a650c6730e6a068439b4c9f97b2134264bc1490a2d32563528706905b1b7c31a87028047008c4164c6f89be03dc067811690ef271c3828a7b0e4613ec228861b0f091f0e07b81188047325c442861500451f0628e852d0eb903ae11682290e89008e075802310ba1b2c07b8c95061203ac011885d192a291c64f887f192e22143e183eb0f8203ac011885d01ee318444084e300b6045c0608877019a08a43a0887b19422e846374ca189c606e408c4c9f8046217459e80ea993b033c26f8c7a99370b7432885dd0bbe1a6c10e8455081132661f884c2992f008c42e82e704621b2462680ea992b008c173885c8d5f1b2407b84e5082213543578308992718546474c9186521b42647c673069629c430185c305760902646c6af09a9322e36480f70822158a585c4ef1615321e1188c7986f21b144954c7797a21e0261ac6c50c02089c4954c0581ba132a075c0eb10592bee28e88f58dc21c12441c7050e06114428e87828dff1b1436e87050b1229ea075c7f30dfe220c30b86ff110623d4442860d0046217411886cf0046217436480eb110e13d4279888110fe104429487050d4a17ca47ac02301d6221c3e189610c260fac27a84f315f631e443f46ff8046217417380eb110e183c10988f509e630d437f89fb0b96301461fc6c9046227bc20c85f28dff30d41f8802310ba03ac4438519098612343658c3f0b9e1bfc3584c3f81d6221c35285cb0e0530d62e885af180b2be444248f58b9203ac443887f07ee174435585af110a185436784d909ea23d4294888097c7183c10983f713862fe2551c3bf078a30bc1ba81bd12b121e616781bd078915b61fc83f314a1159e30b86d6879715b42b38958810b159461f4023905a03ac443808510ea0f2c4448be310fe248c3f980230c2a1b3c277888103762a8c23d89c70c5e1a6c16083c49023198c5fd402397c621fc49187f300b603ac443808510ea0f2c44487c110f6221430686c1102222040dd84ed10f230d428e852d08222a8c08c811b004603c40668a510be521e65f1887f12461fcc408888109da021443a81bb110a183402d87c110ee21ec36786171106084c2d7811b019a104464348118796222444286c117c6)) (q (ReplayFast.packedGroup 6 0x21b40fa86cd16f621a410186971abe3544438420388b611540bc8add01c21f320fac69908b21a520bec6151a0905ae30b864f0d29019601787bf10ce328c0e389cd00c631940a780650e3221c409c816b0d2a185c30a817c82d719c415c867516a221bc6a8886d0e1a1acc35d834682731bdc6724127805e1efc43381c7139a0f52032c02f02ca052c0a781630f7e219c65181c7139a018c0ed886b03a6075c0d28c65024e2d44327865308be21c443687f1044204e403280390f9a09b41a386b3040608ec6a8886e82730be445987cd10d200e40268a60824f18bc37c864310e233944e3887280c7098c1a2814f02ca049c14b402f805e2ff4031802f05ba31943df886712fe01c40bb88fb029e049e32b864516a1018e433802f18ca2c74438885d18660ba4031812700e21efc16e83d9074621cc1b5832f066209e4193882b0fe226640ac886510c21c0c6b484510c3e13fc3c28b7b085d049e16e817702720ccc12a893d052d018e01782dd07b900be63287bf10ce00bc170806302ea04e4093887315020f6442e836b02d6361a0bec86f1aa221b20b5cc65027f243c38a4127805e3194031817b00e605d4170871b024e21c46c283d916a2053c1db41278e3600bc632806302ea020c093891f0a22160a093c02f05c221ac1ec806786d635da031c02f05c20f740338871027e21cc01782e107b20dac0b58063091235dc435406385c202b4093802700c505ae09f802f05c221cc0338871108a028c4c4886d02fa052631789c6827f019c4388845005e0b840498c650f7e219c54083d910ba30cc1b582e9065e0cc412d825704b204e40bb8073014605244368215027d05260b58b51029218bc0bec6170d3505260a4870682d71904337869682931bd40a487330c2e1a620a4c5170b4e1264435852910d104fe438884510ca1ef443085c90c7235ac27f81490cc2189c34c86070baa112c4ac813f1a15052634b869b0ce6181c488886e80cf31945af402f83ea217443387bf00ce0e8c43986e51a020f341b5802f18ca0ba4198813902ee00b403e843708ce116c34b869b1b12185433f4067908a00bc68081f510ba31943df886707b20b044e6882b00ce00540068b7f10e2363465f886d029205ac06e87f109de016c4b082530c1a21ba0a4c845005e34040fa885d07b2019c63288670f7e27340068b7f10e230cc6c6886d0b7e05240bb807d08c2119c6b6416b864e039a0a4c86b017e0ba443387bf139a05f441588650f7a218409c816b0292066c4f3833304b6095c1c7887315261474296832712b21fc42768970871f219c3df89cd02fa0ee443288610e361cec6be838f0d0a1a2c5a88779088a11a43ae83f1080226dc4344d8d8c7223f25bfc7191b0a194c5a8807d029205da033c82b10ce1efc4e682c1005e340405f8c65064e1fc465f8d8d10da019c3e680e116fe21a2033c02f108a319400580b502ee019c03e828108ce18e468a88709b1b185c6c687cd043e02d40bb807d08c2119c2f24d8d806600d401685e502ee1904327814916a107d6017884518ca1efc433897f1ac221c46c6886d03ea0f626c8c14f02ed363e29484b283eb273416c8147137a05dc016807d086e118423382750b7e07d42f14d8d90ce1efc540898910e534061ee88670f7e3404017884518ca0b044e6882b07ae06640bb8067005a01f4230846708b634544388d8d1b1621b26c6c639041e0a026c5c6170efe1772017c02f18ca05ec2338d1510e231940bd802f08b6119c03c846100ce05d44228d8b028a06643e683d9058232fc140863910da185c2df85dc9b171efc43389cd01220f646c4c2bf0d2d00be6328175027205ec3df886700fa00bc4e683d906d60e8c4bf887310ba1b945e94d8793ce21c25e9c2e9066100be632817b006200bc0ba8067029206645a8884507b20b046c28871197e0a04317863917a621b26c2c6430e3135f6337873a9a0334046be81c71399360e39282ad0e4136060dc8055023135fe03f87a49afb0f741eb82e1074535ee35987389af3033c5f54d738de62aca632cd7318ca14646b44d778dba26626b4c7bf10ce26145498d6910b935ce63287bf10ce328c0b481d70a3235cc137898510b909be4bf826f068935d6662882a9ae731946b3886903a61fc40ed886b09d214646444d7189161a5a6b7c5191525319663288709adb185c2ee4d6b8c7235924dac6f9136935a654088729ab319042ef4c658a8a15646ac8c6516a1359e2aa854316a135662318d589acb1b8c3834d638df61e860a783488c5318a43d04d618de21c4c6afc6f10ca6190c5a88d5d8a8a1c526adc713194e35662a28d578c862d426aac6430e25354e473837910d935462d7882b108a228e30589188053228445c87d30052228c1bd837d1792353a014c5c90376043445088b90fa61b6c37186df0dc221fc3448bc905820b1c16488510052256431b8abf8a5a1c22014c36b02fa0ddc0c3886905e62afc40e835715720d1c1a4814f113e00a432b89fe8053099c66680290f652afe2978ccb02b900a6131896904d600a444f48a391b20dac45088bb11721f4c3448bc905820b1c1648851196e1c0c382862f0c6e14bc28e881d12b205f41b8837710fe21a417986f706ae2afc1a48817184e0d1c0a78ae504ce228c3d98029890e00a26a7c6dd196e271c3828d4d8c6e) (ReplayFast.packedGroup 6 0x10142f24ab5810e2adc55a800f17212a562ab884f04d6203252cc4eb18ad11661ad8458936f130c01a84c49323130c26289911831232e42f802f101d0b4e08b811b0302026c16948c78b821be469b48c38bba0fc421448bf962e194442c48bb8df223a442c85c11a6d111e2c784470b21224646b88250aaa150c5d9486792f22142427c5570a82154c40d48378de21c523fec2f306351cf61aa871288f30dac4ec447780ee05e223ac0eb061111ce6588238887702fc08b408f8a32312408d408788e611e404389b71186023c21d87fd064a20dc43384750426231c34b82c113e510ee4db88c3010e11cc23c86930d2e181c16088370873016c218c21304a5023e23b8891086222fc21c87fd09ea023a21cc47908e6021c23b88910d2618544638431117e104441b89b71186181c02d8cbd09ca219c6a48b61117510c623b889108e6021c23c869705ba213c3498615118e20dc30389b7118631b4465873d08f211cc043847711221a4c2c388370c2a231c3fe8cbd10ce307c27b805b09da10e421d8431152a1c642ab8a58952b10e421d843106c2296640d88cf8362298a39ec47908e6021c3498615118e1cf44658a59119e1b0449086d311761dee26c8af48e7b26dc461847908e6021c23b88910d26185446385af0d2e0b7442788370c0e246223bc08708e611e441b84771196296434988cf0c2a231c360873d10ce1b4c26c877b117e2a543fe892311762bd6247856b15c310442684a9588f211cc043869705821a223bdc9b7118625d427a88bb16f61ff239ec83708f211cc043847711961a4c30a88c714b2233c4db873d118511d630a84748e7b10446a044778e7a20dc433847908e6021c3498615118e1a5c1608477190e0efc6a188ce8e7b1bf441b808708e611e439e869705821dec45f8bf91176248c34487fc8ef711cc4db88c308ee25d445d8b7b0ffa13d42d485a303aa1dea524c0ed09ad26de043847308f2185c34947a385921a223bcc1bd0e99080e1778202811f07843d140878c5e10e421d89b711862cc43288d470c2e1de4047808708e611dc23c873b0da21a641e682e2936f20dc31789b71492213c107808f010e11cc23c869905820b8c5bc886708ea27cc463447588ea023c23c85fd152a170c12049b7906e18bc21c86551a76271c4db88cf19c21acc23a84790c2a17f239ec439087611dc21884790dc61b7443e873d119d2b76166895895031d7416282cd0ead29663758ce0949318544dbcb63118d26d6164820d04fd1de64e388ce872b154438a428f8ef204e2133c189022904e61ab82670272004c147839515360c4a14cc8d3019e200a09cc39506ae004c133828f02720b5414c4139936a0d5c1478395027226dc160836b077e20ba4dbc267053126d61ca83570026099c1478345028e0c4e56582988273099c1ab8013062604e41a2814715950c4e1ca835704ce0a3c14cc657052d04e61ca835704ce0a3c09c8657053104e600982c106d60d5c006813904ce0a3c1898205077e225c44c89f310bd0e561ab8013001a04e4133828f003226d40a383950026003409c864500310c2e10988e286070c2c35183028ef30a3c1338013001a04e41ab87790df2006432b829903e626da08ec23d002a31c418b811d0211279e19383dc936f07e430a8d16935b0c8c68e46ad8d5a1a7c18249878aaa05ea147c013001a04e41ab807b051e2b8222cc6f1129d0c4e10d8459053102960cc897d05620244052812f026e0c4c578477985f2099c1ab8347069a06641478013001a04e43bc464984ce004c006813906ae1924570834500f6051c3bccacb0a2d1926009828f0ef225f432481991595244636588aa8c93099c009800d02720d5c0bb89b50aaa006222cc64908b11de614782670026003409c83570a2d0a3e1338013001a04e41ab82f900f601c400c897f136217144da86f90332205c1da82bb057e0a3c31646858ad629ea338c65f0c96006228bc2970cae218a22cc65d0031112e43688e3190e225a1cacacb052d0e3e0d783c484df1bac136c71308c61c5211dc05914b101f60ba8179014201f2101c38315e905f62a0855316a104e61ab814f0df60bb44d64127872a0d12031c55111e21c52017c867005e075c3df806312fe21741d188730dca328c15f82b703b6071c4e68c6502fa21bc093862f16ba1c0c43841278e321a5c34a88710c2e21b42458d5100f60a5a031cc65005e06940e981db0f7e219c65181c7139a018c0938139108a2c74619887110d61fc40eb8c9d0e0621a4317816b10e6204443586970d2a1b346ba848b017e079e22a84ca82d719dc0f38ce48273319401781db0f7e219c65181c7139a018c09c827910d6219c110861702d627b434a8c330cc619dc5fd8872827300bc03181db10ce1efc0e389cd03ae319409c884502d61c644388c33130e21b40c9c6170bca1a6c22a848a82d718bc5ae887118661c0a09cc02f03b6219c3df81c7139a075c651882b027221b40b5862f16c621bc30a86751a0905ae14989ff057235c209cca490ca20ae414940658a522612031c02f10ce1efc0e389cd07aa1efc433802f194604e4439802f0f7e219c65181c700ca075c13781db18ca1c6c0318b510df6064c35e841315b5018e01781db10ce1efc0e389cd1946018c032834504da29fc0be886f1056074c3f88c6502d6)))) (q (q (q (ReplayFast.packedGroup 6 0x62408c48c3903a214432ec36312f10a3e2a28c32829b043414783290772230c0a6865d021a0a3c19483b916f62d7232ec10d051e0ca41dc865d19e533e646e86c910d5197668c86cd09b21a842dd814d14120fc42ee862f19f219725c5c715078e1ce232ecd190d42053426c80cf095a146414786c3187219720a6c28f029a1b2c434424183e60902147cd41196235041478d171a952b9e0678cda8d47347441c45ed96f6225a152c02907810a3e6a08cb11a82346467986cd09b20a3c3508d4b019e12b45b58b9b171628245c683f11a9a14a429985211aa2016c50983f9022e069c35182a505820b24636865114be08742ee869b15ce07e4359847b0b3217b439c87ab00222a12351c205041a297c63642a581da016c34e86a304a6092c3068227118a03c46af85dd0d760c7c1b583a900463374152832e9abf18bc3288c6d136a0a041528c369aa32374306805b1472214c3288a5f040a094c2f682c108f61a6a6a6cd4b0d42033c26c84ad0a321b0c61c8b609a97053468945ed8c1a109c2f6824e9473083451c4d419a321b34678828e9a6f19cc2ff4d198d9e05343508d191072185c68eca5910793466367814d0c2a185c6898d1796f6308a689c6c711a925ae1b1896a829b05341478d130d9a0fac4618cf300b6345c5ae860f0426093c11386730c05345e67983eb1505344e0a68af919e534062a98a2c99e733841918b7699c31b1c44c4cc18a9226425aec897064633024cac895064621aa461c82f06461b2c41542478a32132a0a6c99509de1b3426c8b5d051e1a7c34e8cf3196231ac02d81bb029a308c65f8213078a27d416782c70c6e18c45c98119171e17441e0870507c2064e0c48d4a829b0a3c5ae899509b21b342778cf318d606ec658805b0236032452b83b9021a0ca40a68247040a083463686510bbe16f42df868905821a540c9867700e22b9468c424780b60f1416082c918da046412783c10ca203b4113836b0d360c7c23d86bb118505362e481bb09b2016c08d80c914ae02fc34e860d115a23141238205041a255c381811918da18bc0768a5f0bbe100420386bb0b7a16fc3d58017029a02f2123c1bb078a0b3c16482c7048e3382679c3b9021a0ca4678c3eb06953386351811b019a1a7c34e81190e061c14607852d0a3a07c430f842e94af1b1c4114995877204341948af91962254c3678b5d051e181c34f869d0d46308c10989f50c5e174438283f10a32130c26586b90d7a1ad424c80bf00b6336c129824f18d6089c52b81a50776305c57485ab0d0e1cdc1d48a850046110c4ca832e94af0f0452b811299831b2c4364cbf8c1e182441f4cbb897a17942ee81f90d7616f400b8443001e2e42658c6c7107d31ae36388dc98471b1c4714b7f8932056a5aec3b9051e04341948c6b18462d7436684ef07d61b1c1a588dc96bb0a3c36186eb0d9e185c0868af916fe1cdc1b583c1077e06940d78b5d0d1a190c32a884f18da16ac651c2c9107531ae63586cd07d61b1c474834b869619cc188860298d71b3c30a8b60984706ec1478c2309b21b3463583eb0dd60f141e0836b0e7215942c785190e2218bc1a5865514ca31b4164883d00de20fa636c6c710ad31ae26c81bb051e1b0c37583c106d61ce42b2858f0a3230e2611c6c30d9e0a3c37581bb021a0f041b587370c2e2dfe36786eb0cde1a043888d310aa6155c00b8c57001e006422183ed19e12dde36586c710dd2d8636388e896bb1c44480855716a52b0e3758363129d29965438aa7105128ce17d801a851f1b0c147885b14662384421820d0d9621cc191889d05922ddc30386cf09de0fac46c86c716f6016c47588e7049616ec6894a338d860a3c42d86c31466299444e4a338d8628ca147c6c3051e29961918a68851f1b0c421810d065222741478b610d86243c47682ff119a1f9c47081bb14ca239c5bf83c5058e0b3c5614a658d86243c47688e1193a23640dd86170d6a1adc35986c30d9e13641f586c700b623ac08d86010bfa02fc328823d062a19b42ef85dd043a10043ce82830a2a02f2147c6c3021a0ca44218b5d11da0a3c4138a6516c22382532c69d14c90a3e361889d051e2d865af86c30d422be426c86cd09de23645bd88e70b7628243288c22851f1b0c5af86c311c2327446c8b6100462dfc47385bb0c260a3c1878d1696c31b0c47084ed00b606ec17f87e9119a1f9c195881701262d82147c5bb0c26258435f84b70ca234ca043c087051d04e604381388627021c1894c65810e33ca338c0870ce1145e0438516814b021c0524649810e19220c7c087031d315e0438cc09867021c65d4c19810e31aa2fcc0870bf12f9e0438be697f3021c6514b83810e2e0a4f6c08713d9003e043800e802f021c00b4b1b810e2c6a56fc08715bd269604389a485ab021c16a4863810e218a4dec0871379006604380189517021c545497d810e25f2542c087150926c604389b08747021c1d14acb810e2b2a4bdc08712f5273604389cc920b021c4824817810e205a4bfc08712fd0246043809091ef021c47b4b7f83761b0c46688b50fce1a7435183c5058e0b3c0bf87030e0a32dc6a64b61878a0b1c1e0811903120e425aec6c3113a210c5ae8b5f8d8e23aa5aec6c312f20d8c41381af15f2032426c8a108cbb1b2c43844058cba101258bc0e1156f100c2654405843a) (ReplayFast.packedGroup 6 0x37361098d1082070c9408186d29a0315046804dc18312134a289c513093d36fe58a88569953332446b4b49828e376a477c44711de2562451c5af11452aa62ab836315da1c5a534cdcd17a21b7454987030a5a14742178959037a28ba3b0c4e10ec1027e04f859092f70b0455441fb85e607ea446c0db11191db63a0876d046d223606a801a8ec306d42b5841109ae29f42688ca90d4e125c1be8bfb01fe19943b084470eb91ff62088ca8838b0fb44464139838a29a2081cdc109b2040c44e8895113213cc57a88928207370408188e111ba22f4452883b064a13cc468848f08221ff446f86dd0272008c1b982e9172a271c54984510a421dec4bd842e8ef71994391413989b220ec6da881f0ef604e442947fd89e62344247832511ba1ff401186e505d227ac46d897b8b5e1ac2441c36312f2195437686ef0e3215646b447fd91ba104427988d1064a1364378883b0ef6214c18dc35912f1040e6e0831b020623b4475832509e6236420885291a6a209c3fe898500451ff642184d90ef6216c09cc4d9027236fc17987fd16920c623bdc2f3162a0dac6df831882071dec26c82ff021a0c94279883911aa235c45c88a1082218346648cc7103a199444188511526146469482f312f6040a441c56b0dba2c541be84d109ae125c07f876311051dee3bd8a8d9a5e23a218dcdc109b20c6c42188eb064a13cc46c860d08223784164820d0ac609345468b149bc334d441388f11bbf197442d4dbf81da158a18dcdc109b20c6c41f84f315ea20e218dcdc1063636fc6ef84f31b7a214432a8d291b3b1bc46ce4ddf89e620726dfc4d90ad633b457a882290cf25e4406431b9b820c6c69486f106b60c944338bc306d62c5218dcdc1063634a65ad802286370c94179835b09b21dec6df831a97870bcc1a38317056b0ad4694486789e61bc4433431b85e61bc426c8857064a04e44d9856b04862f0c18d4ddd813a06fa1f1c3e307ca15ac268410386ae040a6edc1c502e1376604a81c09baf156414141fb83f6375a550c01102962a8404841fb863e07ec1a34dd7863e0d1c15a82429bab0b244294dd3877e0f0416481b51019242e295890a9ba30d8c3504dcf8d620cc419985b106de2f3e5e7825e9b9b0df46164dcb8ad62d1a6e4c03f0086158a6e3c45d1b8d24d62a08553096a24d435f8443001e006400b83ee9b07360c4ac4a6d96b6221a081c08714da040c0bd80770f65371e5d3864d081200dc51b4dc59072202c2b58cec9b8734bc41c47819b061e04390497b823e25ea6e0c325163136fe164856b077e0dac18c8bc381da1ca2536c0d501b61eca081c2f30206052c05e8bc314d936f60da8a2e9b77126456d4db9841a183c6dbc63913e936d636e8ad0978704ac4bdc1d112f51da65e18768926b1bb449a423d8b8608f202ec425013201726d9c5531a27003c00c8d129b631bcc37a801888e701042394daf81b6017c0e8812e956b110c55a49d3880e274a4e8c6f313a136b637b8c269b5707740e580909b530c9c5064da7864e27aa6d2c8ed0d8a21c26d1c6c311d9344e00b87d094d30744048414d829a344c5344da18c8e25926cfc00f002e00643d34d9d86b21c4a003c0070f49366e429864b1ad1365e3098c3a9a272ddc658c3eb1925317e3758736980b155c60240ab8d2602ac34a423d847a1802611c61518bd1a7e1a586d0829b365c0a68d99064a32c449186d11a26181c30b869f1845366636388049b2f18546cb469f84260fdc34f85d09b2f317c5344cf1864a1b4262fccf10da129a662f86c314d1346640486c50fe12e761df8b9d0495317e6cb86d11b3234644a589230c0e1a7c361884311ce317c46c4d999b2e1b440a686151b25365e0a683251b2b1b0c4044d9390121b044024d8d8c7227ea6c4c01100121eaa6c3c5450ab22d426c2c1b1102535d62a98d689ae30ea4179831e9adb12844278890814305d40bc8191014207a26b5c35b0691079e0f385aa9a8315346a04d69802e003c00c801a9abf003c10f4d51880e1004221801700320fa26a6c0170032003c3d54d4b8aa6350632c898c9a3b16fc35f4b178aaa2c5a68bc47b084d33ce0d2811a98d703b408c4b5f8dee2d7a5d6c0e109912d7e17986be94af2b6c0ad46a38c862eb20c9c677012105360a686d30d86295c6798b5f032633845bb86a31a26033c1cf84d91962016c08b80ed06320c7435b8d1696c323945bd88d694af33cc6588cf316ee1b0c5af8c6b16c2064c670814d0da6136436886070d3e016c4678a571a3a0d74636891913d6308a68ec39f07aa0b04129820d18da33f45f34c6b8b0e0534369810d18d613da68bc2f5057a090a635cc6b19e6053436984d90d8632c402d88cf14ae0d843504c6b99e6064c6704a6198322e0a52cc84311ce2dec46c46a1921e253a0c9c14d0d42064c67986a31a2e344c52c8c228d4725d4635469d91a2154440e42a58e2a192c2a2889e832733cc0dd814d0da613643688d171a32064c34e8c9d10720a94469469d8d421a8c0dd860700b629846428a3911ae214440e86eb06c61c4c38a86810c862ccc2828734832733cc68b8d190376053436984d90da2181c34f869d1962308c02d8213190a295c1298a39059e0b1c6368ac3172604642e883e107ea2d843828cb7171e064c1e04d198d862d7a68bc14d13d533ce0a68b1896bb)) (q (ReplayFast.packedGroup 6 0x6fc0de812f04e3226c06e8a930a5e204a097c89b0dba04bc26241bd9136040c42f88990dba35dc1c188750d52225c0de80dd102614bc70341bd8936126435a86b91132226c36e87c7037a12ec2038d51038a1904138860d176a331a0dec4cb025f146470340d7837a00ac417810310be0f0c0df86ff070621d41a68a8d025e035c6f2412f8de22a342678897025e131a267c9d30b761f2417d86be869b00ac081885f037e0f0c0de86ff070621d4173882f113208c438080d701be1f2438e8c0d069a133c184471d912e16fc4a44701805620bc44c81bf078606f426383f112a6225c109860b133d1bfe42f8b05105d091e270860d0822327a0dec02b020606fc123885f105e254c44b81bd0d530b9c246834d8c1616bc358871d125d091e081802b0ad620bc42f81bf0d5206f657c8898825f084c1f8860f15f225b2015c103005620ac1bc8a951aee2102052c64906ae037435e86b50932126c55483ed162e01dc007826b069a029447d82910c5e00dc123870080572a54081802b025e0de40818a95005604bc5cc86ff104904be4388cc9101d00ae54a83c3037e040c431836b06f20df41bd8deb10e206f43df80dd06ae192455484c5098e359c56f826b07d20d140158af102d204ba554c64906ae1af435a849909360fb41a38b17117709ac00741bd90ca21843de8845145e06f46a7882d14d1218e1e18a95037e040c6b086ff10c629b237fc6ff0781218e5548b1501ba05642508863098a224449c88ba90c71f94324835701ba1af435a849909360fb458b8077001e09ac1a3834d014a218a6b0cd7710e12aa658a83c10dfe216254ac103152a0f0c415837915522e644054aa988b234a254ac3c3155234a422c8d751ac105561ac86f10d7a126424d8155152a09ac38b865f103505561a38155069935861bc8dd295530f0c0df8103155237ac6b0880f1bd606d43788a2f06362112554cb15108a2e64554880e951b170c4a4c2f912910f0e1e188931c0a226c29486dd0206217c6ff838907161f14447810d15a215ac26d8a8c9c0f1c1444d4e058786040c42f8dff070621d4449882f037e1bc457c88991c0a242c3898c53112d38161ad8d351025380e1ad86f10e2a380638985450d4537fe08183c3105e217c0df8b0595f224e444c43c3878606fc5828def95f220fa582c3c316092ca60628b28960b20e42f384e71bfd0f0e1e18def160937ee49c8dfa9bdf0de45cc4b05960a0f0a0aac19902a92c160818b05199221c2582c1b516de28bc0118d7510890f0e0df8b050786321c57c88229aeb1bc418d43c3960a0de46ba8def0ad635d458281031bfa22c446484db091e321c4748df911ca0ffc1738379183a03f41e143ff81a60ffc25743c39be20b3c0de83c29bfb0de453d4dfb95f223526f9c35b0de21c5413687130a8a190c44f4d758ad62c141bc8df31aea008a6f9cdf3160937e61f58dbe9be70de458a86f106b61c5438985450c862cca690c2fb0296348400b4dc595f2215a582c10310d2203c2b581031be62c1453d8870960b2c5442283631aea2c140114d758dca1c923bbc23104050b4603f877705a111de06d8476837f13cc0df47798a8235d2181c231134d06fe0df84d902060c0c435889511a2207c1bc83eb091e1de2485c61713d91de641d886b11a2034452988db1b7e24e446e4303837e136418188131216224a181c1bf09b237140df810309b20c0c5cc8379036a21a4295894686070fac181880e8e4f06ac3bc430386f215ac49c8727104500fe01f8041060506fe27981be854b051c0ba40318062102a0dfc103037e0a9444a886b1076321c6eecb1911b9375622884fb17a90a960df84d9054a20e458c8dfe854b040c0df82a51126136458c8af511310a961f582a51baa37f42b583791a5e24e447487278c2a1c9a6dfc6131b7d37561528dfb06f2375436d89989bab2c641bc8b15127225e442b42a590d20a946978870854b21a46ea8deb06b61bc46ee8d5307ee183c1524ddd8c9a1c4a6eacb5b162a008c4228dfb160b1bc44bc4a8d8b1e37742c641bf820606fc44a83eb0d9a2344247886b06f220ec64388dd1b7e37e446d860f07ee2a3446f82a506c637541df4a8d85ce0de436e8b0518690a96389862f190106fe0ac84d9020604341f586cd054a223c3e2885f105e224c2b58a8d07160e2457a88991b7e225c109860f0e52372c180824f00b2106c0df8590951b15ac417885f12721c9c44c42a5854a20ac41c8379091e34bc4208dff151a0d6c01186e51bc216b461a4a8d905637e45464dff95ea20fa546c71504da1c4c2a2864302b50a96546886906f22c544288d291bfa0d5c1524dfd86f237be6bb88d6854b3674378865f05492a365468def06f237ce6f58d2f10e235861ad8d609ab7356c38a4def9bde37ca6fdcb5b06b6008a6f7c56b0e4f24ac6f787269bf31acc61a4df39a5e2d6c438802306b61bc438a8713162a361c32588449b7f16ec5fb8601001a07cc57e4a8d951a0de46f94a8d9be624e45468b5b00460d6c37889791b7d37de32d8d9c9beb0d6c4f64df395ea21ba04fc09b013d37c6182830701f603aa6f7c663044e180a6f6c3f710a937ae1bc837310b91f063e087569bd308ec1e54de78dc637826f2c0df0f9104ce02281329bc7003c2044de185d21ac2554c65501ba2aa26edcd2f11c9) (ReplayFast.packedGroup 6 0x1fdc36e8805152a172455a89c7152614c42908b150ef610ba55ac805154b0dcc01182f306d6104430684dd091e140c26a871f01da0c7c11385f4952b18345588b4110052a360a48c02950332f44364a69834e2ef2513c9c70c5e318c4cb49d391ee05da3d0cdfd10c908460a589d302e9081e66187a11765013e14e837300460bcc02783bb16d1013e54985210a621b741e281b716ca31fc2da804f0422081c17584930d61013e06786dd091e137c35882eb009e28665ac8b9c93a714fc2a782179a421be400b4145842e1742083c107028a02f24d5c54d0e21267e2d78b2b14321ac24b6c099155d140e24784dd15c1050e28184930285252638d84a1077200a2493c203166e1c8a24ec14b0142343c05e807b0d6a1274690474b84561d2a15ccac108ca2ab415c8926928f2e5c51344a5894a174a455c80b105225e432a87190dde1bb42ac815a914f1c543788b0e90c70f9c1f085d311511c761648af6825f01641294029820200a43fa8895112613a40978c2b11350bb637d814f05da0d222f8c2a90be104be014882f00521bf4080889511261fd40678b4f102604bc6bc85190fea04ec0d28cc4825f1bc4014835b1c02031e37889aa80530404063812f00511c0602381fa80531ffc4688925005220e2138c82d15b900a646b86dd117222843e98029138e31f4534412f818e04bc13888df0e021c745e4883a8e3b2a4c299881f0a42271c228862f06e6008c1bd837d06d61b743eb88a5117a033c5b28bcb105a32dc30e885311b6021c1ab8617091e25cc35883f105d6177400e86b3184e006a380c6dd0e460f041df89c715260a8c0db81a708a2186c2908bca8dff185c32885df0d6617ae40b82df15c90a7636e872307822f445e489c71526069c3ab84510c3614843ae4271818e04bc64e81ef95ce2102097c101100234bc40340c78202031c3ff88d11a5223440dd81ef06b204ba0f7c6f1037625e4097c851145e20e2063c101025e20042f5827111060d6440f8b5311021b941b982e9138a0ef441d829d1002033c45288bd059e337c08a80c7091e303c0f78de084e3200442982710db32d4c517883a8d532db46e38ba68c93124424981408bd7040409788010bd6214c44189790caa2d4c37886ef0dda1c644408d6906e60ba44e283bd04aa0b0456045eb900209c45a9864906d60de41b9886b00460bcc378871504da17aa324cca3077909c60ac827111020dcc17486e510020cc44e282571076337c06787d7117a1bf41648b9b077a069c3a68793091e2fac29ccb8d09fe14e223cc5451b2104be23c81bb16de008c324835906b604bc4068a2f1015192623c81bb16de008c37884e919d6251a25dc6f11ab61bc417984bb1ad6053c6538d5512c917ae552855c89771bc41da808705e62ae46b5814f156911e608084bb06e6008c23c835906b617ac3f7447986e6008c37889790fde11e42f5c7eb036a28bc3f6447986e611e4011450b8ab2151468944bb82022e643f584bb06b62d143f944bb820212ec5ad87f28977040423c812f0fd511e637883e5994e1c5438985450c86344a1dac5590cbe1c5a0afcaa102f601dc3e8410387ca0f844508a090fed040625d802b0bd623b40818873113a238423c81010a5e0ed44134101913a21cc23c885b119a1f9c4c287050e12222436d86df0dc2210c28584530202209c0da8c2f17320f141ba82cf0eb61d9c0b0815f0186050a080c6370202239a285cc2f119a22d43f386d888f3233445a87e7105a11e4296851d185e142a23cc82d119a22d43f387050e121b8431e884305922a8a1dac02b10b612ec476810310e622742f588e10d521464296851d01ba13cc262848d05ce30bc23c888906da1b8c1df870310860ed430e86b088f31fa43248aa908f234aa354c8ed10e6227447088cd116a1f9c4c287050e12222436d86df0dc21aa431b8843185e1b661da8aa28d53216c46688b511ce10bc080c3570c9218bc06e84f30fd2111430b8c09080e1e7417d893b020234822f5c02b11b2238426d84bb005623b446c88e1113a040c43985eb185e14a446688b50fce32dc38287090dc218dc5518843076b0b3c1da45eb8056238444e810310e612ec47688d90bd6238447688d90a52233445a87050e121a9c36f86e1085e113425545eb919a22d43f385290e0a1b8461785290e1220b431e850b95022a8a267c6390e110ed61638bcc8203142c28388a7154a02f41318101076912ee081802b097613cc439884315f2254c475830311cd12ee015810311c212ec47084cf0bd6209c4a98b0c8bd72364478865c899f210c439889d10b6133c4a988e6899f083416489f315f223aa25dc89d10e6236469a882709b217ac1bb836d11120d6c26784bb10b5133e42188d9091e21cc46688b50592242c47383ff07ee183c0de84ce8bd7210c46c8d35104e23c458a8dde899f084c129824d099b016407544bb91b223c44bc434d8dba0de41a688ab099a29ea1e1c6dd069b0b9c1bc86b10bd631e2138c6f106b61c542a285591aaa35a20dfc4990db106f60628bde825f15ac26d8cec81af1834126402b8056225441d810310d606fc6438b38805706fc1e1802b01ae226c0978271037a35bc26241bd8206217c44d82e70bce1b74445848d0ad6258444b86b10b6206f4296851d0f0106f6549889a825f00ac41780d70786))) (q (q (ReplayFast.packedGroup 6 0x1fdc3d6880315622be43078db9100a1fbc2d78cb5091a1ad424d8a730fe624d43f58357010e26cc3e88ae5001223dc0af470186ae1ad43808aa8926b183c36e814d0d62173c14488f5196e18dc5cf48118da602860a6804f0ffe0ee4277880101420ca43668811100e2d6c17f814d0ff61fdc3f982f30de211643f58761100a24d438a83591b7a1fba408c14d009e1ffc27788010ad629ec0a6804f0ffe13bc0f488010f5a1fdc3fd86dd07d6136418c88050b7620442fe43198c1a2a542968a9283d3200466487eb0ad605341dc88031b722d6c3f787f305e607a418c82f306ae2ae46b18d1283d3021c57283570cae155403d849d02f205ec3e881470806346c0f44ae581b203843e84a958822331c53e8665047631fa050c9eb029a013c3ff84ef10021fec3fb8b5b0fe602844038b19140620143f58c870ec102860a6804f0ffe13bc400880316b61fcc2b583b919922a543f587f11b721fbc050831986d629ea050c35705e6358c18c8ab90172344c2aa807b014205dc0c88b5495bf127456ec5550a86085a021c043008217ca289c6370b990d060a5834101ce00cc57740bb8176144a552c00f00322e42550c35b06b22032138c2c504e1057e043815e952b1b146fe4a73829a379a497c6c9125d26ee26d89ba91df2e3c47749c98d9637c201fc03f139105161fd814482bf0d5c0af429386ae0a4a123c6c7048d296e10a8db694af05346f044bb86b612ea1a6c6c30699289e1f38bd494330d5c550421186ae0842501c4591be524be305892e93771b0c6e543038d960c0a0f3c54703cd047617a811c934f053452d410785ee041a1dac363076911e61ad84788a071b1c281499f85e626ea4bdc6c7134d085e1ab821692db1bc46b5492b829a24aa3bcc5490ef122fe2e488be8e7b1bc439e49498caa34ea230c64d1a8d00c62308030854b146425841b383660f12149c29313fe098c135844311ed057e152815e928f1a9c4a3481b85d2008a0e0c41114e6267a027c9490e361284027870d038220f431081c11292013c3f684f5107a2be441f85af197e0fdc2e88a6504be008c37281c11292283c41582e7091e1ac212fc6f106b2367412f864b0e2a14f40ad47758e321bb43778b32847316bc11c41c18382252402780cf00b613ac5bd84a10e361c3440d811b034a043437e81af0eea208240dc0ff0eff321441047758aa204ea3acc65912c9148e37686ef1035097e2a68a0283832524027871b09421c343ac84f5141e2be42c387750fbe231445688e3061621bc30783f713860de417385d10d5616cc2d88c1d18f23204116862f0382097c42b41c187ee0b2457b863b077a01640c081c112b203442914775990e1834436821316811d66250871b1292013c3ac870d9216185c326890507d6177c2ee8037081210dc241870d0d3637e4145823d043d1d663fd87f70f5a200c558860f07ee270c64085d10b5a1aac2d7880515f2185426c81bd09560ffc6ea8b6684bf3674011832f0662097c05787750e8613741ff45238a4612c214ecc79045a0de41df87250e460b3c0c58b2081ff1544063404f809e03fc403884109422d8414e88711bf232f4474429d89422d8430b805b16f60fac067829d0b761804113875912e6092c1f882c9117e265a3acc205041a24c442c429d91d22a942508b610c2e016c5bd84df162a22fc60140ff809e252442080ff10e213d46438af911d103fe2ba832513d618544728dcd11d1013e02780ff019e052430b8a270292185c36e829d138e18bc391897b077d0a764a481490c2e1b3c2758c890a3236d4405871b09420dcc01189c70c5e0a742ef85dd006e10241e1c4370e190a7635c85bd0efe120c2cc8a56829313ac3ac40ff809e25243f684f501fe20ac57c883f091e0f0a07fc949141e1fb2027c0ff009e185408686dd07722ad45f68c91009e185436e83eb053a16ec4a585fd0c02198c1878723077608140a48a36853b2dec4a487db091e0a745bd84eb1b6a2084644851906d60dcc01182f31412271c1f8862f077629941ab8ab91ac6367c2418bb88777016c27580cf16d20eec50c47a1840a1bfa027c3b909d62dec02d804f0896185c6378a8d10dd013e5f686dd156a13ac5bd89490f42013c3ef848f053a36d441186170d9e322428c871b06e6008c50489c707e218bc2ee8d331b16179435985bd0b7e122424185991b12205c56d8d5e809f13ac0678b6b009d1e8647187db009d1dee23787a08aeb13d419286d681ff0fac4a484a10ef6123c26e80ff0c2a37e436784f5152903fe36e848f156a25241dc80ff089615d44b683e710c20b9c3584ab588e211bc645496d8dba271c54985310a422c54217861b0e4515d630b837918961fc207fc6dd042632fc1fb8c810c6e18c44b68a7b0e4615d407f876387ce174207fc6dd07ee16e464086310c6e13742478a53018a2fd43c18c770ec6104464380ff09a925b61fb84dd091e0de41bd886f0f7a2184208896d09a11dee36e8949141e36d424784dd0fd61dec30a823d0da22a542dd85fd0c02198c33a866d00920c5447b8723141e1fec3d68db50fd6161c1b5837300460bcc55a87ef06ae24c46b1821d1a2635143e84ac1829605da55ac37d06f636d4164820d145e37645ce4a958ff61fdc3d68ab11006183c1fb8a5319022fd406980c50c6e2f542e8477b8ff6) (ReplayFast.packedGroup 6 0x179c27e8a9287c3084c307849d0b620f843b145b189ca161c0a6877b09422cd44fb8aef10dd127602d8db909de161c0a6877b09420dac1bc8deb10c21efc42284e507ce2bbc6428b3685271b740c282930fb622a4460849d11b60c64382852d09fb14742b586dd029a13ee5fd87810c36271a24ec0a109ca127445488c10a4a20842a584ef029a0f040d285a50aca29ea24ec4ef0142016c3ee836b06e6008c24e8a6507ce1dfa24ec4ef00b61f74642882107ce21541648253085b181c36743e795522c5a149c3eb030a0a4c050842d124a10b4050805b04261394642860f126a1b74250810d114a22f41f384fd1526185411e849d004602942d685b10f0a13ec5b3449d903e1c0454985191b72214c1dc82f306ae127400d807713b205ea380c0d901c2006a216c0a100b61394642860f126a1b74250836b06e60df41bd80230b66179c46381bb078a0b3c2b587050a3a26cc5c9870100fe10b43d28669191526ce23585908e03084c3808c7e918f0bcc6dc87d910a6207c5498ab906ae021c28c8d631ad201ec32b85eb8bd6088c01b88c708d21ad424388168bd7195c03d83570bd60a6c51e8343058205dc0d283c4918f088c01b8bac8b67139430786dd029a0f9c382851d07c616cc46388c48b67183c10981bb078a0b3c1bd837d126a16cc3ef89590e0318c44fa45b38d0a2c3a1f3c4e5114a22f44fb88dc852706143808aef0142084c514860f0dba36e449a84ef0b0e05342508b390a961b3c149802305d22dbc5738a93034e06dc35583e70b6216cc2d78ab50f0a1f7c27f8dce8527152c25085870c1e1b746dc82130e36255435a8499156a2ccc1ab8087133e26cc2c185a50b4623dc34686910012088c1494b3389ca36e459d4701814213bc1b9802315de0dac30786dd1b72161c10984a11666139459c89550e022ad459dc84b13ee215a4aac54b12aa32d44db80d90b5e1eac04388569673139440a8819166f27dc4114b3380b613946424b21991a291a58bc08716092c3e271856b03761b0c36e860b0822331c332859108fa11fc53e8c7f13312c362c188f7123d2c162a58955098626dc06c83e89023218440888a495df13bc57c4685808225ea18cc6c106321a12463c471198e22f23c7c3f50a250d3627d849509a106160a6804f11ae06140a6804f10710a7631b84fc830b053402788d30142228445c87d315de235430a8a93030a0a741a64185926a1b746dc8851114222e40a6871b077200a42c381850c32231c3c2802309fe0dcc5e94185829a1c6c1dc80290b0e22e445082130c1e24d427e86dd1b7221443c78c810c5e18c43c284f909f6227c0c287208f1f207428c88a111721f4c2c383f107f62bc43c784f9113d1e3e3c285370b6227f43c74af18906195c5dc4aef89ca053402788b91142234c38d83b90052161c4fb49fd829a0bac35849f78426183c49a805b190a13f45b18631029a1044549878509f6134227ec9f5152618c427e8784926b183c1fa8637190120461bc89988f3f16f46ac4761844e24aa0d9c2cf0365149636e814d138e1c1447a872308a2186c58a842e889700dc1f4429d86f60df42928535196e1e7c47a81b312b106162418be0825f0b3c09740a58dca295a050c0a1014a1c6c1dc80af8ace254a052c0a5107a0294050871b0772159c40880a10ec20a74052c0a10ec2029438d83b90ace112c4918def07721c6c2b3814d0e360ee40808935004637ac37282e913ee0cc41978af911d221bc2a4892b122202bc0c2860f0452084c0a689fd15f22314174856f15ce16c44e484cd04a5272616482cf179d133602984cc926b084c0a6871b077204042508af911d22314456886f0de2280c1bc82e71202208c317865510ae244459d82c901fa0a0403589c8889702940508761029a1c6c1dc81010ace16bc491844b1082152449a8aef12021c5432986550c86056c1b280dd037d2bbe2a486ed0dde2bb44ba815b0246305a573ca57091a32d249ac54904be1bc453289010c5e194c321815b093232642e9444b877216bc0a6871b0202159c109860b126a182c10985af127221c42258549004632d4372848d14ad2a563298d56926b0de46f5844b90e21bc42a48901196a194c321849916a1029605087610e360ee42b380a50896204657c88e2889720f414ec3b90bce248c22540a581421d8438d83b90ace029457c8923107e21bc3ef88c505390d3636e814d138e23d43918637196e31da052c0a10ec2248c052834d105502962d788a30c16321c10980a10ec21c6c1dc89230ace21146b78cb5091a29cc011848d0f7e1ef4430814d0ef6084c36e8935014a203a3b0c0a1029a013c1dc871b0ace1d84434883906f205340278dfa853b1b741bc814d196e0a744884761829a1c6c1dc8a0f0201159e27a815f829a0402050c7ed077202840af88070ec20ca42b387610fe20de40a6804f0ffe20442a4855710022e643f5481190222a523b0c95315f22b9c40082ff029a013c3ff87fb0fee201440885570ec21faa408c8030c16053402788110ffd2b9e367860712a6053402787ff0a92204454acaf9100920464018ab10b5e32d435a81e998a61c420afc0a1077220441948a9512c2057c0a6804f03d21ffa54ac14d02be20144008a9509c21ff254ac8010ff61fdc3d6831989c20c620afc953029a013c3ff8d6f0ff6)) (q (ReplayFast.packedGroup 6 0x1acc37686ef078635a212fc71b08121c320fcc6f103f21b0c0278839166a20ac1798b6d12a6154c2a084b515b2056a0fcc1f906f21bc407f89010b921bf45d2825f117d0dce03f803701420dcc011871b029a013c1ca8839083a2d6c41d441d8b0e13bc2a481550dda1bbc20e815a872b0e545b781bb16a6220c5ca8852888f1c6c014441d8906317452043958b0e053402786e506e60e542778549078206942d285650e490e5637e810d148a1a746248b6e871f1bb43bc437d901e32f4411437b8dda1bbc38c8653113d0dce1bd837306f312845018b5307810dce378810d09de152407f89011982126c24c86530c86110c62b800f0032071212fc1af122d07e60a6825e80ff028401b8373004601fc08683b903f20c6619489ea83f301fc0a6825f0de20bcc30b89530c9a2db46fb85530a8212f425a85e50bba0c640fc8d5e84bf013c38d83b9107200a407f8df7103a21440d78a2e82ab20ec277854912022644329864316fd01fe1bc836b00fe0dec25d81550de2097c18d882884bf13b437886691542219a0aac4e504be19a40aa425f9076097c41441558de2203440f815509de33021bdc14d09ca149203fc6f106f201fc415805b09ca28bc64281bb101e21ac1ad839480ff04341b58279029a139429285b306f60df403f81bb0ad62e4c5438a2f107a20d4418880b01920e3c64282cd00a2045422385910ad223bc0788a27083a18cc2e9407f821a0dac13c814d09ca14942d9807f0db116ce17986f10aae0d6c4b68717068e02e43148c25063d01fe0a684e50a4a0bcc37884ef0a9203fc48086cf0c0e01fc4058a2f034a315203fc4e5035e28bc41e807f07c11496027871b077220e402d8c85005203fc40e44818a3a0d32230c9c7152620b42288784869b18f431a878886331be456c429d8eaa1e2c240407f86d610442d7897b0bde089c38f8a49063d00de01b8841014200dc14e88df00fe29b438d8da3009e235c46f805b09da06ec18c88e9069a1f0c438434d8b76184c4b082f3069a265c27d8460869b100425b8cc30d7d0c662b5871b1b4613b40dd87e311622324208860d0b22331c23e847f0cca1ff453e8c7e853b00dc14e852511ad0a7638d8da3009d0a4e32785dc806f17ac01b807f01420a4c25084e512c20c641a6829c8b63354427dc6fb12850c6627284a106310a4e2f5803700fe028426c829300460dcc14e837307d61b7427d86130b762d342fe44fb86e613ea1f1c6130b7617f46238bf70bbe17844ab82f90c4e1afc37d8d5085270fac26c86dd029a0f8c14e84fb0c260a4a27dcd77029a16cc36e87d711ba104430683c119de06dc0d3805b0eaa1e2c2128427138e113424043e389b21a14250834d07d6184c2dd85fd0cda198c36e8bfb029a1b7440f89c715261c8431785190aca265c25b8adb1aa10d361bd837d029a16cc36e83190f6a20c441d883f037615ac208870514fa14b41a686650e410d362d889588633053434285b3069a1b740dd87050a3a14b40a68b9307c615ac0a686dd063213ea1a6c14d0b66229446e805b0c1a104421289c7152611341a687850c3616d42f74685999220ec334c05b190917ae01b852580fe1026277895287cf03dc59043a58d8a249a01bc71b077200dc0c2c14d005100de03f80a1006e008c0a6804f1072053402783730dba0fac30b818511aa0a4e2dd8a8f0bf90616272805b151900de0a6804f0b0e20e40c28379006e21a20c2c14d009e228445c86dd0b92149443b4037829a013c41c805b0dba0fac30b895309b2321440e8a8d138e1c1446a862f0a3216ec11e8a37132e180401b8409009208fc10f843300f623dc1ab8ac080ff01fc0c28840840f089c4bd418580fe239405081850526237c0dd8b6f004605341038a0110e1081e46f81bb0782016c2768c8503760dac17988250fca12841e282c910b2021c1ab8ab91ac62244103894900f617aa149c4ef0c1e028402d810d0772139464288250a960a4c1f383a516150f9e277821300461b9457788e90b5e2b9a1d2c54b0fca0f9c0438357074e0e9458288f70122126c03887d501c205ea149c71d10b10a1e0d28c1680ff0a4c41e8293014201fc14345b98cae1a6a143c287166a20aa143c379105501fe149828700fd16ce36e85b880ff01fc14ecd77107501fe05086dd09ca2ad40a6807f07c6229203fc4e5053a20ec0dd8b9300fe06dc2b585b188fe164214ec68509ca20ec3048411029a06ec2b58cc714fa111c2c8866508fe31fa143c293030a053414e828707c216bc2088609093a02841f08411106213942c386dd029a128451489c70e0a32dc31b834d0f090a1e1058219042a028427284ef06d60dcc01188310f6e20a41f388af035e032408d883500ae0dec6078286853b13bc36e80a10e360f842d7860913120a7451485b1004635bc57345b187c2179c27787b71052202c2a583e712aa0e9c1d28499161a024214ec0a110620dcc011814d09ca1ed41f085af0822182414e849d88e217ba1f0caef107d01fe1bd837d0dba053403f87a5138e32dc31b8669155e1c8214ec36b09de161c2508989053a32143db882907ce202a14ec6090b5e26241bd837d0dba014402b82d116ca0e3c4fe829d13e90a4e0c280a10e360a4c1f0886d1aa62cd21f0c4a107c212746bb84fd966a21aa24ec6dd102224d41bc85b310d6) (q (ReplayFast.packedGroup 6 0x7be36583e680a3014412f81ef11bd097e133814d0fc600741f580f3108223a415182c904be245a151c4a110822d8430b805b09be22fc6014267803a2cd443840578afe1ce2028c05700a10446208848f034a140c26a85650222345c2d3425f836e137c3d282518822016c2758587034e1834128822f01dd015e1f580f309be05345f687a5003a0f040db81a7077e137c64485310a4205343c5848f04be015c1638a6912b21b7c381861d14120fe44fe4057829a1e2c41f82d108220a8c14f80570bed03ce30a869e81df109421383f30539015e5fa86a50b5e16d438283730e050146658801d00ae1e14275826719f2237445288bd0fae033c173891101e603bc028892b023608cc11a81b715d60fe41824057803a00dc2c38b7700ae069c59a88610f7a219443780cf09d6123c20885030ac625cc5c68b710aee03c41fc8a510f2e1e54175875d0dbe1ac2182c4b30a620a7421485e90845015e5bb801d0e5221bc1de84eb019e21943de8587006e015c5c2850280af104424784eb019e140c2b18cd9023625cc5c68b7101e2015c20f8a510aee32bc3cd405180ae0144182410f834a123c36384110a0613542138565021e11ec5f585190b4d0af61d4831684cf007449240218a9e2eaa00ec40d02b200dc010801d11da0ee415e826710ce0cac655486784ce00dc00e840d004223b4444835910b606bc5184267803a00dc26f848f004223b447882670e29103600e8037104e0af426f848f004223b4067840d06b60d8c387885b003a0084250810d1892219a43bc62111cd219e01b8a30881b23c46418714857b137c24780370042007447688f10e22099e28c8bf0803b00dc1b5801d11e21ce42b2814d019e099c0dd84df091e0af21ddcd87018d099e26f848f006e0dac00e88f1019e0084250810d081a06941dd81fd04ce12b20fec73918be0bcc0fe877b0172067c1ac898b0212005453f440d89be00dc1b5801d11e21ce42b2848f019e053415ec11b09a210644b941fd8e72317c1798d710ef607f41ac82bd14fe17ec20643bb891e053426f803706d6007447887390aca134c07b8c5f10d6335c1dd48118e22146448447fd841a20ea172c9cf11b9007606780210942043400e86f717d614646248021019e284c420401d8ffa033c01084a1021a1d8c43882f3003a06945f582678a3204ea00ec48f0ffa0b941b5802109be033c08a876310e20bd417b87d5003a0bcc443836f04ce22c446487e3029a1cdc4208673173623a43a68c0f177616dc35847fd86d6008426f848f0ec621c4250814d0e721cdc2b2867309a603b415e47f991020db443547a18ca615644c642bd8e720af418f477b8e6e1c54284826d0e26189c03f43bb8cde0eec5a8407f888601fa15ec2bd048607f600a81fd0d7e143424f43bb8ca615344c643198d021c42138c491095901fe00b8aa4804300dc03f87e7119a22d40a680cf00421b8c1b78371091e137c6f08b8d0dc60c64381861d04e1008601b807f019e22243fc887305e6210c0a6848f09be1dec45a87e9119a1f9c2508c89173614cc1c8882705420a9c010885b14b21e841dd47f9806e01fc0a680cf091e137c3bd8c9d119a1f9c1ba80f7095a14843fc81150aee06dc3cd4319819e18a40db83c5012e046a03fc4a1021a0c6464e883b00fe184e27b86ce84bb097456445cb833614442c04021991214cc29080cf173608342e5834d0ea6008413e45cb806e28bc4da81a7036e28d2202c613080916e624382df0b7101fe30b807e86330c6437b802306de0dc436d86f700461c0c382853105d205342b780cf091e137c3c589731bc218742e582710f4b11bc36c427197ea033c5df842f036e09c41e2478b89be37223bdc18d1b8110364c580bb16bd099e0c1826686330dac66b87390e6e1594339866f09be3224299840d0632140c411440d801e005c00c85030f550c661b587370ce61ce42b283190a061f8218cc48306d60c6426f8c890a321cdc339810d0cee1ce42be856519ae12840c988f700e61dec2068af108d2299431788fd00460bcc28183bb107d1036206800b001a00d4084824302e635c40ab477b89be322428c80cf0c9e318c2344755863a0bd412147178c2a29c218cc36b06320db43c286e315a2203c66b80cf0f7e12843aa86f316a21c5c2b28a550a0621b46fc886e86330c643bd8785993a21aa3bdc0230dee1d8e1738b028eab1cdc33987390aca140c4374729819e137c390c0f702290c6601186f706d60ee4086872105520dd439b867310de25ec18c886c8e43137c01186f706d61ce439b85650ce62ddc39081890e511c8601186f706d600dc59688650f7a1efc1c8871f8126064a38bc4830a9e1cec2d3867711ed1b662368b4683271ce439b857d03251a1624185830b4d19a6288895a8c532fd465b89590a6218dc38445eb944e17422d9c6ef002d15a62a88b1e85af025c168428d851a0b5c4e9452596e612ee62c85de888f021c3d5441d8dda367a1bcc01100121f42182c305060e08d41198a2486e714c4217425f87820efc0d38270842f021c011416d8ad605b20fcc857010e085c3d540a1981e15ca03fc8db16f6234201bc07f006e02841b981f900460fac38d83b9029a097c223839516b60de21cac61715f22e9c4ef84bd1aa21bbc5b643798c9a185c4a983790e221de425e89d486f3) (ReplayFast.packedGroup 6 0x22744a984c1097217743278244896f1b744e38a93105a114428e85891b05106e38c87150dde19c2206c43508821982203c4ef0a92240435a84c2880b185c2dd89970c82193c27d8a2c8803183c48c43e181b2106a099c04702650b161b6863e851732dc4168854848b36c41224109832204220abc49b0932055a100c3810317062c488418383062d720d1c4711afe19aa0c4c015040219a41a740b786ea0b141df404d803a055401c88390dd61c6c32a898d120234c42a9815b0cde2f5c67a8c5e807300e4011804d101603240d787b5106a055413c84e50311013620680390046068c41d815504f220d427187b50376062405f83c106d60dbc1b8828b07d60134079883f082202dc41e8539197e343205bc6170ca20b3405b84bd0a8615542ee85bd02b502de3db84c9080202dc37a86f302b502de264840718221cdc56c86bf0cee16fc13b80b6859b12dc69940b78ca213242038d51182202dc4a18acb0122176448e428b92a62be441e883f197e104429b86b50de631920d1c40d0a96068c20684ef009a0f040d28c150f6e288c574815b0de6025a0d1c1a3107a10342a581590072008c1b8836f06d6103427786cf0c0e161c420814d0dc61ed4418883502aa09e400e83e10b5e2b9c272821904160b344c281891bce1e3c0db849705150b363db80bf01822bb438f8af283471024206404d8072008c525882a807300e4026883d029a0ea437b87370cc619cc41f8cbf082216bc2f7404d80720ea437b8841081a0554086804d101606bc30b873918c21594166883a809b0ea417986f7010e0d5c4cf8ab91b5a358c3cc810902b610140fd40398dee10340aa83b9021a20ac1948975107606ec07b84e3078204541b580bf0192202c043841b0f3201dc01c883d0da21cdc30386150cc6068c41f4039837608742038039009a046229cc1bb05a20f1229bc5af029a300439b450f86d62cd220dc35705f62b7a16bc5431a7106260c483c0859b14bc271858e85171d343ab87930e8214dc2db849514e506261b8836f078a0b5c08d4155881a0a2c16683b9101606bc0c488410a1e20f4532880b01921bac20d815507d618bc27180f30e26045441f890706ca03b44bd82f314b9143e37583b907ce352c2a4854102b6191c389890706ca317c39c862b0b02066c4c541898e360a2c20682cd101620a43da8831106a0bfc0c4850f09de20ea287c82912a620f453286390835103600e8838852735441494189835e10340c483c489ff032439044a99a961bac38d864d07ce34c465d442381ee136408a441f81923102146c28d0e6d0b3600e828b059a1bac41c85570e2218bc1f3883d14ca106e0378c23107d0b36414828b05fe1c6c42088350f6a0b3441e863914ca106c166883d0c72007441c806f07c10b3600e88390f6a20c441a82ff0e36107c30b8c6110761a240c4c2cd0311107e3da8835003a20e417f871b0c2e318420dc83b081b23f420643cb8aaa150c6b442cd8c7a18d417486e3059a0b14382851d02fe25620c4c63d0c6a138c0dd814d059a0b141e5859107820e440c484d708360462206c68909c606ec0a682cd058a0f043818c7507221a9c6e043e78dd62db2145c82b051606ec1e08d430aca1b2c07b81bb09c6135c08c841b0b210cc631c830f842a01ba146c66319fd0a2e00e83b9021a20e4585883a834716bc67f40ef843232b205bc57f192d0146293851b095217aa010c6870b4500760288037003a008447081bb09d2210c24780cf193a245c476885b11e2195464187108043014401b833109420ee41f5884314b2185c4f5895316d206940d7882701de23ac2dd89df0bfa180433a830f06220c5405b86bf0346020c145891f004214fc141428b8a1e160a0d1c61707d616ec2fe867513be1fa4048828b0042068c28a82828517185c1f585bb0bfa19d43f4809113be254c2bd859503360a0c3278a370a4a0b8c128c28b051902de3f480b70122069c48f80210a0e0a0a0d3c50d0b0502de05d81a3159a1654141849f0c9e02dc4c785dc81df06dc0d3805b09be161c01b88cd0fce18342088251058e03ba198c051006e007459a887285d72ba404b4257812226c467141f1845607c2028c051035e0baa081c0cb199d025e542819280c7194c4d5405180a2018c04b881f16a6007427480cf006e23c44058917101a195440840f18a8a366a04bc051006e23c41f3833100c61bf4011865d021a128426f8103029a1e946e482e9019e007412b81bb140a30a459383bd012e123c07880f5171a337416282c71051095e08684a10206033c00e885310762e6c48b81a704ad0cc61ad83a905e61dea0fec3a903f9018e03180510942202c5bd8ba5104224146a086170975095e174840d065e0cc412b875b0ece1e4432485390959018e0288037003a03fc01182e90aa22634317806306c6161c067814d0dfa30e4532848f09be2fac4318b8d0f4a1034358832f0662188c27f8746881b1b9c374894687cf00741f38b35101d0f9e01b805111e200741dc8305081a15642a282a307cd103600e8051006e033c61c8b3512e60fdc43643e7966a2d42182c551131a03fc3d08643060a30cc0e4857919ae0ecc33b896286e70b9c174885c860b15444c680ff0f42190c6198579127e258a175c01d07810a8e3378bd719ea1cda133c68311ee169a12fc6431661)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34083843700560cec41786cd005a2264087833d0f8e0a14189809100e60474424889d086a0bcc35c83eb047a09d41a381670d0a061414983399312225a08ec2f3069e05cc08e827486271f1c142843705e60e9c0a3834f04ea0fac11e42858b72205a087c6731a05041e417833b10be0ca408386cf050a159a083c6070c2e185444b810f113100ae0a6833b0dee227419e8107065200ac2b381d51445041e417833b001a0c943fa81070d9e22dc30b85ed1125041e19d87c7001a1bdc19e83130d6a10d441786cd005a22642078339067e041c1a18685080e05ca083c33d011a020c171810702e6119c22d869a820f041c19e81c90322061463884c908061f22207c7c7001a1bdc19e83130d6e10dc20783a7028e2a6c0ba8c2503220c7a207c33d0d6a10d400683430d0a05ec203cad303090d0e19d882f0d9a00b444c86b5001a1f1c1a180a7090e076434d8a9d03090d0e35980910cea0fac2fe431386ae01ec0bc8343028e0c4a19ec54f0aaa0612142c82f06761b341f5802d05090cee369833b0c2e225c26c8b19113220bc3e2888f1116084c19e87f516f6224c4ba83678142225219ec21309e63444449433b96322264016882e866f185c2548952850f0fdc2ea860f105d0a16647889884a30bbc5db84748373161c250810d0c2500b6367802d040a084c44b820d109216241f884d90c1a1044128889309e606e43fa425188221834367802d040a084c44b820d109216241f8825102be16b4368814d094213dc1928c0b10bd094626c84f50fea183420881b980b61092016c6cf037213d427787f5005a224a0dcc6cf09b21f1444a81b90ace1c6c11c8cf110bd08e6208860d029a08c41738d2d01fa17cc2fa823b17b607de2da81a28373225436784d90f8a223c44587f509ee06e444b80a18b5e016c208860d029a2cac2f7823b084e01bc144822b045e186c23e80a08373179c3678cbd10be016c208814d082a1364006816f113606e443a8239180607dc31784b50e0e154436e889c8473016c28c81f78822183460186410c9e109451683f113c906e6371893d180505be02d84b882bf081410689311091044e208860d04620b9c0a68933061217cc4f7838b071203ec2db874482230d24142834e81cb0d5c01981d114f216e4038855b029e05c2019c9b104ae1ce40cd8348801b00cc44a80e5112e04440fb800d017e254c27984c10fea25743e480d91b0a16c2088c0e5112e185c088895302521b42088c11110be00cc44a889303ca1fd2088c03301ca225c30b89eb12261b3a072c0bf01ca103a073c8930fea2dec41740e581ca248c3fa882f00b6183c019889509da0bfc00680bf0f8a223c44582130bb206a40d881b91026036408b8431049e1f2414f81eb0e92303c3b7823905110396019885f105e0c0c44c861501ca0fac64740e582be3242019c033112e039427a882f01ce12da087c2130b5e30fa073c92309d2224a072c0e5112600cc25f889681cb1fd401988970b0e02fc3e2888f15de226441780b58822139402d8213029a18242d7811b0bde045c212842701ea0fd404e8bdb053900ce30b803318c2224a019c82f09420fac019885f1b7e226465e87f5006b13d44a940338942185c00687c7141e039c0728015016a00cc57e85bb043e194429284bb0a9e0942019ca0f0fea20bc44c802d8c1a016c26e810f16d1003605f8033006a05bc44a800d112e185c3cf85e50bc2193c2dd800f12a6226467084d909ea13bc3fa8893105e183402d80e5023614fc088400d880e226c2e4816f112a00b4019800d017e12fc44984ef01c2037c57789750fea2264304882f0652084c02d824f04a62d8c4518227058218bc424829b052a0d9c19d8337067a09ac18f858501da250c0898287109913a6417821316f61fd42ba86151a22226225fc0bf14a9101e0b78895006a00cc05f85eb080e103e52a8892880f13bc20385490d4612644db416f806600d42ca889b0bd605bc06f85f7112618544178dcd113105be2ca889b029a00cc01a85eb0b92161c3fa85e901c205bc4498029030a1a8c27485450c4612fc0798673081e1cd4315c565168d188e3b1885e8bef1b4409486ce8bd3204c05f85e882df0384014871302de1c422f5c897135e185c2f24595817e165444980e101be204c2f4c7f503621766662882e8b63185c36784d9142220ba0c2c1851139165605f8c688b13185c52f45838b7e24c2202c61705e610142dd89df0b6115ee04387ee8aef15ac26b45518dee0ea45af87390e6e16fc2b2867709ae090c0768d708a7308344f845378a8236ca27dc6f513b9049e1ab8bf904c6049a25fc899112e26343178b63105d0ad64c582b51ae100a60a6890f0dd600a225cc5c9135e185c601839511310b4e250814d113a1c3401442b7806e236400e880884e7033c06488930aae204a122c337056e09ca0fbc24505a6225c30b81f7113612e425f86ed0dde35445d344bf89721acc37586ed0dde0f0c516424585a6091444b42d38b92088466682d3105d12e63268711097e254a169c033040a0b4c07184f3124612de57c885f06062262169c0bf04f21f1444780dd0fea183c02d8431049e0a7c27282d2848b13cc4a941f7905e1fd40fb8409112907de05f814d00661f14447888b09da33144a289710352204c06c87c90b7e086c0fb8849096e) (ReplayFast.packedGroup 6 0x215c03d81f9010e0d5c5a48223199a095c0858dae8257161c01b88eb004e20fc1dc880502561e8c42b412b8dee1f8413c808706ae0f8403d87ab01c20b5c095813985463532095c0e106ae1bdc2aa8657080605ec4598469015200ca013c027107d028e24784aa804f00dc46a801d100a23ac01380c711d214a45f188e313d6254c192812910de028c095885706ae29e2095c48f09ce053458a8d430aca105a051c8d5003a201401b88eb004e031c4748be311c627ac4a9812b0252028c37b87e11362095c39c8737028e15fc337817302ea35341ab84670271028e46a84e708f6235401b88eb004e031c47485290dee1f8417685650e722f5c2c989b1034a121c05182591a990bb6294858c84b3053c23c817311d202fc63d40278b0e00dc47586f705da009c1ab885704b2115c2ad824b0a110966013835710ae00dc47586f705da0c4c47488d50496142409c424b86d62c5441f4139806e23ac37b87370cee1ce442b83b904b20ce447180830c2e2452013c587006e23ac37b82ed06262354125855b08ae119419d88d5003a20143f0836b075626c409c883f162a215c04382df0b7223ec4ff80ad0c2e05c4013822286771f8401b88eb003a201437b8c270e720ce40418b490066036c17c87aa8673161c2c0424b806e23ac37b82ed11d2146446a801d100a1f84284836b075226c44378093125630bc1df8705053e092a189c8e90a3218bc38442ed86b615142ac82e30e2507e642b831300f7215c1ab87e100ee01c403d81f913620bb2189c35701ba1f8416b8b4915960a6c32b86451a990c4603189a90e2614f4171c6431a990b4e37786ed1a990b0e2c38b80850f0b641ea4285806e23aa140c357024e05da139c6f50de63532133c6fb0df2353212cc529099d092e3ef88c50dbe22b437089590a5a1a9c3848637089a238c4a984d909e612ac46a41dd8e0a120438141b98a2228fa0cac3dd07aa07744bf416b864e290c0b589eb11a504c60988cd082d70c9c0ca88d903720e7c67e8da916f217e456b81cb02d636aa11fc6150ce619f20dcc83910d20b9c1f58933192623520cac839032a21a449b8615127223520cac839064e065458c8a0d183e235446884d90ad60964331823f163a0d7c16e81b903ba0f7211fc8d50cca23442b588390fa622e4428824b047e0dec38a4259829a2d8c395862f0dca1cf443f424b90a223442b588d510721f4c45c86630cca06e40ee82e107ba08fe1aa887f03e30ba420885af0c1e084c0a6815f04b207c20dcc1b9047e0b641cd86970e1e0f5211fc969020a0e743aa876a8373115c245419591ae06544c48850832b235c38d832705ba06540dc81d3180d06e61938d7711a213d40f089db07b62af42448a8a832b0b741938a9107ba0f6c1ae839b073a157c4b484f5091234920c2c497092a2f64685851282df0f541ee8dab057e34120b3c35f12f1057e10a85d107ea0fec5ec84d0823b1bcc33d410788860064007801707d20fb426140e78c760a0422785d480e70b245ba402d817e032401680f700e60d54050c9bf004501ce37e80730e261c546b685c10c4e1812039c6fd0d6a1bb42918d6d12a100b61b08557129e1c64015c6b50dde1bb42648a9d001e102a006c82f067600ac43a800d112e185c367802d09b222642dd8073112613cc27787f5065222541f5816f01e617f444d889d0cc61b8c5fd4073801a225c19d882f0c2e00b444c85bb0d9e136407387c5111e041c19287f50372033c1f58c230c020b4c02d8b69044e2fac4b9889b022e0604125853307e2026c4cb81c30ca20b0c424400d905e0cec08383250fea00345bd8892801b0cec41780e7005621d41748107064a1fd40a6800d00b6183c127822700e6225405086cd005a0fac44c80f313be180c300889d0cc616b435c856b0ba2341c1f8889b1a021322050c33b020e0c943fa814d105e039c015887505d2183c039889509da1f14447888b15f2028444c4073801a13bc57788990b5e17441f889e9098e226c24686e30d6100ae19d882f0f8a223c015881300e6226c08383250fea03244a28895023a225c5bd889315de02d444c411d92a613bc081889281cf084c44b861702be00b42dd889880e720bc37880e700e62db438888970c5e1a8c08382f30c1e0a1c2e788930b5a250a073c213041a225c6fb884880e71bc40158813105e01cc44b86170d9e00b444c8ba7097a1aa2039c82f0676041c19287f516f609cc4498549128a2252015c02b1c06226a015c82f067600343e38107064a0bcc3fa802b00e61b340168899021e0fac4ef8a2d0df6039c2dd84050d7e17f40c284bb0a0e143433a826681cf053c44b8b7b112613bc24c854309922b6c0188413032a05ca039c33b020e0c943fa882f001a1b3c30386170c2a225c44c8b7b1126016c10987c5111e222c2728411084a0fc4265854b06cd00ae19d8107064a1fd4417800d00561b3c30386170c2a225c44c821316f616bc44985551966132a015c02b020e0cec192882f001a1f1c366802d11320a141f580730bfa180c0fa86b90b7608fc171889701562a740734073867620bc366802d1132041c08787c700560a14424889d00e60c441f586010b760ce2039c33b105e1b3401688990cea1f1c006810700560c4c0488073050a043c19e843705e60c9408e81670d7e17ec05c831e82cf)) (q (ReplayFast.packedGroup 6 0xdc27a895311d620fc471830b0dee064c66b873703be19bc5748d4d0a8e235406884dd164901d607f822311aa025c47488230a6601d442b802711ba13d44a9883f11c60c2c3078d8c84971bdc39b8739049629fc1a3834505f619a2125c01505f219a41a4422380ea215c04b802711ba13c41258223006e23ac49d86f70e6e1ce43348345069207fc53f42238496009c46e85470a76099c6a68037156623aa03ac2a300ea025c01388dd0fc200dc47589b109ea077c24285a90e662a7a03ac097004e23743f0803711d61bdc56286570906064c16f81df09ea254c03a80ad0536017c11140df81be2ada161c1df13950a8e01388dd006e23ac1518c61004e237404b84f504ce1f840108d4d0cde2f5c39b857d13622b2c2448a96804314ec27d857900410a8e41180ff11d2235429980d1004e237404b84f512a620fc18588e30d9e181c139c3f718a103fe13986f101fe0c6c42b40ff81fe009c46e8549012e13c413986f1006e23ac48083371322126403182e281ff09cc01388dd11aa03fc411883f01a2083426e8097004e237427a883f164a254c471427384e609e41dc8097004e237401b8a0f11d6243c188830506c909ce01b88eb0dd6009c46e8857012e15a432a88231202235406884f512a6295447141af857e19fa04bc83f035e201404b88d516f6016c471861716f231bc4374097835e025c402802711ba3524437805b09ca29d20d7c097100a009c46e8899003a2354139854b104606bc14b427384e606944028097052f13945084273900a226400e88d5004e237401b8975065213bc47587e105d6009c46e8a4104e5025e40280cf11aa02fc01388dd0192208c2a584ef12ea2bb43f0829711320ca401b88eb012e07641754297900a033c46a80bf004e237406488230a9613bc262848d029a076c6a485a510de159407b84e509a50a1e1c18b3484db1bac1cf873884bb0254213425986be347a0fcc37106de1f044c2416382c6049a0c7c3dd07ae0b6c4bf413986462982073c0d501b6111a04fc6f106aa1c52029c27906560d644534027813e208c073883f013e208c01388991486014a04fc0271132027c474836104b20b4c0fc8714813f063c44280271132097442b82dd06ba027c061c1d313cd027e061883f0426097442b860f029a231445687df100a13b402d8431049e0a7c09c88eb070e353c2b5809e8273201441f80271132231445687e117ce04e4437425d818636e441f418f818620fc01388990fc2063c1a98cbf04aa097413683d905820c9c21c880484db009c44c87e1031e0954193802711320e4c136425d8fc2009c44c818f04aa20fc0d281d3100a13b402d83230f8621ba12ac35304aa075c5fc897f050d09561eb825507b909663298d1484ab0b844bf418f804e2264411818f06aa0d444748857018618e4297883f042632fc4fd418f9046096414b802711320b7442b87e1139a0e5c16c82c1018620fc10983d7031e0d1412a827f0c5e18e439e88e884b3208c01388990fc20964475825d19ce0f540ca826d90de0dac59a880484bb09744028cc911d21bc438a826d0e26190c6a685410586235214bc83f00a60976013832711310966411802711320e641ea83d9034a0964193880484b306f441f41f98e26151417141bf95ba05d20d9c61716f104f65fc812704c6059414b40c391c6009c44c80c3104604f446a81b311d206fc64e8804837f009c6d388988367193468a836105a61c4a09ec8e3004e04f444c861700a104f64718617004e22645bc886f100a231445684ed107e016c09cc0f7178e0b9c0a68d81022e0c2406680c101d504ae2ab864d140d030e471883f0186039e69a88d48187009c44c861700a2014e633880480a30c9c36a4027804e208c0da805111aa20fc02988e312a61364279812b1009014e02888d5107e009c41181b5118a22b465f8213037a2014491886f00a6030c0738857059210c412683bd06ee1332073c05111aa20fc0138823036a06f4402892310de2e6446288ad0fbe0ddc1ba836d110a35d44748cb711ea24d40d9895880a7161c01b805111aa20fc0138823036a06f4402892310de32fc46288ad0fbe014c42b813911d20f0465b88f5126a06cc617837512b1014e10981b50592039c5ee8431049a0ef402c805305520ddc07589590a3e04f40ae413991d61bac32a898d1a62154c09c41bd89da04ae02d8a6280a3009c69a8822804f009c442805111d204ac03288d480a306fc09588d5006e23ac37587a10d9e13640fc88e307ee06f402841f996da193425d85450b7a3532028c48f107e23143ef88e306160fdc65f8a5507fe01420dfc12b11aa23143ef86070c2e238c41f83f70426139c0de8b2501a6129c028c051095504ae2c3803711d607e427980dd02561b3c47486eb037e155c388868119ed07e601b88eb107e07e442b82c9004e22140ac88c5115a1f7c40284ed00b62dd44718337028e23a20fcc037107e009c4428159118a22b43ef8dd111d204ac40284ed02e7016c0a3c2e90376046c06080cd0dc6046443c817f170e26143ab8c0f0a5a14743b2825d0eb904ae01388850dc620fc1748159118a22b449184f310de254c367836d11c60c2c303893513ea261428e87691221009e01b88eb0fc21bdc013845911d220fc095892309e603744a986cf11c60c2c30389f50c72) (ReplayFast.packedGroup 6 0x204045808912d2139c040808b011225a4009801100120114023848f025a02fc0ea801b095a2af429483610fa90846009801100120204045808912d2075400d81e50041075604580890102004c004801103aa13bc27a89690fa21e641518b7b0f4d009e3ee8211004d06be2f381ae821f043c013402d805a009a15ac5e7056908fe11f802688b734dc01340f381e6009a1bec5e706f9115e38b802687c70f8c0134395872a009a1d2c3a5004d11464ef8026889f1aa401344478bce2f0a0fdc5e703f510ee6238026887337e401344179b7e009a20acb19004d103e2f38cbe880f179c6cc44058bce31b21ffc5e71b250f864e8802686970d2c013423d847a009a1e1ccd3004d0e9e61a8026870f323c013437b932e009a1bccca5004d0dde4e7802686df328401343699926009a1b3c5e707850d3e5418026868b2fdc01343439556009a19fca37004d0cf6571802686772be4013431b94de009a189c961004d0c4633a8026861719e401343058cda009a175c5c3004d090e2f3824285c7181401342db8c06009a16bc5ff004d0b4e3008026858719cc013429d8bce1612111c5bb004d079e308802682ff185401341339296009a04bc0130012004409987b7012e05fc0f3829c812f004c09984f506f2004400484ef0f660a8c04b41e78266004c02380451306079c1bc4211809601246cb4133804202040458089042204cc08680130012004400d8437086a0bfc02580490cae1edc11182750fc2324c30a87e90c0200dc0b68be90d661aec3e3836b186223e2151c02105fe012c65e8dbf0fc104ce00980090022006c3d781330f66123c27382110ca6193c3f287dd04cf14a4479413380421b2c5218267020103a60228009008e004409a813303a603a20f3c05b0042022c0448081002600240088cbd09ca03dc3f089610fba2dec4b48117017e03240f381db0f510846108829b0f6d0a763e480370fd10a6e303804b0092183430787e118761f72108c08b01120204108829b12d20a743f480370f8e290c3db8223004d0a76040808b01120a6c4b482110fd200dc3e387b70026008402580490c2a180457c8a430d7216ec26c837900b61f7407b829d0d36115c22a843b09910a763db82c108610a6e10887e9006e1f1c3db80130096012414d87e10c2a18042dd8b190fba0c9c5bd8378853708443f480370f8e10dc04585e70cfe1edc0108231060609c434787dc850b10444dd421180420bfc02587b71926009c1338211064e064e4f581930fb9084600987b70042012c17f8c930422009a138c2c105ba1eec106824c84cf012c01082ff1926009c3db817f086a0084009801100121f24044858105ce350c49942238042004c108ccbd06f105fe0bf81d592a61f7457c80270f6e064e181802082ff008400984f506f205fc0138cbd0f6d05fe01082ff0096324a0b9c4dd11e504be06884ac81ff148413840e78cc61cea031c5430aaa110a01ac05b159d00863df80130012004401080ff00c600d437280210f7e01240098009008e00446a4832300360c741b5899880eb02fc068812d03a61ea2031c7bf008e0124010803506460c741b586e50e36053403a87250ad6039c3ec40218026002400887c9006e01d4009800900221e7437587c90f7e022c044808100c60c941bc87b7003a25a4010801b03760f04517836b0f1a1cdc32a866f0e2234c42a98442804302040458089003a25a4009800900221e74375802118c1018e3df808b0112020409787d900c625d44b4412f8012004c00887c90f7e011c024831d06d601d437580090026004402580f313d61edc01387dd16c618bc58a87130f1a0d8c5cc87a881ff1e741cf832319f9039e009801100121ecc50783790e1a025c3db40638092004c0238a0f06f200743e38323073e0c72010c549131a13bc03180210c86110a04bcb7b0fb901d63f280750f8e1efc0248045002600240238011012e0c741cf87e901ce1ecc69787d91306307c1bc84d9019e287c4f587dc81cf1f1c3df804700920c741cf87e906d600d43718013001200446a489990035025e19187be80f7186c2f740758026002400880370f3a01d41bc87e5007200d4371801306f21c0c382845100f61f64040808b011200744b48c610c0e2e245e48b870fb2004c1bc87cf00760a745778027082213945e0407b806a138c3e587cf0076299c0b940758fca00d43df8013001200441928a0f0036022c0448081008a004c00480470022299c03287a9133625a201ac7bf01160224040804900260024023801111f20bcc6b887e9063e0e4c01b87c8804f00d444c80271372025a013c097004e13d446e403580ea00d447140758b9203fc4748075110a1b8c1748097118a1f7c03d883f197e0c2c4fa8631124605fc5c3886f06da0efc495832f0452272203dc8d50b9203fc4748075110a1b8c17488c5115a1f7c41f8cbf061605fc5c3812f0c5101d614286f7004e237404b807503aa03fc47487e1107e00d4471830b09ea32fc03d8d8d0a322ba44d8819280f7009c46e809703aa1f8442b807b06ae039c0438171169208440bd814f15961eac2a788bb0a2d00d604b8027006a237203ac223077203fc03a8369012e009c46e87e1006e13d447583ad1362009c46e809703be1f84565848905862ba454c87330af22ab46a642239046025c01388dd0fc2))) (q (q (ReplayFast.packedGroup 6 0x24a4369429790d61fe449c424b81a2053402788e104260fdc30785d50ba218bc35582a5131903c64298363076a26a4078871280d7014c468801b11be01ac46d883b042a0074400814d009e238412583250da21b4c30384d9091e0fdc4e181c102fd092e4358aff03e30fac1b4406b91a2007440080251076083416489eb064a21ac11880d6804b088c09981e707d60c9421d8c130689006e02988d111be225400d890f00d60c9c0b3802513d6236a012c02510a501ae46f805300362384400890f112a23443b1886b09ee307a00dc8d1003601ac44a41558c5e285a035c8db00d605541b0881f02e7034452a41558e321c5437786ed0ca635a2035c8db0a32123c0b94025864e08546888ddc8037225400d802306aa242a00dc8d100362254035880112160d7c1b0870f10a6207c0aa8223004901ae4688327026614643eb88bd09ba123c37282e9029a1ac428184ab165215c42b6401b96da225404f80230d661bbc3768d690036196468a8853103e009644a80251b4e2002012c83b041a034445288bd09d6016c0aa8ba90266079c4ca85dd16020fc4035802480a7237c0298037112a092c3bc801b10a60a5c521880116da1acc3778d691aa2196468a85dd103e07c40f3429791b620ec01b889504961de400d8853052e2d8c317871906c2207c52181f110010a5e01b889504961de404f802314860a5c400401b86be106c58d8a0b0e2a006c32f85b2852f00dc20a82871329092e376824b0c861c42125c037112a1bb412c88531346207c521880103e220ec02d824b11b6191c18981e7097a0dea125c2150c1e093c113817f06f107c6064803702aa236c41d87d7117a02d20aac83b041a016c4f7899513d5014e46f88e1121e014c40081551586207c06481f1112a01345a9829683e30d7c12c87791351055647088df00a6092c0118801121e214c0f8889502aa0b245ba833711b507c640081f105361ce20f8c56510020a6c3eb88bd066e236c1518b79183e181c26c883b17ba07c417242a390d620ec62f8663125e0b9214dc36b073e13f2125c8e108b20a8c14d839906aa092a14dc29b11290a8e1ac8d9d1352192c3bc429b91c2014c400804d1aea0cdc429807311b5014e52184f31246225441d886b00a6214c164820d12a60cec4f988da80a7248c435883b1486225427980530ff20a0649c833a80a709e402985530a82366c6ce41958dca0e14333872a814f0e4c67383d7055e0644053802c82c7063c0ca81cb024900260048162831f00240c74139801204e212ac00904a904f6004813c84e300241404033801200ca093c009024d039600480e484af00242254195801206520b7c00902dd08e600482568423002437f41f7801236aa0eac0091831071600485f8832700245fc415380122e0a0a3c009172104b60048152824b00244d2411580120fa2074c0090879038e00483ec812f002416a4091801210ca045c009137902260048a8a810300244be407580122a12031c0091361012e00483a28093002456540478012171a022c009139900ee004897e805b0024048402786c2155c4d18baf0e310086004801d0f6600b43ea83ed07de10fc01b879d009a00843e68b5f004e1de44278039837606f2010c009005a00743d987d5004200dc3ce86eb021a0ee4219843d087e0bfc619832908b225d43698b53084500b600486fd003a1ecc01b879d007200b401d84ef003606ec02d80450a3229340e24045803a1ecc01d84ef003600b437e80370f3a00e43c3877d07be336c064805b03762f2434489250232163c16380f7028e31d201dc009005a00dc3ce801d0f6604341f683ef08660fa421e843f098e041c05f80e30a32152c00d81bb130a21f45af811501ee1f32016c009003a1ecc08683ed08660fa421e843f09b2131c08380e30a96138c00d402780121bf41f683ef086610f421f8c4305fa009c3e4801d009a1ecc010810709b213bc00d805b0376046a013c98d0dd62de434089808043002421f80bf019235b40e240138cee0e8439d40118a66034465c40098026004400480270f32008417f804b00761f54016879d066e0da418187a6805b004c0088009004e00dc3e4802d14861f42016c0130022002401b87c900761f5401380750f320084025804900b632f407b8395005a045a01dc01100260024013879903aa006c04b80210112012c024803b0e36104c02287d1197a2fa41e18023088633243d480631b7501160098011001200dc3e481d5003601140238327133633243d4403b8022004c004802700ea1e640ea801b00420bfc025803b0f3a0da465e87d109e6254c3d38213047101d6009800900220754270801a804f0204045808912d20044004801304221f44013802105ce0c9c0a681d502021f243cc801b05fe012c27383690462104469680fd004208c414d814d006e004c004801103aa006c01d89390be617d411d837503ed009e0138013002200243e480130012004401b879d0f32008417f804b03260da2013c013001200440ea801b0102022c044896904221f443cc8045008e0a8c03a802701d20494232812c824b008414d8231024a09c41ee40758102022c0448969008a004c0048047002201d452a42a38026004400482110fa20204045808912d2004c004801103aa006c151846583a634d43d442a38026002400881d50036) (ReplayFast.packedGroup 6 0x161c2ad434b8b0e104a00dc5a900350d162d3801a8687169400d433f8b46006a18bc5ab0035077e0ef801a83c7078c00d41c98392006a0e6c1cd0035073e0e7801a862b14fc00d43058a7a006a17cc53b003507860f0801a85db166c00d42e58b32006a16bc59f00350b562d0801a8537122400d42978b3a006a148c597003509ce2be801a84e315e400d42418906006a11ec5470035076e2a7801a83b3153400d41998a96006a0bdc1d9003505d62a4801a82df13d400d415789de006a0a9c1db0035040618289e081e703cc0bf80f30202055c4478037119a054c19483eb0695055e0a9832302021fec432846f08da05342728162820304040a9c0f308290406193888f006e233419281f101e7054c08080f31182254c237846b09b213cc27a88b905da006a079c14d01e5054e0ab801b0ff611b4235883509da054a0b1c0f709ad055e0ab846f09de140c45c4157829a055c60f886508e211b4367860702de20d20abc7fb111e00dc466804d09ca055a080c10102c613943fd416382021364367883502c6181c236814d08e2283c432816f846217d20b1c10109c2006a080c10102c622e2079c5af0c1203ca0b1c46f029a1b620abc46d08d6054e02d860d084d04064648101003615240a988cd131a18bc20488c116c620d20a9c549006e223c04f8d4910f621941018231106904062378b8f08e211b40a68a211192181c36784f30ff606c40dd86091032009c44740f388da1272072c95310a9030e109860b13e902d602d84ed180501c64a98c390c2e154c2a084bd13ae0a0a028c34b070d00a61a88162803702d4061883b00a205fc368833b09b213cc400805b01ca0bfc07b81170652032416e881f0036064c1888d048037030c05a817f06760fac22884f31002039407b883b00b6006c26c81170192207c1e5805104f21b4417f832917de0b740148bfd02f605d403880310332055c26440e5816a0fac0bf86d110d62654079829a805302fc05a80c3107605fc368833b09b204a41f5880100b6046c08b80f710d6265411e870116a5006e05a80c300a219440f3837b003613044a9401b81ca014405a8651067e086c0f3837b04ae0bdc00d824111c1006e02880b50ca20cfc0f3822304360dec12b82f70036087401488810dc621ac1c183a481cb040406180510ca202d40f3837b01ca21ac19f821b04ae088c1f582d308a2354428a8967062a04ca080c0c300a202d4328833f0436079c1bd8257093609c2072c2ff07d6014405a8651067e086c11181e7068902d605a861701860144328883b01ca1364279880100b6300a072c953016b20ec46d80b5060621aa05ac0c311b620ec45e87d71246200402d810102a62204072881f019202d20a9c83b042605342d7860b003622f43eb86e305d22d8c31b86310d62093c144822b17b1040641d805b05fe236c0a6860b003622f43eb88e10dba00dc2728995082225ec212822b07ea0fec5b1863117b20702072c3a90dee0bcc0288d3d0b961ce204bc351012e0a42061c15304e6207c4688051029a030c080816f11020d5c37b80e5021e0c941d4844681cb039446d827302a623440a680c3020220ec6e681f081cb09cc40f815300a223440b78881010e22340a680c302021bdc00d86fd0c2e039435d8029043a24c20b7c0c3112a20ec195816f05aa0c9414b42d5907627ac6e688da8187207c028827905ba2fbc061416f80a209e40bf82d505ba2fbc193816e85ab053408082b183e20fac079415384e6207c468805104f2200400e889517de054c09c81a50e5221aa0a9c05104f209cc4688801003a22545f782dd02a60f64435836b05a909ce468801b01a214cc494842d107624a44a988db042609ca02bc6f500ad06fe0a581be800f001c33542af84860c5a120c2d704460d0c2ef82af04810146158805110d6006c429832513d61ff446d863900de1052158c05110a620043fe82b113d620ec4ca8037059223841f5805b069e183412942b190d60ac4400883b11b6016c5bc871d11290ac600d861711b605fc451883a80a3214c158801b10760b94028861702fe228c46d42e590760be41b582ff029a225408087f905921bdc152860d0a71014600d883b05f20dac173814d07720c9c02886d711a213641f5848f05fa207c4e0825507b6220416086e307060b9435888e111b60d062d685af08ad0bf60688d2685f30be430b82e7029a20ec106883b1002016c4f7822307d603dc56382d285f3200400d88db1076228c0bf860f0802016c1f585ad18e6089c16942e5912a0c9c36881330c0e14e216bc1e70446116a158c2e705fe0ac401b88e1107624cc0f842b18562225216acb3510010ac642982b111b6006c41d88a302fe2cd449b880085630b9c4958227107624cc0f3822305ae0ac416188e085630b9c49981e71256089c11182d70cc6053400d86dd0e450a96161873684e3088c35f4071903e00ec038808703ae0d4c0bd8271111a1c041a042a384aa008a14dc03711c1014e02981cb0089092e161873480af012c02b802c81e30d7c32a8b1d071e1c4a035c7370e6a1a5405581a100c60ac403a83b280a7013c1ea839b03ed013e19083d707ba0b84044402985f228ca00dc05311a2237c0a6801b0772013c00e802911c22004035885301e2207c068883b0496236c32d8df7004a263428c8297064a)) (q (ReplayFast.packedGroup 6 0xd543ff873d106e190c29b442783c20f6a02cc059059e10c21ebc15711da243c0ba85c907ae1b3c3468710882f084c30789f50c620534208897b081b29f4115846087af055c0ba8991062e0cfc24c8c5a87a32f1c075416982d2049a141c5550a860a0a0bcc179121e1c44389855706c20d8c46c889d10b60adc2b389530d9e0cec4738607079316bc1fb839b842a17420bcc64310860e6c4878b1f10b630e447381790e2a1c4440483610c5e159c5b1833a873715146eb439782ea1c421c2c38511ae243c1cb438591b20e1443f86f7072f21a446c892f106624e21c2c6e30b5e2d8c31b863114ae182c2d787d305120dfe4bd822b08790d1e39b829b00e90cc63378bd704e604720bdc17b00590cbe1a68abe84f700ec1a3422984960dbc19c41c7838e0e5c1ec41e380ea1cda0e7c3711859047e21b83d507362c24044411d80921a5a082c1cf03c600b2053c14d014e0c9c19187ff10d220e417381050462313208cc52d137e10fc47e410582fe029c19183270ffe047446c86cf10d20b9c41c87d3114213641f5841700b6234c07b860f022e03040668c7304521d0452381190862026c21340a7882a047446c80a702d60dac0828869070621fc12a881d023e0f541ed83551952078208fc0a702d6047446c810510d20e0c43f802910a220e430682c10a710416053816b06d6047c02282d9020a1dac09cc31d05ea090a08fc0a70366234c0b5836b07b6307c08f82070639029e3ff883906fe029c41c836b0366234c09c881d024a21445b1863911ae0d841ea83d7038e011209cc3851071029e0538838824b0d7409c40a78ffe047446c83b9066227ac469893910d2029c43f86e5024a0e1440e412585d2016c109803510d204944288b63065e09ec57b43318ffe016c1c2881d06c20d7446b885117fe21a40d9833111a50e163ff8ccb00b618344508411197a139443481b311a610944bd811b07f608bc11581ad0866045a08ec3c9070a04740f686ce879324dc1c2c17f10720f24193832307090f2630b88d3107205fc1e483d103ee05ac1b583db038a0c0c43443d1823a07b436943cb838a2b5a1e4c11d011a004c67283b58dea0ce21c2c7ff06ff32f4434411d86fe1bd4379889f04820e141da83cb10a20b7408e869703c61cb4397801b0d9a0f6a1dac38506fe1bd4379889f048220e45bc86d10d2621a419383d105850e161bf88390dea1bcc44f86b30c5e193c46983eb16c6115a1bfcce5070a0dfc13883b510a20f2c234437f99ca0e1439c8735081a012c34183c903c60dfa1c2c3850e72092c1b5839f02d6113c434438584e6011401681e305360e1434b886905861ccc41c83db064e0f42234cce504f218bc1e4840d04e60114016829b0d320b0c337889f0c9e234c48d8838881b1ce45eb87350096227c34181e308c60d121e4c3c9081a09c40d989eb049621a4193844f90720f4665e87fe87931bac1e481670ca6190c428889f07960c141388b8b0da10f2e1e588d70dd60f2434086530c861cd4138889e8797185c4698839114605fa1e4c6eb0e2626340ec8305113e19bc5eb873705220f2434b437f868a0c1446b8519003618bc16e816f0ffe359443f818f06a20c8c1ec850f10d10c560a9831506890476025811d005a09cc1e5837f19aa0ed21e5c04b023a00b41398d7d0482335444f437f80960474016827305ba0dfc1ed869b0d9a006a08ec2dd0cee004c13883b50d2e090408e889e876b195c322889e86ff0b740e7802d0cee004c138829715321a5c32b889e831f0d440c783d503c600ea053c893064626b405389a086eb0dd438a417982f201c4473807300b6243c44e837f134613640ab88cf104d05e6487805b021a236415b8b7b113a239c0d98179089d0dfe44e8c1f067605e65ff887280fb01f4569817886cf08f417c8b5083cf055c36741dd8e860f2a04ac14d05d22edc50e8a470e5231bc1bf8095038504ee4878037001a04ec1af890a83ab1eb43fb81130fe104ee1da86ed0dde014c0ee864d03aa1bc437586b30dfa0d9c09981e7064e177422e871907a204ea0eec90f006e0032079c0f303b907e607981f8822703cc089418581e60612232c0f308e509460798250869b03cc1a6446181e6240a22dc0f308c10b4607982d088b303cc393444b81e6342a075c0f301d5111e0798c36888703cc551443f81e61da221ec0f317b110ee0798572871b03cc1c6443381e6303a217c0f317c9070e07981c2884f03cc5d0442381e6256220dc0f3085d104e0798b06881303cc39f440181e61e221f7c0f30e990fb6079875a87d303cc3ab43df81e61e0a1e5c0f30e910f0e0798a50872303cc1c8403f81e600fa0f9c1f30485087e0058015043d0ed637786ed0b922cc40ea83b50dde1bb435985e30e3211746f143b58d661c2c50a43b3901e0344434430984060c2407b87f283ab1bb43778d5103a90e7601b8a2c83ab185c37786ed0d6617742f086590cb6014e00c8d5e809f014c027412583aa0f5c1ee839d02490e963f7801d10910e8e11e83168743090411e833e81530d0c054833e872705d438a415f81e6057a0e0c6c7038106563638194806b183401a433780821db2149c43505250c863638a2080e30cdc03840538642014a1c7c6c715c10e1e3618576870b0c8c56b437b8a8636ea1bac1750d390d662c3855c869f) (q (ReplayFast.packedGroup 6 0x210401b889b0646307c0e4839d0726319c412439d806e226c1f58841036621c465e80f706260f8c0504393804a13cc403805b09b21f8c472860f06de0dd4438841504aa10444bd8023084a08ac37283fb07ea2d8c0e0863308790dd665e841486df183c02d88b1064621c407b811718e603340608d8107a10d1e5f48022867b01343f6425d80b620aa048c09101d20d3a04ec09d04b90cc6099832508710c7636485f50be6198c5d186ac86230e7c046819f027304e45e2430b8e760ed439b42f585ba0092054c27105f202a403a873885d719bc1a3829e85c716bc042c4110d8e0212156c55314d50aae1a880248397020c0e5819f02610a7e3228330850b012428b42378b720092104c35f004907260ab86d2804f225c46988e5004e20820d4c4950d6214041c740f588220e3c26b849501ea108a0bdc3970dda1bbc1ce890e816b0ab42f8405d816a01743a7877082ef19bc1428bd6827f0dbc1618695008a01aa06ec1c902f500ae01580a7112500ae0158361001900ae00680dd0aae08dc38c802b1345037600681770aae04fc04f8023046e1c644d186ed0dde0374329801881bb18bc01280d901c2037405f8ae501221e9c276821502b60a1c48d805b0c1e33144b8824f15ee08240d4829f08c906e610a85d482ef05dc4a785570bb62ec20bbc55702b2054c1c983750d6a1bb4377817702ae041a0bbc5570e3228ec54e8467068a03640dc8176850b1cdc0d0833884eb054c1ee423782761c520ffc44d089210a20fdc2f51a3903b60098105068903ae3968273008a1a5a05ac5ef0be60aac11b40a3875207ea045c0ef07bd00960ff88590146009464e885101460094271884b1052016c04580ed01ee211405a8b7903660c8c303817f10aa10444bd8425044e08ac11783fb063a10cc0498088816b009404580f7108a03b4414805b03fe216405184e3109200dc0dd885b05620a1442a8617016a18bc327864112ca1c0c01281ff10b21b8c08d802301920ad40a7880c811720a4012805b0146138c045885501d6162c42440eb8c2e0fac41480a3004a0ee45bc8b7d197a0ac4189885b07c62fa4423408b87d6028c01284e303fe2164425805b0c1e0b8c158817f08a2216c01b8cc910922df44068c73022e2fa40b68227019a0304011838b05b60b4c075831105d6024c13a808a85c70094307805b03fe21640a680a309c61ee4208897b084a08ac1fd83f516c61354318843c850b028c01284e300b6183c0ff8859082210941fa83fb10961ee442481bb0236030420b41ff804a07fc4248829006e216c08683a510a2028c02d84ed00e2321440686a10aae0b8c4c6424582fe0fac02841ff848a0d8441481ff10aa00945bd88511346155c3ba426f81b2038404841ff83fe09164068829004a319c05141ff82760d8438987150a8a191c3ac40a39052028c1dc802503fe215430b81b316fa32f41898157087107fe01281ff108a09145bd81e710a109160128cbd02fd07fe051802516f621440ab8c1e836f0c8c0cbcad701cb071436840a3804a04344258849074a214441481570d9e181c051817f00b6101420884e5190a25ec212880d045e08ac1f883fb0332132c26180bf091a046c0db843309a9028e012810d074a21440ab80e4804b0c2c428833d0146139c01240a388e2216c0cb86fd0a3211cc45f898c804b0a144228829004a21240cb830b10a211c4478885b067a1bf4247812f101a028c0ff898d117e09120ffc12f1542211c40685590a8a259416281fe814726a413787130a8a25943138c5f0e6a06841d64025861621443f78197091e0c9c23886d309b2216c1428845067a20a4012847308dd0096193802501460d844d4826f129a15146d040a38da61364368860710a22034295841104621ee40514471850a1fbc01b88491b4e0c9c422882908e21052142c33d032e0c2c42887ef064a1b44142817e88e7065c185885111e2216c41485190e2a09144c64285864a1b44303840508220a1442d88f113d621542d78085810a140a19ec7ef02de0cf20cbc30b10a221643f7833d09b205bc294848f032e211419289eb08df37b425541978fde0cf442c830b10a205bc29483eb09b220a43dc82ff08de08c4208860d0147028c1fc83f30d96065c53e85f301f60f0a238c30310a911be3f7836910b600dc42483e1864e105219ec33b06162144367895301ca181c6f685af14ca1742185c7ef09e60c2c19d861710aa248c422830310510c6e2a086ef09322642185c4f30d9d0b8e41482458c5e0c2c18d82e3077209143f780c902fe1b3c5be84d9165d091642a8327048a27e436842e3954e21543178849006e216c171860f190237b442884f31b890c6e1858aa710aa18bc4068361109200dc42d82e30c1e32041f88ded10a213cc60242e390aa18bc3f7860f00b6173c12785ad044e0b8a185cc5310a9091619389211bda21420ffc70f0dda11041f0830b067a1cd40d0824503fe005418d83ad02ea127a12dc66504b61892236c39f13020ed439d446b820a0f6a234c6e516950b8e16183eb05c510861fa863b0b990eb6282833885a3267441241df889a112421041cd83be073401640e38936038a07ec27906c9035637b835701aa309c03183ab075a074450c409b922224ac07e83bf07820a7c04d82d086eb1bc41ba444f8fe61fac2bd8ae48863) (ReplayFast.packedGroup 6 0x29c52187f109da09721dfc82b042632743f883271a22105212ec82b001a290c15887f104ba2d8c467863919f6232a1dac00d13d6254c0d9832709b220ac43987f1003e09741d286f519ca015c04183b50cc6104430688cf11960f1c39c856506410ed6006830b078e233c46543a5874a0eb63798176874b06cc41589eb064e1fc412e861716a2193c6014251822e03340608d8104a10e4e1cf85d708d90d8e00c836284d31714134862c85bf128401582de86fb217c434801d0fe1001600288d286cb33a44034363802e003c010435f8dea250a1aec871197a201a1acc37d0fd5008601087d086af1044272842481cf1b1c268856501ce17ba002c005112d0d463768258850b0724369816f056d01b622f846309850096036802480130024012403d807a009213cc285004900ae13c802a80fb09e403e411d823a009206ac0d500490a7e14f8024823f047c012418f831e0092092c125004900a601480248223044401240f181e200920dfc1bf0049014e13c8052843f09e410f425984b2009209ec13d00490cbe2c18024851709e4145416782ce009218ccd7500490c4658f802484230844012430592620092175c47700490b7e6e8802485bb25ac0124087810e0092165cc9b00490ae65fe802485531d7c01242a7963a0092024c04900490a5e55c8024852b29e4012426584ca0092135c26b004909a61348024850309e4330407780ee009213ec363004909ee14a8024844309e4110426d8c8a0092133c6570049098e32a8024843b0874012425b86ba0092124c3570049015602a82ca80f3038403c8986842f085c01241fd89b6123c133418d8a6612ca0c5c6ef1ab904de0688b24826b06340c540b3826a02cc09b41e983ee0f6a082c10519ca004c14b80ea83b3089c16d415f82be009437887f300021fc43758809070604ec40186b3042a1fb40ea83eb02fe1d84169415f8de22c44376806d8cbe0d7c16e82b916390006000806d06462c8a036c0010fea00dc1588808800301b43fa8b790366181c4018ab10b5e000459f87fe8003057c37887f300da1fd458883230da606cc40184450dda1b6c0808b7902ca0ffc40485af0c0e13643f687ad0a6e2c74208856b004a13444bd822b000218cc12d416986c20f920afc06d0fea059c012810106461b4c5bc816507fe20240d988030b5e181c26c87ed0f5a10442b584d112f608ac21080010c662d8a000c43d0002057a0b2c6eb04da260418883ad063101b60b28803006e243c40487ed00da340c33781690a6e07a20b4c037121e07f4404406d82ca200c3f68037121e20241dc810116c618bc389871100da0d942a281770a1501b601b880902d2317c337853700da1ffa0b2c037121e20241dc86170c9a01c461c806b0cde142c0b2406d82020d8c036408b8d56128c249849101161742080c263101200dc3fa8101163a00940ec836106aa1fac3f9824906461fc43f6838305021fb401b87f502ae1ffc6658a55054e10e4401424984c6202401b87f503b20d543f983610fd6092426c81570ffe332c4f58a1f1005092620a8c1f04f61fb20ecc1010e32194c5888714820309f4124864302ea1ffc0ec8b1104c6202401b87f50e7a059c3f9802502021fb4153c20d04f606cc6888802820305fc080427d8492190c1318809006e1fd416b873d06761fb460f87f304f71ddc3f8426384c609ec12489e305ae1b3a13dc6eb16da200c4c686530c86344c138824b0c5e09ec19f8157142e1ffa13dc6530c86344c13886eb0d061cd2131c2630dd6263432986430d02344c138873484c705d412487ff09ba05fc5eb8407082218aa0b4c07505be0ec4375865502d20a6c1cb82eb023a1ffc161826307ce0926182824884c701d414d869b10062ac45a1416982d2200c32a86eb0e3625e44c683630fd626743ff85371a6205da0b4c6eb00ea1c6c1f3896b0fd6185c03885b90ffe05a41ac424983b2344a10dca9f0049075e4d48d550a1506ae16082c90d36064e328802481272504012403f812600fa0b4c13b1a6a0c145b641658fd61ffc0b28519121a1b3a0b2c13b16d9052e26c809f0e7a1bf42508431024e190c6b64127836213fa04bc55313190026043816903ae064c093800904c6052c0b2809704ae22cc26486b504f500f616e835107b1009e013827d043600f406780a6807b086c124842d09b229d2013c231007a181c11381e7004e183c0d588e6804f128413e83b9043608c4303822707d60b6c16986630446183c153841f004d0a9e2b586c51a0d09fe07b838684fb08c401e8607044e183c13081ab844606aa130c8e7006e225a10dc03d0c0e086c00680371012159c367421b844e08c430389370356088c307880283570fac16941199a5e029a079c9850a3a0b9c36e83830232261205bc21b004901b669a87ea807b0bfc11881f0803f0fac11f4005803a200a001c00305921a2443c83bf188a02dc15482a7041a093413e827f0c1a007c229863500da1d443a9800510c21fdc1928414800b102437080f280070b2443c820d006e0efc1e281ab007a0fa43b9800308b2311441683930722001407986e1065e110a002c3e90ee60014215844704c10e4e0a686e305d20e4a001c03d0006000400f8261105a07e21cec14d0dc60e4e2b781f886eb0e4c420836f91ca21c401b889b09da0dbc1ba439384f2))))) (q (q (q (ReplayFast.packedGroup 6 0x16bc5eb82730cde183414f826d05360a440168265157632d4036407b86d609c439a8677039a0d0c17c81e900db183438d85af010a0e12031c36b02de0cec00c8325000e018c12080e680c705bc19d895300320c94003800f001a01740d281cd01020afc1d58697004618bc6198b6304ce257c436405d86d60c5c0f4805792722d441b381db009721a41d98a54800f017400c800f001a01343da804b0fda0c940b78057081e20ac41c89530d9e001c6b980630e6e1ce403d867704e207341d1815a80c71bd40ad8241047a22dc0918316800f018c00386f30dea1cc41d0815a800f0dac003807b00da1cd400d8677039901b6138873302b608f4036831701021a5a03dc68704821cd4138815a800f20c430c866f17ae001c14f826d052209a44db893b0f31018e1b588310d721af435a84990936018c139873300f6056c30c8007053e09b414d8abb04ca00b2003c41105ce16bc0a6871b042a17441fd831d060e17bc119823501f6001a03dc241047a037c18b8147039a020415d86970442099a031c4990d6a1af45eb83a100fd0176007800d009a0cec0b787ec8097003c006804d0096015c3f6403f85ce140c2b281350e72350c01f806280af05bc4a9883c80a7185c41e404b9a22012c00f86eb1081012e02687b50416086430483f70b5e13742478411029a1c6c00f86f70046134402e82010132285c4bd85ef0c6208d40d1401f8c120b8a00cc6d3039227ac0a6800f001a13640b78005082a16bc00c801d009a103c3e988a100b61044212897b07ea0fec115822f16c62dd4167843300f610ea00cc415039227ac007816f000a1ffc6e687ec802f34d440740139502200a007c14d009601f400989530c2e1364072801f0c1a003c21a864f03ea1a6c3318455048217742d6892d0749003e025807d0026185c075866f00321acc37a8db101da003c00b81150326177200cc0eb0cde012c03e80130c2e015c03f800f002e006435d81150bba1784029819280af19dc046832300fa012c009801f01ca185c19383b90e36015c086869b053603bc39c85090aca263408440ef8646007c19383c7121603ba086c0e5011a0c8c03e804b0026007c4a98327077218bc3268683021a1ce426c835d04f6055c18a80a700220d62086c71b0aca09c4084c35d02720416118824681d70234191807d0096004c00f80e50c2e254c19386990d2a1934320819301d60b94076873701df09ec1ae40ed8d661bd46d8800f002e014c08a85e081d71cec39a836b0dea039e49c8b5081cb007c0468327064620ac072836b04ed0396025807d0026185c0728d730e7235ec37a815b0c9e1a6c22a85dc81cb0234191882b064e1fb4025807d0026254c26c814d0aca10440b1407d811a0c9c191804b07a60f34170804505ea0f3c16c8d7300ae007c072890b12a6185c073882b0fda21040ad864f01d609cc0cd81ed036201e416682930aaa01f42df826e81d7193c4a984d90c2e35cc39d8d7b0d160a4c2ee80a707e211740678d8f01d9039e160820d0c1a094c126805b04621fc2072c83d150e0bb2046c04b13d6105441e860d13d6004c41e82f50582105436881c50a7221b2025c3eb0096084c11f808d14860f42046c08d01ce03943f88109036e07240a980a702e61faa046c0e701ca0fac025823f07721c6c0868b7b014e0724084813906ba023416f80c906b1039e1f5804b060608fa072c3eb009608fc181832706460fac025823f07721fc404680c9101e232c67d8361114621c2046c4110c1e139402d842507f625ec117822b10c2046c08b809d0865012e1f5823f009620ac191808d021207240db80a702aa0412046c04b10560c8c072808c80970fac11f840f0b5e104407587ed1486023405382e1091e137402580e681d7143c31080a709ca103c2d784111ae60a3435a86f70dea039c011815b092e03bc0ab83a1048201b407540ef881e0b9c07b8d2d046a08cc2d7841110621ed46868b35070210bc57980ef07f61742046c3eb047e103c5218327011a029c369816f04f62104157c6eb05c50596068818c802720f417782af1006004c472837702ca2a02176c86d006a200a0b2c6eb19ca0ddc1918b7902ca11aa009c83d055e004c4018c1f15020cea009c83d055e200c1dc871b0026055c158825d997a04e2009c2ef1ae60abc40180a700260e4c17b8d9e80270ee438d813910da0c8c0db825d05da004a17bc399055e0bdc4014399858605fc0fa439399aa327413842f7997a20f212ec2af014e0bbc1dc871b08d6097409c42ef907a007c1cf886d0732008c177836b12650abe1938415011a0dac1cf883d03d324e4436408d864e07a4213808d0cee0c2a0f4c32703d109ee38d83b902720dac00f893904f50a660f68953053109ee1b5871b077204e413d883d13d60c9c13b427b86d61c6c1dc8139166a1fb40fe816a83630bfc15781b104f60ac2157c2ff09c61c8415880c904f70d644054277966a1fb212ec1e5100507de22083ac832f34d44104015802a333413b827a827300341da825d06460efc1c981090cee2de40fb83ca82130e7c19183eb072608fc33b82af027204240cb4139873e04e2157c01505ee0aba1dfc843077e239a1efcc9d014d0efe191841504260c8c1df880912420f4668880a6877f13b402d88cf104e228c092425d876a21b4439800d077e) (ReplayFast.packedGroup 6 0xe140f84015800a0c9408782f3040e0af2002c007001e003438d802d002a006401c801d0ffe1f4c4508839037613b402d8a2f037a207401880230dee09240218005070a31ac0514043801e00340038015003a20e43ff81bb00b613b408d85c905310076007800d003a00543ff800f001a001c016801903da254c0fe80048073001c02180158562003c00680470046005401c87f106da24e419e40158562011c011800f001a00b4003833d002a1eb43fb8807006305340e78b8710f2261447e83ef0a5a1474200861b0b6a0232001c20d0592000c1294015801e003419e80070f46003c006833d000e00544a9861709b207dc0dd8689078206ac1b5847b0b22159439c8d7b0dea0a4c1b14015800e003c006833d008e008c158802d0096159402b86630cee01d40dd84ed05d2016c08d80c1019a02fc371856517ae05342b7892506d60dc439c86b50dea0d8c133860d170e2f2434482c1130a146426483f10062100c0268015022a1f6c0f581dc80eb053447285af0119015e5eb87350e761bd403a821b06c5012e0168007001e003419e814d056201ec02b87e31162239402584ed00b618345b18357059e0b1c30d83f501e9015e3318007001e00340238023067a07dc0dd86e309da016c382811b0a3202fc02b892506d61cec39b830b0d6e1ad437a819f132613241b186cd08aa099c349405792ee041c45b821b03c501362d78c1a80972dd44724047800e003c00686f7008e0ea408782f31ae61ce403e807f009a015c0258b5f06be126c19c8669033e0ad202bc3a90dee092402b407b89da01ea026c7a3009901fe003800f001a01f402389530c2e01343d183a9021e1bdc26c87390aca340c33b82f303260b340fd82431ae202e4088869b08f630f203ec6f7008e0ea439c85651a06198c08787ed00fa02044a9407d9a06198c40185af0fda01c60a6808c808f011c3f886f705621fb4208860d00c708c418e4047856200e6007800d000e00b419e835d0d8e06ec19489eb0da6136402d8013126a030c318811b019a030465e841112f621843de840c805b003c006871b005a008c18c8047007201c40a6807d1a6218bc03183eb00021fc440182e7042a01bc161817f06ee29dc16d4063801e00340168023008e00e438d807100fa126422086eb000e06ec158804d00c60ea41798b5f00961ce203ec00f001a00b40118047007201f403f865306c501f63758177000d011e375835b140600740eb4039801e01f40028047001a001c19e8dcd0ffe00e440e407d8152001a016c6eb000e003c006802d0002007403e883909da016c04c80a983da254a04cc01d000a01cc64288c280fb00b4007800d00020cf400381f700fe003c006807d056101fe38d8d31012e0d8a03ec2630c1a016c51c402d800e003c006871b005a01c40fb82b100fa0db449c804d100614dc4c6862f061e098a03ec7f110da05f40dd804d00e60c44031c1bd06b100b6023800f001a0df41b6802d0ffe24e40264047800e010e0f6833a805b003c006833d065237344f580048033201c00e88d6800f003c0068019000e00b41948063008e01d41d7829b00fa254c02180051006016c272877f0332037418b4043801e001c0168063001a2d8c0218073020218e44034043801e0034003802d00c6011c00c8329076201d414d807d00fe2d8c317829f023a010c39980a907420d8a03fcb630c5e084c2d7814d1a221ffc039811d0cc6023203ec019001e001c016832900c6011c03a829b061a0034366815700fa02640a6807f000a16bc5b1808d0c5e198c035407f86d605340d580ab0cc619bc399808d00fe16b435f8507068a06941de40ab8e6a01ac138864106c502660038063001e00b40ab807d00321b34194804700ea0c340a6823701320234331806b0c5e193c5b18004813310d42d685af0d7e001424f864f043e177a046c60d184101f60ab80190d9a003c003802d0652018c0238075001a1bcc37a872f00860d8c055864f0009018e1228018808f018c6b9802d000e003c006807d0dea0d8c120804712a6200c002805b09ca08f45768317017e33ca023c00f001a00b46b986f506c6090435b86b300c6006419486cd02ae001432785dd0d36177c349845d056607cc3968345063e0644023407d80c6001c39b87390cc6159403e808189b201ea03ec02d000e254c40184e500f71834036c4110641018e003814d0b5e182c02187370cc6308202bc2f3069202e4051404b83120a72021c5af0db61bdc0118b6314ae182c10985af0ba211340a682890b5e182c021841112f617bc115861b087900b60038019001e0034192816f0676183402b80630b5e00b436d86eb0dee008c1628b6314ae21843de88710c6218dc24a849712f61004144874a805b35cc39b87390cc619dc1388273039a00b414d8317009624bc5a8404b847a076c497804a80c7015c003816f067618344a98019064a0534436823100c61cdc33184110be9018e00c832502de254c43680070676003c00686f700bb0b14011405782de0cec4a98019064a001c1b580630de61bd4398872f00ae367c120805d067e0204556405780ae24e419f824116a1018e1b5800702de0cec4a98019064a003c03d8063086e07a449c806d0b5e18345b1862f0c720214438817b10d101b60038019064a05bc4a9833b06d601ec03181e90426)) (q (ReplayFast.packedGroup 6 0x139c31c8010805b2624168401f9486003a00dc00f148600140078327082a002c053801b107a08c400188e71a6a080c15188208037003c0538327082a002c6e68d111a6a2a1c405825b1155003e00580050006003413080371086183c00d8179104e003c46c83f709ce14ac001803702f2209c1098c4f025d006e001800d006e006c46c800f89e6003a00dc00d000600dc5f188ec80170014001816f0016003413080371086003e181833a801705bc00282ff00060c9c0f086d702fe007c21383dd1486002c14d83b700360c5c12a83550a0a23fc2b081af1559002e193816f0dae007c21381e1005a001417f81310216002c03080b2800b00140b7800f064e1b5c0bf801f084e0dac0b58031000a05bc007832703c21b5c00f8427005a000c14d801b1a460c5a018c08910da3734415402d81060674098401f83c2011434881cb0035003e001800d04c200dc439800f145600b2002c003000a05fc00f800d006e21cc016c3250ace1b5a00fc3e1000b001400f882b0006013c4918007108620f46e188411a222a1c104401f800a0066001800d006e210a00ac4e115e90016002800f8006001c006803710e6248c46c40079486029a002c003082226ec6e688e680070054002800300320ac420782ae800b0fac0038015000a008c37b8003003e0062003c41502fe0142002c3eb000a0da400a848f000600641f5834114e6001a002c015091e000c00c83eb068229cc0028325082a001e6e688408007000c0168023000a27ac1928015000e003c00bc06510e1003e001800f001a001c00a800509420cc4016802306da24e40194003801e003400380150c2e0014250833113d60c94016802300061bac16e8017000e005400289eb005a008c007800d0c2e1284198832500061bac16e82c51a6a202a001c1f700060b1401986eb006100ce032884080632db44f680fd0f420a3a001c82b0c1a000c69a8871101e1bac6c38b6c805b001c00281f713d60c9400a84a10662003c006802d105600c401988710776005a019c60d000500c600289eb064a00b437b8617002a001c0208d35101e035412480310f9a1aec10e8093006500b6002801509420cc4007800d005a08c401c8041007e24ac17d800b008200144a989eb02520484003800f001a0dac6a180430d7202f40a8812d0671010e0c986f70c2e005425086bf0bba12ec05d845502221a6a020c0b7065d00fe00786170dee0034002801509420cc40168039032601ac01885ad0cc601c201cc2310592083406b40318c2e064c18282570bb900b6002895309b2005425083310c2e001c007800d106234d4405802d1bea2102016c6f70a522b54069803e803320f401880190dee00540028007001e003401c88e5008200b44104041801e0034003801500320014018803911ca0c6416480410a320cac3ed814d036a03440ae83bd02c2010c0c3836b00d21aac0a183770ece183405a83ec8083031c0cb40398dee128456880391042035412480870f4e036c03b804116920a5411c4031802a001c27386a70062293c021c019002a001c27388e5095a146429580c7104100b61ad8d550059010637b86fd00720924043809100ee2d2411c804903a2017c0b880ad029e121c1a7403980062c54306836b054900c600a80d11042003c00680190dee001400381f7005a239401c84350062010400182810c0e183409f4041829e0354124808705d603a201cc6a50452183404240318dee1424282836b075207a4125402d8f42031c2a28d9e80330054003800f001a008c0fb801911ca20f469a88210f42367c016818b0a8a09f44c6862f136a0cb458a402d8046001c00a800f001a20f469a88210032239424783eb05d2139c454814d005a12b428c85270a36263418886b10c5e2a1c16485ad095e115c1fc84110c1a08ec209402d801e003441e801911ca0054247800703ee008c3ed80d101a6031441087a11b3e13e40c5827d14ae2c541b58377091e139c1e183f30a4e12aa00cc015004601940034015800a003c006801509e6248c4a986cf06760064029886d00ba005400284f306761b3c00c805312a6248c43682e70dee24cc00a800509e60cec367801912a6248c4368607000e003c006836b1a861cdc2b2866309c201b200cc015000a13cc19d897b000e07dc00284f30676248c00c802d04622d8c317863110e205f44c6402d800a13cc19d8953005a2a1c319806e805b00142798953005a32dc4204019800a248c279833b003a001c0fb841109c216bc367860712a6003c006801904262a1c10c882b005a2104020814d01360c040c284d4805b098c18d809702b50066002892309e60cec016801d0822001c27085af029a1b3c30382890032125c018882b01f61352018c007000a13cc19d86cf0c0e0534491801d005a16bc27084110512006424b8041045e2d8c1c781df1bd100b6418823110c1006603780410822138453e8018803b08cc115882a8033077c2304015829a22843e98005000e003c006871b1072005401182e9003a234c307821300b20064192841509c216bc5b1897b082206a404685d10512077c30d822b045e112c21d80f90345006641c801d11a61c6c00c401d802a008c007800d107200144f58331064a0b1443440159072001437b801513d60cc4192860d10d21044031401590721c6c46980150033) (ReplayFast.packedGroup 6 0x228c01a886c805f00140008329003600bc0f380a6805f2a1c01780319a2220f2017c8a30025006e00080050c2e003c0068323004a00b400d8026805b185c007800d000204ec4f6864d16da0f3c34d82d712a5009e1ae8840804b079c21c401b8002003c0068323000e000c00d882b10621ed442184e508220cd400fc0f7029a07bc26a84d70712125422d882d152614d40648721035a2aba007c0050006003c15b401b80020c8c1dc820d029a001c306805b17fe1ef42728411001e029c5b4856303020274081824f045e070a007c61703cd001e00280070ffe055c00789531005003e00280010006202401b800d0fda001c3ff81570676182c2d7821306461fc41188d190be631cc20c85d0800f0014007800710050046689826b04f1003e0018005101200dc006800f05ea128400083230fda346430b843903261a541658663082218342d685ee800f000c0028809006e003400782f50202201c00087ed06461fc4109800700221fac0a982b906d624e4495891102fe089c013837900360fdc640401b86d600040018005101200dc00683230fe20b9c08088070dba1fdc317869b0536090401d8d13004613e421f4011800a0404403800310121fb410980070dba1fdc3d6853301a225bc31883f70c1e04dc04584b0801f12840028011001e200a008c0050002000c4048037001a1fb410683230fe21fdc3d681130871003e0028101100e1fb410686391625002e25286b0800300140078011005a0004005800d082a006c3f881b3100626240928cc90fd5006e0168005001e000400887ed0c1a331c3328667082213842b580031b2a1fdc3d686fd001600346bb8be90716008c12a83650b1a11f423f8a7d084500460078005002207243ff4011801e00143f68001005a1b7426e801b0022123c26e830303821fc200dc005001e0004099880307ee183c00d801f02ca1faa00dc3f7000218e40dc401193d6200a007c02d0002002c0068011001e262401782ab0046299c000802d0022003c20a800b001a009401789890556008c40586090d8213b45b18cc90c6218dc3d888150ad610440ca801a805f002c0068001005a003c008898905ea019c1ea402580160034000802d001e00444c48255024a096c0118be9005d003e20a800f004a002c00681b311521f6c01680010022183466386650cce10442b586c109da2a4c296801a804b002c00681b31079003e007800513d6004a00dc23b01e90046005800d0022009200ac9b7081610d412083a118b60c5a008c62113d6006c005800d00221f6c4108255004600545bc886c802b033c04a401189d6000400586070c2e05fc018883d0fb622a402d8015019e2a1c08d811701fe093c02a8181045e0fbc0e1834d0021005630b8031107a016c454860709d60004016800b001a0bd400a801f031e208406780230a660bf408d8d65092206940ff841b07b6187c1b589c4806305fc30384eb00020fdc5bd80cf0792007c0c6880a805b002c006802d0392029c00189eb11ce00143108808805b000c00580051012000420a825d108500960e480a6803f002c00682f504b609d200dc10300010056005800d05ea063c40d40018da6002c006800102ae029c00a800500361884080401b82ae029c0028621100d00564f586d30002002c006841511ca006c410883d000a200c02d84d902ae029c00980cb091e089404784ac800300044f5883d000200544f5800b001a0014401801b18ce208200dc3610316097c3898d150839005600089eb11c9003e4f5883c8003003c00080150036007c005800d014e15ac27187b51062105436085af000a103c2088029105608940118195004a00b42a0815b0c321bb412c84211a1a03d2016c4e3082215ac0ca86e50f6a20c436085af054e10842688145092e12544bd8321066e0e1c686866505e2108a012c00b001a001411284150b5e10dc2a982ad004a1adc35a839b07e225ec5ab84c88053138c13f401f8002210200dc00110820004005800d00360c640b383510dde00940ad401b882a08546884015800200143f64001801e002c0068005002a201c0af841502ce083c00081d4802b003c005800d16f6029c20a8015003e319c00d401f8016003412a812504b6008c3bb802e8037002c00682f5082a001441283590632059c1048263023e148a00ac5af16f6183c02d84ed0b920dd40158c670f6215ac2088421084a0fec208814d16c61344319837e801f0014001880911da1b4c0bc884309b2209c02d88ce8017000c01b8843000600dc0028809001e13b41dc89eb04c222d43f3805b0c1e002c109893513ea1a244928bc90c620b1c0c18afb0845003e00182848017000c01b8005056e0ee44f582611012016c47683d709da000c01b8179104e00144678808800b000c00580af0009002e6d38004800f18dc1fe8531192a174a002c00505fe000c005800f064e006c00f8023000e00b40148da511da0e0c0b58015082900a6193800300520bd41ee83d503a60dac018816b0066209a003c01f0046006c007800b000a000c003802d91ce00c44724007803e008c00d800f00160014001802d0052096c0188827000e00ce1fb84e702c900c61c1806502d500b6420830307c100a631c86e317e6001a00fc01b001e0c9c005800304aa00a400f80a7005a239c4768031104d00b60168dda8063))) (q (q (ReplayFast.packedGroup 5 0x287400b401d800e000c0028809003a0464403401d800a057c0b440178772232c407835306c2005c011401b87720b9c1b98a89119500560038d35014d002e0008323000a000c42187ed1056002c00a88410c9a1cf41438022802b001c00287ed07be001c00080031086002c00287ed09da0c8c41583eb01ee2fa401183870822003e1f1831280170004191882b000a1fb40018843000e20f400580a7002a2104664898902da2fa440582f5001d0056000800b014e001419183eb0fda001c276882b0006210c014841102fe114409386fd0772202c6b6802b054d002e000883d000a1fb400384ed064620ac173814d019e00544208a1b133a294c28c880b0d4e1aac1538361150e1c64317800a802b00143f68c9d000d003e1b5802304b600241ec4007800e185c0f3801b000a00040078323000e185c012802d004e0bd40c986950d36000c05382cb0b5a16f44a981af05aa00f4011848f14e5004e1c18022800f001c0078013014e0524003800f0026029c5bd80070002003c19180130062029a009c001001e0c8c002802f002a103c009883c802b00040078323005e055c0a680070006007c421883d10561ed42d784e508221abc07b801d046a13542468495092e005417c823d0332056c405861901922444390844b0ba20e2c0d6821915e5005600a84c2803f0014000800f064600bc00d80f1004e053400380130b5e084c00f851903320d6406483030f7a21841b389fb12f6139420886190c6e08bc1158289087a008200fc01b042600bc2d7800702ae00040078323029a00140018cb5091a007c1ac80c9060621844bd84e5082208bc1158289004313545d48432803f054c1a182b90342069a007c01b000e0014001800d006e0adc007884311ce055c017860b0b5e016c1eb84e508223214212882707e2066426584c301c20364246802114e6085a00dc0050006006c00f8033001a098401b83d7056d00ce01980010646007c00380050006009c01a803910560cd407b80a702ea027c0504039800a00041918033003e009c00d80010646001c002860d00b6004c2728411197a2dec21280a707e2055c0ba831b09862a5435a8396806b21cc65e88428067006c0038003005e029c43b83eb005e029c00080070036033c0bf8323003e137c2478beb0a3200cc04f8023014a16b416982270406294c43640338c42239200fc01f000e000400d802f0006001415b800d014e0c8c43b8989107a00c659e886c805f055c19d401f8036001c0008003003e0c8c0068261006e01cc421401f8036001c0028003005e181c018801f14b6004a00fc843105620c43da84e50822007a018ca870062) (ReplayFast.packedGroup 4 0xa2c3c0401d802e005425083b90056006e00280010646003c005800706de201a009c15907721fc443988cb10da33ec1b0898906e9003e0008323002e056400a83b9000e000c30b812b001e21cc4658871079e0d4c36e802317f6342447e400f802a000400283eb002e185c19181590036002c0a68003003a20243d687f7001e08c418480130225007600083eb0c2e0c8c001801d01ee00d411182d3044e269a009c20d0326007a007c223001e004c1d3401d81ee005400083eb00160c8c0038be9004634fc0074017802a002c0008323000e0014001801707d60074407882706b20c4c1f18346803b0004002800b0646001c0128017000e107c00a800507d6002c0038003101200841ca801c804315ac0824017802e001400083230016001c010802598ce1fc2010c0050016001c01088030192138c597402187d60054250800b029a001c00280030426107c40487ad0fee00742b584310046044c372838302fe1cac495866303b100764048cc9100d005e00a800500020c8c005800700061fac407882710420d641f5817f0676016c3078c73044e0b6c3318017104a052c011838308d1005e2b5814d1a0d00560008323000e00140538015002e00740f287ea803f0d4c102820d05520bd401d813d07b100760538007003a00040678323002a)) (q (ReplayFast.packedGroup 3 0x3401b88ed101222d43f384e30016210c34482c7059e249402d8183072232dc0fc400b85fe0ca2004c0070002001400183b9064605340058015002e003c00980090fce22d440488e709c603dc307805b18e609441168b35178e36041c64009802e005400e80090aae0a9a004c01b002e007412d82f500060014000800706460054007801302b2007c3fb80f30046113c0438009038e06fc1a587d106f601dc03c8010803f005c00e825b00060014000800706460054007801302da2fa41b58023001200f200ec003000a00040038323002a005c00780130016053400e86dd1312200c4548a9301ee15ac296851d1a7e) (q (ReplayFast.packedGroup 2 0xf141b582a100221e8c5e483290016008c17486e317120fa43b28afb073a23f430f861d06661ac405881408017000c004800b04c20104002800d056e00dc1798297042209246b1800f050608746a8826f01c61322008c0090031002e0038009001a000c01b8179000a002c000400f852e09246b183628017) (ReplayFast.packedGroup 1 0x18009001a00dc42180030012003401b8001104e001c0028c67101100060018009001a00dc0bc88ed029a001c0ac8005101206ec3f38001124a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1724140 : (runProg 6 (evenMask 217) (s1724140,get4 s1724140 0) p1724140).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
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
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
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
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h26 h28 h30 h36 h43 h56 h58 h64 h84 h90 h107 h120 h122 h123 h124 h128 h154
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u154 := posOk (f:=f) (i:=154) ((endpointIff z 25 (by decide)).mpr h154)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u154 Z3563 154)
  have u207 := (R u154 Z3564 154)
  have u209 := (R u154 Z3566 154)
  have u212 := (R u154 Z3568 154)
  have u215 := (R u154 Z3570 154)
  have u216 := (R u215 Z3620 215)
  have u164 := (R Z3660 u216 216)
  have u170 := (R Z3715 u216 216)
  have u171 := (R Z3724 u216 216)
  have u176 := (R Z3764 u216 216)
  have u178 := (R Z3783 u216 216)
  have u179 := (R Z3792 u216 216)
  have u181 := (R Z3809 u216 216)
  have u211 := (R u212 Z3830 212)
  have u185 := (R Z3841 u216 216)
  have u210 := (R u209 Z3861 209)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3334 u211 211)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3454 u210 210)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3509 u208 208)
  have u150 := (R Z3530 u210 210)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have good : Claims4 f s1724140 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3953,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u65 Z856 65),Z1755,(R Z2644 u123 123)⟩,⟨⟨(R u71 Z319 71),Z4058,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R Z1102 u30 30) u150 150),(R Z2035 u56 56),(R u120 Z2886 120)⟩,⟨Z520,Z1358,(R u37 Z2290 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u7 Z710 7),Z1565,(R Z2430 u107 107),Z3663⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3974,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z912 u84 84) u90 90),(R (R u36 Z1839 36) u164 164),(R u37 Z2716 37)⟩,⟨⟨(R u71 Z362 71),Z4085,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1137 7),Z2117,(R u57 Z2921 57)⟩,⟨Z582,Z1426,Z2335,(R (R Z3232 u64 64) u191 191)⟩,⟨(R u71 Z751 71),Z1588,Z2479,Z3820⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3997 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z964 u84 84),(R u101 Z1901 101),(R u120 Z2780 120)⟩,⟨⟨(R u26 Z443 26),Z4120,(R u26 Z443 26),(R u26 Z443 26)⟩,Z1182,Z2158,(R u57 Z3010 57)⟩,⟨(R Z621 u5 5),Z1487,Z2361,Z3319⟩,⟨Z780,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u121 Z2525 121),Z3907⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4036,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,(R Z1049 u5 5),(R u101 Z1938 101),Z2804⟩,⟨⟨Z484,Z4152,Z484,Z484⟩,(R u120 Z1228 120),(R u43 (R u36 Z2228 36) 43),(R u57 Z3111 57)⟩,⟨(R (R Z678 u30 30) u142 142),Z1542,Z2380,Z3424⟩,⟨Z803,(R u37 (R u1 Z1666 1) 37),(R Z2591 u122 122),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3959,(R u65 Z19 65),(R u65 Z19 65)⟩,Z868,(R Z1760 u100 100),(R u36 Z2650 36)⟩,⟨⟨(R u71 Z327 71),Z4064,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1109,(R u120 Z2057 120),(R u120 Z2892 120)⟩,⟨(R Z541 u107 107),(R (R Z1365 u28 28) u155 155),(R u101 Z2310 101),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u7 Z722 7),Z1571,Z2439,Z3670⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3980 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,Z919,(R (R u36 Z1844 36) u164 164),(R u101 Z2736 101)⟩,⟨⟨(R u71 Z369 71),Z4091,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1146 7),Z2135,(R u57 Z2925 57)⟩,⟨Z588,(R (R Z1441 u84 84) u90 90),Z2341,(R (R Z3236 u64 64) u191 191)⟩,⟨Z765,Z1592,(R Z2486 u128 128),Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4002,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z980,(R u37 Z1908 37),Z2786⟩,⟨⟨(R u26 Z452 26),Z4128,(R u26 Z452 26),(R u26 Z452 26)⟩,Z1193,(R Z2168 u122 122),(R u57 Z3014 57)⟩,⟨Z629,Z1496,Z2367,Z3325⟩,⟨Z788,Z1634,Z2541,Z3912⟩⟩,⟨⟨⟨Z261,Z4041,Z261,Z261⟩,Z1056,Z1957,(R Z2829 u56 56)⟩,⟨⟨(R Z491 u90 90),Z4160,(R Z491 u90 90),(R Z491 u90 90)⟩,(R u57 (R u26 Z1242 26) 57),Z2236,(R u57 Z3124 57)⟩,⟨Z682,(R Z1552 u90 90),Z2385,Z3449⟩,⟨Z809,(R u101 (R u65 Z1692 65) 101),Z2604,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3964,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u26 Z878 26),(R u43 (R u36 Z1773 36) 43),(R u120 Z2674 120)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4069,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1123,(R u57 Z2070 57),(R u120 Z2904 120)⟩,⟨Z551,Z1372,(R u101 Z2317 101),(R (R Z3205 u122 122) u128 128)⟩,⟨(R u71 Z736 71),Z1579,(R (R Z2460 u64 64) u176 176),Z3746⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3985 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,Z926,(R u101 Z1889 101),Z2758⟩,⟨⟨(R u1 Z405 1),Z4099,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u71 Z1163 71),(R (R Z2142 u58 58) u170 170),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z595,(R (R Z1470 u30 30) u157 157),Z2346,Z3253⟩,⟨Z771,Z1598,(R u57 Z2493 57),Z3897⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4008,(R u36 Z156 36),(R u36 Z156 36)⟩,(R (R Z995 u28 28) u148 148),(R u37 Z1913 37),(R u120 Z2792 120)⟩,⟨⟨(R u26 Z459 26),Z4133,(R u26 Z459 26),(R u26 Z459 26)⟩,(R Z1205 u56 56),(R (R u43 Z2191 43) u171 171),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩,⟨Z637,Z1528,Z2371,Z3372⟩,⟨Z795,Z1644,(R (R Z2565 u58 58) u178 178),Z3920⟩⟩,⟨⟨⟨Z287,Z4048,Z287,Z287⟩,Z1067,(R u37 (R u7 Z1974 7) 37),(R u120 Z2836 120)⟩,⟨(R u43 Z497 43),(R u57 Z1253 57),Z2262,(R u121 Z3138 121)⟩,⟨Z699,Z1556,(R u43 Z2394 43),Z3505⟩,⟨(R Z833 u145 145),Z1712,(R Z2616 u179 179),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3969,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u26 Z884 26),(R u36 Z1822 36),Z2700⟩,⟨⟨(R u7 Z341 7),Z4074,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1127,(R u121 Z2096 121),(R (R u120 Z2910 120) u128 128)⟩,⟨(R (R Z571 u28 28) u140 140),(R Z1390 u123 123),Z2329,(R (R Z3210 u122 122) u128 128)⟩,⟨(R u71 Z745 71),Z1583,Z2466,Z3756⟩⟩,⟨⟨⟨Z87,(R Z3990 u84 84),Z87,Z87⟩,Z943,(R u101 Z1895 101),Z2771⟩,⟨⟨(R u65 Z424 65),Z4114,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1171 71),Z2147,(R u121 Z2942 121)⟩,⟨Z599,Z1477,Z2353,(R (R Z3260 u123 123) u128 128)⟩,⟨Z776,Z1606,Z2511,Z3901⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4015,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1028,(R u101 Z1934 101),Z2796⟩,⟨⟨Z473,Z4139,Z473,Z473⟩,(R u120 Z1217 120),Z2223,(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩,⟨Z652,Z1535,Z2375,Z3385⟩,⟨Z799,(R Z1656 u128 128),Z2577,Z3926⟩⟩,⟨⟨⟨Z291,Z4052,Z291,Z291⟩,Z1076,(R u101 (R u71 Z2000 71) 101),Z2843⟩,⟨(R u43 Z506 43),(R u121 Z1279 121),Z2276,(R u121 Z3149 121)⟩,⟨Z703,Z1560,Z2411,Z3608⟩,⟨(R u65 Z847 65),(R u36 Z1727 36),Z2627,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3954,(R u1 Z7 1),(R u1 Z7 1)⟩,Z859,Z1756,(R Z2645 u123 123)⟩,⟨⟨(R u71 Z320 71),Z4059,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1103,(R u120 Z2051 120),(R u120 Z2888 120)⟩,⟨Z522,(R (R Z1362 u28 28) u155 155),(R u37 Z2294 37),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u7 Z713 7),Z1566,(R Z2433 u107 107),Z3665⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3975,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z914 u84 84) u90 90),(R (R u36 Z1840 36) u164 164),(R u37 Z2719 37)⟩,⟨⟨(R u71 Z364 71),Z4086,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u7 Z1139 7),Z2119,(R u57 Z2922 57)⟩,⟨Z584,(R u124 Z1427 124),Z2336,(R (R Z3233 u64 64) u191 191)⟩,⟨Z754,Z1589,(R Z2482 u128 128),Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3998 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z966 u84 84),(R u101 (R Z1904 u69 69) 101),(R u120 Z2781 120)⟩,⟨⟨(R u26 Z446 26),Z4121,(R u26 Z446 26),(R u26 Z446 26)⟩,Z1183,(R Z2164 u122 122),(R u57 (R u43 Z3011 43) 57)⟩,⟨(R Z625 u5 5),Z1493,Z2362,Z3321⟩,⟨Z782,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u121 Z2529 121),Z3908⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z4037,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,Z1051,(R u101 Z1939 101),Z2806⟩,⟨⟨(R Z487 u90 90),Z4153,(R Z487 u90 90),(R Z487 u90 90)⟩,(R Z1229 u84 84),(R u43 Z2230 43),(R u57 Z3112 57)⟩,⟨Z679,Z1546,Z2381,Z3425⟩,⟨Z804,(R u37 (R u1 Z1672 1) 37),(R Z2592 u122 122),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3960 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u26 Z873 26),(R Z1761 u100 100),Z2651⟩,⟨⟨(R u71 Z328 71),Z4065,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1113,(R Z2059 u100 100),(R u120 Z2895 120)⟩,⟨(R Z545 u107 107),(R (R Z1366 u28 28) u155 155),(R u101 Z2311 101),Z3193⟩,⟨(R u7 Z723 7),Z1572,Z2450,Z3689⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3982 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,Z921,(R u37 Z1874 37),(R u101 Z2742 101)⟩,⟨⟨(R u71 Z370 71),Z4092,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1148 7),(R (R Z2138 u58 58) u170 170),(R u57 Z2926 57)⟩,⟨Z591,Z1447,Z2342,(R Z3237 u191 191)⟩,⟨Z768,Z1594,(R Z2487 u128 128),Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4003,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z991 u28 28) u148 148),(R u37 Z1910 37),Z2788⟩,⟨⟨Z453,Z4129,Z453,Z453⟩,Z1194,(R Z2169 u122 122),(R u57 (R u43 Z3015 43) 57)⟩,⟨Z631,Z1497,Z2368,Z3327⟩,⟨Z790,Z1635,Z2547,Z3913⟩⟩,⟨⟨⟨Z264,Z4043,Z264,Z264⟩,Z1058,(R u37 (R u7 Z1962 7) 37),(R Z2830 u56 56)⟩,⟨⟨(R Z492 u90 90),Z4161,(R Z492 u90 90),(R Z492 u90 90)⟩,(R u57 (R u26 Z1244 26) 57),(R u36 Z2238 36),(R u121 Z3132 121)⟩,⟨Z683,Z1553,(R u43 Z2388 43),Z3469⟩,⟨Z811,(R u101 (R u65 Z1698 65) 101),Z2607,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3965,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u26 Z879 26),(R (R Z1813 u100 100) u107 107),(R u124 Z2675 124)⟩,⟨⟨Z334,Z4070,Z334,Z334⟩,Z1124,(R u57 Z2074 57),(R (R u120 Z2906 120) u128 128)⟩,⟨(R (R Z567 u28 28) u140 140),Z1373,(R u101 Z2320 101),(R (R Z3206 u122 122) u128 128)⟩,⟨(R u71 Z739 71),Z1580,(R (R Z2461 u64 64) u176 176),Z3749⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3986 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,Z932,(R u101 Z1890 101),Z2760⟩,⟨⟨(R u65 Z415 65),Z4100,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1165 71),(R (R Z2143 u58 58) u170 170),(R u121 Z2939 121)⟩,⟨Z596,(R (R Z1472 u30 30) u157 157),Z2348,Z3257⟩,⟨Z772,Z1600,(R u57 Z2497 57),Z3898⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4010,(R u36 Z157 36),(R u36 Z157 36)⟩,(R (R Z996 u28 28) u148 148),(R u37 Z1915 37),(R u120 Z2793 120)⟩,⟨⟨(R u26 Z460 26),Z4134,(R u26 Z460 26),(R u26 Z460 26)⟩,(R Z1206 u56 56),(R (R u43 Z2193 43) u171 171),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩,⟨Z644,Z1529,Z2372,Z3380⟩,⟨Z796,Z1649,(R (R Z2566 u58 58) u178 178),Z3921⟩⟩,⟨⟨⟨Z288,Z4049,Z288,Z288⟩,(R Z1070 u69 69),(R u101 (R u71 Z1988 71) 101),(R u120 Z2837 120)⟩,⟨Z499,(R u121 Z1274 121),(R u124 Z2265 124),(R u121 Z3142 121)⟩,⟨Z700,Z1557,(R u43 Z2395 43),Z3519⟩,⟨(R u65 Z840 65),(R u36 Z1723 36),(R Z2618 u179 179),Z3944⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3970,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z897,(R u36 Z1825 36),(R u37 Z2703 37)⟩,⟨⟨(R u7 Z342 7),Z4077,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1128,(R u121 Z2100 121),(R (R u120 Z2911 120) u128 128)⟩,⟨(R (R Z572 u28 28) u140 140),(R Z1391 u123 123),Z2330,Z3211⟩,⟨(R u71 Z746 71),Z1584,Z2468,Z3757⟩⟩,⟨⟨⟨Z88,(R Z3992 u84 84),Z88,Z88⟩,Z956,(R u101 Z1896 101),Z2772⟩,⟨⟨(R u65 Z431 65),Z4115,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u71 Z1172 71),Z2148,(R u121 Z2943 121)⟩,⟨Z605,Z1478,Z2356,(R (R Z3262 u123 123) u128 128)⟩,⟨Z777,Z1614,(R u121 Z2516 121),Z3902⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4016,(R u36 Z161 36),(R u36 Z161 36)⟩,Z1032,(R u101 Z1935 101),Z2797⟩,⟨⟨Z477,Z4147,Z477,Z477⟩,Z1222,(R u43 Z2224 43),Z3105⟩,⟨Z667,Z1536,Z2376,Z3386⟩,⟨Z800,(R Z1657 u128 128),Z2583,Z3927⟩⟩,⟨⟨⟨Z293,Z4054,Z293,Z293⟩,Z1080,Z2011,Z2847⟩,⟨(R u43 Z509 43),(R u121 Z1280 121),(R u37 Z2278 37),(R u121 Z3150 121)⟩,⟨Z704,Z1562,Z2412,Z3610⟩,⟨(R u65 Z849 65),(R u36 Z1728 36),Z2633,Z3949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3955,(R u1 Z17 1),(R u1 Z17 1)⟩,Z864,Z1757,(R Z2646 u123 123)⟩,⟨⟨(R u71 Z321 71),Z4060,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1104,Z2052,(R u120 Z2889 120)⟩,⟨Z525,(R (R Z1363 u28 28) u155 155),(R u101 Z2304 101),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u7 Z716 7),Z1568,(R Z2434 u107 107),Z3666⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3978,(R Z61 u130 130),(R Z61 u130 130)⟩,(R (R Z916 u84 84) u90 90),(R (R u36 Z1842 36) u164 164),(R Z2722 u181 181)⟩,⟨⟨(R u71 Z366 71),Z4089,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1141 7),Z2122,(R u57 Z2923 57)⟩,⟨Z585,(R u124 Z1430 124),Z2339,(R (R Z3234 u64 64) u191 191)⟩,⟨Z758,Z1590,(R Z2484 u128 128),Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4000,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z976,Z1905,(R u120 Z2783 120)⟩,⟨⟨(R u26 Z450 26),Z4122,(R u26 Z450 26),(R u26 Z450 26)⟩,Z1184,(R Z2166 u122 122),(R u57 Z3012 57)⟩,⟨Z626,Z1494,Z2365,Z3322⟩,⟨Z785,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u121 Z2532 121),Z3909⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z4039,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,Z1053,(R u101 Z1940 101),Z2817⟩,⟨⟨(R Z489 u90 90),Z4156,(R Z489 u90 90),(R Z489 u90 90)⟩,Z1235,(R u43 (R u36 Z2232 36) 43),(R u57 Z3118 57)⟩,⟨Z680,(R Z1547 u90 90),Z2382,Z3443⟩,⟨Z805,(R u37 (R u1 Z1677 1) 37),(R Z2593 u122 122),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3961,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u26 Z875 26),(R Z1762 u100 100),(R u36 Z2657 36)⟩,⟨⟨(R u71 Z330 71),Z4066,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1114,Z2064,(R u120 Z2897 120)⟩,⟨Z546,Z1368,(R u101 Z2313 101),Z3194⟩,⟨(R u7 Z725 7),Z1577,(R (R Z2456 u64 64) u176 176),Z3743⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3983 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,Z922,(R u37 Z1883 37),Z2748⟩,⟨⟨Z386,Z4093,Z386,Z386⟩,(R u7 Z1149 7),(R (R Z2140 u58 58) u170 170),(R u57 Z2927 57)⟩,⟨Z593,Z1462,Z2343,Z3251⟩,⟨Z769,Z1595,Z2488,Z3895⟩⟩,⟨⟨⟨Z141,Z4004,Z141,Z141⟩,(R (R Z992 u28 28) u148 148),(R u37 Z1911 37),(R u120 Z2790 120)⟩,⟨⟨(R u26 Z454 26),Z4130,(R u26 Z454 26),(R u26 Z454 26)⟩,Z1196,(R u43 Z2183 43),(R u124 Z3098 124)⟩,⟨Z632,Z1498,Z2369,Z3328⟩,⟨Z791,Z1637,(R (R Z2562 u58 58) u178 178),Z3914⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4044,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1060,(R u37 (R u7 Z1971 7) 37),(R u120 Z2833 120)⟩,⟨⟨Z493,Z4167,Z493,Z493⟩,(R u57 (R u26 Z1245 26) 57),(R u36 Z2241 36),(R u121 Z3136 121)⟩,⟨Z690,Z1554,(R u43 Z2389 43),Z3500⟩,⟨(R u1 Z823 1),(R u101 (R u65 Z1703 65) 101),Z2614,(R Z3940 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3966,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u26 Z882 26),(R Z1814 u100 100),(R u124 (R u120 Z2678 120) 124)⟩,⟨⟨(R u7 Z339 7),Z4072,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1125,(R u57 (R u43 Z2076 43) 57),(R (R u120 Z2907 120) u128 128)⟩,⟨(R (R Z569 u28 28) u140 140),Z1375,(R u101 Z2322 101),(R (R Z3207 u122 122) u128 128)⟩,⟨(R u71 Z740 71),Z1581,Z2462,Z3752⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3988 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,Z935,(R u101 Z1891 101),Z2762⟩,⟨⟨(R u65 Z418 65),Z4101,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1167 71),Z2144,(R u121 Z2940 121)⟩,⟨Z597,(R Z1473 u157 157),Z2349,(R (R Z3258 u123 123) u128 128)⟩,⟨Z774,Z1604,(R u57 Z2499 57),(R Z3899 u84 84)⟩⟩,⟨⟨⟨Z158,Z4011,Z158,Z158⟩,Z1023,(R u101 Z1932 101),(R u120 Z2794 120)⟩,⟨⟨Z467,Z4135,Z467,Z467⟩,Z1210,(R (R u43 Z2194 43) u171 171),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨(R Z647 u69 69),Z1530,Z2373,Z3382⟩,⟨Z797,(R Z1654 u128 128),(R (R Z2567 u58 58) u178 178),Z3922⟩⟩,⟨⟨⟨Z289,Z4050,Z289,Z289⟩,(R Z1072 u69 69),(R u101 (R u71 Z1997 71) 101),(R u120 Z2839 120)⟩,⟨(R u43 Z500 43),(R u121 Z1276 121),(R u124 Z2268 124),(R u121 Z3143 121)⟩,⟨Z701,Z1558,(R u43 Z2401 43),Z3521⟩,⟨(R u65 Z843 65),(R u36 Z1724 36),(R Z2619 u179 179),Z3945⟩⟩⟩,⟨⟨⟨⟨Z35,Z3971,Z35,Z35⟩,Z909,(R u36 Z1831 36),(R u37 Z2706 37)⟩,⟨⟨(R u7 Z343 7),Z4078,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1132 7),(R u121 Z2109 121),(R u57 Z2919 57)⟩,⟨Z578,(R Z1392 u123 123),Z2332,Z3226⟩,⟨(R u71 Z748 71),Z1585,Z2470,Z3774⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3993 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z958,(R u101 Z1898 101),Z2773⟩,⟨⟨Z436,Z4118,Z436,Z436⟩,(R u71 Z1174 71),Z2154,(R u121 Z2944 121)⟩,⟨Z606,Z1482,Z2358,(R Z3263 u123 123)⟩,⟨Z778,(R (R (R Z1627 u28 28) u30 30) u160 160),(R u121 Z2519 121),Z3905⟩⟩,⟨⟨⟨Z162,Z4034,Z162,Z162⟩,Z1041,(R u101 Z1936 101),Z2798⟩,⟨⟨Z479,Z4148,Z479,Z479⟩,(R u120 Z1223 120),(R u43 (R u36 Z2225 36) 43),(R u57 Z3106 57)⟩,⟨(R (R Z675 u30 30) u142 142),Z1540,Z2377,Z3388⟩,⟨Z801,(R Z1658 u128 128),(R Z2588 u122 122),Z3928⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4055,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R Z1097 u30 30) u150 150),(R u36 Z2022 36),Z2850⟩,⟨(R u43 Z512 43),(R Z1282 u90 90),(R u37 Z2281 37),Z3158⟩,⟨Z705,Z1563,Z2418,Z3613⟩,⟨(R u65 Z853 65),Z1729,(R Z2641 u123 123),Z3950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3958,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u26 Z866 26),Z1758,Z2647⟩,⟨⟨(R u71 Z322 71),Z4063,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1107,(R u120 Z2053 120),(R u120 Z2891 120)⟩,⟨Z531,(R (R Z1364 u28 28) u155 155),(R u101 Z2307 101),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R u7 Z719 7),Z1569,Z2435,Z3668⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3979,(R u65 Z63 65),(R u65 Z63 65)⟩,Z917,(R (R u36 Z1843 36) u164 164),(R u101 Z2729 101)⟩,⟨⟨(R u71 Z368 71),Z4090,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1143 7),Z2126,(R u57 Z2924 57)⟩,⟨Z586,(R u124 Z1439 124),Z2340,(R (R Z3235 u64 64) u191 191)⟩,⟨Z764,Z1591,(R Z2485 u128 128),Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4001,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z977,(R u37 Z1907 37),Z2784⟩,⟨⟨Z451,Z4123,Z451,Z451⟩,Z1187,(R Z2167 u122 122),(R u57 (R u43 Z3013 43) 57)⟩,⟨Z628,Z1495,Z2366,Z3324⟩,⟨Z787,Z1633,Z2537,Z3910⟩⟩,⟨⟨⟨Z247,Z4040,Z247,Z247⟩,Z1054,(R u101 Z1941 101),Z2824⟩,⟨⟨(R Z490 u90 90),Z4157,(R Z490 u90 90),(R Z490 u90 90)⟩,(R u57 (R u26 Z1239 26) 57),(R u36 Z2234 36),(R u57 Z3123 57)⟩,⟨Z681,(R Z1549 u90 90),(R u43 Z2383 43),Z3446⟩,⟨Z806,(R u37 (R u1 Z1678 1) 37),Z2594,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3963,(R u65 Z23 65),(R u65 Z23 65)⟩,Z877,Z1765,(R u36 Z2663 36)⟩,⟨⟨(R u71 Z332 71),Z4068,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1121,(R u57 (R u43 Z2067 43) 57),(R u120 Z2898 120)⟩,⟨Z547,Z1369,(R u101 Z2316 101),Z3204⟩,⟨(R u71 Z733 71),Z1578,(R (R Z2458 u64 64) u176 176),Z3745⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3984 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,Z924,(R u37 (R Z1888 u5 5) 37),Z2753⟩,⟨⟨(R u1 Z398 1),Z4094,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1161 71),(R (R Z2141 u58 58) u170 170),(R u57 Z2928 57)⟩,⟨Z594,(R (R Z1469 u30 30) u157 157),Z2345,Z3252⟩,⟨Z770,Z1597,(R u57 Z2490 57),Z3896⟩⟩,⟨⟨⟨Z155,Z4007,Z155,Z155⟩,(R (R Z994 u28 28) u148 148),(R u37 Z1912 37),(R u120 Z2791 120)⟩,⟨⟨(R u26 Z456 26),Z4131,(R u26 Z456 26),(R u26 Z456 26)⟩,Z1199,(R u43 Z2185 43),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨Z635,Z1499,Z2370,Z3357⟩,⟨Z794,Z1643,(R (R Z2563 u58 58) u178 178),Z3919⟩⟩,⟨⟨⟨Z285,Z4045,Z285,Z285⟩,Z1064,(R u37 (R u7 Z1973 7) 37),(R u120 Z2834 120)⟩,⟨Z496,(R u57 Z1248 57),(R u124 Z2261 124),(R u121 Z3137 121)⟩,⟨Z697,Z1555,Z2392,Z3501⟩,⟨(R u1 Z830 1),(R u101 (R u65 Z1704 65) 101),(R Z2615 u179 179),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3967,(R u65 Z32 65),(R u65 Z32 65)⟩,Z883,(R u36 Z1819 36),(R u124 (R u120 Z2684 120) 124)⟩,⟨⟨(R u7 Z340 7),Z4073,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1126,(R u57 (R u43 Z2080 43) 57),(R (R u120 Z2909 120) u128 128)⟩,⟨(R (R Z570 u28 28) u140 140),(R Z1389 u123 123),Z2325,(R Z3209 u122 122)⟩,⟨(R u71 Z742 71),Z1582,Z2463,Z3753⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3989 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,Z938,(R u101 Z1892 101),Z2770⟩,⟨⟨(R u65 Z422 65),Z4102,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u71 Z1169 71),Z2145,(R u121 Z2941 121)⟩,⟨Z598,Z1475,Z2351,(R (R Z3259 u123 123) u128 128)⟩,⟨Z775,Z1605,(R u57 Z2503 57),(R Z3900 u84 84)⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4012,(R u36 Z159 36),(R u36 Z159 36)⟩,Z1025,(R u101 Z1933 101),(R u120 Z2795 120)⟩,⟨⟨Z470,Z4138,Z470,Z470⟩,(R u120 Z1212 120),(R (R u43 Z2195 43) u171 171),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩,⟨(R Z651 u69 69),Z1534,Z2374,Z3384⟩,⟨Z798,(R Z1655 u128 128),Z2570,Z3925⟩⟩,⟨⟨⟨Z290,Z4051,Z290,Z290⟩,(R Z1075 u69 69),(R u101 (R u71 Z1999 71) 101),(R u120 Z2841 120)⟩,⟨(R u43 Z503 43),(R u121 Z1277 121),(R (R Z2271 u100 100) u107 107),(R u121 Z3144 121)⟩,⟨Z702,Z1559,Z2406,Z3550⟩,⟨(R u65 Z845 65),(R u36 Z1726 36),(R Z2620 u179 179),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3973,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z911 u84 84) u90 90),(R u36 Z1834 36),(R u37 Z2710 37)⟩,⟨⟨(R u7 Z344 7),Z4083,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1135 7),(R Z2112 u107 107),(R u57 Z2920 57)⟩,⟨Z579,(R Z1393 u123 123),Z2333,Z3231⟩,⟨(R u71 Z749 71),Z1586,Z2472,Z3816⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3994 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z961,(R u101 Z1899 101),(R Z2776 u56 56)⟩,⟨⟨Z440,Z4119,Z440,Z440⟩,(R u71 Z1175 71),Z2156,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z611,Z1483,Z2359,Z3318⟩,⟨Z779,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u121 Z2523 121),Z3906⟩⟩,⟨⟨⟨Z178,Z4035,Z178,Z178⟩,(R Z1046 u5 5),(R u101 Z1937 101),Z2799⟩,⟨⟨Z481,Z4151,Z481,Z481⟩,(R u120 Z1224 120),(R u43 Z2227 43),(R u57 Z3110 57)⟩,⟨(R (R Z676 u30 30) u142 142),Z1541,Z2378,Z3390⟩,⟨Z802,Z1659,(R Z2589 u122 122),Z3929⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4056,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R Z1098 u30 30) u150 150),(R u36 Z2029 36),Z2858⟩,⟨Z514,Z1341,(R u37 Z2285 37),Z3166⟩,⟨(R u7 Z707 7),Z1564,Z2424,Z3661⟩,⟨(R u65 Z854 65),Z1732,(R Z2642 u123 123),Z3951⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1724140 ok1724140)
