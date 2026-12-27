import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s2297552 : Store4 := (node (node (node (node (node (lf 57349) (lf 1450033) (lf 140202699579551) (lf 3342673)) (node (lf 1302663) (lf 581699) (lf 8781695141208057757862) (lf 10469531676)) (node (lf 981871590655615122) (lf 1053962173398220994) (lf 17248690353) (lf 15033983072)) (node (lf 8265006124671624741008) (lf 9076798002144061571270) (lf 572022031244836926) (lf 8265006124671624741008))) (node (node (lf 1089541) (lf 3691405347) (lf 123709890961617) (lf 10201653272)) (node (lf 1204243) (lf 13758931077) (lf 15638257833) (lf 11274936360)) (node (lf 2214846487) (lf 8707854109071898083468) (lf 549504032302579762) (lf 15034081376)) (node (lf 1876101) (lf 1008925627905540248) (lf 3252619) (lf 1876101))) (node (node (lf 1630343) (lf 12953510041) (lf 7181475939) (lf 1695751)) (node (lf 47832447000599) (lf 44535120437257) (lf 1941613) (lf 15302230116)) (node (lf 18144022470681) (lf 14027432137) (lf 7986798679) (lf 139653412798566)) (node (lf 6715398561535624495238) (lf 6510321755) (lf 3227925) (lf 6715398561535624495238))) (node (node (lf 112710479126669) (lf 69823350956063) (lf 1062977070778040516) (lf 100065759117336)) (node (lf 17593863929864) (lf 8560262142083443753096) (lf 17114718443) (lf 109964048269376)) (node (lf 123705863954589) (lf 14564352197) (lf 17114816747) (lf 123705863954589)) (node (lf 11879686315) (lf 69825498701915) (lf 3350935) (lf 11879686315)))) (node (node (node (lf 286727) (lf 106114751783085) (lf 1843297) (lf 3277151)) (node (lf 927837191354318982) (lf 1630403) (lf 1908841) (lf 13892812828)) (node (lf 2214830101) (lf 7315529805) (lf 1153052362329948336) (lf 17046683715)) (node (lf 1859747) (lf 9076798002144061472918) (lf 1153061709118619870) (lf 1859747))) (node (node (lf 1122437) (lf 34638307680279) (lf 123709890896033) (lf 11275395112)) (node (lf 1812127763) (lf 56630687899719) (lf 15638012073) (lf 125355600674856)) (node (lf 6375596059) (lf 778319) (lf 2056419) (lf 15436734566)) (node (lf 56627600613411) (lf 4501428942933745877018) (lf 3350935) (lf 56627600613411))) (node (node (lf 40134925950981) (lf 105565331456152) (lf 15504023779) (lf 14362402902)) (node (lf 84023517546408279781031942) (lf 468418346611146760) (lf 15906726061) (lf 12214362166)) (node (lf 53330676293663) (lf 14027399313) (lf 17114783959) (lf 53330676293663)) (node (lf 57177356419080) (lf 53332555702301) (lf 3195163) (lf 57177356419080))) (node (node (lf 139271) (lf 11732696719070564040734) (lf 61029808365639) (lf 109961363914776)) (node (lf 14563877001) (lf 876623) (lf 17114718383) (lf 123158187999296)) (node (lf 106113677893785) (lf 14765670596) (lf 2056411) (lf 106113677893785)) (node (lf 1062946280693907596) (lf 69825498701855) (lf 3227975) (lf 1062946280693907596)))) (node (node (node (lf 1204357) (lf 11879686313) (lf 53332622934048) (lf 3260783)) (node (lf 5435957257) (lf 55530505183301) (lf 7047274569) (lf 126454307012636)) (node (lf 121506840682651) (lf 14832771277) (lf 974947) (lf 117661166649416)) (node (lf 1384611) (lf 14564384921) (lf 17249067233) (lf 1384611))) (node (node (lf 1105927) (lf 531458844581576726) (lf 141302345441441) (lf 12214919222)) (node (lf 115459056910483) (lf 127008023060679) (lf 7449960547) (lf 12886310976)) (node (lf 3468267126628559306774) (lf 1827023) (lf 2023543) (lf 125358687682646)) (node (lf 56628540137507) (lf 14832853147) (lf 3326217) (lf 56628540137507))) (node (node (lf 40134926082057) (lf 2048154) (lf 8634112179769926238370) (lf 15301927012)) (node (lf 118209782145171) (lf 119311039013063) (lf 1067481769849749676) (lf 13893025846)) (node (lf 53328528777233) (lf 5839151123) (lf 16577650871) (lf 53328528777233)) (node (lf 1908905) (lf 14832853149) (lf 3211569) (lf 1908905))) (node (node (lf 385031) (lf 35738356162593) (lf 4353927054535982596134) (lf 123155503644696)) (node (lf 10671595675) (lf 1679555) (lf 16040960233) (lf 13422362691)) (node (lf 123708011454621) (lf 47834326425623) (lf 2089087) (lf 123708011454621)) (node (lf 7449485359) (lf 123710025195735) (lf 3162443) (lf 7449485359)))) (node (node (node (lf 1335443) (lf 12953460905) (lf 123710025212113) (lf 3252619)) (node (lf 10805715085) (lf 125907840344261) (lf 7047258153) (lf 105564391079976)) (node (lf 990879889489084556) (lf 15906480325) (lf 1007667) (lf 139651399532616)) (node (lf 1384581) (lf 15101272265) (lf 141304291655872) (lf 1384581))) (node (node (lf 581639) (lf 135252212498582) (lf 9445746397715736690848) (lf 1597447)) (node (lf 1237015) (lf 1646665) (lf 16040943787) (lf 1409103)) (node (lf 10671579287) (lf 53331750395921) (lf 974903) (lf 126458870415456)) (node (lf 127005875314855) (lf 14698569883) (lf 3244303) (lf 127005875314855))) (node (node (lf 110512261177481) (lf 35738356211759) (lf 57181383442500) (lf 17046757502)) (node (lf 18143619768329) (lf 8560262142083443769540) (lf 69826438291503) (lf 126456051843126)) (node (lf 53330676293649) (lf 1728659) (lf 1007723) (lf 53330676293649)) (node (lf 11745452195) (lf 14832738461) (lf 3277117) (lf 11745452195))) (node (node (lf 1187975) (lf 17248559265) (lf 131407277777095) (lf 92369446043676)) (node (lf 14698127515) (lf 1925327) (lf 17248919785) (lf 1695939)) (node (lf 123708011454609) (lf 531472590289027094) (lf 572024230805094494) (lf 123708011454609)) (node (lf 16040468655) (lf 123710025162911) (lf 3342667) (lf 16040468655))))) (node (node (node (node (lf 286725) (lf 35737416622121) (lf 8265145767599913156766) (lf 3227987)) (node (lf 1433735) (lf 680003) (lf 9076843046387410583718) (lf 13087506460)) (node (lf 1286173) (lf 1679437) (lf 1153052362330144976) (lf 15302418532)) (node (lf 441380254091886627) (lf 8191327264458147414166) (lf 140204578824415) (lf 441380254091886627))) (node (node (lf 1409359877) (lf 3691405331) (lf 141302345474265) (lf 10469212167)) (node (lf 1543675923) (lf 15369543813) (lf 128108608430249) (lf 13892911144)) (node (lf 4228128799) (lf 1695823) (lf 2056439) (lf 15301640271)) (node (lf 1026915284316078212) (lf 1794139) (lf 3260675) (lf 1026915284316078212))) (node (node (lf 1122313) (lf 1581225) (lf 6778806307) (lf 1105999)) (node (lf 47832446984211) (lf 468418346611163204) (lf 7315742821) (lf 15436447846)) (node (lf 53328528793629) (lf 15101206733) (lf 7986798647) (lf 53328528793629)) (node (lf 8486285992611741450374) (lf 53332555816989) (lf 3277077) (lf 8486285992611741450374))) (node (node (lf 95118293049477) (lf 69823216672815) (lf 1892455) (lf 105563317338136)) (node (lf 10805780631) (lf 647245) (lf 16040943791) (lf 12885549120)) (node (lf 106113677910169) (lf 120960776290500) (lf 17114816731) (lf 106113677910169)) (node (lf 11611234445) (lf 53332690034719) (lf 3178821) (lf 11611234445)))) (node (node (node (lf 548883) (lf 11879702701) (lf 53332690051153) (lf 3318163)) (node (lf 1187857) (lf 1728707) (lf 7047274597) (lf 117658213859356)) (node (lf 6241361941) (lf 6241755205) (lf 1153052362061512880) (lf 17047249022)) (node (lf 11476983971) (lf 9076798001593970114710) (lf 1153061709118554334) (lf 11476983971))) (node (node (lf 1155205) (lf 34638307581975) (lf 141302345474209) (lf 1409031)) (node (lf 3422740499) (lf 98530627489893313900199942) (lf 1049465172316979368) (lf 126455112319016)) (node (lf 4228112407) (lf 909391) (lf 2056403) (lf 17046683727)) (node (lf 30239724216359) (lf 14967087323) (lf 3178761) (lf 30239724216359))) (node (node (lf 22541666230281) (lf 16845725851) (lf 15772459235) (lf 15033171975)) (node (lf 87421443301523) (lf 114912455614661) (lf 15906676941) (lf 13087719478)) (node (lf 18143888220177) (lf 8265082710607389065360) (lf 17114783927) (lf 18143888220177)) (node (lf 468400752277372936) (lf 6510321693) (lf 3178785) (lf 468400752277372936))) (node (node (lf 253969) (lf 1581121) (lf 56631493189671) (lf 10201194520)) (node (lf 972865490711134344) (lf 745539) (lf 140203773485287) (lf 125357211287616)) (node (lf 123705863938201) (lf 14765719748) (lf 8255283293) (lf 123705863938201)) (node (lf 3288719403) (lf 69825364451415) (lf 3260743) (lf 3288719403)))) (node (node (node (lf 1597573) (lf 106114751766673) (lf 53332622835744) (lf 3285391)) (node (lf 3288604689) (lf 55530236715013) (lf 7047274537) (lf 139648446742556)) (node (lf 87971467575436) (lf 15906513101) (lf 974899) (lf 123158724870216)) (node (lf 1417379) (lf 123709622509769) (lf 17249067201) (lf 1417379))) (node (node (lf 73735) (lf 531454995955236886) (lf 9445746397716005191888) (lf 12885426183)) (node (lf 15944596496403) (lf 7896134315035445444742) (lf 16040960235) (lf 1409091)) (node (lf 10805829787) (lf 1958095) (lf 1040503) (lf 126458199326806)) (node (lf 56628540203047) (lf 14967070931) (lf 3195149) (lf 56628540203047))) (node (node (lf 79790579942186610048679940) (lf 16778608794) (lf 1876069) (lf 15435874311)) (node (lf 6715326495144419672198) (lf 128107668906183) (lf 1957999) (lf 117659958689846)) (node (lf 35736342700049) (lf 12470404365078690807826) (lf 1144050110474928310) (lf 35736342700049)) (node (lf 11745468587) (lf 15101305037) (lf 3244337) (lf 11745468587))) (node (node (lf 647199) (lf 35738289045536) (lf 4353900032388126785574) (lf 125354526933016)) (node (lf 120407194837147) (lf 1794253) (lf 16040960177) (lf 13423370312)) (node (lf 106113677861009) (lf 52232641372183) (lf 69827243663455) (lf 106113677861009)) (node (lf 4228243495) (lf 140202833862875) (lf 3195211) (lf 4228243495)))) (node (node (node (lf 1597587) (lf 11879653521) (lf 123710025212065) (lf 3187075)) (node (lf 10805715081) (lf 15369576645) (lf 7047028777) (lf 11274838056)) (node (lf 120956816408716) (lf 13758931085) (lf 811091) (lf 14362001487)) (node (lf 1876137) (lf 15101272217) (lf 3187075) (lf 1876137))) (node (node (lf 1122439) (lf 1581239) (lf 9445746396616225063072) (lf 1105987)) (node (lf 30238247673875) (lf 44535120453701) (lf 15772442795) (lf 1695916)) (node (lf 14966579355) (lf 53331750363153) (lf 8523800679) (lf 139653010145376)) (node (lf 127005338427555) (lf 16846119067) (lf 3260687) (lf 127005338427555))) (node (node (lf 1207006482650996740) (lf 35738356211743) (lf 59380608049220) (lf 85772107743256)) (node (lf 17593863946260) (lf 7969930299079227113608) (lf 13503516619794991923246) (lf 139650191573046)) (node (lf 87045020344130017658339344) (lf 14698602707) (lf 1007707) (lf 87045020344130017658339344)) (node (lf 15772016811) (lf 1008927827197264028) (lf 3326269) (lf 15772016811))) (node (node (lf 1302673) (lf 140750441808032) (lf 131407143526567) (lf 11544002588)) (node (lf 10671579283) (lf 1794243) (lf 15906709681) (lf 14362001475)) (node (lf 7084274890716363292816) (lf 531476438915268630) (lf 572024230805094462) (lf 7084274890716363292816)) (node (lf 11745452199) (lf 140202833862815) (lf 3178833) (lf 11745452199))))) (node (node (node (node (lf 548869) (lf 35737416572945) (lf 9371954918371161129118) (lf 3277139)) (node (lf 1433759) (lf 811075) (lf 9076870068535266164902) (lf 109961632350236)) (node (lf 2214830107) (lf 5436448837) (lf 1153052362330144944) (lf 15435874371)) (node (lf 1368227) (lf 9076798002144061571222) (lf 9445881521099734106334) (lf 1368227))) (node (node (lf 4630585349) (lf 1499191) (lf 123709890961569) (lf 10470088732)) (node (lf 3422724115) (lf 8412634141899923931268) (lf 15638241481) (lf 117659019165736)) (node (lf 6375612447) (lf 663631) (lf 2023651) (lf 15302516836)) (node (lf 1368103) (lf 6376104027) (lf 3285391) (lf 1368103))) (node (node (lf 22541666164741) (lf 1581209) (lf 7181492323) (lf 1695879)) (node (lf 47832447049751) (lf 468414498119122952) (lf 7315693645) (lf 17047060606)) (node (lf 35736342749209) (lf 14027432081) (lf 7986667575) (lf 35736342749209)) (node (lf 1384489) (lf 6241869853) (lf 3277079) (lf 1384489))) (node (node (lf 112711552966797) (lf 69823216672799) (lf 61029942616135) (lf 10201096216)) (node (lf 14563877015) (lf 630851) (lf 17114718439) (lf 13893107776)) (node (lf 123705863954585) (lf 14765719762) (lf 2089211) (lf 123705863954585)) (node (lf 15906218155) (lf 69825498701911) (lf 3227973) (lf 15906218155)))) (node (node (node (lf 9518817198302440767492) (lf 11879702697) (lf 53332690051105) (lf 3211631)) (node (lf 2214731785) (lf 1859779) (lf 57731273498697) (lf 123155772080156)) (node (lf 3394345040695296950284) (lf 7315628109) (lf 1153051262549885104) (lf 13422420040)) (node (lf 15235080355) (lf 15101272279) (lf 1153061708850118878) (lf 15235080355))) (node (node (lf 13221601413) (lf 279253416822489110) (lf 141302345441489) (lf 1409159)) (node (lf 5570224147) (lf 98531217785703672605851654) (lf 1925227) (lf 139649252048936)) (node (lf 6375596055) (lf 1712335) (lf 1859795) (lf 17047347326)) (node (lf 56628003282983) (lf 14832853203) (lf 3211529) (lf 56628003282983))) (node (node (lf 40133852274697) (lf 1392794) (lf 15772475619) (lf 15033491552)) (node (lf 118207768879251) (lf 119310502125765) (lf 15906676909) (lf 109963377180726)) (node (lf 35736342732825) (lf 1728595) (lf 16577781975) (lf 35736342732825)) (node (lf 57177826205704) (lf 15101305051) (lf 3309863) (lf 57177826205704))) (node (node (lf 385041) (lf 4362592305) (lf 61029808136231) (lf 13892780056)) (node (lf 1270064574955216914) (lf 12175328519692063703106) (lf 140203773452463) (lf 126456722931776)) (node (lf 106113677893777) (lf 1761367) (lf 893021) (lf 106113677893777)) (node (lf 3288719399) (lf 69825364418591) (lf 3293511) (lf 3288719399)))) (node (node (node (lf 1204359) (lf 12953460909) (lf 53332488618016) (lf 3309935)) (node (lf 5436088337) (lf 11953832472922519257092) (lf 57731273269289) (lf 11544100904)) (node (lf 990879889489084556) (lf 14027432077) (lf 1007715) (lf 125357748158536)) (node (lf 1876131) (lf 123709622509721) (lf 141304358772929) (lf 1876131))) (node (node (lf 188423) (lf 531458844581478422) (lf 9445746397716005191840) (lf 12886007872)) (node (lf 15944596496389) (lf 8486430125394151096454) (lf 15906726059) (lf 1597612)) (node (lf 10805829783) (lf 1712209) (lf 974951) (lf 139652339056726)) (node (lf 88859811084653856798556166) (lf 16846151899) (lf 3162383) (lf 88859811084653856798556166))) (node (node (lf 79791760605864921497911300) (lf 532509) (lf 486445941139456068) (lf 15436144742)) (node (lf 7895918115861830975622) (lf 119311039013061) (lf 69826438324327) (lf 123157516910646)) (node (lf 53328528744465) (lf 1761491) (lf 2056315) (lf 53328528744465)) (node (lf 11611234467) (lf 15101304989) (lf 3309873) (lf 11611234467))) (node (node (lf 647215) (lf 12953460897) (lf 4353927054535982366758) (lf 126454038577176)) (node (lf 10537361555) (lf 1925325) (lf 17248936169) (lf 1695811)) (node (lf 123705863905425) (lf 531476438915366982) (lf 69827243663423) (lf 123705863905425)) (node (lf 7449468967) (lf 123710025195679) (lf 3244363) (lf 7449468967)))) (node (node (node (lf 1597603) (lf 12953460881) (lf 123710025179345) (lf 3219847)) (node (lf 14027071633) (lf 13490495621) (lf 15638257893) (lf 13087604776)) (node (lf 120957017759884) (lf 15906611405) (lf 811059) (lf 14362992726)) (node (lf 1417349) (lf 14564270233) (lf 3195139) (lf 1417349))) (node (node (lf 1237127) (lf 1499305) (lf 1859683) (lf 1597575)) (node (lf 47830433718291) (lf 40136939708425) (lf 16846250155) (lf 14362706006)) (node (lf 14966579351) (lf 12396576851988690042896) (lf 8523800663) (lf 126459138850916)) (node (lf 127005875298467) (lf 9224371956933029675162) (lf 3293455) (lf 127005875298467))) (node (node (lf 95117487743109) (lf 69823350956087) (lf 15638241477) (lf 92369177608216)) (node (lf 13745371906056) (lf 8560226109437932765320) (lf 13503584176538449985582) (lf 12885450816)) (node (lf 87046201075363972919820304) (lf 14430134419) (lf 8523833451) (lf 87046201075363972919820304)) (node (lf 15771984035) (lf 1826911) (lf 3244351) (lf 15771984035))) (node (node (lf 1433745) (lf 1597507) (lf 9076870068535266394310) (lf 100066027552796)) (node (lf 14698143899) (lf 1925315) (lf 17248886993) (lf 14362894422)) (node (lf 8264866511433774596240) (lf 122610110881991) (lf 572024230804963390) (lf 8264866511433774596240)) (node (lf 16040452267) (lf 140202699612375) (lf 3211601) (lf 16040452267))))) (node (node (node (node (lf 155655) (lf 1369129474381430800) (lf 9371950412022486253726) (lf 3244383)) (node (lf 1695919) (lf 1614019) (lf 9076870067985174806694) (lf 10469629980)) (node (lf 1946378261) (lf 6241787981) (lf 1071986469257216176) (lf 15436636262)) (node (lf 1400995) (lf 9076770979996205891734) (lf 1153061709118619886) (lf 1400995))) (node (node (lf 4630683653) (lf 34638307680295) (lf 141302345474257) (lf 11274616839)) (node (lf 5570207763) (lf 1630279) (lf 128108474212521) (lf 123156577386536)) (node (lf 2080595991) (lf 647239) (lf 2023635) (lf 15435874383)) (node (lf 30239321546787) (lf 6376087579) (lf 3326211) (lf 30239321546787))) (node (node (lf 40133852209157) (lf 1384601) (lf 6913024035) (lf 14362001415)) (node (lf 84023517438318590189256710) (lf 468418346611163144) (lf 15906726117) (lf 105565330604086)) (node (lf 53328528793625) (lf 15101206729) (lf 17114783975) (lf 53328528793625)) (node (lf 57177826205734) (lf 6510321741) (lf 3326231) (lf 57177826205734))) (node (node (lf 918828891648401540) (lf 11732696719620923834398) (lf 57731273252903) (lf 13087473688)) (node (lf 14563942553) (lf 745551) (lf 16040911023) (lf 117660629778496)) (node (lf 123708011454623) (lf 14497235140) (lf 2056427) (lf 123708011454623)) (node (lf 15906218125) (lf 53332690001951) (lf 3211591) (lf 15906218125)))) (node (node (node (lf 1106053) (lf 12953460911) (lf 53332622934096) (lf 3244399)) (node (lf 3288473609) (lf 1613893) (lf 57731273498665) (lf 125354795368476)) (node (lf 88521223397517) (lf 14027432133) (lf 1007735) (lf 13893173320)) (node (lf 15235113123) (lf 14564384969) (lf 1148555360443678942) (lf 15235113123))) (node (node (lf 1613957) (lf 531458844581576742) (lf 123709622460577) (lf 12214255623)) (node (lf 10403111059) (lf 98531217821735768159698950) (lf 7449976939) (lf 12215222326)) (node (lf 6375858207) (lf 1695943) (lf 137455464104146) (lf 123159664394326)) (node (lf 56628540153895) (lf 16846135515) (lf 3227913) (lf 56628540153895))) (node (node (lf 40134926016521) (lf 2048170) (lf 15504007331) (lf 15301640199)) (node (lf 118209782161559) (lf 110514274869385) (lf 15906480301) (lf 12214460470)) (node (lf 53328528777241) (lf 6107619411) (lf 16577781943) (lf 53328528777241)) (node (lf 97318121824393) (lf 123709890977949) (lf 3178801) (lf 97318121824393))) (node (node (lf 647185) (lf 4362592289) (lf 4353927054535982596166) (lf 117657945423896)) (node (lf 87421711769747) (lf 1695949) (lf 9372022478413690945710) (lf 139650862661696)) (node (lf 123705863938193) (lf 52232641470535) (lf 8188166236) (lf 123705863938193)) (node (lf 4228259887) (lf 105785658223678075989245982) (lf 3342663) (lf 4228259887)))) (node (node (node (lf 1335431) (lf 11879686289) (lf 123710025212121) (lf 3342703)) (node (lf 5436219409) (lf 13758963909) (lf 7047258185) (lf 100066832859176)) (node (lf 120957017759898) (lf 14832738501) (lf 1007699) (lf 126457259802696)) (node (lf 1417385) (lf 119311441666201) (lf 17248821441) (lf 1417385))) (node (node (lf 319495) (lf 12282290327) (lf 9445746397716005126304) (lf 548871)) (node (lf 1243008891726479364) (lf 8486466157489704943750) (lf 16040943843) (lf 13423181896)) (node (lf 14966595743) (lf 53331750395977) (lf 974935) (lf 125359358771296)) (node (lf 127004935774371) (lf 14967070875) (lf 3211535) (lf 127004935774371))) (node (node (lf 110511187435657) (lf 21206925340) (lf 59380608049250) (lf 17046683655)) (node (lf 1253401) (lf 128107668906181) (lf 61030076833839) (lf 125356540198966)) (node (lf 53330676293657) (lf 1794259) (lf 1040507) (lf 53330676293657)) (node (lf 15772000427) (lf 123709890863261) (lf 3195197) (lf 15772000427))) (node (node (lf 9961593105864873607174) (lf 17248559281) (lf 135805726957799) (lf 139648178307096)) (node (lf 120407060603027) (lf 1794255) (lf 17248936145) (lf 1597519)) (node (lf 123708011454617) (lf 531476438915366934) (lf 69826438225983) (lf 123708011454617)) (node (lf 7449600047) (lf 140202833862871) (lf 3260747) (lf 7449600047)))) (node (node (node (lf 873787397950718084) (lf 7084346957107568115856) (lf 123710025179297) (lf 10200743943)) (node (lf 7674638256168252833928) (lf 15369609413) (lf 15638257865) (lf 109962437656616)) (node (lf 1302559) (lf 14832738445) (lf 679987) (lf 15033172047)) (node (lf 1876141) (lf 123709622395033) (lf 3227907) (lf 1876141))) (node (node (lf 1368199) (lf 1499289) (lf 6913040483) (lf 13422878792)) (node (lf 30238650343447) (lf 44535120453641) (lf 9224444023324234498218) (lf 15033794656)) (node (lf 1318945) (lf 12396644407632502292496) (lf 8523800631) (lf 139653278580836)) (node (lf 127005875364007) (lf 1810525) (lf 3326223) (lf 127005875364007))) (node (node (lf 95118293082253) (lf 69823350956079) (lf 15906676933) (lf 11543969816)) (node (lf 17593863946248) (lf 8560262142083443769480) (lf 16040943847) (lf 13087801408)) (node (lf 106113677910173) (lf 14698569875) (lf 8523833435) (lf 106113677910173)) (node (lf 1053937981860438178) (lf 53332690034775) (lf 3277119) (lf 1053937981860438178))) (node (node (lf 1695889) (lf 565315) (lf 9076870068535266394278) (lf 105563585773596)) (node (lf 14698111123) (lf 1925339) (lf 15638077617) (lf 15033172035)) (node (lf 8265006124671624773776) (lf 135804250415255) (lf 572024230268092478) (lf 8265006124671624773776)) (node (lf 1071953480082866342) (lf 140202699612319) (lf 3293521) (lf 1071953480082866342))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d0e1e183df0821 0x1d161bb851f0461 0x96e06283e704b6 0x1d1e2a280c106f1) (w 0x6bc238851d045d 0xbf617e801e8e93 0x2223a5c18703be 0x169a3a6c16f02c2)) (q (w 0x17d22d3c00d0b52 0x34176859f0c32 0x342d0859e8e9f 0x167430e85b68b3f) (w 0x68a2d0c00d00ee 0x1d223a8c0110032 0x6bc11747498a86 0x59c0bc80888ea7))) (q (q (w 0x1d5e10a827a8eab 0x16fa3acc3cb0821 0x17bc2d4c0770b52 0x11c428e82328b7f) (w 0x3c4128475b8a86 0x16d430d85aa8ebb 0x1c5a3afc07700aa 0xd641b247618926)) (q (w 0x1d961aa83808ec7 0xe123b3c1af08e1 0xf742bc476986aa 0x1db61f284108ed7) (w 0x34e09c80af01a5 0xd923b7c355070d 0xa3c1b3477187aa 0x17ca3bac3550ee7)))) (q (q (q (w 0x1dc17685b70c3a 0x1de609d81008eef 0x1dee12282470d31 0x10ea3bec3590161) (w 0x14b41b1477f868e 0x10fc24584588f03 0x172630e85c88f07 0xd9a3c2c1870345)) (q (w 0xd5c1b247878a5a 0x1e2e2a585868f13 0x1bb43c6c7830dd5 0x1e4629182508f1f) (w 0x1e4e158854d070d 0xd922f5c6130bd5 0x74c12747958a5a 0x1e6621e84588f2f))) (q (q (w 0xc023cdc3e50af9 0x754129479d81f2 0xfdc2a485888f3f 0x1e8e2f982ec8f43) (w 0x1aa23d2c0f50ef9 0x83428547a78f06 0x145422c47a989d2 0x144c28c857c8f57)) (q (w 0x1604287857e8f5b 0x4ec1db84048aff 0x12bc25884548b03 0x9441db858e8f5f) (w 0x1ece21f84568f63 0x166e2cd85f105d9 0x83e10e820f0111 0x118210ec5290b0d))))) (q (q (q (q (w 0x2222f8c4c70896 0x184c2ef47b5841a 0xec408047b78b76 0x6bc24a81c88f73) (w 0x15a409c81008f77 0x71a3dec24f049a 0x8ca3dfc48f035e 0x1d4a3e0c035006e)) (q (w 0x14406e47538a86 0xa5c1c783628f87 0x6bc23947c58a56 0xbb42d285f68f8f) (w 0x17de02880e08b4b 0x17d417647c9829e 0x1f2e06680b08beb 0x1da3e6c43f08dd))) (q (q (w 0x134c28445b78b6e 0x84c10480888f9f 0x1f4e15484728fa3 0x1f5606085450461) (w 0x1f5e05f80bb0b41 0x9423ecc52d090d 0xcec16347db8ace 0xd541c783648fbb)) (q (w 0x1f861aa83668fbf 0xe822fcc5f905d9 0x1f8e1b4836b06aa 0x1f962a3844f0a5d) (w 0x1f9e2a384e508f9 0x17922d7c6190b5d 0x155c2be45e58c32 0xd3c1ef83748fd3)))) (q (q (q (w 0x12e625c81de8fd7 0x11823f6c4490fcd 0xcb428547ef894a 0x148c2c547f18666) (w 0x126c31f458b8b1a 0x1d8434f458d8c52 0xa1c14482d88ec3 0x126c24886aa8fe7)) (q (w 0xcc42c547618ec2 0x134c3b547f58666 0xeb41d583808fef 0x1fee269857a8ff3) (w 0x143418e84b30601 0xeac2c744b38a16 0x1ffe0eb824e8ffb 0x93a400c3b104a1))) (q (q (w 0x20160eb88038ace 0xb7a400c3af1001 0x13a42c540438086 0x202609f827a900f) (w 0x202e24f84e50a15 0x1422259c7f30965 0x74c12647f3899e 0x139410e87e6901b)) (q (w 0x203e1b98472843b 0x1da2ddc6130b75 0xe223dbc2670f6e 0xe22408c54d0562) (w 0x161a1c1c3830a4e 0x186c2e5438989d6 0x1dc0ad85cb8b6a 0x60e0d3818282b7)))))) (q (q (q (q (q (w 0x204e20782bb06e9 0x83a2e5c5cb00ed 0x9ea40ac5650eba 0x1dda40bc2150b2e) (w 0x94240cc3ed07d6 0x25c163481b8202 0x205640a827a903b 0x12d62b384b5049d)) (q (w 0x207e188831d0a11 0x12fa410c4e10b0d 0x167a411c52d0a56 0x152c11c40218042) (w 0xf401f8659104b 0xc7418f81e8904f 0x20a617a81de863f 0x136c2f9861d0c19))) (q (q (w 0x75412742ed85da 0x85c10580888be7 0x20ae2b482508c1b 0x20b61a383930865) (w 0x7a2417c5570add 0x2440e64831899e 0x20d60d781c89067 0x8ca2cec59d0019)) (q (w 0x15942c748378182 0x1da41dc54b1073 0xac423e45bb8b76 0x10fc238483d8a9a) (w 0x18f4402879c907f 0xf4069479d8c8a 0x1606198858081a7 0xad225cc1fd0971)))) (q (q (q (w 0xccc27742b58512 0xace14482b289df 0x100a15bc289056d 0xcc420344038662) (w 0x11461468450880f 0x1012152c2870549 0xfc0e044058662 0x70e01f81c28383)) (q (w 0xd2a06ac03d01a9 0xd4063434b865a 0x32601a80c8818f 0xaaa19fc325067d) (w 0xe415642ab8072 0xabe01c82ae855b 0x152029c03300a5 0x9fc14a40558066))) (q (q (w 0xfbe19483ee852b 0xcf226dc32b09b5 0xcac26e433d864a 0xd4e141835289bb) (w 0x1eca0dac0370369 0xcc3af47b38916 0x1ec62b487b08ebf 0x96a176c32b05d9)) (q (w 0xd43eb425b8a8a 0x12ce3f884b28faf 0x1da006c5a30019 0x16d403b45a38b72) (w 0x1de2de80768b6b 0xd4a2dcc60506a5 0x186c2da43538c06 0x16ce30e85b28b6b))))) (q (q (q (q (w 0x16722dec61d0bad 0x18743d1459d8c3a 0x17a630c85e88baf 0xd4a2e0c6190b81) (w 0x184c30843538c32 0x36309800c8c07 0x17fa2f6c60b0bd9 0x182c03b45ff8c16)) (q (w 0x16c62f085b080ef 0x176a2e3c5e10b8d 0xa3400f45db8bc2 0xa1e143801e851b) (w 0x7a178c2f1003d 0x9f400f428b8516 0xa26144801e84fb 0x7a17dc2fb003d))) (q (q (w 0x1bdc00f45e18c72 0x182e37c801e8c0b 0x7a308c6f3003d 0x1a7400f46138d6a) (w 0x186e385801e8c33 0x7a30ec703003d 0x1c1c00f46398d06 0x1a7637e801e8d07)) (q (w 0x7a35ac6df003d 0x199c00f46cb8d96 0x7e380801e8ccf 0xc0200dc01b0601) (w 0x7418040138026 0xc0631e8300803b 0xab2155c2810555 0xa0415742ad8502)))) (q (q (q (w 0xaae19382aa855f 0xaba156c3270559 0x191430542af864e 0xad619782b48c17) (w 0xada159c32f0565 0x18ec13e42b7865e 0xa26020828884fb 0x18122f0c0310bc1)) (q (w 0x191418046058c86 0x184631f86108603 0x1862309c62d0c25 0x196430d46198c52) (w 0x1876328861c8c37 0x1a0a312c6250c71 0x192434e462d8caa 0x18f631a86b48c73))) (q (q (w 0x199a322c6310d95 0x193400f46678c42 0x1a0e2c98814803f 0xbea34ec28706d1) (w 0x149424246b581fe 0x14ac1b344818902 0x224078824c890b 0x32c07d80b08a4b)) (q (w 0x84c29240cb86b2 0x159412842098412 0x1b2e2b2824e8427 0x1b7e2b486b504a1) (w 0xc6618e831906d1 0x7a4379c31b06d1 0x20aa37bc319063e 0x112c29746f981f2))))))) (q (q (q (q (q (q (w 0xe142a682b48897 0x15a41de46fd8706 0x3d43ed801a8e03 0x6a381c80107b2) (w 0x200c00e4707900a 0x18142d0470b83aa 0x14ac1b247a384fa 0x1cdc24c86a68fe3)) (q (w 0x151c275847c9007 0xc9c2df82ae902b 0x6ac0d387d68b7f 0x7400d86249057) (w 0x210e29683809083 0x211600d801d0c25 0x211e03b861509b5 0x7400d80130c79))) (q (q (w 0x211600988449093 0xe2a425c0450391 0x55407047d98fb2 0xfa43bb484d8096) (w 0x624297484f87c2 0x123c21f847290a3 0xab2429c543035e 0x1e6a42ac5a30bd2)) (q (w 0xcdc427479b8a7a 0x6c32248578676 0x2166368801d0026 0x216e0ab814d0d19) (w 0x217619e859b0bf5 0x217e12f82610b45 0x218601a803301b9 0x2122420c0131081)))) (q (q (q (w 0x2e411c48498dca 0xa6614c87ee90c7 0x4c00e801b0c31 0xca42bc47ef8d46) (w 0x172c0ae48658656 0x48c092857c82bb 0x8140a982728b97 0xc94194841290cf)) (q (w 0xa2c146852e90d3 0xf8e1f1841090d7 0x21b601a803301bd 0x722437c44708e5) (w 0x4ac06d487180a2 0x99413185b690e7 0x12c0a580e090eb 0x21e6032832090ef))) (q (q (w 0x73243dc14f01b5 0xd6c297487d808a 0x18be3e0862e86b7 0x1f061928329081d) (w 0xb1243fc051058d 0x2fc06f488180a2 0x24c0704883828e 0x221e2ea8206910b)) (q (w 0x7dc3bb488980ee 0x113c0de847e9117 0x72a0dec49f0a9e 0x1a043bb488d8456) (w 0x110c2cf488f8c46 0x15842c248918bea 0x146c239489389c2 0x225e2208454912b))))) (q (q (q (q (w 0x71a44cc1f105d9 0x22760fa889b83e2 0x486090812d0821 0x184a271c4e30a11) (w 0xf942bc489f8342 0x14fc2be48a18a7a 0x22962ab88a384ba 0x1fca453c1af0395)) (q (w 0x1f1a3f9c217068a 0x14743a947c78a86 0x8d23e3c4950f8e 0x88c2ce48a98182) (w 0xd443a748ab8442 0x14642bd48ad869e 0x11405a80e0915f 0x121418b87f09163))) (q (q (w 0xf4c1a1843a9167 0xaac2f485f4916b 0x86e10d87b4916f 0xd9a3dac0f504a1) (w 0xe3c1b348b9873a 0x1f1e15487c69177 0x9ca41bc1af106d 0xaa423748bd82ae)) (q (w 0x140c0fc84ee917f 0x147c1bb41f98a1a 0xd9a460c0c10faa 0x113429748c3853a) (w 0x231e28d846e918b 0x1dda464c0b90705 0xd541b148cb8abe 0x232e2ae88ca919b)))) (q (q (q (w 0x1d62467c5150add 0xa3c1b448d1829e 0x97c130877691a7 0x233e467845491ab) (w 0x1dda46bc3bf06c9 0xd9a46cc3e707be 0x22ac11948db8a4e 0x223644680de91bb)) (q (w 0x16da46fc51f06f1 0xefc46948e19156 0x6ac0d385a091a7 0x37c09187d48b43) (w 0x3cc1de48e38182 0x225644a837481e7 0x236048808d0825 0x239627285470b0d))) (q (q (w 0x2223f6c49d0fd9 0x113441e48e782be 0x5b447348e989be 0xd541ea836891cf) (w 0x13b6276858691d7 0x1052409c3df1025 0x13b2476c1090216 0xe443b744ed8a8e)) (q (w 0x2242477c0cf0aa2 0xf8420848918882 0xe643bf43c38786 0x158c2a4835a8eff) (w 0x1a26344884086b7 0x21061f985630b11 0x121a478c39d06d5 0x352169c47f05a6)))))) (q (q (q (q (q (w 0x13a42c348f38272 0x3b61d380ec91eb 0x163a1d3c5fb0679 0x13642bd48f78972) (w 0xe0247cc53b04be 0x1fde158883d0fee 0x1052479c0af11e5 0xa9247dc14f0796)) (q (w 0x23f61b38365062e 0x23fe1ec83d10025 0x24060c881990515 0x15e2481c5650b0d) (w 0x16041c549058aae 0x1e6c28b8374920f 0xa4c3a7490987ca 0xcec164490b8522))) (q (q (w 0x123421f87d2921b 0x1f4e07a811a891b 0x11fa487c33b0825 0xaca0dbc44f036e) (w 0xf8445b42b38082 0x231c1bc48b787ca 0x6400886de918f 0xc8408881008033)) (q (w 0x7840f28251013e 0x174008802f0052 0x7400d861a80bb 0x30443d46df8e5a) (w 0x2446291824e90f7 0x2382489c1d704a5 0x1b7a470c04b008a 0x186a36fc72d0026)))) (q (q (q (w 0x47408b806301ea 0xad602082b4922b 0x211215bc041056d 0x113440a48458d76) (w 0x23a624f88e8902b 0x16fa3e5c35d0f95 0x132c14c45bf8072 0x245e2c988f48533)) (q (w 0x223a10ec5470439 0xa0c456488f8d0e 0x22de19488b6915b 0x213a463c541118d) (w 0x17843d1484f8652 0x206619488188f47 0x2302454c5451151 0xdc2d048c18a8a))) (q (q (w 0x1d162a287448b43 0x242246cc32911b1 0xca442b49098a7a 0x242e13f890a90af) (w 0x204a470c03311c1 0x15343fb4813869e 0xcbc19984808fef 0xfc02084809233)) (q (w 0x6600a80189237 0x118245bc281116d 0x14b423047878f0e 0x1c0607c870088c3) (w 0x75c26484df097d 0x247e07c811a923b 0x23fe1b288ff11f9 0x702490c7ad0ea5))))) (q (q (q (q (w 0x14a4227878b09da 0x13b62a3848108fa 0x1e2e39f825d0dad 0x248e2dd85c50191) (w 0x942064c0a30191 0xf4442c492581f2 0x159c129492787b2 0x93c0ee86449253)) (q (w 0x76c127492b8f6a 0x24be4938567125b 0x75c0f4805f0a49 0x24bc35782150992) (w 0x17e31886d1124e 0x1852292c5611041 0x12c06f461580ee 0x15e2497c1551043))) (q (q (w 0x162a498c57d03ee 0x24d62c9893389c2 0x24aa49bc0f1022d 0x24ae07c88590ace) (w 0x24e626784c910b1 0x194031892b022d 0x17e02f86af023a 0x3e4087893903d1)) (q (w 0x1182495c1d3049a 0x11861b487e3094a 0xc4e28583130a09 0x83c473892b0d5d) (w 0x17c368863102be 0x20ce04b883280bf 0x1e7e07c85690f3d 0x45c08d809900cd)))) (q (q (q (w 0x1f7602787dc9257 0x24e614b83d906c5 0x1bda49dc5570f35 0x1e7c385852b0c1a) (w 0x93407885f3002e 0x194385493d83aa 0xf6408e470b8f3e 0x250618582ec927f)) (q (w 0x144628e8511045d 0x8b218fc31f0239 0x72116c2350a26 0x7a211ac79f0992) (w 0x24a407882350c1a 0x1e7c0ea870b003a 0x18344184235802e 0x1c2e2a687d88a27))) (q (q (w 0x1e7e11180bb0465 0x9323ecc1e50d75 0x65c35d48318202 0x182a4a1c6a31253) (w 0x164c3fa494581ea 0x251e0e182388feb 0x13424a4c4cd0d75 0x1c924a5c2f905de)) (q (w 0x244423e494d8f66 0x21c19981c1031a 0x63648c81c5065e 0x11f4488c43d08ad) (w 0x2534394818d0a9e 0xccc4a487250932 0x250c3ec84c1065e 0x11f60ce860a831b)))))))) (q (q (q (q (q (q (q (w 0x64c0ce83590c15 0xa3c2b783bf06d2 0x122422b845b0a2a 0x252c392818d0982) (w 0x85435d418d9292 0x1b92392c5970a12 0x2e438547d98476 0x8bc1188729034a)) (q (w 0xcbc19883330ea6 0x144122866c8e17 0xe2c06982509233 0x11f24a1c32f0662) (w 0x2344128868901ea 0x1aec4a1871d07ca 0x121c294852d089e 0xbdc17c82ef0666))) (q (q (w 0x19b43fa872d065e 0xd4401082a4865f 0x24bc1bb83670b46 0x1c741d083e50182) (w 0x220c19785270a9a 0xbbc48c82450cda 0x14e437a86410646 0x1c3c3fa872d0da2)) (q (w 0x1ca424e849f0812 0x6940d381af0356 0x8637287d90da2 0x1b92197c37108e5) (w 0x23840e4447d848a 0x8b41318265093b 0x246637a83230466 0x22222e7c5cf040d)))) (q (q (q (w 0x98c0e481c70096 0x246405f86410646 0x1b9429c87f50e5a 0x19b43ec86d10912) (w 0xc8c24e464188fa 0xc8e05f84890dea 0x72c24f80510e1d 0xc8c26c81f10e52)) (q (w 0x1c74320857b0e16 0x155c23e866d1232 0x1b4429c87f50e5a 0x30424486e50fb2) (w 0x8423e866d1232 0x1b9424487f50e5a 0x863ec86d10a72 0xccc01087250e41))) (q (q (w 0x86372818d065a 0x8435182430dc9 0x6744a2824c8043 0x1aec191c1e10326) (w 0xbdc17782550d12 0x6bc116447d85f2 0x166423e8508893b 0x63419683330ae2)) (q (w 0x11f6204802104d6 0x94a320c2110d75 0x78c089466d83c6 0x3d4058825301c6) (w 0x674124860b06b2 0x1594344883b0326 0xbbc19982550d76 0x9ac17b82f90662))))) (q (q (q (q (w 0x8423e872d1252 0x44c215811a81c7 0xccc0f081e30a12 0x3d4126818d065a) (w 0x1a240ce81930c16 0xbe417782550d76 0x38c390802105ee 0x38e42184868043)) (q (w 0x1aec10a883b0b31 0x20e2215c3310666 0x71a198c3310666 0x151c39481af0926) (w 0x1b4410886a30402 0x10ac10a85990662 0xcb419985070a06 0xcc635d8021031a))) (q (q (w 0xcb40c686410a0d 0xc8c344442b8666 0x1b94215821f04aa 0xbe417783310b2e) (w 0x141c17b808700fe 0xcb40c680210a06 0x62c0e040218666 0x6841ac828a80ff)) (q (w 0x4242084087832a 0x1684119418d8216 0xbbe1548374843f 0xbde20883070825) (w 0x47217cc29b06d5 0x159c48e430782de 0xa841b54323889a 0xc7e032831e8543)))) (q (q (q (w 0x222196c0210e99 0x843aa40898042 0x83e010820e8663 0x1a0a199c0210c19) (w 0x8400e442b8042 0x8260108208803b 0x1c1a23ec0210fa1 0x84381460b8042)) (q (w 0x6e010801a8c1b 0x86a009c0210025 0x84473421b8042 0x1a0e010893c8c83) (w 0x8d2351c02111fd 0x8428942358042 0x10541d283ee8043 0x11fe272847e8a27))) (q (q (w 0x45235dc28f0591 0x4ac06f4115877e 0xf402083868da3 0x1bd62df82c48dcb) (w 0x14ba381c01d0c21 0x127c3f347078aca 0x1c3e05c80de8e17 0x13b238ec3d90541)) (q (w 0x164c15884e5093e 0x74009862c89db 0x1d5c36147218036 0x741434725827e) (w 0xa7c18087298036 0xcf4207472d8546 0x126c24c87148e9b 0x4c00e801e8eab)))))) (q (q (q (q (q (w 0x7431c47d18036 0x1e823ecc0130036 0xe3c49c47a18b2a 0x2640c047f586aa) (w 0x20e608b811b026a 0xda2421c0f90fa1 0x19f2444c365059a 0x1134243405f80be)) (q (w 0x139424048e789d6 0x1b1a48cc4a111ff 0x22248ec6ef0a7e 0x112c396405780ae) (w 0x1c0640087009253 0x4c00d801d0c39 0x24f600d86669273 0x250e2b183fd0b09))) (q (q (w 0x2224a2c3350591 0x1ed20b1c17302c6 0x100404441738aca 0xe262b083888803) (w 0x25262b085630039 0x24f24a5c2af0589 0x47249ec013003a 0x10042c4406180c2)) (q (w 0x253607a80b08803 0x253e349853d0d15 0x2546014802f05b9 0x6fe2a781bf0471) (w 0x254e0df875d0111 0x1bea0a4c1490821 0x21524aac2811212 0x17b42e64855864e)))) (q (q (q (w 0x243e0a8890e8bdb 0x1af24abc5570af5 0x1a324acc639033a 0x954349495b84aa) (w 0x257e12a862492bb 0x18f24b0c19d003d 0x70a4b1c1950342 0x259611c824f03f6)) (q (w 0x62e11c818b049d 0x217202bc03b00ad 0x9cc17b8413040a 0x80c15482ec92cf) (w 0xc9c13982f712ce 0xd401c837a92cf 0x25ae154868492d3 0xdd20c5c18b12c9))) (q (q (w 0xa0414186fb07ca 0x25b604681cc92cb 0x103c2e5809502b5 0x11c24b7c9310822) (w 0x1a722b9c5150ae6 0xaa4162469d8516 0x25ce0c2886a92e3 0x72a4bac0970825)) (q (w 0xd2416f4977811a 0x25ee1a6837492f3 0xd9a4bcc4a912f1 0x25324bec8fd005e) (w 0x241c058494d86ba 0x8140e3490786ba 0xfa406385c50b76 0x1eb401a832b09b2))))) (q (q (q (q (w 0x1d4c24e87490446 0x65430c45c5835e 0x9742e247538342 0x15d423845c58926) (w 0x6ac17644718a42 0x211e195884692ff 0x1eb42bf855d0c5e 0x14ac33648a39146)) (q (w 0x19b607a80b10226 0x203a4bac09312e9 0x124c490849d0a22 0xc3422d480f835e) (w 0x260e336801e9303 0x22924c2c0cd1299 0xb415248a587ca 0x228c0ac8966805b))) (q (q (w 0x67432241598356 0x3943d286af0d06 0x67433686389147 0x1af407380e50d06) (w 0x564117466d8722 0x1eb42bf855d0abe 0x56612d879b1212 0xf9412e8955101e)) (q (w 0x19b61c888a30cda 0x19b434b88a50d49 0x1ac2336c391047e 0x1e94015863d0326) (w 0xefc07380e5023a 0x1b9c1f2855712de 0x35c33686e30c66 0x260a336c3910206)))) (q (q (q (w 0x39c0728683033a 0x8b2336c66d0d7e 0x25fa451c035006e 0x15742af822f066e) (w 0x24843d6857f081e 0x1f1c0ac49098afa 0x1a2c342825d07ca 0x95433e86790d02)) (q (w 0x8fc3368391073a 0x7d41e488ca82b3 0x15fc48480c5045e 0x243c3a2879b0f5a) (w 0x6bc24643c987ca 0x136c3df86ea8f8f 0x1ac4257819f040e 0x17541e5882f120a))) (q (q (w 0x98c2d480770c2e 0xf9448783c904ca 0x1a6433f86e70dc2 0x1b8c36e86330d8e) (w 0xe74336823f02b2 0x256c37441598722 0x38a0acc66d02b2 0x1eb42bd83dd09a6)) (q (w 0x8b411881a50a32 0x2044071c0b90a9a 0x65444f43c98562 0x20464c2819f0cdb) (w 0x7b40f888af045d 0x20fe0d7883e913f 0x11d43ad82a71191 0x6a464c1af0926))))))) (q (q (q (q (q (q (w 0x1712484c0f51226 0xbf22e2c25d101e 0x249c11a8985033a 0x18c412a867d0d5e) (w 0xd541b28367062e 0x18b40c986c2846b 0x1e4c15880e285fb 0x26144be802f05fa)) (q (w 0x17141aa836704ba 0x25f2071c81101ae 0xeac1e4867b033e 0xc5c07183db0d22) (w 0x9741aa836506ce 0x8d412a80d70b8a 0x1a52071c159047e 0x261401786190326))) (q (q (w 0x38c12a867906ce 0x1a2a071c15906aa 0xce42d442358f36 0xbf626d82ed0c2e) (w 0xce61ac860d06c9 0x1abc0c9819d0c8a 0x24221e4c2550cfa 0xf443ec85c58ace)) (q (w 0x25641ac836507b2 0x8d2408c6bd0326 0x2294408855704aa 0x8fc07183c904ba) (w 0x75c00940e382b2 0xd64145824f0e3a 0x8d6341852b06ae 0xbc0eb81db0e95)))) (q (q (q (w 0x21244c28567049e 0xd941b383d907a2 0x1e121e4c63506aa 0x93c11a8963005e) (w 0x1fc41b583650f6a 0x1b9c1f2896f077e 0x35c08185570792 0x18d431986e302b2)) (q (w 0x67417d43c981c6 0x1ac43e58253030e 0xc5c1ed83b1075e 0x18d41aa836506ce) (w 0xebe1a783a884a7 0x54408283090eee 0x10442078265095e 0x20bc49d88a11262))) (q (q (w 0xf2c12986e707ca 0x5641e4867f0aae 0x1b1c31986dd0dc6 0x2252071c0e3047e) (w 0x23f20a8c4950552 0x8d44be4253833a 0x24242b387d08793 0xd9414b801f07a2)) (q (w 0x8d41e4819d06ce 0x67c326868d0d06 0x38c37482550d7e 0xfa40a440e382b2) (w 0x56624587cc8293 0x168211ac24701c5 0x21c1b343c9809e 0xa7430d40878536))))) (q (q (q (q (w 0xf442e286de8c9b 0x3941b28367062e 0x186c1ac80f50efa 0x1a4c3628683033a) (w 0x8d437785c584aa 0x1c761858980846b 0x1d2e2af83e10af9 0x16b62ce85ad00a9)) (q (w 0x1d323c2c08d01bd 0x18062d4884f0c02 0x13ba3a6c04f0399 0x6ac47047cd83fa) (w 0x2256261856e9023 0x2296028849b0399 0x249e1ae80d10709 0xbb2491c0351245))) (q (q (w 0x67c35f49558962 0x14ac1af890892b3 0x20e43e980b100ca 0x54c2db40b181ea) (w 0x6740c9861882a7 0x664309435f8d2a 0xd7c0c8c1970322 0xd7e0cd87528333)) (q (w 0x1d4e17f85671035 0x206e140828508dd 0x6a0c4c1890519 0xf5c41cc9090ace) (w 0x15a441c43cf879e 0xf3c3e9806504a2 0x1a0c0ce862d01ea 0x242602881ca879f)))) (q (q (q (w 0x1b0a4b1c0130f45 0x20e21e7c691079e 0x1c0a4b3c7d300ca 0x54a381c01b0026) (w 0x22ac1184145828a 0x25be00d828682a7 0xb203fc1fb00fd 0x151c473402d8636)) (q (w 0xe262a3838883f7 0x249a473c5491285 0x152c38349278aa2 0x12362a0848c8e0f) (w 0x230a4a1c05912f1 0xe442a4979873a 0x1f1e2a287c690ab 0x15ca41fc48f107d))) (q (q (w 0x1a0c48a450f8a1e 0x224614288908ae7 0x203a0a8c54102a1 0xcac17e480f8a7a) (w 0x17603d805c85fb 0x20fa03dc7c10c01 0x150c46446018a86 0x176179805c8a87)) (q (w 0x4a409387ad0461 0x4a6068894c824f 0x8c6009801d10d5 0x20fe29f88af0fa9) (w 0x63e25d818f08a1 0x11ca08cc0f10231 0x20e201bc039006e 0x2c4457c3d907a2)))))) (q (q (q (q (q (w 0xf2602483c88163 0x21e2464c02f050d 0xb408e4879899e 0x25361a78376922b) (w 0x143246fc8df0fa9 0x30446f497f899e 0x26062b4872c91bf 0x260e2da85fb067d)) (q (w 0xda2225c5670895 0x1d7406a498587b2 0x62e29583590316 0x21e614b834110f1) (w 0xe9e17b83a70825 0x9224c3c3e51181 0x3c3334989832e 0x1a0c357498b802a))) (q (q (w 0x244e2b38912931b 0x263e30981dd049d 0x1162432c55710c9 0x191c3bb49919122) (w 0xf5c03046478df6 0x77400e832d0112 0xedc3bc406183b2 0xf5e0ab8868865b)) (q (w 0x21ca323c71b0c8d 0x85c4bf47798246 0xedc2014217868a 0x6c11848738276) (w 0x114429742318602 0x4ec09b811492ff 0x4561ee84030822 0x79e0f380f70235)))) (q (q (q (w 0x132e26584a50a05 0x1432281c4e10461 0x151446f499385ae 0x23d647a808891bf) (w 0x184a4cac3b3080d 0x265e00a800f002e 0x45a108c21b0422 0x17f204cc11b0132)) (q (w 0xffc079421b9156 0xf641e887d081e7 0x2666293836887ff 0x247a0dcc1b91231) (w 0xa0c1bc491987a2 0x5cc0c842838502 0x137248fc2550cf6 0x115230ac32b0c2a))) (q (q (w 0xe343b8499b8616 0x48c368499d86aa 0xaa424884728da3 0xe443f0499f8a6e) (w 0xed417f897e8fc3 0x12dc2c743b58806 0x152c00d85610a5e 0x23162b088c4896f)) (q (w 0x1e404c80f7050d 0x26611880f30302 0xa5c04c85290e15 0x23141b48889005e) (w 0xf642b2823081e7 0x8fc11d80f307a2 0x1a8a079c54b118a 0x152c46280f30742))))) (q (q (q (q (w 0x12ec36540f3847e 0x152c297809901ef 0xc044b74099805e 0xa5c04c85630ac2) (w 0x8fc11d8369005e 0x21409a89468133 0x35441246a38a96 0x2641e883d9096e)) (q (w 0x1f40e1854b076a 0x8fc11d86a30302 0x25f204cc23d01e6 0x26611f80990742) (w 0xda206ac13501a9 0xf6428140f38756 0x127c15b41358b1e 0x21420e1c2e105b6))) (q (q (w 0x3dc29743b59292 0x4d61e8813481ef 0xf441ea84030a96 0x8e40158972896f) (w 0x4ec09e81130efa 0x12dc0408135026e 0x8c209ac54b0aca 0xd541e8856501ee)) (q (w 0x3de2a583d9026a 0x4d6316848b0c39 0x1d740c3840311ed 0x209225bc54b049e) (w 0x674435803d007e 0xd641ab84b70326 0x1b2a25bc54b0a56 0x64c04c811d03c6)))) (q (q (q (w 0xed40d1409981ee 0xe8414e82970132 0x152c25b836906ca 0x26611f823d01ee) (w 0x1ed4413802f0311 0xda42b885650e0e 0x2641aa818981ee 0x254c01583068133)) (q (w 0x62c03088f30d3a 0x1d7437c8189104e 0x159412782510f6a 0x152c2b88099133a) (w 0x18611f823d01ee 0x209c04cc1950515 0x15943da81890342 0x1444b840f78ae2))) (q (q (w 0x18607b80608313 0x1b0a04cc1a10131 0x121a07bc6c10f06 0xc1e2a3818b89ca) (w 0x1521dac4a10fcd 0x1d1c15f82ad035e 0x22ac05b823306a2 0x36c06f82830046)) (q (w 0xfbc29b82690182 0x17a42db841504aa 0x18242d185c10b5e 0x21a443685bb0bbe) (w 0x4be0ab8411025e 0x2dc05380a50a41 0x29606d80df0046 0xddc1ba80c510a9))))))))) (q (q (q (q (q (q (q (q (w 0xbcc17f84d084d3 0x11fe2a3847e8507 0x7a2250c80d0c81 0x182a25bc1d70412) (w 0xfec49a44d18df2 0x16be1f2837a8a07 0x14ba351c35506c9 0x156444a475d8ace)) (q (w 0x1bbc29d80e28ab3 0x203648e823481c7 0x2602413c5bd04ad 0x2c431e48518ace) (w 0x2382434c193033a 0x1274300823303ee 0x12544844895835e 0xdf61be82b29213))) (q (q (w 0x1ca2481c4e51205 0x8c2394c29d052e 0x1ca41b5848507a6 0x4ac06342318732) (w 0xb1a063c233045e 0x16dc19b859d0092 0xe1a242c7dd0eee 0x8d21aec35d019a)) (q (w 0x1e0c376491d82e6 0x64c31e80cd0f26 0xd541b3828f12f2 0xd9c14d86eb0d62) (w 0x48c30a40cd8722 0x1d6c116809503ee 0xf7405c8411081e 0x1b1c3b28387035e)))) (q (q (q (w 0x38c47785710a92 0x71431986ed056a 0x1b8424d83910812 0x1024462880c81c7) (w 0x12b406680e30a9a 0xefc1ec83d11092 0x33611f839106ca 0x222a071c5471189)) (q (w 0x11d41f38511066e 0x267c3ee87eb0586 0xa6c37082a902a2 0x1bb424981af0f1e) (w 0xa3c42484ad01c6 0xd941b383d907a2 0x1b1c31986e30dba 0x48e373853700c2))) (q (q (w 0x8cc0fb80c30909 0x147422384450a22 0x267c3f5847507ce 0x14dc0d782a902a2) (w 0x112448a41518936 0x158c1b4852f01ce 0x11162a3839d07a2 0xda418d80e70239)) (q (w 0x13e425f448587b2 0x20540fd858700fe 0x21242b0844d09d6 0x1bb424284450a8e) (w 0xe7437082b302a2 0x8d403086c70246 0x1b7406686e70a6e 0x10240e286330dc6))))) (q (q (q (q (w 0x48e0c281a2819b 0xd640c9819d0c79 0x20ba066c0cd0d62 0x264a222c45b11a6) (w 0x12161b2836905aa 0x102406688690d61 0x105404b81cc819b 0x1c82288c1550096)) (q (w 0x18b230ac5690ace 0x1bb23c7c19d0326 0x18434847dd84aa 0x20363a086ed04aa) (w 0x21a620480b10d85 0x21a4445c78f0d85 0x14cc11a82550d22 0x1bb4204880d0ae2))) (q (q (w 0x1ce412a83ce901b 0x203611d86ed101a 0x161a434c2150d85 0x156442748d38a92) (w 0x1c1432985930e82 0x16fe0f685be922b 0x59c29389171329 0x1fc41b284330662)) (q (w 0xd1c1cc85970efe 0x155c3d087408eff 0x15943d049478aaa 0xf4c1e687208f43) (w 0x2526127836503ae 0x25be30a83d30f89 0x50605f814101b5 0xe4c1aa896f1291)))) (q (q (q (w 0x179c0d588dc9293 0x87a4b7c2ad10aa 0x25bc1bc851f06a2 0x5043e180dd008a) (w 0x87e060853910ee 0x1d120a5c14b1041 0x2fc06d8779024a 0x208640b86c2824b)) (q (w 0x9ec21c83f9041d 0x25be1c983470b2e 0x7224a4c9490d85 0x1d8402880df0456) (w 0x19d409f89490e2e 0x1b6412186ab048a 0x34c1c14949901a 0x185415a83f904a2))) (q (q (w 0x9ec45a896f041e 0x203432a838d1292 0xe0a45ac597048a 0x14406f80b9071a) (w 0x20ba4a4c2b50e2e 0x14244b7c3bf0982 0x9d44a48347105a 0x91433a8821027e)) (q (w 0xf742cb82430d56 0x22d42bd84d30fd2 0x203436c8539128e 0x77a3d0c7a10e82) (w 0x205c1078503030e 0x165c32a833104f6 0x1b0a281c7410d96 0x1d04365850303a6)))))) (q (q (q (q (q (w 0x8c430a892c8a07 0x1c5c3bf880107a6 0x4fc19880df00a2 0x140c2b885531042) (w 0x19543d087330182 0x90c35582450cea 0x1c82118c80d0db2 0x1b0a198c4b51002)) (q (w 0x20bc3a086cb03ca 0x79c3c741e58982 0x79c22f828283cf 0xf2c348835706d2) (w 0xcc4118873903ca 0x1b0a0f2c4b50e42 0xcf20f2c1e5099e 0x168402882330436))) (q (q (w 0xf9c0a580df0166 0x152439980c110f6 0x1c1432985650b12 0xf740a788b10e4e) (w 0x1f4042817c83cf 0x85413d850909de 0xcd40f3807d8d86 0x53c1e588d1082a)) (q (w 0x1ce412186ab0d22 0x14e412286750462 0xbd40f2880d0db2 0x1f34284417d8606) (w 0x1b0c032821503d2 0x105210dc2f5066a 0xa0e11887390e4a 0x1fd41b4829f0955)))) (q (q (q (w 0x90c14183bf06aa 0xc3c3f1428382fa 0xa0c0fc83110682 0x1ce41f287330436) (w 0xbd40f282450462 0x83a10dc74102fa 0xc4418a82750232 0x46617a81f90a0a)) (q (w 0xcd427f88090825 0x7e4434850883f3 0x86c48284d30232 0x14e411887390caa) (w 0x5f40f2880d0db2 0x4542c541198e82 0x43c47a81fd0a92 0x4fc0af864102da))) (q (q (w 0x10ac2b286cb0426 0x1954179817d0232 0x83a08ac2310e72 0x185432a825101e2) (w 0x190413d4119822a 0x45430a8655125a 0x1be439041198232 0x1f208cc1150232)) (q (w 0x53c20a83350ae2 0x1ce434883cb0cea 0x83c242871680fb 0x200407e83b9066e) (w 0x1f43a0821303ce 0x53c20a86550e42 0x19d434888d10796 0x1b0a03ec7390a72))))) (q (q (q (q (w 0x185403e80fd8ffe 0x1aac0f281150232 0x8c440686d90486 0x185407e407d848a) (w 0x5542d440fd85ea 0xbf417683c7082a 0x136c30b83e107d2 0x156c1e0856e822b)) (q (w 0x5f60cf873c8233 0x12c04b888d0af5 0x5f4261891505fa 0xc241f083e90d86) (w 0x1c1432984150822 0x1d042ab82430d56 0x8c439c807d0b26 0x1b6429c82450cea))) (q (q (w 0x209c2db417d901a 0x5f40a78155028e 0x1ce413587270ca6 0x5f612286750462) (w 0x98c0d5889b0af5 0x155c12186ab02fa 0x14e403e85930e82 0x18520bec80d0db2)) (q (w 0x1a420f2c5290532 0x1054390814f01f2 0x1f3428383350682 0x1cf40f2824f04a2) (w 0x5f424484990ec2 0x3f413b82430d56 0x8c439c807d0b26 0x15b426082450cea)))) (q (q (q (w 0x61c295824e82fb 0x3d418d862d06d2 0x1be401581170e42 0xefc1e58691023a) (w 0x8c439c817d105e 0x164c3a080fd04f2 0x80c3bb407d80fa 0x262448e888a81fb)) (q (w 0x1bb412a86910d86 0x203436c853900fa 0x1f43ee417d8812 0x5f41e7873880fb) (w 0xac495407d80fa 0x5f6179891901f2 0x7961aa839106c9 0x12840e9810f03d1))) (q (q (w 0x152420041e78c82 0xf643ce861283f3 0x7f600b800f002a 0x7f430988790f39) (w 0x54468862504a2 0xf942918017001e 0xf401f88250cb2 0xe8431885510c92)) (q (w 0x5c0078015003e 0x7f606b86310aa2 0x1be418083d906c9 0x23443128613100a) (w 0x7c1f2852703fa 0x196400b800f002a 0x192401e803f104a 0x8d20fec6310aa2))))))) (q (q (q (q (q (q (w 0x20940fe86210482 0x18c4298803d007e 0x86e11f862083fb 0x5c007801512bd) (w 0x18fc14781888463 0xf543b8839906d2 0x8f431484930462 0x5c00780150c7a)) (q (w 0x86c2a7807d0a4e 0x7f411d85510c92 0xfc01e82390c62 0xd5c18041898c62) (w 0x1e0c0c5865483fb 0x10401f819f0ca2 0xa3c29389970317 0x86e3ca836b06ca))) (q (q (w 0x4444cb89130601 0x5fc10d83d907a2 0xf40758245046a 0x14e404080790076) (w 0xd341b2417f8312 0x30406d840d06ee 0x86e1df81890a72 0x1dbc2a485810f21)) (q (w 0x8c6020803d0706 0x186c13ac5930b11 0xd941a6837707ca 0xefc00b800f002a) (w 0x3c00a801f04ef 0x2042018649002e 0x192406080790302 0x5fc4c582310102)))) (q (q (q (w 0x6060c48539002e 0x138408e831b0601 0xdac12e861b0b1e 0xf2c13b86250c7a) (w 0x30404084030302 0x14e41df82310c92 0x7c0c4817f1316 0x1e2400b800f002a)) (q (w 0xefc3f84181877e 0x170c1e580b684ef 0x103406f8023001a 0x1f5446082210446) (w 0x624060863b0062 0x3c00a801f0c92 0x149c1b24279802e 0x86c13b82790302))) (q (q (w 0x7c1df82310c92 0x5fc4c5800f002a 0x6bc3144181802e 0x6242a3807d0486) (w 0x4043dc87888437 0x5408182510463 0xaa403e42778102 0xbe422e863f0906)) (q (w 0x1d1c0c582430346 0xd94147834d0a4e 0x5c007879506d6 0x62e0c48041007e) (w 0xf4418084031269 0x9dc312818b07b2 0x262c1b6800f002a 0x62e040801702fe))))) (q (q (q (q (w 0x11b418084ad05f9 0x8cc45083b107b2 0xd3c128862506ca 0x53c1a6851f0a2e) (w 0x98c3b6840f06ee 0xf944c385af04ca 0x18ec018818b0cb2 0x14e40078015003e)) (q (w 0x262c0c480c10302 0x10520c5c01702fe 0x8c2cf427782aa 0x5542ee80db01be) (w 0x190c01887b704ce 0x62c31a42798c76 0x62412c812e8317 0x9cc0f685b6825f))) (q (q (w 0x244097822d02a6 0x104420a802307be 0x96c3b680db01be 0xc4060818b02ae) (w 0x5400f863b0c86 0x5c0bf898b001e 0x4be0c081890a72 0x160420283ab022d)) (q (w 0x10401e876e8317 0x96c2a4818a84b7 0x104409f814f0c4a 0x4bc324838307ba) (w 0x7c0408041007a 0x5fc4c5800f002a 0xc02097c181002e 0x4bc2b385691166)))) (q (q (q (w 0x1f42368232825f 0x134c1bb82d30a3e 0x196445083e50b5e 0x14a429185550aca) (w 0x5fe0c480c1007e 0x246c49784a30c51 0x11b4269865510aa 0x147c28b82331142)) (q (w 0x16bc1bb826304ca 0x62406083e5130e 0xb5c07941818572 0x2042c7891b0806) (w 0x1954079c4e50a8e 0x5543c2425b825e 0x1b4401185ac84e7 0xa0e31d80310ef2))) (q (q (w 0xb4e22c819b0ca1 0x9c16942d7804a 0xa0c3d182d701ba 0x6bc0d8862904e6) (w 0xdb41bd825b08ce 0x5fc0c0861b0572 0x3c00a801f025e 0xd4428d834d002e)) (q (w 0x1f54060823303e6 0x96e0c485390a3e 0x16ec2ef815704cd 0x99e32181f30062) (w 0x37c01185a100a9 0x16d42d5826701b6 0x62431d86430062 0x3cc097426783e6)))))) (q (q (q (q (q (w 0x115418688ac81e7 0xa3c14d86510f5e 0x190c01888c706d2 0xa0e1df851b069a) (w 0xa0c09a829b06d1 0xefc079807d0362 0x37c0118091082a 0xdbc133815501b6)) (q (w 0x1f54119825b07ce 0xdb41a6851f06a2 0x60430d82b90182 0x5400f812f02fe) (w 0x62429c8017001e 0x4d40cd862881e7 0x5c00780150926 0x23841af413588c6))) (q (q (w 0x190c119875b03ee 0x540c485390c76 0x131c1a081fc8363 0x10541df846106d2) (w 0x1d7c16e81550122 0x6bc31482d7094e 0xa6c0d881f308d6 0xae4020803b0c86)) (q (w 0x1d1c09a837707ce 0x3c00a801f01e6 0x304097836d0742 0x5c4c581890a72) (w 0x162427b858e8363 0x10401d82dd1332 0xa3c2b5845483fb 0x10541df84a903fa)))) (q (q (q (w 0x1d7c29081550122 0x62432181f3044e 0x7f6314843f0572 0x36c20a810b0149) (w 0x514052c0910b86 0x7dc3d1800d04f2 0x146411082231156 0xb5c0fe82330eb6)) (q (w 0x194444a843f0c52 0x190c01881350362 0x5fc0c0861b0c76 0x3cc1bb83e707ba) (w 0x304097836d0742 0x7c0c485391316 0x42e00b800f002a 0x19542a384e50b1d))) (q (q (w 0x5fc0c0861b0216 0xe84079837707ba 0x262c060812f06da 0x5400f81890a72) (w 0x2042085c017001e 0x5160c4863b0c86 0x6cc32a84a311fd 0x6c60c48041007e)) (q (w 0x7f615685ed0369 0x1e8c00681550149 0x6c40fe813505ae 0x88411181450c52) (w 0x1f5411685190a3a 0xae431d80310216 0xf9c3a381810c36 0xdb41d080f306ee))))) (q (q (q (q (w 0x14e44c580c1025e 0x3c00a801f0312 0x6bc42a40a5802e 0x14e43ea823303e6) (w 0x78c49f410b8182 0x2494365830103be 0x53c31a8625126a 0x29406f813f02ae)) (q (w 0x5fc079837707ba 0x60430d80c10106 0x262c097836d0742 0x540c48539003e) (w 0x4ba052c017001e 0x3ce0528649071e 0x164c183852911a5 0x15341c5818b09ca))) (q (q (w 0x90c31481af0caa 0x204020803f007a 0x55c31a813f0312 0x5c00f814f0c4a) (w 0x19241aa800f002a 0x62429c8233026b 0x51600b898b014a 0xf6408e831b0fc5)) (q (w 0x18a409a81c882ff 0x18d405282430b1a 0x3c00a801f02ae 0x36407980171316) (w 0x36600b898b028a 0x22943dd85bf0391 0xb1419d80f380a2 0x14444181358592)))) (q (q (q (w 0xa940cd86290b1a 0x5400f87e3051e 0x62400b898b001e 0x1924097838f0c7e) (w 0x19420a2c2f3014a 0x126c24b818186be 0x1e441c5418b802a 0x5141e887b90756)) (q (w 0x540408041007a 0x516052864906aa 0x18a40d8c0511069 0x1f40c581f38486) (w 0x10441ee838b0a9a 0xd54020803d077e 0x1924097838f0c7e 0x7c0c4898b014a))) (q (q (w 0x7f600b800f002a 0x153403e81b10331 0x96e0c58189002a 0x540d887830301) (w 0x19420c0c18b0312 0x13943f684870f32 0x1f8c14781810caa 0x62c12d838b080a)) (q (w 0x204020803f007a 0x4bc1c7863f06aa 0x5c4c580a50c92 0x51406c81fd83fa) (w 0x8940c8824881b3 0x3640a2c0150312 0x1d3c26b857a81b3 0xcec19b87a310ea)))))))) (q (q (q (q (q (q (q (w 0x170c05b814f082a 0x3c00a88ab001a 0x18ec3218031002e 0x62411182210a32) (w 0x96e01381808323 0x170c20588ed016d 0xc412d800d0322 0x88429c898b0c76)) (q (w 0xf840c480d90446 0x3c00a801f07d2 0xe2c2a6807d002e 0x1041ee803d06aa) (w 0x1924097838f0c7e 0x13643d1400d814a 0x8a4023804d0af6 0x3c00a80db01c2))) (q (q (w 0x88c1108519002e 0x7cc31a41918312 0x1244006819102ae 0xe2c31f854d00fa) (w 0xf741f48355071e 0x5400f8041007a 0x5c4c5812f001e 0x36405286490a72)) (q (w 0xe3c31f400d8312 0x1bd20c8c0dd008e 0xe3c31f818b0302 0x1e8c0c88023004e) (w 0x15f4132822904e6 0x5400f800d1262 0x5c4c5812f001e 0x146405286490a72)))) (q (q (q (w 0x62406c82230442 0x4fc0bf8300801b 0x51436581fd0976 0xf741fe88d10c4a) (w 0xd541c7838b0a5e 0x3430d85490aca 0xf44c580a50c92 0x3c00a801f0082)) (q (w 0x914006c12f002e 0xf441ec8300814b 0xc04032899681b3 0x36408e811701f2) (w 0x19540fd80e712be 0x190c018862902a2 0x18fc020803f0c76 0x4bc1c88649073a))) (q (q (w 0x7c31e800d046a 0x29400b800f002a 0x3412381890a72 0x71c04781c8801b) (w 0xe0c1968790811f 0x26741aa838d0dca 0x34020803d002a 0x133c10a8508814b)) (q (w 0xc040ef85970686 0x93412884bd0ad2 0x47206cc083002e 0xc041ea81710de6) (w 0x14ac1dd85670202 0x19a080c081002a 0x5c408e81e31052 0x1e400b800f07aa))))) (q (q (q (q (w 0x14408540678106 0xdec0a580df0a3e 0x5dc4c580c106ee 0x3429c8017027e) (w 0x18a440b80798312 0x18943a981df032e 0x364080824f00ce 0x1fa42bc826509a6)) (q (w 0x3c00a86590aae 0x340c48539002e 0x29432480830102 0x1d6c05f898a81b3) (w 0x6bc249817700f2 0x134c314807d102e 0x16242c581970a8e 0x84c3a9832d03be))) (q (q (w 0x20c04085650d96 0x165405286490312 0x5400b8625001a 0x20dc3144079801e) (w 0x5c12282431316 0x19240c485390312 0x1e406c4083814a 0x21040fd872c80f3)) (q (w 0xda410d8655005a 0x5c408e83990106 0xfc03c877107aa 0xd3406c85950082) (w 0x14e41bb851f0466 0x34122898b0182 0x2943248189002e 0x3740928894807f)))) (q (q (q (w 0x18ec3218031043e 0xc60c480c10a72 0xf341e987530601 0x165c1cc83470866) (w 0x42406f80510c7e 0x67c31486510062 0xfc1ee8613032e 0x262c05286490182)) (q (w 0x2040c4800d048a 0x3c00a80170c4a 0x40412740318c6a 0x18d40b8811700ce) (w 0xc6006803107aa 0xc406b826b0289 0x20400a82308063 0xfc3f88250807f))) (q (q (w 0xec01e80eb02d6 0xc4310800d0736 0xf341e983008083 0x3c30989130082) (w 0x5ac01f8015002e 0xe6c01d803d01d6 0x3600680310c42 0xad2007c56511a5)) (q (w 0x118c15b401588c6 0xc6224807c802f 0x114201dc44d00f9 0x11ec03e403d88c6) (w 0x10623b807c807f 0x1f2033c4e500f9 0x120403e40798906 0x20e243807c8103)))))) (q (q (q (q (q (w 0x1f2052c49f00f9 0x118c25540d98a9e 0x4962a6807c8203 0x1f2097c54700f9) (w 0x113c03e414588f2 0x60626f807c82ff 0x1f20c4c4eb00f9 0xac403e418b89ce)) (q (w 0x6ee0dd807c8323 0x1f20efc79300f9 0x1f9403e41f38fce 0x7f6405807c83f7) (w 0x1f210dc81500f9 0x1fb403e41bd837a 0x8c6472807c843f 0x1f212dc8e900f9))) (q (q (w 0x20f403e421d843a 0x9e63fb807c84cf 0x1f2141c32300f9 0x1c2c03e42b189da) (w 0xade1c4807c856b 0x1f20dfc1bf00f9 0x6dc03e42d392a6 0x6e60dc807c836f)) (q (w 0x3da16bc47f00f9 0x231403e40f788c6 0xbe6183807c85bb 0x1f2071c0e300f9) (w 0x240c03e4301876a 0x63e231818e80fb 0x3414388eb12bd 0x7c0ab876c860f)))) (q (q (q (w 0x189434e83bf07aa 0x3f2186c00d04aa 0x66430e88a50ab2 0xf84184833b033e) (w 0x104420a86110c26 0xefc1c7882f0292 0x7c0ab869d06ce 0x178413e8287060e)) (q (w 0xc3431c828b0c0a 0x262430940fd801a 0xa2c38380d704d6 0x3f430d800d051a) (w 0x9f61c7838081fb 0xa361f485cb0821 0x19f2183c05f0d8d 0x174044430d931a))) (q (q (w 0x11f418f81d30496 0x3418880f10222 0x446155886e80bb 0x83a044c00d0111) (w 0x34199420f801a 0xc6e006842a862b 0xbc218fc00d0df9 0x3410442f1801a)) (q (w 0xa2e006828a8413 0xa1a17dc00d05f5 0x3435a4287801a 0xcb6006886a8647) (w 0x2402198c00d0c81 0x340104333801a 0x58e00681628043 0xb4a1a8c00d0d39))))) (q (q (q (q (w 0x3404342d3801a 0xd7e00688c8810f 0x12821b7c00d0e51 0x3404c4383801a) (w 0xe2600684b68133 0x7e20f3c00d03cd 0x2f406e400d801a 0x1b2c0c78706817b)) (q (w 0xe2e191825083f3 0xd721dac38f03bd 0xd6c396435d8322 0xee6295858686b7) (w 0x1afc34180b1003d 0x133c26488428163 0xeee35f81e70706 0x321e7c1970d7d))) (q (q (w 0x134400f400d922e 0x19435f868300c6 0x78410444018d7e 0x7c45787d283c3) (w 0x1afc341819d0802 0x15dc2c5873a8413 0x147c269837707ba 0x30424e82330eb6)) (q (w 0x6bc29a848f0e5e 0x100633883cf0d4e 0xd9c205c28f0f05 0x10041c783550857) (w 0x1802200c7370daa 0xf3c35383b909a6 0x112412282348893 0x1e0c14788db06ce)))) (q (q (q (w 0x14d436a8401073a 0x67405844018e6e 0x1ba435f82550d1a 0x8fc224c23b0163) (w 0x1eec36a44018802 0x1c4c1e786a700a2 0x112633884490802 0x1cbc1c8835504a5)) (q (w 0x112411f86d50f8e 0x1cdc1e786a70d7e 0x214a129c4010e26 0x1e1a15ec7bb057a) (w 0x94a200c4a50536 0x1334200425392b2 0x10ac39b44018d7e 0x10061c783550802))) (q (q (w 0x1c4c15ec2bd0f05 0xf3c35386d50802 0x11264ac87368857 0x124c0e4442b8856) (w 0x10ac477867100a2 0x1c4c1e786a7002a 0x218c06f444d8802 0x23bc33880510aa2)) (q (w 0x1c4c1e786a7002a 0x10ac22681a50802 0x1664030885a889b 0x94c226823b0dd2) (w 0x5421588ef0ce2 0x99444a40158802 0x6bc40780c10392 0x8ec12286d50ce2))))))) (q (q (q (q (q (q (w 0x1ba42c9873b0892 0x14d438f86ff04aa 0x94c1e786a70926 0xda200ac0150e5e) (w 0x7c1478359115e 0x1a340c9819d0f06 0x1cda00ac6bf002a 0x5635f8015033e)) (q (w 0x1afc26484cf0fa1 0x1afc10a83ba84a7 0x1afa1ddc6bf0eae 0x1c3c48344018eae) (w 0xe8403381450082 0x207c18880418a1a 0xd64305825311fa 0x6740c9801f1002))) (q (q (w 0xf3c353867100a2 0x8543898959002a 0x51620086bf027e 0x207c12683b107b5) (w 0x5140b1818b03a6 0xeec35f8215002a 0x10428441458802 0xd64267830f06ca)) (q (w 0x6740c9801f054a 0x1f8c028827b027e 0x541e786a70ce2 0x1afc10a871312b2) (w 0x1df2020c245028a 0x16141c880e510e6 0x19c097856511fa 0x14e400f823506b2)))) (q (q (q (w 0x64c11f86d5033a 0x1044ac80150d7e 0xd9a020c0410162 0x4bc03e41458596) (w 0x2c20b1c01500fb 0x58c39d8533046a 0xd0440087d082c7 0x1114260850d090a)) (q (w 0xa0c0ce801f06b2 0xf3c4ac88030e6e 0x1cec0c98215014a 0x58c35f80150082) (w 0x5161688144846b 0x4bc1dc821d03fa 0x58c10a823500ce 0x5435f8041014a))) (q (q (w 0x19c3fe83648083 0xda20b1c015025e 0x1f440b182d50ffa 0x51415a821b0a52) (w 0x29409780670682 0x244415a4145802a 0x86e1ff895a82c7 0x130426481631112)) (q (w 0x1cdc35f81450a0e 0x19c1e789591006 0x164c3748015014a 0x38c10d41458082) (w 0x164c37480151112 0x4ec3be41638082 0x8dc4a8858f003e 0xad404085290382))))) (q (q (q (q (w 0x82c18a850102c6 0x4bc03383cf028a 0x1040c98015014a 0xd644b041458d7e) (w 0x51635f8193028a 0x2c602085930161 0x3943be88730b1d 0xd6447e85650722)) (q (w 0x2c40c9819d003e 0x1afc033812f028a 0x1662058c959002a 0x5160588041048a) (w 0xa9c04184f500f1 0x58e22c82c5087a 0x174c157881d040d 0xa4c2d3859f0bde))) (q (q (w 0xe841b6812502c6 0x23f40d281ed034e 0x2841ac88a50392 0x1bfc325819d003e) (w 0x200c1358737002a 0x8ec36a819312b2 0x1afc02080b10b32 0x1a9c0a2867100a2)) (q (w 0x9420b1c713079e 0xe3c13c85810a52 0x14cc2ab819104fa 0x540b180a50e76) (w 0x64c0ce801f06b2 0x20620e0c6bf0162 0x82e2bd857904c6 0xbb440c834f04d1)))) (q (q (q (w 0x3040a5820b113a 0x1cbc09281c08437 0x111426184c50436 0x1a3400f82b906b2) (w 0x1b54104819d02c6 0x514338823b0326 0x1cec2cc85570a66 0x1bfc32580410162)) (q (w 0x1cdc00a86a70d7e 0x561e789591006 0x7e193832b08dd 0x4fc0a7831b0d0d) (w 0x10619483250826 0x2c6194832706e9 0x7a0a2c35506d1 0x21fa0b1c3750a36))) (q (q (w 0x219439541c18936 0x6c00986048413 0x3c439421d803a 0x201c2b2825109d2) (w 0xc6c0b885930662 0x8de1cc8014846b 0x520b8c1710029 0xe6c00a42538b2a)) (q (w 0xb2e211801484f3 0x52168c5970029 0x5bc00a42d5882e 0x5ae0b5801482df) (w 0x52188c3d50029 0xf4c00a431b8b22 0xd0e1a18014869f 0x521ccc3f70029)))))) (q (q (q (q (w 0xfd400a439b87e6 0xeee1fd80148773 0x521e7c3f90029 0x106c00a43d38832) (w 0xd1e1a3801487ab 0x521f9c42d0029 0x108400a43f5885e 0xfe6214801487ef)) (q (w 0x521fdc41d0029 0xe7c00a43ff884e 0xe4e1c98014873f 0x521cac3950029) (w 0xe3400a44018862 0x105e20f8014871b 0x520bbc1770029 0xf3400a4419884a))) (q (q (w 0xfc61f88014879b 0x520b3c1670029 0x58400a416582ca 0x5e60bc801482c3) (w 0x520bac1750029 0x10cc00a441b8876 0x107e21a8014883b 0x52210c4370029)) (q (w 0x102420140158872 0x101620484048807 0xe821a5c4090695 0x10241ed43a18812) (w 0x1026204859887b7 0xd721a0c3410995 0x14f42d7435d872e 0xbbe2a082ee872f)))) (q (q (q (w 0x5f2093c53f024d 0x12540d8417d87a2 0x9a62a282688363 0x142a105c53f0415) (w 0x108e044820f0316 0xe7411b83d70cd5 0x109e1cc8646884b 0x1504194832702c5)) (q (w 0x107c04e841c82c7 0x10a60c8827c813b 0x10ae29b821f0411 0x10ae215849102c5) (w 0x1a82216c49702c5 0x1cac02886cf0372 0xdec43282c70182 0x10ac3918497085a))) (q (q (w 0x19ac38682b30a6e 0xe3413c82370e36 0x10ae1948327064a 0xdd4161834d0ee5) (w 0x10be1948327064a 0x1072218c42b092e 0x8221a1c343069e 0x1a8c1e6821d1126)) (w 0x1bc2188647024a 0xb9c171807500e6 0x1c8c215834305d2 0x4318e1a))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(6,77380661420849020255346832),(7,140754603065559),(9,128657491853445),(10,9445732883617782431840),(11,14362927207),(12,1794195),(13,128657491853459),(14,128657491853475),(15,531481937547378767),(16,923333042776555660),(22,125357748953229),(24,15369789542),(27,531481937547378695),(29,15772442726),(30,1053967672365301863),(31,131406874599526),(32,1148524014361763865),(33,8560262142083443769353),(41,9740061028098951421956),(42,9740205152083120300036),(43,905319193217540233),(46,66800715568068329194348677),(47,106115086336028),(48,17114259613),(51,17114718310),(59,14942214005766452543494),(60,9076843043636752203878),(61,172881056634402425068398018199786461724678),(62,17181958246),(63,100067035119783),(64,1071984267951915110),(65,9076870065234516426854),(67,15369699529),(68,11678236816),(70,53332622319625),(71,57177356419089),(76,15369658514),(78,9445732885817342435424),(82,15638012006),(88,64877025181775),(94,391826912818913288),(99,688330328327437770552456183826),(100,10256777044239291965461),(101,10671562899),(102,864777446627999785),(105,100065961246871),(106,963858841145106578),(108,16577388646),(113,140203504844902),(118,1270067323734286354),(121,2109583546532046702843767485046800),(123,125355869134916),(126,729663412841750553),(128,1049464070926041191),(133,1764747920343815086853295607848976),(136,807172572763133256171920867363),(138,172881887584466242222178481758607906119686),(140,7248552027),(144,53332488216599),(145,1026915284316119172),(146,16577650790),(147,571991241227755547),(148,118209782194323),(151,17114783846),(154,17281931551883212722078903478113214472),(160,247715023881969684),(162,14765711556),(164,572010485164548127),(165,184663529318694929),(168,2089328375840758014932640925556742),(169,973056536625236998775969464324),(172,531485236082286662),(173,1582186419313723367543556622385158),(174,1947304459941199242945950717706246),(176,88521357631584),(177,57181517570127),(178,88521357598816),(179,106113677910112),(181,88521223381088),(183,88521223315552),(184,106113677893728),(185,17114046611),(186,88520954880096),(187,106113677860960),(188,106113677795424),(190,14698250397),(191,15235047526),(192,16040943718),(193,3615809563917187096611),(196,140203773485158),(197,16040452198),(198,53332622417941),(199,125359560679527),(200,118210990497894),(204,1196072),(216,463910897484898329),(218,10847144907794660253730),(219,9076870068531105128550),(220,1148526768912932966),(221,96218475946086),(222,1071967224515027046),(223,100617059221606),(224,360328107062009881),(225,7969957324525483360392),(239,7969961829224621981798),(240,106114751766685),(242,14765711513),(243,8707732494287625265309),(249,1148545463496523878),(252,1148543263399403623),(253,1148555358027145318),(254,9445881498006969516134),(260,17046618191),(261,21103969159436033373218885482261381126),(263,12953460894),(264,11879653534),(265,2089114),(267,1153049061714403473),(269,778599036777902433951268170354907534441932813767878582278),(270,128657491853391),(271,140203102093414),(278,34088551759894),(280,140754603163750),(282,17114341533),(283,14564270176),(297,141304358510688),(301,129207046316134),(307,8781695138458540515430),(308,252568180981081323446043262992),(313,436900842579345425),(314,1148555360443547841),(315,436899746758729745),(316,14563876960),(318,9076798001593970139334),(321,15772000358),(323,108312768168068),(324,109412279795844),(325,116009349562500),(326,4686022498754461663263),(330,1459208065542299652),(332,125909249663177),(336,120960776249477),(338,1026932878649892996),(341,179226167279687),(342,179227241021511),(343,179227241136199),(344,9408807862025627959398),(345,14362935495),(346,1148542163283918950),(347,140754603040870),(350,463926291855761449),(357,141302077005920),(360,17248559200),(361,9224196281908314898534),(362,122610379333728),(363,1148545463496261734),(366,1148553160681996390),(374,33551602663466231138893870),(375,463922444504809545),(376,112710814679172),(379,53332622811168),(380,1148542163082330214),(381,120407396073604),(382,18445188629502782599727253331441336326),(384,1148542163082354790),(387,100059853537308),(390,100066497314844),(392,14832345184),(393,1153052362061488304),(394,11879686302),(396,15906521293),(397,17249067104),(399,8191327264458147430550),(401,120407396147332),(406,1126035157645672580),(407,292185285143130405016711774231),(408,106114550341789),(409,14161354898),(412,14496800915),(414,1513254010118275088),(415,1513262256791060496),(416,1153052361860161737),(417,1153043564894724192),(419,14027399264),(421,941364485729419361),(423,14832738400),(424,120957151887492),(425,1787978535861379090),(429,9408893445813925765317),(430,9076766468696171503718),(431,13221773458),(439,128657491828933),(446,122610110759111),(449,869289846644121754),(452,8707921654817823629452),(453,137453651640452),(454,14564384864),(457,119311441666144),(458,119311441272928),(459,572010484829044758),(460,140202699579488),(461,140202699612256),(463,119310501748832),(464,977398780306587745),(467,14315110302044345597968),(471,4501428942933745917978),(474,968389382095683686),(476,122610244640864),(477,140202699120736),(481,572010485097168925),(484,1582208708279871308746537518120969),(486,14832853088),(487,122609976205408),(489,122610379268192),(490,122610378874976),(491,53331616079897),(493,995415378107793505),(497,436899747496984607),(503,12913288357382577635358),(504,122610245099616),(505,141301808504928),(506,119311038685280),(507,121510599204960),(508,121510061940832),(509,122610110832736),(511,141302076940384),(512,141301808111712),(513,1004422578033639521),(514,1144036915529629793),(515,1144036915530088606),(516,141304291393633),(517,13221290085),(523,122610110439520),(524,121510598811744),(525,9445723876418527690848),(526,9445732885817342951520),(527,9445732885817342558304),(528,9445732885816805687392),(529,77379812681441304382668902),(530,119310501142593),(531,42373665605458113640286044282482311184),(532,9076798001593970139238),(533,14563409999),(534,463926292795482185),(535,7969524921778999779401),(536,633894217077087888141856800847),(546,945825747984777317),(549,135255702675666),(568,2576158204948905274243567503949862),(582,463926292795432998),(590,463904850170945558),(601,633895425966095133300089233584),(602,1941739),(604,131403183644834),(621,1648378493627318318),(622,1648386740300103726),(625,9445795944457926213807),(647,4686026994657910317094),(648,3837359667075728220177),(649,866596112242180292797012377630),(658,140754603131115),(673,67103352950386161659338793),(684,7181475932),(697,9371936876480968237182),(703,69826371108926),(709,140754603065566),(717,14352044320389790793794),(718,14499438098204019703812),(719,14647012050793696116740),(720,1582191373794258791636246970105860),(721,14610172612439680614406),(722,14794766178158820032578),(723,15089733908562725355524),(724,15089787958356128956422),(728,3350793),(729,3219725),(730,14351918195407746891782),(731,14462598659850004201478),(732,1801489334743490578),(733,14794640053176776130566),(734,3219773),(736,3252501),(738,139648245416001),(739,3350807),(740,3219739),(743,1747431843080552464),(747,14499618272979467206722),(749,3350845),(754,3252549),(756,3252551),(757,3285319),(760,129208187396292),(761,16778633379),(762,14610298737421724516418),(763,328785314934104084),(764,15053020595190753755202),(767,3318097),(768,495452590638030889),(769,3285359),(770,89070240825423),(773,119860459053203),(774,14832345235),(776,900808995714924616),(777,94568872820868),(780,756693807639068712),(781,1144003375592931454),(782,1026909785281298532),(786,729668911339962396),(791,100063477383175),(796,963859390498111574),(798,864780198695960640),(802,819744202422255670),(803,529870376669163829950157144080),(806,9371851321282321858686),(819,729666712316706840),(822,15369339026),(833,11611168925),(836,1053962173263609884),(849,14765719767),(861,887266306565939208),(869,2089130),(879,1144042962843959422),(889,120960373596301),(891,945868633502228650),(892,1794205),(896,122060489244829),(897,1053962173263970376),(910,57181383401549),(918,128658230165701),(929,436899197472735261),(930,423386197889835030),(932,4058752127206357917737),(933,572022030372397118),(934,468414496642506769),(935,2150158270771006118228631549427716),(936,125355869667475),(938,125357748199465),(939,140750441783456),(940,53332622442525),(941,4058752127205888016406),(942,135255702651090),(945,14765719699),(946,1108007568621101254),(947,35667370430758769427669033),(948,1108007568621101206),(949,1004372544080232558),(950,572010485164728352),(954,14497275973),(955,2150158270771006118235229424582662),(957,10268180520),(958,10335994003),(960,124809335472324),(961,6913040452),(964,14765744344),(965,9371972910221762240575),(966,1026926275069509696),(970,15235514584),(971,16778649773),(972,124801549901892),(973,572024229395619902),(975,531454995149824019),(978,10537320595),(979,1026913080929976360),(980,9445881511201578803369),(981,67626945257540),(982,69825297104947),(984,140204243271899),(985,7248601189),(986,16778502291),(987,311984466314865308045613858822),(990,93468958580882),(991,463926290647744553),(992,6510313551),(993,328785314464317460),(994,1130524467179135177),(995,3800484190580187258921),(996,3578997135614385790996),(997,118207836004499),(999,1153051260939010159),(1002,391847256133091353),(1003,1582191373794443236556237485244420),(1004,1053962173935091798),(1005,1925274),(1007,14765711561),(1008,14430011545),(1012,69826907979838),(1013,531478088451285062),(1015,1053962173263708200),(1016,16846127320),(1017,1153052360249286801),(1018,118211258949789),(1020,9076793500193768792262),(1021,1076430138118160446),(1026,1925293),(1028,140750441807905),(1031,4685936913316762279977),(1033,35666890761363059643064389),(1036,2576128491667288936085706539925510),(1037,531485236149411907),(1041,1071986469458567338),(1043,26374307868),(1045,1582191373794258791633498526580740),(1047,8523710556),(1048,981878187859607698),(1049,57180040798225),(1052,981896880563921043),(1053,140203706269879),(1055,4685968438514153873433),(1058,128657491853484),(1059,33551602663442038795665414),(1060,1053962173263904832),(1061,468396903785242629),(1062,436871705521192977),(1063,2576128492272046993798200480104454),(1064,16846201029),(1065,463926291654434857),(1066,3763460089245669244944),(1067,2576128492272047016320048250077190),(1068,1053962173263822902),(1070,262470492148165809933201719312),(1071,119688341966159519812812806),(1072,1677885447),(1074,8523792463),(1075,292768063391211537),(1078,2147688455),(1080,468414496172720153),(1082,118479416146543790589607942),(1083,184663529318678545),(1085,3579060193705750372372),(1086,468400752277266437),(1088,3837251568591855493145),(1089,436879402505281544),(1090,220690126978818056),(1091,1819489437118480400),(1092,120960373563591),(1095,386269332112014665571836854288),(1096,250093812170447533423001124868),(1097,1153061708850094302),(1099,486447590608248900),(1100,33551602663466231138893873),(1102,61029875048489),(1103,4686004453566807679023),(1104,572024230268117079),(1105,4161200135),(1106,40135395975193),(1107,3837386668332997222408),(1108,391847256132993049),(1109,14499438109751106387972),(1110,262469585527588075253608267780),(1111,121507645989011),(1112,184665178854596613),(1113,16846094541),(1115,38387305919409498479984711),(1116,115462211403929),(1117,118211594494148),(1118,436884902143983641),(1119,35667370430758769427931209),(1121,118761350307973),(1125,2576170576490284032236265043787782),(1126,120960776331460),(1127,486445941139406916),(1128,53332622417945),(1130,21103644591356310488466182758950109190),(1131,14497235037),(1132,2150175607069896720337866078683142),(1133,16577659076),(1134,973056536625205464232729034756),(1135,391851654649405465),(1137,3209981194294838632456),(1139,1153061708313092311),(1142,53331682893845),(1144,120959769542809),(1145,117658147291287),(1147,77078245480477030331277474),(1148,572024229798092847),(1149,53331682893849),(1150,1026939476390772868),(1154,69826908110942),(1156,3800358068347996520473),(1157,2150185509078721673959301611405318),(1158,3837359656632179630088),(1159,436900845800628241),(1167,140199276650561),(1168,4685936917165052977193),(1169,212949262803023434589264822288),(1170,16779010205),(1171,999917878961954963),(1172,9224480048271821783237),(1173,8117486221324723634308),(1174,16779141295),(1175,436871705521209361),(1176,572024230804963375),(1177,140754603040990),(1179,120957017776285),(1180,1053967671761666148),(1181,69825498636350),(1182,1053962173263577112),(1184,274854729019128883985483579438),(1185,972888033719558289),(1186,941309501624582152),(1189,98531291680774055216578568),(1190,531476439183843350),(1191,1144031963566235676),(1192,1044949476249747589),(1194,33551455076002842580369454),(1195,69826908110910),(1198,139648446742593),(1201,318540521038896236604414160520461632536580),(1202,963840147165290563),(1203,990911776400056467),(1204,64877494984711),(1205,7379400247656378327068),(1206,3837359668175709741073),(1207,15906611327),(1208,3837386685926861209608),(1210,53332622581777),(1211,31435650401695414199042065),(1213,950324398870159430),(1214,125358822801608),(1217,237708971168674583382570696710),(1218,115462479839389),(1219,4685909891718998056985),(1220,105565331497112),(1223,1126029111002808452),(1224,2109620689871418346621655161290756),(1229,3984965149814424313933)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2297552,get4 s2297552 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2297552 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x224c03388e70439 0x14cc29b872b0c8e 0x1cc03784310a62 0xba417382e300ea) (w 0x822218c42b0686 0x60438d858b0a6e 0x10741e6821d04b6 0x10ac1a18431068e)) (q (w 0x10fc29a801e8863 0x10c639184310916 0x872219c53310c9 0x129420e85f1079a) (w 0x10ac1a183470536 0xf341b244318862 0x1c6a21bc357086b 0x4bc2a4849102c6))) (q (q (w 0x1cac21b821d1126 0x1c3421583430866 0x109c395442b8862 0x1cc03785330a6e) (w 0xba417382e300ea 0xc9c19281c0884f 0xacc0b1821e8863 0x219439583990e36)) (q (w 0x1a8424d82b9084e 0xd8a0b1c42b0336 0xa620cdc3ab0766 0x66c10e834f0f02) (w 0x8dc14d84a50be2 0xa640b1870c8533 0x8ec36741638856 0xca4193837b0182)))) (q (q (q (w 0x7e21f801e8533 0x7c0fe83150d71 0xd1c432872b0776 0x10ac21381630e46) (w 0xd8c217870c86c7 0xd8e38d842b084e 0x30439581b90d9d 0x10c4350837b10ca)) (q (w 0xdf4335870d085a 0x1c6c1b18279046e 0x58c3918329064e 0x8220dcc42b084e) (w 0x10ac21381b90732 0x96c1b782d88373 0xd1c11b83f10322 0x142c0e7808086c7))) (q (q (w 0x2241dc821c839f 0xa5c0e7818b0302 0x10ac4a182d905be 0x106a0e7c347046e) (w 0x66c09b821d069e 0x10ac02c82cf0112 0xeac3c44059846e 0x62c02c82e106de)) (q (w 0x73c1a382370856 0x1641b782e08337 0x142c108820d0772 0xd1c11b842b0336) (w 0xeec1044059839e 0x1640c0850b0422 0x122c350870d068e 0x6e42448499092e))))) (q (q (q (q (w 0x10ac21381630e46 0x38c018835a80b3 0xc6c395403186aa 0x87a02cc0590866) (w 0x1c3424880310566 0x219439582c30536 0xc94147829b0e1a 0xdd438d4031864e)) (q (w 0xefc1b4834d06aa 0xca41938325081e 0xc601880e380b2 0x23c20b1c7c100b1) (w 0x122c00f419b877e 0xf5c02086e2803f 0x106432872b00b2 0x104335819b02c5))) (q (q (w 0xd941a680b08083 0xad413382cd0e36 0x1c341df8067014a 0x2414161840f0e56) (w 0xcac1938325003e 0xc439180590652 0x6da058c0e3051e 0xd5c145836f0302)) (q (w 0x58e14e852706b2 0x90c1b284250dc5 0x1c340b187c1077e 0x126424b848b0d42) (w 0x1c8c02c80b10912 0xdba058c0e30062 0x4940c8825b0ff2 0x7c1c7879502c7)))) (q (q (q (w 0x38c05880310e46 0x1d8c1df87c08303 0x1b8a0cdc059073a 0x66c33583d70532) (w 0xa7400f817f0c0a 0x1640c0871b0082 0x7e05880310e46 0x125c071828f0585)) (q (w 0xc4391801f0e1a 0x1f0200fc327064a 0x1b3c030888f0796 0x7c29985390e56) (w 0xb8c03a807300de 0x7e02c82e905ce 0x7c2d140318fae 0x16600f85f48083))) (q (q (w 0x16d2037c01f1055 0x7c03b4073803e 0x1de00f85b680eb 0x16a2058c01f0b75) (w 0x7c2fc40e3803e 0x60600f85d682ff 0x166a0cdc01f0b49 0x7c3bb41b7803e)) (q (w 0x73e00f88748373 0x572104c01f10bd 0x7c3db415d803e 0x84600f88ac841b) (w 0x242a10ec01f0b41 0x7c0ad425b803e 0x99e00f889082b7 0x248a14bc01f1195)))))) (q (q (q (q (q (w 0x7c1e44299803e 0xa7600f88d48537 0x260a15ac01f1321 0x7c3a742c3803e) (w 0xb3e00f885c859b 0x4520a8c01f02a1 0xf3442c401f803e 0x1e0c0974115869e)) (q (w 0xa542f2805885bf 0x4941aa842885c3 0x24ac379811a85c7 0xba62f5860885cf) (w 0xd8a192c0d90a5d 0x4940c8827d014a 0xf3436f427d86aa 0x59c2114327869e))) (q (q (w 0xd7a194c2d102f2 0x183c26d432b830e 0xd8e0b8827a86b7 0x5e60b381790111) (w 0x1fa21bec3150a11 0x3043ad43b38a66 0x1fe21dcc1af0926 0x12ca1e4c1250322)) (q (w 0x1ea210cc4a90432 0xf3c00a43d78952 0x124445f43cf82ce 0x109618886928847) (w 0xa92213c1970d89 0x441b28369046e 0xe2626483888853 0x1a0c07a805d0c35)))) (q (q (q (w 0x7840f381128857 0x3e421586de8227 0x9340f1811283c3 0xeac380411383c2) (w 0x44c18e86df075a 0x74c01086de8227 0x4cc198810f01f2 0x44e08985730706)) (q (w 0x20e430d80630711 0x1a0c08982f505fe 0x99c11081828227 0x69c2ce41338b3e) (w 0x22ac0a9822f0176 0xc42f4811082a7 0xc606080bf0082 0x10636281130d25))) (q (q (w 0x19e2088c205114d 0x19e2089c1970e9a 0x19ec0898197040a 0x125c0cf868e8227) (w 0xda2089c67b0226 0x44c33f41838d76 0x7861f289748227 0xb220f3c3e512ee)) (q (w 0x17a41ad42679282 0x145c2ae8375055a 0xbfe1f2879b0afe 0x99a1adc095081d) (w 0x20424482ff011a 0x103c0d284d3054e 0x145c1ba846d05fa 0x3143d6822f03ea))))) (q (q (q (q (w 0x25942bf855d0e8a 0x1e6c2af88a306da 0x6d2046c3e50a72 0xb2414d80530006) (w 0xa5c2d585cd0616 0x234039807504d2 0x20417e8489081e 0x6940fa82a708da)) (q (w 0x1574269822f06ea 0x31406185170abe 0x1d143cd857f0f5a 0xdb429c88a312ca) (w 0x2282001c98707ca 0x11c2029c51508d2 0x14c1ba4081865e 0x8ca046c3e50a36))) (q (q (w 0x8a41bb40818102 0x7844b640c38a3e 0xd6c20840c587ca 0x786121865c836b) (w 0x1ea114c77b0cc6 0x156441781b5098a 0xe5c060815a84cf 0x135419e82ad0826)) (q (w 0x38c0dc85fb0bde 0x6e2134c3e500e6 0x4142578337075e 0x1d64487882f081e) (w 0x4162ab83e50796 0xcdc060894d0371 0x6d420784af02b6 0xf9429c882f0822)))) (q (q (q (w 0xc131826504ba 0xa5e41381ce82b7 0x241214dc2430cf1 0x235a17fc3e50a72) (w 0x3041bb815b069a 0x3343bd86630742 0x14e431986dd0cfe 0xae412e83e506da)) (q (w 0x1482185c00305fe 0xd941a682ef12aa 0x56c1df83c1078e 0xdb44b2857504c6) (w 0xf9400180c312d2 0x9141d082ff0a72 0x56e15c836d0616 0xdb44b281051209))) (q (q (w 0x14e40ad83e512d2 0x416001826304ca 0x234232846d0101 0x30c131826510aa) (w 0xc24417408187ca 0x17ec2078105067a 0x25a413181b500e6 0xc13283e50a72)) (q (w 0x2041bd408d8796 0x56e1f280c104e6 0x11b415688270bcd 0x17a402c42738466) (w 0x148402984b1055a 0xf1c1e0827306e2 0x41412e8081036a 0xdb44b28557011a))))))) (q (q (q (q (q (q (w 0xf9448280030186 0x33433f40538a72 0x6840ca86668103 0xf1c0f38268819b) (w 0x33433982670932 0x204122865b0f4a 0x1fac05c822b0452 0x24140ad8053072e)) (q (w 0xdb429c896512d2 0x994082808d04c6 0xe1f2800304ba 0x14e153897b1111) (w 0x15642b784c505d9 0x1d8c24c83bf113a 0x64c0cf86250d1e 0x19e44078279033a))) (q (q (w 0x15ec33d83eb048e 0x91433f825d0fd2 0x155c34080030a72 0x1424269820a811b) (w 0x1a3c1a384c50986 0x12c028819f0d0a 0x9ec33c813f01be 0x130416882150486)) (q (w 0x19fc2ab86230d02 0xfac1bb404b8182 0x1c7428d84410336 0x30429c849908ae) (w 0x3340cb8678819b 0x95c2ec819f0d1e 0x1a04001804b105e 0x20fa025c08d0cb6)))) (q (q (q (w 0x19ea066c263113a 0x262433d404b8096 0x234112804b04d6 0x23616883628097) (w 0x5c40468937041d 0xd1c20d408d8622 0x1be44b34105846e 0xd64145415b915e)) (q (w 0x5d40b2808883cf 0x5d61d5840282cb 0x19c05282b30105 0xe34351420b85ae) (w 0x4e609c83bc84cf 0x2b605680c106a5 0x1264134c0870d81 0xa9e09e840484e7))) (q (q (w 0xdac2c781750621 0x3c40c3835f0972 0x5d62b28251049e 0xd543fa82dd1089) (w 0xb5c0b9817485af 0x100c47b417582fa 0x94412780f1030e 0xc2e11b82ff8aca)) (q (w 0x5d60be82d702ea 0x93a16bc17d0615 0x1fc41b583590656 0x24ec188430b86ca) (w 0xcbe3d5879a8657 0x130428a87fb1045 0x9cc299845b08b2 0xd7c1b78199030e))))) (q (q (q (q (w 0xd941b58359051e 0x9ce0be80870d82 0xcac139893b046d 0x4f4202831086a7) (w 0x6440ef876504e6 0xd4c35e838f06aa 0x9ce0be81750d8a 0xcac35e877501ed)) (q (w 0xd6c205836a86b7 0xd5417f435b8d82 0xc4407b828f06ce 0x21c1ad86c50616) (w 0x1b12139c27302fa 0x1af449d838f05ae 0x9ce1398237071e 0xe3c16bc3530d79))) (q (q (w 0x12740b9819885ff 0x152c35780c1025e 0x197c13982ff0d8a 0xbfe1c786bd073a) (w 0xb7c09282d70d89 0x236c360828f01ee 0x9ce13982ff010e 0x5bc06a82d30491)) (q (w 0xcbc08e816b02e2 0xcac1b5828f005a 0x1adc360849706b6 0x1fc12740d58d7a) (w 0x1abc15e816b85f2 0xacc06a86c500c2 0xd641aa83330332 0x1b044be852d0a56)))) (q (q (q (w 0x184a06ac2730d6e 0x3540ca81a10672 0x1abc3e3816a81ab 0x1af436086b700c2) (w 0xccc295852d0566 0x96a0b5c3590332 0x6a429083790156 0x10fc3c182a909aa)) (q (w 0x1440e481a50106 0x15ec1f5865f09a6 0x24ec2ab87e904f2 0x1b1424b85370c56) (w 0x149c1ac819902d6 0x35435b852d069a 0x9cc15986bd0d82 0x1f540df86ae8157))) (q (q (w 0x23cc0b7865f0112 0x47413c851d01e2 0xcbc3c1845905ce 0xda4147802f005a) (w 0x1b0424b86bd0656 0xd7c4c242d38d6e 0xb740fd8173108a 0x7ee2b2817d025e)) (q (w 0x1a5446f82470cbd 0x1abc0fd87c70552 0x2ac16986c500c2 0x1adc36080d50d7a) (w 0x63c36540ab84e6 0x15942a481fb0a5e 0x215c13b418f86aa 0xa341f084d90372)))))) (q (q (q (q (q (w 0x155c3f4857b0986 0xa3c1488369077e 0x1acc31587830f66 0xec3ae42778a66) (w 0x3d444e819885a7 0x1fa42bd84c3003e 0xbc22d82e70aae 0x21141ec8369051e)) (q (w 0x14cc13b812505a6 0xe3432f818f0d8a 0x125c05583550722 0x5f4359862b0d82) (w 0x7e06a82730d6e 0xe84422837f0895 0xb9c072831107b2 0x184c1ac80f50efa))) (q (q (w 0x35400f81950342 0x1d9200fc17d04e6 0x2ae0c881df054e 0x4941c7836507a2) (w 0x63e18d823081ab 0xc2a0d0c2550cf5 0x9de1888273846e 0xd9c043828f01ed)) (q (w 0x3561aa838f01aa 0x124c26a80c50539 0x25441a081a2818b 0x12b405281bd108a) (w 0xcd402980c505fa 0xbdc20983bf0782 0x22841f2876d09a6 0x9dc20480d50d7a)))) (q (q (q (w 0x5f412f826104de 0x1b142998557003e 0x1ac4359862b00c2 0x8f435881a10d2a) (w 0x23e4287857e80a7 0x31626c81ad04be 0x35612a801f0cf5 0x3de33d87b50cd9)) (q (w 0x1ac406a826d1149 0x14c35b823f0cbe 0x14c11e869480a7 0x63e2b2818e80a7) (w 0x2aa0d6c38d1199 0x14a055c355071e 0x126c43840538476 0x14e42498766837b))) (q (q (w 0x8e01181c884ef 0xa761a783cd1089 0x19b2153c2d10d61 0x1abc00182790ec6) (w 0x54434a42d380a6 0x1abc359862b048e 0xf7417742d780a6 0x149c14f88451126)) (q (w 0xd941b58789069a 0x87c16b82790636 0xacc35e82d30d8a 0x8c210fc2b903ca) (w 0x1fc412386950f8e 0x14c35782790636 0x184a14fc1e50d7a 0x208c42282a1030a))))) (q (q (q (q (w 0x82c03f823109f2 0x1e543c4830103e6 0x14c3b187f106ca 0x48a150c12f00ce) (w 0x208c42283210056 0x82c27e84f900fe 0x14b41b0830103e6 0xae097806700a6)) (q (w 0xda4297828f0f31 0x1b04150812f0056 0xbc152402b8aca 0xbcc1ab83690247) (w 0xd7a015c2b30056 0x14ac1058369030a 0x4bc3a882310a52 0xc04294823083e7))) (q (q (w 0xb5c159802b03e6 0x79435e82b9053e 0xae10f86c1092e 0x914358825d01a9) (w 0x14c357802b0d8a 0x640ca86128057 0x26200cc2a30e5a 0x1af20cac36906b2)) (q (w 0x640ca4145828a 0xda418c81228033 0x15bc262817e8247 0x51c1f1417f8ab2) (w 0x96c02382c4832b 0x8bc15782210b3e 0x7d426c85e90f3e 0x98c1f0857b00b2)))) (q (q (q (w 0x125c29c8003109e 0x14411381c8808f 0x1abc1218695003e 0x1b1200fc67b00a6) (w 0xe3c35e8003046a 0x7ce02986af046e 0xa41a483550385 0x184c1af80891186)) (q (w 0x93c078818703b6 0x1834422856704a2 0xa60be830b07b2 0x33413280970585) (w 0xb240e68003107e 0xbe426980510d8a 0x1f1c18180830cbe 0x1adc15282b30056))) (q (q (w 0x1b0424c81850052 0x2640cc835f0d7a 0xd94293835906aa 0x1e5402986af0c56) (w 0xae1b5802f051e 0x14c358891f0491 0x9c01280e0805f 0xfa40984025852a)) (q (w 0x19b204cc0bf024e 0x33612a867b0c1a 0x642b3825501ed 0x5d40b54019819a) (w 0xd7c09781fb0fc2 0x66401781870f7e 0x159413687b5049e 0x9ac06a825d0d8a)))))))) (q (q (q (q (q (q (q (w 0x6436080530d5e 0x49405540198342 0x2ae09d8402805f 0x23c01840cd876e) (w 0x54c45581f70466 0x180442982ab0bce 0x35624c8539035e 0xbc09287f90fbd)) (q (w 0x352070c2b10322 0x8ca078c14f1162 0x6bc45480f78186 0x14e41eb81fd0d2a) (w 0xd1c00c86b105a2 0x49e02986af0182 0x83c0938789080d 0x10740b3817907ba))) (q (q (w 0x6435882d1020a 0x3da093c6bd068e 0x3de0d7849d07ba 0x4c600c82450d61) (w 0x2660a382650131 0x9a209dc019054d 0x197c07080f181e2 0x18ac01482450cf6)) (q (w 0xae400c86b10d66 0x14c357869506da 0x6412186b0828f 0x159c3da898e82a7) (w 0x1be446187f5108a 0x54c0a3416b86aa 0x1a5209dc13b028f 0x1acc315824301e2)))) (q (q (q (w 0x19ec1b682b90d5e 0x91406981df0cbe 0xd5402980190d62 0xa740bc810481e3) (w 0x4ec12781dd03b2 0x68a09dc0190d62 0x3c409d8243010e 0xd5400c86b11186)) (q (w 0x51c14e408784a2 0x15a42b388450f8a 0x21e1c7816b010e 0xdec061811f0215) (w 0xf74203814b0e8a 0xd1c10c80150d2a 0xae429c857105a2 0x24b40bc83cd046e))) (q (q (w 0x197c060829d0ace 0x1ac4188867b048a 0x1abc04386bd0032 0x3dc34a40c380a6) (w 0x94c1218933056e 0x197c06080c30d8a 0x1abc29c829d048a 0x1af400c86b100a6)) (q (w 0x49c32f40c3810e 0x21c00c86b1048a 0xa2061c0c3046e 0x21ec33d802983e6) (w 0x6435881310cbe 0x1af402986af0186 0xa435840f1810e 0x9dc15640298032))))) (q (q (q (q (w 0x22ac0fb83790bce 0x8cc106851d0a3e 0x2d41f3821d045a 0xa433d88d10166) (w 0x3041218695125e 0xc07881310cbe 0xae404386bd0186 0x1abc29c86b30c56)) (q (w 0xa600c86b100a6 0xcec043c21d0379 0x220c47d80b3016a 0x6f2061c0510f92) (w 0x2d408480df00de 0x173c0e5406f80a2 0x15f4498822b00e6 0xf741cc86c50aae))) (q (q (w 0x1af41aa838d063e 0x50406e80b90182 0x14424d862b00de 0x91432f80c30a72) (w 0xa435b80190d62 0x1be35980530d5e 0xfc409288511251 0xc7c0d8836712fa)) (q (w 0x30435e8355071a 0x30c037814b0172 0x1adc02986af0d66 0x1ac4122865f0052) (w 0x90c34a406f8032 0x19ec00c86b100de 0x1abc0d581bc80df 0x197c01486b700a6)))) (q (q (q (w 0x1ac41218695048a 0x209c03b40c38032 0x1bc00c81030c56 0xefc0a240f18186) (w 0x243420a80c1051e 0x3c40aa892f0676 0x197c028849b1106 0x1ac41218695048a)) (q (w 0x1adc02986af0032 0x24c0ae40f18052 0x1af406088e301be 0xc4401588a5071a) (w 0x14400f80c301e2 0x18ac12186950936 0x197c08180530d5e 0x1ac401486b7048a))) (q (q (w 0x104a00cc06f0032 0x19ba00fc415074a 0xe343b24029871a 0xb1c04a80de8057) (w 0x24c403d404d809a 0x85c00c4053836a 0x1ee10a801880df 0x9940e7821d11b9)) (q (w 0x6d403b40938a7e 0xfb42be40959262 0x59400a40c38a66 0xbc417d83da802b) (w 0x4c00d828881e3 0x67c00c40f7803a 0x561a380148217 0x6208fc53502b1)))))) (q (q (q (q (q (w 0x56c3334127899a 0x6432d8683033a 0x230c078413184aa 0x9f43ef838f01a2) (w 0x20ea078c355076a 0x1fcc00c413b80ce 0xd1c0528328828b 0x4c60988662828f)) (q (w 0x2ae3d880ab0b1d 0x52e2ab876b0a85 0x54e300810b0ce5 0x221a0acc38d0a85) (w 0x8c442407580ea 0x17bc2ce80e3008a 0x2fc0d882ab0bce 0x6bc01a81c703de))) (q (q (w 0x11d43a484470926 0x1e7c3ad881b04ee 0x54c0d784930a72 0x1d2011c1530772) (w 0xd40e3808f03de 0x1d240d7875b0256 0x144c20940bf8926 0x54c17482aa82a7)) (q (w 0x56e0888091009e 0xaac15f826d0395 0x38c30485ef02a6 0x124c137815b0162) (w 0x9740958035035e 0x1d6c29c847504b2 0x124c3a480bf035e 0x9c403983a68163)))) (q (q (q (w 0x5441b981c7040a 0x4ac05f82590162 0x206c23a8749006a 0x6bc24985390eb6) (w 0x1ce2498748806b 0x8a058c2a908e9 0x180439840bf848a 0x15c075412b8216)) (q (w 0x74c0b280150776 0x159400c80b9049e 0xe7c3c5831b0eb6 0x1cc30087150dd6) (w 0x4ac05880bf0216 0x6bc2498539044a 0x1cfa02bc0350046 0x14e40a5810b0c02))) (q (q (w 0x8c01a8057072a 0x8c1cc81588047 0x62011c03500ae 0x11ca02bc6930ae6) (w 0xd9a039c281050a 0x137408f40b1850e 0x18242f486030556 0x1b403583ef0c0e)) (q (w 0x1b60e9801880d7 0x6205fc1970031 0x24c11640eb8326 0x62049c92f043a) (w 0x133c00c412b833a 0x19603280188297 0x620a8c1e90031 0x18c00c415983aa))))) (q (q (q (q (w 0x56e0eb801880c7 0x620aec1e30031 0x201400c41658f2e 0x5d618a801882d7) (w 0x620bec6f70031 0x1d5c00c41858c16 0x64e2f98018830f 0x62010c0210031)) (q (w 0x17400c41979312 0x676141801880bb 0x620cfc9670031 0x3ac1af401986fa) (w 0x68e37c819e8343 0x25f20d8c12b03cd 0x6d609580eb03ce 0x4c0e1c0fd0ccd))) (q (q (w 0x3ac0d841cd8036 0x22e20e9c3690363 0x18f20eac28b050e 0x75e07582450256) (w 0x7320eac1d50c21 0x29c2dc41cd803a 0x10a4179819e814f 0x42c0d881d30342)) (q (w 0x1bbc4ae819f8622 0xae406a827c83b3 0x195c39a838d11fa 0x6720eec73f0e12) (w 0xd9c193828f0f06 0x14438c823706ca 0x22c40ee80c101be 0x1a4c0f3810b0e7e)))) (q (q (q (w 0x4ac21386ad033e 0x1e0c052419f81d6 0xf341b384b3051e 0x8dc09581e706ca) (w 0x8ec36d41dd868e 0x67e0ec819f03c7 0x126406a81af1095 0x10602086ee81ab)) (q (w 0x195c38c80d5005d 0x67c21386ad0e12 0x9c04341d98e6a 0x9c07982c4804f) (w 0x17dc19d80df0146 0x1cfc24c81d900a2 0x65420883df0216 0x1ab438483c1003e))) (q (q (w 0x7e1d1819f084e 0x9540e181290d25 0x8ec07586ef0256 0x10441ef873501ae) (w 0x67c00f86db0782 0x54c0968412803f 0x21342fb80db059e 0xb3a013c19b0c12)) (q (w 0x58c20a841100d6 0xe3c3ef8367077e 0x1cd41aa87090e32 0x21e09683ee80d7) (w 0x2dc14987831295 0x37c05180870eb2 0x17a4013806b00a2 0x66c30480590b82))))))) (q (q (q (q (q (q (w 0x1264384819f003e 0x74a013c4270d5a 0xefc07580a10c9a 0xb3c47d8415016e) (w 0x37c02880450e32 0x109c35680db125e 0x1ae38480590b82 0x3ac09587a50c35)) (q (w 0x1bba043c2550d26 0x30436d80870476 0x7c03580b9004e 0x42c39f401f833e) (w 0xefc0e9401f803e 0x130c44b8559051e 0x1ab4085873f0932 0x12644674027884e))) (q (q (w 0xc24182810b0e7e 0x109c35683c7082a 0x7e013801f033e 0x2512013c14d0849) (w 0xe340d6841b051e 0x21e05980bc80d7 0x4fc0a6802700ad 0x9c04686ee804f)) (q (w 0x42406e4057803e 0x78c377408d8182 0x1440358735011a 0x15c34981050e32) (w 0xb4439f8499027e 0x109c35680270dde 0x6d202bc01f0216 0x1440468735071a)))) (q (q (q (w 0x1b6c18886930572 0x1c6407581dc80d7 0x1cfc11d807b00d6 0x1ab401386ef05a2) (w 0x15c00f810b084e 0x55c0a78040804f 0x174200fc01f004e 0x114103803111ba)) (q (w 0x72404781c70066 0x6bc29c8073113a 0x214c32740278926 0x22c1a540318072) (w 0x7c403a850b0626 0x14448481011106 0x134c0d781c50572 0x9ac01a8031004e))) (q (q (w 0x1f403d801f0b26 0xc6085801f0b26 0xa62019c0650239 0x37c101836d0242) (w 0xae402888a50742 0x65c20a8225067a 0x9ac0ab80a10a22 0xefc09582570386)) (q (w 0x176c2fd80eb0cb6 0x12642ac817f036e 0xd3c1df83030d02 0xe60d88366806b) (w 0xf8434981f90275 0x65c0ab841107ba 0x1d2a020c0d70102 0xc1c29c8031052e))))) (q (q (q (q (w 0xd4020826b0476 0x12640d880390a22 0x35c22983170c46 0x1d201ac3bf069e) (w 0xcec0de88a503da 0x15e0ac86248083 0x494349804b0d15 0xd541da406b825e)) (q (w 0x1a2401a888880fb 0x14a42aa856900f2 0x29407888f304a2 0x22940d286850472) (w 0x9b40d8819d038e 0x19f406c823f0cb6 0x1e6085868f0932 0x2ac1c8835d12f9))) (q (q (w 0x63c0d8862504a2 0x1a4c095856500ce 0x894035825d0492 0x714085867f00f2) (w 0x3a4073809e80f3 0x11641a2828f0072 0x57421e86890112 0x93c297832300da)) (q (w 0x1894065817504a2 0xe44345408d8256 0x1a4c344804b1166 0x6c404685650ad2) (w 0x8940358249033a 0x42c3478499038a 0x29401f850680d7 0xd141258685064a)))) (q (q (q (w 0x694044817d037a 0x3ec11c81bf02ea 0x6c418c80d9015e 0x227426181b8807f) (w 0xecc2bd844507d6 0x1a2c4a786930186 0x94406885550aca 0x188c181803f0efa)) (q (w 0x42c34784990d02 0xe2a01fc1b110ce 0x189401f86890ad2 0x8fc32d819d0256) (w 0x19fc03c806b0cfa 0x1ae05f8678807f 0x1a1201fc0eb007e 0x1e0c15e828f1172))) (q (q (w 0x91c11f86790cfa 0x1e6085868f007e 0xf8434981f9032d 0x1e432d81570822) (w 0x42c01f83c10362 0x52403b408d8cfe 0x13142b681810a22 0x1ecc2ab88f90986)) (q (w 0x65c0fc86790d26 0x188c06b81b1017e 0x42c347848b0d02 0x1de046867f007e) (w 0x196c03cc1b100f1 0x1ecc01f407780ee 0x65a046c10b0d1e 0x6c40fc408f844a)))))) (q (q (q (q (q (w 0xfc06b808f0cfa 0x1ef204fc6930216 0xe341c2892700ae 0xf7440c868b0aa2) (w 0x1a0431188670afa 0x131426180770a6a 0x23e4085868f011a 0x196c04f803f0aae)) (q (w 0x19f411e86790cfe 0x4ac0d88079011e 0x1a2401a836480af 0xb0a055c4350147) (w 0x1a144b581c10226 0x2ac1c682370d16 0x6c402b826102d6 0x155c11e88f90cf2))) (q (q (w 0x196c047809f0cfa 0x188c04684c500f2 0x1dc085868f007e 0x8ec33e403f8cfe) (w 0x1de2b2827480af 0x9ec0bc806d0d95 0xfc03d803f0b26 0x1de03b803e80f3)) (q (w 0x3434481d100dd 0x3c03b858307fa 0xfc2a485930a4a 0x14d43b38056801b) (w 0x8c42c3843f09a6 0x12642a4803f0b26 0x42c347800d0cf2 0x334128400d8aca)))) (q (q (q (w 0xfc2c985650b16 0xa6a006c079001a 0xfc11d867d0c02 0x1a3c006806709a6) (w 0x8ec01f400d8216 0x15e122803e801f 0x1a0431181bd01a9 0x1a4c025810b0d1e)) (q (w 0x15c32d81af001a 0x6f434240578cfa 0x1a2c1aa80d3076a 0x1a4c007867d0096) (w 0x24a037c65b001a 0xe343be80990172 0x15a40ac80a30c4a 0x212c0378251049a))) (q (q (w 0x14cc34086230f3e 0x42c34784990aae 0x19f4025868b06aa 0x15c0ce800d0d26) (w 0x1be007812b0cb6 0x2e4452892f00e9 0xe3c3be80990d0a 0x5640518625071a)) (q (w 0x188c128824d0ad2 0x42c347803f04d6 0x12c34583550aae 0x1de095800d0d26) (w 0xd404c80410305 0xc8c47e8689071a 0x155c01f826b0c46 0xd54085868f0932))))) (q (q (q (q (w 0x3c33e804b0d16 0x144095800d0d26 0x34c1da80eb0d0a 0x196c03781ab00ee) (w 0x19f4025868b06aa 0x15c0ce800d0d26 0x1ac01f8245001e 0x3e0bc8186801b)) (q (w 0x954006403585a2 0x12e0b8800c807f 0x15e00f82450ced 0x1bbc11285c5032d) (w 0x19dc11f86db00ae 0xc44006401f803e 0x1ae0f3836480af 0x32037c34f0fdd))) (q (q (w 0x9ac12a824900c2 0x186402e803280c3 0x24940b983310fde 0x5640ad82130aca) (w 0x9d2019c6cb00da 0xcc00688d107ba 0x18434c865d0aca 0x18411a86988067)) (q (w 0xc1416082e080bb 0x1a6c35487a70ab2 0x1d0c06f80b50216 0x53c47d83cb10f6) (w 0x1a94060805d001a 0x1a5c0198549025e 0x197403086990476 0x17630681a28067)))) (q (q (q (w 0x2d4048804700a9 0x189c34d80db01be 0xcec0234055829e 0x943c1802e808f) (w 0x1df407f80470d3e 0x16c42f180550172 0x1a9426281b70d2e 0x20bc2ac823b02fe)) (q (w 0xf2c34c83c307ca 0x9540a788d111f6 0x189c34d805d001a 0x1aa40cc801f0aae) (w 0xbe32e80330216 0x138a019c0810d31 0x1aa202ac17907f2 0x62a02ec48b0926))) (q (q (w 0x18628685090202 0xd8c0ed81671061 0x1ec0c38035030a 0xfe188803e80ef) (w 0xe203cc3d10019 0xe3c070408d8342 0x23e36b80030e62 0x3203fc07f097d)) (q (w 0x9e421a4091823a 0xe6400f409386ae 0x37c19a8042813f 0x77c1ee80b90826) (w 0xd5405282e30322 0xc6c00f4043871e 0xc14184845a8147 0x2ae1cd801e814b))))))))) (q (q (q (q (q (q (q (q (w 0x10a2027c04f0221 0xe7c00a40af86b2 0x2f613f82e0802b 0x227a061c5410845) (w 0x14cc2bc40d384c6 0x1de17a807681b3 0x1da204ac28d0129 0x159400f40dd871e)) (q (w 0x3a62a5801e81c3 0x7a078c549003d 0x158c00f40f38ac2 0x446097801e81ff) (w 0x7a089c593003d 0x138400f406780ce 0x4a6274801e823b 0x7a096c189003d))) (q (q (w 0xeec00f412f84a6 0x5262c5801e8277 0x7a0a6c587003d 0x161400f41538b12) (w 0x7e2c7801e82b3 0x320adc5710809 0x43c00640f581ea 0x3be077800c821f)) (q (w 0x3207cc0f90019 0x194006415d87b2 0x58e0b4800c80cb 0x320b3c16d0019) (w 0x57c006406380c6 0x5a60b7800c82bf 0x320b0c1610019 0x46c0064117822e)))) (q (q (q (w 0x46e081817a801b 0x86a081c10307b5 0x404033416d8a7a 0x5c6094808882df) (w 0x134c033843f0185 0x14240b7850c82e7 0x620b7c23707f6 0x3d43ed417b896a)) (q (w 0x56e09e815a8307 0x38400f4189870e 0x63e03c8788803f 0x3c404f80dd063d) (w 0x211a06ec355071a 0x14cc06c8931121e 0x1f40ad82e281b3 0x4e609e813880fb))) (q (q (w 0x19c08981110299 0x734424413d81c2 0x646094814882b7 0x7400d828b0161) (w 0x2c61e682790026 0x65611480230cc1 0x13041df882f0279 0xf540c88178827b)) (q (w 0x3c4015417985a2 0x90c424402b813e 0xc7425a87ef04aa 0x21620c8c057079a) (w 0x212411d813d0f8e 0x1c0c015863904aa 0x3dc009801d0036 0xf3418e84b51272))))) (q (q (q (q (w 0x56209ec19100ae 0x4f20acc09f01e2 0xe7c0ad4127824e 0xd1c28582d900f6) (w 0x6c009828701ee 0xfc424413d803a 0x5e413d4191863a 0xc7409e84fb0322)) (q (w 0x4f625a81270146 0x28c09e83ab0291 0x28c11b84b2827b 0x13cc2788127068e) (w 0x49e4b783cd027a 0x49c28283ff0a0d 0x5e60168090827b 0x1f20c8c0570615))) (q (q (w 0x1f61c786a30792 0x48a0cfc4010121 0xb40cf41a18a56 0x2f20cfc36906ca) (w 0x3d412841a3860a 0x3cc03f8082834b 0x53203fc111025a 0xa34029408380ce)) (q (w 0x13144cd817e80a7 0xfb41f5881901c6 0x6b6070816481c7 0x6de044817500c1) (w 0x3404880ef02d2 0xb418c830f033e 0x6440e980af046e 0x4ac0e181b100ae)))) (q (q (q (w 0x3be11f825501d6 0xe8406880f50ef9 0x384104893a81a3 0x11405b85c104a2) (w 0x2e406f80db125e 0xe3c39880f50efa 0x284354864f01a2 0x954075812b0386)) (q (w 0x8fc33980ef02ae 0x23f40c1836e808b 0x6c4022818f06ce 0x954075812b0386) (w 0xdbc47e4045847e 0x60c072818f06ce 0x4600880f50efa 0x9ac0d88045032e))) (q (q (w 0x114095861c808b 0x11605f825501d6 0xf3c011820f0f9d 0x2de1a3839304fa) (w 0x15c0d88237033d 0x19404840d18322 0x3c4066406582ba 0x3360708149029a)) (q (w 0x15c0e9823702f1 0xfc449c40e58322 0x49c25a814b083a 0x1b5c1a38393016e) (w 0xb4412186a90476 0xc7a05bc0450dd6 0xe341aa830b07aa 0x1c5402880df0172)))))) (q (q (q (q (q (w 0x4fc12186a9016e 0x8a05bc0450dd6 0x1c540a38027804e 0x1cc406080df00a2) (w 0xb4413d813f016e 0x8ec36b82430d52 0x2de02286eb00f6 0x1cc402280270085)) (q (w 0x4d2013c2b90006 0x1d2021c051051e 0x1444452807581a6 0x26429c81d3077e) (w 0x10e04c80030086 0x2e610e80750395 0xc432780430e29 0x1b5c05b82430d52))) (q (q (w 0x10e02286eb0476 0x53c03c815d0309 0x4ac013806b0c3a 0x3ac0018731071e) (w 0x1aa405b80310086 0x1bac11d86d70486 0x49c2844027808a 0x23c3aa40438842)) (q (w 0x90c013805d0d52 0x114375823b016e 0x2dc12186a90062 0x114375823b0dae) (w 0x11412286ea804f 0x4b2013c0270ce6 0x372022c4d30046 0x4ec00a405d819e)))) (q (q (q (w 0x5a409181b6802b 0x62035c3f502c2 0x5840b4812302e2 0x3940d8823707ea) (w 0x6605180570616 0x56200ac0850029 0xd3c07b80f3008a 0x1740f2802b0d8e)) (q (w 0xec03f402b8126 0x1b9c37082b30f8e 0x540bd403b8d8e 0x8fc08e803b068e) (w 0xac1a780b1024e 0x9e41854015804e 0x5ea00ac0a3002a 0x52408e813b07a6))) (q (q (w 0xd3c1e6815b023a 0xee0a5815a8057 0xd941a682ef0105 0x11637080e90fe2) (w 0x4fc0e0837301bd 0xf7420e841f066a 0x1163708051008a 0x5d40b784b50075)) (q (w 0x52201dc13b0156 0x1b84022803b02e6 0x198c37382490056 0x56a01dc027002a) (w 0xb6a022c17b028a 0x474033836f002e 0x2ac08d809b008a 0xd1c082841d026e))))) (q (q (q (q (w 0x54015803b046e 0x4740ac40178032 0x27408d402b81e6 0x3fc1e68139083e) (w 0xe341a1802b02b6 0x5c04f80dd06aa 0x5605180150032 0x5400bc2550031)) (q (w 0x5400b8698802b 0x12c13d4015817e 0x105c1ea830a802f 0x4bc09d820f04f6) (w 0x524094800e8033 0x3e00a812f0032 0xb0446c81ab0391 0x1b843ac84150dce))) (q (q (w 0xa3c01c88b90722 0x6c422b8459098a 0xf2c36e86330ab2 0x44429740158932) (w 0x4ca00cc43d087e 0x6e402c81c703d6 0x1b9c1498813043a 0xe445c83910dc2)) (q (w 0x54262828f0286 0x22c00c845708b2 0x75c05080cb0112 0x3840d881ad0ab2) (w 0x1b7431986c70a72 0x1a6401384990796 0xcc331823f001e 0x1f1c31c4015801e)))) (q (q (q (w 0xcb40ea83910222 0x4ac070808d0c8a 0x954008402b81d6 0xae01381b10056) (w 0x4ac07380650549 0xc2c1ce81b106d2 0x65c01580148073 0x3840d2402b847e)) (q (w 0x3ac09581c30077 0xae00a802b04aa 0x1e43f781830331 0x954022c03902ba) (w 0x5600a802b0cba 0x14bc0c9803d00cd 0x924074801f02d6 0x23441ee80e10362))) (q (q (w 0x5406b800f0066 0x15640d188ce803f 0x3f2015c119082a 0x7c075812b0076) (w 0x5600f8255002a 0x5200fc1110105 0x6c4b14015817e 0x8ec183401b803a)) (q (w 0x43c126401d84d6 0x33426981948077 0x9ac089801f0476 0x3c12280e104a2) (w 0x90c017403d802a 0xf400a800f01ae 0x12c01880148097 0x5400e803d001e))))))) (q (q (q (q (q (q (w 0x43405480ec803b 0x17f42d985c900b6 0x48401584c5067a 0x22c43e4884d01b6) (w 0x23ec0a787590796 0x1d0c05e402b8932 0x1164369811f0576 0x52407884d3014a)) (q (w 0x38400f801902a6 0xc40d8823b0226 0xf741e585591162 0x126447d814f0eb2) (w 0x5401e804b003a 0x1e32007c027001e 0x1cc06a4015851e 0x122c21f8037035e))) (q (q (w 0x14fc0e787e88033 0x1fe40c48380803b 0xc612a8190803f 0xf341a780770fdd) (w 0xf605f82d104ce 0xdec0d984d501c5 0xaa424680c3009a 0x14cc24b8557087e)) (q (w 0x12e0608027001e 0x1b412781a100c1 0x1ec13d803507ea 0xf34037403585a2) (w 0x12c0ce81b5006a 0x8ec34b803d0d4a 0x197434f86270d36 0xfcc283403d817e)))) (q (q (q (w 0x6c4091404b8a0a 0x9540b080e4809b 0xc4026804b02ea 0x10fc08080c309a6) (w 0x1a6401f82670d4a 0x2fc34f8027007a 0x13612a800c8097 0x13407d824b0041)) (q (w 0xb422c843d064a 0x18640e980af051e 0x12c0d8812b01d6 0xf434c803f032e) (w 0x9c05f869f092e 0x9e4018877b0043 0xb4403b40218042 0x9cc1e6834f0fde))) (q (q (w 0x1a6201ec021017e 0x8dc05f803d0062 0x3d414340218042 0x2441b5811700c6) (w 0x5a018c7f10326 0x2e200bc07b05a2 0x21f402887c30176 0x1264007853300ea)) (q (w 0xf638886fb004e 0x6d401081c50069 0x1c441578880806b 0xf1408383a907d6) (w 0x18bc2d382cd0bde 0x147428d82850886 0x111422c87830986 0x14cc09582a50606))))) (q (q (q (q (w 0x9c24c800f0aae 0x74c14780b50166 0x1efc378816c8097 0x50403a803d114a) (w 0x3c299887710c2 0x10a01ec0270932 0x804115895709a6 0x14445281bd01be)) (q (w 0x4040b640438a66 0x1bc4388807b0a1a 0xf4084886d0086 0x15642b784c1098a) (w 0xb2c1fb841905aa 0x6d41c68035077e 0x3c2ab826b038a 0xf601080270932))) (q (q (w 0x1ec01088090bed 0x99c025404385a2 0x9ea025c1b10042 0x12c08a896f00aa) (w 0x1b3403d82d10086 0xc2a01ec00f007a 0x40401484d3027a 0x71401387c70046)) (q (w 0x24f2011c6690042 0xd41e6834f033a 0xf4330807b0046 0x61414340238476) (w 0xc2c21b8367069e 0x8dc09581b101d6 0x191200bc0170046 0x5dc0c34023861a)))) (q (q (q (w 0xd9a00bc2d1002e 0x5c0d8819d002a 0xf341a7803f1092 0xbba00ac0170616) (w 0x96c148821107d6 0x25c426a81a90526 0x3c21f80c3091a 0xa602880270932)) (q (w 0x81c19f85ff0ba9 0x6f4164809703da 0x74c181828f114a 0x4ac075863d015e) (w 0x126411b86e100a2 0x5413c8131004e 0x67201ac021002e 0xd3c043815b0052))) (q (q (w 0x1b8401a8051079a 0x4c412a86330dce 0x541c68279046e 0x1aa00ac021002e) (w 0x8dc0d880e501a2 0x71400a80570322 0xec0a840158042 0x20cc167401780da)) (q (w 0x3c0c688ed07c2 0xf8404a4021802a 0x69c11080c68053 0x9ac0018306806b) (w 0x7a01dc015001e 0x1f641c88355024a 0x5403c819d01ee 0x7e0b18065001e)))))) (q (q (q (q (q (w 0xe4407c819d0fb1 0x19400f8031022e 0xa40cd401f82c6 0x95c26285d90b7a) (w 0x14cc013882f0ab2 0xa60078557002a 0x9ac01483bf0071 0x7e01d801e8063)) (q (w 0xf60ae80791279 0xa201fc0f91279 0x3d43334043877e 0x1f7c016800d0256) (w 0x19bc075804303a6 0x36135803b003e 0x3600682450c3d 0xf4032803f022d))) (q (q (w 0x15a40be893c803f 0x2240b2806d0a56 0x7c0af8167041e 0x34120801f82d6) (w 0x10fc01b8030801b 0x9c245800f0a76 0x222006c01f001a 0x57c0b3820f002e)) (q (w 0x3d40758350802f 0x7e048811700c6 0x3e40dd801306a1 0x1b412681ff01ea) (w 0x2240a584b50316 0x7c0af8167002e 0x67400d401380f6 0x1c004806900e2)))) (q (q (q (w 0x57403c80290002 0x5404c8013077e 0x6135800d001e 0x40d781bd0031) (w 0x3401380150006 0x9ac183800f0a66 0x57403c87ee8003 0x72003c19d0026)) (q (w 0x540078155081a 0x2b405380da8013 0x412180068027 0x9c0128782800f) (w 0x5c1498782802f 0x148411082230b3e 0x6042f280090026 0x155c299819b00b2))) (q (q (w 0x9c21f800f0006 0x2600a83c70782 0x4e01384c30f65 0x1c00980090051) (w 0x189a003c00d04d6 0x1c02f40098486 0x611d80010012 0xf741f282e30d49)) (q (w 0x14c34f8015001e 0x2132003c015001e 0x6e42e3892f0192 0x1314146855902fe) (w 0x14cc00a85570ade 0xad2004c027001e 0x2c00286370932 0x9c17582e504fe))))) (q (q (q (q (w 0x3405f869a801b 0x35c0cb40018002 0x91c02240138002 0x5e00080130262) (w 0x226417681ab038d 0x126412e89570e96 0x130c0078533002a 0x8a00dc027098a)) (q (w 0x460d8812b0022 0x20400981310036 0x6e00a8001002e 0xefc00980390261) (w 0x3c000801b105e 0x5405f80328037 0x13c45b401d8002 0x9744298921109e))) (q (q (w 0x3c0628015004e 0xdc00981310022 0x130c26280170102 0x400a800f0a66) (w 0x9c00d848b087e 0x443d980268023 0x2fc01740118036 0x8f40224013802a)) (q (w 0x22f2009c0110026 0xf84004825f0406 0x21b42b6876d0822 0x26007801502ae) (w 0x4c004823f0261 0x740008011044a 0x4411e802e8013 0x6c42224013802a)))) (q (q (q (w 0x3c01380130932 0x8fc00840098012 0x126422c40098012 0x9c0cb823d0d36) (w 0x4004828504fe 0x91c006869a8003 0x1a000c0010012 0xc24261886d0486)) (q (w 0x9c0a78415105e 0xf2c00785570a66 0x1a5a003c001002a 0x234402380098486) (w 0x20bc19b84c310da 0x7840a78007082a 0xf2c0078557004e 0x82003c001002a))) (q (q (w 0x1054436828d0082 0xf2c2ab814f0056 0x3c00085330932 0x3a006c027002a) (w 0xb12008c01500fa 0xabc166825b0092 0x1642e385e9006a 0xa3406c83e102fe)) (q (w 0x199c05080110cd2 0xc075812b0cde 0x131400686610c3e 0x1c24c882f0986) (w 0x3c2ab8533004e 0x1e00080150796 0x9c21f802508b1 0x179400a8001029e)))))))) (q (q (q (q (w 0x1d641e1804700b2 0xf2c2ab814f082a 0x10fc00a80370002 0x9c245800f0a66) (w 0x2600481e10027 0xaf414788bb0cd1 0xc0d8866f0f06 0x1314004800d0cc2)) (q (w 0x9c003882f0986 0x400a83cb001e 0x4402386e0800f 0xc24261801311a2) (w 0xc20a882f0dce 0x18cc09886c7029e 0x42ab83cb000e 0x1e00a800f004e))) (q (q (w 0x20bc2ac83090019 0x5400083cb11f6 0x1a004c027001e 0x8f434c400d8476) (w 0x1c00681310012 0x75a004c245000f 0x5408183b10f96 0xe441b383170002)) (q (w 0xc37381e506aa 0x5400780090d8e 0x1e003823f000e 0xad2000c2550001) (w 0x1431b8027092e 0xbac172827f0016 0x1a6a002c001000e 0x1bc400880190486)))) (q (q (w 0x1bec36e8533000a 0x9c00080070006 0x1c364800f002a 0x91436e40038002) (w 0x400380030cca 0x400386dd0476 0x216 0x0)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h22 h28 h30 h44 h56 h58 h60 h62 h64 h74 h89 h90 h93 h95 h106 h120 h122 h126 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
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
  have u92 := (R (R (R u90 (R (R Z1337 u74 74) u89 89) 90) u94 94) u122 122)
  have u82 := (R (R (R u90 (R (R Z1339 u74 74) u89 89) 90) u94 94) u122 122)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have u18 := (R u82 Z864 82)
  have good : Claims4 f s2297552 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1182,Z2427,Z3696⟩,⟨(R u71 Z327 71),(R u37 (R u1 Z1672 1) 37),Z2643,Z3966⟩,⟨(R Z647 u69 69),(R u101 (R Z1904 u69 69) 101),(R u120 Z2905 120),Z4090⟩,⟨Z809,Z2217,(R (R Z3236 u64 64) u191 191),Z809⟩⟩,⟨⟨Z35,(R u57 Z1250 57),Z2472,Z3896⟩,⟨Z387,(R u106 Z1756 106),(R u120 Z2680 120),Z3988⟩,⟨(R u7 Z710 7),Z1957,(R (R (R u57 Z2929 57) u58 58) u185 185),Z4119⟩,⟨(R u90 (R u82 Z910 82) 90),(R Z2274 u124 124),Z3322,(R u90 (R u82 Z910 82) 90)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u92 Z1426 92),(R u57 Z2493 57),Z3918⟩,⟨Z503,Z1831,Z2753,(R Z4011 u22 22)⟩,⟨Z759,(R u120 Z2049 120),(R u57 Z3013 57),Z4161⟩,⟨Z964,(R u62 Z2332 62),Z3415,Z964⟩⟩,⟨⟨Z288,Z1563,(R Z2588 u122 122),Z3943⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1870,(R u120 Z2834 120),Z4067⟩,⟨Z788,(R u106 Z2145 106),(R u121 Z3142 121),Z788⟩,⟨(R u82 Z1103 82),Z2385,Z3613,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),Z1210,Z2435,Z3754⟩,⟨(R u71 (R Z333 u69 69) 71),(R u101 (R u65 Z1698 65) 101),Z2647,Z3970⟩,⟨(R u30 Z664 30),(R u37 Z1908 37),(R u120 Z2909 120),Z4101⟩,⟨(R u82 (R u65 Z847 65) 82),Z2221,(R Z3260 u95 95),(R u82 (R u65 Z847 65) 82)⟩⟩,⟨⟨(R u82 (R u65 Z64 65) 82),Z1353,Z2476,Z3900⟩,⟨(R u1 Z398 1),Z1773,(R u120 Z2692 120),Z3993⟩,⟨(R u7 Z720 7),(R u37 (R u7 Z1973 7) 37),(R u121 Z2939 121),Z4123⟩,⟨Z921,(R Z2299 u173 173),Z3328,Z921⟩⟩,⟨⟨Z157,(R (R u92 Z1445 92) u124 124),(R u121 Z2516 121),Z3924⟩,⟨Z519,(R (R Z1844 u44 44) u164 164),(R u120 Z2783 120),Z4036⟩,⟨Z768,(R u120 Z2056 120),(R u121 Z3037 121),Z768⟩,⟨(R (R (R Z994 u18 18) u28 28) u148 148),Z2344,Z3443,(R (R (R Z994 u18 18) u28 28) u148 148)⟩⟩,⟨⟨(R u7 Z303 7),(R Z1579 u29 29),Z2606,Z3948⟩,⟨(R u92 Z592 92),(R u37 Z1880 37),(R u120 Z2841 120),Z4072⟩,⟨Z796,(R (R u106 (R Z2168 u74 74) 106) u122 122),(R u121 (R u93 Z3150 93) 121),Z796⟩,⟨(R Z1126 u94 94),Z2392,Z3645,(R Z1126 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u120 Z1221 120),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3822⟩,⟨(R u7 Z341 7),Z1724,(R u60 Z2655 60),Z3975⟩,⟨Z682,(R u101 Z1933 101),(R u57 Z2920 57),Z4106⟩,⟨(R u90 (R u82 Z892 82) 90),(R u106 Z2253 106),(R u120 Z3298 120),(R u90 (R u82 Z892 82) 90)⟩⟩,⟨⟨Z88,(R (R Z1364 u28 28) u155 155),Z2480,Z3906⟩,⟨(R (R Z436 u74 74) u89 89),Z1799,(R u37 Z2712 37),(R Z4002 u22 22)⟩,⟨(R Z728 u143 143),(R u101 (R u71 Z1999 71) 101),Z2999,Z4141⟩,⟨Z932,(R u101 Z2311 101),Z3359,Z932⟩⟩,⟨⟨Z161,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u95 95),Z2537,Z3928⟩,⟨Z535,Z1849,(R Z2804 u126 126),Z4040⟩,⟨Z773,(R u57 Z2080 57),(R u121 Z3041 121),Z773⟩,⟨(R u92 (R u82 Z1011 82) 92),(R u106 Z2362 106),Z3546,(R u92 (R u82 Z1011 82) 92)⟩⟩,⟨⟨(R u7 Z312 7),Z1614,(R Z2616 u179 179),Z3953⟩,⟨(R u93 Z628 93),(R u101 Z1890 101),(R u120 Z2886 120),Z4079⟩,⟨Z800,Z2185,Z3211,Z800⟩,⟨(R u7 Z1139 7),Z2409,Z3661,(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u120 Z1226 120),Z2463,Z3854⟩,⟨(R u71 Z362 71),Z1750,(R u60 Z2662 60),Z3984⟩,⟨(R Z702 u94 94),(R u101 Z1937 101),(R u57 Z2925 57),Z4113⟩,⟨(R u90 (R u82 Z904 82) 90),(R u106 Z2260 106),(R (R Z3313 u124 124) u126 126),(R u90 (R u82 Z904 82) 90)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1393 u89 89) u95 95),Z2486,Z3912⟩,⟨Z493,Z1818,(R u101 Z2742 101),(R Z4006 u22 22)⟩,⟨(R u71 Z742 71),Z2026,(R u60 (R u57 Z3003 57) 60),Z4148⟩,⟨Z952,(R u101 Z2320 101),Z3385,Z952⟩⟩,⟨⟨Z186,Z1558,(R (R (R Z2565 u18 18) u58 58) u178 178),Z3938⟩,⟨Z551,Z1865,Z2824,Z4045⟩,⟨Z778,(R u121 (R u106 Z2100 106) 121),(R u62 (R u57 Z3110 57) 62),Z778⟩,⟨(R u93 Z1060 93),(R u106 Z2373 106),Z3602,(R u93 Z1060 93)⟩⟩,⟨⟨(R u71 Z319 71),(R u92 Z1651 92),Z2626,Z3960⟩,⟨(R u93 Z635 93),(R u101 Z1896 101),(R u120 Z2896 120),Z4084⟩,⟨Z804,(R (R Z2194 u44 44) u171 171),(R (R Z3232 u64 64) u191 191),Z804⟩,⟨(R u71 Z1165 71),Z2415,Z3670,(R u71 Z1165 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1187,Z2430,Z3701⟩,⟨(R u71 Z328 71),(R u37 (R u1 Z1677 1) 37),Z2644,Z3967⟩,⟨Z652,Z1905,(R u120 Z2906 120),Z4092⟩,⟨(R (R Z833 u18 18) u145 145),Z2218,Z3251,(R (R Z833 u18 18) u145 145)⟩⟩,⟨⟨(R u1 Z37 1),(R u57 Z1251 57),Z2473,Z3897⟩,⟨(R u1 Z389 1),(R u106 Z1758 106),Z2683,Z3989⟩,⟨(R u7 Z713 7),Z1958,(R u121 Z2935 121),Z4120⟩,⟨(R u82 Z913 82),Z2276,Z3323,(R u82 Z913 82)⟩⟩,⟨⟨Z141,(R u92 (R u90 Z1431 90) 92),(R u57 Z2497 57),Z3919⟩,⟨Z509,(R (R Z1839 u44 44) u164 164),(R u62 Z2758 62),(R Z4012 u22 22)⟩,⟨Z762,(R u120 Z2051 120),(R u57 Z3014 57),Z762⟩,⟨Z966,Z2333,Z3417,Z966⟩⟩,⟨⟨Z290,Z1571,Z2594,Z3945⟩,⟨(R u92 Z578 92),(R u37 Z1873 37),(R u120 Z2836 120),Z4068⟩,⟨Z790,(R (R u106 Z2164 106) u122 122),(R u121 Z3143 121),Z790⟩,⟨(R u82 Z1108 82),Z2386,Z3632,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u120 Z1212 120),Z2437,Z3756⟩,⟨Z334,(R u101 (R u65 Z1703 65) 101),(R u60 Z2649 60),Z3972⟩,⟨(R u30 Z671 30),(R u37 Z1910 37),(R u120 Z2910 120),Z4102⟩,⟨(R u65 Z849 65),Z2222,(R Z3261 u95 95),(R u65 Z849 65)⟩⟩,⟨⟨(R u82 (R u65 Z67 65) 82),Z1358,Z2477,(R Z3901 u22 22)⟩,⟨(R u1 Z401 1),Z1787,(R Z2697 u124 124),Z3994⟩,⟨(R u7 Z722 7),(R u37 (R u7 Z1974 7) 37),(R u121 Z2940 121),Z4130⟩,⟨Z922,(R u101 Z2304 101),Z3351,Z922⟩⟩,⟨⟨Z158,(R u93 Z1493 93),(R u121 Z2519 121),Z3925⟩,⟨Z520,Z1845,(R u120 Z2791 120),Z4037⟩,⟨Z769,Z2059,(R u121 Z3038 121),Z769⟩,⟨(R (R Z995 u28 28) u148 148),(R u62 Z2345 62),Z3469,(R (R Z995 u28 28) u148 148)⟩⟩,⟨⟨(R u7 Z304 7),Z1606,Z2610,Z3949⟩,⟨(R Z594 u74 74),(R u37 Z1882 37),Z2843,Z4073⟩,⟨Z797,(R (R u106 (R Z2169 u74 74) 106) u122 122),(R u62 Z3166 62),Z797⟩,⟨(R u7 Z1132 7),Z2394,Z3647,(R u7 Z1132 7)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1222,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3823⟩,⟨(R u7 Z342 7),Z1728,(R u60 Z2656 60),Z3979⟩,⟨(R (R Z699 u74 74) u94 94),(R u101 Z1934 101),(R u57 Z2922 57),Z4107⟩,⟨(R u90 (R u82 Z895 82) 90),Z2254,(R u120 Z3299 120),(R u90 (R u82 Z895 82) 90)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1365 u28 28) u155 155),Z2482,Z3909⟩,⟨Z441,Z1813,(R u101 Z2729 101),(R Z4003 u22 22)⟩,⟨(R u71 Z733 71),(R u101 (R u71 Z2000 71) 101),(R u60 (R u57 Z3000 57) 60),Z4142⟩,⟨Z935,(R u101 Z2313 101),Z3373,Z935⟩⟩,⟨⟨Z162,(R (R u93 (R Z1498 u89 89) 93) u94 94),Z2541,Z3929⟩,⟨Z540,Z1852,Z2806,Z4042⟩,⟨Z775,(R Z2086 u42 42),(R Z3050 u124 124),Z775⟩,⟨(R u93 Z1051 93),(R u106 Z2366 106),Z3547,(R u93 Z1051 93)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2618 u179 179),Z3954⟩,⟨Z629,(R u101 Z1891 101),(R u120 Z2889 120),Z4080⟩,⟨Z801,Z2188,Z3225,Z801⟩,⟨(R u7 Z1146 7),Z2411,Z3663,(R u7 Z1146 7)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u120 Z1227 120),Z2465,Z3866⟩,⟨(R u71 Z365 71),(R u106 Z1752 106),(R u60 Z2667 60),Z3985⟩,⟨(R (R Z703 u74 74) u94 94),(R u101 Z1938 101),(R u57 Z2926 57),Z4116⟩,⟨(R u90 (R u82 Z905 82) 90),(R u106 Z2262 106),Z3318,(R u90 (R u82 Z905 82) 90)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u92 (R u90 Z1421 90) 92),Z2487,Z3913⟩,⟨Z496,Z1819,(R u101 Z2745 101),(R Z4007 u22 22)⟩,⟨(R u71 Z746 71),Z2029,(R u57 Z3010 57),Z4152⟩,⟨Z956,(R u101 Z2322 101),Z3386,Z956⟩⟩,⟨⟨(R (R Z270 u5 5) u22 22),Z1559,(R (R (R Z2567 u18 18) u58 58) u178 178),Z3939⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1866,(R Z2829 u56 56),Z4049⟩,⟨Z779,(R u121 Z2102 121),(R u62 (R u57 Z3111 57) 62),Z779⟩,⟨(R u93 Z1064 93),(R Z2379 u126 126),Z3604,(R u93 Z1064 93)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1656 u94 94) u95 95),Z2633,(R Z3961 u22 22)⟩,⟨(R u93 Z637 93),(R u101 Z1898 101),(R u120 Z2898 120),Z4087⟩,⟨Z805,(R (R Z2195 u44 44) u171 171),(R (R Z3233 u64 64) u191 191),Z805⟩,⟨(R u71 Z1167 71),Z2418,Z3689,(R u71 Z1167 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1199,Z2432,Z3703⟩,⟨(R u71 Z330 71),(R u37 (R u1 Z1678 1) 37),Z2645,Z3968⟩,⟨(R u30 Z655 30),(R u37 Z1906 37),(R u120 Z2907 120),Z4093⟩,⟨(R u82 (R u65 Z840 65) 82),Z2219,Z3258,(R u82 (R u65 Z840 65) 82)⟩⟩,⟨⟨(R u1 Z39 1),Z1341,Z2474,Z3898⟩,⟨(R u1 Z395 1),Z1761,(R u120 Z2685 120),Z3991⟩,⟨(R u7 Z714 7),(R u37 (R u7 Z1962 7) 37),(R u121 Z2936 121),Z4121⟩,⟨Z917,(R u37 Z2278 37),Z3324,Z917⟩⟩,⟨⟨Z155,(R u92 (R u90 Z1432 90) 92),(R u57 Z2499 57),Z3920⟩,⟨Z512,(R (R Z1842 u44 44) u164 164),(R u62 Z2770 62),(R Z4016 u22 22)⟩,⟨Z764,(R u120 Z2053 120),(R u57 Z3015 57),Z764⟩,⟨Z970,(R u62 Z2339 62),Z3427,Z970⟩⟩,⟨⟨Z293,Z1572,Z2600,Z3946⟩,⟨(R u92 Z582 92),(R u37 Z1874 37),(R u120 Z2837 120),Z4069⟩,⟨Z791,(R (R u106 (R Z2166 u74 74) 106) u122 122),(R u121 (R u93 Z3144 93) 121),Z791⟩,⟨(R u82 Z1109 82),Z2388,Z3635,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u120 Z1215 120),Z2439,Z3820⟩,⟨(R u7 Z339 7),(R u101 (R u65 Z1704 65) 101),Z2650,Z3973⟩,⟨(R Z674 u142 142),(R u37 Z1913 37),(R u120 Z2911 120),Z4103⟩,⟨(R u65 Z853 65),(R u106 Z2250 106),(R Z3262 u95 95),(R u65 Z853 65)⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1362 u28 28) u155 155),Z2478,(R Z3902 u22 22)⟩,⟨(R u1 Z402 1),Z1788,Z2700,Z3998⟩,⟨(R u7 Z723 7),(R u101 (R u71 Z1988 71) 101),(R u121 Z2942 121),Z4131⟩,⟨Z924,(R u101 Z2307 101),Z3352,Z924⟩⟩,⟨⟨Z159,(R (R (R u93 (R Z1494 u89 89) 93) u94 94) u95 95),(R u121 Z2525 121),Z3926⟩,⟨Z523,Z1846,(R u120 Z2792 120),Z4038⟩,⟨Z770,Z2064,(R u121 Z3039 121),Z770⟩,⟨(R (R (R Z996 u18 18) u28 28) u148 148),(R u106 Z2356 106),Z3505,(R (R (R Z996 u18 18) u28 28) u148 148)⟩⟩,⟨⟨(R u7 Z305 7),(R u30 Z1608 30),Z2613,Z3950⟩,⟨(R (R Z625 u5 5) u29 29),(R u37 (R Z1888 u5 5) 37),Z2850,Z4074⟩,⟨Z798,Z2170,(R u62 (R u30 Z3178 30) 62),Z798⟩,⟨(R u7 Z1135 7),Z2401,Z3649,(R u7 Z1135 7)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u120 Z1223 120),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3824⟩,⟨(R u7 Z343 7),(R Z1734 u42 42),Z2657,(R Z3980 u22 22)⟩,⟨(R Z700 u74 74),(R u101 Z1935 101),(R u57 Z2923 57),Z4108⟩,⟨(R u90 (R u82 Z899 82) 90),Z2256,Z3300,(R u90 (R u82 Z899 82) 90)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1366 u28 28) u155 155),Z2484,Z3910⟩,⟨Z451,Z1814,(R u101 Z2736 101),(R Z4004 u22 22)⟩,⟨(R u71 Z736 71),Z2011,(R u60 (R u57 Z3001 57) 60),Z4146⟩,⟨Z940,(R u101 Z2316 101),Z3382,Z940⟩⟩,⟨⟨Z164,(R u62 (R u30 Z1516 30) 62),(R (R Z2562 u58 58) u178 178),Z3930⟩,⟨Z541,Z1855,Z2817,Z4043⟩,⟨Z776,(R u121 (R u106 Z2093 106) 121),Z3105,Z776⟩,⟨(R u93 Z1054 93),(R u106 Z2368 106),Z3550,(R u93 Z1054 93)⟩⟩,⟨⟨(R u7 Z316 7),(R u92 Z1649 92),(R Z2619 u179 179),Z3955⟩,⟨(R u93 Z631 93),(R u101 Z1892 101),(R u120 Z2890 120),Z4082⟩,⟨Z802,(R (R Z2191 u44 44) u171 171),Z3226,Z802⟩,⟨(R u7 Z1148 7),Z2412,Z3665,(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u120 Z1228 120),Z2466,Z3868⟩,⟨(R u71 Z369 71),(R u106 Z1753 106),(R u120 Z2674 120),Z3986⟩,⟨(R (R Z704 u74 74) u94 94),(R u101 Z1939 101),(R u57 Z2927 57),Z4117⟩,⟨(R u90 (R u82 Z907 82) 90),(R u106 Z2264 106),Z3319,(R u90 (R u82 Z907 82) 90)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u92 (R u90 Z1422 90) 92),Z2488,Z3914⟩,⟨Z497,Z1822,(R u101 Z2746 101),(R Z4009 u22 22)⟩,⟨(R u71 Z749 71),(R Z2034 u56 56),(R u57 Z3011 57),Z4153⟩,⟨Z958,Z2325,Z3388,Z958⟩⟩,⟨⟨Z285,Z1560,(R u82 Z2583 82),Z3940⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1867,(R Z2830 u56 56),Z4065⟩,⟨Z782,(R u121 Z2106 121),(R u57 Z3116 57),Z782⟩,⟨(R u93 Z1067 93),Z2382,Z3609,(R u93 Z1067 93)⟩⟩,⟨⟨(R u71 Z321 71),Z1659,Z2641,Z3963⟩,⟨(R u93 Z641 93),(R u101 Z1899 101),(R u120 Z2902 120),Z4088⟩,⟨Z806,Z2201,(R (R Z3234 u64 64) u191 191),Z806⟩,⟨(R u71 Z1171 71),Z2420,Z3690,(R u71 Z1171 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1206 u22 22) u56 56),Z2434,Z3753⟩,⟨(R u71 Z332 71),(R u101 (R u65 Z1692 65) 101),Z2646,Z3969⟩,⟨(R u30 Z658 30),(R u37 Z1907 37),(R u120 Z2908 120),Z4094⟩,⟨(R u82 (R u65 Z843 65) 82),Z2220,(R Z3259 u95 95),(R u82 (R u65 Z843 65) 82)⟩⟩,⟨⟨(R u1 Z44 1),Z1352,Z2475,Z3899⟩,⟨(R u1 Z396 1),Z1765,Z2689,Z3992⟩,⟨(R u7 Z716 7),(R u37 (R u7 Z1971 7) 37),(R u121 Z2937 121),Z4122⟩,⟨Z919,(R u37 Z2291 37),Z3327,Z919⟩⟩,⟨⟨Z156,(R u92 (R u90 Z1434 90) 92),(R u57 Z2503 57),Z3923⟩,⟨Z515,(R (R Z1843 u44 44) u164 164),(R u120 Z2780 120),Z4035⟩,⟨Z765,(R u120 Z2054 120),(R u121 Z3036 121),Z765⟩,⟨(R (R (R Z992 u18 18) u28 28) u148 148),(R u62 Z2343 62),Z3430,(R (R (R Z992 u18 18) u28 28) u148 148)⟩⟩,⟨⟨(R Z296 u69 69),(R Z1577 u29 29),Z2604,Z3947⟩,⟨(R u92 Z591 92),(R u37 Z1879 37),(R u120 Z2839 120),Z4071⟩,⟨Z794,(R (R u106 (R Z2167 u74 74) 106) u122 122),(R u121 (R u93 Z3149 93) 121),Z794⟩,⟨(R u82 Z1121 82),Z2389,Z3644,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u120 Z1217 120),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3821⟩,⟨(R u7 Z340 7),Z1712,Z2651,Z3974⟩,⟨Z680,(R u101 Z1932 101),(R u57 Z2919 57),Z4104⟩,⟨(R u65 Z856 65),(R u106 Z2251 106),(R Z3263 u95 95),(R u65 Z856 65)⟩⟩,⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z1363 u28 28) u155 155),Z2479,Z3905⟩,⟨(R u65 Z424 65),Z1791,(R u37 Z2703 37),(R Z4000 u22 22)⟩,⟨(R u7 Z725 7),(R u101 (R u71 Z1997 71) 101),(R (R u121 (R Z2945 u89 89) 121) u122 122),Z4140⟩,⟨Z926,(R u101 Z2310 101),Z3353,Z926⟩⟩,⟨⟨Z160,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u95 95),(R u121 Z2529 121),Z3927⟩,⟨Z529,Z1848,(R u120 Z2795 120),Z4039⟩,⟨Z771,(R u57 Z2076 57),(R u121 Z3040 121),Z771⟩,⟨Z1002,Z2359,Z3545,Z1002⟩⟩,⟨⟨(R u7 Z306 7),(R u30 Z1609 30),(R Z2615 u179 179),Z3952⟩,⟨Z626,(R u101 Z1889 101),Z2858,Z4078⟩,⟨Z799,Z2181,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z799⟩,⟨(R u7 Z1137 7),Z2408,Z3651,(R u7 Z1137 7)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u120 Z1224 120),Z2462,Z3825⟩,⟨(R u7 Z344 7),(R u106 Z1749 106),(R u60 Z2661 60),Z3982⟩,⟨(R (R Z701 u74 74) u94 94),(R u101 Z1936 101),(R u57 Z2924 57),Z4109⟩,⟨(R u90 (R u82 Z901 82) 90),Z2258,(R u120 Z3310 120),(R u90 (R u82 Z901 82) 90)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u92 Z1375 92),Z2485,Z3911⟩,⟨(R (R Z465 u26 26) u42 42),Z1817,(R u101 Z2738 101),(R Z4005 u22 22)⟩,⟨(R u71 Z740 71),Z2022,(R u60 (R u57 Z3002 57) 60),Z4147⟩,⟨Z947,(R u101 Z2317 101),Z3384,Z947⟩⟩,⟨⟨Z185,(R u30 (R (R (R Z1521 u22 22) u26 26) u29 29) 30),(R (R (R Z2563 u18 18) u58 58) u178 178),Z3937⟩,⟨Z546,Z1858,Z2819,Z4044⟩,⟨Z777,(R u121 (R u106 Z2096 106) 121),(R u62 (R u57 Z3106 57) 62),Z777⟩,⟨(R u93 Z1058 93),Z2370,Z3599,(R u93 Z1058 93)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u92 Z1650 92),Z2625,Z3959⟩,⟨Z632,(R u101 Z1895 101),(R u120 Z2893 120),Z4083⟩,⟨Z803,(R (R Z2193 u44 44) u171 171),Z3231,Z803⟩,⟨(R u7 Z1149 7),Z2414,Z3666,(R u7 Z1149 7)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1229,Z2468,Z3895⟩,⟨Z386,(R u106 Z1755 106),(R u120 Z2679 120),Z3987⟩,⟨Z705,(R u101 Z1940 101),(R u57 Z2928 57),Z4118⟩,⟨(R u90 (R u82 Z908 82) 90),Z2267,Z3321,(R u90 (R u82 Z908 82) 90)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u92 (R u90 Z1423 90) 92),(R u57 Z2490 57),Z3916⟩,⟨Z499,Z1825,Z2748,(R Z4010 u22 22)⟩,⟨Z758,(R Z2035 u56 56),(R u57 Z3012 57),Z4157⟩,⟨Z961,Z2329,Z3390,Z961⟩⟩,⟨⟨Z287,Z1562,(R u82 Z2586 82),(R Z3941 u22 22)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1869,(R u120 Z2833 120),Z4066⟩,⟨Z787,(R u121 Z2109 121),(R u57 Z3117 57),Z787⟩,⟨(R Z1072 u69 69),Z2383,Z3610,(R Z1072 u69 69)⟩⟩,⟨⟨(R u71 Z322 71),(R u37 (R u1 Z1666 1) 37),Z2642,Z3965⟩,⟨(R u93 Z644 93),(R u101 Z1901 101),(R u120 Z2904 120),Z4089⟩,⟨Z808,Z2206,(R (R Z3235 u64 64) u191 191),Z808⟩,⟨(R Z1177 u95 95),Z2424,Z3694,(R Z1177 u95 95)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
