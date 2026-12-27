import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2475728 : Store4 := (node (node (node (node (node (lf 286725) (lf 35737416605713) (lf 123710025162911) (lf 3195211)) (node (lf 5570207763) (lf 140200686117047) (lf 9076843046387410583718) (lf 116561655005256)) (node (lf 1810593) (lf 1925339) (lf 1153052362330144944) (lf 1810593)) (node (lf 15369347237) (lf 9076798002144061472918) (lf 69826371108926) (lf 15369347237))) (node (node (lf 13221601413) (lf 417827) (lf 123709890961617) (lf 3211631)) (node (lf 14295441557) (lf 17248559281) (lf 15638241481) (lf 138553498501216)) (node (lf 14966579355) (lf 1712209) (lf 2007219) (lf 14966579355)) (node (lf 11879637157) (lf 6376104027) (lf 3162371) (lf 11879637157))) (node (node (lf 900803498022609028) (lf 34088551858198) (lf 15504023779) (lf 100067101294636)) (node (lf 100615985488019) (lf 125908377247941) (lf 68726792429613) (lf 100615985488019)) (node (lf 123705863954585) (lf 14698586323) (lf 17114783975) (lf 123705863954585)) (node (lf 96218878664867) (lf 68725987057741) (lf 3260687) (lf 96218878664867))) (node (node (lf 5435957257) (lf 12953526425) (lf 9003074085041039229092) (lf 1572928)) (node (lf 88520954912905) (lf 468418346611163204) (lf 69826438324327) (lf 88520954912905)) (node (lf 12013838499) (lf 9002984002601856041108) (lf 17114816731) (lf 12013838499)) (node (lf 7449485359) (lf 14832804045) (lf 3309863) (lf 7449485359)))) (node (node (node (lf 10872832132) (lf 12953460911) (lf 1008928926708973726) (lf 3342667)) (node (lf 7748434236364146507923) (lf 140200551833759) (lf 7047274597) (lf 138551887888456)) (node (lf 990879889287708812) (lf 7315529805) (lf 1153051262549885104) (lf 990879889287708812)) (node (lf 30239724199971) (lf 119311441764505) (lf 9445881521099734106302) (lf 30239724199971))) (node (node (lf 1122313) (lf 12282388627) (lf 9445746397716005191888) (lf 3342703)) (node (lf 47830433718291) (lf 55531042054213) (lf 7315742819) (lf 47830433718291)) (node (lf 1318945) (lf 15101206733) (lf 2023603) (lf 1318945)) (node (lf 15637815463) (lf 14967070931) (lf 3260675) (lf 15637815463))) (node (node (lf 13758734477) (lf 100617327796375) (lf 15504007331) (lf 117659287601196)) (node (lf 963857191877664914) (lf 1630279) (lf 16980484331) (lf 963857191877664914)) (node (lf 15100813465) (lf 1744981) (lf 16577781943) (lf 15100813465)) (node (lf 128654538801323) (lf 123709890978005) (lf 3227925) (lf 128654538801323))) (node (node (lf 9731940489) (lf 2072749) (lf 9003074085041038983332) (lf 1835104)) (node (lf 7969714099905612644488) (lf 468418346611146760) (lf 16040943847) (lf 7969714099905612644488)) (node (lf 8338730055520019054755) (lf 47834326425623) (lf 8389607532) (lf 8338730055520019054755)) (node (lf 7449600047) (lf 69825498701911) (lf 3260721) (lf 7449600047)))) (node (node (node (lf 4630585349) (lf 12953460909) (lf 53332690051105) (lf 3244381)) (node (lf 1677893637) (lf 35738356162593) (lf 15638257893) (lf 126458065109076)) (node (lf 4228112407) (lf 7315496973) (lf 811091) (lf 4228112407)) (node (lf 1324114368627269666) (lf 123709622493385) (lf 17249067261) (lf 1324114368627269666))) (node (node (lf 9731907717) (lf 409620) (lf 9445746397715736690848) (lf 94568200896536)) (node (lf 10256632915856673923090) (lf 11953868503918762827780) (lf 16846266603) (lf 10256632915856673923090)) (node (lf 53328528744465) (lf 1008921229187940496) (lf 1859795) (lf 53328528744465)) (node (lf 15637881009) (lf 16846119067) (lf 3350935) (lf 15637881009))) (node (node (lf 1302673) (lf 7010591510958326464662) (lf 59930430971941) (lf 1490998)) (node (lf 17593863946260) (lf 127008023060679) (lf 15906676909) (lf 17593863946260)) (node (lf 123705863905425) (lf 50583239802900) (lf 8389615723) (lf 123705863905425)) (node (lf 216197523944275980) (lf 14832853205) (lf 3277079) (lf 216197523944275980))) (node (node (lf 14026940553) (lf 69823350956087) (lf 61029808136231) (lf 2080894)) (node (lf 7969822190145161560200) (lf 8560262138234951729288) (lf 16040911023) (lf 7969822190145161560200)) (node (lf 3020201989) (lf 47834259308566) (lf 16980484317) (lf 3020201989)) (node (lf 11745452199) (lf 69825364418591) (lf 3326271) (lf 11745452199)))) (node (node (node (lf 10000343173) (lf 1450129) (lf 53332488618016) (lf 3318163)) (node (lf 10268876947) (lf 4362469408) (lf 1908967) (lf 126458199326806)) (node (lf 12819112095) (lf 15906480325) (lf 2023669) (lf 12819112095)) (node (lf 12282355879) (lf 1008925627905638600) (lf 17249050849) (lf 12282355879))) (node (node (lf 10268844169) (lf 1499191) (lf 7181475939) (lf 116558433779736)) (node (lf 118207768879251) (lf 125907840344261) (lf 1941613) (lf 118207768879251)) (node (lf 10625756950164884619280) (lf 6107619411) (lf 16980549861) (lf 10625756950164884619280)) (node (lf 1044936279761125512) (lf 68725987057755) (lf 3244301) (lf 1044936279761125512))) (node (node (lf 1187857) (lf 9076653869361651826838) (lf 468429893160960036) (lf 123157516910646)) (node (lf 84122774184073) (lf 1646665) (lf 139104127590605) (lf 84122774184073)) (node (lf 2617548835) (lf 119311307415701) (lf 17114833147) (lf 2617548835)) (node (lf 8707655931444491223180) (lf 15101305045) (lf 3178789) (lf 8707655931444491223180))) (node (node (lf 7674638256168252833928) (lf 69823216672799) (lf 495452590436827174) (lf 123158187999296)) (node (lf 1319067) (lf 876635) (lf 15906709713) (lf 1319067)) (node (lf 10773348923200854310916) (lf 9076798002144061571270) (lf 69826438225983) (lf 10773348923200854310916)) (node (lf 16040583343) (lf 123710025195735) (lf 3342661) (lf 16040583343))))) (node (node (node (node (lf 141839281831940) (lf 1369121227842879504) (lf 140202833862815) (lf 3244363)) (node (lf 3422740499) (lf 140200686117039) (lf 9076870068535266164902) (lf 117661166649416)) (node (lf 1220749) (lf 15705260236) (lf 1071986469257216176) (lf 1220749)) (node (lf 15369281669) (lf 9076798001593970114710) (lf 140204578824383) (lf 15369281669))) (node (node (lf 11074183301) (lf 417811) (lf 141302345474257) (lf 3244399)) (node (lf 117108257235077) (lf 9445602264933327044768) (lf 1908937) (lf 138553766936676)) (node (lf 12819095703) (lf 53331750395977) (lf 2056439) (lf 12819095703)) (node (lf 11208532105) (lf 6241869907) (lf 3195139) (lf 11208532105))) (node (node (lf 1207006482650996740) (lf 30239925518358) (lf 15772459235) (lf 1409068)) (node (lf 118209782145171) (lf 125908377182341) (lf 68726792233005) (lf 118209782145171)) (node (lf 123708011454623) (lf 14295916691) (lf 17114783959) (lf 123708011454623)) (node (lf 129204227498147) (lf 68725718556749) (lf 3293455) (lf 129204227498147))) (node (node (lf 3288604689) (lf 105565532897432) (lf 8707908163813707907236) (lf 1638472)) (node (lf 101715631349909) (lf 360328107062231048) (lf 69826438291503) (lf 101715631349909)) (node (lf 15235063971) (lf 9003002017000365523092) (lf 2072701) (lf 15235063971)) (node (lf 4228243499) (lf 16980353237) (lf 3326251) (lf 4228243499)))) (node (node (node (lf 1089541) (lf 1450159) (lf 1144037465621479582) (lf 3195219)) (node (lf 1220629) (lf 864796144030826654) (lf 57731273498697) (lf 139651399532616)) (node (lf 2214846487) (lf 6241755205) (lf 1007715) (lf 2214846487)) (node (lf 56628540137507) (lf 123709622509769) (lf 9445881521099733975230) (lf 56628540137507))) (node (node (lf 40133852274697) (lf 100067571941522) (lf 8302034753247350751392) (lf 3252619)) (node (lf 47832447000599) (lf 46734143692805) (lf 7315742763) (lf 47832447000599)) (node (lf 35736342749209) (lf 15101206729) (lf 2056419) (lf 35736342749209)) (node (lf 11879620745) (lf 16846151899) (lf 3285391) (lf 11879620745))) (node (node (lf 253969) (lf 105015642742935) (lf 15772442787) (lf 123156845821996)) (node (lf 1253401) (lf 56630687899719) (lf 15906726061) (lf 1253401)) (node (lf 15100813457) (lf 46734814781461) (lf 16577650871) (lf 15100813457)) (node (lf 128654538793122) (lf 139103322218715) (lf 3326229) (lf 128654538793122))) (node (node (lf 14026940557) (lf 1564735) (lf 1892455) (lf 1867876)) (node (lf 7969822190145161576596) (lf 128107668971721) (lf 17114718443) (lf 7969822190145161576596)) (node (lf 1351717) (lf 52232641372183) (lf 8389607516) (lf 1351717)) (node (lf 11879702699) (lf 53332690001951) (lf 3309873) (lf 11879702699)))) (node (node (node (lf 2483200005) (lf 11879686289) (lf 53332622934096) (lf 3277149)) (node (lf 5704458261) (lf 4362584112) (lf 128108608659657) (lf 138552693194836)) (node (lf 6375596055) (lf 14027432133) (lf 811059) (lf 6375596055)) (node (lf 11745419427) (lf 123709622493337) (lf 17249067233) (lf 11745419427))) (node (node (lf 10268778629) (lf 3355738132) (lf 9445746396616225063072) (lf 100065759117336)) (node (lf 10256777031044749778962) (lf 11953940561512800755716) (lf 16846282987) (lf 10256777031044749778962)) (node (lf 53330676293657) (lf 1728595) (lf 1859763) (lf 53330676293657)) (node (lf 828759099600830600) (lf 9224371956933029675162) (lf 3178761) (lf 828759099600830600))) (node (node (lf 1433745) (lf 9076653869361651925158) (lf 59930162274341) (lf 105565330604086)) (node (lf 13745371906056) (lf 14362935495) (lf 16980484301) (lf 13745371906056)) (node (lf 123708011454617) (lf 46734747664404) (lf 8389615707) (lf 123708011454617)) (node (lf 486415151055323172) (lf 16980353243) (lf 3326231) (lf 486415151055323172))) (node (node (lf 11879587985) (lf 69823350956079) (lf 495453140528414790) (lf 109964048269376)) (node (lf 10671579283) (lf 8560262142083443769480) (lf 17114718383) (lf 10671579283)) (node (lf 6778363941) (lf 51682885550102) (lf 9445872513900345131228) (lf 6778363941)) (node (lf 12819226795) (lf 12913153249393756520478) (lf 3350935) (lf 12819226795)))) (node (node (node (lf 11074084997) (lf 12953460881) (lf 123710025212121) (lf 3342687)) (node (lf 117108257235091) (lf 12953575601) (lf 15638257865) (lf 138552827412566)) (node (lf 14966595743) (lf 13758931085) (lf 2056437) (lf 14966595743)) (node (lf 15503646887) (lf 977398781112287384) (lf 17249050817) (lf 15503646887))) (node (node (lf 110511187435657) (lf 34638307680279) (lf 6778806307) (lf 117657945423896)) (node (lf 100615985504407) (lf 125908377215173) (lf 68726792478821) (lf 100615985504407)) (node (lf 10805829785) (lf 5839151123) (lf 16980549845) (lf 10805829785)) (node (lf 1044936280432230536) (lf 68725718605909) (lf 3162383) (lf 1044936280432230536))) (node (node (lf 2214731789) (lf 9076653868811560468630) (lf 486445941139210276) (lf 125356540198966)) (node (lf 88520954929289) (lf 44535120453701) (lf 130307497500845) (lf 88520954929289)) (node (lf 6644080675) (lf 9003002018649834406084) (lf 16980599019) (lf 6644080675)) (node (lf 1433647) (lf 139103322218701) (lf 3309861) (lf 1433647))) (node (node (lf 1204243) (lf 11732696719070564040734) (lf 9076870068535266394310) (lf 125357211287616)) (node (lf 1269909) (lf 181426532859980) (lf 15906513073) (lf 1269909)) (node (lf 11611185315) (lf 8191327264458147414166) (lf 69827176546398) (lf 11611185315)) (node (lf 8781505959783715651750) (lf 140202833862875) (lf 3211591) (lf 8781505959783715651750))))) (node (node (node (node (lf 1204357) (lf 11879702701) (lf 140202699612375) (lf 3260747)) (node (lf 10134659219) (lf 140200686117023) (lf 9076870067985174806694) (lf 125357748158536)) (node (lf 1810581) (lf 5436448837) (lf 1153052362329948336) (lf 1810581)) (node (lf 1026915284114751620) (lf 123709622509781) (lf 140203773386943) (lf 1026915284114751620))) (node (node (lf 13221666949) (lf 3691405331) (lf 141302345441489) (lf 3285391)) (node (lf 14295408773) (lf 1613893) (lf 1925227) (lf 138553901154406)) (node (lf 14966579351) (lf 53331750395921) (lf 2023651) (lf 14966579351)) (node (lf 15637733541) (lf 14967087323) (lf 3227907) (lf 15637733541))) (node (node (lf 9731940485) (lf 34088551759894) (lf 15369789603) (lf 109962706092076)) (node (lf 118209782210711) (lf 954875284611965060) (lf 13429720636300764741676) (lf 118209782210711)) (node (lf 10805780625) (lf 14698602707) (lf 17114783927) (lf 10805780625)) (node (lf 95669055742114) (lf 12839366271999406669900) (lf 3326223) (lf 95669055742114))) (node (node (lf 5436088337) (lf 1581229) (lf 9003056068993060733092) (lf 1736788)) (node (lf 101715094446217) (lf 468414498119122952) (lf 1648378493627318318) (lf 101715094446217)) (node (lf 11476983971) (lf 9003002018649834291348) (lf 68727732019293) (lf 11476983971)) (node (lf 4228243495) (lf 16980353229) (lf 3178801) (lf 4228243495)))) (node (node (node (lf 1409359877) (lf 12953460911) (lf 1144036915530088606) (lf 3227987)) (node (lf 1677893651) (lf 1144019871287591070) (lf 7047274569) (lf 117661971955796)) (node (lf 4228128799) (lf 7315497029) (lf 1007699) (lf 4228128799)) (node (lf 56628540203047) (lf 123709622509721) (lf 9445881521099197104318) (lf 56628540203047))) (node (node (lf 1188963496839159812) (lf 3422855189) (lf 9445746397716005191840) (lf 3187075)) (node (lf 47832446984211) (lf 55530236715013) (lf 7449960547) (lf 47832446984211)) (node (lf 53330676293663) (lf 14027399313) (lf 2056403) (lf 53330676293663)) (node (lf 15637815461) (lf 14967070875) (lf 3293443) (lf 15637815461))) (node (node (lf 385055) (lf 135802505322663) (lf 1876069) (lf 125355869110316)) (node (lf 18143619768341) (lf 179227241021511) (lf 16980484325) (lf 18143619768341)) (node (lf 15101075617) (lf 51132995510293) (lf 2056315) (lf 15101075617)) (node (lf 1417261) (lf 15101305051) (lf 3211543) (lf 1417261))) (node (node (lf 10805715081) (lf 35738356211759) (lf 61029942616135) (lf 1884262)) (node (lf 7969822186296669536392) (lf 8560262142083443769540) (lf 16040943791) (lf 7969822186296669536392)) (node (lf 3020202019) (lf 51682885648454) (lf 8389492828) (lf 3020202019)) (node (lf 12819243183) (lf 69825498701855) (lf 3244351) (lf 12819243183)))) (node (node (node (lf 4630683653) (lf 12953460881) (lf 53332622934048) (lf 3244383)) (node (lf 5704425477) (lf 4362584096) (lf 15638257893) (lf 139652204838996)) (node (lf 6375858207) (lf 15906513101) (lf 679987) (lf 6375858207)) (node (lf 12282290339) (lf 119311307448473) (lf 17249067201) (lf 12282290339))) (node (node (lf 110511187370117) (lf 3355738132) (lf 1859683) (lf 1245208)) (node (lf 10256777044239291965458) (lf 11953940565911115702276) (lf 16040943787) (lf 10256777044239291965458)) (node (lf 53330676293649) (lf 5839167571) (lf 1728691) (lf 53330676293649)) (node (lf 1044936280432230564) (lf 1810525) (lf 3211529) (lf 1044936280432230564))) (node (node (lf 1433759) (lf 9076653869361651925142) (lf 486445941139456068) (lf 109963377180726)) (node (lf 17593863946248) (lf 15436677319) (lf 16980484269) (lf 17593863946248)) (node (lf 123708011454609) (lf 50583239688212) (lf 8523833451) (lf 123708011454609)) (node (lf 486415151055273996) (lf 123709890928845) (lf 3178785) (lf 486415151055273996))) (node (node (lf 14027071633) (lf 69823350956063) (lf 495453140528414758) (lf 116561118134336)) (node (lf 14698111123) (lf 8560262142083443753096) (lf 1144045712696983726) (lf 14698111123)) (node (lf 55528357404677) (lf 122610110881943) (lf 2089087) (lf 55528357404677)) (node (lf 16040452267) (lf 12913288357932669026334) (lf 3178821) (lf 16040452267)))) (node (node (node (lf 13221568645) (lf 1466419) (lf 123710025212113) (lf 3178861)) (node (lf 14295408787) (lf 17248559295) (lf 15638241481) (lf 139652339056726)) (node (lf 10671579287) (lf 15906611405) (lf 2007267) (lf 10671579287)) (node (lf 127005875298467) (lf 1008925627905540248) (lf 17248821441) (lf 127005875298467))) (node (node (lf 13490069641) (lf 30239992635415) (lf 7181492323) (lf 125354526933016)) (node (lf 118208171548823) (lf 117111478853765) (lf 68726792478765) (lf 118208171548823)) (node (lf 15100813471) (lf 12470404365078758055954) (lf 16443547861) (lf 15100813471)) (node (lf 1044936280432214152) (lf 53332555767885) (lf 3211535) (lf 1044936280432214152))) (node (node (lf 2214731785) (lf 12953526455) (lf 130307497435301) (lf 126456051843126)) (node (lf 119307817394327) (lf 40136939708425) (lf 9298226494919463764140) (lf 119307817394327)) (node (lf 11208532131) (lf 8117540287063797563540) (lf 16980599003) (lf 11208532131)) (node (lf 3288719399) (lf 15101305037) (lf 3211559) (lf 3288719399))) (node (node (lf 1543675923) (lf 106115691372719) (lf 9076870068535266394278) (lf 138551351017536)) (node (lf 1319061) (lf 1794253) (lf 17248886993) (lf 1319061)) (node (lf 15369281699) (lf 9076798002144061571222) (lf 69827176546366) (lf 15369281699)) (node (lf 1450033) (lf 123710025195679) (lf 3227975) (lf 1450033))))) (node (node (node (node (lf 1335443) (lf 11879702701) (lf 140202699579551) (lf 3293515)) (node (lf 10403111059) (lf 140200551833775) (lf 1908841) (lf 126457259802696)) (node (lf 1810573) (lf 6241787981) (lf 1153052362061512880) (lf 1810573)) (node (lf 1368103) (lf 119311441764553) (lf 9445881521099734106334) (lf 1368103))) (node (node (lf 13221798021) (lf 12282388643) (lf 123709622460577) (lf 3309935)) (node (lf 1237015) (lf 46734412161093) (lf 7449976939) (lf 139654889193596)) (node (lf 14966841503) (lf 53331750363153) (lf 2023635) (lf 14966841503)) (node (lf 11879637129) (lf 14832853203) (lf 3252619) (lf 11879637129))) (node (node (lf 11611021453) (lf 105015642841255) (lf 15772475619) (lf 116559775957036)) (node (lf 819742003801809042) (lf 1026932878649892996) (lf 15906726117) (lf 819742003801809042)) (node (lf 12953329817) (lf 14430134419) (lf 16577781975) (lf 12953329817)) (node (lf 1053937981860438178) (lf 12839492374438441861196) (lf 3178773) (lf 1053937981860438178))) (node (node (lf 5436219409) (lf 2072769) (lf 9003074083391570215076) (lf 1753174)) (node (lf 6789122479188201341064) (lf 468418346611163144) (lf 1648386740300103726) (lf 6789122479188201341064)) (node (lf 12013854883) (lf 1761367) (lf 68727664902236) (lf 12013854883)) (node (lf 7449468967) (lf 1826911) (lf 3244337) (lf 7449468967)))) (node (node (node (lf 2483101701) (lf 1450157) (lf 1843297) (lf 3178845)) (node (lf 5704425491) (lf 1581121) (lf 7047258185) (lf 125358553464916)) (node (lf 6375612447) (lf 7315628109) (lf 1007667) (lf 6375612447)) (node (lf 1324087980348203042) (lf 119311441666201) (lf 9445881518900173848766) (lf 1324087980348203042))) (node (node (lf 1188989885118226436) (lf 409636) (lf 9445746397716005126304) (lf 3219847)) (node (lf 47832447049751) (lf 55531042021381) (lf 16040960235) (lf 47832447049751)) (node (lf 35736342700049) (lf 15101206673) (lf 2056371) (lf 35736342700049)) (node (lf 15637717129) (lf 14698569883) (lf 3326211) (lf 15637717129))) (node (node (lf 148437157003280) (lf 135802505322647) (lf 59930162520101) (lf 138550008840236)) (node (lf 18143619751945) (lf 179227241136199) (lf 15906676941) (lf 18143619751945)) (node (lf 106113677861009) (lf 50583239802948) (lf 8523849851) (lf 106113677861009)) (node (lf 59926672416805) (lf 139103053766869) (lf 3227927) (lf 59926672416805))) (node (node (lf 11879456905) (lf 35738356211743) (lf 61029808365639) (lf 2064508)) (node (lf 7969822190145161576584) (lf 8560226109437932765320) (lf 17114718439) (lf 7969822190145161576584)) (node (lf 6778298403) (lf 51682885648406) (lf 17249050875) (lf 6778298403)) (node (lf 16040468655) (lf 69825364451415) (lf 3277119) (lf 16040468655)))) (node (node (node (lf 4630814725) (lf 1581233) (lf 53332622835744) (lf 3277151)) (node (lf 10182981044251920580612) (lf 35738289045536) (lf 15638257865) (lf 125358687682646)) (node (lf 10805829783) (lf 14832738501) (lf 67076786634802) (lf 10805829783)) (node (lf 15503515811) (lf 123709622395033) (lf 141304358772929) (lf 15503515811))) (node (node (lf 13490004101) (lf 294932) (lf 6913040483) (lf 109961363914776)) (node (lf 100615582834835) (lf 117111747322053) (lf 9224444023324234498218) (lf 100615582834835)) (node (lf 10625612834976808763408) (lf 5704933395) (lf 9224480056518695862450) (lf 10625612834976808763408)) (node (lf 1044931881714614408) (lf 53332555817045) (lf 3227913) (lf 1044931881714614408))) (node (node (lf 11678236816) (lf 9076626847213796245654) (lf 486445941139456036) (lf 117659958689846)) (node (lf 17593863929864) (lf 15436792007) (lf 15906480301) (lf 17593863929864)) (node (lf 1335331) (lf 119311307530437) (lf 8523833435) (lf 1335331)) (node (lf 11879686315) (lf 139103322218709) (lf 3277089) (lf 11879686315))) (node (node (lf 14027202705) (lf 69823216672815) (lf 468430992672604198) (lf 117660629778496)) (node (lf 119857371898002) (lf 745549) (lf 16040960209) (lf 119857371898002)) (node (lf 6778298373) (lf 122609976533143) (lf 69827243663423) (lf 6778298373)) (node (lf 12819226791) (lf 12913288357382577635358) (lf 3227973) (lf 12819226791)))) (node (node (node (lf 11074117765) (lf 450611) (lf 123710025179345) (lf 3244397)) (node (lf 10268876933) (lf 141300197744817) (lf 1908965) (lf 125359358771296)) (node (lf 12819095707) (lf 8707854109071898083468) (lf 2007251) (lf 12819095707)) (node (lf 1035927981531652258) (lf 1794139) (lf 1157564759124213952) (lf 1035927981531652258))) (node (node (lf 13490135177) (lf 34088551858214) (lf 6913024035) (lf 138548666662936)) (node (lf 118209782161559) (lf 125907571875973) (lf 68726792429645) (lf 118209782161559)) (node (lf 106113677910169) (lf 14430150867) (lf 138554908639444) (lf 106113677910169)) (node (lf 1342130966160039970) (lf 68725987057749) (lf 3244303) (lf 1342130966160039970))) (node (node (lf 3288473609) (lf 12416639129) (lf 9003074085041039229124) (lf 138550679928886)) (node (lf 119307280507017) (lf 44535120437257) (lf 1957999) (lf 119307280507017)) (node (lf 11476967587) (lf 9003002018649834406036) (lf 17114816747) (lf 11476967587)) (node (lf 4228259887) (lf 16980386013) (lf 3227943) (lf 4228259887))) (node (node (lf 3422724115) (lf 106115691372703) (lf 8781695141208057757862) (lf 139650862661696)) (node (lf 1319053) (lf 1925325) (lf 1153052362330144976) (lf 1319053)) (node (lf 11611185285) (lf 9076770979996205891734) (lf 69827176415294) (lf 11611185285)) (node (lf 35737416622125) (lf 140202833862871) (lf 3162443) (lf 35737416622125))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x902354c2bb06b5 0x9bc355c36f0a2a 0x6ea356c0af07d6 0x1a1a357c4990336) (w 0x15a343c4890336 0x1792358c14b027a 0x13c10185bb0c5a 0x140235ac0630d67)) (q (w 0x16c42d746b7841e 0x7f414945af8006 0x1aee25c85688d73 0x180a35ec08b0461) (w 0xc17d85a50c56 0x144029828a8d7f 0xf2c1ed830280a3 0x1b0e10f82328d83))) (q (q (w 0x1692362c21f0461 0x16f22d2c0030b4e 0xc02785a30c5e 0x1b1e13486448b4f) (w 0xa52364c32f085d 0x134423046cb8266 0x1b3e0b2819e8d9b 0x8ba368c173045d)) (q (w 0x16c42e246d382d6 0xed42b645c5809e 0xd0c1af46d58972 0xcfc1bc46d78136) (w 0x1b6e1e683028db3 0x21c06346dd87ba 0x125423e40c7823a 0xcfc1bf46df8882)))) (q (q (q (w 0x14c41ab84648dc3 0x16f4317860086af 0x141a371c04f05f6 0x127c34246e5842e) (w 0x1ba61a180888dcf 0x1162375c09b0011 0x3b2376c4370912 0xd4a377c3950136)) (q (w 0x1bac1b046f1866a 0x1bae29e8531088a 0x612379c34106bd 0x6160de81bb02ba) (w 0x6ea37ac20900ad 0x94237bc2090332 0x46402b46f984fa 0x94237ec1ed0df7))) (q (q (w 0x96237fc195044e 0x1be413e85298a52 0x87c11f46f98332 0x65411382568e03) (w 0x64e0c981b68e07 0x1c1629e82bb08c9 0x15a2383c50d0ad5 0x15ca384c54f0982)) (q (w 0x66c0dc470b8ab2 0xc6418b85728e1b 0x83c26a85088e1f 0x1c4e26684608e23) (w 0x3ba38ac17d0371 0x6f238bc3970292 0x15a38cc20f0302 0x65412b471b8332))))) (q (q (q (q (w 0x6ec0ae81bc8e3b 0xa0c14280568e3f 0xcac1cb84328e43 0x1c961ef81490e47) (w 0x1c9e2ad855d0605 0x6fa394c53106bd 0x6fe0e881d50956 0x18220eac3e90afd)) (q (w 0x12ae2e982fb0b62 0xf8c29d833f06bd 0x174e02f82988b63 0x1cae1ff85430b15) (w 0x952006c00d046d 0x180417d472d8a8a 0x1cc615d845e8e5f 0x15fa399c50f0ad5))) (q (q (w 0x14541a947358a1e 0x1ce604987378462 0x1cee172806105c1 0x102a39ec33506dd) (w 0x1152090c121075a 0x15a21d6c4a7095a 0x126c16944ad8a9e 0x18bc2d1473f85ae)) (q (w 0x1d0e21b84568e83 0x1bd23a2c2610545 0x128c28446f58436 0xd415e82f08e8f) (w 0x1d2e05183608e93 0x117a3a6c19b0901 0x1d46263874f8886 0xde23a9c20b00ad)))) (q (q (q (w 0x11ea3aac3f9068a 0x13fa3abc4e9088e 0x13342b947598992 0xb0c232475b8a72) (w 0x11923aec53d0306 0x1d7e22082bb0926 0x171a3b0c34106c5 0xc04b85a10c5a)) (q (w 0x46c03980568b8f 0x1d960c181b88ec7 0x9ec2e086250bdd 0x8543a245ef809e) (w 0x24c11b4745829e 0x1d861e787608ecf 0x115c3b4c50b0ad1 0x1db605f82568ed7))) (q (q (w 0x119418c801d0589 0x1d740c181b908c2 0xc6615f8464803b 0x14ac22186c10ae5) (w 0x5940e546c18a72 0x16ac302416583e2 0x16ae30981cb85f6 0x6ca302c19504a5)) (q (w 0x24c1a9476f81b6 0x1dce24a84608ee3 0x11823bac5590ce1 0x9ac12947778942) (w 0x1dee05f82548ef3 0x1bc21aac2a906a9 0x4cc06846f18552 0x1dfe21b84548efb)))))) (q (q (q (q (q (w 0xbea3c0c335069d 0x30c12b46038c06 0x1e1619a83508f07 0x8fa3c3c19b04a5) (w 0x1af41b14789830e 0x1e2e21b84728d7b 0x13a3c6c3130a11 0xb2c23b45bd8b7a)) (q (w 0x1e4605582408f1f 0x1dfa3c9c51506a1 0x87c117477f8552 0x1e5e28683508f2b) (w 0x1afa3ccc3bf06a1 0xd923cdc43d087e 0x35a1aec35d0a3e 0x7dc37d43658126))) (q (q (w 0xeca37dc25704aa 0xe1c1af479d879e 0xf8c1af479f867e 0x1e8e10f82428f43) (w 0xbea3d2c4b90ad9 0x1e4c11846098c12 0xe041a2840a8f27 0x97437c47a786fe)) (q (w 0x146426985728df3 0x13bc23d47a98a46 0x18ac2db47ab8a82 0x1eb601f81ba8b6f) (w 0xa2fbc62b0bed 0x15fa3d7c62d0b42 0x14743a647b18a9e 0xf40dd474d8a32)))) (q (q (q (w 0x11823dac2190f67 0x71a3dbc5390306 0x1ccc11841c7896a 0x1ee610b82a2896b) (w 0x15aa3d5c4410f55 0xdc3b247bb8a9e 0x1ef6399822e8ecb 0x118a3dfc33506e1)) (q (w 0xd3a231c4690a3a 0x19aa234c56b0a1a 0x1f061da856d0982 0x5ac15287a508c5) (w 0x1f0424f87bd08d2 0x148c2c647a5876a 0xe403c45238b1e 0xa1c14480568b1b))) (q (q (w 0x9fc13e80568b1f 0xe9c1d283788f83 0xc742578302874f 0x1f1628385090f87) (w 0x3aa3e3c19904a5 0x2ec38d47c9817e 0x1eea3e5c25504a6 0x2e41be47cd876a)) (q (w 0x14441a584588f9f 0x13ac26585048697 0x125c27785068fa3 0x1f561f486668fa7) (w 0x17023ebc6690ce2 0x149c1c045c18c4a 0x2f4200837b86f6 0x13440c08462817b))))) (q (q (q (q (w 0x16ec31685d48703 0x4de02781370803 0xb6e20982db06d9 0xd3a200c401009d) (w 0x994330434b8696 0x1f6e04984b48fb3 0x39a3eec49f0a11 0x59c29b47df8072)) (q (w 0x1f86268846282cf 0x1c5e01f80bf0e2d 0x14123f1c0bf06f5 0x31412a47e589e6) (w 0x1f6432147e78a96 0x175a3d2c7a50fb3 0x10aa2ebc5e90c4a 0x18822f4c3970656))) (q (q (w 0xbec27286010c5e 0x84c10380568c03 0x18b430e84c4840f 0x1762109c2fb0bfe) (w 0xc0bc85a10c5a 0x17fe06182548b43 0x115a310c54f0acd 0x11140b447e98a26)) (q (w 0x1ce03986fc8fd7 0xa37ec49f0a01 0x1d042e645a38b46 0x170402747418006) (w 0xcd4055836e8b83 0x151c168847a8fdb 0x19b424686628fdf 0xa042ca82a28fe3)))) (q (q (q (w 0x71e0fa81c68fe7 0x1d82367c1f10d9d 0x14f43af47618a76 0x1a1e24786868ebf) (w 0x1c6237bc25d0ded 0x12243a14719893e 0x1d261ca87488e87 0x1ed23cec3410f39)) (q (w 0x97c3e547b58946 0x16a62d480028f97 0x13a001c5ad0005 0x16ec02745ad8b7e) (w 0x13e2e1804e8b77 0xcf217dc60705f5 0x183419e45bf8c16 0x16ee31685ba867b))) (q (q (w 0x1cba2d1c62f0b45 0x18bc2df45c38c5e 0x17f631585fc8b7f 0x173a2e4c62b0b91) (w 0x18ac2ef45cf8c56 0xcf6315833c8bbf 0xa2d4c6250b51 0x186402740038c32)) (q (w 0xbee30c82fa809f 0x178a2e5c5f30b95 0x17cc2f845e38be6 0x17ce2ae879c8be3) (w 0x176430184bf02f1 0x120a2ecc7af0b4a 0x90223fc47f0a4a 0xc403c4483843e))))))) (q (q (q (q (q (q (w 0x88411185a48063 0x181e29e86a880f3 0x186a305c51d0e51 0xfcc031860d8b8a) (w 0xa4c2b5810f0742 0x18662a787b1052a 0x186e19785930865 0x3960db80e50369)) (q (w 0x189628d852d06bd 0x13921f9c61707e5 0x8c2315c04f0c4e 0xcdc1a8462d8126) (w 0x1aa626983028c5f 0x1ca62d685fd0599 0x1cbe1db83bd0c11 0x16b2042c0850191))) (q (q (w 0x2d23cec27304ea 0x124c22f47f587da 0xc8420b42b98572 0x434087857e8fef) (w 0x1d063a080b48ff3 0x3423fdc3e90169 0x19fa3fec12b0226 0xf1a33fc59b0b22)) (q (w 0xd4a1e3c1cb0c26 0xf1e1e383510616 0x180a3ffc11101a1 0x9dc2de480180f2) (w 0x4cc14c480384f2 0x201e266864c900b 0x10ba404c32b085d 0x12418f480b8652)))) (q (q (q (w 0x74418880428093 0x4bc2d6404383a6 0x74e140872c83a3 0x1692188c5ab0789) (w 0x161a21dc6030876 0x11da2d5c4eb0abe 0x784300472d8a22 0x42c0898414901b)) (q (w 0xcde19b8352901f 0x148a1a9c4df0af5 0xeec2b5481184d6 0x1154288834e9027) (w 0x20561f4857a869f 0xd8240bc2710afd 0x119440cc51d0a62 0x2240dc53d0576))) (q (q (w 0x207e113881d8452 0x180a410c025058d 0x9c412048238bfa 0x8643a94825843e) (w 0x8ce0bb82328ea7 0x9bc413c12d0529 0x20ae1ca83609053 0x1202389c49f0e25)) (q (w 0x46c206482d8882 0xacc2d785f8905f 0x20c616584728bf3 0xb12419c21f0c59) (w 0x7bc27a4835804e 0xdba0f7c50909fe 0x20de05587910a2a 0x11ca41cc2bd0e95))))) (q (q (q (q (w 0x155c371483b8a22 0x20fe1568078907b 0xdb2420c735047d 0x155441e4843866a) (w 0x20d641a845e907b 0x1e9c29a81270fcd 0x159a1bdc37b06fe 0x1f405847a78a16)) (q (w 0x6401181b8908b 0x9cc13a86e2908f 0x1fa63f4822e9093 0x168c03c808d0461) (w 0x1e2425c5bd0b5a 0x8dc117884d8122 0x214609a8298909f 0x20a413681350dc5))) (q (q (w 0x180a429c2930532 0x15ac2b4830f0772 0xee42a9856a90ab 0x2166050835c90af) (w 0x1e6242dc2cb06e5 0x80a383c3bf0e0e 0x15442a986e30986 0x16ec2f2856b0ada)) (q (w 0x154425e85688f33 0xf04304820310bb 0x16ec2f287990772 0x1e66136826f0b8a) (w 0xbba42fc159045d 0x128c2834861807a 0x18402e841690c7 0x18629e873080bb)))) (q (q (q (w 0x1cc61ff85930b0d 0xc0a3d5c4910f55 0x1fba1e9c3d307ca 0x117a3f7c4e9088e) (w 0x219e22088658a72 0x5cc10148698922 0x21b60b785a490d7 0x21be117851308b1)) (q (w 0x11d2438c2a90e6d 0x16b2439c1e103ba 0x106420a8067022a 0x45c076487583be) (w 0x97c357411781e2 0x97c05d80ee90ef 0x21ee02f85ee90f3 0xac2386c25f0e19))) (q (q (w 0x15a243ec7af0bea 0x1304117887f8a1e 0xe24370488182e6 0x1bba370c0bf0a96) (w 0x2ec12c4883816e 0x85410487c100ae 0x10e421d425984c2 0x10ee10f86d08873)) (q (w 0x15a2442c1730fd1 0x942443c5510976 0x5f400442518a52 0x1e0a444c1830a53) (w 0x1bc0dc47838452 0x89c004406f836a 0x3ac00c80ee9117 0x47608e80c88033)))))) (q (q (q (q (q (w 0x6f2446c03d0379 0x30412a488f807e 0x224611487c100ae 0x200c2de83ed0afd) (w 0xa0c279858887db 0x224e0c181bc9007 0x138c2be4037806e 0x21c08e489584e6)) (q (w 0x4760b685a4810f 0x1812396c72d06e1 0x5fc0de4605844e 0x6d400d81ba912f) (w 0x66414382529133 0xd7c18b82c69137 0xf44181489d86c2 0x153c2bd43e187c2))) (q (q (w 0x95c0918252913f 0x754286836c9143 0x221c42a48a387d2 0x122c21b878e914b) (w 0xc9c09a84188f1f 0xd1c0618382864f 0x22a61638362914f 0x22ae224819708f9)) (q (w 0x6e603780410371 0x1f9e3e087e700ad 0x22b602980410ded 0x824456801b0369) (w 0x20b2456c6f70332 0x12843a7482d892a 0x12843b2474f8576 0x22be10a888c8ecb)))) (q (q (q (w 0x20b60cd85491059 0x22c6292851908c1 0x1f6a41dc83b06e1 0x5dc22c48b3877e) (w 0xaec1b042ad855a 0x122c1548458916b 0x135440348b7886e 0x21a62668868900f)) (q (w 0x229a3f7c4970fdd 0x152c3c148a78a96 0xae622082b88f07 0x1dca389c5390e25) (w 0x150c39847738882 0x226e2a2889a8e63 0xda401c5951005 0x122c3bf40378942))) (q (q (w 0x1d3e29e874e8917 0x22b23bfc5531025 0x1d9400e481384ba 0x1d961df87ba803b) (w 0x22b62af85610605 0x117a3efc2610fbd 0xc0a45cc53d1032 0x4e245dc4d70996)) (q (w 0x131c18144018802 0x7cc14648bd899e 0x22fe450825302d2 0x8dc117884d1149) (w 0x12fc1e0856c909b 0x1f3e1a387ce9183 0x189a461c4c708c1 0x5cc11b48c5809e))))) (q (q (q (q (w 0x141c18a8500918f 0x23262978802862b 0x1e421a8c09306a1 0x1e9433a48cb843e) (w 0x23360b987428f4b 0x233e10f8271047d 0x1b8a468c4b90959 0x1f412148d38402)) (q (w 0x235e154845a91ab 0x17121b4c36908ed 0x80442848d9826a 0x1df246dc79d10a3) (w 0x152c3bd477d8126 0x237605383728ef7 0x169a46fc3e90e79 0xb2c1b645a782b2))) (q (q (w 0x23404885ae91c3 0x2396154877091c7 0xd721f0c3e10d25 0x134432748e78576) (w 0xe1c303464f900e 0xeae1d58536900f 0x23a603880770375 0x1104444801d0371)) (q (w 0xd7c38788208373 0x941af482186b6 0x12540dc402586b6 0x23ae0b785d88373) (w 0x1b32403c33f100d 0x942366c1810882 0x212a476c18704d6 0x44406a48ef83be)))) (q (q (q (w 0x23ce279805691e3 0x163c2c58589080e 0x23d626486a8880f 0x118a47bc4ef0e61) (w 0xc0a26dc2c109b6 0xd141d948f98582 0x119647c846491f7 0x23f61a483e307c1)) (q (w 0x11043ae881f0a6d 0x226440f48ff892a 0x1cfc23e49018336 0x129c406473f890a) (w 0x1cc01181b2901b 0x240e019801901da 0x39a00ec4950039 0x95c480884700e6))) (q (q (w 0xcc12f819b04a2 0xec0a280f0908f 0x1c560ca87148077 0x1202482c58f0f95) (w 0x1dc280419d833a 0x2162483c4ff00ef 0x1d4c357490987c6 0x24360a280569217)) (q (w 0x1ada487c26b0529 0x4fc02b46b78932 0x66c12c413f829e 0x1d2e161874a9223) (w 0x244e12f819b04a1 0x66c423881f04ad 0x14f43a5484784be 0x245603885028e97)))))))) (q (q (q (q (q (q (q (w 0x14cc0cd801d103d 0x1cec016401d8a42 0x1c74004491785ca 0x3b4051881f0e3b) (w 0x9c17746ef8dde 0x11240ce42ef8036 0x22409088a6833b 0x1bea090c3470186)) (q (w 0x27c00448a7828a 0x229a48dc0991233 0x37c485491d81ba 0x120429982571142) (w 0x97c0cd85490932 0xb140138772923f 0xd52490c869099a 0x24821a5c2a90696))) (q (q (w 0xc144114317862e 0x104c2aa8557059a 0xfa40ea88a30f02 0xd561f48842860b) (w 0x211405880830461 0x208e13a88268107 0xa4c0fe84991201 0x2fc489825704d6)) (q (w 0x209e12f819b0a92 0x8bc149821d0ef1 0x1c340dd816b03fa 0x66c2a4803f0936) (w 0x14cc39f449b84be 0x15ec13584df04a6 0xfa40cd854903aa 0x126c169891e8e7f)))) (q (q (q (w 0x19aa24dc661104e 0x19bc32187798e12 0x1a6c46f8692904f 0x1dde2668776908b) (w 0xa5427181350b81 0xa62271c8230b02 0x236c27148df8402 0x208c04185d10b9e)) (q (w 0x145a2e7c73d09c7 0x20a46dc81508de 0x22490c5c30b9a 0x249607389238066) (w 0x95c48e8121032a 0x48605f854b04be 0x15c0cc890f04a1 0x39c09481450276))) (q (q (w 0x89c004825f0066 0x2fc16a81210452 0x1c72090c3490732 0x26404f888b0a96) (w 0xe6405f825f0242 0x39a090c49b0692 0x65448e871d9236 0x6ea445c25f04ae)) (q (w 0x91e123828d03da 0x91a38dc71b04a1 0x51409d871b0946 0x39a123c03f04be) (w 0xfc12f82471232 0x190a123c2270452 0xdbc271890f84d2 0x19b433387d7066a))))) (q (q (q (q (w 0xe3c24d82390196 0x4ec486491d8242 0x6ea493c0e7121b 0x1bfc13584a30d72) (w 0xfc12f891b032a 0x1cc25181ba8d73 0x4ec0a2871b049a 0x97c44586b901ce)) (q (w 0x1a6a123c247007e 0x29c39e424d8eca 0xe3c12683e9048e 0x1992090c91d0242) (w 0x51407342478712 0xb2c17246b98072 0xa9433186670fe2 0x24381852706c6))) (q (q (w 0xa612f80290066 0x199c13582cb1145 0x4ec3f8c71b0cc6 0x28435c802901ce) (w 0x3cc3f8402984be 0x1ae401482290dd2 0xe6429d80a107c6 0x126c090825f048e)) (q (w 0x1992014c49b0cda 0x484014813b872a 0x198c42d86668053 0x1f5c3f8c66d0dd3) (w 0x29c05f813b0faf 0xa6090849b0052 0xc3c1dc84e10955 0x12b43dd889f0106)))) (q (q (q (w 0x1fc4336866f1046 0x4ee11c80cb0107 0x48424d82470faa 0x1fdc27f42478052) (w 0x12e437184a3026a 0x208c25684df09c2 0xf041dc889f112a 0x1a4c1f4854f0f76)) (q (w 0xe3c1ca868d0d22 0x126c014859f048e 0x27c49340298242 0x91e00481218066) (w 0x11da014c0290cc1 0x1434288857f11da 0x1eec34d449b86da 0x1f5604c80088957))) (q (q (w 0x1fc62d185dd031d 0x10023fbc753006d 0xa54149806303fe 0xa6014866890b7) (w 0x222e0bd82070365 0xdc2014c0290ce1 0x22d2451c33b00fa 0x19c20b48b58a7a)) (q (w 0x1b8c09a829911db 0x225444f882309c2 0xfa43dd83c10772 0xc3443e44e18a9e) (w 0x24761f4836e90fb 0x3b4075806d0df5 0x207a036c54b017e 0x12741764035806a)))))) (q (q (q (q (q (w 0xd416a42ed8576 0x2fc1bd806d01da 0xb6c3c040358a96 0x1d94352406d866a) (w 0x2fc1bd42db8d22 0x1a4619682f286f7 0x1f5a24dc8dd0935 0x199c1f4864309c6)) (q (w 0xdec11c80cb0cda 0x9a4014825f05aa 0x1234165849a86f7 0x1992352c3e909c7) (w 0x173e1f486430b9e 0x237605b809901d9 0x2404f81170fed 0xfc46e84a10e2a))) (q (q (w 0x1c0c48c409f84be 0x1c5612f80bf006a 0xa41bd809f0cd5 0x1c0c48c80ec8fef) (w 0x199439e80a7124f 0xfc46e866707d2 0xa9422d492984be 0x121c25c89091257)) (q (w 0x7e40b58185096e 0xc0c45f807303e6 0xd0400481990f96 0xaf415b80570a6a) (w 0x3c41af86250c16 0x2424134803b022e 0x1c5449480a107c6 0x113412f802911ba)))) (q (q (q (w 0xee1bd803f0fee 0x3ba15ec4a30d21 0x1e821bdc0ed01fa 0xb1422f45358142) (w 0x152c33346918f6e 0x1fde16586628f43 0x9a42e7449b8936 0x19b411c80cb0f42)) (q (w 0xec29380290a6a 0xaec25082f08077 0x26438a45cf807e 0x19aa01ac25f006a) (w 0x122424d47158a72 0x1c541f4866d04be 0x148445380ee8937 0x1cf433247a18a32))) (q (q (w 0x126c01f87a1014e 0x199c1f4853b04be 0xec28c8029006a 0x1c0c48180088077) (w 0x97c05f87831226 0x207224dc19b0a92 0x244c38182571206 0x14341b780a70f43)) (q (w 0x97c33383e90e7e 0xec24d819b0a92 0x2224386403b8052 0x143439f470d892a) (w 0xd239fc3e906de 0x249a01ac0290a96 0x14d240ec25f11ba 0x28c00445358a76))))) (q (q (q (q (w 0xee01d8660914f 0x1a02126c24d0d19 0x211245fc6890eca 0x207405384e189c2) (w 0xb6c27188bf007e 0x207612683e904be 0x1ae4019881f0df5 0x28412f80ed01d6)) (q (w 0x6cc0bf8008908b 0x27c413888b040a 0x51402b81990fae 0x29c050825f01e2) (w 0x27e42280bb016e 0x29c04f803f0fad 0xd4014881d108a 0xa41bd409f8076))) (q (q (w 0x138416d414584be 0xd41268145014e 0xfc04141458076 0x32c12683e9028a) (w 0x20e01d80350472 0xd7c12f810101e1 0x51629385190142 0xfc09d83e90955)) (q (w 0x2841af83b5028a 0x27c28c85270106 0xd601d80350052 0x66c2a4825f0f41) (w 0x20c053873e8107 0x199a041c25f049a 0x97c42280a70e7e 0xd424d80830a92)))) (q (q (q (w 0x19a4330803b0052 0xd612f84e28053 0xa4338403b87d2 0x4c0ac85c68053) (w 0x27e0b9886e8107 0x4ee44e802706c1 0x11d20a2c2710ca1 0x18aa102c5170aee)) (q (w 0x93640b85810aaa 0xc142fd83bd0b85 0x75416685550aae 0x18c47642db86aa) (w 0xdee01082c6860b 0x18ba24dc12d11b1 0xafc23144ab811e 0x15de1e788f889c3))) (q (q (w 0x180431483250b89 0x79c238832589ca 0x1ab41b68581082e 0x14342aa8557047e) (w 0xfa413888170a1e 0x17ee04d88a68b8b 0x8ba314c08b0d89 0x16f2315c07902da)) (q (w 0x1942317c5a310a2 0x1554397473f8052 0x134025880f07da 0x16a42d185d10166) (w 0x23c19b43ed8b5e 0x1cd4238823e866f 0xfa416d83550b02 0x19c20c42db84e2))))))) (q (q (q (q (q (q (w 0x170409a82970b53 0x2cc1f685d10312 0x233c41284ab101e 0x79c12640b384e2) (w 0xd542c081350596 0xfa42e282db0d5a 0x9c41f4884104e2 0x8c404a80b28313)) (q (w 0x20f2059c189043e 0x205c467858103ce 0xa5409681350822 0x32c05983bd04e2) (w 0x5640c840b38e7e 0x936247834a8313 0x198214bc4890f15 0x19ba059c6650166))) (q (q (w 0x123c44242db8eca 0x1e5403e80828697 0x87c11888cf104a 0x1cfc05983490196) (w 0x42c20040838cc2 0xa4c14a81dd00c6 0x13341f286908167 0x2cc46743e58eb6)) (q (w 0x19e413880cb0906 0xa601480830cb2 0x1002041c16b0f29 0x7742d340b38ff2) (w 0xa4c14a870100c6 0x12ae0b6862e87db 0xfb22d3c0a30dd5 0xfb6009848300fa)))) (q (q (q (w 0x20a442e88d310a5 0xa601486708b5f 0xbc02587fb00b9 0xabc2d185b50b9a) (w 0x88411188e50ee2 0xd543fa42af8a2a 0xacc16f82dd082e 0x168c3d785cd0bea)) (q (w 0x88411187710022 0x24c31a40118a2a 0xb7633280290f26 0x422e2c0290c69) (w 0x18b43be8271055e 0x171409983650d96 0x19a416e8665077a 0x168c2da802e8023))) (q (q (w 0x1454110822311ca 0x1d6c18b8868855f 0x8c41dd880085bb 0x145a18bc85d096a) (w 0x35219ec079067a 0x217446945b580ba 0x4600886608ba3 0x11d2317c4df0a05)) (q (w 0x1234167467983ca 0x1e5a167c2e305d2 0x30c1be42e3878e 0x134428443c7868e) (w 0xa3c1a480108d23 0x8416240118aea 0x1cbe0f086b28d5b 0xa540ff812b0ba1))))) (q (q (q (q (w 0x7fc2e8473f8526 0x1df62a487868ee3 0x1c4a3c3c5791075 0x2382389c4cd0d82) (w 0x1b0422f478b866a 0x14e42cc849f099a 0x1e5e01c80f08f27 0x15a389c5990e25)) (q (w 0x1e862518753111a 0x30606080f30111 0x742079c01700f1 0x43c20041d18256) (w 0x1db62a5876c8faf 0x15542ab850d05c5 0x7842e886b485c7 0x15f4149829507e2))) (q (q (w 0xeec1e1854f0f62 0x78430c43f18f76 0x4420783f10526 0x1cf21f8c54f0afa) (w 0x17462bc84a71242 0x8c2062c0c500ad 0x1ad604786198446 0x193a1bdc31b06f5)) (q (w 0x15240ce464f889a 0xf1e2a583c6833b 0x1f7a05ec38d0179 0x124436647df829e) (w 0xd5e29e83568d9b 0xaf23bbc5390eed 0xe5441c403d807a 0x30611480c0857b)))) (q (q (q (w 0x211a3fac5491221 0x15142034495892a 0x1fee2a488fe880f 0xb8a400c53b1041) (w 0x151448242e38a9e 0x12562a48494901f 0x235a3fdc53d0ff5 0x5c42554817891e)) (q (w 0xa4c03187d68957 0xe343e447d7852a 0x143c12047c98116 0xb5240ec10b0ff2) (w 0x66c12d48218716 0x2fc31f425b8a92 0x22dc34448258d36 0x12342448684904f))) (q (q (w 0x210601380089073 0x1c7a422c5990eb5 0x206a423c4a30ea6 0xaec25087050b4e) (w 0x214622188c28b4f 0x12619484d70091 0x117a19cc33906dd 0x12f43044885899e)) (q (w 0xaac18b488b8986 0x222a18bc0930e72 0xe84406488d8772 0x203625687bb061e) (w 0x31e1c180c70765 0x20da45fc16b046d 0x8b422c483787d2 0x1bc404a84390a2e)))))) (q (q (q (q (q (w 0x1c6a378c3350552 0xb2405f825f017a 0x1bc402c873b0cce 0x15a41e184bb0dc6) (w 0x153c3dd83370efe 0x198c337848f0552 0x9cc13a826b0c6a 0x2f633581450cca)) (q (w 0x1744333825f0e2d 0x12fc2bd87bb0776 0x17a41f3854f0ad2 0x19bc13a82710292) (w 0x2f431a8665028a 0x4431c40bd8cd6 0x17462ba828f0052 0x2f41da87bb0cdd))) (q (q (w 0x166439240bd8ba2 0x123c154886e8bd3 0x17a4321866302e6 0x174431a866b04d2) (w 0xfc405ec665017a 0x80c2eb813887e3 0xa540f080630ff2 0x1c242ebc57d0526)) (q (w 0x7843eb46f18a9e 0x103c378866e8e2f 0x1a8a378c0bd0ba2 0x1fe21f8c6f107e2) (w 0x216c14a822f0a1e 0x18f4134863102e6 0xfc405e85d1081e 0x4e402682028c63)))) (q (q (q (w 0x5cc3d785d50bca 0x21bc031816f02ee 0x1412026c293052a 0xf9c2c084df11ea) (w 0x4a439184310796 0x1664149829503fa 0x13209cc32b072e 0x123c1548337081e)) (q (w 0x8bc3eb8734809b 0xa4c207817303fe 0x175409c86c68bab 0xfc405e85d1009a) (w 0x1f2434b404d8c62 0x42c3fc873d05c6 0x193442d8295021e 0x13412f814904d2))) (q (q (w 0x174420783f10c62 0x1c5c149410f817a 0x103c2a787b10afa 0xa5440e885a8273) (w 0x4e435182690c9a 0x103c087804d0cb6 0x1a3a026c0bd0ba2 0x175c02686930e12)) (q (w 0x153c05e85d1081e 0x1742087c04d0d26 0x13434780bd0baa 0x2f41348646817b) (w 0x1692026c04d021e 0x5c40df40bd8c56 0x178c02d80bd0002 0xa6444586e30c06))))) (q (q (q (q (w 0x1dc435a84ad10ba 0x16e3dd83bb0786 0x254087c171046d 0x16a0dfc0bd0273) (w 0x1f2a02dc27304ea 0x60438c88b10072 0x207a1f8c25f093e 0x1c641f885d58066)) (q (w 0x1944321825f09a2 0x9ac138866f00b6 0x2ca02dc04d0c6a 0xa4c14a820103fe) (w 0x16c2e8840f0a9e 0x153c2eb40b38cde 0x2cc02d85d1081e 0x17a42e8405b8cde))) (q (q (w 0x7ba059c05b0c6a 0x14bc2ad83290efa 0x97c3db83e5058a 0x16643608793093e) (w 0x9ac0a28539099a 0x137c37e43e58aea 0xf7c422854d0afa 0x1342e884cd0b32)) (q (w 0x2cc1f2829303fa 0x16c31a804d0ba2 0x2ce0c7847480b7 0x1ab21f2c83508c1) (w 0x1ff4397431b8636 0x237a1f8c57d0afe 0x19aa2bfc79d03a2 0x190c0b581730e26)))) (q (q (q (w 0x11622e8c2690ece 0x3cc3b344398872 0xa6402f836481e7 0x5c079884b03a2) (w 0x1d9c31687370442 0x9d413980f38126 0x7fc17183f088b3 0x18c09580f30126)) (q (w 0x103c22c8293052a 0x130c2b640118022 0x23ca171c3c301e7 0x164c2c585890806) (w 0x10bc27986b087e3 0xffc19483dd0a46 0x157c2b083030b26 0x20cc459865888b3))) (q (q (w 0x178e3bf86be8baf 0x5e22f2c10d0ffd 0x176c2fa82b3062e 0x5c22980030f5e) (w 0xf0c3b387370ad2 0x12d428782210446 0x19a2001c0930462 0xf7435041799166)) (q (w 0xc5e419865e8567 0xd922edc6c50cbd 0xa640ef85e510f6 0xe001866e86cb) (w 0x20cc049801106c9 0x4cc2e8866886cb 0x219a001c00306ca 0x1dc21b2c70f09b2))))))))) (q (q (q (q (q (q (q (q (w 0x202a2f4c2e30efe 0xc36545f587ba 0x1b7447d83028c63 0xffc2c384eb0bea) (w 0x14402b464d8a86 0x193439581f9023e 0xa5409485930e62 0xa3c33386310cd2)) (q (w 0x1cc28240518006 0x1832326c5f50652 0x1fb412283f503ba 0x116439542458156) (w 0xc0c35d864c88b3 0x15342b0855f0b06 0x164c1ff845900a2 0x116608983f480a3))) (q (q (w 0x1422c1c0030529 0x20cc32b405186ce 0x1936465865c8c1b 0xf9c21683b506a1) (w 0xd4619a82cb1086 0x19341a888cb0ca9 0xe6c30685830252 0xd4600183490196)) (q (w 0x196c326c09310e1 0x4ac09782450caa 0x1eac14a82930efe 0x144169860d06a2) (w 0x103c00180110b26 0x1f441fd830280a3 0xa9432088090092 0x1f6c39b85e9076a)))) (q (q (q (w 0x4ac0fe88330126 0x164c14a82930252 0x175c02880030656 0x1cc427583028093) (w 0x3141c1852d068a 0x1cfc19486b303b6 0xeec1e186c9085e 0xb542a287db076a)) (q (w 0x4a414983ff0b26 0x4ac0018295025e 0x212a028c003052a 0x4ac09788730556) (w 0x144c11082950e72 0x1a0c3168293091a 0x14600180510d32 0xf9c42187f70cd9))) (q (q (w 0xa541da8129085a 0xe6c2c980030fb6 0xd24065805106ce 0x5c22985f880a3) (w 0x88c3b387370ad2 0xf0c316850f0442 0x91604982d90fb6 0x1dcc335405180a2)) (q (w 0x15a40b584530972 0x18b428787670e6e 0x5e402480510126 0x46414540518cde) (w 0xd1420280c68233 0xaae10f8650818f 0x19a2028c5d100a1 0x14602883518c62))))) (q (q (q (q (w 0xe0e1c1882106f9 0xeee2a2858f07e1 0xfc62fa86db0d91 0xffc2c986b1080e) (w 0xfc2203c73109e6 0x16ac06285830252 0x1cc4279851907fe 0xe0c028851b0b26)) (q (w 0x146c28c83ff11ee 0xe0a062c0510a3e 0x5e21c1c51f0a32 0x196a024c049018a) (w 0x16ac203865f0a72 0xffc28d85190b26 0x34c0bb82ae818b 0x314049862d0ece))) (q (q (w 0x29c02b80590906 0x162c1c184f30246 0xffc2c988f70e62 0x14428d85190006) (w 0x9a432540038092 0x14e434f876702e6 0xc02880490d42 0xaac31640038c62)) (q (w 0x4a430d83ba8093 0x9142c183b50736 0xd240658179096a 0x12400180510a36) (w 0x14438a866f0126 0x11342e8853e8007 0xd4402880030692 0xc00886708007)))) (q (q (q (w 0xedc1a684388007 0x5dc4364011877a 0x8c404680bc8093 0x154c42a405180f2) (w 0x5f40da40c58c06 0x48e47c888481a7 0x128c0c082bb0fc1 0x91611485fe82f3)) (q (w 0xa4a134c0030cc9 0x213a157c26d03fe 0x139a028c05102e2 0x434478434d918a) (w 0xb2c2468476821b 0xe0e089848286a3 0x221dbc5610765 0x13043b543bb8182))) (q (q (w 0xfc624f8690877b 0x1ca2203c85d10a9 0x10e61b7836d015e 0xc0617e830109b9) (w 0x180a241c78706e5 0x12d642e856d0782 0x1ec42be880d0525 0xcb428345838a9e)) (q (w 0x16240f984b68ba3 0xaec45f846683e7 0x12843ae85288baf 0xadc18145298b4e) (w 0x17a6155822e856f 0x17d61a380b906fd 0x17e624c89010ef9 0xa2270c4a109c1)))))) (q (q (q (q (q (w 0xd141bc8755080a 0xb8c3bf86028bff 0x2fc37742e390ba 0xfc1c4825f0a96) (w 0x186e1d185168c1b 0x18622f1c6b50bc5 0x174c06b4619811a 0x2294024884c8ba7)) (q (w 0x12442746318a9e 0x15ac44685688c83 0x196625c892a8c97 0x188202dc00300b5) (w 0xee42b3465d8972 0x164438546918aa6 0x17c00788ee8d33 0x35c14a82990222))) (q (q (w 0x88411b813301a2 0x244087400f8462 0x43e028840681a3 0x101e19f838906bd) (w 0x224a069c19501a5 0x2324407469f8066 0x1fcc2a28745027e 0x1a8612e82170b2a)) (q (w 0x6f2356c0490c05 0xb8a358c03f04c2 0xe542e746c1817a 0x4fc06e86f88b9f) (w 0x25404786c081bb 0x1f41b740958462 0x8ce04882328d83 0x31a098c1310b69)))) (q (q (q (w 0x42c14a40c78a86 0x16d610b87dc8217 0x19b2248c4910cd9 0x11ac16a46af8d5e) (w 0x13d623584f485ab 0x19b216bc46b05ad 0x111c33644418882 0x13be277866c888f)) (q (w 0x19b223dc47b0cd9 0x11f433644818902 0x11fe23f866c88fb 0x67a242c4850cd9) (w 0x11ac367419f88d6 0x125e24b866c8d8f 0x19b2249c4930cd9 0x126433645498a92))) (q (q (w 0x151e2a3866c8933 0x19b22a0c5410cd9 0x1124336419b8336 0x13a6274866c8893) (w 0x19b2278c4f10cd9 0x65c33642d185a2 0x1b263af866c832f 0x19b2367c74d0cd9)) (q (w 0xae433646db8fa6 0x1b763d5866c8573 0x19b2377c8690cd9 0x1fbc33646f18ee6) (w 0x7be23581ee8dfb 0x19b20dcc1b90cd9 0x674336446b892a 0x12563fd866c833b))))) (q (q (q (q (w 0x19b2387c90b0cd9 0x1adc33646cd8d9a 0x1c4e480866c8d6f 0x19b200ec01d0cd9) (w 0x1fd433646df8dbe 0x1c36386866c8e2b 0x19b238bc91f0cd9 0x20b433642dd85ba)) (q (w 0x1c963be866c8e47 0x19b2395c8ab0cd9 0x1d5c336425b84b6 0x1cc643b866c8e5f) (w 0x19b21b2c3650cd9 0xa0c29145f98bf2 0x153c087466d89e6 0x15240cd8480821f))) (q (q (w 0xcb443044818932 0x154c47547378946 0x15ac2b6822f0466 0x221c30c88810e66) (w 0x65e0cb847e8e73 0x1cfe19f85470a6d 0x15a085c10b07d9 0x2ec12843ed8176)) (q (w 0x98414f86f50e9b 0x1a8614086a0853f 0x1f023aac7c10545 0xa2a3abc5f90072) (w 0x241c09381ed0b1e 0x12642c485870a02 0x16442ac854109de 0x183416a86e08517)))) (q (q (q (w 0x1d7e09f80ee8c1b 0x4fc03480710b19 0x96413e87c10e3e 0x1a613081950c0a) (w 0x12da12cc3950a51 0x111e2ad844709d2 0x11fa294c2bb0ddd 0x1d9e23886058932)) (q (w 0x1bc23b9c4ef0b0d 0x14c4233477d899a 0x206c1ab836288cf 0x1eb21abc53d0576) (w 0x200c02b478784c2 0x1eae22280088f27 0x2419f809b06c1 0x173c0be818305ae))) (q (q (w 0x169e15d853d0b4e 0x17e22e7c1e909cd 0x97410b87b50f82 0x12243b545f98336) (w 0x1e5a3d6c4c102e6 0x128418c414f829e 0xd5e24e83568633 0x223a3cbc49d0e09)) (q (w 0x42c12047b58946 0x42e10f87950462 0x1c40ec8165036d 0x1d5c357406b80d6) (w 0x6643b786f882cb 0xe5437546af827e 0x1ab410947578576 0x17342df85168d5b))))))) (q (q (q (q (q (q (w 0x3543a080b50442 0xc1402f84a907d2 0xee41e086b30426 0x9d408784ad0c62) (w 0x19c42a787bb04e2 0x77c001800f0122 0x4cc30c82990d96 0x1dc2254c6690cc2)) (q (w 0x1eec1dc83c11046 0xa425486348b7f 0x244315884a8053 0x4cc14c8201001e) (w 0x1b2c14c81df0afe 0x1714099890f1046 0xa433786710cd2 0xdac1fb40298cc2))) (q (q (w 0x17c182847901aa 0x56410184e70096 0x213c30b85eb0c4e 0xbec35f879b00a2) (w 0xf041dc80c50396 0x186414c86cb03be 0xdae099800f0122 0x154c18480510425)) (q (w 0x15ac20c88750e72 0xa64365836b0ada 0x85c3c3436b8266 0x12a61ca85a688f3) (w 0xa62c885990051 0x19a22bfc4e90eb1 0x53433443918722 0x165e2cb8668829b)))) (q (q (q (w 0x19a22ccc5990cd1 0xe4c33443d787ae 0x16762ce86688727 0x19a220dc41b0cd1) (w 0x52c33443df87be 0x5260a486688297 0x19a21ecc3d90cd1 0xf6c33445938b26)) (q (w 0xf761ee866887b7 0x19a21eac3d50cd1 0xffc33443298652 0xfee1fd866887ff) (w 0x19a21fec3fd0cd1 0x107433444038806 0xcae1958668883b 0x19a2212c4250cd1))) (q (q (w 0x109c334432f865e 0x10862108668884f 0x19a220fc41f0cd1 0xe5c33444238846) (w 0xe2e1c58668872f 0x19a21c6c38d0cd1 0x54c3344385870a 0xf261e4866882a7)) (q (w 0x19a21e5c3cb0cd1 0xfe433443cd879a 0x50e0a1866887f3 0x19a20a0c1410cd1) (w 0x554334413d827a 0x5460a8866882ab 0x19a2219c4330cd1 0x10b433444298852))))) (q (q (q (q (w 0x10be2178668885b 0x19a2215c42b0cd1 0x103c20444318862 0x102e207840a8813) (w 0xe72198c40f0661 0x103c1cc439d881e 0x103e207859e8733 0xe02014c59b0051)) (q (w 0x16543364381893e 0x53e130814e8b3f 0x59223cc4a308f1 0x984357416584c2) (w 0x48e17e81228b4f 0x17161cb81530865 0xbcc17883130605 0x17ae195850885e3))) (q (q (w 0x13dc40085270b0d 0xf5c214832b099a 0x10b403a84288c57 0x124c220806080eb) (w 0x18c619787208927 0x19a619483d50851 0xebe1d783b10a6d 0xd421d5c3a90755)) (q (w 0x117a11ec513047a 0x23e429586a9093e 0xec629c855b0aba 0xb4a29bc19b0dbd) (w 0x156e391819b0f06 0x127c10b878d10c9 0x1c9c2b784cd0a56 0x19b619484328adf)))) (q (q (q (w 0xec4357c05b0cc9 0xec62b786610eea 0x81c14984031021 0x180a2b7c59303fa) (w 0x1dca158c2b10bee 0xf2418146bf8a82 0xaec403875107aa 0xd041e4860687ab)) (q (w 0x14f442884648dbf 0x76e0ed805688cb 0xf2c39cc3db0605 0xc3c25382128eb3) (w 0x1dbe31184e48427 0x8c229bc5490a6d 0x113c11185170102 0x1d4c28347718092))) (q (q (w 0x17ae25185ea8ee7 0x1e1e19784270ea9 0xbca3c6c32f0861 0xec43ad42f38656) (w 0x50c0aa80568f37 0x55610385048287 0x1d1a103c4ef0d6d 0x13bc1464747841e)) (q (w 0x2b41b8428d89e2 0x128c10b87c4815b 0x1f161fd86be8f6f 0xc4e22f831309fd) (w 0x39a0a5c14b00ad 0x100c0aa47c98176 0x20c23e8c4eb0b56 0xcbc2c747d3891a)))))) (q (q (q (q (q (w 0x1d4c28247db8b12 0x11ac05b870c8fbb 0x1c36136829288d7 0x1fbe29d83d70ae5) (w 0xc3411780950d59 0x11a42b687330aa2 0x11a635a877f0ad6 0x6fe17186b5037d)) (q (w 0x5e00b8015046d 0x26435c80c100ad 0xcac17a40c1816e 0xeb41a642e38946) (w 0x11cc39d811303ce 0xaa43c587bf0f1e 0x1a9a17ac2cb086e 0x16743c3434d8cfe))) (q (q (w 0x1f043e387e6875b 0x127c1f2467f8a96 0x1ae619482c48d4f 0x8bc437883f0189) (w 0xfca39dc76b0976 0x54c15143f38396 0x17f43b747878b3a 0x14342aa836d059a)) (q (w 0xb361f481d50b02 0x18023b7c0650825 0xb3402e82e90616 0x137c164847f090e) (w 0x11c41928413030e 0x8fc0f3850d06da 0x155435580af0e6a 0xfa40ea85570b02)))) (q (q (q (w 0xb4000819080bb 0x16cc2f0830b05d2 0x16ec0278439107a 0xc94243841300ba) (w 0x79c164847108fe 0x137c11f836d030e 0x2bc28685570aaa 0x1aac0ea85810e6a)) (q (w 0x1982000c83707d2 0x11bc40a402d84ce 0x9c4016405d8a16 0xda410241d58002) (w 0x144402e836c840b 0x814121405d87d2 0x145411d836e840b 0x90e25384e48477))) (q (q (w 0xc62166c76f0829 0xed432e43198306 0x210c1668728864b 0xefc11d835511b6) (w 0x9dc13c83e9066a 0x4fa1aac54f0002 0xce437142098412 0x129c09b83230156)) (q (w 0x188420a82cd0826 0x9dc13c827107d2 0xefc31f43238002 0x11c410243398fda) (w 0x9e4394805d08da 0xdcc1f4823b04ee 0x1761f480ab0262 0x1212102c4a70ad1))))) (q (q (q (q (w 0x8ee1af860b0a32 0xda61f084a509c9 0x8ec04581890d85 0x11c416c839d06d2) (w 0x189c40a84df00ba 0xccc28682c90bc2 0xdcc349804f030e 0x1fb409887a306de)) (q (w 0xfa41b3863f0156 0x754000827704f2 0xe741da823a8263 0xb2c0c383330592) (w 0xdbc1b982d90646 0xd9c055805d0f46 0x4c444f84df0002 0x17631a862907d2))) (q (q (w 0xfa419c806d06a9 0x1d9a036c13103aa 0x1e8c1b981870592 0x17403686390156) (w 0xfa4098889f09be 0xc8c1df866480bb 0x1992036c3e9113e 0x754337806d06aa)) (q (w 0xb3409b841480db 0x4de0ea866e8263 0x172c04b80810d81 0x12b400984a70c12) (w 0xf041dc822f0462 0x9c413c82770262 0xd2409b889f0002 0x87c02e80cb00da)))) (q (q (q (w 0x49c206400187d2 0x4e17e8329085e 0x1b61c8832b0865 0x10bc216832b0735) (w 0x4c60ee86b28103 0x4de10081ff0b59 0x4620c4c6590ae5 0x161c2c5858f03f2)) (q (w 0x16a0eac5190233 0xec402641ff8692 0x8ee00183490eea 0x2213bc3bf08d1) (w 0x50402b42798686 0x1dc442a415182a2 0xf042b484bb0e76 0x1d52164c56b091e))) (q (q (w 0x97c0d985a70072 0x59638a8164859b 0x246a191c8a70d25 0x169c12480e7044e) (w 0x97c2ea82170366 0xd4428883708493 0xe9420443398596 0x2412f80c086ab)) (q (w 0x1be406e80e70066 0x92412a85270dfe 0x1bfc2fd829d04be 0x1e1a12ac25f053a) (w 0x1dec15082550732 0x956124825f053a 0x13f42c680450011 0x6f40cc819500ae)))))))) (q (q (q (q (q (q (q (w 0x2dc05d80df0366 0x97c15080dd04aa 0x11612f82a10f6a 0x1a220dec6a50b39) (w 0x209212ac1bd0b36 0xa3c1a682550b36 0x59412f81bc8543 0x191438486e6837b)) (q (w 0x6f400481690382 0x15c06582a10ce2 0x149412880b70176 0xe440787c10f96) (w 0x6d40d9803f0066 0x594124825f053e 0x1c2424f8696837b 0x240b481c10c92))) (q (q (w 0x15c1508671037a 0x94429280b70176 0xe440787c10f96 0x1db40d9803f0066) (w 0x97c065829f036a 0x3aa0b4c24902ca 0x4fc12f814f07da 0xe433f8682837b)) (q (w 0x1f520e0c25f007e 0x4fc0ca825f0032 0x1140b48199037a 0x65405b89188493) (w 0x5a40cc81bd0492 0xb2c3964045808a 0x82610485a682d3 0x2ec125874500ad)))) (q (q (q (w 0x1bd414d874c8493 0x11412f82cd053f 0x66402282488543 0x69c3aa42498542) (w 0x824022825f0072 0x654124871d0542 0x11612f82090542 0x68c01c87c104a1)) (q (w 0x16320d3c04504be 0x69c07383ad0206 0x85437c813f04be 0x4fc07342098f82) (w 0x1d7a10ac25f0df2 0x26c10a42498df2 0xe4c07842a1816e 0x1a9433342cd82a6))) (q (q (w 0x59416a86e104be 0xda63508670869b 0x97c01182cd069a 0x5921a6c663008a) (w 0x1e343e0403b8076 0xdb60a987870b3a 0x97c01d80a10599 0x1c24133869a8077)) (q (w 0x5ec0be86490d2e 0x198c022803b0012 0xa840b282d50dc2 0x82201dc369069a) (w 0x4fc34a80ef0d4a 0x1be412881d30d1a 0x97c11480b70f06 0x99c34941d382ca))))) (q (q (q (q (w 0x1a3c35086950e12 0x240bd817d0c8e 0xeb42c642cd808a 0x54c3c380f10f82) (w 0x2fc34a868d0d4a 0x8c00f82150d42 0x198c01d81d3059a 0x6940d6816504be)) (q (w 0x97c124403b808a 0xee251803a834b 0x21e400486f50e3d 0x4fc12f83950e92) (w 0x183416b82a10dee 0xa8400441ad82ca 0x92613f874c83a7 0x97c0ae829f0e3d))) (q (q (w 0x1c2412a415d808a 0x1914342868b04ab 0x1a6a150c339053f 0x1a5c32487090b36) (w 0x1d1435082a10d3a 0x15c0dd81870496 0x85405380bb0dea 0x74c0c1802302fe)) (q (w 0x59412f860d035a 0x5fe0ae86f7008a 0x10940d6c7370731 0x6ec018824b0e8a) (w 0x2fc37a805705ae 0x7c10a81bd0176 0x59412f80270046 0x5fc37b813f008a)))) (q (q (q (w 0x26410a40278076 0x5740138009016e 0x65448d40278076 0x6b43c3403b842a) (w 0x7e00f803082bb 0x2104013834902b9 0x2ec02b8195016e 0x92c0b280bf05ae)) (q (w 0x68412f81990076 0x8c0044031808a 0x65405b81bd0177 0xc402281990076) (w 0xbac1cc832e8063 0x128c1cc401f803e 0x2400f87c10f0e 0x6ec0138349008a))) (q (q (w 0xc412f82490dea 0xeac206401f81ba 0x99c083853f085e 0x16743e0824f0b1a) (w 0xe643c383ad0412 0x5f40b184790d42 0x9c1a4804502c2 0xc412f82490dea)) (q (w 0xe64104403b81ba 0x944013834908f2 0x7c12f80b70062 0xcbc219401f8076) (w 0x167420683a50f82 0x54c350836d0f0e 0xc412f82490dea 0x209c351403b803e)))))) (q (q (q (q (q (w 0x5ac045870704ce 0x51c07840dd82fa 0xec00f80dd020f 0x97c0228165004e) (w 0x92437a81bb0946 0x41a013c03104be 0x9c05d801f04be 0x11400f81a5016e)) (q (w 0x85438180ba803f 0x7c05f854b0f06 0x7e022825f0062 0x69c05b801b0011) (w 0x191a00dc045003e 0x1a34347869504aa 0x20ec165829e804f 0x70445b86968063))) (q (q (w 0x7ec26f816b0062 0x146409d802702be 0x6bc034852701be 0x68c12480571136) (w 0x6c0b0817b02fa 0x36c01c87c10546 0x2fc06c80450356 0x7c01f81a7014e)) (q (w 0x5f441c825f02ca 0x11400f803f0036 0x21440e4401b82ca 0x1d4c10788a10a32) (w 0x5f43f580d303d6 0x7e12f8227032a 0x482013c033112d 0x1fba018c25f017e)))) (q (q (q (w 0x10fc2d0403b8b26 0x1fc2022c3510f1e 0xd1c060406983ce 0xcdc00840bb84be) (w 0x19ec154824d046a 0x6ec0b58183090e 0x1c6c10e81ed0366 0x14c02a81990df6)) (q (w 0xe2433986750062 0x39c076838d071e 0x2fc12f800b0066 0x2ea008c01b0a96) (w 0x24018c7830332 0x152c05f87030022 0x199c04c801184be 0x2fc38180111232))) (q (q (w 0x46333825f0a96 0x152c1228703048d 0x2fc12f82510332 0xb543f140998cce) (w 0x6640cd8057024e 0xfc01c881f0eda 0x2fc12f80ef0032 0x4200cc0990cce)) (q (w 0x264094826b052a 0x13433840198032 0xa1c0f681b30306 0x4412f80cb0332) (w 0xcc00c83890132 0x2fc12f81210cce 0x97c38180090cce 0x4633380bf0a96))))) (q (q (q (q (w 0x199c008825f0061 0xfc1cb82f28023 0xfec1e5842e8033 0x26610787b48063) (w 0x6205dc32d05dd 0x1d8418040198946 0x15c05d81848183 0x2ee25187530f42)) (q (w 0x9fc3e086f50f65 0xff421740d384ba 0x10c41eb839a81b7 0x50c15140dd885e) (w 0xd0440040df8b3a 0x1e5a073c3cf0aba 0x1a43e940ef888a 0x5c43e40698f1e))) (q (q (w 0x21bc3f482210446 0x88442f4107845e 0x63a090c6190fe2 0x4ee239847703ce) (w 0x5760f481e10525 0x139a0afc5930db5 0x794149415d82ba 0x58621b847510e6)) (q (w 0x16542cf8143085d 0xc3418482e882c7 0x5ee2ce85ea82cb 0x34e0cd849701a5) (w 0x23520bfc4990a0d 0x154c3014185844a 0xa43cd41a18aa2 0x145c1d1856a8347)))) (q (q (q (w 0x69e001804c834b 0x90207bc00501ed 0xe4436f41ab84de 0xcfc1c2835e835b) (w 0x113c30d8602835f 0x12fc11787bb0ee2 0x6ce2a784ad0976 0x6f629e84670d79)) (q (w 0x116a0e0c33f0739 0x7041ae41c982e6 0xe142d841c186c6 0x17602e863a83a7) (w 0xcc20f0c17d01dd 0xcac35c407780ee 0x4f609e814a83d7 0x2f42878171045d))) (q (q (w 0x63a0a5c4b50ad2 0x7a433c41fb83ca 0xdc408988e083d3 0x1fc42f0833b009e) (w 0xb2c23981e70276 0x4b409a85bc8227 0x8261c286d88277 0x16e1a4805b05e9)) (q (w 0x35210ac7270fdd 0x19601582e700ca 0x71c0e281f108f9 0x7b60f68588838f) (w 0x13ac3ed84cb0fa1 0x8962c7858a83e3 0x6e2108c2110c85 0xb720dcc55b0336))))))) (q (q (q (q (q (q (w 0x1f8432142358762 0x3ce1e080f28483 0x10a2122c1510861 0x1c92123c32b0b26) (w 0xf6c159401d803a 0x1c7c0cf42498606 0x23a40298071033f 0x1c628383150662)) (q (w 0x1a32125c1810c85 0x18f2126c63b0006 0xcac2e2424f8006 0x1e6c2bb823484a3) (w 0x92211ac6ef0a72 0x6043584255879a 0xcac12241818942 0xe441eb88a8848b))) (q (q (w 0x1344321427f8a76 0xb4c44480ee853f 0x3be19f834304f2 0x153c44a82730b05) (w 0x192c24d829884e7 0xa86139854f0b7e 0x1244159c4cf0625 0xa5e1658296859b)) (q (w 0x7216ec13d085d 0xaf43ab401d81a6 0x194a069c53d0a62 0x4541c142bd8022) (w 0x996132864285cf 0x222c0a542eb812a 0x8c40b6808d11c6 0xbbe10f822f10ae)))) (q (q (q (w 0xbce26180bd0341 0x190a107c20f0c85 0x135c321430d89aa 0xcb626586428627) (w 0x7120ecc1d90c85 0x73426e41c5839a 0x70e0e18642866f 0x190a0ebc1d70c85)) (q (w 0x1c443214047808e 0xd3638c8642868f 0x190a1a8c8bb0c85 0x136c32143698d9a) (w 0x5e60bc864286db 0x190a1b9c3810c85 0x734180438187e2 0xe0e35b86428603))) (q (q (w 0x190a035c06b0c85 0x15bc3214207840e 0xe963a386428747 0x190a0aac1550c85) (w 0x73405d40998132 0x3060e680c08177 0x190a0e3c1cd038d 0x7c43214027804e)) (q (w 0x6060c08642839b 0x22720f8c24f0cf5 0x7c4347424f84f2 0x13641ed870a83e3) (w 0x127c42843ad8a72 0x112c0e184b6877f 0x58409084748387 0x178c31185c702ba))))) (q (q (q (q (w 0x5c110807f00f2 0x1bb411b822f097e 0x221c21b87950e86 0x7ec23a407f8912) (w 0x18c435415d8b9e 0x574149829510e6 0x168c2f386230bba 0x10dc244822300f2)) (q (w 0x6ea031c16f02ee 0xc340415d833e 0xc34941618c6e 0x1ac198419f8c7e) (w 0x92c1b6829f0702 0x4432b406b841e 0x2be05781aa8377 0x117c45c80230dd5))) (q (q (w 0x422011c29f0482 0x23040d041ab81ea 0x20bc21941fb914a 0xb1c17e83290cd2) (w 0x7ea111c35b004a 0xf52120c6190c82 0x133c15c435b8a7a 0xd6c3a8830305ae)) (q (w 0x127415d82ed035a 0x6b61c8832b0a7a 0x1aca15cc3d906b9 0x77c06b85e50056) (w 0x97440980de8057 0x215206bc217093e 0x52c42e80bd05e6 0x6ae04e81aa8297)))) (q (q (q (w 0x17aa128c59d04a1 0x234428042ed841e 0x9ac06f42f38b3a 0x153c26f84f10afa) (w 0x60206fc49905e6 0x13942bd41818422 0x212402783a10c4e 0x153c13987bb04ea)) (q (w 0xbce14f86f0809f 0xd6e09b805110b5 0x10041aec0510b59 0xf5609586b286db) (w 0x15f43d883a10425 0x174a1f0c4ad0a9e 0x1dc408343f183a2 0x1864068814a8803))) (q (q (w 0x104e24484ee81a3 0x3c4075803907d9 0x1d7407740f182a2 0x1c8c2488441092a) (w 0x64e0be819281df 0x96404d83431055 0x216212cc53d0576 0x22043374343876a)) (q (w 0x69c384867c87db 0x120220ac44d0692 0xb2212c435086e 0x10e62268349034e) (w 0x151c16885ff05e1 0xe3c01f84a30dfa 0x19c421c841485a3 0xe3e3e2867085e3)))))) (q (q (q (q (q (w 0x22d20afc32b02bd 0x19f21c3c33f070e 0x6fc31f44158f4a 0x1ea40f687628873) (w 0x134c1ed85050cda 0xf7c38544458b32 0x166426485870a32 0x14640f9444b8ab2)) (q (w 0xcbc34c80570a3a 0x13242ac8599083a 0x166420187dd0806 0x19ca0f9c4c909d6) (w 0x7cc225416182c2 0x3e41db41f389d6 0x46429387a90606 0x16640f98759085e))) (q (q (w 0xf2c12443b78ab2 0x112e29c86a68493 0xedc029875905b9 0x9fa16ec59903e6) (w 0x7dc13180fb1132 0x13e4291811f00ae 0x17cc1a084f709f6 0xcbc21380810076)) (q (w 0x16642ac84210eb6 0xb7419481f30606 0xca40f98303018e 0xb7419582d50842) (w 0x2062ac85990d7e 0x892063c3b30605 0x13dc38540fb8a8a 0x15642c585230a32)))) (q (q (q (w 0x12e4245866a83ef 0x1d6c35f85190e16 0x31a112c5990ab2 0x1a6402b851f023e) (w 0x8942c384f709e6 0xe4c33181f70cca 0xcac21080fb0102 0x166416e8329065e)) (q (w 0x198a040c1f30ab2 0x2041cb83e70f16 0x199c2ac803b0cca 0x31e145808107fe) (w 0x24c11b81730749 0xe6c0f882690cea 0xffc01d80c70c6a 0x20420d875b083e))) (q (q (w 0xfec47a85990ab2 0xfec18140818102 0x7cc2ac85990d7e 0x89408c409389a6) (w 0x10b403a868f0d0a 0xfec1e5862b048e 0x7cc2ac85990606 0x31e26984cd0102)) (q (w 0x5cc04984b90e86 0x1a62049c0c7061a 0x1d6216807503aa 0x15642cc83fb0796) (w 0x1d2063c0930102 0x24c04085590b32 0x13cc0f6850480eb 0x7cc063830281f7))))) (q (q (q (q (w 0x4663e9824c818f 0x46433a82f50ced 0x7c40b084370aea 0x142416b803d090e) (w 0x137c277815100ae 0x3ec08d876307fe 0x1ea43368075088a 0x31c1ed83ad0652)) (q (w 0x166404080930076 0x8343f2403d8ab2 0x10cc1ff839a80eb 0x100c3c9408182c6) (w 0x166434c81f70a32 0xf419787210ab2 0x31e0f987590127 0x50c01881f30e71))) (q (q (w 0x31c2cc803d00ea 0x100c37a817a81f7 0x50c07d81630102 0xec2cc80c700ea) (w 0x1d1201dc03d0ab2 0x1bd402b85050b0a 0x1d401d81630806 0xc439c8599007a)) (q (w 0xec0a981f30b32 0x9240494031807a 0xc60f985630062 0x18c40fb403b8ae2) (w 0xec01e859902c6 0xec1fd86a88077 0x15ca018c1f30062 0x15fa01dc5210a5e)))) (q (q (q (w 0x112a01ec32b092e 0x1d626482ff0886 0x1a3a01ec5990079 0x243a040c67b034e) (w 0x31e018809385e2 0x132410a80810cca 0xc4338859905fe 0xd24063808081f7)) (q (w 0x31e13380310ce2 0xe140d780fd0cd9 0xa9404f866a8233 0x103406e80ff063e) (w 0x243c269832900aa 0x51206ec0310b32 0x6c40d4829304a6 0x4f4282801303fa))) (q (q (w 0xe4c01680dd09ea 0x1fbc29681190446 0x7bc06386650a76 0x134c19487a90076) (w 0x20e407d83030eb2 0xc433882670b32 0x19c417880808027 0x134c25181ee8077)) (q (w 0xcac01885990606 0xec33240c78026 0x166417680dd8062 0xbfc26480fb842a) (w 0x4c1338599018e 0x4c1ef879a8027 0xf41f240138b32 0x12441ed83d70eb2)))))))))) (q (q (q (q (w 0x1e6c29c84cd0882 0xb4a01ec0130b32 0x31e39581970a8e 0x111c280803b03ad) (w 0x1664009866509d2 0x1264133803d0062 0xbc41a3403b8026 0xca404080130932)) (q (w 0x19c42cc803b0606 0x1994133803d0062 0x4c24c85088077 0x23d401d82150652) (w 0xd4c338403d8b32 0x3fc24c84fe81ff 0xca4009842f07ce 0x1fbc2a683d7042a))) (q (q (w 0xc447a85990076 0x4a414c802c8027 0x4e01e81fd0026 0x19d201dc43b0ca5) (w 0xf6040804d05e2 0x19ca026c1a70cc9 0x3fe33281a70c9a 0x4661c586710102)) (q (w 0xecc2cc80f90859 0xf2c1fc855d068a 0xe1408c40f98026 0xc42cc879b01f2) (w 0xdf207cc0130796 0x3e431a80bf071a 0x4c1fc83450a96 0xf2c0a4842c817f)))) (q (q (q (w 0x3e631a85990026 0xf2c3cd82fd01f5 0x19c207dc5990026 0xea44878535007a) (w 0xf2c3cd863501f2 0xf601885990026 0x4c1e5879b01b9 0x3ec07f40dd8b32)) (q (w 0x1e6c04080dd061a 0x19c42cc80130796 0x1b201ec03d0062 0x14ec07386f301fa) (w 0x4c1e5879b007a 0x2334335403d8b32 0x324002827e81f3 0x1202042c393010a))) (w 0xf41c882d30a66 0xc9817e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,69825498636343),(1,5704785945),(6,2415992837),(7,53330676228116),(8,12282175574),(9,16980328544),(11,565253),(12,110514207400032),(13,12953510041),(14,8449514115399297720422),(15,1044961019913592985),(17,604184865318384903032535195692),(18,9003002018649834406021),(19,8560118009299960111148),(20,2105597),(21,22065220718420842986545172),(22,2072640),(24,17114832992),(26,55314001523069623699431497),(27,1031434827935907973),(29,864791190791782445),(30,139102718001248),(33,80999801004296306214174724),(34,255041944922787768852172390404),(35,9731940396),(36,218259836411922),(38,125358553686081),(39,314474552821518699560308301840),(40,26642587673),(45,31435871794170939535073345),(46,7895891080516546781208),(48,8707908163813708046537),(49,311992930234619795431993270309),(50,3837251568588969656337),(52,2089338282685950343301798641680388),(53,633896030834882848182382633004),(54,9445723874768790487136),(55,1044936279761125521),(56,5192886188118604533581723072258145),(57,12819243169),(58,1139539913710665928),(59,633897239908289924001361887329),(60,26642636804),(63,4649142513159855677476),(64,1026937276158959716),(65,1351735),(66,42041460293418259501902823704533065824),(67,117658147291287),(73,1144053406458749013),(74,68725181399085),(76,905324691178332204),(79,57181383196717),(86,391858252256043027),(87,391848905400533023),(89,727941992397229695915889377314),(93,564561413742308451658564173869),(94,218256078159876),(95,1139528916111122528),(96,71637267513869819693924397),(98,1783494179029786700),(99,1071984268086108262),(100,76472417268392441351553120),(104,563003285775425561),(105,1031449123533430937),(107,69218382739866198041886816),(109,77379370009131377726054496),(110,1139527266842968109),(111,58337459990928344589582432),(114,8560081975006121369749),(115,77380587534778690275287240),(119,1126025815219691622),(120,65288783485263500138414176),(121,68725986926637),(123,119857371897989),(124,125351574167597),(131,468429892221468708),(133,4362584119),(134,34636696854536),(135,572025878662717465),(137,17282053276055626999782160999536263172),(139,7969822189595405746312),(142,1787953793560887300),(144,243219671262896132),(145,73753109117679898526916813),(152,220700573614456848),(155,1783461189855322142),(156,5704622085),(157,1765464384605634593),(159,106114550341785),(160,88521357598816),(164,10805780576),(165,4612122917072286138372),(166,12953329760),(167,972883632652976273),(168,95668317397088),(169,106113677860960),(170,9445804952206936621100),(174,70124486759219518130684007),(175,1148528417710063712),(178,490949539156008968),(179,75566940623001156505100451),(180,3837386685926860963862),(188,125908377215020),(189,1062960025931481184),(191,1153052360450637926),(192,1031434828539699244),(194,30239120072723),(196,5192923331761572758872115863396388),(201,8560320671284668424328),(205,12282290278),(206,1044943977483362406),(207,1135023664531472449),(208,217711691915340),(209,16980418780),(210,563017030208020530),(213,8117553797859323830412),(214,125908377215072),(215,9003002018100078084192),(217,69827377799218),(220,73752924506099231457738854),(221,117658012532790),(222,71335072956957909446852658),(223,8389304365),(224,604181237950558181843465830497),(225,9224444023324233981996),(226,95668988559405),(227,74357498213457430378758189),(228,486445941139210285),(229,220459195646028),(230,633902378359595184926246043692),(232,1783461189653897241),(233,1139528917520121952),(236,8707655929794820931628),(237,10604380207),(240,125908377215139),(244,468430992672546863),(245,954878033189175392),(253,217711691735137),(255,8523522113),(258,68727664926827),(259,1153061708177915948),(260,9076798001594171441248),(263,1450028),(264,12953460780),(265,4095668131704727093292),(266,9445872506201683099744),(281,55528692850693),(282,9445872505103245181030),(285,139105065934913),(286,3800421132487614685207),(288,68726255525913),(289,1648378493828644910),(290,77379443782593026330927200),(293,15369281580),(295,604183655912936424538922713220),(296,990902431893364832),(298,128657692524640),(300,1031448573777617049),(301,855784546460942438),(306,1581100),(313,69827377504303),(315,8389402709),(316,117112149655684),(326,1076465876876902502),(331,495452590638293065),(335,15906676780),(336,572025878662881325),(341,1490995),(342,468429893161000965),(343,35737819275309),(344,32039855012065095822385156),(345,77380255538428507475165389),(347,1053962173867958469),(348,972894630654935136),(350,864775246866546742),(356,563017030409396297),(358,77380255538426858006224998),(359,12027664489611946131464),(360,968384433689403494),(362,13423403111),(363,14362927207),(365,138546988720213),(369,972888033585070176),(371,6375792671),(373,106111261384754),(374,1153051260468592684),(375,563003283426615321),(377,1099004214166470700),(378,38085000704554443385512009),(381,222658218901580),(384,1135037413527871533),(386,53332622581777),(390,16980484140),(392,3911142140323983687756),(393,15906480172),(394,1153052362061488304),(395,1135007169977688089),(396,1099004218328031365),(397,116561655931021),(401,76168304069934186304077908),(402,130306959990909),(403,436899746289295377),(404,14027432032),(405,14027399264),(406,15906725932),(407,14026940512),(408,941364485729419361),(411,9298226494919463764013),(412,463918595274227734),(414,982961267046057394157905920004),(417,972894630654976093),(421,59380406493229),(422,125906430525484),(423,3984965149814021595204),(424,15906586668),(426,1004424227301081185),(427,8449599694788474732692),(429,3542067630216162156574),(430,207190323884138512),(434,633901773896676368766224408678),(436,134155787354156),(437,38085775481317438251343897),(438,3541982052476319416336),(441,15369535532),(445,125357748953229),(448,1153047412648312876),(449,1153052362329079852),(451,1031442526463664276),(454,119311441272928),(455,9445858986051112845408),(456,119311307448416),(457,119311307055200),(459,119310501748832),(460,977398781112287329),(462,977398780306587745),(465,9408911431616407543852),(467,9076793500193768792262),(469,9076897086833958805682),(471,9076897086833690034331),(472,16980599013),(477,7748456758760933851268),(478,563007134804320292),(479,134156191047844),(483,999917878961954963),(484,121510733455456),(485,139103053766752),(486,14832853088),(489,16980459741),(490,19646852556846721954684944),(492,14832803936),(494,14832738400),(496,4686035999657470443564),(502,16912261165),(504,14610114065644189286417),(505,32040076422541273759055902),(509,140202699612256),(510,122610244640864),(511,140202699579488),(512,119990389093255471486894152),(513,140202699120736),(515,9003002018100078125204),(516,1004422578033639521),(517,1144036915529629793),(519,1157564759123951713),(521,140203772420197),(522,1135028616360886336),(526,122610379268192),(529,141302076940384),(530,108863932899427),(532,9445732885817342951520),(533,8191345279406278180960),(534,9445732885817342558304),(535,9445732885816805687392),(536,9445732883617782431840),(537,9445723876418527690848),(540,1134990674685698072),(541,6778445869),(544,15369789542),(548,15235047526),(556,12913288357932669026327),(561,1062977070777794724),(562,8560320698775345209508),(565,1031424930250555494),(573,9076870068534930620518),(574,9076870068534930358374),(575,1071984267951915110),(577,38387232159450402956763158),(584,15638241382),(585,1062975420436652134),(587,15638012006),(588,1908838),(596,1031441426146336871),(597,29318849409574664082276370),(598,8523849836),(624,1062975419631042693),(625,55617339782617703566205001),(628,16040943718),(631,17114718310),(634,1144045712696524903),(657,1153061708313116862),(660,1139536614101950566),(667,130857253134438),(672,17114783846),(676,16577388646),(685,8449509606851800621158),(705,572025878998425662),(713,17249067104),(715,141304358510688),(716,17249050720),(718,17248559200),(720,3689546993468761587716),(721,216056316706820),(722,218255339962372),(724,436899744678412305),(725,1153061708850094302),(727,309514329593226966059486396461),(730,1153051262348558529),(731,3252489),(733,213858098855952),(736,220455168622608),(737,216061149134924),(739,3099206139966084235268),(740,3252501),(743,1648386740300103743),(744,9445804950007443751057),(747,73753182891143744343056404),(748,2535571103424877847793002120101892),(749,138550679928852),(751,3252519),(756,1490980),(757,1153051260469248096),(759,4648863263041232551952),(760,3350847),(761,1139532766214004890),(762,9076770979995400216723),(763,3252549),(764,110513872101478),(766,3252551),(769,217710416576588),(770,130855172620390),(771,8449599696438547857609),(772,224307486343244),(780,204819),(781,549493036850831410),(786,1130524467246309524),(788,1220663),(790,5704663065),(791,1062977069368344687),(800,218259836313618),(807,130307496837164),(822,9445723876418326364256),(835,900820541996081253),(840,68726725288027),(847,8560320675682781962373),(850,55617339782617703767531593),(854,32947139699608022293979154),(855,14228119617),(857,220701673461628944),(858,696339),(861,15905824890),(863,1153061709118423142),(866,450580),(867,100067035111527),(868,1031441426146426982),(869,53330676531225),(871,1103509465343647846),(872,6778404909),(873,1351730),(874,15906611325),(875,9003002018649833939091),(878,140203102093414),(881,3911115109377417396240),(882,1153052362061512897),(884,963880278333046806),(886,56631627382820),(888,1099008066819752038),(889,9003002020299303198868),(890,12953460894),(896,4161200166),(898,8560320698775009566884),(902,35737819283503),(903,828762947354427494),(905,8560118013149995991142),(907,977389983072723046),(910,6789131490235948122248),(911,1044936280432205960),(913,125907370434662),(917,1108016365787439206),(919,1108014716520284262),(920,824255499100815462),(921,8389361715),(926,51682885672982),(927,75566866754954021261688934),(928,25993897523213369436422148),(929,59380540940324),(933,8449581680390569140357),(935,1062978720045375689),(937,1450142),(942,1044961022799683717),(944,1139531116543770772),(946,69827377766485),(948,8389492835),(949,563009334029361188),(953,1153052362061512862),(954,16980598910),(955,1139536614974365860),(956,125352849416237),(958,1139544861512597606),(959,8389353557),(960,50583374045252),(962,50583374045204),(963,7121298997547969486944),(964,91813382119474),(965,463922444504834121),(967,463926292795432998),(968,391847256133091353),(970,450596),(971,1031448573777617060),(972,37782510824076075449327632),(973,140754468774108),(974,1783495275789672464),(975,9003002018100078518420),(977,3691298838),(979,68726725304412),(981,125909316288644),(982,68726389776429),(983,213857293451268),(984,69827377741886),(986,905324691983728793),(987,9445728381117667025089),(988,1153027620231119008),(989,8523849820),(990,8389361700),(991,47834460635158),(992,106115691372688),(993,131407546130650),(996,55617339931267281554931848),(997,9076653868811560362128),(998,14832099453),(999,9076798002144061104275),(1001,495452590436966473),(1003,3542202739855123136536),(1004,524332),(1007,869278850789572753),(1011,64986884076261718724296848),(1012,59380608049188),(1026,53330676416537),(1027,1031445275377049801),(1033,8560190076241860485272),(1034,572024230268117079),(1035,486444290798067748),(1036,1022435876964696212),(1044,53330676473887),(1049,5704704025),(1052,125357748199527),(1053,4058752127208035762198),(1056,108312969625746),(1057,51682885673030),(1059,905324691111264392),(1061,1697253593662961614852),(1063,26642513945),(1064,1099007517265797284),(1065,32040113293503725050454064),(1066,1783494180103602273),(1067,8389402715),(1070,8389484589),(1073,1153052360450842800),(1081,468430992672432175),(1082,14610258206123582955552),(1087,8389492787),(1088,8389435437),(1089,64382716314359581811826824),(1091,8389484645),(1092,15369281682),(1096,74356059178275094559613072),(1104,9076626847213796245663),(1105,47833453600787),(1110,17114816716),(1111,8560194579841554874513),(1112,1112518865903722660),(1115,463926292661215268),(1118,15906676954),(1123,6778363924),(1125,47832917008409),(1126,59380540940333),(1128,15905841277),(1136,463922444504809545),(1139,8449599696438547783828),(1141,2535571103425283883332055081304068),(1146,16980484314),(1148,1053968221517553861),(1150,128657693253756),(1158,11678261401),(1159,2072620),(1162,8781713156152967176329),(1163,79792941346134117385961476),(1165,10872889493),(1166,572010484829143062),(1169,89070710702217),(1170,55616565168012887017554066)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475728,get4 s2475728 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475728 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x11fc27b80db0519 0xa5409484990336 0xb4c17e821504d6 0x4c1e580bf0722) (w 0x17ca06dc03d0b32 0xbf4043808507fa 0x96a042c3930682 0xf404280c901b6)) (q (w 0x16641e5879b017e 0xf2c3cd80f90026 0xbf410a830d0972 0x19ca042c0130b32) (w 0xc34042867b0696 0xbf410a83910972 0x166400983cb0f36 0xf648780dd007a))) (q (q (w 0x20402680930ce9 0xf2c3cd80310ce2 0x19ea040c5990026 0xf41e5879b0076) (w 0x20417e8215061a 0x199a01dc0130b32 0x232c118808b03a6 0x1b42042c21f04e2)) (q (w 0x1e6c042865b0556 0x854186803d0796 0x4c2cc808105fa 0xc601886710076) (w 0x38c0708141108d 0x1bcc012800900da 0x18d41c986d701ce 0x14ec1e5879b0062)))) (q (q (q (w 0x4c2cc80810682 0x192012c2670027 0x123c03481130152 0x19f2018c2cb0f1e) (w 0xf640d7403b833e 0x94344403d8116 0x1a62a7881480cb 0x160c26184bd009d)) (q (w 0x1a6c000865e8103 0x21e35d86f0810b 0xeac0448359078d 0x226061833f075e) (w 0x1f0414d832f0a11 0xe4c1e4835e8127 0x1dc27f40a98682 0x2fe1ff867080ef))) (q (q (w 0x12fc227861b0621 0x30e443856b0ad2 0x104c1d1815f0cc5 0xc2c22a848f0912) (w 0x19c4475856d0622 0x30c285854f0aa6 0x1864001822f0466 0x81a061c8871102)) (q (w 0x22042ba859300c6 0x15a425c821f110e 0xfc43ce40638a1e 0x18c33882730f62) (w 0x8b432085d90742 0x221c440861902ee 0x143c2b487330442 0x354018874080c7))))) (q (q (q (q (w 0xa64244805f020e 0x212c31181d10486 0x24430c80030c82 0x15ec13a8273046e) (w 0xaaa018c5690f62 0xca44568303039a 0x150427783a30a0a 0xc4338807f0b26)) (q (w 0x18c188839f0742 0x1ccc2b484b9097e 0x143c2898221043e 0x30c44388810006) (w 0xd7435940318482 0xb3c15281bc80c7 0x5ac0ac86f1008a 0x17f442785a500f2))) (q (q (w 0x11614f808d0122 0x65429883bb00ad 0x6dc23082630332 0x10424f824b069a) (w 0x80414f83730586 0x22c088806300b2 0x6b414c81df03fa 0x1fe14a80cb051e)) (q (w 0x45433886e90db9 0x35402f806304ea 0xa6414a81df00fe 0x1fe0d6803d05a6) (w 0x199a061c1ad0cc5 0x12341b681e502d2 0x334095812f0186 0xd6c14940c3807a)))) (q (q (q (w 0x12b2061c12b0186 0x30c36e86710102 0x4bc0d6803d05a6 0x1e742c1408180fe) (w 0x1b740b58671109e 0xbe426240c385e6 0xc3c06dc3c50193 0x1ccc308861f0ad2)) (q (w 0xc117884f0a1e 0xbdc06440dd8062 0x1a0c24681648193 0xc3c2b5850d06de) (w 0x6841e2856a81c3 0x184406483f501c2 0xba2064c61f0c2a 0xc1c1b78683091a))) (q (q (w 0x154c0d083f50616 0x3242b4856d0a1a 0xc30a81d104e6 0x198a064c12b0062) (w 0xc441838045808a 0x15a42b685530aa2 0x3860d683d90006 0x76a022c3090089)) (q (w 0x184c32a85c10776 0x6ac1e28339008e 0x154447c856b067a 0x56c1ec86ad094a) (w 0xb0c13c81590f46 0x692023c5a502ae 0x38402280470aa6 0x55c0ad82c30012)))))) (q (q (q (q (q (w 0x8b406485a506e6 0x33404080c301ba 0x4a4097812b019e 0xf41ec82d300fe) (w 0x2440458003035a 0x164c338403d811a 0xf84095836c808b 0x11e2a7856b052a)) (q (w 0x144307861d01b5 0x11c13a879d0b76 0x153c2b4856b061e 0x153c1f0856a808f) (w 0x83c24c802680a3 0x20608e813680ff 0x4ea046c6c703b1 0x1992061c23f03ba))) (q (q (w 0x7fc33840c984ee 0x23c255890e819b 0x23e3ca82e70d8a 0xf9c01486bf031a) (w 0x23a067c23b019a 0x1944067870104da 0x4b409b408f8cca 0x1b4414a829300f2)) (q (w 0x68c487866b0272 0x16ac2c5826b07a6 0x33404785450052 0x23e1f386650476) (w 0x1e5425580810e19 0x324047866e8103 0x326064866e811f 0x10a040c8290101)))) (q (q (q (w 0xa4c09a813b03c6 0x168c2dc81370532 0x10e117822100f2 0x2c403cc73d0021) (w 0x10c0b685a30b9a 0x4e400186350472 0x44403c40b18d6a 0x18d4058812d052a)) (q (w 0x23c48786650006 0x243c06440798192 0x4e40408650811f 0x1e404786650d6a) (w 0x1ad408e822e80f3 0xbfc09140818272 0xc31a408f8a7a 0x9d435940b18cca))) (q (q (w 0x19ba028c27300a2 0x3363358031121e 0x105c24782df013d 0x43408a85b3005e) (w 0x8040b980430f5e 0x4cc30c82950532 0x1b4411088c70122 0x19ba017c0cd0cd6)) (q (w 0xc4147802f0026 0x12e443f40138cd6 0x14c404585d70462 0x14f41c8860711ce) (w 0xc33283d90026 0xc61fd8670805f 0xa52017c02f0cc5 0x8dc0e7802f0056))))) (q (q (q (q (w 0xf4118850f0ad2 0x4c00186650a7a 0xac09783d48057 0x15a428981cf10e6) (w 0x8dc0b58087091a 0x14f401e82310a1e 0xbc00186650026 0x7a402385ee8057)) (q (w 0xa64149812f0256 0x5ac043848d0056 0x8dc362850f0a26 0x1134017803d0462) (w 0xc33280130a7a 0x11d42a882048057 0x144137812106d6 0x1b2c0ef844d00c6))) (q (q (w 0x14f40b582f3100a 0x52c00186650026 0x186442b800f0122 0x15441b5402f8056) (w 0x11d410985790ad2 0xc142d0841902b2 0x1b2c226802f00ce 0x14f40b582f3100a)) (q (w 0x52c00186650026 0x4cc42b800f0122 0x2152017c02b0c32 0x142c21f843d0b4a) (w 0x14f40b582f3005e 0x52c00186650026 0x186442b800f0122 0x77c059402f8056)))) (q (q (q (w 0x15a410985130f2a 0x201442788750a1e 0x113442b814b0d96 0x8842d185dd0026) (w 0x3c048802f045e 0xda430c802b0266 0x52c00186650a7a 0x186442b800f0122)) (q (w 0xda2017c0130056 0x1a405a403d8a7a 0x84c2e6827b01aa 0x15a42d1804b00be) (w 0x21d428782210406 0x1e5411785e70bda 0x77c009844d109e 0x2440a588050d96))) (q (q (w 0x18640998857001e 0x101420740438056 0x3d4035839d0766 0x14c400483d10de6) (w 0xaec16188f90a56 0x118c428846102ae 0x121c021816b0b42 0x32c147829f005e)) (q (w 0x1994009853d089a 0x52c04585630006 0x186442b800f0122 0xf8c0d1400f8056) (w 0x4e00980030cca 0x3e009800f0cdd 0x44391836705a5 0xae06982588027))))))) (q (q (q (q (q (q (w 0x1382017c0250cf9 0x14e43be40438306 0x12e00d8812808f 0x5ea028c20f0701) (w 0x127c00f405f842e 0x7612e801c803f 0x15f2031c53906c9 0xe5c12240678a9e)) (q (w 0x21e22082cc80d7 0x6e2048c25f01e1 0x6c06b409f8026 0x8e29e80228167) (w 0x222049c29d0125 0x151433840898452 0x3362a18670816b 0x19c2067c55f0ce1))) (q (q (w 0x150433840d38ac2 0x35e2c8867081ab 0x19c206dc5950ce1 0x13bc33840dd8b0a) (w 0x38e275867081c3 0x19c2078c4f30ce1 0x101433840f58502 0x3ee144867081f3)) (q (w 0x19c207ec2870ce1 0xa1433840ff8506 0x4362cb8670820f 0x19c2088c4030ce1) (w 0x162433841138a46 0x46e2c386708233 0x102a08ec57509e9 0x15d4207411f8aea)))) (q (q (q (w 0x137c14b80e08243 0x4a63a988628247 0x47e1bf8125023d 0x1bca092c0a10571) (w 0x294004412b87a2 0x284203409d813a 0x4be0708604825b 0x1d82099c4970ba1)) (q (w 0x4d629d83cf0312 0x124403184e900ed 0x941d88235099a 0x4de224816680c7) (w 0x4e606980cf0605 0xa6c197811d0a0d 0x46a09dc7c104fa 0x66c0da413d816a))) (q (q (w 0x11409e41418932 0x4e41c78302827b 0x1dca0a2c0450287 0x46c08c841d024e) (w 0x1b92093c49901aa 0x56e251832b0b3a 0x15e08380ff00ad 0x7e408e815d0072)) (q (w 0x3fe02281268073 0x57605f80cd0411 0x16940c7833b0159 0x139c0ba86230bbe) (w 0x1f4c3a1815903ce 0x57434d878f0596 0x1a2409382d5086e 0x1b5402284b9004a))))) (q (q (q (q (w 0xcdc25284b1095e 0x1a8a056c025063a 0x12e41da80ad0ada 0x2b61e48351004a) (w 0x56605f80cd0235 0x1a4c24782a9069d 0x1e9a0afc6890d46 0xd420b0c4b9076a)) (q (w 0x58422b8173079a 0x12e4056815f0972 0xc0a0b0c025076a 0x4e40934163879a) (w 0xc740b0883901c2 0x6842b34161808a 0x8f411f818b0b4a 0x44c09e826b0cb6))) (q (q (w 0xb2c1f383711146 0x5415380ff0f16 0x1a5c3c283350f02 0x11425c83b502b2) (w 0x941da84b902be 0x4e4056868f0d0a 0x58a00ac31d02c2 0x5618e8015095e)) (q (w 0x5600a83cd1179 0x52056c31d0605 0x15b401d40ff8946 0x44c03984310722) (w 0xcac02281290222 0xed416b8019004a 0xcac02285070972 0x12c40228127002a)))) (q (q (q (w 0x15c08881128077 0x141c01d821b0dea 0xcac02280ad01fe 0x56201dc3cd002a) (w 0x11418e803b0272 0xc9401dc3cd0f86 0xed41ec815e80e7 0xf3403988bd0972)) (q (w 0x12bc0ad40ad804a 0x2b418e83cd0606 0x19f41ec804c815b 0xf3403988bd015a) (w 0x140a056c0250076 0x3fe05685010846 0x199a093c0250cdd 0x14ec00080a10f3e))) (q (q (w 0x247209ec65107c6 0xd7c0768333014e 0x4412f83e30142 0xe5429d803f027a) (w 0x3c31a40ed809a 0x3b601280ed027b 0xa942f486ed0e2d 0x134296862506c6)) (q (w 0x17a20adc00f0c6a 0x23d446680e70e2e 0xb4c0ad85730972 0x14ec1f180a1080e) (w 0x5cc014800f0c6a 0x3b4335804d121e 0x110c47e40e78cde 0x462076c3570f2e)))))) (q (q (q (q (q (w 0xb4a0adc0e101b6 0x4620afc47b02b2 0x38c25b416181c2 0xa6418286b282c7) (w 0x15c09c815a82cb 0x2d408c416781aa 0x4c4149416981ea 0x41c1aa41318e02)) (q (w 0x5d6257811b0232 0x141c18a832f02cd 0x374217417b81c2 0x1264086817a81bb) (w 0x173c41d417b842e 0x62605587910596 0x53407a825d0f71 0x44403540f5821a))) (q (q (w 0x1ce03984288317 0x125c099831502cd 0x38c0aa413381b6 0xc41ee80ad0606) (w 0xcac21884330222 0x3dc0844155808a 0xdec16381110062 0x114036866d085a)) (q (w 0x49405083d90292 0x3f4089406d8726 0x15602a818a81ef 0x42606780e302b1) (w 0x10a207bc0f101ed 0xee01d83510062 0x4ba088c0e10705 0x5cc40b41138336)))) (q (q (q (w 0x66c30241258982 0x38402a812882b3 0xf0c0d041298656 0x1fa42b685690092) (w 0x1ab43ca40498d6a 0x19520c5c65702cf 0x4440c582f502ce 0x12425c84bf05da)) (q (w 0x59e35a88870efe 0x50e19683130285 0x59e0b384890222 0x48c02d81430705) (w 0x5241cb815480b7 0x1a24247805a8287 0xcac01d85ea80b7 0xee02d820f072e))) (q (q (w 0x198a02dc1670d36 0x12425c811105ea 0x1a1c09740498022 0x50c16980490912) (w 0x199402d80110076 0x11433280030c6a 0xf341ee83028077 0xe3405f8149085a)) (q (w 0x1cc2f540498212 0x114024405b8656 0x18d433586610076 0xee33086650006) (w 0x4a2024c0e102fd 0x10ec32f4073808a 0x48c16981588223 0x1c3a091c2d9116e))))) (q (q (q (q (w 0xfc00c805505ae 0x5cc02281230d12 0x6fc088825f0d36 0x82c03541238cd6) (w 0x494022866300b6 0x48c1c680bf0cd6 0xd9c008811080b7 0x1994335812300b6)) (q (w 0xc21c405b8076 0x198402d86650076 0x3c31a806d004a 0x23340bd40038cc2) (w 0xc33582650982 0x197c21d82648077 0x3d433580030076 0x582001c0250006))) (q (q (w 0x9dc33e403b81aa 0x1ae38f884080b7 0x128c3da88830686 0xb22036c395007e) (w 0xa4406141118aca 0x6443e983f68187 0x6140ef85cf02ca 0x5dc04b810b0186)) (q (w 0x87c42988290ed2 0x170c3b586c502de 0x185c30185df0b92 0x1a4417d86270396) (w 0xa540ef827a8247 0xdbc20883eb0532 0x48c04b807d0376 0x180c30485c90be2)))) (q (q (q (w 0x1dac0bb83c10d22 0x15a428782310a1a 0xa941a18389110e 0xd242b6876908aa) (w 0x9b4371407d8c6a 0x25e42b88290262 0x97c00882cb0281 0x83c2db89170ca2)) (q (w 0x5ac229809703f6 0x1ccc285822f055a 0xc9c25f84bb0ad6 0x1f631a807d0222) (w 0x142c2a882b108a9 0x15a40bb83c10772 0x25e1a4876b0ada 0x214c3cc80c30b51))) (q (q (w 0x1ccc42b85c30216 0x30e04b84bf0976 0x1944331825f0131 0x8bc0b580c30217) (w 0x10040fd40c38e66 0x25c1a480c30aca 0x1f6064863500fa 0x6140c38923036d)) (q (w 0x354070872b00f6 0x5dc0b786c50b8e 0xd24107879502d6 0x8bc0b5810a812f) (w 0x25e04b85690a1e 0x194412f806d0cc5 0x11443ca822f0e66 0x1224243820f012e)))))))) (q (q (q (q (q (q (q (w 0x32403e8635091e 0x19bc33080030cd6 0x1b64878661001e 0x19aa03ec7610605) (w 0x16ba04bc06d07da 0x3c31940c3855e 0xe5409582b68217 0x123c0e441238142)) (q (w 0x1f415281230cc6 0x15cc25c84d30992 0x19ac3ba806d01ae 0x1e429d83e30142) (w 0x211a03ec0970006 0x4960ca82271142 0xee01d80fb0e1d 0x1b407d80fd0175))) (q (q (w 0x24343e480ba81fb 0xb5c07e811901e2 0xfc092891b0076 0x25c06b877500da) (w 0x44a01dc25f016a 0xec33982d3116e 0x10ec32982bd06ce 0x19ac036807d02e6)) (q (w 0x123c09a403b8cca 0x132406081230ce6 0x1dd406b857311ea 0x1b4050866b02e6) (w 0x25c01d853b07c6 0xee330813d00fa 0x1eb4337406d84ce 0x102203ec66b00da)))) (q (q (q (w 0x1f7c0a7811b06ea 0xcc409c8301020e 0xc5409985010546 0x126407082170092) (w 0x35401d800301b6 0xbac344404980fa 0x41c15586f50266 0x36c06a815b02d2)) (q (w 0x85c18a409781c2 0x123c04b80bb8272 0x25e07080db090e 0x25c060c3bd0cdd) (w 0x284024409782e6 0xec0a3868104c2 0x12410b81328093 0x38401d866b091e))) (q (q (w 0x1f404b80c100fa 0x1b401d866b02e6 0x1a2417786548093 0x41c37a81330c6e) (w 0x36c06a815b02d2 0x123c05d809781c2 0x30407080db090e 0x1f401d800302e6)) (q (w 0x994024806d0cd6 0x39c33040038076 0x99c337403b8006 0xc3bc803b0093) (w 0x1b625680028077 0x19f203ec1f50239 0x134132803b121e 0xde205dc03b0006))))) (q (q (q (q (w 0x19a060c3a7023e 0x1d94001406789be 0x87c0d940bb8176 0x99207ec0030cd6) (w 0x39c01781078076 0x3c330402f8006 0x1f5a089c1070c6a 0x1e3c3e981e70af2)) (q (w 0xc335866309c6 0x46612f80110196 0x1c4c12b80d9049d 0x66c03f86cf033a) (w 0x46424c85490e62 0x19ac16984250cc2 0xec1c98107041e 0x44c008836704be))) (q (q (w 0x220c03582e280ff 0x1fc251803f0132 0xe4c01d820f04be 0xaac0d9406b8226) (w 0x1ac01780030cd6 0x1ae0838660805f 0xbe001802f009a 0x180a026c3490176)) (q (w 0x19ac25d81110802 0xee4001854f009a 0x194a026c02f0782 0x1fe083800f01fa) (w 0x26600180e70cf9 0x1e5432a82d10cad 0xec1c184df00d2 0x264001802f0242)))) (q (q (q (w 0x19ac25c848f08a2 0x13602687ba805f 0xc03f8635005e 0x262017c1070132) (w 0xbc034c10700da 0x1360268002805f 0x264335802f0912 0xec4878069020e)) (q (w 0x16410e87ca805f 0x160c135804f045e 0x19ac25f84bb0006 0x122433584510a92) (w 0x1ac0078635009a 0x41c04c802f0cd6 0xe01d890f00d2 0xf4001402f889a))) (q (q (w 0x23c39781448077 0xc06a84410922 0x7412e809e807b 0x14f40e0401d8006) (w 0x14f4001404d8006 0x1662508002809f 0xa034c2bb0005 0x1334001406b8a72)) (q (w 0x1fe24f800280db 0xa04cc29f0005 0x118c001409f8886 0x36623080028177) (w 0xa073c45f0005 0x117400140fd8586 0x4461608002820f 0xad2089c4cf0005)))))) (q (q (q (q (q (w 0xafc001402f805e 0x47e0c180028233 0xa091c17d0005 0xd340014125898e) (w 0x4be3ae80028253 0xa030c0610005 0x22240014037806e 0x4ce38280028263)) (q (w 0xa09ac8b10005 0x1d3c0014141917a 0x53e32780028287 0xa0aac8070005) (w 0x1d2c001415991f2 0x5863bb800282b7 0xa0b2c1790005 0x144001416786e6))) (q (q (w 0x10e021800280a3 0xa0b4c6c90005 0x1bc4001416f8882 0x5de391800282e7) (w 0xa023c0470005 0x12a400141798ab6 0x5fe34f800282fb 0xa0c1c3190005)) (q (w 0xd5c001418588d6 0x62e2328002830f 0xa0c6c5370005 0xec4001418f8566) (w 0x65624980028323 0xa0cbc1e10005 0x68c001401f803e 0x21e0438002833b)))) (q (q (q (w 0xa0c0c1810005 0x64c001419f8496 0x2ce05980028327 0xa0d0c3870005) (w 0xac00140238046 0x3be07780028057 0xa0d1c2f30005 0x16d400141a5877e)) (q (w 0x4e0098002834f 0xa0d4c5290005 0x23c00141ab835a 0x1d603a8002811f) (w 0xa076c0ed0005 0x18c00141ad8f56 0x12b425c81728007 0x5ac2f44063809e))) (q (q (w 0x68a0b9c66f00c6 0x38406341a3809e 0x1264097807b0012 0x1e540b888570296) (w 0x5cc0b781690346 0x215c06840c78106 0x31c319803b01a3 0x51408482d2818f)) (q (w 0x5bc0478045007a 0x5cc06384990356 0x11c0b9403d8ac6 0x17602e8632808f) (w 0x11c041810b0059 0x53c0ca402d82e6 0x5040698096808f 0x11c31f800f0cfa))))) (q (q (q (q (w 0xb4a023c2d9032a 0x46c23d814101f2 0x1264043813900ee 0x3540b780db01c2) (w 0x19f4016804f008e 0x5ec01e863f001e 0xf431f800f0cfa 0x35c001403d805a)) (q (w 0xb6016803d0352 0x13201ec08902b1 0x19f2023c0fd014a 0xf4169404d803a) (w 0x13c0b7819501ce 0x4c425988d10a92 0x1264031817701de 0x13c007804d031a))) (q (q (w 0x3ba007c635005a 0x3e016800f0322 0x3c01680e10319 0x3c0158012801f) (w 0x12da01ec173005b 0x3e40c58303020e 0x8ac04d87cf06c2 0xcfc39f8137038e)) (q (w 0x11f409c82d30712 0x38424c808f08f6 0x354007804f02de 0xec01e800f0056) (w 0xa4001402d805a 0xe016800f0056 0x3e02e80d10109 0x2ea016c7650cc9)))) (q (q (q (w 0xc064403b854a 0x1e4330403d84ce 0x60a01ec003007a 0x6fc132404d8a42) (w 0x12e4256866e80bb 0x1982031c03d00be 0xc03180778d5e 0x1994316863480c7)) (q (w 0x18c03982ab0006 0x2543324063807a 0x1ce155800304ca 0x1cc34983170c69) (w 0x98406f40738006 0xf40398127042e 0x21e10f809480e7 0x1ce001807300ed))) (q (q (w 0x5bc070804502bd 0x21c329407781aa 0x1140c78138810f 0x1dc28d816f01c2) (w 0xf424c806300e6 0x17e401ec03d004a 0x5e4098806e80c7 0x97416985210fce)) (q (w 0x12640bb801d0096 0x198401e80630336 0x612001c0030162 0x1efa009c013007e) (w 0x4c001401d88b2 0x47c13c4003807a 0x552009c18706c6 0x99406d800f0f9a))))))) (q (q (q (q (q (q (w 0x197c04180ec807b 0xf60cb803d013a 0x65c034804f0025 0x18e06886348027) (w 0x12c40ba406f84ca 0x4c00788fd0286 0xf4037809d0342 0x502007c265032e)) (q (w 0x18404e801307a2 0x65c02c800f0a4a 0x6642928890801f 0x6d409988af0012) (w 0x164108819f006e 0xde031825d032e 0x23f41e881410285 0x3c01b809d0026))) (q (q (w 0x344132400f832e 0x3c009c6930c72 0x1992007c66f00ba 0x60400740378056) (w 0x1760df866e807b 0x3e0078037007a 0x85c092813b0545 0x97402c805f0b3a)) (q (w 0x12b401840378006 0x494089842f0606 0xcac2ce84b9015a 0xf6007814d00be) (w 0x10bc0188037062d 0x17c34980ad0282 0x5340d5832b0b3a 0xc6007803d0c7e)))) (q (q (q (w 0xcac2ce83cd0f6d 0x3e007803104a2 0xe5403480590045 0x3e133800e8047) (w 0x36403d80470359 0x8c425c85c7076a 0x5ac0b8816d0f76 0x13c31f822f095a)) (q (w 0x3443374031801e 0x1fc13282ab0062 0xed409686668063 0x153c02780010ad6) (w 0x48c42040378ca2 0x3ac0a081350172 0x4b409583610182 0x13c042833f0712))) (q (q (w 0xb5401b807f0142 0xc0a38261001e 0xb434940318062 0x2452016c2670062) (w 0x69407e8041023a 0x67c0b381290132 0x18d2018c003009e 0x12c018866f021e)) (q (w 0x6c12e807f042e 0x6c009802d001e 0x99c16d8267005a 0x994031866e8027) (w 0x1c40718038805b 0x98403f82170546 0xc600180db001e 0xc403880f1027d))))) (q (q (q (q (w 0x3c130807f042e 0xb4009800301b6 0x4e133802d0036 0xfca016c1230315) (w 0x15ec2be83a1022a 0xc3c25c850109be 0x153c2b584ad10ba 0x1fc2ce80250cde)) (q (w 0x4940494031842e 0xc201bc0030276 0x2ca018c2650026 0xde2ce800f006e) (w 0x15ec1f781bf0621 0x12e4261850109be 0x153c25687bb10ba 0x120c3c840398b3a))) (q (q (w 0x2ac24682cb043e 0xe431a80650cbe 0x3c03f8217006e 0xc40018013004a) (w 0x19c280403184ca 0x1e1c13584ad0972 0x167403f821704c2 0x5ac3c481b4806f)) (q (w 0x197c155826b045e 0x85c00d82610f0e 0xc4012803700fe 0x3c331401b8026) (w 0x141c00a80dc8063 0x5602b832f034e 0x199c419815d0cc9 0xde00182d50c6a)))) (q (q (q (w 0x123431a885d0311 0x228c05e86230006 0x5c411880370596 0x1944001800f045e) (w 0x3c00a40378556 0xc2007c217021a 0x4c00d8265006e 0x12400d801301ea)) (q (w 0x98400787b8802b 0x6c0a9810d00fe 0x210a007c013002a 0x14c08e4013803a) (w 0x4440d285010662 0x59c0cf820f02ca 0x1fc027809900a2 0xf8c0ce40158006))) (q (q (w 0x7600786608037 0x72018c6d30349 0xe60658037827a 0x41f480350ca5) (w 0x1eec1da812d0cee 0xdc027817d0ce6 0x52000c00f0006 0x158c09080010542)) (q (w 0x33c0e14001801e 0xd84004815901c6 0xe240ad85f50256 0x26402780cd067e) (w 0xc01b802305aa 0xdc0118662802b 0xc8431787d28047 0xa9406c82e1086a)))))) (q (q (q (q (q (w 0x1fc1078167033e 0xc165848d0132 0x5402786670046 0xb400440158002) (w 0x56c2fa812b035a 0x13c066833f0712 0xc01b802b05aa 0xdc06181ba8047)) (q (w 0x245c0b8800c805b 0xba006c03905ca 0x17dc2db800d002e 0x3cc01682cb018a) (w 0x1fc0118663091a 0x217442b802b0692 0x5400080370006 0x19bc01b80a1003a))) (q (q (w 0x56440c40018036 0x2a41c981a50316 0x1fc01b8001009e 0x82c27680fe802b) (w 0x1e543de865f0122 0xd7c1b083b502b2 0x5ac091811f04f2 0x2a41c9807f002a)) (q (w 0x9401b8001009e 0x5ac06c40158002 0x143c2b482370972 0x6b4045804f0462) (w 0x1fc00a809b0146 0x7c2ed4017806e 0x22c1a480170646 0x9401b80150136)))) (q (q (q (w 0x5633280018002 0x3c000807900b5 0x2340db4017802a 0xc0cf80330042) (w 0xbfc03e401b806e 0xc18d82c503b2 0x1054215401d8002 0x54407483770d5e)) (q (w 0xe5c00c819305ae 0x140c022801d007e 0x6c00481eb00a2 0x67c1078167002e) (w 0x3c000809900fe 0x5e4878003006e 0x97c00f80270011 0x6e01b807f041e))) (q (q (w 0x4641714017802e 0x7601b8033072e 0x6421480bf05ad 0xc022832b072e) (w 0x21c00b4019806e 0x3c33e8015001e 0x7600e80088043 0x10b2011c1bf0029)) (q (w 0xe3405f810904aa 0x9e01b8149008a 0xa941cf81410175 0x1a6c165800d0026) (w 0x18543d785b3004e 0x1e540b680810d6a 0x123410f800b023e 0x8c032865f0012))))) (q (q (q (q (w 0x5403f86af003a 0x17aa005c0010006 0x15400c8753015a 0xea009c037008a) (w 0x16cc1cf800d0282 0x238430a87af07ea 0x1ad419a82cb015e 0x9c0b8869b0102)) (q (w 0x19410f848d0f2a 0x48c00980230cbe 0x1abc03f800b02ae 0x2e00080150006) (w 0x400b802100f2 0xe64299804c801b 0x86407d81170f96 0x2d4019817f0ea6))) (q (q (w 0x7c1b387650012 0x3403f801104be 0x3c01b80010cfa 0x5443e44017802a) (w 0xcc0bf820b0ea6 0x1fc12f801f0012 0x5e0068017006e 0x1efc0a880a71249)) (q (w 0x238416583e701ee 0x7c00983350cc6 0x1abc022801104be 0xc00a803700f2) (w 0x3600680170002 0x1ac0ce803107a5 0x2409181608027 0x260368043035a)))) (q (q (q (w 0x674004807507a5 0x762004c00d0002 0x83c07286c70206 0xdc0018099033e) (w 0x194c3148008801b 0x7c48d4017801e 0x5e01b80170012 0x2c004807f0019)) (q (w 0x6c000801700f2 0x3602e80148017 0x4140ce400b8016 0x1f62004c0090016) (w 0x2e007867d0046 0x14200ac0010d5d 0x114000816703d6 0x1e40048005002a))) (q (q (w 0x1600680010016 0x82c0e2400b921e 0x27c07181630a02 0x360c8806d07a6) (w 0x1e4329821f0025 0x40078005004a 0xdc080871c8027 0x1c3528673007e)) (q (w 0x140128079033a 0x4412f8009016e 0xc01b800f0026 0x1c03f800d0002) (w 0x14014819d0012 0x16 0x0 0x0)))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h14 h26 h28 h29 h33 h44 h56 h58 h59 h60 h64 h84 h93 h94 h120
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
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
  have u67 := (R (R Z3908 u29 29) u93 93)
  have u78 := (R (R (R Z3964 u14 14) u29 29) u93 93)
  have u97 := (R (R Z4052 u29 29) u93 93)
  have u39 := (R (R Z4054 u29 29) u93 93)
  have u103 := (R (R Z4055 u29 29) u93 93)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2475728 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1196,Z2415,Z3663⟩,⟨(R u1 Z396 1),Z1586,Z2644,Z4105⟩,⟨(R u94 (R u78 Z694 78) 94),(R u101 Z1901 101),(R u120 Z2907 120),(R u94 (R u78 Z694 78) 94)⟩,⟨(R u84 Z903 84),Z2221,(R (R (R Z3236 u59 59) u64 64) u191 191),(R u84 Z903 84)⟩⟩,⟨⟨(R u65 Z68 65),(R u57 (R u26 Z1244 26) 57),Z2472,Z3820⟩,⟨(R u78 Z479 78),(R u94 Z1647 94),(R u84 Z2689 84),Z4151⟩,⟨(R u71 Z746 71),Z2011,(R u121 Z2934 121),(R u71 Z746 71)⟩,⟨(R u84 Z997 84),(R u37 Z2278 37),Z3317,(R u84 Z997 84)⟩⟩,⟨⟨(R Z189 u67 67),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u121 Z2516 121),Z4000⟩,⟨Z531,Z1755,Z2771,Z531⟩,⟨Z791,(R u121 Z2096 121),(R u121 Z3036 121),Z791⟩,⟨Z1050,Z2343,Z3386,Z1050⟩⟩,⟨⟨(R u7 Z341 7),(R u84 Z1437 84),Z2589,(R (R Z4050 u29 29) u93 93)⟩,⟨Z583,(R (R Z1839 u44 44) u164 164),Z2817,Z583⟩,⟨(R u65 Z845 65),Z2167,(R u121 Z3143 121),(R u65 Z845 65)⟩,⟨(R u7 Z1139 7),(R u78 Z2373 78),Z3505,(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u84 Z1213 84),(R Z2430 u103 103),Z3670⟩,⟨Z436,Z1598,(R u60 Z2649 60),Z4112⟩,⟨(R u78 Z700 78),(R u37 Z1908 37),(R u120 Z2911 120),(R u78 Z700 78)⟩,⟨Z928,Z2253,Z3259,Z928⟩⟩,⟨⟨Z141,(R u121 Z1277 121),Z2482,Z3825⟩,⟨Z497,Z1726,(R u37 Z2706 37),Z497⟩,⟨Z758,(R u120 Z2051 120),(R u121 Z2938 121),Z758⟩,⟨(R u84 Z1003 84),(R u101 Z2313 101),Z3323,(R u84 Z1003 84)⟩⟩,⟨⟨(R u78 Z293 78),Z1381,(R u121 Z2529 121),Z4009⟩,⟨(R Z541 u67 67),Z1765,(R u120 Z2781 120),(R Z541 u67 67)⟩,⟨(R u78 Z797 78),Z2117,(R u121 Z3040 121),(R u78 Z797 78)⟩,⟨(R (R Z1073 u69 69) u93 93),Z2356,Z3415,(R (R Z1073 u69 69) u93 93)⟩⟩,⟨⟨(R u71 Z361 71),(R u94 (R u78 Z1546 78) 94),Z2593,(R (R Z4058 u29 29) u93 93)⟩,⟨Z594,(R (R Z1844 u44 44) u164 164),(R u120 Z2833 120),Z594⟩,⟨Z859,Z2185,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z859⟩,⟨(R u7 Z1149 7),Z2388,Z3548,(R u7 Z1149 7)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u120 Z1223 120),Z2439,Z3745⟩,⟨(R u26 Z454 26),Z1614,(R u120 Z2674 120),Z4135⟩,⟨(R u7 Z722 7),(R u37 Z1915 37),(R u57 Z2926 57),(R u7 Z722 7)⟩,⟨(R (R Z940 u3 3) u20 20),Z2260,(R u120 Z3292 120),(R (R Z940 u3 3) u20 20)⟩⟩,⟨⟨(R u84 Z179 84),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z2486,Z3941⟩,⟨(R Z514 u3 3),(R Z1734 u33 33),(R u101 Z2734 101),(R Z514 u3 3)⟩,⟨Z776,(R Z2059 u103 103),(R u121 Z2942 121),Z776⟩,⟨(R u84 Z1014 84),(R u101 Z2322 101),Z3328,(R u84 Z1014 84)⟩⟩,⟨⟨(R u71 Z320 71),Z1388,Z2554,(R (R Z4034 u29 29) u93 93)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1799,(R u120 Z2792 120),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨Z802,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z3110 57),Z802⟩,⟨(R (R Z1097 u30 30) u150 150),(R u78 Z2362 78),Z3427,(R (R Z1097 u30 30) u150 150)⟩⟩,⟨⟨(R u71 Z367 71),Z1560,Z2613,(R (R Z4064 u29 29) u93 93)⟩,⟨Z598,Z1868,(R u120 Z2839 120),Z598⟩,⟨(R u26 Z881 26),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u94 Z3204 94),(R u26 Z881 26)⟩,⟨(R u71 Z1167 71),Z2401,Z3612,(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u120 (R u84 Z1227 84) 120),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3756⟩,⟨(R u78 Z467 78),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u120 (R u84 Z2680 84) 120),Z4142⟩,⟨(R u71 Z739 71),(R u101 Z1937 101),(R u121 Z2930 121),(R u71 Z739 71)⟩,⟨(R u84 Z948 84),(R Z2270 u124 124),(R u120 Z3304 120),(R u84 Z948 84)⟩⟩,⟨⟨(R u84 Z184 84),Z1341,(R u57 Z2493 57),Z3951⟩,⟨Z523,Z1750,Z2753,Z523⟩,⟨(R Z780 u14 14),(R u57 Z2076 57),(R u121 Z2977 121),(R Z780 u14 14)⟩,⟨(R u84 Z1020 84),Z2332,Z3375,(R u84 Z1020 84)⟩⟩,⟨⟨Z334,Z1392,(R (R Z2565 u58 58) u178 178),Z4043⟩,⟨Z574,Z1818,Z2796,Z574⟩,⟨(R u1 Z814 1),Z2158,(R u121 Z3132 121),(R u1 Z814 1)⟩,⟨Z1125,(R u78 Z2368 78),Z3488,Z1125⟩⟩,⟨⟨Z386,Z1572,(R (R Z2620 u59 59) u179 179),Z4072⟩,⟨(R u94 (R u78 Z681 78) 94),(R u37 Z1885 37),(R u120 Z2897 120),(R u94 (R u78 Z681 78) 94)⟩,⟨(R Z887 u20 20),Z2217,Z3231,(R Z887 u20 20)⟩,⟨(R u71 Z1175 71),Z2409,Z3641,(R u71 Z1175 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R Z1205 u20 20) u56 56),Z2418,Z3665⟩,⟨(R u1 Z401 1),Z1588,Z2645,Z4106⟩,⟨(R u94 (R u78 Z695 78) 94),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u120 Z2908 120),(R u94 (R u78 Z695 78) 94)⟩,⟨(R u84 Z906 84),Z2222,Z3252,(R u84 Z906 84)⟩⟩,⟨⟨(R u65 Z69 65),(R u57 (R u26 Z1245 26) 57),Z2475,Z3821⟩,⟨Z481,Z1657,(R u120 (R u84 Z2692 84) 120),Z4156⟩,⟨(R u71 Z748 71),Z2022,(R u121 Z2935 121),(R u71 Z748 71)⟩,⟨(R u84 Z999 84),(R u37 Z2281 37),Z3319,(R u84 Z999 84)⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u121 Z2519 121),(R (R Z4001 u29 29) u93 93)⟩,⟨Z535,Z1758,Z2773,Z535⟩,⟨Z794,(R u121 Z2100 121),(R u121 Z3037 121),Z794⟩,⟨Z1056,Z2346,Z3388,Z1056⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z1443 u90 90) u124 124),Z2590,(R (R Z4053 u29 29) u93 93)⟩,⟨Z584,(R (R Z1840 u44 44) u164 164),Z2824,Z584⟩,⟨(R u65 Z847 65),Z2168,Z3158,(R u65 Z847 65)⟩,⟨(R u7 Z1143 7),(R u78 Z2374 78),Z3525,(R u7 Z1143 7)⟩⟩⟩,⟨⟨⟨Z35,(R u120 (R u84 Z1215 84) 120),(R Z2432 u103 103),Z3699⟩,⟨Z440,(R Z1600 u93 93),Z2650,Z4113⟩,⟨(R u7 Z710 7),(R u37 Z1910 37),(R u57 Z2923 57),(R u7 Z710 7)⟩,⟨Z932,Z2254,Z3260,Z932⟩⟩,⟨⟨Z159,(R (R Z1282 u90 90) u93 93),Z2483,Z3854⟩,⟨Z503,Z1727,(R u37 Z2710 37),Z503⟩,⟨Z764,(R u120 Z2054 120),(R u121 Z2939 121),Z764⟩,⟨(R u84 Z1008 84),(R u101 Z2316 101),Z3324,(R u84 Z1008 84)⟩⟩,⟨⟨(R u7 Z304 7),Z1384,(R u121 Z2532 121),Z4010⟩,⟨Z546,Z1773,(R u120 Z2783 120),Z546⟩,⟨(R u78 Z799 78),Z2126,(R u121 Z3041 121),(R u78 Z799 78)⟩,⟨(R (R Z1075 u69 69) u93 93),Z2358,Z3420,(R (R Z1075 u69 69) u93 93)⟩⟩,⟨⟨(R u71 Z364 71),Z1553,Z2594,(R (R Z4059 u29 29) u93 93)⟩,⟨Z595,Z1861,(R u120 Z2834 120),Z595⟩,⟨Z864,Z2188,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z864⟩,⟨(R u71 Z1158 71),Z2389,Z3550,(R u71 Z1158 71)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u120 Z1224 120),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3746⟩,⟨(R u26 Z456 26),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2676,Z4138⟩,⟨(R u7 Z723 7),(R u101 Z1932 101),(R u57 Z2927 57),(R u7 Z723 7)⟩,⟨(R u84 Z944 84),Z2262,(R u120 Z3298 120),(R u84 Z944 84)⟩⟩,⟨⟨(R u84 Z181 84),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2487,Z3943⟩,⟨(R Z515 u3 3),(R Z1735 u33 33),(R u101 Z2740 101),(R Z515 u3 3)⟩,⟨Z777,Z2064,(R u121 Z2943 121),Z777⟩,⟨(R u84 Z1017 84),Z2325,Z3351,(R u84 Z1017 84)⟩⟩,⟨⟨(R u71 Z321 71),Z1389,Z2560,Z4035⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z1813 u67 67) u97 97) u103 103),(R u120 Z2793 120),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,⟨Z803,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3111 57),Z803⟩,⟨(R (R Z1098 u30 30) u150 150),(R u78 Z2365 78),Z3430,(R (R Z1098 u30 30) u150 150)⟩⟩,⟨⟨(R u71 Z368 71),Z1562,(R (R Z2615 u59 59) u179 179),Z4067⟩,⟨(R u78 Z626 78),Z1869,(R u120 Z2841 120),(R u78 Z626 78)⟩,⟨(R u26 Z882 26),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3205,(R u26 Z882 26)⟩,⟨(R u71 Z1169 71),(R Z2404 u39 39),Z3613,(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u120 Z1228 120),Z2462,Z3757⟩,⟨Z470,(R u94 Z1634 94),(R u84 Z2683 84),Z4145⟩,⟨(R u71 Z740 71),(R u101 Z1938 101),(R u121 Z2931 121),(R u71 Z740 71)⟩,⟨(R u84 Z952 84),(R Z2273 u124 124),(R u120 Z3305 120),(R u84 Z952 84)⟩⟩,⟨⟨Z185,Z1353,(R u57 Z2497 57),Z3952⟩,⟨Z525,Z1752,Z2758,Z525⟩,⟨(R u78 Z785 78),(R u57 Z2080 57),(R u121 Z2978 121),(R u78 Z785 78)⟩,⟨(R u84 Z1021 84),Z2335,Z3382,(R u84 Z1021 84)⟩⟩,⟨⟨(R u7 Z336 7),Z1393,(R (R Z2567 u58 58) u178 178),Z4044⟩,⟨Z577,Z1819,Z2798,Z577⟩,⟨(R u1 Z821 1),Z2164,(R u121 Z3136 121),(R u1 Z821 1)⟩,⟨Z1129,Z2369,Z3495,Z1129⟩⟩,⟨⟨Z387,(R Z1579 u29 29),Z2641,Z4073⟩,⟨(R u94 (R u78 Z684 78) 94),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u120 Z2901 120),(R u94 (R u78 Z684 78) 94)⟩,⟨(R u84 Z891 84),Z2218,(R (R (R Z3232 u59 59) u64 64) u191 191),(R u84 Z891 84)⟩,⟨Z1177,Z2411,Z3644,Z1177⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u84 Z1209 84),Z2420,Z3666⟩,⟨(R u65 Z415 65),Z1589,Z2646,Z4108⟩,⟨(R u94 (R u78 Z697 78) 94),(R u37 Z1906 37),(R u120 Z2909 120),(R u94 (R u78 Z697 78) 94)⟩,⟨(R Z915 u90 90),Z2250,Z3257,(R Z915 u90 90)⟩⟩,⟨⟨(R u65 Z70 65),(R u57 Z1251 57),Z2478,Z3823⟩,⟨(R u78 Z484 78),Z1712,Z2700,Z4160⟩,⟨(R u71 Z749 71),Z2026,(R u121 Z2936 121),(R u71 Z749 71)⟩,⟨(R u84 Z1000 84),(R u101 Z2304 101),Z3321,(R u84 Z1000 84)⟩⟩,⟨⟨(R u78 Z284 78),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u121 Z2523 121),Z4005⟩,⟨Z538,(R Z1760 u97 97),(R Z2776 u56 56),Z538⟩,⟨(R u78 Z795 78),(R u121 Z2102 121),(R u121 Z3038 121),(R u78 Z795 78)⟩,⟨(R (R Z1070 u69 69) u93 93),(R Z2351 u14 14),Z3390,(R (R Z1070 u69 69) u93 93)⟩⟩,⟨⟨(R u7 Z343 7),(R u94 (R u78 Z1540 78) 94),Z2591,(R (R Z4056 u29 29) u93 93)⟩,⟨Z586,(R (R Z1842 u44 44) u164 164),(R (R Z2829 u39 39) u56 56),Z586⟩,⟨(R u65 Z849 65),Z2169,Z3166,(R u65 Z849 65)⟩,⟨(R u7 Z1146 7),(R u78 Z2375 78),Z3545,(R u7 Z1146 7)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u120 Z1217 120),(R Z2434 u103 103),Z3701⟩,⟨(R u26 Z443 26),(R Z1603 u93 93),(R u60 Z2655 60),Z4132⟩,⟨(R u7 Z713 7),(R u37 Z1911 37),(R u57 Z2924 57),(R u7 Z713 7)⟩,⟨Z935,Z2256,Z3261,Z935⟩⟩,⟨⟨(R (R Z162 u3 3) u20 20),(R u26 Z1296 26),Z2484,Z3866⟩,⟨Z509,Z1728,(R u37 Z2712 37),Z509⟩,⟨Z768,(R u120 Z2056 120),(R u121 Z2940 121),Z768⟩,⟨(R u84 Z1009 84),(R u101 Z2317 101),Z3325,(R u84 Z1009 84)⟩⟩,⟨⟨(R u7 Z314 7),Z1385,Z2541,Z4011⟩,⟨Z547,(R (R (R Z1788 u3 3) u33 33) u39 39),(R u120 Z2790 120),Z547⟩,⟨(R u78 Z800 78),Z2135,Z3105,(R u78 Z800 78)⟩,⟨Z1076,(R u78 Z2359 78),Z3424,Z1076⟩⟩,⟨⟨(R u71 Z365 71),Z1558,Z2600,(R (R Z4060 u29 29) u93 93)⟩,⟨Z596,Z1865,(R u120 Z2836 120),Z596⟩,⟨(R u26 Z869 26),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R u26 Z869 26)⟩,⟨(R u71 Z1163 71),Z2392,Z3609,(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u84 Z1225 84),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3753⟩,⟨(R u26 Z460 26),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u84 Z2677 84),Z4139⟩,⟨(R u7 Z725 7),(R u101 Z1934 101),(R u57 Z2928 57),(R u7 Z725 7)⟩,⟨(R u84 Z945 84),Z2264,(R u120 Z3299 120),(R u84 Z945 84)⟩⟩,⟨⟨Z182,(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),Z2488,(R (R Z3944 u29 29) u93 93)⟩,⟨(R Z519 u3 3),(R Z1737 u33 33),(R u101 Z2742 101),(R Z519 u3 3)⟩,⟨Z778,(R u57 Z2067 57),(R u121 Z2944 121),Z778⟩,⟨(R u84 Z1018 84),Z2329,Z3352,(R u84 Z1018 84)⟩⟩,⟨⟨(R u71 Z330 71),Z1390,(R (R Z2562 u58 58) u178 178),Z4038⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z1814 u67 67) u97 97) u103 103),(R u120 Z2794 120),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨Z804,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z3116 57),Z804⟩,⟨(R (R Z1102 u30 30) u150 150),Z2366,Z3469,(R (R Z1102 u30 30) u150 150)⟩⟩,⟨⟨(R u71 Z369 71),Z1563,(R (R Z2616 u59 59) u179 179),Z4070⟩,⟨(R u78 Z632 78),Z1870,(R Z2858 u103 103),(R u78 Z632 78)⟩,⟨Z883,Z2203,Z3211,Z883⟩,⟨(R u71 Z1171 71),(R Z2406 u39 39),Z3632,(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1235,Z2463,Z3810⟩,⟨(R u78 Z473 78),(R u94 Z1636 94),(R u120 Z2685 120),Z4146⟩,⟨(R u71 Z742 71),(R u101 Z1939 101),(R u121 Z2932 121),(R u71 Z742 71)⟩,⟨Z958,(R Z2274 u124 124),(R u120 Z3310 120),Z958⟩⟩,⟨⟨(R u84 Z186 84),Z1355,(R u57 Z2499 57),Z3954⟩,⟨Z526,Z1753,Z2762,Z526⟩,⟨(R u78 Z788 78),(R Z2086 u33 33),(R u121 Z2980 121),(R u78 Z788 78)⟩,⟨(R u84 Z1022 84),Z2340,Z3384,(R u84 Z1022 84)⟩⟩,⟨⟨(R u7 Z339 7),(R u84 Z1425 84),Z2586,Z4045⟩,⟨Z579,Z1822,Z2804,Z579⟩,⟨(R u65 Z840 65),Z2165,(R u121 Z3137 121),(R u65 Z840 65)⟩,⟨(R u7 Z1135 7),(R u78 Z2370 78),Z3500,(R u7 Z1135 7)⟩⟩,⟨⟨(R u1 Z389 1),Z1584,Z2642,Z4077⟩,⟨(R u94 (R u78 Z690 78) 94),(R u101 Z1891 101),(R u120 Z2902 120),(R u94 (R u78 Z690 78) 94)⟩,⟨(R u84 Z894 84),Z2219,(R (R (R Z3233 u59 59) u64 64) u191 191),(R u84 Z894 84)⟩,⟨Z1182,Z2412,Z3645,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u120 Z1212 120),Z2427,Z3668⟩,⟨(R u65 Z424 65),Z1597,Z2647,Z4109⟩,⟨(R u94 (R u78 Z698 78) 94),(R u37 Z1907 37),(R u120 Z2910 120),(R u94 (R u78 Z698 78) 94)⟩,⟨Z917,Z2251,Z3258,Z917⟩⟩,⟨⟨(R u65 Z71 65),(R u121 Z1276 121),Z2479,Z3824⟩,⟨Z493,Z1723,(R u37 Z2703 37),Z4167⟩,⟨(R u71 Z751 71),Z2029,(R u121 Z2937 121),(R u71 Z751 71)⟩,⟨(R u84 Z1002 84),(R u101 Z2307 101),Z3322,(R u84 Z1002 84)⟩⟩,⟨⟨(R u78 Z287 78),Z1378,(R u121 Z2525 121),Z4008⟩,⟨(R Z540 u67 67),(R Z1761 u97 97),(R u120 Z2780 120),(R Z540 u67 67)⟩,⟨(R u78 Z796 78),(R u121 Z2106 121),(R u121 Z3039 121),(R u78 Z796 78)⟩,⟨(R Z1072 u69 69),(R Z2353 u14 14),Z3412,(R Z1072 u69 69)⟩⟩,⟨⟨(R u7 Z344 7),(R u94 (R u78 Z1542 78) 94),Z2592,(R (R Z4057 u29 29) u93 93)⟩,⟨Z593,(R (R Z1843 u44 44) u164 164),(R (R Z2830 u39 39) u56 56),Z593⟩,⟨(R u65 Z851 65),Z2170,(R (R (R Z3179 u58 58) u64 64) u190 190),(R u65 Z851 65)⟩,⟨(R u7 Z1148 7),Z2382,Z3547,(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u120 (R u84 Z1221 84) 120),Z2435,Z3742⟩,⟨(R u26 Z450 26),Z1606,(R u60 Z2661 60),Z4134⟩,⟨(R u7 Z714 7),(R u37 Z1913 37),(R u57 Z2925 57),(R u7 Z714 7)⟩,⟨(R (R Z938 u3 3) u20 20),Z2258,Z3262,(R (R Z938 u3 3) u20 20)⟩⟩,⟨⟨(R (R Z164 u3 3) u20 20),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z2485,Z3868⟩,⟨Z512,Z1732,(R u101 Z2729 101),Z512⟩,⟨Z775,(R u120 Z2057 120),(R u121 Z2941 121),Z775⟩,⟨(R u84 Z1012 84),(R u101 Z2320 101),Z3327,(R u84 Z1012 84)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1386,Z2548,Z4015⟩,⟨Z557,(R (R (R Z1791 u3 3) u33 33) u39 39),(R u120 Z2791 120),Z557⟩,⟨Z801,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3106 57),Z801⟩,⟨Z1089,Z2361,Z3425,Z1089⟩⟩,⟨⟨(R u71 Z366 71),Z1559,Z2606,(R (R Z4063 u29 29) u93 93)⟩,⟨Z597,Z1867,(R u120 Z2837 120),Z597⟩,⟨(R u26 Z873 26),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u94 Z3188 94),(R u26 Z873 26)⟩,⟨(R u71 Z1165 71),Z2394,Z3610,(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u120 (R u84 Z1226 84) 120),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3754⟩,⟨(R Z462 u14 14),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u120 Z2679 120),Z4141⟩,⟨(R u71 Z736 71),(R u101 Z1936 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u71 Z736 71)⟩,⟨(R u84 Z947 84),Z2267,Z3300,(R u84 Z947 84)⟩⟩,⟨⟨(R u84 Z183 84),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R u57 Z2490 57),Z3948⟩,⟨Z522,Z1749,Z2748,Z522⟩,⟨(R Z779 u14 14),(R u57 Z2074 57),(R u121 Z2945 121),(R Z779 u14 14)⟩,⟨(R u84 Z1019 84),Z2330,Z3353,(R u84 Z1019 84)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1391,(R (R Z2563 u58 58) u178 178),Z4042⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u120 Z2795 120),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨Z811,Z2145,(R u57 Z3117 57),Z811⟩,⟨(R u94 Z1104 94),Z2367,Z3472,(R u94 Z1104 94)⟩⟩,⟨⟨(R u71 Z370 71),Z1571,(R (R Z2618 u59 59) u179 179),Z4071⟩,⟨(R (R Z651 u69 69) u93 93),(R u37 Z1875 37),(R u120 Z2888 120),(R (R Z651 u69 69) u93 93)⟩,⟨(R u26 Z884 26),Z2214,Z3226,(R u26 Z884 26)⟩,⟨(R u71 Z1172 71),(R Z2408 u39 39),Z3635,(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u57 (R u26 Z1239 26) 57),Z2466,Z3813⟩,⟨(R u78 Z477 78),Z1641,(R u120 (R u84 Z2686 84) 120),Z4147⟩,⟨(R u71 Z745 71),Z1957,(R u121 Z2933 121),(R u71 Z745 71)⟩,⟨(R Z969 u67 67),Z2276,(R Z3313 u124 124),(R Z969 u67 67)⟩⟩,⟨⟨(R u84 Z187 84),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u57 Z2503 57),Z3958⟩,⟨Z529,Z1754,Z2770,Z529⟩,⟨Z790,(R u121 Z2093 121),(R (R Z2998 u90 90) u124 124),Z790⟩,⟨(R (R Z1049 u5 5) u29 29),Z2341,Z3385,(R (R Z1049 u5 5) u29 29)⟩⟩,⟨⟨(R u7 Z340 7),(R u84 Z1428 84),Z2588,Z4048⟩,⟨Z581,Z1831,Z2806,Z581⟩,⟨(R u65 Z843 65),Z2166,(R u121 Z3142 121),(R u65 Z843 65)⟩,⟨(R u7 Z1137 7),(R u78 Z2371 78),Z3501,(R u7 Z1137 7)⟩⟩,⟨⟨(R u1 Z395 1),Z1585,Z2643,Z4078⟩,⟨(R u94 (R u78 Z692 78) 94),(R u101 Z1892 101),(R u120 Z2906 120),(R u94 (R u78 Z692 78) 94)⟩,⟨(R u84 Z902 84),Z2220,(R (R (R Z3234 u59 59) u64 64) u191 191),(R u84 Z902 84)⟩,⟨Z1184,Z2414,Z3661,Z1184⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
