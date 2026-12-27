import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2456845 : Store4 := (node (node (node (node (node (lf 2113570) (lf 97318390276241) (lf 69825498701915) (lf 3309863)) (node (lf 14563860617) (lf 35738356211759) (lf 130857454854310) (lf 3424613)) (node (lf 93469629776035) (lf 127008023060679) (lf 62129856929895) (lf 102266795671606)) (node (lf 1400875) (lf 1008921229187940496) (lf 8389615707) (lf 1400875))) (node (node (lf 110512261111941) (lf 3959840803) (lf 140202699612375) (lf 3408183)) (node (lf 6241394715) (lf 106115691405487) (lf 136905372803273) (lf 3375473)) (node (lf 125905692598437) (lf 128107132035269) (lf 140203773485287) (lf 138550948364346)) (node (lf 130304812884133) (lf 122609976533143) (lf 69827243663455) (lf 130304812884133))) (node (node (lf 1187857) (lf 104465886920854) (lf 123710025179345) (lf 3178821)) (node (lf 12819112095) (lf 9371806279240076607646) (lf 1941613) (lf 3187075)) (node (lf 10847144907794660253730) (lf 7315529805) (lf 132507192107185) (lf 1753174)) (node (lf 16040468655) (lf 16711885015) (lf 3227907) (lf 16040468655))) (node (node (lf 10335994003) (lf 105016045559979) (lf 59930162274341) (lf 3195219)) (node (lf 12953329823) (lf 869299194305052832) (lf 68726792233005) (lf 102265856147496)) (node (lf 1333091880732508196) (lf 53331750395977) (lf 679987) (lf 136354743648356)) (node (lf 35737416605713) (lf 1810525) (lf 3162383) (lf 35737416605713)))) (node (node (node (lf 9463472261) (lf 132503030833297) (lf 69825498701855) (lf 3522857)) (node (lf 118757994446984) (lf 69823350956063) (lf 128108608659657) (lf 3359079)) (node (lf 55528088969251) (lf 1646665) (lf 69826572574767) (lf 125356540198966)) (node (lf 10994736874783114616866) (lf 1761367) (lf 8523833403) (lf 10994736874783114616866))) (node (node (lf 3020038157) (lf 30239992635415) (lf 1008928926708973726) (lf 3359035)) (node (lf 2214846487) (lf 106115691372703) (lf 9150666052579048063176) (lf 3482023)) (node (lf 1026913085091496068) (lf 8560226109437932765320) (lf 1144046262788374702) (lf 123158187999296)) (node (lf 8707709976289488486540) (lf 118761685827734) (lf 1720444884832075838) (lf 8707709976289488486540))) (node (node (lf 3288604689) (lf 12416639145) (lf 1013431976714764496) (lf 3227975)) (node (lf 14966579355) (lf 175926223028256) (lf 68726792478821) (lf 3416479)) (node (lf 100617059377319) (lf 7315496973) (lf 132507057856689) (lf 1966192)) (node (lf 12819226791) (lf 16711885001) (lf 3293443) (lf 12819226791))) (node (node (lf 152837887868951) (lf 104466155389082) (lf 1603340847750348836) (lf 3424599)) (node (lf 15100813457) (lf 55530505183301) (lf 132507057873069) (lf 117659019165736)) (node (lf 92919941079177) (lf 62128917192777) (lf 2072805) (lf 138553901154406)) (node (lf 62125695639569) (lf 68725987057741) (lf 3293455) (lf 62125695639569)))) (node (node (node (lf 13221601413) (lf 132504104607889) (lf 12913153249393756520478) (lf 3309873)) (node (lf 118759605141640) (lf 69823216705583) (lf 132506789404841) (lf 3506535)) (node (lf 3020234789) (lf 44535120453641) (lf 13503584177088541573166) (lf 105565599039546)) (node (lf 129205167038635) (lf 47834326425623) (lf 208915598884956) (lf 129205167038635))) (node (node (lf 94567664820356) (lf 1396146124410372118) (lf 12986944728738600517712) (lf 3277119)) (node (lf 4228112411) (lf 105015911309487) (lf 7449976939) (lf 3252619)) (node (lf 30239321546787) (lf 876635) (lf 62129856716849) (lf 138551351017536)) (node (lf 4228259887) (lf 53332287348809) (lf 17114710238) (lf 4228259887))) (node (node (lf 10805715081) (lf 136902151184553) (lf 1013431976446263456) (lf 3195211)) (node (lf 1318945) (lf 106115691421857) (lf 62129722662989) (lf 3539325)) (node (lf 127005875364007) (lf 15906513101) (lf 1085498367919390896) (lf 125358687682646)) (node (lf 1450033) (lf 6241869907) (lf 3449251) (lf 1450033))) (node (node (lf 12282224791) (lf 139101174472877) (lf 61029808136231) (lf 3211615)) (node (lf 2617548835) (lf 125907571875973) (lf 132507057823917) (lf 136350717116456)) (node (lf 97318121808009) (lf 12396716465226405969936) (lf 3080313) (lf 139654889193596)) (node (lf 91882494649641645491191824) (lf 139103322218715) (lf 3326231) (lf 91882494649641645491191824)))) (node (node (node (lf 145138219352073) (lf 450611) (lf 123710025195679) (lf 3424565)) (node (lf 120409073901723) (lf 96111964126363120197550110) (lf 132506789388489) (lf 3244399)) (node (lf 10773348923201055662114) (lf 12101460469257547055112) (lf 132507192090799) (lf 123157785346106)) (node (lf 1417261) (lf 12617969311018801217558) (lf 16980484285) (lf 1417261))) (node (node (lf 1302673) (lf 104465954168998) (lf 12986944727638820388896) (lf 3408193)) (node (lf 6375858207) (lf 140200551866527) (lf 7449960491) (lf 3449251)) (node (lf 56628540153895) (lf 1925339) (lf 1657386792661942320) (lf 131954818023496)) (node (lf 7449468967) (lf 123709622509769) (lf 140203706269886) (lf 7449468967))) (node (node (lf 14027071633) (lf 1531963) (lf 6778806307) (lf 3342667)) (node (lf 4362346513) (lf 106115557105825) (lf 62129722466349) (lf 3441023)) (node (lf 1035927981531652258) (lf 15906611405) (lf 1007699) (lf 138552827412566)) (node (lf 62126769446959) (lf 14967087323) (lf 3178761) (lf 62126769446959))) (node (node (lf 963870386419851410) (lf 35738356244535) (lf 1612349146650951718) (lf 3490145)) (node (lf 87650737709102135901454371) (lf 56630687899719) (lf 130307497500845) (lf 105564659515436)) (node (lf 8560081976655523119240) (lf 132506252353737) (lf 25233924184) (lf 8560081976655523119240)) (node (lf 106114751783081) (lf 138553297944780) (lf 3178789) (lf 106114751783081))))) (node (node (node (node (lf 1335429) (lf 132503030833321) (lf 53332690034719) (lf 3375401)) (node (lf 14563942537) (lf 35738356211743) (lf 127558852591782) (lf 3457381)) (node (lf 1351717) (lf 14362935495) (lf 69826572574827) (lf 109963377180726)) (node (lf 32438747504683) (lf 1080978823225868432) (lf 8389615675) (lf 32438747504683))) (node (node (lf 11342585993) (lf 20669939748) (lf 122610245099679) (lf 3424567)) (node (lf 761889) (lf 106115691405471) (lf 136905372803241) (lf 3408241)) (node (lf 125905424130181) (lf 119310502109321) (lf 140203773485231) (lf 139650460008506)) (node (lf 130304812884109) (lf 122060287959238) (lf 69827243663423) (lf 130304812884109))) (node (node (lf 2214731785) (lf 106115288719529) (lf 123709890961617) (lf 3227973)) (node (lf 14966595743) (lf 1581121) (lf 62129722712165) (lf 3219847)) (node (lf 10847144912193109418018) (lf 6241755205) (lf 132507192074417) (lf 1835104)) (node (lf 11745452199) (lf 136904298930377) (lf 3252619) (lf 11745452199))) (node (node (lf 1237015) (lf 104466222637226) (lf 1603340847750594628) (lf 3277139)) (node (lf 15100813471) (lf 869299194036617376) (lf 110016382146554406048989228) (lf 105564391079976)) (node (lf 1333088032240467976) (lf 62127843418185) (lf 1666398938913718322) (lf 138553766936676)) (node (lf 62126769446957) (lf 68725987057755) (lf 3211535) (lf 62126769446957)))) (node (node (node (lf 11074084997) (lf 106114751733905) (lf 69825364451415) (lf 3309867)) (node (lf 118759605141654) (lf 34638576148527) (lf 128108608659625) (lf 3408231)) (node (lf 3020202019) (lf 44535120453701) (lf 69826438324327) (lf 131953610063926)) (node (lf 102816082665643) (lf 48934106587159) (lf 2072701) (lf 102816082665643))) (node (node (lf 5167751181) (lf 34638307581975) (lf 1144037465621479582) (lf 3391803)) (node (lf 4228128799) (lf 140200686117047) (lf 9150666052579048063144) (lf 3359091)) (node (lf 1026915284114751620) (lf 8560262138234951729288) (lf 1144045712696983726) (lf 125357211287616)) (node (lf 8707709976289488437388) (lf 999917878962077846) (lf 1720444884831944766) (lf 8707709976289488437388))) (node (node (lf 5436088337) (lf 136901614297257) (lf 8302034753247350751392) (lf 3342663)) (node (lf 12819095703) (lf 175926222913568) (lf 59930565189677) (lf 3441021)) (node (lf 127005338443943) (lf 100344827939109294114897932) (lf 132506789224625) (lf 2031736)) (node (lf 16040452263) (lf 1117015867454570696) (lf 3326211) (lf 16040452263))) (node (node (lf 10671546515) (lf 106115557187757) (lf 1062977070777794724) (lf 3490135)) (node (lf 15101075617) (lf 178125984563269) (lf 130307900350637) (lf 123156577386536)) (node (lf 128104447402149) (lf 53331750363153) (lf 16913465572) (lf 136355548954736)) (node (lf 62126769446929) (lf 6510321741) (lf 3326223) (lf 62126769446929)))) (node (node (node (lf 13221798021) (lf 7084346957107568115856) (lf 12913288357382577635358) (lf 3326257)) (node (lf 3959676955) (lf 69823216705567) (lf 136904835915977) (lf 3539303)) (node (lf 55528357437477) (lf 48933703852101) (lf 13503584176538450182190) (lf 109963645616186)) (node (lf 837765199746654370) (lf 52232641372183) (lf 1711436586065690716) (lf 837765199746654370))) (node (node (lf 112159850864772) (lf 105015777091735) (lf 12986944728738600517664) (lf 3326271)) (node (lf 6375596059) (lf 105015911309471) (lf 7315742819) (lf 3375481)) (node (lf 56627600613411) (lf 181426532859980) (lf 1657386792662171728) (lf 1638472)) (node (lf 7449485359) (lf 66526963769431) (lf 17114710206) (lf 7449485359))) (node (node (lf 11879456905) (lf 16711688377) (lf 1013430876934635680) (lf 3244363)) (node (lf 4362346527) (lf 106115691389105) (lf 62129722662957) (lf 3359103)) (node (lf 819750800968704162) (lf 14832738501) (lf 1085498367650955440) (lf 126458199326806)) (node (lf 35737416622125) (lf 8255152219) (lf 3482023) (lf 35737416622125))) (node (node (lf 14429708439) (lf 105565801365676) (lf 1612349146651181126) (lf 3244383)) (node (lf 2885984291) (lf 112163609419908) (lf 139104396091597) (lf 138549740404776)) (node (lf 128104984289445) (lf 132505178579145) (lf 25233924184) (lf 128104984289445)) (node (lf 97318524526761) (lf 139103322218701) (lf 3522845) (lf 97318524526761)))) (node (node (node (lf 145140366835721) (lf 483379) (lf 140202833862871) (lf 3473717)) (node (lf 120409073868947) (lf 96114251527134608856825886) (lf 132506789388457) (lf 3285391)) (node (lf 95119098552483) (lf 12101460473106039095304) (lf 140203907735783) (lf 125356808634426)) (node (lf 59926672416811) (lf 12617996333166656798742) (lf 16980353213) (lf 59926672416811))) (node (node (lf 1433745) (lf 104465954168982) (lf 123710025212121) (lf 3440961)) (node (lf 86441664369572614550798358) (lf 140200551833775) (lf 16040960235) (lf 3473785)) (node (lf 56628540137507) (lf 15705260236) (lf 1657386792527724592) (lf 136352864600136)) (node (lf 7449600047) (lf 136904298930391) (lf 3162371) (lf 7449600047))) (node (node (lf 14027202705) (lf 11584834533905444192282) (lf 7181492323) (lf 3457357)) (node (lf 6509830161) (lf 7121298999747529801888) (lf 68726792429645) (lf 3539327)) (node (lf 1384489) (lf 14832738445) (lf 1007667) (lf 136354475212896)) (node (lf 35737416605737) (lf 14832853147) (lf 3227913) (lf 35737416605737))) (node (node (lf 10805764233) (lf 35738356244527) (lf 131407277777063) (lf 3514795)) (node (lf 11208532131) (lf 179226167279687) (lf 139104127393965) (lf 1409068)) (node (lf 8560118005452542083208) (lf 123709085524113) (lf 136904768684216) (lf 8560118005452542083208)) (node (lf 132503030849705) (lf 138553499295948) (lf 3227941) (lf 132503030849705))))) (node (node (node (node (lf 1335443) (lf 106114751766673) (lf 69825498701911) (lf 3408169)) (node (lf 14564139145) (lf 69823350956087) (lf 130857387475110) (lf 3506533)) (node (lf 24741763391523) (lf 15436677319) (lf 69826572574823) (lf 1490998)) (node (lf 32438613270563) (lf 6107619411) (lf 8523833451) (lf 32438613270563))) (node (node (lf 13490069641) (lf 1499191) (lf 140202699612319) (lf 3473719)) (node (lf 1279072873855795212) (lf 140200686117051) (lf 132506789159081) (lf 3441009)) (node (lf 125905692565637) (lf 8560262142083443769540) (lf 140203773452463) (lf 1572928)) (node (lf 8707709976289488486564) (lf 999917878962077846) (lf 69826438225983) (lf 8707709976289488486564))) (node (node (lf 3288473609) (lf 12953526455) (lf 123709890896033) (lf 3342661)) (node (lf 10671579287) (lf 35738356162593) (lf 68727060930667) (lf 3375485)) (node (lf 100616656707747) (lf 7315497029) (lf 132507191877809) (lf 1867876)) (node (lf 12819226795) (lf 15101272265) (lf 3260675) (lf 12819226795))) (node (node (lf 47832447049751) (lf 104466222637210) (lf 1603340847750594596) (lf 3359063)) (node (lf 123708011454623) (lf 869298094524989600) (lf 132507057873125) (lf 109962437656616)) (node (lf 1333091880732508168) (lf 62128917192781) (lf 2072825) (lf 139653278580836)) (node (lf 35737416572945) (lf 6510321755) (lf 3244303) (lf 35737416572945)))) (node (node (node (lf 13221568645) (lf 132504104607913) (lf 52232909938719) (lf 3440941)) (node (lf 118759605059720) (lf 34638576148511) (lf 136905372803303) (lf 3424615)) (node (lf 55528357404707) (lf 48933166964805) (lf 69826438291503) (lf 136351656640566)) (node (lf 129204361732267) (lf 52232775721031) (lf 1711436586065690716) (lf 129204361732267))) (node (node (lf 95117487743109) (lf 1396149973036711974) (lf 1144036915530088606) (lf 3440955)) (node (lf 6375612447) (lf 140200686117039) (lf 9150634525732254580904) (lf 3391859)) (node (lf 1026915284316102788) (lf 8560262142083443769480) (lf 1974385) (lf 131954281152576)) (node (lf 3288719403) (lf 122060220711062) (lf 1720444884026638398) (lf 3288719403))) (node (node (lf 5436219409) (lf 16711622839) (lf 1013431976714764448) (lf 3408201)) (node (lf 14966579351) (lf 106115691421881) (lf 68726792478765) (lf 3473789)) (node (lf 127005875314855) (lf 14027432133) (lf 1085498367919587536) (lf 2064508)) (node (lf 16040583343) (lf 1794139) (lf 3350935) (lf 16040583343))) (node (node (lf 12282159251) (lf 139101174472891) (lf 1892455) (lf 3539287)) (node (lf 123708011454609) (lf 178127595208773) (lf 139104396091621) (lf 125355600674856)) (node (lf 97318121824393) (lf 62128917192721) (lf 2039929) (lf 138554572243056)) (node (lf 91880723694654925561987088) (lf 8389402717) (lf 3211543) (lf 91880723694654925561987088)))) (node (node (node (lf 1122313) (lf 8855234388183685070992) (lf 123710025195735) (lf 3375413)) (node (lf 6107389979) (lf 69823216672815) (lf 136904835915945) (lf 3309933)) (node (lf 6778331173) (lf 48933166948361) (lf 132507192090855) (lf 1523770)) (node (lf 1053937981860438178) (lf 12617996333166656897094) (lf 208915598770268) (lf 1053937981860438178))) (node (node (lf 112161729912964) (lf 105015642742935) (lf 12986944728738600452128) (lf 3350935)) (node (lf 4228112407) (lf 140200551866551) (lf 7449960547) (lf 3408249)) (node (lf 30239724216359) (lf 1794253) (lf 1657386792662171696) (lf 117661166649416)) (node (lf 7449468971) (lf 66526426882121) (lf 17114579134) (lf 7449468971))) (node (node (lf 14026940553) (lf 16711622825) (lf 6913040483) (lf 3260747)) (node (lf 6509830175) (lf 106115691389089) (lf 68727060930637) (lf 3383707)) (node (lf 1035923583082487970) (lf 15906480325) (lf 1085497268139327664) (lf 131955757547606)) (node (lf 35737416622121) (lf 8255168603) (lf 3547567) (lf 35737416622121))) (node (node (lf 14429905047) (lf 138551150198956) (lf 1612349146651181094) (lf 3318163)) (node (lf 6644080675) (lf 125358017388676) (lf 139104396091565) (lf 139649252048936)) (node (lf 6789194545579406164104) (lf 132506252353741) (lf 25233924184) (lf 6789194545579406164104)) (node (lf 106114751783085) (lf 123160135155916) (lf 3522847) (lf 106114751783085)))) (node (node (node (lf 92918464454789) (lf 417827) (lf 123710025162911) (lf 3522869)) (node (lf 119857371898002) (lf 96114251522628260181950494) (lf 136904835899593) (lf 3309935)) (node (lf 125905424130211) (lf 12101460473106039078920) (lf 132507192058031) (lf 126456320278586)) (node (lf 11068532859376786292772) (lf 122610110881991) (lf 139104060407996) (lf 11068532859376786292772))) (node (node (lf 1433759) (lf 101167352037526) (lf 123710025212113) (lf 3522881)) (node (lf 10805829787) (lf 140200551833759) (lf 16040943787) (lf 3506553)) (node (lf 56628540203047) (lf 1679437) (lf 132507192107241) (lf 138551887888456)) (node (lf 11879702695) (lf 15101272279) (lf 3195139) (lf 11879702695))) (node (node (lf 7674638256168252833928) (lf 11585104751532957909034) (lf 6913024035) (lf 3178833)) (node (lf 6510092321) (lf 869299194305118384) (lf 68726792429613) (lf 94569274638376)) (node (lf 26940786663461) (lf 8707854109071898083468) (lf 811091) (lf 139653010145376)) (node (lf 26941055115281) (lf 14967070875) (lf 3293449) (lf 26941055115281))) (node (node (lf 12416458903) (lf 35738356244511) (lf 131407143297191) (lf 3375461)) (node (lf 11476967587) (lf 179227241021511) (lf 9298226494919463764140) (lf 117659287601196)) (node (lf 8560118009301034123400) (lf 132505178546321) (lf 8523849851) (lf 8560118009301034123400)) (node (lf 132504104607919) (lf 1826911) (lf 3211559) (lf 132504104607919))))) (node (node (node (node (lf 10872832132) (lf 132504104607917) (lf 53332690001951) (lf 3457321)) (node (lf 101165808402568) (lf 69823350956079) (lf 132506789404901) (lf 3539301)) (node (lf 2751766563) (lf 15436792007) (lf 62129856897071) (lf 117659958689846)) (node (lf 58827831877675) (lf 185823505596499) (lf 8523833435) (lf 58827831877675))) (node (node (lf 13490266249) (lf 34638307680279) (lf 140202699579551) (lf 3522871)) (node (lf 2214846491) (lf 106115691372719) (lf 136904835670185) (lf 3457393)) (node (lf 1026915284316102818) (lf 7969930299079227113608) (lf 1080995317913796782) (lf 117660629778496)) (node (lf 8707655931444491223180) (lf 122060287959190) (lf 1720444884832075870) (lf 8707655931444491223180))) (node (node (lf 5435957257) (lf 136902151184567) (lf 123709622460577) (lf 3211591)) (node (lf 12819095707) (lf 175926223028272) (lf 62129722712109) (lf 3391869)) (node (lf 127004935774371) (lf 7315628109) (lf 132507057856721) (lf 1884262)) (node (lf 16040452267) (lf 16711950553) (lf 3285391) (lf 16040452267))) (node (node (lf 152835740385303) (lf 103366643761306) (lf 1603336999258325028) (lf 3408215)) (node (lf 12953329809) (lf 1613893) (lf 139104396091627) (lf 1376296)) (node (lf 1333091880732491784) (lf 53331750395921) (lf 2040037) (lf 136354877866086)) (node (lf 62126769446953) (lf 8389369947) (lf 3260687) (lf 62126769446953)))) (node (node (node (lf 11074117765) (lf 132503030800529) (lf 69825364418591) (lf 3178801)) (node (lf 972878685320429704) (lf 69823216705591) (lf 132506789404873) (lf 3457383)) (node (lf 6778298403) (lf 40136939708425) (lf 13503521126143666995246) (lf 138550679928886)) (node (lf 102815948431523) (lf 48934106488855) (lf 208915598884972) (lf 102815948431523))) (node (node (lf 112711552868493) (lf 1396149973036711958) (lf 1843297) (lf 3522875)) (node (lf 2080595991) (lf 140200686117023) (lf 1925227) (lf 3539315)) (node (lf 1368103) (lf 8560262142083443753096) (lf 62129856946225) (lf 136352327729216)) (node (lf 3288719399) (lf 1777753) (lf 140203773386943) (lf 3288719399))) (node (node (lf 14026940557) (lf 12953526441) (lf 1013431976714698912) (lf 3490121)) (node (lf 14966841503) (lf 106115691421873) (lf 68727060930661) (lf 3506557)) (node (lf 127005875298467) (lf 14832771277) (lf 1085498367919587504) (lf 2080894)) (node (lf 8781505959783715651750) (lf 6376104027) (lf 3416479) (lf 8781505959783715651750))) (node (node (lf 14429642899) (lf 139100906021037) (lf 61029808365639) (lf 3490139)) (node (lf 1008911880453079184) (lf 112713432342661) (lf 132507057823949) (lf 131952670539816)) (node (lf 101716168335497) (lf 12396644407632368042000) (lf 25233924184) (lf 138555109113976)) (node (lf 91882494582086001678942224) (lf 8389369933) (lf 3277079) (lf 91882494582086001678942224)))) (node (node (node (lf 40134926016521) (lf 8855301943827497320592) (lf 140202833862875) (lf 3391797)) (node (lf 102815008776339) (lf 69823216672799) (lf 128108608430249) (lf 3211631)) (node (lf 6778363941) (lf 12101460473106039095364) (lf 140203907735787) (lf 117660227125306)) (node (lf 1053944579064422562) (lf 12617996333166656897046) (lf 16980484317) (lf 1053944579064422562))) (node (node (lf 148437157003280) (lf 855785096552431766) (lf 12986944728738332016672) (lf 3375425)) (node (lf 6375596055) (lf 140200551866543) (lf 8255299691) (lf 3424633)) (node (lf 56628003282983) (lf 1925325) (lf 13577312605488510795824) (lf 126457259802696)) (node (lf 4228243495) (lf 66526963769417) (lf 140203706269886) (lf 4228243495))) (node (node (lf 11879587985) (lf 1116998273120780456) (lf 7181475939) (lf 3293515)) (node (lf 53330676293663) (lf 106115557171377) (lf 68727060930605) (lf 3408255)) (node (lf 1035927981128999074) (lf 13758931085) (lf 1007715) (lf 136353804124246)) (node (lf 62125695688745) (lf 104576584825608357357961242) (lf 3383707) (lf 62125695688745))) (node (node (lf 118209782145171) (lf 1564735) (lf 1612345298024710182) (lf 3408225)) (node (lf 3422871587) (lf 1630279) (lf 132507057627309) (lf 102266124582956)) (node (lf 8560118009301034123428) (lf 132505178579089) (lf 25233924184) (lf 8560118009301034123428)) (node (lf 132503030849709) (lf 138553499295962) (lf 3457315) (lf 132503030849709)))) (node (node (node (lf 11342520453) (lf 3959873587) (lf 140202833862815) (lf 3359031)) (node (lf 270363) (lf 106115691405495) (lf 128108474212521) (lf 3342703)) (node (lf 95119098552453) (lf 119310502125765) (lf 140203907735727) (lf 131953878499386)) (node (lf 11068532859376786243596) (lf 119311441649815) (lf 2089087) (lf 11068532859376786243596))) (node (node (lf 11678236816) (lf 855785096552431766) (lf 123710025212065) (lf 3547567)) (node (lf 10805829783) (lf 7084410014100092207262) (lf 130857723322538) (lf 3539321)) (node (lf 10846928735012546469922) (lf 6241787981) (lf 132507192107217) (lf 139651399532616)) (node (lf 12819243183) (lf 14564384969) (lf 3219847) (lf 12819243183))) (node (node (lf 10403111059) (lf 11585104751532957909018) (lf 1876069) (lf 3342673)) (node (lf 53330676293649) (lf 869299194305118368) (lf 59930162339885) (lf 100066832859176)) (node (lf 26940786647049) (lf 1712209) (lf 811059) (lf 131956697071716)) (node (lf 62125695672361) (lf 122060556427418) (lf 3326217) (lf 62125695672361))) (node (node (lf 14563942551) (lf 69823350956091) (lf 130857454854342) (lf 3391845)) (node (lf 11476983971) (lf 179227241136199) (lf 1957999) (lf 125355869110316)) (node (lf 8560118009301034107016) (lf 132506252353681) (lf 8389615723) (lf 8560118009301034107016)) (node (lf 106114751766697) (lf 53332690034775) (lf 3227943) (lf 106114751766697))))))
set_option maxRecDepth 524288 in
private def p2456845 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xccc28786510d861a5a489c6d30d6524460118090921f0f642da490d86b20d6c0d4490b8a3e1542484c0750749241e01380908323064413149058a2e16ca481c34f06b21542207c40f08161b1a480c4f111d523fe27f854e91fb15f42c848fb825e08b21d5c301075523e614d86318c6200da2f3c69b0bcd1bfe08a86fe91ef0864436472387b6099238cc7190e46101438b48f584ee0b82479c48f0a36154a478c24f05c923be10c8115112123b603783a691d704842354811847608e403888108c3315f430c44bb8aa615541ac84bb067523a607583f691cf13fc2d448e5804e023a471c353069e0c92470c2a9054e00fa46fc8a90ba2088a46ec11702221bb246dc2190f8d1f9610587e491b30aec15e803e91af01d404748d5825a1aca469c02300b923361b4853a8f2f052c29284808c2f23341fdc7c70f2e185a1fbc3fb066a0fda468c57d119f1e642c84837841a0b8a30cc619106e1642466c7991055232e1fe83a6919312f40ca4101831e0402463c14b0a3a12021ffc38507fe0e52462c57d0b551906175864111871b042dd80008c871ac432148c1835e14d235cc02702f91ade35b86b90d49176e35885da917f0f242538027065d22f628d847e8fdb090c3f648bb83fe0b7245cc7af0c0522de251857a916b160c459c3ed0b21196632c8332916304540b348af88aa21944428464915b086411848ab86d60c6a3f3c23d047607243f348a98ab6157c2c988a78d061192452c0270655228e22d845d0f21228625083c30af5227e2c7889d8fb614ea44dc2f908ed226610281f5007d1df60f6877d006d1fde27f85508d071fdc3414897899e163a2f1c5e3006d225622a84729127045c448c6650ae9223e2bc87830f451ffe3c188728cbb18ec311886c8c0f1ffc30345d38ba6181a1b8c371006e197436085e0911b1ecc2ba488b829a08e2444c0dd0b85221e2b7867f107d01de03b823c8ca7194c19948858f821812441c0750751220613b823890ff01d4124823a90fb08342aa487b80f605d243cc4a50aa919560a282388b8f0ccc2e3865490ef04d4145822c8ba3186430d85d10ba61b2c34188758b26155c232487384361f1a3e7c0e30f9d21c603a823c90df0c04244848290db04e4116486b876e15d240bc583051e205c2c74869891605da433c4650aae163a432c13902c1218e062809c90c304e40b146658f06088a096c6d50cc9049e09380030259217e073820b10bb093c171429d806e0a74318c5e70d3618c242dc0c300ae00fa42cc073074d215e28b885589ce1532429c51508fd2146038803e909f03ac229484d81a20b22425c285058d07ee0fd803e9093053424148478a3605342404845842207f401f484380ae070401f484180ea1ff241fc45508c920f61838497060520ee13283dd0b7120e62be858e906f1ae436548358632011c18b48338b120972418c55b0b551e9e3d38222905f072c0e0817c905b142c2d3482b8ab61642411c18b104520a62828532904f0c041d648258ca20cca411c2b104c5170e2e1857285730adc15c803e8b9b17c419985cd0cb11fbe15087ee904310142d540bd817a0994133880d8182203240fc2b5047520760a482b1046d206e12a84a7101d206640087f2902f16ac36986c4902b0ab4157803e8d4305f407d817e8d131a843444813853e08ea408c149007d203e1e4857a901b071401f480b823a05ea404c7830ae1201e10184f50aa920160a6817a9007146c2d948018d0615c43ffc5d30d751ff618083a88b87170c16547fb8afa13742c747f98c7a0b2a3fbc6a90d991fd60a2823c8fe7115423347f1855616ca3f7c2a3007d1fb60a487848fd7051411b47e9837e1f9e060803e8f0b0a9c11b45f383f205240be45d58baa17ca33fc7850cfd1f960fc803e8fc71a8c3e0c6c90cfd04ae0bf817d01f604aa1a6c32d06560d3417a463d8c7a1f042b847e18f0218e23efc37906591f761d985768d031ae434040c981920272350c6d50d411b1e01b83330bc61b0c32846798cf619e233bc4330d8e1b2433b47db8b9e1a8a346c6b90d19189e2ea86268da71b5436947d98d721ada3ebc48b09011f563d786b28fa71b64311c6b90c4519a636c86b90cd11f4609c84748c3b175430e47cf81d200fa3cac2ab0f291aae35585628f9b083407082e28f9711d42af82308bd700dc2e685ea8f930fb421947c78222088a3e2c1170445187e07f81588baf187c2eb87c38d6615c23e0c5d50d7d1e5612782af041a00fc01187948f7f083c011817c8f7b086411647bb822a088a3dcc7930d9503f60d581a901fa065a3dbc2c90f6b18e42e7c6c90d8d028635986b50d6e175c2e785d10c521b1c31d825f0b22028416447b38f5a1aca3d8c67d0f5f1b5434447ad8daa187a3d5c2c90b871adc35c863a8b8300042e185c08f53115423287a78c361e9635486828f47086c11147a18432088a3cfc5d50c791e7606e82c88f37093c0738023010d1e6636387978b9e1ad42b9479582fa05fc07d81588f27174430c4791866619642e5c0010b9a172a3c7c5830b1d1e362c1878b8b1e1e262b887878d8e1e1636486b48f071ad43c0c6c90c2d1dfe01b81ef0efb1784360860e8b7f00dc2f185bd8b7e16f4000477b827211d43bcc55f045904f609e850708e91dde1cb8561045d1dd61f283ff08651dce3a083b30e85) (ReplayFast.packedGroup 6 0x1c404549db87ce276a4e0c2230ab6087441585c10b1e0f9c1f789c0941f045c26e82230ab6163a506c3e5080210c2505c1611413181c2ba47878ae21e1c41c467f8cfe1192503c4d30ded28160298090900b092440240bf849205340be8091011a02fc0fd4a038fd20242500c1b1087210cc02680b90b9127fe0d981af08e927f6332857093f7043c2de49f98446157c23349f7821e17024fac515114927ce28a848093e313c409088eb035627be008835705e527b602280470a75271615582df05ba271442148bd890e22f24f5c51b0b62033c2d94043808e010c21b469b8faa11e2307c281050617ac2f0860f0d360f8c1f489bb0cb207bc4f4c57f099a163a34dc5e10c1e16442ca857f0b021a6c36384e103dd279e34188388d37135434d49e585f20e6a4f1c135026216fa4f0c48d1179197609c82850afa08643de865d02ba188436886db0f02163c2c885a9118a26543e383470a160f3c271415d84321e7c30e862702ba0b1a3cac48308fe04bc27f87950f79199e2c083ff0cce16424efc57d116527761f189db8b0216424ecc3e909aa16524ebc5910b1e0d1c1f1865282bb08b40ae822293ab04e4430830f08ed274e16382cb13120a0406f86c693a3079406f82ca8ccf173c333489d87da22724e7c1df1139273627f89749397245c11149c9899e266a4e3c5430fe1271605f823a913b22742ca49c3892a21222c6c5570b1927062648652937f0e14205850505f219a24dec28705121b1a4dcc4c5137126ee0ec869b0d8e26e62bf858e936f142428186c68cef19dc2c849b586d220a24d9c12f08f126c61c38936913f133c44f499785f2141c4cb49af822a05824d6c5051129263e4c7839a93570da421b49a986a60bd24d3c92d0aae11ca4d2c5851349251626189448fa7141449685ad0b0a1f4a4d2c5870d8d268e2c385a68d830db436049a1872a267e2ae8472933b1ebc239499b822a20fa4ccc2f908e5265e3448538932b08643dd46898d1211ca346c4730d221a3432b86d9072a264e2ac8974932319ac118465d83ce0a1432e884a931f195c348498d876e22224c5c09d04d12626141898781ae0b222e2c231045a171405a85ef00d126160e481cb0b65083e1b9835c832b070c07f819483f7083c0fd498384320a14117498185f625fe324865292fb17d43124851848a238411c823b02a221424bdc3850f211036329840d0b9125e608981df09a622ba291c5230b651f6e41c87db0a6925de3d286cd0b1d25d620285a692e7163c4b8c7db0a651ee626781150b1e1ee4111496f848e08ea25ac4b50d550a2e146828b0b9125b62e7859092d714642a84969922616aa4b3c0a9016e10ca053c27d0592029c12f49658366194243bc21f10ed258e2ae847692c3145c2d8495f8ca611642e0495d83aa0a1c163495b891e053c2404959820e16f24abc21f10d91a5614785a883e318440f844e389c60ccc34a4955855608ea084c45902110416082813102c1254e13f81e7058d254613b85b2929f0a5c14a85e2929b0e1c3294109821211924a5c0db087125260ea827b058d02b605580ad0b55251e27f8480928b1344329493184fe24c249dc2711275250e28285a692830d7c21b493f8986115c232493d84ee13fc2d9493b85ca0b7c1548898873f0e7c11e46ff82221bfa49cc5f50c3524de14382890b91193618c84670f82193249ac58904fe20823f1c7e30a6924ce2c488209263162449646698b4e19a41ca492f86d60d843e9492d8a0a16a2495c5c90c920bf2494c139124f115423b492589261202461c5690ec1031e06380cf07bd209613884f50b391f4e20084090d8d00a60ee8029033d1e563e985a88d9318e43c087c68d8700dc34e850e8d830d9436346b187fa0bdc1d246af8972000430581888d5b076c16346a983c614ea353c03904291a6e0ec84c50d8d05be097823100c602240b7808a83e708040f9803e8d1f01b40308087103a008c01f467b853e09ac12282db113201c411d467583fe093c16d466f83220cea335c7810c41171e012837d00b90e1e10e85c0803b007402e406b8802101432c85c7070e172c22c86aa80c301ac04b80608cc716542c783e707de15fc3294661843208ba32dc09b000d17e646185c10bf2194c26d81188c6b0ab43ca46338c6a18ca309c6350c2517c631a85f08bbf18d42ef43338cea0cca01bc675006d000633a80008bbb19d42ee45c58d3617122ffc6b10bfd17ee35885fa8c931ac432445e58d86179231fc6c31049178636085e0817718fc05d46098c7e18222f4c6c90bd118ae364862a87af19ec1eb46578cf619aa327c67b0c9d0d2e354834a81f31aa407c45f78d521a9a2fac6a90d1d158e35785628bd31ab42b143d78cde0f5a1c3c663070d179633083868697196c1a543338cae0cca07cc5f701f102ee2fa80ba806f17a401b45e18bc200da2e4c5e5006d00062e480008b8b17140004811849220423e6c24f0f9923ae24588ea8be7090c2f948c78922231a491c2b50b71187e0e1861e9193071c46449218a0a247e22a8474923b0aac17148a5860211fa318c3011149179e2f38036853318c414c491b803a05d248cc06307511b561fe85b88c5f18fc31746298daa18a23f4c0570fd1245e2af84648b77000408c85bb0d8217e2355c6d50d55082610481f7007d24560c782628ca3)) (q (ReplayFast.packedGroup 6 0x92415987eb909a021a159c249103a007c011803f05661fac0034a69875e03742b986bf0f3e0b244b4c27710fd16862ab85a108e91c763b3871d0b1209fc4b485728db329a436c4b1589e208240d54b138aca1d2a52fc2630472070c52f4b0f8086059a120c241161d2c4655889b08483090407f8262961f090413181c302a92c360ed82ca961716a42d6857d080a1d62514ca290e492b0e09686d314a21564561839694531d0c51486f4959f1acc2b74a29945205341d785730d7e1e7c12480dd110322041644a51829a220441046f58dea1c923aec0db14a11bd651483af0dea1d7437585730d7e1e7c30e895d1562261c2e182c91363079449b498781a603642e446f58dea0efc1848a29075e1d3c2b986bd0cf21afc3cf873f0dce25743a0840501ba170c567833f086e07941b8473f8512261a37aca29044a26c41d785730d7e1ad435e879f0b9e19e458586f50e7e1dc406e87c907da263416480b914a6075445a829c96170ebc548874c936328a43a783af0ae61afc30e879f0dce03744d88115161315a43a249358eb224d439040d781ae0b1a583c12f03a2282a582c14d0922120a514cb030e961c943a78743075e2bbc514874096070f043a54b018556217c5714aff8af220d635f879f0f390c6618c883500311fc612287f08ea315a43a847858af21afc30e8ad5044505461228af302a21e1257ec07501152bee1db889095f30edc1fd4a17829a285a0cfc4d90056067a57bc2110aa92bd60a68a1702f92bce07380e1007d2bc62b3874495df15943a64aed80ea204a4bbc4cf12ed2bae21085b095c309545704ae98502076416345138f3e2ae2000c51300021a72573c54d00b6153a572c14f09052b8e46c8810901705144054ae1878215ea162c74107621cca06bc0d705892b7e012803e94ef09240a6823c91cb007c04647cf94ee220c0a483050f9e239256ec14d14ed2b6e24a84a70609092e24a824b0af52596258896495b3173c47e4ad7891a15ea56ac1150e8920f6242883d09011ac603186b095a71af433c843090cf219c1114ad18a36123c2a64acf83ce170a4e2c4f306e615323f8c9c50fe12b360978acb84ee08da564c51b09011b7646e86ff0db92b1e02a805b02f9186630c8222867f10cc19f8436958b09fc1644ac380c608f21cfc24b073e15ea560c5ff126d2afe023853892970db44a54abd84da099255dc26d04c52ae606e82ca956f0be41ca4ab581e216fa559c5cf11692ac65318aaf870e088a556c4d515570fbc2ca4aa986da2a9e06d8436954b15644a14aa381fe054a550c06307352a7e036823c916715cc35a85cf11652a7602686c69537006c2ed85c895172a2c2714a998b9e277a537c21f14dd2a5e1c88476952b04544e04a9382220582548c3ed11a1200608988008c0f181c2b84a8f8f3220e2546c11502c52a2e32c810f0b952a260f086c6950f0864142822c950b0ebc2b9484b876a15ba3d3c7a708c92006400883e8f6b212c3da88389507229c2c74a81843e175c5374a7f8436266e08a87a7133529f64008a5694f7295c08b87a68fc7134c3f18a568563270c158803e94f30da429948678c361e4c3d286cb10cd29de12688708203051c08046658ae2086433247db8a0a1f6a53ac57d104129ce267846894e30f041e483028fc30b1c3f089949157005c4554a6f851e08b24d8c2cb0592088c0f289b094db154c1a8854e94d7139c2ce4a698fb215ba533c5ab0376169a532c0370d39298e08385c093ab139419d4625848a08ea080c11b020117d608a8455043204e411886210c4a1f042e985f513aa119a530c51f0a9d251e097894693e313dc274833a916f0f1c12a88b6937f080c4f849bb83d626ea05fc491017d1a3e124868e9237161c4df4841877e2102100c2011235008624f80209477127c51d48498496212205ec039017927d624789f494bf03fc0aa4a5d84a615ea4cfc18b04c5181622883d908590d260b086050f02088a052c349014925664ac8222931709a4062898a87330be409687af133e0e6252dc29f0471246e08f891a93031014200898094b309b416f493384ee24ca158c149056208e252bc11709a620fa45dc271117519a6282866894ab051c24047fb8ff61b5a529c36b01be10e2528c36b086d293e22a889a949b0ba43c849c3847a032c11c439f938605341cf8302949715f42d34a498a9e154c1a880590701291e15a85b28d131a242994a4587fa10d2521c4cf12ee28ba520c11f02fd258e4b18398804300841788328947f042c2e04a3d89ae20e2286c2870a1a16a251dc0211473048c0bf4a3786aa15523edc4cf0fb528d639281e30df5279e26789e7145d28ce1568a318a3e16ca517c4cf107d030e01f881505c6030c2da47fb8b9e1fea516c02702fd0b1606f82c504ba03cc0d685be945714542424a03801a0bd2424c495029a2124240823d04720734065803f00ea008c181817d0792280a0bdc17700a605ea133c339097a099c02f809c94531014513c0dd0cef15f41f686768d1b048c08e80068cd30be41d884050d1a155c2ae8668944b13cc273833a944708644484a218afe13242c74a1f9122157c33fc67f0ae9224e10c8892943b0f942008432943704bc0ba4a1986d210c24afc45712bd285e127820b03f2238401f823f80e208fa50ac11711bd284e45387fa9423) (ReplayFast.packedGroup 6 0x1b0e4ca86150f5a2a1c09a82850fc216ac2d481e5016e1b0a481c0a90ead2396560813e91970ef41818b048fbf0c1c3ef47cf878e01d43e748bf86be0c9a440c6d9125920d6026804506351f7e25287de905b1eb43698a6f128e16a2092c1251629207627885548feb24341ad890301fb071c07e465f836e11d22efc5df0cbd1ede4f48a888f6b045408884e2873f12541cf477386860d1c2344767931227a454489d28b87005c4f140df821616f42f180df03c2170a3abc2c705921ef402481af15691c663cf861d05962ac438c406180c21d3a39bc0d30bd11cd628287af0da6269a030c0610e851cbe1d98a908d1f0edc54845e98bc617244fd8aae80c31c940308705050a17a4347874c8bd315942f446a989a60da435445e98e961c942f482850c7a1e72393c1e7099e1ed234fc69f0ae10ec620283b114311a7e3d988f68ca30ff447643678d82143c328869f06ce17aa347c0dd07da1a3a375c3b315fd019e2828066874b01cc1d246c98272247a356c13914dd0d361a6801306551a3e3db88fc8bd3018438245318d921ab2285c0490e690dc62f485a308e90186030874e84970ecc3a540678f5e1b4c23a85571285018603386eb00c2092c3a1806700c21bac1b88027060a220c124850a86e31bac030881b0dd60924030806706e2142e2bd87410d1e1d1a1b8c2490ace01d4441808f15b60c143f383a70072015c02c842b02fe22fc19a801305e90cfe2518a1c80c301843a141ef954a0e5a030c73700c21cbc39886eb00ce277c36587d901de1f7439340ef8492207203bc9131285018639b86eb0492019c030876f0afa03bc03b87570f562942077c76f0afa1d9c07783070eae101406e89df07da289c36286cf07621b4c33c873b128610d4013876b06be129419640ef80ea25a44ef86c50da6232c46240618dd61fd439b86eb00ce257403083b30f1220b2030c15b0a161014077802700c2018c0f740ef8a1610142b986b3025a20d414382890d7a19e4369824902b626c4031807103de0e5c184855912ea024406880ef0b8610dc19f80410a620dc239bc7370e490ace17c82b28e6f1cdc3b9874a900b122c34688048feb053412480dd0ae21afc3cf88808ee7019c37580770ee61d0420286eb049205342b98ac30d6501de0a6824900ea01dc3fa88e5000d1cde3a585690dd6092403387450e6e01d4441823d05ee04bc4c74a1d83f605f24f2c2f90e6526c6124808c8e6f1d043a587370e8d25764ae86ea931f1d1c22a85710faa11da159c2b30add202e0138249093e202c196832b05e2001c036808f00b21f9a4aec24900ce2072159c2b30d651bae37587428f4f156c2ab87a6856704b455082b28dd71bac392471d949e0ec417c898e8dd71b9c375871c92830df419646eb8aca1baa49ac0b5072d1d6e02181648e531afc2b840d78d7e187406b87a28e3b1d3444486d113bd1bae38e87290eb61bac497c57111471afc444c79f0c3a2136558895d130e0b244d882ca905b277c3ac481d80ea023404580510fcd1c7638e87248f572a6436b471d8e3a1d2a1a2c21d068a19023bac9130ae11da608a87a28e3b1c7437347538f12277a39bc0dd080a0ecc3ee85c30d661afc35e86d30f3e19e439f82c9086e0cfc3ba882c8e6b013421b471d8ae21afc30e879f01ba0b2458882ca8e3307942e446fd8d2e1442033c0670e9d1bd608d81f302e9019e03387428d1f128c37a40678e4a019c06e868e8deb1ccc334c6690e911a3e1e083af0e8219de202867715dd18462c485a880cf019c3a145cd8b7a17f409f42b38da60aca033c0670e490ace09687af072a15642ae85ab159a11da033c74b0dea056c51483af0c220acc033806300ea07bc202850b95221d62159c3af077e1d043a3874d080a15f42b988d10d661afc35a86bd07d20f8c369879f0b9e19e452589430a1a1cfc41c84ff0a161d2426086c7094a037c4a0854c80cf184437a8a29075e29a44518061844a019c0308a270ed10186124881d00c215cc35f879f04921a3c1594067925e1c742b986b30d7e1ad4369879f0b9e24d439f883911fa292c033834707c6142c2e646118dea092451483af0f56018c03a806d00e201fc04086110e821d1c20285730d6604b436983970ab216ac4a182770e9212940fd817f0d42001c408800f0b8d18460ad83af0e3207bc202875301ba15cc44486b30d7e07443d7879f0c3a0b242d28611126e01040f0803f0dfa09bc4114611955e040c0ba812f08ea11742e041ef8e6a1cdc3a980dd0ae6170c35986bf0d7a04b43cf8679072e1cfc164875d135615841438937006e22443088a3f03dd1cd62b986b30d7e1af409686d30f3e19e439a83970ab20e142d585a70a1a0374144850b0b8610dc19f8a9c8e6b1cd406e875d0e7e21341644719925e1c6410d857301ae2242497c71d0ae61acc09686d3125e16ac13f871313ca1c5a497c5590b120e5c38b482d850e01344d2882d0d8d228e202840104920ebc53487530e6a03742b986b30d7e1af43d7879f0cf20b2413b82870b4a08dc097847508b624bc21c83eb1145035e10d827f0b121acc35f86290f3e035c56247ab8dea09241d785730d7e1e7c06e82c90d1f09dc11d40618ae61acc35e86790da61a3c03080d1007e01043d58289109b0a1c19f89a50bd628742d3850b0cb11eae3d585728567))) (q (q (ReplayFast.packedGroup 6 0x2b8a1d8c369141a0ec420283eb086e1d7406a89b712ae14e2541c7890b291f663ec87dc80ff2bcc03f87ec94eb079c55c4a498222199251cc027049e05fa46bc3bf11ad289e17282df040a1fba4e7c4d7139d278612986048ba322a42e887c6938f093c1fb496f803e28e24a3c7830fb924661948085064923a635a85cf0d7e1e7c4dd43f987b20fe245bc2e505be0aa43f245138ae2144c35f484f849205143fdc94715c502862b8858304f2087c05047db8f82173c43a47ab8222135c111855b0f150d5e008835705e9179e0eb81e90bcd01be03783a88b570fb446543f785ca0b7407387ee834306843a48af104a60fdc3a785ab055618d44e3891d0cbb28cc579463584a615ec4b7807f00e2211417145ab8c0a1ccc3738705043216ac3a083030c6a17d64f087468b57181439983c10af612343a38305123217d21fbc6e707ee1c142d5848d0ac61d1a2d5c21904a61814399857b078229c43a086350e8e15942d5874c8c6b0be432e46058942203a1fbc56507ed13f607382e487ef220c3a0874d07ee1bec3028743078e13f2302c7fb14e913f6129857b091a1d1c22a87da87ef1d342cf820707ee220c3a0825309fa1d0c1e380eb109e0b8c1bf88e087ef081c441825311d20b8c15382a907ee00fc1e3837f0c0906862b281a089fb1eac53a41a184a61d2440d820d094622dc399857b15c2289c53887410c6a29b42a9854f070213045638023025e05fc08181a10ace1d1427e87b110a7214c3a347b1949e1ec441f4635894622dc3a18ae109fe292412984a3041a28cc28d8af30c6a0b8a524c74d0e9e1eac5854a2785ba0b9457981cd149101a6118822d016a01a2357c1b5051e29bc41985a901e21aba4ddcae9155a244c1418a26922726e44ed8aad0d8e26ec4894a69906a088a532c12f0f79049e09380fb107907be09686d303dd219e43387a70abe2a0a00bc01703d2059234ac5890d2929462d981c5838a12fa525c51b148d28de52788b902c5267e09785b304ee1ef2441c24d078215ec24684a11105232e26b859491130df42a947958afa1acc35f86b50da61e7c2e788c50b520b1c41c852f119516ae2be87948693163c2c883471112138a150c111043204e41a442938542267a059c29304be02cc2d54a318d6e15ba1fdc21b07f528a64f488498b2a0fa432945018a022122513c9db058e0b2406989ba943b086c3e2438d82ba1d3a148c7c10d6a19f436987af135a250c1c6856e836b0a4412e81b50b51286619a833909f9284e1cb839500ca24aa1eec1df07b9255e2d385ad0362269237ac1450de9207624d881c908f1244423488584f2255a234c88508d11a0e3418468816f02dc330494189322502030c0e915e601824fdca650a21274e14081d3058d268627785548cdb19b434989a091f7133c3a240f381e617021d6c4dd0e890e9e3d688fa863f0e9c18f83ac933b28dc50148c3933a1594461499d8ede159c3b1497d807e0ae451849038faa15d2451c03f11b214942d948358432086c38040c181820afa32ec86d12fa24a225ec2b50471071e25e81c70a4d0f76089816081930f740644195897a06522d0c4e10b2908861108185106506be2e083870216088a05fc65d133a25940ae8745106a15c405f89030e0902fe373824911461d240ae85710d661afc3d786d30f3e0b1c16480d901a61dfc0d781b30b5216b42c485a10e2a02fc3a348a382ba1cdc39448358e8a057408b87290f3e187416382c9155e074c4c3465d82ba09dc14287050e8a0a1c144899d13a61d2441a865d0ae2228c373483582ba1ccc2b889650d7e1af4373879f0c3a193c124887f0bd2222c3a080d90e8e0ed416582f91069274e0ae85710d7e1e7c30e891f0bd126762cf82c300c12596497815c929b267435948e58afa225a465c83911fa0d1c1e789649143138426686588fb7045c3ed48898962212622d84728fbf0f3c1c283948fb7137450947cf8f5a1ef2393c1e512251b0e282847282bb05743a5465d878a0924013887f11161f7a2b1c9950cd623da0aec5670586167c4a6874515de158c38282850b3e0b0c030865d02ba1b9c45b88e50e9105762be8285132a1c9c0ae86150da21b6c3d68a210d86198232ec59f0586018432e87db0dcd158e578824d0aca1d343e787410ac6212456b86e70e92045446545638586167c03085650e9a1d1c2b1815b0fb722dc3ed87488ac71d1c126859f058601842b2874d0dce0454465874911421ccc08a84550e9a22242b186870d261b441c28467149e2884099c13314991f3e126859f058601842b2874d0f9e1b9c08a88cb0e922b5c4508883860a220a4a6c3c700c1158e2be88890d0e1b442b1846513b6288426d894c919715f43dc84cf0abe229c41c40bf9196053405f8023056126c603a8758934f2b7c193498f815202b42ad822e815f1b4c3d680b3015e20c411747b783a61eda3e7cadd0f9d18c624b863086a30d3c1a8859c8ccf0f8c333498384862bd2465c3c511951f3e12687ce8c630efc31848af822a22ba4b4c24515d925760e18aa2928f008c0ba43418a6a14e41a0836e923f07ac489c0d90595240e35986bf0f5a1e7c30e89830592240c3d048e5899e20e43f0c6d10e6f1e7c30e82c7059207ac0ec87368fb71414267857d1072279c3ed86c503d607643d786d3124216a4078828511c9) (ReplayFast.packedGroup 6 0xdfc2238ac88187030c37385430a5a203c12981a1146a1ccc2bd856704ee0ebc1e087450b6a18d42d9874107fa1c1427f82f9132a187433640c38a5a08341288a330186068413b885e8a87094c2968a3315e6068413b82e30a8616ca5a9c41f0b691e263c488b49633129458c4b51883616d2543c249150e05fa5a7c20903f61bec29886e6969b107c2d78b4b83f6154a5a4c3c70af518661f6861889c70d1c25884e2968f15f43bac775125924be4978724968b0fc45a1c3f30675251e17586430ca502ae16580ab09ae1ad435d85cf0bee14d40dd89128c43251c3d141558c421e043d140fb81f605525a0c37508a51a9e3538222959b05343eb46a784361c5201ec03d0d4d254e38a86e70e9218f44a9407780ee15ba549cacd152508a62af822908ed2cfe1de8908967b0dec076845096770dfc40a4059889a016422449618836258259cc3f30b392c661bc8554960b0f1407584528ba304442e84685899e1a120dac589036902ce2c480b28f73160c3dc498f8156263a43dc24f10f51e6e127879a959b091458c4a89848a2b3235cc4a50d712476123891c9203093c582406f877e01ba105c0e7041522de1228a888e87090c45b406180760182217c49b12010f2e21783ca87eb10bc1fa4381885e0e02215c42f085510a6217842888a311443a1444b88961d0a227c44f0e8511362268742889311243a1445388a61d0a074c0e90e8503b6076874281c7038c3a140e581ca1d0a20ac4150e850fc61f8874281d703ac3a143bd877a1d0a1dcc3b90e850f161e28742888311043a14445888a1d0a221c4430e85111e223874286ff0dfc3a1437b86f61d0a1bcc3790e8510fe21f8742887b10f43a1441d883a1d0a20fc41f0e85106620c8742882f105c3a1441b88361d0a1bac3750e850fce1f98742887710ec3a143c7878e1d0a1ddc3bb0e85215628a8854938f09b410689c6966f0c0424143c387861d0a51ac48d0bea29c42bd499f891a146c4cf84809273265449c86c8901f094c40748d5946a23544254b358232088a35cc20d0d712a563d787c2946b0ed455b4929946a1d22424ca21109120b654a857085b709ac16d4819851e20b2187c30f103121862b08890861f21841878928952b1afc35a861d0b9e2a52599c4cf022a219a43dcaf3029221ec3f64b3190121e8a596c24916592cbe0818664815308642b886650d661afc3d6879f015208ba596c06d103d28b62528a2c8cff155c33f4b2b80aa0242594c3ef0b412c9e073885082a305440454b25892e009c4c147e389fe1f8a591c1bb0a212c861a9834f065d2c7e1f08a82963b28cc01f46b9849e1ae258dc57d0b512c665668b1781c22112037c30100dd222e28d85b08f3712443cd888a8fff1ffc2b84b1580da0272588c515097d2c2e4d98ace960b039c4884af58922083427385150a9d230614a850911821ef2576c3af11212b9e22a85710d661afc3d7879f0c3a2b742f4827b13fe0b1a572c4ff01e203d423a4add84fa034c1644ad78a361244568c5b30b62153c57380cf057206fc46c82be8f3708344708023049e05f411a879a959b2a4c16e82a715e52b2e13689c6959323841714a93848a0b7c172821111c12a460ef8a9293671ebc28282f913662a4234ac5050eea1a52532c27714c91d5e124888a815302a43ab4a8d82ee052c01f4963825a1ebc4b14a278272086411888f7016a219454681b1008a2a6a16dca2707ee038444c420b8416234a05ec7ef007e02f416d4ac38d7e1ad430e85cf035e198a560c075048a022a18cc2f9063123ee47d8748815b1024056843295230be4282839900c62b2c39a4a4b8a3e0ab42db446d88da2a420e3c46d038d1d1e5258746824f049c3a34847908e1d1a55acac90e8d228e4518746905b20b43a34a5594aa1d1a445c88b0e8d297e2368a5e900b20143a3424188da090250bca170e8d1f5e3eb874682a305443a34aa595a21d1a551cae50e8d18c631887469307260c3a34a7794ee1d1a41ec83d0e8d0eae1d58746924b24943a3439f873e1d1a413c8270e8d04060808746908321043a34a2b94561d1a4dfc9bf0e8d2296452874693eb27d43a349f393e61d1a401c8030e8d27ae4f58746917b22f43a3485190a21d1a4adc95b0e8d231e46387468f2f1e5c3a348eb91d61d1a479c8f30e8d21a6434874690df21bc3a347fd8ffa1d1a0a5c14b0e8d11f623e8746828f051c3a3414f829e1d1a180c3010e8d147628e874688f711ec3a345258a4a1d1a290c5210e8d145628a8746829b05343a3449189221d1a245c48b0e8d125624a8746892f125c3a344ad88da12b2249c4930e8d12262448746891f123c3a3461f88da187a0aac46d02a9149e236852682b311b40ac4485890a1d1a240c4810e8d120e241874688ff11fc3a3451b8a361d1a183c46d060d14ae236852a82af11b40ab44ab88da12aa254c46d09510c162368304890f121c3a3448d891a1d1a3d4c2190f8a045c3d44aa1841a126c2aa47ab8222288a054c0a905911e0e2b887830f552a76127826d07ee0b7c10587ee8ba313742e84a99822e137443348cb8f12232a43ac6bf0d6a18743e0887494c317044c341f783ee2982548c1cd0a552a26013807511ae1fb4579498b80da262a357c5890d5d245e138867b10462bca43ac7c5022e134c48b46858d9e1a1443a4a878046)) (q (ReplayFast.packedGroup 6 0x7e62b886bf0c3a07e44e0434387c22802060c3bd16a216c402c80c1089909ce0cc8272852b16c42da80c191b20ae40e680c0852703a41bd845084ff07840e985c88147028c4b64227930e1c620fcc10f04fe12ca0a3c147166d07be19a8375089e033c21640f9878a241a00cc0190e5e1d32033c1f915e5006600c828f050a09dc20283b301f215bc35986bf025a187411381ef00ce1b8c37086ef0526088a033c3b3080a006413b8285051e019c2b786bf0c3a1acc096822703de0a5438883430e5a12441d9856f0d7e18741b382230e5a045c37c84f5100e16741a8872307e90d0e388826f0df21f141b342958766006413b828f00ce07bc1a1871f09220dc40818a2283df0ecc2b786bd0cf2019c00c8295052e10140f74371849e08343e6885f15190a4e13685690dba081c14982fd95e60b82025c04b086503e61d985730d7a19e40338019052a0a5c20280f903df2aa420286b3025a1af433c86d303de24ac50983ff1326140c4db86c107d610c20f7c6b30d7617dc35e86790da60ec207cc0f9076610142b986b3025a1af433c86bf0c12019c00c81ef0dae08ac098839b0b7a191c3ae82fc83df0a5414b81a081f30ecc20280190ae61acc09682270d7a19e435f86090f5a1aec0338295052e0dc44a785e10bb207bc118816302c2006c202812d006e1a7436985bd07220e542ac855d12ea03e425c850e872310143698391062210c450683eb134a18fc25a895683df006414a8297076610142b986b3025a1afc30486bd0cf20dc4033822b073607bc4954371880a0ecc2858b0e83df006414b83b30b86059c28589e280cf006420283b300ce04e42bc86b30d6a1eb409687af03de0dc4113c561044e0e5a1b8c371046107be369812d080a15740f7839486e32a5c1b843678ad21caa0f7c55708de25d2033c019051e0a1420283b30ae61acc1b381ef0456019a1b3c7150dce1c941a1c9c70e9100661d98acf080a0ecc3d6812d0da61ddc41085ad106201942ac85870b0a08b42b9839503721af4238864f0cf20d9c21886db0bc2284c4d285d906860c742e180188db710141d986d3104215cc35e86790b0e1eb409685ad0b0a1ddc0328831045a06e42ac839508e20d9c553404b809610c236bc4050a161d6a320c0eb05c5142e202850a8c7b0574317c2850151090e121874316b203943f282dc8927124c407462b8486053452d46218fde0b8213ec27d10ce043c259c5710f161ad42ab857f0b021f042e784630b2a0d0c526864084fb2a6426784c909b609f42b883bb8d7e1ad430e85cf138109fe26d84c9099e09f62b886b50b9e276c545425b896612c412d427b89ba16520d6c7990f1d018646b807500c21f9a0cdc63f0df905560aa888481af1c143a78939127a158a04fc41b07760e8a024c715013e012406b874f03361b9c02487490ae21afc30e87a303ce1e7c163827d1292247c0d0ca630b91066e0cd827704f21d5c382419b8ae21afc3cf861d058e1e8c0e8810301521c140a682490ff5035e38a89530b1209fc05f857101521acc38286d311ce2b32050ca7700da2012024c04901421d3c06b8570814f0bc400340a181e61c1442386e701421ffc37d40a18a360124161821b014213c44f8874515d60454310874081432d4c3998b55076e121c3c24049843606843a680490e9e146c0508705014e16c420b851b13d6200c451827706fe14c45a786fb13e21542053c8470dcd01260d0874d0b0614b4161892f04fe1b9c0508705009216a427f8acd017d012613f858304361b6c36b879f0c5e173c1638ac51066029c3c78049035a066c3bf41a18586086c2c581a10cda1d3a0d0c51b034216c4373841b082e1d042b48a250e8a2d4c0ecc11503b21cca12dc84b05f225320ecc3b5112103ce13c80a8813f18f4079871510122b74296821b0f4609ec16382c90092027c0ec874f12ca162412f862b0dae14344c38a3f0efd07663d1821b0ae202a435987050c5207640d6825a84f71e8c56e821b04fe09e413d874f0e0a0764020872715c61b9a0ecc1030bd2178c3a289590b7a1b9c085849b0df6080c54340f38e2a086c3a485710d661afc31487af0da61e7c30e89310f461d3c56e80f3123e2b92079c2c70592076404f898701e6096a572c27704f6178c2de8ae50b6502ae2b886bf0f3e02ac1634b638fde098a5b0c88b13d610a20d0c4911006222c4f58417169a07ec0d04b5f81ca10742284523837e148a5aec44d069e11425adc3b5080a0aca45cc1611172293a5acc8e101da1d0a5abc0950f212d5628d8ad096a7146c2478ad094670af45a94879840621e24f0c3b70e6503f607e81a8939b092c3a0482f8412154233bc0e501da00fa336c74d0ad202fa2a1c3f514d512361bc832c83430dd41bf803f06761464273854e81870dfc228408384a6020c2468b49010615943a6848d0af6030c3a7857d091a277c36286d3078229c43a089cd08fd020e061874f0a5a068413b80830dce150c3828219051e1c5416d86fb022219b416e82e304da03ac30c874c8cdb14b40d080c30e9e150c382828f0e2a0b6c37d80830dce074415045438a5a068413b8543108a18d603886248a87220c3a089e10a5a068413b80c30e9e0b8c06880eb058a19da041c52d034209dc4f0820d0946217c3e682e30af62d2401f8083105e29b41c08552888f) (ReplayFast.packedGroup 6 0xfa6071845080eb0ecc3ee83e30d7e1ad43cf85cf13a61d9c1f485a080c301d4122862512aa018401288e08b47087c14788328a17299c02585e2886f24ec37d44338f5a1ebc23c847709fe25443bc4321864210a2201c4cf11990f5610386fa87a7146c2fa850b0b610f4613586fa81c30384066808a870b236411c436b8a3e154c0dfc1bf0b650c2e464819303861202158c27114f61bea0e9c2710df5048e13582710e41043609683850d560f5455b40f7876e15bc35f879f0f3a26340e980dd076e15bc35f879f161a191c17486bd0cf21ad43e086b30f5e048c22a80f707a21cfc4c480b9086e0c2c4938473021a20fc265863f0d2e2c8a086c10d0b9903de1db856f0d7a19e435987af08aa0ac407b836a87a30edc2b78647131a074c0f085c905d21ad43e086c7099620fc08685c086d70c2c23942b18cd210e2142c401134503de1db856f0d7a19e41b5833108aa1acc3d7867f0bfe0f4c4fd85a50b460a14219843707a20c2c355892701ee0ac21e9c3b70ade1af433c86b30f5e1154201865f086610dc1e983d106161aac07b89268cff1a6449b851086d7294c1b58669879e10da32fc0b9050610dc18582b08c8f11541db856f0d6a1f0408b84668c2306ec32f413f836e04fa2fcc9eb0a36153c4228ad08443162412f822116ad17b60d78a2889b325642f68068846b053c4ad8234898f141417d864b0c92131c4148535009a0d942f582970fa5131e26384d91302268c32945ad8e82006438245818b122062033c067153912de36987ad0a0a1dd42ad8735045e1ac42d643e38b020f8c46740db81b603543be44b5896e12d22f9c283045d17a600d81648bc318743cf8737123e2ba414185e884c3145c25f82610b65176609c85710f6622b22e1c0870122018c1d7888d0cc1161e2ff85c88b0b0ff446a457981ce084402e456b8ae22b6435a450f91d215c2285c41b060512e62fc884889671abc3d144a98afe160432944718a6a11c429944a783a20592246c9030fa10d5e1ab832e88e301343be446f8ae21afc35a861d0897173c224caad13b62ac44dc865287bf292c33b844e87372ac42e442b188e611dc0dc813e82f70924245814d153e0ac4346817a868b088c4fc83451395090615a8240872f0de42244147892e051a19fc13911590c8619c8526818b03141ef4171894a05c2148c203145908fe20b83f1089d08de55a851b091e08d6181848482e703a44884171804e0f14246411d812a024c36340ef82e603bc1d7814902e209dc57f811c82e71d0458180ef81de1d020a4c1710e8201d412483bd10e205240a681730fce00fc25980cf060a24220b9c02301d2023a0b8c87f0e81047600e872481930ad41318265019204720b6c455099e160c4bb846282d7086c53d41698b561d62091c86b0d6e1aa2010ca3b00b6008203dc07b15c61d3a03dc06d0492008c03d86bf0f3e01b4124823b04ee1faa08ec1c70b71023600f8a4080f72a14046401d849200740b4816d02e201ec1cb4081885a0f64470837f08a5007600e85f30492020403887e5007e05f411a885e80ff0aa411f401d849200740b6807f023a22dc252849f02e605ac3a087490e8a08dc07584b3078a048c038832106ae0bd4105833506a62b8c216844a846f01fc0b68103003a09243ee86b30d6a1b4c3e0883f145e134c3a686fb122e046c1388715000e1fc4036874f126608da091c249003a05b403f811d116e129424f8173060e040c07584b3078a01b4193800706f6046c57181230e9d05ce08f87410e921d1437d8a570f821ad43ee80eb01f1048e18387410e921d1437d850509a6295c34082910d4a19fc29983af117d04760b6817300fe15b400e82490e660cfc08e8123001e12a40408b0100ea1d3c3a08b5b01d6190404888e1088e234a08ec16d00fe05ac0b9856d003a0924003811b023a21c4254874116021d3c5ad80eb0c8223841bf839b04150cfe0368470818703ac32080c311c101fe03f874b0e6605b400e8027116e129c2b383c9060e0d32040c2490fda020203fc24900fe01d43f6816901032bcc043407f8e9609242388071097201fc040833f003a1f9448e83c708de1d0219fc7e5067e08d417144b98a1e12e4073850a8a1f008c285c8e1102112e6124809088e31fb45798249010e05a60b6824902d2008c470823688df19a43a7416d849211bc238816d010d0e6e01a835b03dd05b61cd846f0492008c0b68ac88967009c1e2808e88e30e6c0a48470873711bc3a1824907361f94167823e88e301c411a885f007d11be033887a87ff0ed417c8963159d0ec61e3874a8487008c50d423d8b9e049e3a487450e9a133c1f685948143160c459401d8492053450b801d014205d200ec01d0143008c428401d90a2039c01c803b1306125405081030f360534124875710e209dc155801d0236049c27f8529067210b43cd862b164a15ac11e83b10e9108f6162823d0b36090a1d8c7450e9e1d2c2b786b30da616a433f8589140d08f61d782c5089900760a6824910e21d5c155823d00da09dc42880e7130612540508a170f3618ac003800f023e0074048835f075e0ec427f87490e9615bc35986bb0da617dc29983ff0eca184438d43ff8e9e134c2d485890ded0ec60a6883c873709240ba887b072f008c564439193b61e42071c0e901c600fa1b8c3070141)))) (q (q (q (ReplayFast.packedGroup 6 0xe42b3856503ca15ec0418725065a0cbc183831f0e9a018c119805703a2082416386370c721eb43c085cf0cc2283c384405780fa0172028c4a1052e014402b81b9065e154c2aa842106aa145c19d42978942159c14b82bf00bb0d5c02e42bf807200ec56f429781d2128401c85670aca0794029832d060e0e8404441e58a3622944798aa516c2157c10441b980a2015c196830711e503a607484a106f20dac1e181b903ca00fc20f812083cb0094149832d08360c1a0dcc0e909420f0c2bd824d1036159c1bc80830a36249440188f313d626140a987e9057e25f456f800308a60a5c59082f481d306e4074824d07a6079457885b309fe24e438241e587a6159c074824d037209dc3a285630e0906e607482550dcd03a61e3857b09461b9c39980830ace0f1c2b283d3060a027c39287450e821d3408a82f903721c140f2812f097a08e41c289c30e2a03a41bf8a7f08a2130426e85af0bd1079617c811508aa293c45c87b1146e1a4c345869103ca075426d84c90c3a1f0432b822308ce15841c38315081a0e520dcc13903721e822e6c5cd02f913c601981a6861713c437d4125824a1bea016c02d0df502ee05d86fa84d709ac37d408d811a1bea0ccc1990615048e09186fa85230a4437d45ef8fea1bea2f4c82f0df5179e43c86fa81fb03f437d403d833200f22efc199125107ce0f986fa8baf23ac37d410182021bea2e2c9170df507de0fb86fa8b8326fc37d455f8332286229ac6f50df513ee40e86fa885f10bc37d41958332065227cc9f10df513de48a86fa8403080437d44f591761bea275c1990dfd13a633786fa89b319d437d44c791321bea254c8250df5129e48686fa891b19ec37d445b83322322104c2090df506460c886fa8893208c37d412b833204aa0c6c18d0df507d60fa86fa806b066401a41a383461bea1c7c4eb0df5063e0c786fa83ff07fc37d4031833200c2109c199042508560cc8214842f066410b41938332064a0d3c1a70df506a60d486fa805f00bc37d438389f21bea0d2c1a50df506ae0d586fa84eb066413a436789d21bea1a7c4f70df50d0627a86fa84df09bc37d411f823e1bea08dc11b0df5080e10186fa840b081437d42db958615c2138c2db0df5081e27081af095107c61de844c83d31144226834f070506e621986148317062c37d406780ce2b2a0d8c1b903761ef205bc0b9016d068635987ad0d7e182425341658d7e1ad430e87c10689041e2828068808715c40d0878902ca04e4359821f0f5a21b41468877110a1af433c86bf0c1218743d18107022a057c1d9874d0e4a04e4436827700d213fc2b481f1040e06c42db83fd0085059609c86b30f5a29bc35f861d02ca1dc43d181150ad21d920d0c1650272087c35987ad10da29bc44286bf0c3a01a427f872510e61bec13b821f01d61d3c2db841f11320b840f8874c8337077c0cd416580d21acc09c87ad14de21dc35a85cf0d7e18742248164833707744fd41658b06276c2c7859109620fbc0cd415f84321362034c069071204e42eb8571091a1aca034c571071e181c09c806902ca075c0f4816308b6175c35987af0f9602d40d040698c0e0e3c138813900d215c435986bb0f5e17dc23c85c10a720c442f485df068101a627d8069071e079c0af84c706ce1cc2263c38f03be1bec03484c71662048a263c27101d6074447a845a86df1d443ac4069871e09c409c85710bae116c35986bf0d761ebc30485f70fa211e43e5855f016a131c1b785e70bde14d417c80688a6b116c2eb81390ae21acc3d787cb016a1aec2fb85c108f209c435f860906de075c54d436f8b8214d429c84d506220dbc2ef85e88b8307a455f44c782720e3c2b886b30f5e1afc304816503ae116c2eb87cb016a07a42e48a6302c50e3e3e18307071e04e43d6848d8f5e1f4422e82190b890e6e1bc84990aa90e3e3a48139098e1234293839b071e180a246c7491412123422a839a871f1eb43d788ad071e11e2278c4eb09f20cea1cdc7450272131c138839b075e1ccc1bc8499065a00540b181650222074430c439b8272131c13887ab0df613c439983c506f21264196839b0aa9149e36481150d26189c3048a2689f72a5436444c785f21a6c42544a7822a289a138c5d702721f0c3d7827107661f442af83b708f20bec32585f100d1116e2eb8a950ef5010e0b285c1008617221cdc015094d09c613885730d661ebc3e8845b0aae157c35a85cf0d7e18741118a6313ae0db62b4874c84e315cc35987af0d921d120d8c1b103d20e6a103c1390ebe197417081d1040e1bfc0b041f184e21f1c37d4037806e07c20f6c4550a0a1acc35d87af0da617dc4d6813d050a0bec263864b0c92184c4a285330a6a0db40f6412589f609c410387f51049026620a844c805b099441d80990cb6149c01f802d024903de2b886b50f821afc30e80f7022e0d122d0c41b1115143624788a4850f1acc369857d0a1a0a1c3ca42c993a60b2406985a08c8f0be445546198aaa102627886fa87d314ec0d98532852f0df4012832e82430de41f440c18836030205dc49f024228e2057c6d30f5a102414b8967015e263c05d426b840e09ac17045ff86f22c122fac2190c3117ae09086fa8703154c5368381158e00ec02a85cd8d4205622d2c4d70a69101e20389348b430b1c0f089e90bd6276c4508aab0cb1) (ReplayFast.packedGroup 6 0x98417081c505462a4c19380250582033c090830306e20d5c382437189ce2c444ae8a2a86af005403484ad11fd0c9e00a8443078a15442aa84ad0a290a8e14a827309ce167413082e1038a15a402c8a93077a0094160841d10b10a562b4826715260f5442281d10e8a1c14275899511de186c1d785d302c221940978a2b13e6123c2a58b5f0605099e13986e6804b098417080150fde0a8c1bf85510aaa145413384ad004a0222139c20d04ad071628c81c484c319dc222896a84af03ac478423786f2123c42a41ef841a2c62048c01501221d2a060c45709961192048c091144a0cec59c826d0181047612e825f03060472060c3f30ad212a41ba805901d62d0422783af077a10b40f780cd0c4a13ac41a889081230cec1f98569144a2ce413684a906ea024437088dd04362bb41f980eb1681024602c820d0aaa1544248846d049e190202cc091018213cc1308058837f0ed44494059837e01641ef8b3b0b6906fe0488b44818306fc0488b4500b2030400a856907be17fc20f8845007e15442aa851b0b5e217c25641bf80b20dfc40a85b5083e2c72060c1fd1215016611b80c100b20fcc1ba8b41037e038a02cc05901220cea0dfc51f037e154202cc237082e0fc4226805905290306060823f802a1d2a060c0c104ae0d0408b823e818313cc11b8091018209845a2839684c3105c19d40c181221ccc1da8b4501821d0211fc23f0982221c12bc4ed0e8908fe4458417144908de11f8417144a162c1d7823f083615a412b8ad7046e04bc20f84410a3617a42a881d104c2200c00a81170e962244505821b06ae0ad4370426191861bb446e8a0a84af15a43a28015047e106c21d83c50b3a095c137874107fa0ebc3a58733022e218446a423f802a08fc1bf85b50572053a11fc09104c2113c11f8b4284c309842db851f01c509861d78091002a09840a7874b168a0ad42b4859d0e0a1d14449826e84c3222c00a84c109da0d040a782b50e0a1ea43a240918a2e02442d84257802a053e3a580490e4902462738517097e107c28b84e706e215440fd85230bd22584048823712ba053c5238192812315a4130843b0a2e139c1b88551083e148c01f805310b607ec42288570bd2258400a8307095a0c9c4d480030326291c12b809084c3145c27383710aa2107c42285e914d609841394371883e139c1bf8a51007d0dae1b5870e80eb1d2c382874d00ea1d021b5c8af0de50d5e36f86f111261bb21aac2410de10b2e17c896284f71ad42e789db13d21f0426e827b0b1e0fbc2ab894708c50b2635f86b505921e7c2e782830596276c59487b6869f26f427087868667211432042c98d7e1ad43cf85cf05910c7e199860a863b094c1384315816e263c4d542bf82ba1c92153c4d10f210a5e0ff81d305c9093605c8470848300543a442338c761b2c4dd409987e20262109c61f09e1081e0a48389078a009c1b8880a82db0be422a84cf0f1e160c0b686c505d21ebc355850112f507d63c0844a83cb0d8c29c419f83be04440cf40a587de02920d6c7690e290646460877d0a75026e26081ac80bf20e42be85a9118a0f3c271402d8322112427b8265048200b402f8862812f0da41db831c805f098c132818b0136025c01f84e903e600bc0d541e383c602aa05dc1ff017506e6075848c835f080c58c417d848a074c21b8af3054e07d416e4133839a038a086c4cf114e225a074cb27091903862c8882b0b2a15fc3da822281af17b44f481af040e275a061c3751341020e0c581a4810301942f9405180a20fdc10887ee80bb03ac422854b01c2114202bc0eb1422211432080810185014616f8b1707ed005600a856d01060e34392403b81de1c1a00ac03b01d21ccc02b815b04aa159c2518565146a1d14570874d08aa0b143a082f90cce01443828a9904060174097813b02fa05dc00a81030c9a219c17484c90f21017654c821905f2199c21986150d8a088c51089f7021e12e2028c03b01d2015c2518ae104aa15943a685670e8228d4399874515c601443df8715025e293c559868a80af00ec39980e90dce017438a821b0ace1d1408a87690c2a186c3d787a500ae09344418a35058a1d0422a8a7f149e04344cc8467096204ca02bc6e700ba1c542b387450ed218543d6859f00ae1c1202ec5670dce167c3a2811500a21c143d086150f5a015e06b899e80a300ec39980e9049a220c3a382b5103e12f43a085b500c604bc1fe871c807700ec1b9837d094215b4302881b049a159c2b2805100ae1c540dc803f0a3e26140fb8481098201743c786d10c3a1e8c56a86e68373167c4f581558dce01f606b874480a31594302824d103600ec1b9837d00a21c5402bc2b912fa24140dc40518ace237404187250f4618543c987ad0d960144379870f02aa267a028c3ad0f1d00ee25080830ada00ec2b2805700fa1c54302881b049a159c46e87a306d61e4c01f82130d9627ac2a9855509fe13043c7805080fb00ec15c880312fa16d4213830709420dac02b808310360f241098567065a267419240578076015c1b3834f00fa0ae44be81b98b6a109419d407d80ae1024260803b09421c5440d836b007e27ac3738a7f0e8901764618a7f0de5015e30284a10a9a13fc2f38aa5049a159c373870512721d12028c8c30de624e4387403b879200e401d8adf00a216d413b80e90942)) (q (ReplayFast.packedGroup 6 0x15a400f40758dce01d438280490e9600e42b8869f0cca1afc141828114c6089a03ac6e7003e15a43a6805f0e9e028c15a80490e9600e400f85710d7e1ad430e85cf00ea1d245a88741120a16d420b833b067a13bc4ed8ab10cc6194c266825b04121cca03ac04908de1d2a01cc08901021d2403a801f0ad21d3402f874f0d6a23a40fa80390e09022602485710e95020600f8081091201d402f874f081217e2040c01f0ad21d34024874b00be1d3c39980810e92121c28d809f076e15cc35986bd0f5a19e405080dd0f921c541fe80be8103017c3a780490e960204382801f0ad21d342b886b500ea07d401cc0390dcd0206024874b003e15a4287874c80eb007c2b4874d00921d2c02f874f058601d439980810dce028c0bd870501121d242ef80aa8113027c1db85730d7e1e7c30e89d31312037c3d0408180ea1ccc00f85690e9a01243a5805f0e9e1e0c0ed8749131a027a03ac0490586053c00f80c90dce01d4037c63100de051c0534075803e0324373856900be1d3c0bd87050432009c24487970e9a0124161874100ea038c1e280d30e9203cc06c808104661e4c3d08103021602240bc8063042e198445680410502161c0a040f3843205bc06cc6230465034e4018379169a222a064c01f0ad21d34024874b00be1d3c3c187490e8e1c1410c880304ee14c205fc923090216e453287048147012411a409f917a1684181409194ea07d431c40498ace007e04f801f01461d2404886e70192017c3a788030092292415a870481231d1400f80bf01461d2402f874f01a6024438240d381461d2402f874f108e03263a2801f017f03dc0518749003e1d140128a990e99028e00f874500f721d42b8401f803e1b9c161809f00f61d242b68745029e079c02f8259022a15c433287f90d7e036406986090e6e0a740db89ae80f7027c00f86e70e8a04542b886bf0d6a1af41dd879f0c3a1f0433c874d035a2ac41a28025068209bc1db898d01ba1e741a1859c803f1d1404f805f0e9e049c03d80a30e92080c00f870501e61c542b886b50b9e017c3a781f90e9a02a43328025068209bc13b81030b3a06ac487835b07e9007e1018455049203bc05f8007003e047c0ba8291025e1ccc42587d51135028e3a2809f024e01ec05187050a5a017c3a785710d7e1ad43cf85cf03f21d3448f8ae70e2a09bc06440bf8492046c0a2884f138607ca03dc14d0e9202fc02f807a829b15b402f874f058605343828b2d029d0536597814c82bb00943a6414d8ae203cc35a87150b9e07e43a680a9068209bc13b802e824f1d1404f805f0e9e00e438281270e92017c3a78091812202a2093c05f0e9e00e405fc0a30e0900e6124814d15c62a7c01c8023040214d400340a38ae2178435f409f8e9600543a48745013e1ccc5778b3310361b9a04fc74b15de02fc27f874b002a1d2402f874f0e8a162c47d8b330dce09540518b4915b6125404f84550e820be4344847306c61a2c34887c10b9e195c51784630b2a288408783130fbe1e4205fc74b002a1d2402f874f0e8a02fc1e385650e9a23ec59986e704aa16cc0b9874b002a1d2402f874f0572236438a81890e0902fe3a58aef0e9600543a4830900be1d3c3a28b330dce02fc523839f01de1c542c1821b1486043c0b640bf8e9600542c587050e921d1409385e10da1028e3a580150e921d3447d83690a6608f4351405f817e057411b815d03d6117c336857d0ae21acc35f86b5050e1b4c3cf861d0b9e164405181e100be09dc144884d0dce1dfc020881083c30574336857d0f1615c435a85cf0b220d1c35986d3050e076c26681e10dce03bc20788c513b60d3a051c15d0cda15c43fc857d01461ad20f5c66d0afa05742b8878b0d661afc35a863d050e1b4c3cf85cf0e0a07ac1638289122507ae33684d5098a15f40f381eb0a5e1b9c2d3840f01dd08de3178704846b0b0c0a74209873628cc104422188361d3a0f8c53f0a7a24620f7c8e1059e0dfc2aa41c986fa2bda0e2c9950cd629ba0dfc0250e790546122815083270864259418984f21f843c7409584ba097c0c48095063d06360c684be81331d3c048c2771005017620a81f080b309b43104025802a00943a540578dce0074382402580b20ebc01283f100ae12a4584811700ba223c38a405d822e09b42ce84c1143d016601283f100ae17fc0758015095215a402c874f0132114c226830306fe1064422803f0e9602442ce825715120b842a387ef0392120c02e81c50dd9024600a802507e215a402b84a901d617fc04c874b04da1d1402ec1170d4e1e0435a873310961d0202bc56900b900962b480590e9e009402b405d80b21d3c02bc0bf0e490096048823f004a074c13680590e9e139c075805716222bd40c0856900ba0ef456081be80bb01741bf82370606064a0dfc70511ba1a9c30a86290b461c520c9caf510a20dc202ecaf5004a074c27385690a2a2c4413688550aa20b5c0fe805d03260ebc1de8235106a2374448405781d6024411f802503a609b402c874f00ae0ef456084af0e2a086c382828f0ad21d143d48a1d09be1854314822080af024411f802503a609b402c81bf003a09143738057075e0fec38a41bf8e0a01643a7802504da074c0e284e70dce1d040f785690e6606fc3a241c58e0a1c5446d866b0d59009627380590ad216741398267052a) (ReplayFast.packedGroup 6 0x8fc26083e10aea1ad43e085cf011e0ba40628465022e043c27c83cd0b2615fc3c840c589820f842c6408f8b9e1f0426083e10b1a118a045c23f09822c7a042c221024101e637980690e1d01660e681270b9a0156011804c80a309cc01280d9009a09d41bf81a30415013607880ef007d00c62488121023610f40678b4a8017034c08f400986f2123c1974003800602c408d80f1108a03bc01f815f01a609dc0908025002a002406f8303058a1214097874b0e0a15d43e786b28013000c058811b01e22114077803f00620cec01280030162046c078884501de00fc0188543000602c408d80f1108a03bc01f80d30242009416682d100121244005842900620cec27383710aa20e741d08055011d00c627983770aa1002e0048491000602c408d82d1059a03c442280ef007e057c09080d301be0c0c005800502a61212005c025002a01e41e5808a8013000c058811b01e20142001c00b091e000c13681d3001227140188059091e256c19d8199009901660128015067627d40b640318012000c005848f0062014642285990a9d00c6028803100a2031c004800b091e11fc0058301002a0094312816c806303340624009802a0094005851500120df41b9851d007e0cec428803102da01cc21183aa8013000c2cc851d0ad2000c005848f004a00540e48555007e0b5c004805902de00c642883bf02d90026005848f0006074c02881c90aaa0b6416b851d007e009400a8059010a0024018820f01960efc19640cb864601cc045400985de0d740048328810b21440b64059860211f402c40518b36000e549800b00060c040284059938605b2028c025002a05b2001c059066a002c2b4848f004a0054241847f025e13fc28e8a9300a2093c4ae815300060bd40f881c90b3a00fc5b183d902f202142a282fd01fe032c1d988270e8102160b7808506510146005848f08fe14745798a9309fe120c0978059066a15a400a805105ca0b7c106854504ee05e40b783af02f505be1928a03065903fe17e82770e9605cc2b985890d7e1b8438d861d03590166005848f01fe05bc429833b06e613cc4e280590a3a2a4c0a9848281ff002c2b4848f002a062407f89f306760dcc27980590aaa0f54549818f04321c120c7c74b11ba27f207fc48f01fe11f402689c506750626005848f08fe002c2478aa30ad2005427f85150a3a0cec1b984f30392167402c835311c6120c19483af025e03fc5b18af3010a0b7c13b817902f705cc2c4871482f31d843788715038a1c320b9c6d90b5105be0058025002a0c04549816d8b5a1d2a015c4df07d600ac174834a80ff019c00e8a6880171ccc005823f0ad201fc01283b70e8a1b9c094c01d015f224c382407f83a60f54373824f118e2bcc172400b8e66002c2b480150e9600941db856f0d661afc35e87ad0c3a19e43a2807f09520f841ed81ad157a05f413b87ef0e0a1ef402080af13c5002e39980150e96002c01283370ad21d1403f83f5095101fe01283b70ade1afc30e816c80b3124443e400b8e6615a401280150e960cec3a28a25076e21ac35f861d02da01fc13784a907aa129c1a8835b0aaa063c0c581ab092204a4005857915e601620b6c0150e96224c382801d15261b9c13681ac82bf123c444415987da0da44e7414f8156046a0a6c5050d8a1b343d786d30bee04f44a1824d125905061d480cd0281052607a8121090a088418140e181c2047a0a2c0c9023505062cf842a824f167c29541258b3e14a2090c5b10e9d047e2da874e823716cc3a741198b6e1d3a07bc41f0e9d03d6290874e81e70adc3a740f1855e1d3a077c2ad0e9d038e15d874e81c30af43a740df88421d3a06ec5250e9d0366152874e81a70aac3a740c98a3e1d3a05fc5170e9d02c628d874e815b16bc3a740ab856a1d3a054c0ad0a15029e10c8b34814b0ed415940a3866e17ba04fc3b5136502460d9819a8113086c3dc4081878a048203fc337024901d61e2829280db080c27d405f848a01fa026c4e716210126006872480671874313815e805b105c3a7402188d2058200fc45d08e9003e0d2800f00650036024874b0e52003401087050f3e187455c89890f4200b400f40398c3e069a016ca3f04fd007e010870500921d2c00685710d661ebc30e87a10f3e1e7455c803901ba00b400f845f0b76117409d847509fe0db435e86790d6a173c13b800d01ba0084382805f0e9e0fb4307804d0daa10d2016c69f0ae20a0c14087190d7d0086024874b001a00e400f805f0e9e089401086e700da028c12c82b50ae200b435f86b504de1e7c30e85d50b9e1d344ee89d101220fb406e8ab90f3a03842ca81d5014a02c414e406d80421b9c0ed80490e96144c0064021803e01243a58039001a017c3a78ae3004209dc37580ee804303bc1c48307049208e432a823b025e018c036800707fe0084399400d803e017c3a780a300ea003438282b50102126c4828a330b6a07ec20b80c3067502063a480490e9602043a680390ae21ad42e789b90d7e187435987af03c600343828075003e2ab44ed8653155e17ec0ad845f023203c407a84770292081c4f2400d80921d2c040874d00ea00e400f805f0e9e0894044800d0a1e1d22006c5eb09361024101842f035e07dc06182f3000600340ac8178811301243a580810e9a15c433280a90592042c1408a608103))) (q (q (ReplayFast.packedGroup 6 0x1d140328a570d021b2c2d5874d00ba0124032874514ae1a1c30e811700fd004e07881730099002e0098049000a1d140058a7d00890216063874900e3032404540458092004c3a4809d02a9002e00584d314ae1a0436585ab00e2077c4bc80450fc6031a022c04506d501c637885650de5002e1848355010a002c038876b013b0474045c24501a62bcc0678635007d021608b8219132a149c2b186150c36266c3d685d309960cfc43280b5012101162b2870c80271d14009874914fa0212009c7450092009c127801d08aa083425286b9145a173409781030192153c2608085107e19f43d7847705ee009c3a2812b00260114195408590361d2a03ac73b0ede0da444e406584821d2a02ec5650de1016e058850c80a715c435a85cf0d7e18741f6882b0f75002e38680150e150016024800b000a03ac09380cd0e8a0124002800b009a2c4c075829701d600740c38045875e02ba005c04901d61d14066804900ba09b438a821b03a6045c00280450116002c07b80c7038200fc02d8025033215b427f806501de287444886150c360ebc3d787a508a62d140b08307056222543f98053061a1ce2022c049000a019406680eb05c601740cc80250e8a074c0428705008a09b438a821f05621d22032c745019a012402e800504ee034c02682d100ca08841de8b2b08a10196136806480bb0014024805d01ca046a02ec049019a036402680ed000a0b94102805d0082034c13b802500ea021602482050e8a03b4002870502ca281203ac7450e2a1bc43b58835022501762b280cc800b01241278004809f04f436340058092091402780ef009e047c3828745019a0124027811b000a09b438a821f01ee0664075805d01fa058406e8b4500ea00fa002c02d01ee01240278199019a0094075805d0e8a0b840e08215000a1c5407e821f02c22d1403ac0ab034500161328263013a001422d405d819a01240e98120809f033402482d501b21d14027813300ea01741de808516ba1c1407e80f5067501d63828049009a04cc03a819901b21d140d387148267012402680d904ee066c3a240fd804a03f40b5874881fb1c7c4bc86e0809f01240668199059a0b4c16a804d01b21d1438a819f00ea1c140d383bd010a04cc228804f0b2e0e8c07e830508fa05220d3c21f03471b9c0ec8740833f09dc0cdc22100cb1c1438a821f00821b9c3a081ad0c2a1eb4117822d00ca278a0cccb13019b1d34066817984fa1d12072c2df05ba039442140cd8332047c07b80cd009205e40ccc049019a013407683b1030f093c488417981d61f9442e411d8192031a066c0cd0e99044e269811300421e9c316860d04ba067c0c3811c82cb0ebc44940cd819a058e54c874482c303d408d40378f7a05840b1828d006d0336373819900921d1404783d101d60592055c37b160900f6075824501a60b8c16f819504ea00f440980ab02f22c52022c04d019900de022803683331d2c3a6819b0332012400a870501d609145a480d305be08e408d823b02f209d423d81c71315066637382190e8a1374024899b01d6094c1e381990ba209d41f080d908a6033402d82e283371d34024819b0e0a03ac12280e181160384263419b8dce00543a48745132a186c3d28115099e237c49f81090ee60f9c3c841998092094c1e382df05ca2814026416581b204861708121098d051603d874881c303dc0704053804a114c5a28053095603d200dc5dd003502ae0a780ab02ca09a2099c221010a1134099811e81e703cc0a2415f82be043a038c24701a6005424980610c4a08e4063800b00e2072c1904195848a2a4c199827500e2204a0c7c2450c8105b6055816d0472018c09782ca82df0834248816e8313036408d417b89fe031a02ec3f101d601720bcc02d001505ce42284fc815b02b4227417189fe01a4058416f8162154c1bf810e82db02ac11d4165832a08e2007c00f0351054e075845082a303ac011804d024f0b8c3f2812181ee047a087c04d019503fe1de80f7074900ae1b0802a81df088408f40e388fe021418140cf84220b8a066c0cb02360b8c06e8214819702c408d40c581d21c8406280b1018f034c08d40c5802a1dbc00e86f3018a1f742b989b1075e0542062c21b0d661afc31486d30c3a02cc0da8ab10b920104428408f901206b2045c0d305c5020610d82190e4218ac387405f83de0b8a029c8e302dd00d6122805f066500c60b2857080431e4c34089ca8013002411f84c10f0e0572008c275006a1fbc1bf820a80130024064805100220f6404040118012150429e805106f212ea004c085018a023c063801106ce08fc01284c10062002404588010ec5002602883790aa607442408121025e06f421d80f7007e014c00482e706ce1304012808b0ec6044c0104031847e13041f08025019600c454186f28197014411f8309004a0c1c0b880ce802301442478307094a15240638367047e0094047837906120d6426083c5019e033409080cb087e03dc00840cf8de61bb413d8570819b200452487088197038c08d4011807e171c4d380110069031e1ac833a811f0d644ea405186b2023c272833b00a203161ec812080a3023c27f8541016213941ac833b047e0f64024800b0e0a01a4373824f00a21902047c7450e66009411f874d011e0ebc1da8741009203ac11084510a7e0dfc0268118811f) (ReplayFast.packedGroup 6 0x1e1a000c06f0001039e55080008187030c00040e58bd6000205dc0bb0001000e001836e81b7175c00040d187360002067c30b0001033600184e2819725bc00040a78006029a063c48b000103063eb80008167122400040af90de0002055c869000102a6243800081471704000409d9282000204bc003069101b60368000811f10bc000408b871e0002044c499000101f6178800080d7000c176405d8706000202ac46b0001010620480008063126c000402b8ad2000200cc49f0001005624e8000801f159c000400b8002122c2f581ff049e05fc02a82e28007117c000c00100060afc015800b002a003c3a2800300ba010408a800113ce0192007c00b0006000415f802b001e00560be874c801f00ac001874b0e8a0174020811500ca000400a800b057e15f41f689df11f61a1408688a90d8a157422b845901d2022438a803112be01ac5ab83d680171c14001874b000201740208745022a17d45774003801a00ac3a2804900061c1402b8179011e17143a6400380ba00043a2801902f2000c2b886b30d76002c3d786d30bee003c490850503da04ec14289b509860a9a001c2190e8a15c435f861d0f76000402e80190e821b9c03e8733076e017402481790e9a000c3a4800100321d04373807d0e660da43a285710d7a19e432786b30da61eb418a8a0d0116251432482ff062e1184511407d809200ac1df802700fa0c0424b834c811701741b480010ae21aec2fb86bd0c9e1acc3d68019005614cc0c8850313da01741b483b70e8a0c6c04b82ff05d225fa044c74b09261cca02ec02b00ba1d2c000800d0e4a090400a8745000a0c7438a821b15de23ec47286c50d9a18a43d786d30bee02cc04486e700ae022c24a408980ba1d2c120800d0e4a2bbc015831d0e2a02243a2405d8e8a00ac024809d105a01743a6409d813a05e43a6409d809200ac37381ff03a6095a04cc4ff0bd1025612781ff09b209dc3f782430f79024e075801d048a10dc379407d83fe01f2045c02b00021d1422a8505027a11c2018c4db006102063f7826a80ff06fc39c407b8d1e1cca03ac4ff1635003e3a4802b0e9a012400786e6808b05041d1400f87aa093c0e98341001d01063738001008215f4015800d0e4a01143a281ff003a1d2c12084cf00ea124c24a8705011a1ccc1b4807b0202001c4ef83ed12e6227c367850901b619e421c8435075e1944162407b892a1c5440b84050e820f042be8715102e25cc1fe84ff11da2954003407580821d143a58241099e00040068725005615f422a8057029a277a007c4a9138e028c27a829701ce2034007405381d6093c07c402b8e8a014c03d802a80a71d1454c804195de1d2a018c3ef05d21a0c2c9402b82c600ac0ae8748805700043a2811700ca15c401886b30d7e1ad435e86bb076e1b4c30e87c10cf200ac4488aaf0182156c10e86530b7a10041f280a880532a4c0ca829f04e900161e38a5c800300a400287450082014c000403781b205c408d400b822a1afc30486b30f5e0c3c0d0400180821d1408a8029009200141f6800b099e16543ed86cb0d461a044e484650aae00dc249873306d2000201bc7450052133c08a800507da1654365868108ca155c0848a7313921f6c35185cb0c8a00dc18482eb06ca00064b983e9000100de3a28029099e045400283ed0b2a1b2c34084650aae27242c5873b00ea0da40eb800112e5002e120876b00920274386815b001601243b583d5006e1c5406c83d109ee032c17e8157031603240e740378ed601240058745005226543c986cb0c36174c30a86290f5a00141f68219022a0b0c2c188770b26132426d8037027204c404c8094808300a40bc8049008a0194373800b0092010413887148083086c0204001899e24fc0008464808300a42c18049001607fc00283ed0e8a133c2ca86cf0cf21b342fb86c50c521d2c40d873306d2227c1f4853309fe0104171811901a22912020c2c304ee013412f804101261df203ec497147100a63a68b130e8a00a4024800b00bb05f408a86650e0900a6024800b0dce093c14b84f501ce0132010c48f0392043a00dc2450051002e3a2801b0016012400281170042017454c807b0eda02c40c4871504362be4448873d0766123c452875880bb008400d800b009200143a2811700f61d2454c86f300ba020457d405d81621bcc39e820d02bd008600d800b0092000c0a287448037017400d802100160124002849304821d340ac87328043159400dc01b00421dba014c0b10026053c13a4021800a0fb43a284dd1429006e02e874500160124001876b03be134c08b800500421a943068029033a060403f8715035a086c0c28183022601f430d82770ba6046c1ee88b109fe050c29b860106d2006a03fc04901b22aea03ec4d3022e236c30d85d307ba04d40ef810504320084306802902260a342df405d8dce017400580050e8a1d2c1208495103615ec2698a7108fe13fc57787330b560da44b8400188b2000202ec04904a21d2a022c24f04a61bc2009c01305ba2c5c16f400b808a1d1453e800b0092021403e400b800a01143a2804900161d2439983b71126017404e86de80bb1d1400280490016011439983b7025101160058049000a1d14022815b162601742698a5703be1a04352873306d2100c29b817b06d50176120876f09ba0fb450a4045800a)) (q (ReplayFast.packedGroup 6 0x1414002857d00221b941da82f90aee220435987af0732007e23c822b0dbe09145854011800a004400dc3b50e650046000801d0afa1414002857700ee1acc35f86b50d7a102c3d7861d0b9e193c4dc8aad0ca6190c2ed85fb00d6004418c8702802f1d24373800107aa0104018806d003a093c072808d01860dfc109817680132a3c27085730d6a173c4f486bf0c3a00243d040118002029c09d801e80170004003800b0a5a03ac00886e900761a542b887170d661eb400b80e900ce1d6200bc0e507a20252008c0110dce093c1de806f01d6015c00085710d661a5425b87150e9a09dc52c4011800203ac01580110027024c379870f01ca1a542b881230e421acc3d6809480231b9c00080eb003a004438283d10d2a1c52008c00109b209dc5a3400b800e002c3a486e7001b0094018801080171b9c00e800c8013042c3c840078e9600ac0008007003600240058245002e0edc43586b30d6a173c0118969002605b40b4402390d61ad42e7874d116a03e200ac6f310e61c82005c01d000f00ac00d8009000a0b0c00a85710d7e182400b83b7001600042b886bd0d661eb433c86b50b9e1ebc29683ed08de27644dc89dd1166001c4a586df0aae02dc027400b80021c3c03c86f30a0e002c0004017800a1cf423786e4802b005400083b710d61af433c86b50b9e1acc3d783690e9a0fb44ec89b913ba22cc4a58439086218fc2ab80d50ce21b1c20989ff132d0056002873d0ae21ad42e785ab000a03940ff878907da1c4c54180d907a2130400a84d8801704e402185d90d3e005c005401b805601940048085001200143a4801b0046009c39e870f0de6086457c40278ae21afc35a861d0b9e277406b402380020024002801b00820f54011873d0e1e1bcc1db886b043204e401b86b30d7e1af439087ad0c3a193c4368ab10066191c145402380120fb43c485710d661afc35a87ad0c3a173c2c8882b0afe088c08180230e021b840008a6300d21a640d88510804703641e8808305f9006e0008005049e00c4106801b07020324579401b800200141278031041a0b8c1c080bf00b100560d2818b15e500360008005049e1d24018820d01ca023c020817713de00e2004c02b000a1d3403d874a800b00ac0068009002a0012004c0090e990066075801d048a00f4070400980121d2c00c852d00e6003402940198002006400d40098e9600242b886b50b9e28f405d80218a5a01ca004c0010012006e1838749001a0f142ff83790112238c1fc8152801300341e287490bfe0de45af80090035006600683b90031006e42280d08033088459e804d023d0036007874d001a1d2a009c00101a60f4452f400d801a00741f6856b0f1201cc38a8071029d0036006830900321c1416185ad000204e403485710d7a19e435a85cf0d661ebc09687ad0f120fb44158591002621b411885570ab2092c0dd840708ee23e41c9804a80331b9c05d800d0e82092c02e87dc801b1d343a5800d00c20e2418482c30dce15c435a85cf13be004e2b886b50b9e1acc3d787ad0f120fb42c8882b0aae1c14000813910da08c423b8611016a0bec14d86330c9500361f68019004e02ec3a9800d11961d22006c001049e0074009820d04ea03cc2e6400b816a23e2000c00f0e9600ac00040078dca1d241b48ad310d500060248001000e1d3400e800b003601f2005c01d00b601ca003c001000e03f43a6801d001600a403e400b803a01cc0758245015201041ea805f1525001e000801d000e002c014807d0e99002e059808b0015001e00080070e9a0004420801d07da1b9c4e68616800f001c005c74d003a01ca003c841018a277c36587d90e8100063a5802b00020034003874d009200840394007801a1d34000804902de1d240178049000e19dc005400d8002008c3a6800d0e4a01cc054870501360f5402080eb0ae21554359858106fe020438a407380e61b9a011c74d00920004063802301d20046127820d018609cc32080cb0021008e0ff80e5018e1c1412780ab02fe04bc0a5802315021c541e880bc80fb1b9c3c18748804302a4010807c81371c1452486e681170de41ea80410aa901f605880e2808b135c3c6871480031d2c024802b0e0a00043a640218162057c108810e8003011400086e7004201ce237874880430864058805b0312236c38a879315f2160c36587330b1e1304010405b816202a402083d50a9d001e06e80c080031d3400380010e82092c3ee83e30d7e1ad430e85cf01ae0f4405087148003016c0008733076e15cc02ec3e30d7e1ad430e85cf01ad016e1e88715014200044f04007808a001c3a0824b0fba1afc35a86bb0c3a173c2fb80ed018e02ec3998303013a028c23f84c10e9213fc53c400780b61d24003802f89ae0b6a003c05b0e92001c260805d01160cec06f80bb0e6621ac1b486b50d76173c2fb878f0a661c5427f80d90231001e07281ff018e036c04e81a5028e2294057807d038603d4003819701b200ba02dc0c70162016c10681890e66153c38a83b70135011601585ad00e603f41df83010089040638281930e29027607281ff0202036a039c5ad067203f41df80b3114a0c0405787fd039601cc0928adf013a00fa080c9ef035503f603d874c81f311bc37040c182960302077c9910f4100c6018874881db0f8c06b40e98f0e135c3a4406f89ae) (q (ReplayFast.packedGroup 5 0x2429680eb000a0c1442f82e30fca03dc07f811903d213fc1d7808700c600142ba86b300021d041cc873280130004002830500fe002400880130e1e00943854013800204e403484ff0016004c00ac221077a0e8a009c759004a1d52008c749004a1bca006c007000600340108011002603640224013849e14b4075800510be0b8c0e887e501ee04640f484ff075e28c42d24011849e05440ad80eb03fe0b8c13b85c300ad00363828009001a1b9c000821911b60a8409c806902221eac30a81b303ba03bc3d688f7016a02442f18331096a0e2c2f2400d8e0a000400882770d3e0032008c005001a1c14000813900d213fc08c802d044203dc06780110e72002c3aa40118bd20dfc1ba803f031a0cea006c6e7001303ac018824f0e92002441b400b8002212c17c83b50d66258c3d687af045208b444d82770aba161408c4009841a0014026837f01ce154c02880ac8007000400382c3001200340058505020e000c0ef81110ae21acc35f86bb0f5e1b4c30e86090bee21cc54881670a7204dc023801106221cd436182990aae02e44a14011800a1cca001c001001614140ad8005060a00ac39e8079048a06e42b887210d661624369809f0b4e000c1fe8b3e8017001403f800b0e920094088815b0ae21afc30e801514921c3c1228011053e1d640c78035076a2c1a005c02b0eda0f5401580eb0ae21acc36980130e1e06e40c787210b12002a009c00100861a7c09188f4801b0024003846f001a04442b886bf0c3a088c2b886b50b9e08743c384e1099a0e42008c0eb077a2bf2006c0010afa00142b887870d661afc35a87af0da618742e789db11fa003439c8ab1019a025c3398b1b0b4e0be405c8410801b15c435986d30f0e13042be80eb07aa0034008800b031d00462b886b30d7e187436986290f5a0402006c3d504d6020413b837f0fee2c6a005c04104ee0aa447085a906fe0262004c001000e001400580090a0a003400886e5076a0be42bb86b30f5e0e6400f873480230024002801b0002093c00e850501d600142bb86b30d761ebc2fb801100ce004c17c891b07321b0c39a850108f2117413b822b027e0b8c2fe81d103ca18fa009c0010e061a54389401180021ebc282873d0e1e0be41cc8735045611e2006c007001600240378010801300443a4802500120034379400980021d2400880eb000a004c37283b505f215bc46886b30d6a1af41f0812d0b9e193c3ef88390982002436f8245014a0ff4226844f06be0dfc223831711c207f42a582e7006a03ec02a4013800a00c4106824f0c8209dc00d8573151e1acc26086d300ea153a008c00101d600ac00b80130002) (ReplayFast.packedGroup 2 0x124007874b000e000c000802b00310006000800700060014182800d00121c1400a80050056000439e80790de61d6427f8139001500260038003001a093c004804d01e21f9406c883504ee05440ad8057049e24041d788910aea040c35983a702e90026000824f02a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2456845 : (runProg 6 (evenMask 217) (s2456845,get4 s2456845 0) p2456845).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h14 h26 h28 h30 h52 h58 h59 h64 h106 h122 h128
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u9 := (R u26 (R u14 (R u10 Z446 10) 14) 26)
  have u12 := (R u26 (R u14 (R u10 Z452 10) 14) 26)
  have u2 := (R u26 (R u14 (R u10 Z457 10) 14) 26)
  have u42 := (R u26 (R u14 (R u10 Z459 10) 14) 26)
  have u78 := (R u14 Z652 14)
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3921 u42 42) u106 106)
  have u67 := (R (R Z3922 u42 42) u106 106)
  have u76 := (R (R (R Z3951 u12 12) u42 42) u106 106)
  have u33 := (R (R Z4085 u42 42) u106 106)
  have u97 := (R (R Z4086 u42 42) u106 106)
  have u39 := (R (R Z4114 u42 42) u106 106)
  have u103 := (R (R Z4115 u42 42) u106 106)
  have good : Claims4 f s2456845 := ⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33),Z1220,Z2385,Z3505⟩,⟨(R u76 Z581 76),Z1558,(R (R Z2642 u113 113) u123 123),Z3778⟩,⟨(R (R Z859 u89 89) u113 113),Z1799,Z2807,Z4034⟩,⟨Z1023,(R Z2059 u103 103),(R u57 Z3111 57),Z1023⟩⟩,⟨⟨Z183,(R u57 Z1253 57),Z2420,Z3574⟩,⟨(R u14 Z656 14),Z1581,Z2690,Z3826⟩,⟨Z903,Z1856,Z2843,Z4063⟩,⟨Z1120,Z2214,Z3225,Z1120⟩⟩,⟨⟨Z334,(R (R Z1393 u89 89) u123 123),Z2466,Z3632⟩,⟨(R u71 Z739 71),Z1605,Z2753,Z3866⟩,⟨(R Z940 u3 3),(R u37 Z1908 37),Z2889,(R (R Z4132 u42 42) u106 106)⟩,⟨(R u71 Z1165 71),(R u76 Z2259 76),Z3321,(R u71 Z1165 71)⟩⟩,⟨⟨(R (R (R Z436 u74 74) u89 89) u105 105),Z1475,Z2560,Z3699⟩,⟨(R u76 Z790 76),(R Z1656 u128 128),Z2773,Z3983⟩,⟨(R (R Z992 u28 28) u52 52),Z2022,(R u57 Z2928 57),Z4155⟩,⟨Z1196,Z2329,Z3382,Z1196⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1224,Z2392,Z3515⟩,⟨(R u76 (R Z594 u74 74) 76),Z1563,Z2676,Z3784⟩,⟨Z868,Z1818,Z2815,Z4044⟩,⟨(R Z1046 u5 5),Z2170,(R u57 Z3118 57),(R Z1046 u5 5)⟩⟩,⟨⟨(R u14 Z261 14),Z1355,(R Z2430 u103 103),Z3589⟩,⟨(R u7 Z710 7),Z1585,Z2694,Z3830⟩,⟨(R Z914 u90 90),Z1867,(R Z2856 u103 103),Z4072⟩,⟨Z1126,(R (R Z2220 u105 105) u123 123),(R (R Z3233 u59 59) u64 64),Z1126⟩⟩,⟨⟨(R u7 Z342 7),(R u76 Z1428 76),(R Z2482 u128 128),Z3645⟩,⟨(R u71 Z746 71),(R (R (R Z1629 u28 28) u30 30) u64 64),Z2758,Z3875⟩,⟨Z948,(R u37 Z1915 37),Z2898,(R (R Z4136 u42 42) u106 106)⟩,⟨(R u71 Z1172 71),(R u76 Z2269 76),Z3325,(R u71 Z1172 71)⟩⟩,⟨⟨(R (R (R Z515 u3 3) u9 9) u12 12),(R (R Z1499 u89 89) u125 125),(R (R Z2567 u52 52) u58 58),Z3719⟩,⟨(R u76 Z802 76),Z1724,Z2783,Z3991⟩,⟨Z999,Z2028,(R u122 (R u121 Z2977 121) 122),Z4160⟩,⟨Z1201,Z2343,Z3388,Z1201⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1228,(R Z2404 u39 39),Z3550⟩,⟨(R u76 (R Z598 u74 74) 76),Z1568,Z2680,Z3791⟩,⟨(R u26 Z875 26),Z1825,(R Z2830 u39 39),Z4050⟩,⟨Z1058,Z2185,(R (R (R Z3181 u30 30) u58 58) u64 64),Z1058⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),(R (R Z1365 u28 28) u59 59),(R Z2456 u64 64),Z3610⟩,⟨(R u7 Z719 7),Z1590,(R u37 Z2703 37),Z3854⟩,⟨Z919,(R u37 Z1885 37),Z2869,Z4077⟩,⟨(R u7 Z1137 7),Z2228,(R (R (R Z3258 u123 123) u125 125) u128 128),(R u7 Z1137 7)⟩⟩,⟨⟨(R u71 Z365 71),Z1438,(R Z2486 u128 128),Z3663⟩,⟨Z758,Z1635,Z2765,Z3879⟩,⟨Z961,(R u101 Z1934 101),(R Z2909 u128 128),Z4141⟩,⟨Z1182,(R u37 Z2281 37),Z3333,Z1182⟩⟩,⟨⟨(R u76 Z525 76),Z1541,Z2613,Z3752⟩,⟨(R u1 Z814 1),Z1754,Z2792,Z3996⟩,⟨Z1008,(R Z2034 u39 39),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4167⟩,⟨Z1206,Z2358,Z3430,Z1206⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u12 12),(R u57 (R u26 Z1239 26) 57),Z2412,Z3566⟩,⟨Z641,Z1574,Z2685,Z3821⟩,⟨(R Z887 u2 2),(R Z1842 u52 52),Z2836,Z4058⟩,⟨Z1076,(R Z2194 u59 59),(R u122 Z3202 122),Z1076⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1389 u89 89) u123 123),(R Z2461 u64 64),Z3615⟩,⟨(R u7 Z725 7),Z1595,(R u37 Z2716 37),Z3861⟩,⟨Z926,(R u101 Z1901 101),(R (R Z2884 u52 52) u64 64),Z4110⟩,⟨(R u7 Z1148 7),Z2254,(R (R Z3263 u123 123) u125 125),(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 Z369 71),Z1447,(R u57 Z2497 57),Z3670⟩,⟨(R u14 Z772 14),Z1646,Z2769,Z3883⟩,⟨(R Z969 u67 67),(R u101 Z1939 101),(R u57 Z2924 57),Z4145⟩,⟨Z1191,(R u101 Z2304 101),Z3351,Z1191⟩⟩,⟨⟨(R Z545 u67 67),Z1554,(R (R Z2619 u52 52) u59 59),Z3762⟩,⟨Z833,Z1773,Z2798,Z4002⟩,⟨Z1019,Z2054,(R (R (R (R Z3078 u28 28) u52 52) u58 58) u64 64),Z1019⟩,⟨Z1213,(R (R Z2380 u78 78) u106 106),Z3488,Z1213⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1221,Z2386,Z3508⟩,⟨(R u76 Z590 76),Z1559,(R (R Z2644 u113 113) u123 123),Z3780⟩,⟨Z864,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2808,Z4038⟩,⟨Z1025,(R Z2060 u103 103),(R u57 Z3112 57),Z1025⟩⟩,⟨⟨(R u76 Z184 76),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z2421,Z3575⟩,⟨(R u14 (R u10 Z665 10) 14),Z1582,Z2691,Z3827⟩,⟨Z906,Z1859,Z2847,Z4064⟩,⟨Z1122,(R (R Z2217 u105 105) u123 123),Z3226,Z1122⟩⟩,⟨⟨(R u7 Z339 7),Z1425,Z2472,Z3635⟩,⟨(R u71 Z740 71),Z1606,Z2754,Z3868⟩,⟨(R Z943 u3 3),(R u37 Z1910 37),Z2892,(R (R Z4133 u42 42) u106 106)⟩,⟨(R u71 Z1167 71),Z2266,Z3322,(R u71 Z1167 71)⟩⟩,⟨⟨Z493,(R (R Z1495 u89 89) u125 125),(R (R Z2562 u52 52) u58 58),Z3703⟩,⟨(R u76 Z791 76),(R Z1657 u128 128),Z2776,Z3984⟩,⟨(R (R Z994 u28 28) u52 52),Z2023,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4156⟩,⟨Z1197,Z2332,Z3384,Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1225,Z2394,Z3524⟩,⟨(R u76 (R Z595 u74 74) 76),Z1564,Z2677,Z3786⟩,⟨(R u26 Z869 26),Z1819,Z2817,Z4046⟩,⟨Z1051,Z2174,Z3158,Z1051⟩⟩,⟨⟨(R u14 Z267 14),Z1358,(R Z2432 u103 103),Z3591⟩,⟨(R u7 Z713 7),Z1586,Z2695,Z3833⟩,⟨(R Z915 u90 90),Z1868,(R Z2858 u103 103),Z4073⟩,⟨Z1128,(R Z2221 u123 123),(R (R Z3234 u59 59) u64 64),Z1128⟩⟩,⟨⟨(R u7 Z343 7),Z1429,Z2483,Z3651⟩,⟨(R u71 Z748 71),(R (R (R Z1632 u28 28) u30 30) u64 64),Z2760,Z3876⟩,⟨Z950,Z1931,Z2904,(R (R Z4137 u42 42) u106 106)⟩,⟨(R u71 Z1174 71),(R Z2270 u106 106),Z3327,(R u71 Z1174 71)⟩⟩,⟨⟨(R u76 Z520 76),Z1528,(R Z2590 u113 113),Z3722⟩,⟨(R u76 Z803 76),(R (R (R Z1734 u2 2) u33 33) u42 42),Z2786,Z3992⟩,⟨Z1000,Z2029,(R u122 (R (R Z2998 u90 90) u106 106) 122),Z4162⟩,⟨Z1202,(R u14 Z2344 14),Z3390,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1229,(R Z2408 u39 39),Z3551⟩,⟨(R u14 Z602 14),Z1569,Z2681,Z3792⟩,⟨Z877,Z1829,(R Z2832 u39 39),Z4053⟩,⟨(R Z1070 u69 69),Z2188,(R (R Z3183 u30 30) u58 58),(R Z1070 u69 69)⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z1373,(R Z2458 u64 64),Z3612⟩,⟨(R u7 Z720 7),Z1591,(R u37 Z2706 37),Z3858⟩,⟨Z921,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R Z2880 u52 52) u64 64),(R (R Z4105 u42 42) u106 106)⟩,⟨(R u7 Z1139 7),Z2229,(R (R (R Z3259 u123 123) u125 125) u128 128),(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 Z366 71),(R u76 Z1439 76),(R Z2487 u128 128),Z3665⟩,⟨(R u14 Z761 14),Z1637,Z2766,Z3880⟩,⟨(R Z964 u67 67),(R u101 Z1936 101),(R Z2910 u128 128),Z4142⟩,⟨Z1184,(R u37 Z2284 37),Z3335,Z1184⟩⟩,⟨⟨(R u76 Z526 76),(R (R Z1547 u78 78) u90 90),(R (R Z2615 u52 52) u59 59),Z3753⟩,⟨(R u1 Z817 1),(R (R Z1760 u97 97) u106 106),Z2793,Z3997⟩,⟨Z1009,Z2049,(R (R (R (R Z3075 u28 28) u58 58) u59 59) u64 64),Z1009⟩,⟨Z1209,Z2369,Z3458,Z1209⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u12 12),(R u57 (R u26 Z1242 26) 57),Z2414,Z3568⟩,⟨Z644,Z1577,Z2686,Z3823⟩,⟨Z891,(R Z1843 u52 52),Z2837,Z4059⟩,⟨Z1080,(R Z2195 u59 59),(R u122 Z3203 122),Z1080⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1390 u89 89) u123 123),Z2462,Z3616⟩,⟨Z728,Z1597,(R u101 Z2729 101),Z3862⟩,⟨Z932,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R Z2885 u52 52) u64 64),Z4111⟩,⟨(R u7 Z1149 7),Z2255,Z3317,(R u7 Z1149 7)⟩⟩,⟨⟨(R u71 Z370 71),(R Z1468 u30 30),(R u57 Z2499 57),Z3675⟩,⟨(R u14 Z773 14),Z1653,Z2770,Z3886⟩,⟨Z970,(R u101 Z1940 101),(R u57 Z2925 57),Z4150⟩,⟨Z1193,(R u101 Z2311 101),Z3353,Z1193⟩⟩,⟨⟨(R u76 Z577 76),Z1555,Z2627,Z3763⟩,⟨(R u65 Z840 65),(R (R (R Z1787 u3 3) u33 33) u39 39),Z2799,(R (R Z4008 u42 42) u106 106)⟩,⟨Z1020,Z2055,(R (R Z3103 u123 123) u128 128),Z1020⟩,⟨Z1215,(R (R Z2381 u78 78) u106 106),Z3491,Z1215⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1222,Z2388,Z3509⟩,⟨(R u76 Z592 76),Z1560,(R (R Z2646 u113 113) u123 123),Z3782⟩,⟨Z865,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2811,(R (R Z4041 u42 42) u106 106)⟩,⟨Z1028,(R u57 Z2076 57),(R u57 Z3116 57),Z1028⟩⟩,⟨⟨(R u76 Z185 76),Z1341,Z2424,Z3577⟩,⟨(R (R u14 Z676 14) u30 30),Z1583,Z2692,Z3828⟩,⟨Z909,Z1865,Z2850,(R (R Z4070 u42 42) u106 106)⟩,⟨Z1124,(R Z2218 u105 105),Z3231,Z1124⟩⟩,⟨⟨(R u7 Z340 7),(R u76 Z1426 76),Z2476,Z3641⟩,⟨(R u71 Z742 71),Z1614,Z2755,Z3873⟩,⟨Z945,(R u37 Z1911 37),Z2895,(R (R Z4134 u42 42) u106 106)⟩,⟨(R u71 Z1169 71),(R u76 Z2267 76),Z3323,(R u71 Z1169 71)⟩⟩,⟨⟨Z512,(R (R Z1496 u89 89) u125 125),(R (R Z2563 u52 52) u58 58),Z3716⟩,⟨Z794,(R Z1658 u128 128),Z2780,Z3987⟩,⟨(R (R Z995 u28 28) u52 52),Z2025,(R u122 (R u121 Z2973 121) 122),Z4157⟩,⟨Z1199,(R u14 Z2333 14),Z3385,Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1226,Z2395,Z3530⟩,⟨(R u76 (R Z596 u74 74) 76),Z1565,Z2678,Z3787⟩,⟨Z871,Z1820,Z2824,Z4047⟩,⟨Z1053,Z2175,(R (R Z3179 u58 58) u64 64),Z1053⟩⟩,⟨⟨Z285,(R (R Z1363 u28 28) u59 59),(R Z2434 u103 103),Z3593⟩,⟨(R u7 Z714 7),Z1588,Z2697,Z3835⟩,⟨(R Z916 u90 90),Z1869,Z2859,Z4075⟩,⟨(R u7 Z1132 7),(R (R Z2222 u105 105) u123 123),(R (R Z3236 u59 59) u64 64),(R u7 Z1132 7)⟩⟩,⟨⟨(R u7 Z344 7),(R u76 Z1430 76),(R Z2484 u128 128),Z3653⟩,⟨(R u71 Z749 71),Z1633,Z2762,Z3877⟩,⟨Z952,(R u101 Z1932 101),(R Z2906 u128 128),(R (R Z4138 u42 42) u106 106)⟩,⟨(R u71 Z1175 71),Z2276,Z3328,(R u71 Z1175 71)⟩⟩,⟨⟨(R u76 Z522 76),Z1530,Z2594,Z3724⟩,⟨Z804,(R (R (R Z1737 u2 2) u33 33) u42 42),Z2790,Z3993⟩,⟨Z1002,Z2031,Z3052,Z4163⟩,⟨Z1203,(R u14 Z2345 14),Z3424,Z1203⟩⟩⟩,⟨⟨⟨Z141,Z1231,Z2409,Z3563⟩,⟨(R u14 Z609 14),Z1571,Z2682,Z3816⟩,⟨(R u26 Z879 26),Z1833,Z2833,(R (R Z4056 u42 42) u106 106)⟩,⟨(R Z1072 u69 69),(R Z2191 u59 59),(R (R (R Z3184 u30 30) u58 58) u64 64),(R Z1072 u69 69)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1384,(R Z2459 u64 64),Z3613⟩,⟨(R u7 Z722 7),Z1592,(R u37 Z2712 37),Z3859⟩,⟨Z922,(R u101 Z1891 101),(R (R Z2881 u52 52) u64 64),Z4106⟩,⟨(R u7 Z1145 7),Z2231,(R (R (R Z3260 u123 123) u125 125) u128 128),(R u7 Z1145 7)⟩⟩,⟨⟨(R u71 Z367 71),(R u76 Z1440 76),(R u57 Z2490 57),Z3666⟩,⟨(R u14 Z762 14),Z1638,Z2767,Z3881⟩,⟨(R Z966 u67 67),(R u101 Z1937 101),(R Z2911 u128 128),Z4143⟩,⟨Z1187,(R u37 Z2290 37),Z3339,Z1187⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z1551 u78 78) u90 90),(R (R Z2616 u52 52) u59 59),Z3756⟩,⟨(R u1 Z821 1),(R (R Z1763 u97 97) u106 106),Z2794,Z3998⟩,⟨Z1017,Z2051,(R (R (R (R Z3076 u28 28) u52 52) u58 58) u59 59),Z1017⟩,⟨Z1210,(R (R Z2377 u78 78) u106 106),Z3467,Z1210⟩⟩⟩,⟨⟨⟨Z179,(R u57 (R u26 Z1244 26) 57),Z2415,Z3570⟩,⟨(R (R Z647 u69 69) u78 78),Z1579,Z2687,Z3824⟩,⟨Z894,(R Z1844 u52 52),Z2839,Z4060⟩,⟨(R Z1098 u30 30),Z2201,(R (R Z3208 u125 125) u128 128),(R Z1098 u30 30)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z1391 u89 89) u123 123),Z2463,Z3619⟩,⟨(R u71 Z733 71),Z1598,(R u101 Z2742 101),Z3863⟩,⟨Z935,Z1905,Z2886,Z4112⟩,⟨(R u71 Z1161 71),(R u76 Z2256 76),Z3319,(R u71 Z1161 71)⟩⟩,⟨⟨Z386,(R Z1469 u30 30),(R u57 Z2503 57),Z3689⟩,⟨(R u14 Z774 14),(R Z1654 u128 128),Z2771,Z3980⟩,⟨Z971,Z1957,(R u57 Z2926 57),Z4152⟩,⟨Z1194,(R u101 Z2317 101),Z3357,Z1194⟩⟩,⟨⟨(R u76 Z578 76),Z1556,Z2639,Z3775⟩,⟨(R u65 Z843 65),(R (R (R Z1788 u3 3) u33 33) u39 39),Z2804,Z4009⟩,⟨Z1021,Z2056,(R u57 Z3106 57),Z1021⟩,⟨Z1217,Z2382,Z3500,Z1217⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1223,Z2389,Z3512⟩,⟨(R u76 (R Z593 u74 74) 76),Z1562,Z2674,Z3783⟩,⟨(R u26 Z866 26),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2813,Z4042⟩,⟨Z1032,(R (R (R Z2086 u9 9) u33 33) u42 42),(R u57 Z3117 57),Z1032⟩⟩,⟨⟨(R u76 Z187 76),Z1353,Z2427,Z3579⟩,⟨(R u7 Z707 7),Z1584,Z2693,Z3829⟩,⟨(R Z912 u90 90),Z1866,(R Z2855 u103 103),Z4071⟩,⟨Z1125,(R (R Z2219 u105 105) u123 123),(R (R Z3232 u59 59) u64 64),Z1125⟩⟩,⟨⟨(R u7 Z341 7),Z1427,Z2479,Z3644⟩,⟨(R u71 Z745 71),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2757,Z3874⟩,⟨Z947,(R u37 Z1913 37),Z2897,(R (R Z4135 u42 42) u106 106)⟩,⟨(R u71 Z1171 71),(R u76 Z2268 76),Z3324,(R u71 Z1171 71)⟩⟩,⟨⟨(R (R (R Z514 u3 3) u9 9) u12 12),(R (R Z1498 u89 89) u125 125),(R (R Z2565 u52 52) u58 58),Z3718⟩,⟨(R u76 Z801 76),Z1712,Z2781,(R (R Z3990 u42 42) u106 106)⟩,⟨(R (R Z996 u28 28) u52 52),Z2026,(R u122 (R u121 Z2974 121) 122),Z4159⟩,⟨Z1200,(R u14 Z2339 14),Z3386,Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1227,Z2401,Z3545⟩,⟨(R u76 Z597 76),Z1566,Z2679,Z3789⟩,⟨(R u26 Z873 26),Z1822,(R Z2829 u39 39),Z4048⟩,⟨Z1054,Z2179,(R (R (R Z3180 u30 30) u58 58) u64 64),Z1054⟩⟩,⟨⟨Z289,(R (R Z1364 u28 28) u59 59),Z2435,Z3596⟩,⟨(R u7 Z716 7),Z1589,Z2700,Z3841⟩,⟨Z917,Z1870,Z2863,Z4076⟩,⟨(R u7 Z1135 7),Z2223,Z3257,(R u7 Z1135 7)⟩⟩,⟨⟨(R u71 Z364 71),(R u76 Z1437 76),(R Z2485 u128 128),Z3658⟩,⟨(R u71 Z751 71),Z1634,Z2764,Z3878⟩,⟨Z958,(R u101 Z1933 101),(R Z2907 u128 128),(R (R Z4139 u42 42) u106 106)⟩,⟨Z1177,(R u37 Z2278 37),Z3331,Z1177⟩⟩,⟨⟨(R u76 Z523 76),Z1535,Z2606,Z3739⟩,⟨(R Z808 u78 78),Z1751,Z2791,Z3995⟩,⟨Z1004,(R Z2033 u39 39),(R (R (R (R Z3073 u52 52) u58 58) u59 59) u64 64),Z4165⟩,⟨Z1205,(R u14 Z2349 14),Z3427,Z1205⟩⟩⟩,⟨⟨⟨Z160,Z1232,Z2411,Z3564⟩,⟨Z637,Z1572,Z2683,Z3820⟩,⟨(R u26 Z882 26),(R Z1839 u52 52),Z2834,Z4057⟩,⟨(R Z1075 u69 69),(R Z2193 u59 59),(R u122 Z3201 122),(R Z1075 u69 69)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R Z1388 u89 89),(R Z2460 u64 64),Z3614⟩,⟨(R u7 Z723 7),Z1594,(R u37 Z2714 37),Z3860⟩,⟨Z924,(R u101 Z1892 101),(R Z2882 u52 52),Z4109⟩,⟨(R u7 Z1146 7),Z2240,(R (R Z3262 u123 123) u128 128),(R u7 Z1146 7)⟩⟩,⟨⟨(R u71 Z368 71),(R Z1442 u90 90),(R u57 Z2493 57),Z3668⟩,⟨Z768,Z1643,Z2768,Z3882⟩,⟨(R Z967 u67 67),(R u101 Z1938 101),(R u57 Z2923 57),Z4144⟩,⟨Z1189,Z2299,Z3341,Z1189⟩⟩,⟨⟨Z535,Z1553,(R (R Z2618 u52 52) u59 59),Z3759⟩,⟨(R u1 Z825 1),Z1765,Z2795,Z4001⟩,⟨Z1018,Z2053,(R (R (R (R Z3077 u28 28) u52 52) u59 59) u64 64),Z1018⟩,⟨Z1212,(R (R Z2378 u78 78) u106 106),Z3483,Z1212⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),(R u57 Z1248 57),Z2418,Z3572⟩,⟨(R u14 (R u10 Z653 10) 14),Z1580,Z2689,Z3825⟩,⟨Z902,Z1846,Z2841,Z4061⟩,⟨(R Z1102 u30 30),Z2205,Z3211,(R Z1102 u30 30)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R Z1392 u123 123),Z2465,Z3620⟩,⟨(R u71 Z736 71),Z1600,(R (R Z2748 u113 113) u125 125),Z3864⟩,⟨(R Z938 u3 3),(R u37 Z1907 37),Z2888,Z4113⟩,⟨(R u71 Z1163 71),(R u76 Z2258 76),Z3320,(R u71 Z1163 71)⟩⟩,⟨⟨(R u65 Z424 65),(R Z1470 u30 30),Z2541,Z3696⟩,⟨Z778,(R Z1655 u128 128),Z2772,Z3982⟩,⟨Z982,Z2011,(R u57 Z2927 57),Z4154⟩,⟨Z1195,(R (R Z2325 u105 105) u125 125),Z3359,Z1195⟩⟩,⟨⟨(R u76 Z579 76),Z1557,(R (R Z2641 u113 113) u123 123),Z3776⟩,⟨(R u65 Z849 65),(R (R (R Z1791 u3 3) u33 33) u39 39),Z2806,Z4011⟩,⟨Z1022,Z2057,(R u57 Z3110 57),Z1022⟩,⟨Z1219,Z2383,Z3501,Z1219⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2456845 ok2456845)
