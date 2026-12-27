import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s2471839 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 139650862661696) (lf 155653) (lf 155653)) (lf 11476983971) (lf 1679555) (lf 7449976913)) (node (lf 647185) (lf 1053944579064422562) (lf 51682885550102) (lf 69826371108926)) (node (lf 99516071190661) (lf 12550824099) (lf 6510329888) (lf 3244337)) (node (lf 10805813389) (lf 1581121) (lf 15638257865) (lf 123155503644696))) (node (node (node (lf 2483101701) (lf 139651399532616) (lf 2483101701) (lf 2483101701)) (lf 12148056227) (lf 13758931085) (lf 2023651)) (node (lf 2214731785) (lf 1433647) (lf 123709622395033) (lf 141304291655872)) (node (lf 10256777031044749778962) (lf 4161159206) (lf 15772459235) (lf 3162443)) (node (lf 10671579287) (lf 1630403) (lf 15772442795) (lf 126454307012636))) (node (node (node (lf 7231862348606289805445) (lf 138552827412566) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3154436131) (lf 6510223433) (lf 8389615723)) (node (lf 1543675923) (lf 16040452267) (lf 1794205) (lf 3178765)) (node (lf 88520954929289) (lf 1126004372998078618) (lf 1044961022799544484) (lf 3309935)) (node (lf 35736342732817) (lf 15369543813) (lf 68726792429613) (lf 102266661453876))) (node (node (lf 13490069641) (lf 127555161342088) (lf 14430134419) (lf 16846250171)) (node (lf 29139004465171) (lf 12953460909) (lf 69825498701911) (lf 3244315)) (node (lf 102815008792731) (lf 8523341883) (lf 9076843046387410583718) (lf 14362402902)) (node (lf 106113677893785) (lf 468418346611163144) (lf 1135037413527748780) (lf 13893058618)))) (node (node (node (node (lf 1204357) (lf 14362894422) (lf 1204357) (lf 1204357)) (lf 8338730055520019054755) (lf 1925327) (lf 60480388137040)) (node (lf 1187975) (lf 59926403964965) (lf 9076798002144061571222) (lf 9445881521099734106334)) (node (lf 10537312389) (lf 3557179428) (lf 15101321377) (lf 3277119)) (node (lf 4228128799) (lf 35738289045536) (lf 7449976939) (lf 139648178307096))) (node (node (node (lf 4630683653) (lf 15034081376) (lf 4630683653) (lf 4630683653)) (lf 125906229436579) (lf 1695823) (lf 2056403)) (node (lf 5436088337) (lf 7449485359) (lf 6376087579) (lf 3195139)) (node (lf 711652314142883974) (lf 34088216215574) (lf 15772442787) (lf 3293515)) (node (lf 14966579351) (lf 55530505183301) (lf 8389501035) (lf 102266124582956))) (node (node (node (lf 1630343) (lf 138553498501216) (lf 1630343) (lf 1630343)) (lf 11745419427) (lf 123709085524113) (lf 8523833435)) (node (lf 3025491222364862709779) (lf 1450033) (lf 1843357) (lf 3244303)) (node (lf 7969714099905612644488) (lf 1564735) (lf 57731273252903) (lf 3219847)) (node (lf 53328528744465) (lf 1468220762757857351) (lf 139104127639781) (lf 12080242740))) (node (node (lf 24740957921293) (lf 32438613270563) (lf 14161584277) (lf 8389607532)) (node (lf 29139004465157) (lf 1466419) (lf 105785658228184424664121374) (lf 3195173)) (node (lf 120409073901723) (lf 8523341855) (lf 7047274597) (lf 16912539772)) (node (lf 106113677861009) (lf 128107132035269) (lf 8523735143) (lf 126456320278586)))) (node (node (node (node (lf 1335431) (lf 16913031292) (lf 1335431) (lf 1335431)) (lf 55528894275619) (lf 1053962173398220994) (lf 1007715)) (node (lf 1302663) (lf 130303739125925) (lf 15101272279) (lf 9445881518900173848766)) (node (lf 1237015) (lf 99517816152213) (lf 9445746397715736690848) (lf 3178821)) (node (lf 4228112407) (lf 141300197630113) (lf 7449960491) (lf 105563585773596))) (node (node (node (lf 11074084997) (lf 15436734566) (lf 11074084997) (lf 11074084997)) (lf 12148056197) (lf 909391) (lf 1728691)) (node (lf 10805715085) (lf 7449468967) (lf 1794203) (lf 3285391)) (node (lf 18143619768341) (lf 549473243359494170) (lf 486445941139456068) (lf 3342675)) (node (lf 18144022470681) (lf 1459221259950268420) (lf 68726792478765) (lf 11543371820))) (node (node (node (lf 1188963496839159812) (lf 139653278580836) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 15637815463) (lf 1728595) (lf 114248139091603012690067514)) (node (lf 14161191059) (lf 35737416605713) (lf 1679517) (lf 3195157)) (node (lf 972865490711117960) (lf 69823350956091) (lf 495453140528414790) (lf 11543830572)) (node (lf 87046200935750735069642768) (lf 7896134315035445444742) (lf 139104127590573) (lf 125356405981236))) (node (node (lf 112711552868493) (lf 129204361732267) (lf 1613973) (lf 16980599021)) (node (lf 99516071190675) (lf 3557187603) (lf 140202833862815) (lf 3211559)) (node (lf 981886983952621714) (lf 140200686117051) (lf 7047274569) (lf 98966247473176)) (node (lf 8264866511433774596240) (lf 8560226109437932765320) (lf 69826438291503) (lf 109964048269376)))) (node (node (node (node (lf 873787397950718084) (lf 117661166649416) (lf 873787397950718084) (lf 873787397950718084)) (lf 55528894275589) (lf 7315497029) (lf 811059)) (node (lf 1695919) (lf 1062946280693907620) (lf 119311441666201) (lf 141304358772929)) (node (lf 47830836387863) (lf 99517749035156) (lf 6778806307) (lf 3211591)) (node (lf 10805829787) (lf 1153027620231053472) (lf 16846266603) (lf 13892812828))) (node (node (node (lf 13221601413) (lf 17047347326) (lf 13221601413) (lf 13221601413)) (lf 125906229502117) (lf 1958095) (lf 16577781975)) (node (lf 11879587985) (lf 12819243183) (lf 16846119067) (lf 3178761)) (node (lf 17593863946260) (lf 105015911211163) (lf 130307497681093) (lf 3342687)) (node (lf 53328528793625) (lf 13490495621) (lf 8389501005) (lf 125355869110316))) (node (node (lf 110511187370117) (lf 96768164659336) (lf 1761491) (lf 16980598971)) (node (lf 7748434236364146507923) (lf 11215908654132681342992) (lf 1826911) (lf 3211543)) (node (lf 50031738724379) (lf 69823350956079) (lf 128108608413863) (lf 1597575)) (node (lf 106113677910169) (lf 44535120453701) (lf 1135037413930598572) (lf 105565599039546))) (node (node (lf 918828891648401540) (lf 129205167055019) (lf 52232641372183) (lf 69826438225983)) (node (lf 12147925139) (lf 3959840803) (lf 8265145767599913156766) (lf 3195179)) (node (lf 17594132414484) (lf 140200551866527) (lf 7047258185) (lf 109961363914776)) (node (lf 2885984291) (lf 745551) (lf 140203773452463) (lf 123158187999296))))) (node (node (node (node (node (lf 286739) (lf 13423370312) (lf 286739) (lf 286739)) (lf 12013854883) (lf 1794253) (lf 7449976881)) (node (lf 647199) (lf 1417261) (lf 122610110881943) (lf 141304358953151)) (node (lf 10268876933) (lf 12550824083) (lf 53332622835744) (lf 3326257)) (node (lf 720662262378037388) (lf 35738356162593) (lf 15638241481) (lf 125354526933016))) (node (node (node (lf 4630585349) (lf 14362001487) (lf 4630585349) (lf 4630585349)) (lf 15369281699) (lf 1941709) (lf 2023635)) (node (lf 3288473609) (lf 3288719403) (lf 1008925627905540248) (lf 141304157438144)) (node (lf 87421443301523) (lf 4161159190) (lf 15369789603) (lf 3195211)) (node (lf 12819095707) (lf 1728707) (lf 9224444023324234498218) (lf 138548935098396))) (node (node (node (lf 1122439) (lf 139652339056726) (lf 1122439) (lf 1122439)) (lf 6912532515) (lf 53331750363153) (lf 8389615707)) (node (lf 1812111379) (lf 12819226791) (lf 16980336797) (lf 3195149)) (node (lf 119307817394327) (lf 1126004372998013082) (lf 1062975421309026468) (lf 3342703)) (node (lf 53328528777233) (lf 8412634141899923931268) (lf 59930162339885) (lf 105565196386356))) (node (node (lf 13490135177) (lf 127555161325704) (lf 14698569875) (lf 16846119099)) (node (lf 15944596496389) (lf 11879686289) (lf 53332690001951) (lf 3277083)) (node (lf 102814874558611) (lf 69823216705583) (lf 9076870068535266164902) (lf 15033491552)) (node (lf 123705863938201) (lf 468418346611146760) (lf 1957999) (lf 117660227125306)))) (node (node (node (node (lf 1335429) (lf 15033983072) (lf 1335429) (lf 1335429)) (lf 1351717) (lf 1794243) (lf 60480388137008)) (node (lf 1302673) (lf 26941055082509) (lf 9076770979996205891734) (lf 9445881521099734106302)) (node (lf 12147990677) (lf 3557179412) (lf 141302345490593) (lf 3309887)) (node (lf 6375612447) (lf 4362469408) (lf 8255283307) (lf 94568469331996))) (node (node (node (lf 4630814725) (lf 15301640271) (lf 4630814725) (lf 4630814725)) (lf 12148121765) (lf 663631) (lf 2056371)) (node (lf 5436219409) (lf 3154468903) (lf 1827035) (lf 3227907)) (node (lf 963853893275631750) (lf 1531963) (lf 1876069) (lf 3342667)) (node (lf 14966841503) (lf 55530236715013) (lf 7315742765) (lf 105564659515436))) (node (node (node (lf 1122313) (lf 139653010145376) (lf 1122313) (lf 1122313)) (lf 15503515811) (lf 1008921229322191048) (lf 8523833403)) (node (lf 10134659219) (lf 35737416622125) (lf 16980385997) (lf 3260687)) (node (lf 972865490711134356) (lf 4362592315) (lf 61029808365639) (lf 3309947)) (node (lf 53330676293657) (lf 1468229558850879559) (lf 130307900350637) (lf 13893009460))) (node (node (lf 42334217805837) (lf 58827831877675) (lf 1777861) (lf 1024122)) (node (lf 10182728842672787832836) (lf 434227) (lf 105785658223678075989245982) (lf 3227941)) (node (lf 120409073868947) (lf 96114251527134608856825886) (lf 7047274597) (lf 17046757502)) (node (lf 123705863905425) (lf 128107668906121) (lf 7449927727) (lf 138550948364346)))) (node (node (node (node (lf 1335443) (lf 17047249022) (lf 1335443) (lf 1335443)) (lf 29140078338053) (lf 5436448837) (lf 1007699)) (node (lf 1433735) (lf 130303739125901) (lf 14564384969) (lf 9408965512754617893054)) (node (lf 1677910035) (lf 12148162724) (lf 1859683) (lf 3195205)) (node (lf 6375596055) (lf 106115624206496) (lf 4501501009324950700074) (lf 13087506460))) (node (node (node (lf 13221568645) (lf 16912449615) (lf 13221568645) (lf 13221568645)) (lf 15369412773) (lf 1712335) (lf 1126035161941164210)) (node (lf 11879456909) (lf 7449600047) (lf 14967070931) (lf 3293443)) (node (lf 13745439023113) (lf 549473243359428634) (lf 486445941139456036) (lf 3211615)) (node (lf 35736342749213) (lf 13758963909) (lf 8389501029) (lf 13892943916))) (node (node (node (lf 1188989885118226436) (lf 138553901154406) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 11879620745) (lf 6107619411) (lf 17114833147)) (node (lf 10403111059) (lf 4362477613) (lf 2072733) (lf 3227925)) (node (lf 1269787) (lf 4362592303) (lf 495453140528414758) (lf 12080701492)) (node (lf 87046201075363972919820304) (lf 8486430125394151096454) (lf 130307497500845) (lf 126455917625396))) (node (node (lf 95118293049477) (lf 102815948431523) (lf 118761350267028) (lf 17249050861)) (node (lf 10268876947) (lf 483379) (lf 140202699612375) (lf 3227943)) (node (lf 1286173) (lf 140200686117039) (lf 7047274569) (lf 102264782405656)) (node (lf 8265006124671624773776) (lf 8560262138234951729288) (lf 110621361574202983892762670) (lf 12885549120)))) (node (node (node (node (lf 1089541) (lf 125357748158536) (lf 1089541) (lf 1089541)) (lf 10773132750418740527108) (lf 486432745389064204) (lf 679987)) (node (lf 927837191354318982) (lf 1062946280693907596) (lf 15101272265) (lf 141304224555201)) (node (lf 5838675991) (lf 12148048020) (lf 7181492323) (lf 3227975)) (node (lf 10805829783) (lf 1153027620231053472) (lf 15906726059) (lf 117658213859356))) (node (node (node (lf 11074183301) (lf 123159664394326) (lf 11074183301) (lf 11074183301)) (lf 125905692565637) (lf 1712209) (lf 139654554501334)) (node (lf 14027202705) (lf 16040468655) (lf 1843419) (lf 3211529)) (node (lf 13745371906056) (lf 102816351084699) (lf 130307766132933) (lf 3244397)) (node (lf 53330676293663) (lf 125907571875973) (lf 8389500973) (lf 126455380754476))) (node (node (lf 13490004101) (lf 127555161342116) (lf 1794259) (lf 17114816747)) (node (lf 1220629) (lf 11879702701) (lf 53332690034775) (lf 3227927)) (node (lf 10404368998033204142098) (lf 69823350956063) (lf 9076870068535266394310) (lf 13422878792)) (node (lf 123705863954585) (lf 468418346611163204) (lf 1067481769849749676) (lf 13087752250))) (node (node (lf 918828892453707908) (lf 129205167022243) (lf 51682885648454) (lf 69827176546398)) (node (lf 86321931657349) (lf 12550840499) (lf 9371954918371161129118) (lf 3244331)) (node (lf 17594132414476) (lf 864796144299262110) (lf 860233) (lf 10201194520)) (node (lf 6644080675) (lf 876623) (lf 1076488969238724782) (lf 125357211287616))))) (node (node (node (node (node (lf 141839281831940) (lf 1597519) (lf 141839281831940) (lf 141839281831940)) (lf 15235080355) (lf 1925325) (lf 7449747505)) (node (lf 647215) (lf 26941055131685) (lf 9076798002144061571270) (lf 141304358756543)) (node (lf 12147957909) (lf 837768498751226002) (lf 6510215200) (lf 3211583)) (node (lf 1302559) (lf 4362584112) (lf 128108541542600) (lf 126454038577176))) (node (node (node (lf 1409392645) (lf 14362992726) (lf 1409392645) (lf 1409392645)) (lf 99517413499043) (lf 1679501) (lf 2023603)) (node (lf 5435957257) (lf 3288719399) (lf 6376087635) (lf 3162371)) (node (lf 118207768879251) (lf 3355754518) (lf 15772475619) (lf 3244363)) (node (lf 14966579355) (lf 1859779) (lf 1941613) (lf 139648446742556))) (node (node (node (lf 1237127) (lf 125359358771296) (lf 1237127) (lf 1237127)) (lf 6912598055) (lf 5436416017) (lf 8389615675)) (node (lf 1812127763) (lf 16040452263) (lf 1843405) (lf 3162383)) (node (lf 119307817394313) (lf 1126002723126591642) (lf 1062977070777794724) (lf 3252619)) (node (lf 53330676293661) (lf 1630279) (lf 68726792233005) (lf 13087703092))) (node (node (lf 7379382255801213173892) (lf 1400875) (lf 1777875) (lf 2072701)) (node (lf 29139004497941) (lf 106114751766673) (lf 69825498701855) (lf 3178785)) (node (lf 120409073885339) (lf 69823216705567) (lf 9076870067985174806694) (lf 15301927012)) (node (lf 106113677893777) (lf 110514274869385) (lf 7449960551) (lf 123157785346106)))) (node (node (node (node (lf 1597573) (lf 15302418532) (lf 1597573) (lf 1597573)) (lf 29140078338083) (lf 1925315) (lf 60480119504944)) (node (lf 1433745) (lf 59926672416805) (lf 9076798002144061472918) (lf 9445881521099733975230)) (node (lf 12147925125) (lf 29140413874196) (lf 17248821465) (lf 3326271)) (node (lf 2080595991) (lf 141300197744817) (lf 7449960547) (lf 98966515908636))) (node (node (node (lf 9463472261) (lf 15302516836) (lf 9463472261) (lf 9463472261)) (lf 11611185285) (lf 647239) (lf 1859795)) (node (lf 2951695242168969035784) (lf 7449468971) (lf 1794259) (lf 3252619)) (node (lf 963857191810515078) (lf 279255615845777434) (lf 59930162520101) (lf 3227987)) (node (lf 8191210140627843104918) (lf 1459208065542299652) (lf 68726792478821) (lf 13087637548))) (node (node (node (lf 40133852209157) (lf 126459138850916) (lf 40133852209157) (lf 40133852209157)) (lf 15503581351) (lf 941365585509941392) (lf 8255266875)) (node (lf 10403094675) (lf 3288719405) (lf 16980385949) (lf 3326223)) (node (lf 972861642219094152) (lf 35738356244527) (lf 56631493189671) (lf 10201653272)) (node (lf 53330676293649) (lf 1468229559387799623) (lf 139104127639725) (lf 117659824472116))) (node (node (lf 9887797121270329483268) (lf 10994736874783114616866) (lf 1777813) (lf 8389607532)) (node (lf 10182836931262867980292) (lf 3959857203) (lf 123710025195735) (lf 3309861)) (node (lf 981871590655615122) (lf 106115691405487) (lf 57731273498697) (lf 85772107743256)) (node (lf 123708011454617) (lf 8560262142083443769540) (lf 8523735087) (lf 139650460008506)))) (node (node (node (node (lf 1597587) (lf 13422420040) (lf 1597587) (lf 1597587)) (lf 55528894341157) (lf 7315529805) (lf 1007667)) (node (lf 1433759) (lf 130303739076749) (lf 14564384921) (lf 141304359002337)) (node (lf 47830433718291) (lf 12148162708) (lf 6913040483) (lf 3227973)) (node (lf 6375858207) (lf 140750441922736) (lf 16040960235) (lf 109961632350236))) (node (node (node (lf 10000375941) (lf 16913129596) (lf 10000375941) (lf 10000375941)) (lf 15369281669) (lf 1695943) (lf 17114783975)) (node (lf 10805715081) (lf 11879702699) (lf 16846151899) (lf 3326211)) (node (lf 18143619768329) (lf 549471593488007194) (lf 468429893160960036) (lf 3277151)) (node (lf 53328528793629) (lf 125907840344261) (lf 7315693645) (lf 117659287601196))) (node (node (node (lf 1188989885655097348) (lf 139653412798566) (lf 1188989885655097348) (lf 1188989885655097348)) (lf 15637717129) (lf 5839151123) (lf 16980599019)) (node (lf 12013723795) (lf 3288702993) (lf 16980222109) (lf 3277077)) (node (lf 32437673631771) (lf 4362592287) (lf 468430992672604198) (lf 12483354682)) (node (lf 88521357631641) (lf 8486466157489704943750) (lf 139104127393965) (lf 138550545711156))) (node (node (lf 112711552966797) (lf 129205167038635) (lf 1761367) (lf 140754468946156)) (node (lf 99516339626131) (lf 417827) (lf 140202699612319) (lf 3309863)) (node (lf 18143888236565) (lf 140200686117023) (lf 860261) (lf 105563317338136)) (node (lf 1335331) (lf 8560262142083443753096) (lf 140203773485287) (lf 13893107776)))) (node (node (node (node (lf 872488965) (lf 126457259802696) (lf 872488965) (lf 872488965)) (lf 10773348923200854310916) (lf 1712333) (lf 67076786634802)) (node (lf 1187857) (lf 1062944631225090188) (lf 15101272217) (lf 141304291885280)) (node (lf 5838659603) (lf 4228276247) (lf 6913024035) (lf 3293511)) (node (lf 12819112095) (lf 140750441808032) (lf 16040943843) (lf 123155772080156))) (node (node (node (lf 13221666949) (lf 125358687682646) (lf 13221666949) (lf 13221666949)) (lf 125906229436549) (lf 53331750395977) (lf 2056315)) (node (lf 7674638256168252833928) (lf 11745452199) (lf 16980386011) (lf 3227913)) (node (lf 17593863946248) (lf 855786745484361882) (lf 1062977070778040516) (lf 3244399)) (node (lf 35736342732825) (lf 15369609413) (lf 7315497005) (lf 138550008840236))) (node (node (lf 10268844169) (lf 1044931881714614408) (lf 1728659) (lf 17114816731)) (node (lf 15944596496403) (lf 106114751783085) (lf 69825498701915) (lf 3277079)) (node (lf 10404369013426501156891) (lf 4228341807) (lf 9076870068535266394278) (lf 1105999)) (node (lf 123708011454623) (lf 360328107062231048) (lf 1135037413930401964) (lf 109963645616186))) (node (node (lf 253969) (lf 837765199746654370) (lf 51682885648406) (lf 69827176546366)) (node (lf 99516339658901) (lf 12148170915) (lf 1843297) (lf 3309867)) (node (lf 88521223397517) (lf 1144019871287591070) (lf 128108608659657) (lf 13892780056)) (node (lf 2886000675) (lf 1486246157188972620) (lf 1144045712696787118) (lf 126456722931776))))) (node (node (node (node (node (lf 1106053) (lf 1695939) (lf 1106053) (lf 1106053)) (lf 15235113123) (lf 1794255) (lf 7315529777)) (node (lf 1216014783430770704) (lf 59926672416811) (lf 8191327264458147414166) (lf 140204310388959)) (node (lf 99516339626117) (lf 1482805) (lf 15101321425) (lf 3244351)) (node (lf 2214846487) (lf 4362584096) (lf 1925227) (lf 138548666662936))) (node (node (node (lf 2483200005) (lf 15033172047) (lf 2483200005) (lf 2483200005)) (lf 125905692565667) (lf 15906480269) (lf 2056419)) (node (lf 3288604689) (lf 4228259887) (lf 8255168603) (lf 3187075)) (node (lf 118208171548823) (lf 4161060886) (lf 15504007331) (lf 3260747)) (node (lf 12819095703) (lf 1613893) (lf 7315742821) (lf 98967589650476))) (node (node (node (lf 1368199) (lf 126458870415456) (lf 1368199) (lf 1368199)) (lf 1324114368627269666) (lf 6510223377) (lf 8523833451)) (node (lf 5570224147) (lf 16040583343) (lf 2072801) (lf 3211535)) (node (lf 720660063086346376) (lf 9224227823600260169882) (lf 1892455) (lf 3187075)) (node (lf 35736342700049) (lf 56630687899719) (lf 110016824868412175078228012) (lf 109963242962996))) (node (node (lf 1155085) (lf 32438747504683) (lf 1728709) (lf 8389607532)) (node (lf 29138736029701) (lf 12953460881) (lf 69825364451415) (lf 3178789)) (node (lf 102815008776339) (lf 8523341871) (lf 1908841) (lf 15436144742)) (node (lf 123708011454621) (lf 128107668906183) (lf 8523735147) (lf 125356808634426)))) (node (node (node (node (lf 1204359) (lf 15436636262) (lf 1204359) (lf 1204359)) (lf 55528357404707) (lf 1925339) (lf 59380607877168)) (node (lf 1695889) (lf 97318390292645) (lf 9076798001593970114710) (lf 9445881521099197104318)) (node (lf 6641530511650192507012) (lf 3557064724) (lf 17248821409) (lf 3350935)) (node (lf 6375596059) (lf 141300197744801) (lf 8255299691) (lf 102265050841116))) (node (node (node (lf 10000343173) (lf 15435874383) (lf 10000343173) (lf 10000343173)) (lf 15369347237) (lf 778319) (lf 1859763)) (node (lf 9731940489) (lf 4228243495) (lf 2056411) (lf 3260675)) (node (lf 1253401) (lf 549473243359494186) (lf 59930162274341) (lf 3277139)) (node (lf 1318945) (lf 1459221259681832964) (lf 59930565189677) (lf 109962706092076))) (node (node (node (lf 40133852274697) (lf 138553766936676) (lf 40133852274697) (lf 40133852274697)) (lf 1035923583015338118) (lf 1008921229322190992) (lf 8255135803)) (node (lf 12013707411) (lf 4362477615) (lf 2072781) (lf 3178773)) (node (lf 972865490711134344) (lf 35738356244511) (lf 61029808136231) (lf 10470088732)) (node (lf 87045020344130017658339344) (lf 127008023060679) (lf 139104127590605) (lf 123157382692916))) (node (node (lf 95118293082253) (lf 102816082665643) (lf 14564237461) (lf 1024108)) (node (lf 86321931657363) (lf 3557187619) (lf 140202833862871) (lf 3326245)) (node (lf 981886983818403986) (lf 106115691405471) (lf 860263) (lf 94568200896536)) (node (lf 123708011454609) (lf 7969930299079227113608) (lf 61030076833839) (lf 13087801408)))) (node (node (node (node (lf 1597603) (lf 13893173320) (lf 1597603) (lf 1597603)) (lf 55528357404677) (lf 5436448781) (lf 811091)) (node (lf 1695903) (lf 792728653582860428) (lf 123709622509721) (lf 141304359002305)) (node (lf 2080579607) (lf 99517749035156) (lf 7181475939) (lf 3342661)) (node (lf 3468267126628559306774) (lf 140750441922720) (lf 15906726115) (lf 10469629980))) (node (node (node (lf 11074117765) (lf 17046683727) (lf 11074117765) (lf 11074117765)) (lf 99517413499013) (lf 1827023) (lf 17114783959)) (node (lf 11879456905) (lf 11879702695) (lf 14967070875) (lf 3350935)) (node (lf 18143619751945) (lf 4501284809600976371738) (lf 486445941139210276) (lf 3318163)) (node (lf 35736342749209) (lf 15369576645) (lf 7315693613) (lf 123156845821996))) (node (node (node (lf 10268778629) (lf 139654889193596) (lf 10268778629) (lf 10268778629)) (lf 15637815433) (lf 1522266157846519826) (lf 16980599003)) (node (lf 12013756563) (lf 4362477585) (lf 1135030266031079580) (lf 3326229)) (node (lf 32437539397651) (lf 8523358271) (lf 495453140528185382) (lf 12886007872)) (node (lf 106113677910173) (lf 1646665) (lf 1135037413930598604) (lf 139650057355316))) (node (node (lf 918820095555379332) (lf 102816082649251) (lf 47834326425623) (lf 2089087)) (node (lf 10537312403) (lf 417811) (lf 140202699579551) (lf 3326247)) (node (lf 144131132739452940) (lf 140200551866543) (lf 7047258185) (lf 13087473688)) (node (lf 2617548835) (lf 647245) (lf 140203773485231) (lf 117660629778496)))) (node (node (node (node (lf 1409359877) (lf 138551887888456) (lf 1409359877) (lf 1409359877)) (lf 11611185315) (lf 1679557) (lf 2056439)) (node (lf 1140957193) (lf 1062946280693858444) (lf 14564270233) (lf 141304291885248)) (node (lf 5838725143) (lf 4228177943) (lf 15504023779) (lf 3342663)) (node (lf 14966595743) (lf 1614019) (lf 16040943787) (lf 125354795368476))) (node (node (node (lf 13221798021) (lf 126458199326806) (lf 13221798021) (lf 13221798021)) (lf 1368103) (lf 6510223437) (lf 8523849851)) (node (lf 1204243) (lf 12819226795) (lf 2072795) (lf 3326217)) (node (lf 17593863929864) (lf 1126004372998078634) (lf 1062977070778040484) (lf 3285391)) (node (lf 53328528777241) (lf 13758931077) (lf 68726792429645) (lf 139649520484396))) (node (node (lf 110511187435657) (lf 127554490237064) (lf 14698602707) (lf 17114816699)) (node (lf 29138736029715) (lf 12953460911) (lf 53332690034719) (lf 3195163)) (node (lf 10404369013426501148690) (lf 4228341791) (lf 8781695141208057757862) (lf 1695879)) (node (lf 88521223381137) (lf 468414498119122952) (lf 9298226494919463764140) (lf 12482895930))) (node (node (lf 385041) (lf 1053937981860438178) (lf 47834259308566) (lf 69827176415294)) (node (lf 10537345173) (lf 12148170899) (lf 6510329936) (lf 3178801)) (node (lf 10537361557) (lf 1144019321196232862) (lf 15638257893) (lf 117657945423896)) (node (lf 11476967587) (lf 1695949) (lf 1144045712428351662) (lf 138551351017536))))))
set_option maxRecDepth 524288 in
private def p2471839 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1aa635480048d3b0dc434e4a258bd219f2511c18b09fd288626c8692943f08fc50ec2eb0641286e27e869c91cb02e4472491785c6245a50cc6190a651a96002821d0d4a1d1c3734a178a6618641864a1584e60cfa509c661067d1b860ad86ab800a1aac3704a1191f61ea20b7c0cd02dd12be25784ab0d19283e211842505351d563f08754941b198413a833e941703ec02b8146940f23ec3ec42058cc216542cd8a070d15080e10282030c65282602e8146940f189419f4a0582da0d02501c3710d1d280626c84fe8dcb1b9404349ff8c6e1a4a4fec625091d073e04381cf0dcb1b143a386e493f7082c43c49598bea1a2a492c6990cbe256449249f9886e10cc288448d91f61e3a243c4870c461232374c21d0de21d2437449f78222052a4abc36b12ae021a365c73f0d9527d618f847e8687169414f433d868618ac19e49f380de060a4e4c34913921dac47387ec93e30dc41cc49ef824a12224f6c5a50cdd27ae117890693d315bc2bd881c93cf069c04d44ad895a12ac24249e580c605424f1c6290d11238e17388e293c3036c43b469180ba02f2347c6910c3e1a3a4efc5210a7d2776128839293b7110430749d98b7619ba4ebc63f0cd51d563aa809a93ab24b418549d38222136424449d18b3e09fa4e7c21f04e60a5a4e6c2730411272e22984db08f5272631f867e938f1d1c35280048e2b1d1438a49c5854a182a130c06304c11af63a286bc938718d42938632938315c41e383da937f0b841ca49bd884a01da395c72b07f926ee17d8318936f0bcc4db49b985d60c924dbc34b133d26d6072830a9367110c1f049b18c5a15924d7c38706961fb24d6c3170c6211ca4d5c5b30cdd26a603183f2934f045c089887c934b11041f149a3874e16942a149a189b2123a4cfc11b064526761e3855493370b9416e809a933311e41f046ff85b21bfc0434997837e1412363c6c7010d2656169898490eb194c41c8655102621d24c9c3c7132314542a8498f820a0c524c6c10b0629262e072888882e306940b84989824a03624c3c1bd12dd26160e2838a93070d2c1c249818ad625d24bfc62b12fb08cc189497b84720c624bcc4410a091c9639283fc92ef06f41c349758a2a16dc299497386960e1a4b8c21510f525be169838a92db036c1854727877a150a358c3fd0d621c9a140c2bd04020a024b5c3bb0a8125a613a829c9293147c2bf894892cf16ec43749658afe096a4b1c53312c31844334495f819a2576258816c92b707a4173839a92b3197c3128635067e0d0413a81a50bf61a3a4abc6cb0e7e1c224aac5b30cd1254e0cf80b90135254600280eb0d4a1d1c367494f8a3e0edc2be8540929b08d41e0854089db13b422f848492970d5c1c24949844614fa4a3c5210a792516081847280b301641dc83f28e4302e415d809a8d4f1a9c39083fc928717a4270868092831454299411d86460c8408e8245048621f249fc4470c1d24f61ea858107a124ee31f8668927316242c68530926f069425b84fa926b0f7c05283da9267192c19749318c2a19fa48fc2e1123d24be1b0832291eb07b447a492d8c2a19aa495c3b70a7924a62f4860891671a5c4594927879e123a391c72307f92496278868c92470ddc1bc809a924313bc31b868c923f087c12c491d84e60d1248dc1e30291239e1b688e69233138433f491183320d041a2819d1221245e16d809a922b03d418a48b58f3a1e8c3d2878b0d2a22d2489c37306ea026a488c2bf0135243e28f853c921b089418c490b8ba214fa484c2250625241e28f8540920b028c1c5490381e20c5a480c3cf0c72122a47fc63f0b8219a247ec45d08e523ee322866a91f3188429f48b58ca622d247bc61f068123d634d839c91e70edc2a048f18ff623be28a856b0a6923b600c839f07420fca475c2eb061923a614b8299084e01da473c36f0135239615c819d0135238e16f809a91c3007c18748df84420c4a46ec3710681236e17e831291b307b40a448c78c5a148c463847291af1b6436fc7490dbd235617f80f10629234e2db85750a6d2346170822b04b1233e2e88674919b127c079814c8df31d2437c48cb84561ee2464c2fb0625231e07980188fb71f6c3aa8018918b1a543fc48c384660c6a460c7fb03da211245fc1a502d922f60828625062922ee1b0867e9173021c1fe86c70e921c8a45bc40f09ad22d633a85cd10e922ce32986749163116424548af85fe03e418a406780ce0a7a456c6590c6522ae28f857f0ab922a60d080d30251229e2708500914b06f41c548a388b21222450c5a50ce9227e22c8484913b082c131489b809604f244cc08700a61b143a386b8912f042c18c48958aa618641924893820a0c6a366c71f0d6f021c35b86cc9123082c184488f847e0962446c2150611222e100824e8cdb1694336488985da0c2a443c1cb070d2216119831691070d2c440c1c5070d21fe231863290fb001404386a90e921b1a356c0050d571ab4355487b85da0c2243cc2eb061121de175830a90eb12fc267841090e704441914871800a0ff435587450e491ad600286b70d6921be32286688dff1b143a386fe90db08ac189486b83fe09fc206c40d003121a630c832090cf046c23f4865848a17ac2a94863823e138c1aa847d0c360c8a430c43f0a09217e26d850090bb15d42b7884c90b70d2c42cc2d30709) (q (ReplayFast.packedGroup 6 0x17a451286810c8e294258cc64911712c5e1d483da962b03f418a4b138c2e1542588c5250c652c3e324867a961b0ee44a24a49888e2922585c11b133e186c23e4b098b6e182a583c61315912c16173839c960703e408687da95f32c0c2e68af8960719d432a8af8960321944d34af98fc212fc57c4aff8fc217242e78a4095fb147c2b04afb822213644924af9899e290257bc49308e52bd624f8472804b12a40bd8179004a01b2579c35515e306ec1c34aeb857a2baa577c219061928561808a1495db0c0c0b1834095d7080413f4ae98c961faa573c2eb06ae0c8a572c22b11912b8e1e4871b0e492b8609c89d30a012b7e06a812c95bb107c4064adb8c2a19f256cc45308aa21c256bc27b04112b5617a82f70d512b4e1d687130d752b4608289ba959f0edc5658540959b13bc44f4acb8c5a11ca564c4e10cf52b1e18a831b05fe0bf411c823d0e5d2b163c589150e5d2b0e07a83188b1b163430e4ac186c2298a55fc35f06ba1aca231c46305fe18ca55ec1870326140255dc5170a612a76179811715392ae6218842d0a26147c2a8882e956f1c9428c86ac956b0bfc3a74ab386c219f2558c1c7071507ee0fd861c955f179c33e4aad885610bc27f4aab885610c43044aa9905622e2493c639124d2a9e0e386b2954b148c2a14aa380e60102550c1b7070d2a7e0df8138953b0d7c1914a9b906a005c00680150eed2a660e5838a952f0da41b386c6952b06e4549c19102712a460e18504951f1a5c34d884a918b23144004a8d87460e943194a8b885610bc2814a898d521bc2543c1b7069e0e1a542c189031619fa0e9c6e503a52a0e218842f0cf529c632584e514e12a0632583630bda19f253fc5e30ab929f611b831a94f716d43924a7986a2298253bc71f079929d62f4867a94e7179c2d3860a94e30d9433f4a6f876a15f429e4a6d86a225da526c7f5149928fe0068a3e94d7173c2e48a4e94d3192c1a88918949f1f2c5274a678b2a17ea532c1cb037a1e72531c64b123125ae11e896a94c3192c5124a5f84720c4a52ec55b0ac20b142fe4a5b857617ea52cc443087a294252bc3a714ab0f141ed4a538d661c6c1e54a41801a2902528c4dd09ca22e24d8c9b1091d290e0068a42949f005c00a800d0e91293600b8015001a1d2a525c2fd0eed245617f8914949310fc45c4a47890e1224024845f08c2005c1d14a4589b20f1424346fd8b22001437e826c9487005400b872e91af03140ad88d70241290600b80150fb528fe00b80150e7d28f626c868c8d9b10b436683cc94770b4c30741a18342034c0964a3980de0a5a51bc845042228d6413887c94670b3c2d488b893ef08fc4fb8324946317d429285a294271c3c43e4a0d85c20e4a4e8c3c1007e175c14f498984e6284c00b493d8606283400a4925890e122431c83d29223148431948f786060c04205429381e62622148c2930522010246ec2ef05e21ab245ac65f067d204632f88dc85bb0b7417288109117189447b481389ba138439586b10d8a1ad428c861c81b30c0c22e812302ce0362408c8e70136058419e48078962198c403880f86020d12406c62908e5202e0a88147092a04b2404c2eb0645201e331840b100a0c0c1a2455f8abe18842b1480582d6102a401c26f04e61ca404d47ef807201da373c9c70d5a1b9c39285bf04391f1604b89248f271e6445a47638122244200cc76300311dde3b487928e9f1d343bb474b8eae1d2a3a4c7530e911d1e3b087468e8b1d9c3a2473f8e9e1cfa39bc7650e6d1cc63b587308e5f1d44397472d8eb61cb23d6c435127910463af84108e1f1d7438743a180920e823acc04711150f5621a83d487a310d41e843d3886a0f4a394c75f0e510f3621683cc879710b41e543c9885a0f22208c7590821005e00b8410801b00342084015802a104200cc80b00311e4e40880188eef1ddc00c474b8fde00623a4c7c500311d1e40480188e8b203c00c473f8f26006239bc80d00311cc640980188e5f1eb400c472d90060062394c80700311c3e40280188817102c00c43a1874200621d1c3a3003110062008018873f0e7c00c43a5874a0062386c70f0e191c0e38787028def1c3c37b46ef8e1e1bba36bc70f0dad1afe38786be87fb1cdc1fe40058e6e001238ec7370e391abe39f86ae88af1d1422b46f38e8a1bca375c7450dd51b6e3a286da8da71d14369471b8e8a1c6a391c7490e451aa63a486a88e271d2438946d18e921b42361c7490d85021e3a380868ca31d2c32844578e5a115a364c73108ad1b16397845687fb1ca41fe40878d8a021a359c6c9010d001635980048d5f1abc002492586e2249245ac7931169244604b8910918f0e944634059893e01624b4c5cd12d125062b58940927b0e8449e490d85fa2432497c2f3125d17ce21885f289d710bc27544e9885e13a2390c4390e41254e21b895292130bf4484406580860192226c4330899113e219844e889710cc225412d808a04b2094c0450251222e15e888a8bf710e42fd424f808e093a27dc43709f50f0e1cf83c28bfb10e42fe45ff887217fa27cc43709f10f561d083d487a30e841e843d387420f4a095c0450255257e16089d082ff05fc4af4937886e24da454c045115128be34c839a945b046c23e49a9879e26a2365c6cb010d28ae08d8324920f15fc4834a298c42150a513c51f0a7d) (ReplayFast.packedGroup 6 0x44005891d04e60a5400b8917101d26264e9867e852b0044005891d00ea0a544c449cd8496273248bc1610022245c4e74c1f844e174c3934c1d8b963072161c2eb133d0a56139801100162474180807500de005c47389230a52203c33081a306fa0b0c16382950b4530762e98016983728943e94c19884619d260bc3610641305617d8314916f101445b4c1381d2237248ec1650cc623dc48e48b586e222d2608c36d0679303e176833506120a243344c0d84f6203a605c67f056619ea604c36d04f20cfa53fc6270d19203e330880e93cf09bc14b403180860c6c4578031081a0ae617e8314816f010c1ce8397057202dc4f349ef88c227ba372c5bf0cdd074637281d0939b0c04293821f1399274611f8a7e877f0efc4e84a8f8a522a3a603c65f0cb619745204c05808e01242af45e1886a10e42af45d98bb210142f04813885e204a59fc2d7167d2e2e5458b8a93a300e44e84a59885e296259cc431167129262158a48968f10bc5a34a51885e2942571c42f15c5300e41b88b895af1e5c45c4989860226223e2c0950f89264e2b489928777160c1dd4a8f86022b5a537c51f14dd0a4e23082928ec7022c3b148c5951e2312518c65b1461290e3d98a4294831f8452040d981e603625d1c66117452d7617d8b5c8fdf10843f747ad80921eb21eac04907a90f4e02483d29803188401c80370a852ffe1c2838b069a07343594be7907200345f34bfd8c9e18725fdc10104620c5a5fcc27506892fde1db847297eb07144bc4bf38b9a19d25f8c11b153d26be0e289ae97df0f1c220857107b52fb622083da97d7022c02e812d029d2fa61d582190a6905a60b4834497cf20e400b80150e6115b628a856d0a652f961b6834503fe09fa5f1c571078e2c4e589847e97c3174414f4ae389c213745714bdf899e293a5eec5b7059a182a4a3c3b70b06251a5edc3c10a86148425f84cf00192bf62bf8afc97b319542e4867487a301241e84ba99752019412f4b3789c22c8215bc631090900be005802f166e00f41318541056e147c1274bd78a4e092c2ae4bd588860734282499d8ada14544ce4bd388860f8a5e8c3a9075621c22c9c63f0cf509ae2f2826b0b252f3e2db8bcd842a25020d5c68b0d1206ac27c4bcb844208c41d14bc9964e11ca5e3c473083e0f0a561c2ff15850eee02d83bb07e12f162dd893a9787169449d4ab586360c54110823115692f0611082310e612efe3a388df85fa237a5d3c659174d2ef6118831a97771fdc16987b497731ff416987ba976f0d845304bb58b3609fa5d9c5b312812ec617f874a975f10e421b8688975b2c1c23e43e78aba0f9c2b24bab81ce013409f4ba984b602dc12f4ba785f60d0251fc799147d2e961ab867e8ac718e42c083cf0ac52e8e32c866315350b0e15f82c304112e862e888b293c710d421b84390c6e278c24748db8452236a5cec017002a00342088305151916b632085ad0cd12e6e2e0821516812e06175888c95f3137428046c58e4a1b14323861c956f110427f47df8a2e2ada355cb9d0fca1f7c3b980e5037e26d4187813902f2140417782f104322af425486aa8fbf2e043ec857517361fac5ce87e50a560bac184830b04160854108821901c21ea435482e115f21a5c3f687df0a8e14542f48553047e096c12c80630b091f7e38c87e90fbe012c03187dd088213fc1f084e107991f7e3ef825904c608fc2c08a1d0fba2a5c0e189788d571aac0af4b9b8fbe2e6a5cfc0e513a92e2631a8b88973b1f7c26387eb17372e5c1088219125a0c2c07086ad0cde16fc2d68b9996a61c925cbc92d06112e5610a85c117270c245c8c6150cd123d617088f4971f137427f4b8d938e1c441d64b898bf20dcc3454b8783822c7a0cdc151033605325c0cb8917020c2418782ef05e203a435687df170e1f940e2838717170a9c2828501015606543594b89970226143f28309170f131c49687ea970b0aa415285529703086410887df170221dc07086ad0d522e141c381b303820b3c3634b85854e1f7c1aa82d70d652e065c087eb10ee085410c82110fbe038433785ad16a61b9a5c0c98517012e0e03182629703131c3f24b7b8422086446e8b7a96ff03841854b7d84221ab25bdc30b01c21aa25bcc1e503ae026a5bbc183084a01e20bbc15f02ed2dd605180a50c1d2dce01183b096e30294050850296df0bac4da4b6d83ee0c22519c35514652dae32085b10cd128ce335866f0c8628ca5b4c1af07352d9e2d9893a811b02340324b6585ae28ce2dc8a3296c706a40944b61864a155408883c509152d7e08d83c708fe186c1924b5d85fa0bfc3ed4b5b8c3611fa5acc11b0279287e50f856096af078407f814a96ab188c2394b538c8619aa5a8c5b90cdd2d3e1a48b4d835e0e4a5a5c38507162bcc1a981cd11712d260d4812c968f138c26d88b8968b0c3c18480e711b92d0e36386b30d52237406f830a96832864184496192c214c259ec5a916792cfe1678a3311722cf6320866896770edc2a24b398bda179c45c4b37805e00ec12f4b35888215c44944b33837e1402598c0db15c12cbe2b885eb0c192cb62b883c707c12cae2b485e91321264e2f48992965304144d64b27874e14c2592c48b090a06a40658128964728943088550964311042814b1f85ae0e2a58cc64716312c761ac82cf071129ee2d38a7a9637))) (q (ReplayFast.packedGroup 6 0x20d40948625040220e40a1877d03e21a6c1128825040e1f2c31d811b05d60c9411f85e10b022baa103c1ff106a237c18982310e52081c48a8798844b04a43128639106215bc11287cb12fa21b4189882d0f66082c4ba422582861df409481ff106a07c434d8829086a10dc2698799037e03944bc8139102e0444249848683e3080441c861f03fe20d433a85a5044a18e4418856f0bd2182c164839903fe20d404b808f152a134c0f84225952a20a41008839104a138428081af072d050e1008143107108060ff8835086e10e448e4143825207fc41a81430fc230ec3af864b125e298411f867f022220c44d8882509c220a40a2c69b13f1050e30f862503fe20d42038099012e102419f8341133207fc41a8407012e283447a81af03c220a40b680d30286229c4124143886a10dc243849912f2205a094c1ff086a0264204843707fe10e411281450fc230f45d188390252050c1008341067a18bc31883010aca123c13f883112862092100c1ff07fe2e8c203809704020cfc180830302da1ca40f08a0a840307fc41a809908120eec41289dd0bc21604100881704fe283447a81af166e20a24eec1ff106a101c04c8097081220c44a1899984fe004c4cc49438bd207fc41a8a0d11ea06bc414894309c22b2457c836906ce140c3238a48877707fc41a8435080e025c21b89dd091d050e0ff8835080e025c0a180d31331050e0ff83ff174610d404c8097081210dc1a0833d0c620c0456f848504fe050c506412983fe05143f083ff1746025c1dd88a9025203541a043bb828a30f441c81ff106a08941dd8831136217842c084c715d7205c41288291407110427084fe877705143f08c3d1072280c2f483bb104a2a5441484e117592a560ff84c71069280e3be811b077620924eec4611333134c0b64145844a07fc41a8435086e10e41798c3b028a1df44cf8323104a044424789b10c5220c43498a61107105160ff88351876089440187cb1012044440187cb03fe20d461d8435087221dc06d89dd028a0e5c1c9869704ae20e42af8a611061051603188170af6012c0888435086e06bc0f681451052121c2208b21133220924f1c1e11419277640187cb03fe20d461d82f3086e10e40a3814d03da20a4184820b04b212541c888250d1e298c41c4225847e08943af87e09007237c46a8729086708c46194225886627743ac82250f9608fc50e8c2b100527760ff83ff174610d42038099012e10e419e833f0c5e0c04181824f02da156c0f089dc900720940ff8835087210dc4e7883906ce0da41c0842908121d645758c550506283447a882d035e20a42ba84e115f2140c2238a490dfe29ca112c1ff07fe2e8c1124433847e07fc20483ff0efa1d7c3f08ba30776209408d832505d20bac19f87cb10da2baa1ddc3bb08651d7e0ff883505e630ec190443383fe10d404b843707fe2e8c1a08631060604a424743bb886a10dc4548459091d07fe47d8a0313ae20e462187f50cca025c20483ff0fc230f460383710c4a18d457688b5106215bc61f83bb01fe078440581ff0726283412b85dd11f10eee61f89d710721f845018c430fea30b43e582eb187a18d4418856f0c4a22d41ff8c0706e22bb45ab89e3105210a43be8809064a0abc0ff83bb01b604ec09c8a950142255a0ffcc430fea30b43e586650ebe025c047840907fe20b42eb8b9b0f660b840ff43bb8ebe025c04783bb100631421ddc9d7107218dc31189e3086a10cc1dd83c1094611ca61fc9d71072310c3fa8c3d0c6a20c41058c53176620b25abcb570efa23ec4eb883918861fd461e8637187d312606f80e70d6930b60858c2c96af04444f1882913ae20e462187f5140603fc5ab81e1092a127c0a38825102e012c2208b2d106218d462a8c3d189220b2501c9e30cca101c1ff84d693c7275c41c8c430fea1a644f1877d13f312744fc49e393ae20e462187f514061f84179843708721a3c1a4899f0646209408889e298ab10d421c851f0afe156a629c20b046621e43e5421b800a1bb410d4c43988631464ec87b29887310c57288fb0fc1313e57287b2910b0bec4424c4d80ca0962625c3c708f53126322895498871f2c621883906ae1f2c62188390c7e2894418893b143a16cc11f882d0afe1782621cc43059e0b5c214887910ee28cc623c02708520e1c4048a1d0182061c622c1f710f9310e1c08665080e102421b83ff08720e141c5834906a60d5434786a3188607042648a3e98872cf421486b716a62d443954c4183ee0c9261fc11b104930f6204840707fe290421b8439180e0dc43494b158b7619a2112c2fb080e025c20488d5162a23240b6822517ca0d024d8c435086e10e44d84c3b886e10e41a48361123a20e2103c4c7105213845994201886a10e410382010ac9304e609830e9873184c53a4c37845208f461ac45d0745263617d898c9867040418d4c31845626ea0ffc29f00e6200a0bfc2fb0132025c204833f068209fc0bf81ff063130be0e686b6985b22bc18d88df04621ca260bc2f3182d30ae21a84370c7230a624a889e844b089411b872893f307b44fc4c2781820c92612c2d11171308e1758357064130861a48384940710dc21c8a02975f0bdc089832493a718d45d749b18c7226c24e7c371123b1a5c34749178d2e2eba407c2d312950a564078273052a087c211829c901f) (q (ReplayFast.packedGroup 6 0x273c1ab84d318ed2e6e51d89cf092a134c3c68105182a29a243ec2eb06ae0c2c6118ae718ea2e6c1c3838510f203040e682a503ee009c43e49cf825e0d5c175830b18462b9c44088790182273a5bdc6c70d662dec5b1428b8a0a2e2c0558b630d96021c37186c102be05e40bd80e9082e0a2c03640b982a2066c05c81f2947707141ab83868aef15dc2db84411475321e0d78b20990b15ac4c84c8383ee091a49bc93712493206055850498ff1f0c63ec8df11aa10cc3a54c7b94c21ff263ccc21063531de440878c98eb10c4217868098e71abc36e8abd024103c60788461024a0534031892493cf0b6c4f34c7191ba0834184415d921a0c6c457815c98d7315418d4c4f81e6313a4c4c989101114a62948c6a95f72bec33f42258cb218c422d845d044a318e19f8c63068931be17e839e98db149c635c301115931a62708357174a185432386490642218c340850305622922629c5e918a5319e340867f0c922ce2632ca490a09318e0d1816c94fb040453e4c61860621fa62fc30302c62fe400a4c5d81fa305256dc2a505522b6c1904ae995d22e9215bc625056d245e25f8916985f06ec6174a5f85f6297a1e1c0390785316e17d88ac98b30054006872c98af17445ab4c3d814e30f258bc6cd162d31565e3803f08e5273e01381f712a108ee11d89ce986b018c02b8043020a0c5c1108233186a2f1a5e5c105029a0c5c5fd804504422f2c1cf847298a7154c3088a7498a3275c3bb4c4f82061d2a623c06318870edc2c183f2987f010c0a647b3897e1eca609c161182530f605585029877275c3ff4c3988aa030423f4c2d83ee1552615c22104620062610c22104621d1a60ecc3908f9077e4eb87d483ab07540ef4c1383aa060a5f2c4e309012f6e1e38794975b0b441c549f3801e058c4f9809a82bb08dc00c40c982ba03225cec1b303821aca5bfc2f116fd1c7638e86f497370d6c5784a53885a294a5bcc9d70f452d8e609830894d31e6c534878e88cb12fc2678465166e18cc208800d002e00541d24b578cb219d259bc65516212c0607c810d151924d61ef893500a12bae26789c9801a005c4e44ab38cb6197400b4ab1835e25e2551c5cb0a8525161e0894492b3196c4ac4a9580ae018c5e34a918cba13cc3494a478cbe2bb2522c3c10476150a518c05d029d282e0f481d9013527e6239803380662f1a02fc05f02a12776092814c93a70d241c349cf81f62a8a485c22f1215272600a874e9387052c0a8812700ba026a1c6c3530719077e0ef809a9363003400a80170e6d266e13a8a308e8317cc0028740933317442a14975922220e24a1c3490bc6136434747ad8aca1eb42ae493d8bea14942b249238222291248ec5c90a85245e26788a0922715ec2ba881a91eb026408e48e790721502472c4bf17cd238e2308632914300540068017003120e61e083bd082220d600a8017073d20c600a8017001a1d12416c5230c6520a61de85d30a89209600b872c902f1b341ef4803808a012424547f58b2a10423f0c19102791f2e1538b428f67133c526479987821cfa3bec62d08ce150a3afc30300310a565b1848480cb019414a40b780ca02da394c06511c517860328c1c8ae301945ed44b580ca2e7221cc06516f10036032800c802b019400a443780ca24f221ac065133510a60328a4685bb019416e401780ca005a204c06511c9101e032892287ff019448943eb80ca27221ddc06511cd026e032809a871b0b3c1c2437b8cbe0c044e1422589a6026413a878a840f084437341ff896a18ca0bfc1af0271051641e85d10f6904763d184d109822a6a04cc4d3097e133c51f40978c962aca033c571078e046c589406580ce1f2c03287f5023a1f8404b885b0f65025e03387cb012e18ac436409780ca019c3e5811d0fc21fd421a8099012e10dc21c817f0c5e0ba4312837b06960c84349823f107215940a2417f80ce21b43e5414594f220c208ec7f5189e0b4c0ff83ff17460a0c610817e80cf01943fa81ff106a10dc21c81450692089408e87e109a6131c3cc8829038a0e2c16482d30f66019c339868f040d019e0ff88350fea20a40e28437087219d43508693111621e40a9820b00ce05ea1bfc1cb12dd08960ff88350ca6196441c83510fc1081e1ab883884030b5c558414580ca1fd41c282cf05ae21e462388768253073458f411d80ca1fd4444887b06960e1416b82cf188d01960ff8835086e10e4094834900ca20e432989cf122e1f8431b82f3104a267c3be88030f96202408f834903fe20d421c8437139e1f841798653122e18dc412899f0efa200c3e5869713a620c40a2882905e607fc41a842909a61e6443b8879004e0474047c447152101960948099012e19dc1bf81290cee080441282070f960d240ff883507fe2e8c4048a1d022208fc4d888310ade17a451282430d0218442538647044a019410588eb011e1df407284d30f31023e4128437086a044424a848680cb04444d888310bd210dc21a848704b2096c1f58495102e012c214808f0efa0194089801b16021ad4222872b0c1210641f1422583fe20d4164838d1142182a103c1ff0132025c20483ff11be0dfc5d182fb11922b9418a823117ca03343944201952a08020a2c1ff028a20d2100c129069220a40f8c91909c2184c32386490d0211f42f6811f0287292427f412983fe) (ReplayFast.packedGroup 6 0x12024d0c9a11641330e0728bf09983108c2ee48a189a2130445048dd91ba0c2c06f8bc6997f07dc3524cbd953232ee0948a3299730ddc13f8344959b12445664b7d84322df265bc5e10a8532d630a895489bf16dc28a85691282219410b820f0d5a21c426f86b29967197c19f868d0d1e18d41604cb1883e173c48745538ade154a657c34b0fc932b62238504995718342818a218bc62882257c68b095e306433a859519510b062cf82c10bf532a6208801515192a4e0c48a92917f12dc45f4ca78b8a19ba652cb511171328e5a88b3e85f32a0c31f883284d30be41348932994308ac18c4bf98cc22fe264fc0650e8931c6109830e978f31c4356456d86ae2f1a143c285050e15b264ec00f000e1d3a64dc3210646091412189a6961315a45844c99876e160c1198541159e1884313852316012c2e2708b0a992f1eec0328bcb0e892c262f48b08992b24b44cf49318c9605542728931066122b663688ac99270bcc4cf48ad915a0c0c1d04c91841a1ad42d84c8f85f6225a2d8c5c50b621caa646c10d01f20062645c6631071322628d855096b7046c5ad410981ee042400c4afb8c962bec4974c81915e04343bb4b5b96b6267a0fdc3b70b0623cc0fd8ace82f7057c0bd403f807e0e7a63dc663002d31de26884c117952f2628a8bc898eb18c418a4c73821a03e43a74a8d801a005c5464c2396d60c6a542c187150a1854191410182022d720c7c2f30c96308c60b418d831e06344988322983f25a401a8936921715fc48541d1870e0e1405381d0981f1914607426b8b5609aa4d4c58113510a2e153828a926f101449b426b8c9a09aa017c235005d26a624c89a8961b127c58649eb8afe27aa504c1e914112a462918c1e922f131c48b49598c6e2a4249ec63512b1108631a893c878710841e1490b8a3e242a637c05d04b131a6178830a98bf07041c54c4595aa0c8a61dc7d506ae20cc5e3cae7070e21dc5e38878944f15fc5134c3786ae180e31f860290ff198c3a9874911ee21fa574c5d30b96293a0dbc1b715d1240e1c2838705ae0b3c4814c358b9e290a412c015001a2092612c237137507460c581d0954f06dc5534c23865e2fee0fe82469797317c3308014978f061c0634b9b80ba0542584c2d316112e2e11988c881a3028c1f0403b98b6232460a80d100760e8a502c40f0cc228125b8c2310e7d2dae115822104621cba591c77315ca1dba574c1c70d8d274660b89d10cf929b63d18ac30636237c3d181070eed29a653687e494c7237c18d8315046208ac51ac2ff0e5d287e331816511ee0d024e7c2af0aa524e65b8813c88af237422b861c923308fc025825c8c0719f41c28603127519262e68275053116fe4eb878687071aa435d805284770d5c443415d8c92137433f40b98172246405c880102ba215c11d8851109620dc175830b15e621e4335866f0b5a031c32185bf070508ee11d884a923b2bcc5b58c25169508ee41b89d515e621e447d866b0cde1fb431e86410c8624743df80c706920d4c11d87a5038a2dfc145838a84770194576873100ae0f0411d40c7804e202406080c6923b0a342e28b4a87071c8c5a5835307063204363415d8172057448cc7d711be23545e08c330e610a4e1db89ad186e11ca0fdc103118d057605c88011096134c3d2815d0f4a20dc1a5835306aa0714175830b16fe0e2c07488790a020a2c5c584a5094e07ec356415d9102212a063c385070e287405382a5188902e605c80c713ae2122063c0b905261f3c3fc80c7020a05743db885b0fc9240e0d98b7a8d9317a459145ff843e092c12e429381721fe4269879d05d60d5c43c880918460e141c3830b018207dc15281b3014e03a451a424985fe240a0a0c84501e3148448e40c785f6237c46a8bfb003102e60788c3b018e03c40828c150fb20d8412480b90281092624a814194c61fda063c0f10f8630ec07880c70fee13843f989e1052609241b4836702821fc42ff845109a611cc3c883b70ff613fc28080a916f517fe4f0806308fa04441a3c149035e1402124c0f1018e1fdc2708a1d12321a0411f86130bc611ec1e2854f0ffa157c2c082488527127c078824982821fc20cfc5791271050607880c714061fda063c2eb12da03c424a84d308b211cc25f84cf149a19540a08063161a0edc0a6819b0ff604940b680c70e960d241b087d904f60c041a3414188b2125426780f1097e293432a84d30f2211d41758757025e0c2c5bf80e90612050410583610fb2067c1498bc70e961724290894904f62a3c2d182490bfd031e23a88790416086410882150f5624dc3ec864b139e031c3fe8639079e149450f40c785d6145430e88090cfe031c25286b50d91273e2c08c7a926f173413a896905320b8c03b429388b212541818125126e0a4a0cfc20b08b2125426784bf149a11cc4a280390ff625a410a87aa8283287440481f718e503c60788141033e275c42084e118d207143d18c5d15d121f618d88af0ab3237c1188776833f041424a845908e60c6c18a88af11be08c43128803073d0506078887d03bd03c64e78105182a2e6c05c84d3147629a205cc10508b2134c23984bf18de067c0788bcb0c4a0bf415b848910060e7c0a08231161a02e412c83d30ab2098a5e5cc35179503c600780f0833f067c27d4c6f820a05440a5804300ae30d40928c6e939f)))) (q (q (ReplayFast.packedGroup 6 0x5a43fe81c517721f4c64b878509fa02e4417890302522614153845f16f620fc271850082d303bc42984bf099e20c42698bb90fa603c44268c970f0a1d9c42e81690f760b842e688b30e8a21543f482ed0c960c24185820b055a0a641a4827114160e4a0b4c88d042a16dc50c40f181de214c25f84cf106217244a3881d0882148464b878513d225e40d7816900960f8c1d3825501e105a625f84cf10622ee43e9816913f603c20b4c46b08e20542077ccfd18d2199464b878509fa1d9c63787fd017234440b4842301de1e8445b81c50bae335468140ef88460a0c27e876700ca03bc50f89e71826093c0ea809b03060b8c02e8691147233dc12e844b07d20a420b4c169192e1e1463787fd00c6207441789790cd607340dd86430c820e34652416998de34443fe882f1a2605a42b38583103a11044bc866b17aa06ec3378b3d0c8616e45b288b90c1a0acc1c2416984c605a42a24d1393562132688cbb91a221f4a637cbb90fa6325c3c289ed18de3446105822f06c62132637c2e10ece0a641378a0b141a1d6463783ba8e8b09d42e682e10c920a6c01b821f137a1d140f4805d01e60c0c0a380d317f1325e5dc87d3192e343e5b787a0992f325c2698852992f325c3fe8d0d8396221c100838b059e2d4c5454c9797721f4c5cf87a111f619bc3f485a50b76325c3dd4d0b845a279a4ccc22f1331311e24f8c4684ab095429e4d09848e287258ccb391632182a64fcb21150b062454240fb873a0e5c17283ba81df03bc07d8c9e99ab127c0fd4b9197220c2a128c0db1772094264bc0650ece31dc26884c10e8a20c40398cd4968315e45a047cb85da0cd20c8c30b05de0c3c0e58139027e0e1c1c58191014600843e54a1f8f761d9c039806f00ea325c2038a1e9a0f190c33348bb8c9622ea682c2fb116906c608b81b1027129fe3108a7e9a0725e440e4d018cae19544184cff898e211a67ec8fb0fd133ee322863f0fd20dc442a4cf985be0e5267ac6370d152ee645788df0e8a2b161188975821a0c6a15ac63d0cd50a3e14782b504fd11a622d846912e924c6562888086cb0d94498445f8ffa2ee416b82cf105e1d9c24a845911022bcc5bd88770696213406d87e9128a33d41e9845e868719144c183430cd133de0b28c96996f0d84198425190ee1f4a104c879041a084c354838507160e340c486c682d3322c16483c10ece08bc16d82e3013632dc3d08cf70f0a03643a2852304e60c04104825113be05a441c4cf7914a1ff265bc76700ca31dc1cf45e18bc22a924bac62d08ba32dc1d1445f892a18dc22c8cf308be11cc3a2830112e933d611781fa98830bac43b8ceb02623102634c9d90f75250e2b983c712852c4631a8b1089db037c634445f88be121427684f3017105c625b817099e71184092848a8dfb0e741ca81e907750486192832103220482156c2ad004e1bf2678c2ad004e0d8437ec92f182e24cc33e80c103ee1bf266bc11b027104ae065812a98bf0e345a88b3f06aa335a59fcb3d16a62d4445c8b3f18bd20d61dc83b3106933be0fd8583188e253411183a099db0d2c4bb4ceb804e2d0a674c6f5048d2bee1b08afa99cf174c2e58a4c99cb013c0e4813c9287046c5ad8b13128612021a1c2c90685322e3308c8a99c7197c19f82c10d153386270848099bf0fc421d860c99bb0a343064aeb897e2baa66dcc8f0ed933663b88ab5956a237c6394c898bca322266bcb53070a0e1c0d98b3e99ab09d416e829a982310e41378c1099a71d3c17f8316999b08a417e8316997309ec19f43638b662e4a156c363065e0ab433e40cf8ba6172c00a40cd819a033c5fc4c5d8cc2318a5a2c47d08f6047c5294b198cf61a041538b1895db03e44dd4a8b839614040ca8a8b0a0a19bc33584150c8222e2562c1cb15320a9c5a9866f0cd62ccc2828a8b082a19040ca80ab11712b0e5628c8f158633343ed4ac5958a22bc3bb4ac582e62bb462e88d5158a259c3ed4aed9076082c3a7876f0f060bfc22e85c112821e1431a8b11168a197c576816319712d1641d876f0f062d143b94c3f808a30fa666c72f0e6e2d143bb4ccb847a332a285c6930a161a2a665c229074532f633586450f521f9c651c5c10cdd2eb63ff87ab0fb21fec5a2c5c110dd2c4632d8b109543041424e815091bb064c4044555878e15cc2aa47e183121f8241dc83b070227643518a3d19961ec40de8b5319460e2a41dcb4510761ef41bf884890772d1433b88dd10761ec465e87b6907728f46678a3305a220ea51ec35515410b460e58a8b05a120ee41d811b19a128ce0e38bac91bb2d1431b8a3d146633341a9837f11ba25ba666cccf110e0e1c46ec7cf104e23745534a3d968a18dc5198859069625bc51e81cb0fc928f61a4896f039629946478a47185528ce3db87b1110e2a641a4834b14661ea461e865f14792d1666687bd12de06f426487a291bb23741098b4499a3334c216842f0901333666684fd0cee27643da811b040233541c687b107160e1c1aa86cb0e6a33443348b5316c933560de8cca99a71b2c39a866b19a3184c32184e908f9333e1a982cb85960e12666c9d9199a0d241a589210cbe1ea2666c977199713243c54cc981ce2222168c1cb07160b445198886877f01cc02083bf04ea0a5a4efc5cb13bd32d665a830a997b072c65e8386998f08bc0784cc589b2) (q (ReplayFast.packedGroup 6 0x1c00780190022003c003874b08b2327402480450a021364247863704761daa077c20b11de03ba0eac57901dd05c60ea8753035e004464e8007001e00640e58757037e1cfc05281710ec1095611c8521154507560088c9d03aa04c443b41d58022327405281d50ea6095409b887684ab0044003800f003232741918325014a0abc0ea87530372072409d80e701be2db450941d58ec2001c0078011003206de0df873f03961d5c0d78171821611640448049008e010c0038045001e23445bb898d062a05c44fe40a580223274003800f0032029406d8bf10e7e042c12a40a58022001c0078019193a032423a84a307ce046c1c1847d014a04f4003800f002206fc39f84d30ed20724271811b192a24b429a8324814b0044003800f0032327408d80c908ea128c1c1847d09b6138c43383e70e620f5c052899f064e186417a82f7036e07542b786291426072437b41d587961c7412341b787ae0ac41228767079618d438c871b0e2606da052c011000e003c00c8c9d0236032423a84a3070611f426d84d910ce07541f3873107ae0d240528767079618d438c871b0d261c4c2f181b787ae0124023875d0b022bf42b087650a2615d453d86290a62182420983ac814b0044003800f0032327408d80c908ea128c1c1847d09c6219c1f3875d0ade15243b285150c520294192889505ea0bdc1798ad50566284c38381b7120902961eb875d055e153c44c80a3014a18322a4c011193a046c06484750946001c007801907ce0e0c433856f08fa138c26c81d507ae0124021875d076e1524157854f0a9a18a42c188990146337a2a4c3b706920044003800f0e620064192889505d60bd417b82f30bc60acc3a986930d1e1c1c1198a29070219cc35143838022001c007801907ce0f5c08d861b133e0c941c184e30a92072409e86f7814a1412374c5750c191526157875d010e1ae429a8139027a007c02945358eba0abc36587090022001c00781cb037e0dac39f84d311f61da2210c8d10e5d0e0e30d899f02360c94157845308aa185c0088007001e00641f3873107ae120421085490486137c1c18a130c5204ec0738027005214d2314c01f0042008c47585358a6a1d4c461876487072a4c3f0801f0705137e0e4893888430abc1eb8049008e1d743b383cb0c6a1c7c38d86f7048e2bf40fb87650aea29ec29943e782361384670847d0c36184c1928ac90a9e178c3b385811809075608d80470c4e187c31e81d50ed62b242708ce10bc611f41f3861b016e153c19241d58022001c00786530cbe1da447d87da81930044003800f00320754064863d084221d433587688843012431480450c3e122c3b08421012602440448ac10eaa198c56e841088430044003800f0cb619843b58ac10fb5075600886e9193a001c00780190122012402287a103aa036c0088007001e2fc4085873e819302440248045019207563b08487084218dc0ea44218092011445841d5895613ea064c0110dd23274003800f00321d7408d80c90396218c09c813d0a02141400f84db014a07541938c4507120a9436341d581260244044834906960d4c3aa8a8b0ed212fc26987d2819300443748c9d0236001c00780190eae07543a982eb05860c9415784df084202dc1218cc30e7e134c3b488fb01921154383819503721402383c75d12ae0dac0e48707027204f400f86ac8193046c175832504860b0c15780490086219c23e83c709c6136c3ad80c918861d943f4c0e715dd10863ab8011000e003c00c86e9193a07543a984df0e6211d404882c3069218d4024804708421fa427c84110d1a1a5c3b48b9f09a21cfa3f4c011000e003c25f8769173e130439f44df8586046c1758325055e13841b484ff08fa184c2298ac90bce29220eac0890126024400886e9193a046c003800f003207543b584e115822c2c1b48367114e13fc23e875516ba0d240df845306821cfc25884d10822161c52441d580221ba464e8007001e00640ea8769062a23ec5ae41d58cee0124023875d0022001c00784bf1166133c26981d508221cfc3b285870b9a10840df8bf101ba1d4405b85010a0a218422384de8fa702440088007001e1cfc0b680e5174e1d4a3e2c5b30c111eee08b81b902711e864f087528dd3094437447858112001c26789bd12d21042374c75305d61ba41854705897e2fcc20846e981b630fa12ac8770ea509460828c3e83ab21d40088007001e1cc434b88b31832172425f841081df08cc3b240c986d61c1c38286ad0dbe037c08980c8816f094412a87fd0dd203bc423869b03aa07b43c28151016e052a374c8530f8a1e845dc87d305d621dc18480db004e082c5dc87d305d61e14077884703aa09543fe81ed0ece27dc12c87bb029601742dd85b30222026c19282a103ee1ba412347c590a631a442982550ffa03bc42388fb13ae1fa43e288548f7703bc42381d504aa1ff40f68669127633ec51788548f4309543fe87670e511e160ea80ef093a211a3a2c6fd072e0b9c1dd445f860232e212ac0ef108e132412a43e98cbe1a2c34682ad12be0cfc19e8303117d0ab60098301117e0d0212ac7a104aa214c4178c5e85231ca41cc425d85da222443d83510c962164156425581de33fa0eacbb90fa61e1468780ef0992211a0b4c64b19e103c632582ac81df03c442680ef10a6134c26787a11a02) (ReplayFast.packedGroup 6 0x43c34681e709e20a42188c007074a0e7c2f8810f0622131c3bb86450cd225542d285430e6d17c6174810b12da1d222f7c4fd122d168631b89b70e8d1616332874910ee001c20680e511e90a5614a848a8a8f151c52d42c18a8e0b0205bca27016d160658880b68aff151c671457d8a8e299a2b6ccb1016d159645680b68ac7274405b456197ae02da2afc90b016d157648380b68ab717fc05b454d98da02da232c465016d152659b80b68a6b22ac05b4527933602da292c93d016d147e4f580b68a1726a405b44e98f5a02da1bdc37b016d137e49380b68973151c60d44a3939a02da210c563016d104657e80b687d72e2405b43e794ba02da1eac90f016d0f4e53780b6879f252405b43cb929e02da1c1c901016d093612680b68497092c05b437d879e02da193c5f9016d0c762fa80b685eb149c05b428b8c6a02da13fc639016d09462bf80b6849f160405b41f38afa02da0eac5470eb106de2a385fa8293151c12740ed8aca02da064c55f016d02962ae80b68127158405b40918ab602da044c525016d012628f80b6808f151c1ea40458a8e1612021c54707a500462a3863a801f0bec408400781da02243a9875d000e15b43b54007814a01240078007159a1d82007c6370ec2001e00380ed01121d4c17580a50eba0044184800f019232741618a3d038e0d4c620400f81121d4c1758309041603b41c582c9008e010c12c400781da024c044875305d60294021875d0022001c022800f0e7e0c2c2b680db01ca1cc43a6849d029206bc1c38349012212ec32f888b0a16131419e859f082106ae17083988193127407f80c881db1d5c003800f00220294044875305d60c2c07680db00860114072874d093a23620b8c0c7101203be0c3838681270294003800f00221f6c04980ed89921cfa064c043008a246a049c0890ea60bac05280430022001c022800f13161d34185849d01b605240d781ed12e61d2a044c0a501121d3424e825081230244007895c8113029404480ef0ec2046c4db800716ba131c3b484fd0022003c049873f037a0e2c09e8387147a0a9c051835719a1024e3b4810b112e32843a8883b04661dac47f87648113029404484c70ed102263ab808901de1d840088043014a05c464e811b09fa03b404986150c7e129c4cf8325032a0abc274836b0e1a1ce2044c0a509920324076808882e307b455040ed8c8a024e02380430022001c0078b1508410226003800f0022024c0488089008e010c3aa8b5d06e203b2064c08901260244052804700860044003800f0ed622ec31f875516ba0fac33d85e302e206ac19f84c9019106ae048800f097213240b641718092011c44583410c4e159453a80b681df02240498091014a0124022800f099211642488803090e18dc26c88bf0ed603bc3ab84c70ed222ec3aa83eb111503be0528089012602442488459100618dc3b5800f099201240228487117e13641c08ba506fa18fc3258769174e1d52076cd0501932344502827e814b0044003800f02e21da405284d30e7d0296076875305d60c2c18480270416036c0b8876901de032405284950ec2127c3ad8011000e003c00c804700861d74022817316fe06ac3a8888d041a1d9435a814704be06bc2b3857f10be02dc43083c719121caa0d5c011000e003c0d587db15821cc4329869718321c120d5c4bf0f0905c607780ed0ea60bac0528011000e003c04880430616036c0b8873f03c2202a0b8c0ed0ea60bac1858309004e082c07780c9014a12543b0849f0eb60044003800f008e2d4c5bf866f0cd618440b8872f035607dc10885550eca0b844b2876683570bac184830b004e2d4c5bf866f02e219ac320875d0dcd05c63ae8c9081df0044003800f003203b43a980c9014a12543b0874b10c60bac24f875b025e1d74077876906160c24063802706a605c41c58985039a1b1c35986d10de603ac00180c118720c941e3824682e31d7465d40ef814a004400780070e9603b43a980c9092a1d8400c88630eba0044003800f09a61cfc0e28881130a217c1a58b7f051503b605280910112010c0088007008a003c08280ed0e9602e40a3831b03e608ac11984d3158503b6003800f0022029408280c9092a1d8400c88bd062a18ac5ae88fb0ed22b0439884bf0d2e22cc26787f5035502960088007001e00640498091011201240228c9d014a1d840b882e905d60bcc3a9875501da1cc431b865f08b2123c31984d909e62ccc39f80ef1a0a1684268841081df0044003800f003232743a581cb064d03b60488089012605c4179875505d61d4c17b82f50c2a02943b08011193a0324003800f003203b4605867f06d20c7426f8a13036e007c07180290e7e124c647875b03aa03bc40b41b782760134249875a81db05c41758753014a1d840088c9d0192001c00780190092011426c84e508b2124c247875b0c7202dc07681b705ee0bd430a8011000e003c09c813f063a0134027867d0be2284a076c0a50ec2032404480930122124c3ad804909b2011422c848f0c7202dc0088007001e006427284dd02e20bcc3aa82eb0ea632740768011000e003c07180290e7e03bc64740ed85ee0bd417586150eba0044003800f15aa1abc36a80ed037e1414221843d14262a5c43885ef0cf905c60b880a50ec20324249875b0022001c007897900310c9e05287610022))) (q (q (ReplayFast.packedGroup 6 0x10c4215856f07fe1fcc306860905a60fec1fb83090616009c10e86eb0e7619ac2e343ff87fe1dec43b80e509921e5a293c8770612009c10e43ff83da149c41b869908ce1454415861907fe025427883750d1e0e6c2a3857d0cb61a344908823112210ac51488f9074e160c4e0881487ff158c3a88527106e119c30c856307fe25b450445638b420e6a293c4670c222a0a233c56f087310b42188550877f0e2c33786070a090d0e2e685268673141428080ab168d0b8e21e850485bb30642e688e485b70d842b14265876e127c2e042078c5e0f04336854282e30434612410985ba0a5a00cc2e305b6026a008c0110eca0ce400c8ae50f9d006608481710ff20ce417082070cf6076431a81e9071e09bc19e833904de05c43fc82eb00320b84184820b11d200244ae420780321ce2084c1710ff20ce400c879d05c2042433d8264821305c43fc833905c204241c9417d84fe0df4592410982e21fe400886650d39006619c81710ff20b840b9875d0fca0064084839280330ce403284390dee058c0be8d0b003105c619c80110cca05c43c0820708ce03fc1a1822d00ae01cc1df8c1313ce0b8c04d44678022209c62f879c818f0bac43c830b018e0c8a103c765002105c619c801102e2081c116876506870ce40328c770031081e3b0884502e2004441382070f9e0ce40088c8f112e1f94233807306851d860b88339045e1d823b2c8fb0fc91d8619c875d0fca019463b801900e622843afc2750b960a723aec8fb002105c6008879d02e22e7c3e7417182e2212c19c879d15ca29a20b8c171067208ac53289bb0cbe32344e98a1482e305c43ce475b8bc603b2156c371055a341416086928eab07a45cd436f8b762e4a0fdc3b700c607ec6238223046a011c2fd845901e611ca1b6c52307490ce63db89d9002104263ce83bb03ca0dbc1b6806500de04240c189f3067200641168a3882131e7403281088e8b0124319446785fa0bfc00c438386fa33ca0b8ccaf12ed05061678353071103362498382802300443e788df115e006461589748023212425f884900221e0417584d3136a1e72008c0cd02e221243db8141074e004441c8467108900460a087b700220e9c1758467108a172444880b688cf085446940118ff2050432a82eb0f6e1d54233846b08e222344228521128a1d644628697176e1d143f286331812004431a86288eb3195433a41418f6e050448b47578b92251a3aac5c90ea91b4624f86d082830bac43c888d041605023aacb81108903360b88849019a245a39cc79d04cb0bac4da878084130d9c2f689c51439070660b892f048e044c54440cd8ff20b8420286550b9a134c5f9879d118a070413a86490536082c116821f0e72006403b8345019a23ac06980e514121e020e0c4d30f3a1f9432585cd05da0b844c5887b0f02082c14c826504e218d45068349065d05c6424875703821edc269879d170e245c0b887e510ee0e3443c802701c2082c49b86490ae20b6c1718a37030a026a0b8c32b02e10706169838b0eaa209c0e082d310ee0384104475790ee209c269879d01d203841c688790eae1edc169820d07161ab45ce47578b9a245a3aac4d30f391d4e1dd83408ea30d243a6c11110111d1639c8bb70fc91ce6180875e82e3222443d8827195e05c2077c5eb139d031e07780c68e6b013c4d9472981f619ec0ec84348d230b9c3484721802609cc0328c628e3b16841c9470d84b6096403080448e13116413f86328e0f20240888a08800f001c3a240fb800e03ea382c00719a911a600384688dfb001c66546f7800e3042373c00710691b560038afa807f001c01f46d1800e33ba33dc0070df918ee0038c988c73001c54641fb800e07ea01dc00700750a4e00382928c6b001c5054629800e270a21cc0070871186e00388048bff001c47b4435800e10d21cfc007073d0e9600383a48817001c20545fb800e23b2206c00708190e8e00383a28bf3001c40342dd800e0b72200c007080117d600389248813001c2044407800e101a1ffc00707fd17c600387208bdf001c4a943bb800e0eea2e0c007118d026e003809a8b43001c39440c984960322165ca3305da0c24106830b150e33ac1a682ca8b0b124c242431181ca2a7a148c007081a23d205cc0070702057c3a78677017210342f7415f85221ddc2f8815e852317c42c28749025e0c44085873f037a24c41c3801906960a42188c5f1062116162f889d501b60c4647d8310840f16b42768b95125a19ac33783090fd2190c1034311800e057c3bb8731074a1c3c1cf83110e92275443c84ed0cd619bc073820b0c82190c2d285430e6e17041034311800e1034200840b14821ddc618883a82bf1cc418880db02bd0c4600385850ca61004205840d09a60c445208b5d18c60c64650886b012a0ddc0b68ba68623001c2068917110602620afc0070e1e10342f88917039614043988387032a0e2c153850501561b2c39a86c70dbe02640bc8139018a12a4275815f0b420c422f8c00718a2103411d89168623001c1d183a50b0a316c4db87da8523001c3a7829101b61cc42008c0706221cfc08781bd160218dc66b87468623042c4f0874885231cc4148874b05d2036c188810b06161d22188c3a10c4a1d3c566874701b61cfc0de8cd685231cc418880070d3218ac3128401081610345208b5d06e2) (ReplayFast.packedGroup 6 0x11fc33c8617162615442b583ae875b0f1c1d68419127620c626387a2904f20ac3b6811b125e1e3c17d883110661e2c41388ff0f4520ce415876d023624bc572878e906325f43cf482b90561e34417c8d511be1cfc5b88c32894312844f2482b8286209c3d1882b186e1e42415c1ed10560bac185893b01b616ec3c582e1072612743aa83ba90570bac3c7836110f622244378933051203c2413c143098d205640a81cf0a01207638d84668f2f0bec4c744e185be18d20f8c015002e1e5a0a1c81d03e20d9c1b484e1102a050a080c31b11920c4c0808772902b20542804823809214fa0a1c4e11406294c5a289cb160e179c0a1481d83e2138460e856f063e314a40bc063093e054240ac0a909fd100607c810d080120465ea84c6900f242440340a18272028409d4807915e1cfc11b8974900b223c19247fd85fe238a3afc3030ea6059c04d440584ea172c290875f0532150c17287ee821301943fe8405081e09d45e5873100e608b408442dd90ea0b7433a48038c620bfc14a47fd898213445f347f98b0623ca3facc570fe71a7426347e5915e237c5e089750e611f862d082e702c21d4a3efc7a50ed22002015c02b00520c3a39dc5a5016d0e165be873b163e1122151c2ed065e0e141c3887b111213b415181f90e76009c35645518ae60f1c2a847d38696031a3b1c3bb067d0a3e04e875c82b30bec1ca83970b421d8c0cc8661067a232446f828e82af055c0ac87608f9f0e541cb81dd0b410fde1fb85248f930dd42d0839c8baf0d3c57842bf84da1bec3798bfa833b0a7c14c80b1033a0afa201c403081e175a3e2c27f06fa12b23dbc1dd03de026a15fc2bf01351ec631b84ef0d1903ee07d839503de0eea3d6c63f144900ce0828c5502a200cc4d647a1896e13ea3cec4c509762f9a30cc619097e00523cbc16d18c602545da40af815e09622c2c27f08b216123c2c3ad0f031c54233441795a6014a00ec01d082e01b23bdc3c708822cb423f8481009a115427186ad08911dae2f18090814302840e9408181022e62063c081018d1da60408c5e859702041654191810206423b3c08114f51d960408b3e8b6302042d84761810221c23aec08119351d4604089028e77020455341d18102074239cc08116f51cae040891c8e4f02043ef4725810230ba0e7c081039d1c8e0408b9c8dff020437f470f81022ffa362c0810d891bde0408bd08d97020458d46c781022d0a35bc08116951ace0408ad88d6302044ab46a781022afa0e9c08103a51a8e0408a968ce3020445c43fd81020ff2303c0810d4d17be04086b08b330204391456381021caa2a3c0810d6d12e604086ca8967020436340878102021a233c0810e49112604086b2887302045b244318102269a217c081113110b62188671085a21d432b86550cb2189c00a8017148200fc217853c886310e443a86590c7a11243e0846708620942233c6710c4e107c29e444993f610b221cc233085910c61b084b8885b21d432b86550cb2189c2168015002e0034520839f0a8210be5db8250885b189c2e787268857293400a8017001a02e21ffc173021d07fe25981fe87f708cc46543f98bd60b3430643f78d2e22cc1ca839705be17bc2be868e85f311240f78010810b08cc1244081955a02142338833010210e4415408185f2020404287c907ee205404183f9085e208a1fcc467106613bc2a343f781021f241198431085a10ac55c83db1346182217cc46710660be41fb8823010a10c421586090b4a16ec3d8842f0b810fde4158467106616cc5558085810a15d441540858ade02043e480830af62052041c23307950206233883307f60fe41fb8085010602042b183ff102a1664555857515520f2c11789d90f6116662b1881507fe119c41983fb07f20fdc0428083010216942d98aa903e707cc024892a85f3119c41982f90c6e151e2a3883685f31bdc3e4849108b20fec1fc83f7010a020c040889f0d460be4021873915520edc26284bb08e6181c08680f90a421c3c17e8229122216642a1473988ce20cc21cc43108561f1217cc6a30dee1f24248845906fa205417c88370e720e9c21c473988e6043407c84c509761c3c30382fd0b010be623382f88def11642b183ff102a09fc2c2c37d0b091a8e2b7857b06fa205221cc42d08560f6a217c42f085a10e2350c2f50496171a348caab1631063e1b0818e870712641c144fd83d21a4226bc4fd09ad1a7627e86a08a2313f4351444f89fa113a225c4fd089513ee27e84fa89f313f427c40118a2200420f5c1eb002107be0f7801083b7076c00841dd83ba004225ec4bd0021143e2878010897712ec00841ed83da0042248c4910021125e24b801089431284008444988920042284c5090021141e283801089e313c400844ef89de0042262c4c50021132e26580108993132400841e383c60042266c4cd002114362868010893b127400844c7898e004234ac69500211a6634c801083cf079c008469b8d36004224dc49b002118662e4892a87a7173c1e94467898e119a303c017002a003438745c784fe0df404945638ac615ec556801107fe2aac303882b0b821ec42dd85c68c0f16cc2e3c4c71065170611780b68ac716942bd8aaa8a8f10bc218859288f7046c240443988f6185c21c43ff87fe119e556801083f7127c0fd43ff88ce145428e86110c32)) (q (ReplayFast.packedGroup 6 0x5ba1fbcb55076e1ee42d98bc886f70ee4086847280bf00b43d3837b034a225424d87b5024e1ef434784d909e214241fb809b00be1dbc08d866b0c2611f202fc85500bd0fde34586210b4609e450841dd83ba17c41ca41a5805a1e9c09387bd004a1eac47d87a905f6003c65984b7034a13e21bdc02d0f4e049c660802d0f4e049c2ec85a50f7a103c2ca868b0d1e18941bd849b0c750dee01287ab09f20694007885c824f00943d588b30ca6306425f8a430b2e062c09383f6831718dc22c863311560ee40868af6824f00943d58375069222cc25f86531832290c2cd8d050f520bcc2ca84c70f6a10543448625131e267c3b7402d804a1eac09387bd09a61e2c01682eb10ee036c072876f0612127c1058063033605342d081111009049e01682eb0612082c33785a50b6620d43dc402d824e1efc016828b0b1e1ef41758309041623ec335866f0f5218f42d285b30f7201243be86330a860dec181884c805b1ebc01287ab024e1efc30286990882163c3de8573167a1634335866f12f213fc01686110c8616e40c5878b10ca16640e184b28c0b163c3de87af0ae62cf4175830910ee009c09387bf004a1eac33588fb0cde18f432187a90b6616e42b1846706e21afc38a83b10b1a04bc016878b0c0a1ec442389348b1b163c3de87af0cde16cc175830910ee009c2dc8b3d0cd6190c233871507621dbc072858d09921e2a2c6c57310ee037c1758309004e16344d28133197e0c922c7c7af024e1efc01287ab09a61a5c329878b0af6131c2c7860590ee038407482eb06120094220897909fe070c0da84d90c0a18dc3da882b03ee091439c86a48c0b1a3434483490bc6287430682450dfd163e25f84cf1486131c32980250f561a5c145831d10661a22093c9d70f7a0bac01287ab024e12fc26384d3099e290c0a1878b0caa1ed443b80e508b2124c06d876f161a0c240b4875500c61ea40cd809b029a302409283010e5d049e17587af061221dc09380db13ae1ef426384d302861e2c3da80e508b21dbc24a8a95156205422c5c1c3036a1bfa093c8770416275c3de82eb098e05a43d48127097e20ea093c1430f6a11643d784d30ae21e2c25f84cf01ca2adc521876f09b212542fa8127024a05b42c5458d8b6615d44b0458b981a1cba012c58b004a1ef4264876a8b1700943de858195e619bc335858b0c8610e42dc86b6880f163c2c643dd813a0b5c0e68447080e32aa1c4c865048a0d4c4344339957a05ee1aa832280db045c0c684e5032d009619c80250ede22dc25f84c7099e19cc0e58a4312f2251c3d74025804a1e9c08284d30f16131c0e289790f5e127c1494025818e22dc38e82eb0e9a0d5c1aa83530f7e1a540e2830b07162dfc07482d70966218436186df00da00940bd43398f7215d445b874d0f520e04269878b0ea21e9c17d84bf098e133c34e81c5148605044bc85870f5e22e41c4850510c21404302833909b21ed422c8637092616041ee889e91731d343d487b90cb2134c3c587510f4e12fc2678a430b0e131c0e28141116e0e0434e82fb06920cfc2cf850510c214042238b4709b227fc3da48b78e9a1ea432c86750e9a1ea4269878b0cb212fc41d87b90ea21e9c17d8c191486166c4578c5c8ea31d445c3838d06aa1ce2426c3c10e5d1d363a6883791f61ef23f0c105102d1d3626388830e3b134c3c541838aea15bc04187b8816726343d340318f4e042c18d87a7122a2132016c02d03c203fc3a6814b024e04440a884c109a2290c018880906921c72016c1e101fe1d340a5811102a2068426084d1148600b4018c0310f4d00b6404834903060e4c26880b300591d360f0849f093a12543d784d3098213443de8a430f6a050c3df865b11f61ea41b8839305921f84220857b0c1a189441b40798e9a051a016c02d00f11e860d287a08a9f320c1f1c6f30891067e1588579033e29641f183db009e153c36648b18a460c0431948ad8092094416d48ab85fa28d2453c57b17d91dae3b4878a8a77110430482a907c22dd402886b9010e047c5f245398b4a14ec29c876b0c1122861458090913314c455d85150be50fee29582fb07f60c5a42ac0db020a215244ac4c50976290a438c9430f6921ae0b4887a8c831904321846685ef0bdc61348498c1621243044867823626e242ec86f0f51215643b87a690a710b43a2484d96d61e9a425c7ad0bd229d40ca860b0c120a9c424c0ab0dfd211e1e387b4895f1a5c25748458d2e30621ecc5150bd22cac29883d90c111a8612786a0907f148c3fc483b8b9230d241bca2109fd0fd61fa8493008d20d62c18b3a815f08bc0578be0866702242d14025804a1402196c32d0c2a0cca419c4d9156d20ae2aa899d0a3a1a92250c1ed0941209e0f6849d02a11c8e07981030e8d106602e888e882b12ac27c41eb883210541ed41db83d6076c04d461788ba0e8a1eec3c513210ebe11f83ad822226e2073c6ad0e450286413878d05d60c24415876d0236209c3c689b903ee20241b4836702862b9c05080e70d8e082c06d83ad027a013c1ee8794875b050c415876d0236209c3c6880913720da41b38ae70142036c07381f718921c5c06f86a90de2091c1d686c7041604dc05483af17b60f7624d83dd0f3e131c5b387a287bb160c56743af89020f7433c87951626126c2b3856b159e1e7a1d6c3ad0902) (ReplayFast.packedGroup 6 0x177e14185de8bb70a0c2ed407380e6003a139c273001d0b86170800e853b0a74007429b8536003a03ac075001d01c6038800e8ba7174c00745d58baa003a14cc299001d0a7e14f800e8ba31744007422d845a003a10fc21f001d08de11b800e845708ac00742e585ca003a2e2c659067d02ce33d80b302b116c62e28bc70c8116361a4828f0775076612c85a103b225b40a3444d80ae209a019cc7500650b1e16381b6883b0bac1848b530616083462485b10cdd03161b080c48023004420e844c84f304940a5427795ca003a0e8c58d001d004e26984bf099e131c32c827700260c040e8801684ef116424a82790eaa11cc04a83bb04ee018c586814d024a0e7a13cc0db020a040c07988770e91025604a81d90c5109de24a84fb0136025422c85f5024a2574445833d185209e400683a0831b18d40f4827700be06bc34d870f031a25e4410418d85422be426784bf12f214140c68a490b0e3162137c26f001d09de32c830104ee1d8a02fc05f0cf51c3e34b82bc8e07096412d806300891bf615882b314391b9e0ca88dc83f7160c0fd4297852e003a02cc27f07060df4031824f0d4201642fd46e1873e11ca12ac647155d08e611c8105076e0994406825516aa165c2a146df91aa236c35b83c1073d0a2614485bd02ae0cd2361c76d02361e6a35fc14f019605420a2c841107a1fdc0a2842d0d3619d2132c62d161a09922f0c5e1001d1ade08289ad0dfa11ca343c4d30f3d069628a85e91656219422283c9034a1c7c38d87030ece1824305844705b119fe435830a8ca7305c33e823f0eb5175e5f98aea836706cc3ba42cf8252175c38782cf0891054e16a81528c7316942dd85430c0708e400741b393ae1e1c0d984d314761db20e8c27b18c506ce26387870c7e180c0d9835703a219fa301c3590c0506ce263878703660e1c1ad87648367131c3c381b30ec9184e12a800e8c0b2f6457545f18bfe18ca1aec35d143a0aac19641f183e222ca102c49f0f122dbc3d241f18cb20dc434b884507d20814312888b097e07c22ecc2d306fe26143b642a98c1e0aa4304422f8b0608bc5c1419787c22dcc1ed418d89ca0da455e818d150a065a2cec4bd1361089e113800e8b2f2fdc318845d08b6108c31c458f802e003400a83a085eb0bd41d2458d885a233a292c22f001d146e2dd860a84d7146c13544f98af6276a271c3c70c22184c4fa855489c32d4c6678ca70e5513761798361126512a61e3873516be046c12182450ef504661e38c89170a2d1c08c4337873e150215ec3370c6a0dcc67c427d92be09f415e80a4833f067c3d1864512aa1e7a0cfc79f033e10863c683f791be22bc5b889750e7d0cde3e48396833f067c3d286970ca625c415fc00f17e602620cfc19f098d07f622c83f6833f0d84050864b05e6067c3b6882f0f1a2edc4978a1d117629c4540809712e213742f388d7066e07f415f419f81421e6c1b0864b05e62894012892f064222ec04b8113047e178c2f384210f2a067c1d583a91025129e3c083b0894b013c1f080a90279114e229861d094e312a08cc3c71896120422981190ce11286248889e88fb129427f445f894e13fa222c4dd161d10060dd81cd09650fde24886d4864b06d40e1844885b70bfc20642b585da192c65b42ad85aa24fa149c223107d09a643b87d084c3050c3bf41a58bd20f2438f871b034a24a430580ab087e151c1b486ca834b16ac2de8ae3161e119a062c64b05d624bc19882690cfe29c418480c50952084c370418b82861f320c1c24d04b105e632582da82a71114307412d8cc2117a003c69b03da001a059c2e7077501b631380890cea30642ed405f89c2001a018c56f0bd2289430a86c90646248c340402d849a0982012c1b906d201b2007c0250f5600b43d3800f0f5e00c405987bd09a61e2c096816f11661dbc3df815300bd05be0df897882a711640828495158e31aa096c4410af600943d585a50ce6141430781af05920e72059c12d0c8a02cc3d4412d805a1e9c00787af00621104096876f132e1e2c4aa87b90466225c10388aa8167003c3d78031088200b43d3812d0ede265c059878a825b23ec3cb87a88063003c3d7802d0f4e00943d58895098e1ef433589d70c7a19143df87a906e20bec01880250f561a6429287b110e104ae22e84590259049e08284a08063263c3b7400f801e1efc018849b0926017e0a187b48063003c01687a700621efc0a187b508b20dec46f88af0e5d00c601884c70f7900c601687a70062003c3df863f0cd216cc31d87b8801f00b43d3800f0ede127c4c780318c620dec455400f801e049c3d4400f806200943d5805f0d2e1ef434c802d0f4e02cc007878b02a606fc4d581790f72036c1494031804a1eac02f86970f7a1a6459e8b53005a124c3da811b00621e2c0df8b33125a1414271899f064a0abc5244127804a1eac02f8697106d017e01687a7024e1ef401287ab00be0dc4508405f805a1e9c09387bd056a00b43d381270f7a00943d5805f0c6e11642498cf503161a342ce84f314861b9c2688473020a10040be82ad0a4632f202fc02d0f4e049c3de80250f560694264805f0c46117434688bf001e284202fc0250f56069401687a7112a017c2fb87b70b3a167c2648525081e060c24d81270f7a0dec45586330d0e0be404d83f7020a03e409581ad18ba))))) (q (q (q (ReplayFast.packedGroup 6 0x15ac5e685330a621e3410b83a711ea161c159825d0f36124c112430f893e2ca2159c1af03961f843b6425d8a0a140420984db0f09089622c863708e6036c082876d03962b820e3c16701521e7c651883082f714cc2988217041e2e320b3c80702ce19bc0b380a90b661e7a0b3c78d0f46059c3c887d30f1e08942eb87f3098e0c3c3b687a304ba0f5c00d80a90f3e15ac3c88389056605ec0e38cac861f059c00d80a90f3e1e443e9878f044a175c3f984c704ba2bd458683a7076612fc4778a3f04161eaa0bdc79105d61e6c0bd80a90f3e1db436181cb0fd210bc09e42b38f46097400d80a90f3e15ac3c887d30f1e19641c482eb0c6e124c1ee88f508e60ce429483a70772112439f88ef017e2df212ec01b0f220bac3ca8043088209743cd863705661db45008c28856711040e5850484bb1e5400d80a90f3e15ac3c883890a2a05ec5ed845317de32241d4881115ad059e06d88890f1e059c3d188eb04161ed404c4167815232d43cf40a98152059c06d825d0b4a17443d182b317221e32159c0a904ba17443d185a510de1ea43c7425d815209743c782b30f521e32159c9e102cd097612e879102ce036c05482f306960c8c29282b311121e32159c105021a057c361846905fa148c3c08ab30c6e18ca12ec16701521e94159825d01421e343cd860308b2150c3d483b708de1b543c7425d8f4a09743c842b38f4a059c3c8852302be1e3412ec25d0f1e02a43d287f516f107d610e816b800603aa0b3c79103ea1e343e9878f015208a461b80c70f4a0d244f680a90cbe1e2c11486650a4a006c038873f10760f043be86210c5e11cc2bf85110a1901c6181833f068209bc0b58167013610dc00c8071053d08a629287a30ba215c43d588f483eb02a41fd878f11f61e8c33d87970ba221cc39f862f107502a63c880a90f1a07d4442885b0f1d07d63c880a90f1a0acc00d80db020a057c3b681f50452072c41f813f02721e542b9804d009e0e2421842b3898e1a82054c9d90f46131c3c882d3003615bc05482b30c1902a63c885d90036110405442b38f2204a42ec82b30b5616f442c82d30716062400d856f0bd618042008ad70e2614ac0fd8795032e0bc622f847d0a960bac30e42b380361e44169856f13b21e8c26385d913b602a60fd879480371e441fb878d11a20d0c00d820b0426083410a879f016e094402483cb0b4a25343ca873f017e1ab416988590af60e2c307860b031202a4159844880371e3400d82ef97021e7a00dc78d10f61e3c1b787a30cb20c2417882ef05d20c3c23087450c2e006c4a8812f0bb2131a1a1c3f70f1a17c443d878f06c61e8c2eb84c701320d0c34e43638c7a1e7c1fb878d0be20d8a31ec3f70f1a17c443d878f11a62e5c3d145f1841618f42f887a28c7b0fdc3c6855f0f3e18f43c987908baf175c5ab463d88c21e441fb878d11ae18f445c48d7841617c62f888c88f2708444d582e90616031c1c6835506ae1e4c09484490de62df412382f68c7b1e8c1128549013117c6468804904a217042af87bd129a1e9c2d287a3147e185c49d866910de1e9431e878f051617c2469c7f506860262468c79107ee1e3445c879107ee23443d2828b0496128c46984590a9a1a82469c3f70f1a0a2c5c088790f3e082c1e583d1082123463c6825d0f1e203c25148cf908a128c0afc10501f204340af8c7291971164066422f85c208ba464c9ab0f3d229e1b8865f0d321edc34688a713e10fa61b8869907d11a864ec87a28bf7093c03186a1070617ea463c9d70f49229e278843488c30a2c13f87a507cf02843cd423584fe19641f3823504461cfc18184610e890f9e128804904fe157405b83a70b920f9c1e2837d114e1e52456c0a10f3609fc32588ad033d22e63e9878e916f155409048ab969a25e244bc103128a2c342398c5507860a7a2f0c2270bc12256086883b0c5e1e5a439c2ff01f21e5a08ac11501ba04e2087c66f0b6219aa01ac035021d05ee08f817a84e309c404d4855802e2152438cc1917b212f4526486d8c0617442a1486b820a308a434c2e1073921762e687b290ab0054006883382be1d3a32ac10518e5175e2e6809888531954419423990e610a2007c239001d0a0e2eb800e83e30a0c0f8422f845e003a13ec28304f902be057800e909b2ba4007406d850601b2423cbe1001d2116618800e8213042400740fb81f6003a403c807001d1016202800e9077291400742dd85ba003a3fac7f5001d06760ce800e86870d0c00747298e52003a41bca7d001d05c60b8800e8e431c8400740198032003a2e0c5c1001d147e28f800e88d311a4007455b8ab6003a251c4a3001d20ce5f9800e835706ac007482f9332003a1f4c28307d120a6673800e819f033c007481393c6003a406c28317592016650800e8f93279c00747bf998e003a3dec9df001d1ee65fc800e8f6b307c00747af98ae003a2afc55f001d1926324800e8f5724dc00747a994be003a3d3c829001d0196032800e8f2f25ec007478b942a003a3c0ca91001d1dee4df800e8edf2e84007476b90da003a3adc283177510de21b800e8e9b28340074435886a003a397ca0f001d1cae4b4800e8e3b247c007467b921a003a320c8d1001d17d6474800e80df01bc007427184e2003a03dc28300f509d613a800e8bbb0a0c2ee45cd8b9a003a2e5c5cb001d) (q (ReplayFast.packedGroup 6 0xd1419e81a715bd090607f801a8213061c40440138212004c3c487e50fae089643b81e781ca05fa084c7e50fae0bac084830a80430bac18681bf027e0084188811304221aa40b786bb0a0a111c02941e3885e04ea0cfc1c916ea04fa084c0130f121f943eb80e50036078c42b841d033e200408488fb0fd9078e3f287d700261e24060c0e50409004e060822503c61f943eb885700260bac18488770416036c4fb81e70cd619143ce8a8f0fd9079e3f287d70182215c175830903ce1a7c120822503c621dc06d814b022226e40fb8013089a009c398866b017e1a942d8866e848303044d5885683cf030442b801303ce08d63b4817e844b004c24e41f1876e1b44079845d15e9078e06088570026078c0f687de83b3126413f85fa8183131c009c0c110a207c442b87e50fae0bac0ec84d300362dfc43b830901d2082c10687050d5a1aa441084410af6004c3f6818d0c1e16f42d584670c9e0a220c6c2cd05aa0a1435384b302aa0cb2009c0c110a21f943eb82eb03b207c442b822509a6006c184820b0e0a20842bd887701d22dfc10686b50e2e1ab439e80db031a004c164839306920eec114c05d00f1004e22087e50fae183c30685bd0b561bf42f983b100262fbc421422590020b4c4c2820589a6006a0ecc0c110a207c442b84d30036076440087f5135d07662af85d10a4a134c170829f053215c40ea80af137906665798448818307c442b87e50fae0bac44681990fca1f5c17582e10616036c184820b0432084406081d9040a018c0a683af04b107663f287d705d60c2c18482190422030400d82e110422dfc35486f103b20d24558874c83b30bac1848211041615d42958809143a044411f81d90e06012c12389a50a5e0822060c12f02e6204c4a88349018220220f8c6651436067c0f3c8010cde23ec2dd87290fd9067e5a98129071a2bcc59e8b511805066634e82dc82ff132400d40cd81ca006a04cc4cd003500e60f3801a806b1e1c4208c930fd5006e21080990f3e006c0cf878f006a1db401c8b8105c21ca4050874d03da18d450d826f0cbe22d419e878b0c4a0c0c45f873f0d26015c11682c504b102861a4837107760e3c4048a1b022205fa01cc01b006a1db404c819f0f1e1c3c3d280a100261e6a01ac0990f3e00d417587e8806b006c04c819f0f1e00d41a48371019a1e9405082eb0b1a1e6c23084590922262431f8830806b066401a8038819b066400d8099033e1e3c3cf857507020d241b883bb0f4a0274050802504aa0574175858d143a20243cd81110226116406687950882071c2da867104821d820ccc09905dd00e600d8099033e1e3c19e82750f3e26ac47a4035825e006c04c819f0f1e0c1c3cf81f10c620c0c180833b0e7e08942638b8105c208b414c8297080600d401c816d08e606642868398844b02643cf8b81003602640cf878f06020c0c39f833b05c208b414c8297084e12c451f864909ad07c600d8099033e1e3c3cf81f10c3e11845e7833f04ea23d404c88c883e304bc45480990f3e07c45c0801b0132067c3c782250f4a02843cd84590922122425b88bf098a10da112c01b0d3215fc15941f1803602640cf878f0f3e07c43d2865f095e26ac3d142098dfa182c15282a7143907c609788a9003602640cf878f0f3e15d41c08677014200943d0879b08b2123c24483c509262cac3ca844117021cd40e385b30f46196423241c784121bfc307417f893a28c2054c3a714aa14e204cc0a90f46026405487a302fe1d5c3ca417f803602a43d1842d0b92161c0bf81c703e21e3c45987a50bd222b20f8c0a90f4610b40bf85870b92071c00d84c703e21e9450185e9046a1e6a0e3c01b098e15ec22086090c1a16f416a82cd0cea1a5c3d2844514a22b5c59081890d0105fe05487a3003623d4290876f0f4a074434d85d1070214941708229105e17043ab829f0f1e17a42b787950fde29c45408441013a1bfc30640a9891a006c4ec82e10a4a089405485a5053209bc3db88c70d3227c2054c25d0ade2764112801b070202a434c817e815309742b789d900360e04054817f8f4a18fc42540a984ba2764112801b0cbe0dc43d8879b01521e544a1876d03da1d32054c01b076e126c0e3847301b602a40d5876d0d8605fa12ec2e30f4a18fc02482e504ba0ce438483e686730bf417f873f047a081a12ec2e30f4a1e3412e8bc505ca0ce4318845b08ba071c390879886730b8c3d2863f00921184458863306061cfc336883a85cb08944bf878d04ba198433184c5147d0b8e112801b08c20acc246425d84ba1e3a159c69907d2197c1f588a684bb21ec437820b0e75089646382250f2a2764159857b0b4a110430485e309f2097400d848d080a174c51f8d070a560e041b889590f360f44171825100922282171c4410c120aa42f28bef165a008c5ba84a70dfe288c17142b393b2006c24682e104ba199415985c1053e0a6416088c70cbe0dc4038873f084a135c2558c010d250ace55282730602322c3b182e5053109764ec8524844b276429289ed1069071e316845b08ba178439f883b0ba6172c51f40a981521e341db80db020603cc444873f0f1e178413985f882cf0bf441640a9876e127c08288fd0d6d006e3c880a90f3e071c3d281671612006a0e3c16701521e7c2db879101521e7c0b381c71946006c2bb87950a2a) (ReplayFast.packedGroup 6 0x63c0508787109e210427682eb10f2267c08d87e904220d9c4dc800519d1028642780a70ffe0bac43b888d0612036c170820b02d21fac39481e71082050c0f680a10725079e1708459092a1d5404a809b13f2060a0c7c3d7109e029c3ff82eb10ee223418480db041605a43f5818f0f0e264c4208459092a1d5404a809b0f920f0c239418f909e0bac184821110ee14545f484ed16fa1abc354818f1082267c1e3811b094a1a8a0c7c0e5031e1a8c0bf81c9088614120c7c47505d614545f4875d009e079c0ae8bd307521b12053c0a71876029c102838109de203c0d18381031e1f041a88881098d08ee230818e83ff1164586841b0b0a08ec13f85ff05ea07fa278c4ef0fa1063e2678b57097e173421540b9831e2112053c0a711be22bc0af8bbd017113760858314850f1f1420d418f8f16057a053c94b06ae13c440f884f070e029c279810507062a1422484b30de61be40c78c150fd5063e60b84dd012e063c1218591050e09b2279c3870f0e221c06644f186ae0e1c0d784f10fc21e1c0e5817e89e306bc0de87e10f0d13be1ab80c689bf043c1ee842e89b7043c1ee84a089af0a2c21243a389761274082800d002e00541d186e089ab08cc2ef822a89a7041463a8c5516510dce1ba8373013500ce082803289a32154526446f87d60fa44d8441b919611bc2c2406b8b8601ac1d4841a899b0f3449a44cb83c20e72264c5250f4e1ef452784bf0a4a1e9c3de8a4f0faa13242518049129a21fc13f87cd0ed2050c0bf44c98faa14943d387bd149e18fc512835b06b21d941b144c387021ebc0d1c461098d00a626c811109bd007e014801f069d05b613a840f0f720cfc0d1816c898316942dd85250a7d074e12281d2896f2fbc3fb43f387e60fb4030844e868b09cc132816506890a96152860c89630f0c39544af8a921eca0d4c8cb0b0a06a422ec4bf08b912362f184d9085d122e42e86748913122c237c1a908b91196232846e8907178c210447d82c61ee2163c42f058e109a237c36f1499075e07e8a6282e705cc26b407b82e601ea03bc17300ed05b60b9816c8037075c00d406f80de006a0c0c181003501ce039801a820f041c00d41e583ca006a0f0c1e1003503de07b801a81eb03d400d40fd81fa006a03ac075003511a6268801a88cb135400d416582ca006a0b0c1610035058e0b1801a88c319dc34e445f8cee286a22ec67709f5113633b85fc80271a4c009442f8d12004a213c68d00251096345801288431a3c009441789e2004a209c69900250c7618e8012881313d400944058bee004a1bbc37700250de61bc801286eb0dd4009437386e6004a201c4f30025100627b8012864f0c9c009437186e2004a1fbc68300250fd6342801287e31a5c009428b8516004a1f5c65d00250fa632d801287bb18dc00943918cbe004a1c7c49311450a262d58288870b0bac293438386ce2b6a1b5c42d10e102be17080ae869f15ec4d2400f893e003a1a6c023082d0b3e31288028557198c630414d8cc20532151c22b07b909961808720833b10240ce409f8a420e3a00ec09f003908ee13f8382844b0aac5fd41f184ca07c2100c60d0c1611042dd881e83eb0c24337820b040106661768065059e0c2c18486d30dd6009c0fa415b871a066207fc12f032220ea066c1bd02fd01961128877110e0d240e5837f019a01941c080e5003608ec26985110a4a14044bc84d9103e29fc3fc40cd9a1a132406689d480cb01945c0806506fe01944ec84c7109d01965b7801b09920d340ad8b6f0036072c443838b06920b2407f87e700ca291c2608737045a01cc14b829f0b36108c4d840ff8546056c4278b5316de03fc00d415b82b608921a6cb6f0036132411dc23b00250a8e097808a8323174c2e58854811712fc04584d30036131c15180e503210a8e3e987728117134c2678855098e006c0e282750b9a0e2c1c382c906920a8c19e8437011605b219ac69500250cce13a8296859703a40708760857b14742a942a385361cbc14c803700ed039e013820d06a60384073426987c6091a100c5a5104507e60d4814e82b7072c1c381cb06aa0504276838510f1053613a8332821f13bc00940ff81fe21ec0b986450596332408786a501be2222087c34d069e0bb400181f9066a056c3718201097103fe32282a280b3127c02c40c393ae01fe3e882eb025e0e04009870f057a213c34c810f02e6078407f88171036244c43b830916a6009c59e8b5107fa181c25386ed0e161ae436789a501d6012c0288003018601e403f807d043a303c1b5410f8e1e213c087812b91f61f9a087c70f109e0af434c801b0fa20dc4095881b12f221dc5bf81af01d2043c3a6412b857a1f44387884f093e018c175826901b6205c3aa814d03360e4431a812b061227641378b0d041617d21d6c3ad02990f9e4d28441031a0ec42de860e87bb0b8414b43b398121d7a1d7c3f507e10e3e2e5883a86df130c00d43638982006a140c64105c20a0414b43438c4618b43258652867703e408687468673147461640c98ac2032413f83d0865b145c2d7853286230b245b4404d809a1d72177c2df0725051e02b8151028e120c5a442e5803208b414b42e393b21ffa16ec9d90fa9042e085801a859b11642498bf685670edc25d85e0850b1b9c64f425d8852132c2ce41a780ba1afc5f541a18342))) (q (ReplayFast.packedGroup 6 0x15d44b1876904160cca21bc5e3002510d65c08036877f09dc3f543a384ae0d4404d4377898e0da601b89ab0ffd0d164328670867b2e0463f4335935600da114cb530595088626283a281cf131c3c340c3863a168a03fc391068900de0738221006e213c3e8807f173e030c3c140e7806e213c03f80e70ff607141df40e780fe08843e880e716de1e0a073c221006e213c11480c301cd08a6114803713b2213a114c2210fa208a43fd82e110ee1fec209807f04421f4406d80e50f06230424e839b0eaa0dca114c037109e1da403f40e7806e213c61b87fa80ff08843e88037109e039c03f841d0f05058601c841306e20e5a03fc0e700fe1fec0bf803709c2213a095c34904520dca073c12b01ce088427840e781ce1f9c11087d1025606640bf40e782560e441a2836308d2039c0b042e586921d32095c037109e275c01b884f02561fec234846f06e21e2c1b1816084bb0e741cb8375086905864d8843704ea1cdc19e807302c20b92073c3490442031c3e8407f806e213c11080c2806f081401b87fb044201fc16987d10716031c43b80e710f101fe01b87fb040a01fc1bb80370ff6088403f84cf0fa208140e2838b059221e425f820b0c9226c203fc665006e1fec053833504b900de11087d100fe0fc434d8687006e2dbc3c182eb028620f422c849508fe0c2201bc68704421f445b7807f0d360fc43c18143107a00dc3f38bb700b2116424a86d4806f01fc1f8869b0f06050c41e82e10d0e116424a84cf006e128c02c827f103619cc55b889709b227bc39b403785c20e042b785e900620d241b483670e9a21240f486350b4a09bc01b434586020d1203fc2210fa2131c03f820516de1e0c02f87e7028620f4241847b0b9a175425f89b080ff01fc3c182210fa2137e17589b5040901fe110807e88f71d6423d4483825e08843e882ed08ea125422c887b08ff21dc1058027041a036c07086a9152a025436c85a1111e048223dc47b099e26c223dc6570ce9115601c874c88871364241443d83ca026a110c8af11be08844ba8736887307bc582437985ce0dca1bbc8830fcd088611882210e6d0d5e1a483570171095e1c8837904ad0d461c8837706a1095e0b08340806f0a6c14c803700ed094e23d8770836f104c0f6805d06e60e6c2d082df04ae094c20b84210afa06dc47c83e787d2109a1e4c62f12d60f0a199c0fd0635034629580a7069215dc068878700ca1f54077c34b01730e4405c40d18ad6145407783d7008615dc29580a7069204bc199899d078e0d2c1aa831f04860e4405c847f0faa115443c8be910ee2df44a88449130a110c06843338692029c42083dd06960e4405c87d5092a30a443c8cf309b210041058b21003207141e4877700e60ccc47a43c986920d2c1ab83910f150f0e17f8a4a80d710f403543538ec2055c3278330819b043c21340a3825e028c17e82ff1066033417d863106a6131c26784bf040a00342c38ced12f21f741bd85050926111c21f87e302822d1c2804353819a028c17d84df07160d2c335866f0c8628f421c434b86961faa066c1cb019903fe2ca85da814703fc05183c312ed028e10280a281ff028c07f82d3114a081207fc0a300ca13ac10281bd0c56133c312862f07ce0d241a9835706aa131c25f808f12f2140443080ff001a112426c87d10b0e1c6c0098b470bc60c741e48c84814701943ea80a309d613ce47d87c089d70c0c18087488147028c0bf80650ed21f52051c0650faa137c1a98357147a0b7431781cb12622d4c54c80a30fa20d8c07f40a38b5a1b942cc86710e6630f40518b5909d5137e4bb888702fd0f9e1c381cb098d0f963fb80650f990f0e032834b0f810d76024828b1046177418e83e90122137c1e842f5903e0bd45fa87fe85eb1f54175881f01ee2dbc3c382f50fd621ec1858b7f003e0d744b8820d0d6a271c35686a90e2e1ae44bc83e7038601421aec2eb0616007c5bf8979036a070c0ba835d0e72112435286db0a3a090c45b42f585ea207a1a8c26f067d0bd63ea82eb088203dc17a887707f2007c0708309064b0834356832512f10bd6170872908be0dc445542b18ff2148447a425f909e207c1e5820b0466063e43c87d481ef15bc2ba884f0092159c2bd881f01ee020c3ea82eb0526253424d861712da2fda07bc57b103e15d4427856f0092159c07b85c7108207c43c3818f0466150412f814307ca0a2c049418f8faa330c0a1828b0a6a0c7408e40f78af6207c2ba884f03e21e1c2b7857b103e15d44278567031e1e1c125823f00920f2c4a682330eee1f5407b82cd10ce21020c7c56f0aea213c1e5823316de1f52016c02d0c6906160c78c150faa04bc1c082c905c20b7c2d08635030a0e5c40b845f103e0e442bd82010bc61bf40f381611116004c26c881483cf21dc07080e910f20834356808f0891063e06d80f110ee1f520b4c349058503c646f8c808143213c05380a110f20bac3ff821505c2082c18580db02d21e1c07280f082c701bc03983bb0f161ddc18181630ea503c610a830b05c203c422f817e81e30e741ca81e506920eec07887ea82d3207c3ff8b8300c6093c413813382860692050c2eb0612063c0b48475109e08641eb80a10f0e13b410886b50e3e0f34354830b01ca05fc39a80250d461b1c50e832302ba0ac4099867d07be191c37b416987ae) (q (ReplayFast.packedGroup 6 0x328c40f41a784420f7424a8c290806134c20f817282fb069c08ac037022a00dc2b58125000a08841f888750b6e2f3c02287c708822504105860f0592096c131823f00ba26741b9817d0f99078e54a8c5504c5049601b85150b6e15a4092898104162c9c18740d38222034a0d3c00507e221d433a88df084610cc457840d0bb5049601b8bcf024a068665187d482fb0f7400280370a2a109421385e30802154c2d0823f0e050496002803704422f3c2b485b700c6145424f8149041604940238531074e0fbc0b684cf089d05b60f481a6824b21d4002806307ba116458681410e06080c3a48125119905061ee887507e20b9c2d08373028105264c08036822b2f3c4d587d481fb07841f8839706f2132a002c221006e001407e8149022a1fc419e816f0ee904560a480fd000a088401b82e302da0a2c2ba85b707ae0cf43ba81bf17021f0c0be87f710c2217c08a8bf102f6038c393417d88b2124c1be82cf095d05b61eb817102da1dd20b8c5150aea16dc0df853110c20ab40bd834d01ba04fa0b6cbcf18fd052607e8005132a08820a0c401084d03f610280fc823f1eec0f140fd806e001411080fd023e328c1bf8786823f00dc2ba80050b6e1ffc5ca87c3021620341c882fb06320ae410582310c2e10e207ec005006e16dc08f8b8105a60b7407e8141182a260c3f5414188de00da08fc0370ffe2e5463f40d3847e0ca2020c34d0a610016002822105ee010443a80371106052426780d302da08ac0a0811f0ee50506207817115da099420640d3899e1d4444181c502821dc43e080d302db12fc26840d3814621d42c385cd04ea1ee40b686750b8a034c1fb83f502de05f43e3838f07c905263a88883038a050426781570f8205240ab81c510ea103c2c385cd04ea099433a89790f8e127c0be847b07ba116458684eb081a17141fa89ee82fb071442f886318c9055e1158892829312fc26b8a4e823f028c18940d987ba01cc116829d053e167c00c8401085d02ee206830308f9001617b80370442001405d81bf10c215d4020887500421f0c06c87d905e6047c3fb84a914562fc408a824301c6086c5c688f0823f08ac1ee845912f21fc4249837b1662062206cc7c304562bb417d816d0f6502ee1108005008200dc05d82f70fee0a2c0108bf10f86036c11583190c5e0ba4515823f09d20c743d940bb8442001401b8041040a06fc22c812f00421f0c11589790fe2124c1bd817d031100860728020800b010411080370eea0bdc06c80050a2a31f43e1857505d6219405d87d910f62dfc10c821116fa1c040ab8531023e2e3421f860f011e0b6208fc51508a615442f286f6817715d428a886518fa1f0c23a804710ea199419584cf023e1fc424f80630176169c2da87b3097e023c13a8265168e06846278346817714544a0853104160e9c1f784bf089e02ec3248a4c823f0bac28a857508a62fbc2a8855517d20ea42f2824307fa1acc328861c800b1dd463e87c302921f64176857510f22dfc10c821116fa001439e86f502ae08240a6824713720c8408f86a71092070c44c88611719055e2d385b50a5a1d9c3598bfc829b1104104860f0c12091c29d85f3137211dc20340d98eea0bdc0208c7d0f8600dc2ba87f707ba116424a82eb06a214544328b61048603643ec887b10ee086406d80e108e62df43d983a70df6161c298826d0b6a1d9c0ab814c81b300dc24a845900820364081822d161a11cc25887b281b321d42678c7d0f860bac24a845907ba036462782650f1614a420183490471036624a845908e612fc3d983a704ca23bc3a5820b01b2006432443518eea1fdc24a845918fa1f0c02c87f102921f6443d887716fe086410880db0d6a271c239871f0d720e9c266414982921eca17bc2050081053632787ca829317340a6404184420da4020814900ca1f540e5835682930da411080370082072c05180650b6624c4288847f10de1f041c8807f04ae0e8c1a88019044200dc17b8bb30292082c38642f78aea16cc14580d10f8e258c1278061113903462208b21091a1822020c369044200dc19a878700821d4444187d50fd608ac56840418f0e075c12087d510f221dc3e980c7071a2bcc094820b043208443f5844912a201fc37980bf05ee1ddc123807300ae034402083b9103d13de66d88fb0ee50c8e1b184d0839f0a7c14c806f00e60754626418985722ec418c418785d608240e78189030e0c8a045c08b0ee1135e00a886a887310e4299414d863a053221cc5130a2a0a2c31941dd882610e41b981dc864f0c9c26b41dd88260e5c0ee8509084103fe33a8c1901fd08962ba80368443088420982250f9d0f8e21c8372819b0f74066439985c20e62198c41307360b2419840fb85c203ea198c5a1082e10842f1851a865f1aac3e0426790de1dca0f7c1ef093a069a112c22106e6104c21c41dd83ba0e5a0aac32f0662099c112815507c50e6601c839889eb0a2c1f4831d084913c61f583e91535097620981ed04b90dde2098371035508862638377044213c44c3817e89e30ddc110806509e21f54051847f037a0d5e1c38357069508861108405866a1e1a110c4f5093a041463a8a9502a208840ed850f0a120fa420288bd085d13d61bb803709e21f543a8817e89e308d41bb4483919e0d5c1e38b5a88ff042c402447b8f9a20dc46a8bbe88df) (ReplayFast.packedGroup 6 0x29c3ff8461006e16dc0148b3500da089422086090bce0aa430782ad00d6050c012875b0d9a116413f83db18b60ea43ec8a51117500a6059802900d6001401d881f01e21fac32582f306c2049c073899f144a03b442040b3800a029c3ff803b898e00a60358005014e089401b85b7028602fc01d881f08be21040598787034a00941be82ad01fe00a40df87eb15f221840ac8b390d220d245ee825514a102ce03580050286210422f803d0166045c3f5403b826e01ac002814311be04d40028225006e00ec105820f042e0c6c06d8ab5023e05262f68bdc807700dc2db894111be001411280370b6e09fc55a80250a660ab42898519007605240d487dc8293305c5408268826f01ac46a812f000a050c46f84330e5a1d1c0ec81490416045c08040bf800a050c0538225006e1ffc3f880bf0fed01ae09b814d0faa001405387c300d6131a0a7ca5118ce2d3c281406b800a089422080370b6e18242f382a9055a2cd40a187cd00d61dc401286cd07b60ea452884fe80d7116401b85b7000a2cd413f8441044a182415683d7028e09040318b8f00d6153459c83650f81053601b82150b6e2d0209bc435026e04ee26387d4826f00dc09b8b810f8d04de0028143014e089401b84350faa1f3405fc1a5035100f6285849903b200f405f4135915e0cec63c411991be22bc562872c822f00141b08a61000903c60788c14822b237c55a8433115e195430b839f0636050c2398495184103b61be802986c222ec49783430051034e5b7878681a324ec00240b586c6106a058c5990d4502261ee83eb0806109a03ec10b14c5018e07981030e91015e1cd834906e6017412c80d3029d00861b8874c800b00dc4d580570042001400bc0f114c5003611582e10ef60e741b88373033a02c405a82a30b360a02002c057000a0884031807d037e0fc42148875183225e4282843b097e005c00680150b1e2094434877b14c60e7c1b9846d016a0fba03ec3f10405018e08a8ab48043046403e80370faa0884010800500ae0464170807d006e1f54110878705d6022410582190422089403180d1103e11045bf8b7d0d521cf436c86f101da0c840908349029a1d9c3a681af10bd03b612386fd0549018e08c87d50442001402b82e100c601f2068c24f1705018e03182f4814b20ac090406380c6127c12c823f10ee036c1d640898232063a03ec03702321f5411080a50f0e089403e80890882034408b89b91012339411f82af069225e40dc813711ea151c1f080ed14ed045e22081310a09034617587e911d61eec06889b910123394157854e81a3084408d81130d521c6428283cd026a0f82044c81f049e03444dc823f011223d203ec1190faa00dc052878704420bac3f48005044a015c17083810a2a219403e83d709520114420845902a2082c108813b01be045c5be8ce502aa1b1c0b8c6e7164104ee09581c9086204ec48c89b882a30f741eb80430882145443282eb0fd223ac06f813d1372090c35681550a0904f60888131134101f628a886505d61fa443c8211023e037c5be86a90d76045c0aa8151027a01f40294155839206e410d817c822f045c0988150823f04ac0e48431023d054617587e9042232b4363412b827232b421840a580ae001408c87d5048204aa044c28b01120c7405240ed85160fa4044831d01da004c1e28cc482570784095874c8233015c0028221006e0fc443a8429057e133c25f8a4f02320084141411980ae001408ac3f110d21dec0f4837281c70d24147837281bb0b842654057806e038c1128119022a088402b8ca30f0e06fc06e8979103d03762db82ad037e21841eb80dd01a3044408d88cb1081015e002811501a200dc0718221044a276402b4147892a315454a809502a216840c18634817f018c127817102a1015e2db828b020a00b440f84410552182430785e3059202fc18b82490c560f0c02b81830c6a202c0a38375002502fe10585590a6e0cb429980bf0756066a016c24f102e18d416f802c8233034401b80e30b6e19bc07fc10b10f9038e06881150516001411083f110ea19d4211806d01fe176c212842f06ea10543fe870905fa2b1420640d1886a00dc0d0843503f204541458005044200dc1f88875044a16dc08c8771037e218415680d10f8e055406ec139027a038c06e805302f61aec28c86a882ab044408d88cb0f9904662db887507e20a2c02f832f05e60ab408c844101a2182415481b50bc6151c2128743069217cc190864d02a904663e3849f023107e621a82050faa069e65180368037006c21e419b8a321d020b8c19b0b4200b2004c0090206202a08cc87507e20a2c031805902da0dcc19384270c6a07e404d4115806e069c08a82210232328c0b88786823300dc08c81a70b6e19bc2db8941041629b2101c20305ce16841b9801b072d086e17986a70eb9080e1ca82030739069e43a800502320fc460c8675006e088408a85db034e2ad40b8c1bf12f205c2101c1e506e5069e46f81a7062a2ef416d41a781ea041c2064119806e04645e783350fa905f63588c450965046643a800507e200dc2b581150a2a08841028b810ee206fc2db8171088201ac06882ad0c1e0f7408c87cc824b2dbc3bc4115806e15ac0be8115024a010c11085b7040611044a0820b0c1e0b24381823f133a0ccc65181a71081080e01b817d024a)))) (q (q (ReplayFast.packedGroup 6 0x25f40004113929a0002088c5cb0001040e2e4800081db150400040df8446000206ec0050439034600283b0819b174c00040bf8b9e000205ac3bd000102ce1e08000815714f400040a78a7e0002050c5430001027e2a28000812f148c000408584660002041c3b5000100f61db80008053160c000401d803a00a43ea80530f0d00a6014801d00a600f202cc001020a235436f8ccd0636125411e874680a70004082804904a22534119808505720cda01ec001010600040248251129a08cc5d4824b0caa334a014c01d0ee20b7402780290002170425d884c80530b7401e828b0051013e0008bc30b8100f6000828b03e60f2c24f85cb109a089c1f580630b2d007600e803d0fa901060008049008100f6000804904a225341198541078611c418b4037800221cc085867b0eee027c08e401d803a00dc000804904a208cc2a08471007901364bc87f0809721bc16887d8807b00040248251129a08cc0c480a3063100de09787c311f60b743e08001009209444a684c90b82128c3a4828b0556064201ac0010216333430188730f2e00d43228207073e18e433340358002042c1fd8873199a1f6c04f846901b9007600e8033006a104c01b803d0002020c0248251046601062a083bd06b900f6209800c806f0004209828b009209444a684c110de1f041c8837109d6033421386330f9a13642288a2c806b00d44ec802c806b00040b787c7076e276428f40338002012412884c1127500b60008ac70f52236c47d8b02803b00740bf800105160124016896704a2253401287c107220dc427583410c660cfc0b2861704f6088c473402d800201f401483b70a3d00760bf8143178a007403e87cd04fe00a600087c70b82147c2bd84410151007600081f3079602d42e985cb00390096000810b1185007626a87cc800b14ac000c001000a00cc0534001806a000419a87ff004a00743ec4025817e00a411d8004800302fc0028037014200a40a180010a2a15ac0124001806a00dc050801d00021aaa00ec00505d600a433f4001800200dc00280bf044a00f40a1812f014200a42518723005a007440c403d860e02fc00280a1005200dc22c849504fe013436a81470d56040c07984a3074201aa01ac00118fe0004014815700820b8401e8034808b1254029403d800a17a400080bf02861f3424a8459014200a401b81a507ae025c59a804503c60cbc2d2804f00c500d6014800102ae001405f8143066a1f543e68459014200dc01e805904fe051c22080630a9a00d4197804b171e0d8412a814c80a7018c4ee8748809f09cc10f8298809b02fc00280a1006e07fc076832e808300dc2bc856b017e00140a1803c800302fc0028037005208940a180a100021454012c5e9034a219422086e90b1625e2000c0bf009a001401b8001009e08940a1877f014206a43bc801d88820a145c7801d0b4e1d9c0a6871b0d7a0f3404783db0756014200ec0bf088200140a180290c1202cc0e34001809a028405f8225037e039409f8139131600dc43080df000200740cf85150081007605f80a1037e0894072813f0272262c01b8001004a285a000c0bf000a02844308af9006e00a42d387670bde181c35e86e30d82023c2828abd00a600740008176809f00142df80bf000a00dc05081bf01ca0bac186813915f21fa4089857510c202aa026ccd901a204440958127017e02840df8029000a298c46f876b04ee036c1748b03027e0d84027804c8257001405f814301be00a405f800514c6237c08c81a90675044605f80a101a204440b78127806e15ac0028133017d044600280bf02861f340d480df0f8d02ce2f380b281bf02840b780be81a300a419a80170fa9028610281110142034406f41118142049c06fc005014e1ffa059cb750299028610280a0804b00dc10c8211000a02fc2ba8029004a082409580b31092037c22386a90a061bc433c8d0881bb0d8c52040a1806e0cd40a887d5000a03742b580a081bb037401b833502a21f5400280bf05d61fa40a1884108b209fc0a487eb0c960d8404b8c17125e22ec076815d0dfa044408984d9103e070424785790a3207dc1e2853308ae07ac0aa414980520b840a887d5000a02fc01b8025028621041c080f111ea052413a881f0aea11044bc829b039216940e341558b12119a0a8c029002d053e2d2829e81bb081406e414d817e110401b83e1069e0f341d4881c81bb03742024149817e02d400240dd817e00a4002845f01b904ee2348363139104de24f8495103104d61b78a4e807b1f3401e87c6824f16cc01b411f846e041c18c40f180ea03c208bc2e10e9a0d241dd8419143902ae01b8211000a2df435487610ece179c12a8a730c1202ac3514115858600c442040bf866a00a405f813b098e005a05fc0370aea02fa078cba302c502fe00284c7014100ce31f803280db057c3a5406b895a00ee2448484806b092c38e403392aa00da014c1a700520f5c0358005006601b401d80f10fd60d840fe803480db131c01dc03b005200140358115006e16dc2208225000a183c16486090bce02fc156806d0286009458b814e806700ec01483d700d6045c0f6849d0065045e002806b025e045201dc005014e00ec26387fe817f00141128149006d02ce25984490d521bcc1238bae80db001411280370b6e0f6201dc06b000a029c63e80050366) (q (ReplayFast.packedGroup 6 0x1f544fd824081232764014822d027e08640b186210c4e18bc1b18ca8811b03c414f40898d362d5c041c4bd025501ee34d81d080c70bfc07a880480b3041c5ae4053845a0ba430a8257074619a400c806f029d01265e287d48083047409988df05fe00bc1cf403f83b230640f1813480771b9c1af8109164100ce041809e803b078c232400b8daa1f02002c005098e0104029800b00660014053803f07a20a2c00e81d90092067408981830122092c18e861703f201640aa8191017e00ec25a4059897e001201fc033051600140ec80410092125422c8157007e04143fe81670dc100fe0208005009200cc14584bf092a11640ab81d90e12002c00e803b099e12d4081831d0b4601240ce818f04f900ee332830106060a444ca874a806700142638005001606742308189097e078c215400b800a131c0058033000a0fc4145801d03b20104024805303e20674089805f01fa0f440c4809300f6024422582c509fa0c741b9809b096a102421340338016010424a845902ae001423a805907e20a2c00e81d903e2067402f80fd0312112c03d84fd06e6022427a84b480170014263800b000a007402081f100760bac03181030066050c40c87e3018a0ad4185817512f100ce0ce804100a60764024827f0e1200cc18280df007d018e01d89fb016d00ce02080f3092a09fc019403b8082014c0c58123007500fe2b0824b089a0aec12d403b84fe010424a819d00a6012405b818f015600fc031803393de025422e400b800a131c005804100be19cc024819d02260764020818f015612fc235839f02aa05b418183b280170104024849504fe1164046815700150076110800480170104024849504fe159401d40058016001400e80b305d60a2c02088790066082c0ed80b5049a066a019c049033a044c02081f1093a0a2c43c830b0416036c05a80c901da15841e88279073d0016005828b006600741758004818703340888a9a81670074059800b019e1fac3e980c30ffd033e00580ce81670354059408d88b60aac04681570815035600580c3019e01240ce824f10de16043ec40cf851601240ce8113045a081c25180cf05560e7a061c28b008201240ce8113045a0b84067826304b6116c1f5805d049a092c3198373013618d420580d701aa10240d640a783e20102027c9670fb101060278041098e0434061828b02961de4220857b10f2082c053414b80920674089819f03fa06a43a7410d89be030e14580c303b201240ce8113010a02dc0bd810302aa116c231810c8187052c11087c7088215ec1458049033a044c05380df0c2e1d240fc84eb031209f409181d9009212fc0618014829705f404281f3024712fc09540f787e20742054c223043a052c1184041809e048c3c3801d00ca0bac3ff80a90166224402040b3845a02ca054c123003a0bac027828b000b001440f80f708822244053c19d009202a2002c3d70009013e02780a7098d05960858318814f013c053820b028621e406f80850092067408981d90e921f3413f8709060605e43e040a7809e05ec0ce8049014e040c25f8154829708ec1cf84710cf5048e3328032819306741458049016a0242020c41302fa067402040b38092067425d80ce80670074175819d03e9002e00e800b006613bc3ff404f803a002c0d980650ffe27ec027400b803a002c019816513f627840ce84bb02fa07b424e82eb0092069c07680b302aa16544fb80c90296096c3bb81230b41059600e81431082125413f8287103e03dc22089e1092a11642398a5700d502d60ce8049016e03b42ca80b50bb9033e076816302a9002e00e800b0f0e2dbc175889102fa05fc40f80f70092050c220884104fe0674054c0b7015203b2005cbc50015013e49d85a5016d002e027822d003a1e1c005825113161fac024819d0226087c1038777019e059418182ab0c361c2444581691081002e0be800a811b198c0ff400b801606741708163033a03242ad808d08990946103819d02c60d8c0aa410d82ce0e7a036c10d00d906de0aa84d1019a0282036c0f900d900060db8000849f1304000424986da0002123c3c9000109061588000800b001412f423f898600020ccc005033107d60fa8000815302a4000423d912a000211dc873000107c60f8800084730dac0004237859a0002119c2b30001059e0b38000846321b4000422f8f7e0002116c5250001089e3ab8000844b08bc0004145800a0512007c00f0001088e2e880008443157c00041d183a200020cbc005032d087e2e08000843b20ec00042198f4e000210bc7af00010856309800084232fdc000420f8c0a0002103c51f000102be057800083ff22c400041fd852600020fdc847000107e6429800083e707cc00041f7800a129a0f1cbd9000107662168000838f1fe400041c1800a1a920d4c6190001069e4118000834b07ec00041a1800a0e120cfc3d3000106761288000833714d400040b7816e0002024c049000106461ea8000831f0f3c00041898ada00020c1c411000105f61e5800082f715740004177905200020b2cc8b0001033e067800082c71ef4000415f8c7600020aecb8b00010566621800082af25140004155907200020a8c94700010536600800082931e0400041478ae2000209fc8f3000100be017800082732bfc000413391860002095ca6b0001049e5148000823b) (ReplayFast.packedGroup 6 0x8b45db81170fd5008600980048037002c004801b00422f14263884080431dfc5b78005070205143d6834908a9006e0058009003605fc5e28b6f01cd006e00282e1045a006c004807b0ade17a4005801500860e042488459098a275c3c380e513161fac5d1811506ce06c41a488490f16169414f80710eee053414a401b801205fa009c63f0025002e004800b005e0122005c00500121f3403d87d50c7e002c0f6801280170014004807b0faa18fc00a8043144a29d41a484d9092211642508487056e187c45483410015004e1728a248013006c0098009004603dc07e83f100be0114175830b16fe0c2406d80e9041a271c38880f701fa11041f8805f00a2008401d803e80a30d2438383728043001422083f10ade00843f183c700aa065a022c00505d615bc00a87dd061603a4070826b10f2083435686a9031a011430785bd0512193c16540458d5a10fc22386a706a500fe002856f07f2079a011c01b00260fc443b80c1041d0026002801b00260fc400a87c7007e020c02f87c1025e110407b856f04d60fe4034837506e6027402e81e900121f345f78b2d078e008c4e5805103ee1ae443081b5010d00261f8805f0f820bcc2d08009092a011406f805680d3001400a87c708820fc401087cd17de2cb41e38023139607dc02ac005088215bc0f588610622183a010c3f103b20f740a0842707361364643401380360084009801500aa0184035805513b201cc3f5837100d101ce0028015025e222443c801f041a2adc26c8073078e30e44a84073800a010c42083dd185101a60f081850725018600284410ade0bd45a88b3d16a619ac04785050c2206d43388b85165d015600a881f13b2005411682e111f61f7433783710b4a01843a640138042006c00280150ade0e04034801300aa11041fc80730f0e16ec5a88b3d16a60ab40c381710ce101ce00280150ade010c20e84a910820f7403a80730fd501d6002841d0ade12a442082eb08820fe44448a9d0612007c10686c708b204f46724073800a15bc22083f907020cac282800505d606e40e486b110121d740988c7080d300142b782f500d22d443358b3d16a6023c4bc8611036a0d12009c2e1045a01dc0098075053e01cc037837280eb044409d407380ea1dcc1c8807280eb23ec3c34013800a1104170822d0ade00541c0801306e602740f2806f053e1694066860f05522adc22586ff017a06e40c9889a8027001422082e1045a15bc04884a910820f7400985a5018618241f58403086d004e00283dd053e0a6403780750582025c2788012812f100c200827115350246002844105c208b42b788fb095202443f183dd012e169406681110c122adc52085e309b20fac0094097800a0f7414f829900de01d4160809700260fa41f58a40812f100c20082711481024600284410ade0e041c880730b4a13e410486090bc62adc26c86e700261bfc312809d074501ce3c582e1045a0a7c038807304920e7c0504077802a207c47d87dd06e20b8400a839100ee03340888363104901de3c5822d053e01c4039872c8043006c3ea80150f8e11044ec88fb0a0a1f040d7802080d70014170822d03c21d341b9805d00de09640ea829680d3207c5cf877880c30a64137863480ab207c20e87788037006c030806b002a01dc10280050ade04bc175814310ee03a407083090112083409b88190d5200c435d86a300aa111c16a8069038602b203bc0050446081426782e1045a07ec0a3829900ee0754057406b802a1f1c0c5806b011b00142b98089800a17a42228441166a18341fc85bd0b560b5405886ca80d7001422c849502ae081400a80430446133c170822d00d607ec093807708e21d52030c01b00c20224002856f0bd200545db808d024a21e42208cdd16690236002856f0bd200541c084cf05c208b425f808d088225e430683830b15023641286490fb9022600a87c7010705bc3b84061840a006e0ef801b000a00544eb82f48037001422f801500c20b84116801b103e2cd45db85a5011a1faa00dc005045a0b842f4856f07021eb42c9834909ca06ac00d82a1109216940c0829e80c300142b785e9178a080440f8b3505d60a34184402f811202543e04015800a0694017801480b707640418674802b131c00a402f808200ba023c223015208ec11e8248805f0054017822715d500be0178015040a330c11384bf17bd00be00a802f040a06fc0238b6f0f99011e22c823707ba124c598402f802a00bc13084df031500be1138029007a124c25f84cf0b1e0fca00ac005034a010404d8015008e00bc4ec825c808f025c00ac041000a029c02389d7005e1314209849b097600f4048802903fa05641f6806100b6141c1b98617084208441ff80150b2a0542053c02f13ae126c26284bb0826136c08783dd05f2163c1b983e6805f07c4020802f014e1e1c42087d519860242053c029012200bc01e80a70ee20bac184866f0416169404f40a7800a00f40df8b9f132e1f3421d811b11360eba017c02f013600a4123849302bd026e04880d30fa900be017849308b20dec11b80f9049202140e3402f846e024401489d7005e0f741ff80cb071e12ac0b989d90065025e5e28224812b2edc0024093845a00a401e809e808300a40428041023a18bc076406380c618bc04b811f074900ce1168029019a00ca048c0250122))) (q (q (ReplayFast.packedGroup 6 0xfe42de85ab0e4a112400882f10ac5000e00a800f040a1f54006812910f221dc0ad80270da61bac075800303410056000800f040a1ffa007c9d9000e005c00a8019038a0414007884511f625e43ee4019800e00040828c15140d005e00a801709c201f200bc0070002041460a804f03ad00564ec8581000e00143328013034a018400080130f86003459e8b5116a6158c36b86ef10ee068400f816a802700040038005034a1fc2008c7150d7a004401580d0802300341ef893504262382006c12f000d002e1ee889e800f001c00980e713b2004c003800b001a1da40734007802a00340de896f000a001c0238013002e006c40f80110086136c420800d0906006200dc00d0ed2005200cc7eb0696324a00ac00d014613740034013801a004c4ca8015000e011c3c38013001a004447d88810ee60d2405c4015802600344ca800d000e011c0098931038a00441c3834901dd004e0098015040a1e1a00ac9d90015004e006837f0017001c085800d0456011c4028037014613da003c013002a001c006899500260814005401393b2001e0038013002b131c005401380261da400640078026003400a800b0446022c00c8093000d00665fa800c802b0034009893117ea1de401e866f0b4a08b4014809e80270814005801302fd002e00587868027004c3b8800d16a22cf404086eb0da600440cc877300a60c2c184802702d60372009c001040a144400980070002001400681cb16421364032856f002223ec25487c107ca0e441ee8021058d004e000822d006600a40b18322801b0004009800d002a0b8a00bc001045600f425d849b046608540368acb036d004e00280010026011c3ff856f001a1dd4008801700861fc426d87f7000a0f1c08d8b5f16b612942408245032a23ec3584017800200cc01e84bb042a293200ac0010022231411c401380021dd400b817f001b00043ba800d000206fc5b787c300820132006c0010eea00640068085002600743ff85bb0029004e00082050a21003600680128033000410287ff0032018c01a40198002006c10287ff0a22000400287f1045a1dd42b7801111f612a43ec83e507220f7401082c7080610040bb8019039d008603f83910222036405d401b800208b401e8029013e0d8c0bb401580960bec0b24011800206cc0088015130e00040028011002a2f143ff856f0366006c02087f10112131a00dc9870002005e5b787c2802b000400881b3002a06f400b801b000a011c53c83be8037001431f87ad07160d641ad866905ae16a42dc8b530ce1005e0008005002206cc00a81bd00ca29e458e87c1047e002c3b2835b0f59005600a80050002011c3ff87ad069202543ec884500da05243c5812d18f5005600087c3036600444c587d9002a002c0d18216802b00040d987c3173e00460128010802708140054011800206cc10289d700150036000841d0f85002e00087d500ca1ffa003c0010f8e01943f84001800e0004004c0851125001e00381dd00022ad4005800700120fc40b78202801300240058441132e03fc0004009800e0024209800113b20032004c011088223ec0008009132e2764591400980120002008c8fb0029001e0038005000202140978bb70201001e00380010022025400981d90d3612f433a815d02710056000801502ba1f72008c00b011a0042009c00102ba02543f54011801600440028223000208ac00a82e1039e05bc55a40118002001c00b400b8002005408c40098266016408e400793b200b4000c009000e002c00980110692001400081ed004500460f68413002a256c1cd85a1082e127400840138012001c00987d50826016a009c0090016001c00d8005002a010c017802100260dca010c0050ade0082017c005000207b420982e107360d24011c87701b601e200dc41300360f8c00280150f8e15cc010c1ed0661006e20980fb09e5004e26d81ee8017002400980e700362dbc005401b800a002400980e7002a001c021809900461f5440f87eb0ae6006c43c84ed0426083426d86ad1082086c1e3811b0949006e0048007002a004c07380990faa207c01182eb0fd62a7400d84130731006e002838106920dcc0718321013a074c5d54013800a15bc00a8009000e010c005801316a22cf426d812516de1dfc43b8879078e0ce41144013800a002c2b780150012001c00985bb12ce19a401081530046006c3b940238012058200dc0050c2a0c24109875d09c6006a010c01502c21f72009c005001200e40058015000e104c021837703560b8411682eb06920dcc037829f0b4a099c437899f0025002e00280150012001c20980430f8e1dc426d87cd078e046c5ad825300162f8a00dc0050086004e26d87e280170d2422140078012001c0058013000a15bc2f4801500421a6c02f801b000a2edc3ee4021800a17a440f801b878e2f8c364831f0aad004e004800b178a00140f6807b002600840114013800a004c3ea400b800e002400d800b000a17a40738005002a21dc08d80e517c6026440f401b978a001400a8007001201ec2f4801b01ce019c40f401b800a001c00585e90c7e29d42738b3d16a2119c37580050342090c15e400b800a17a400a87c700ce1dc2003c0050012002c00d81ed005e2edc3f18031178a001c4204031845a045a017c005092e07b443b803101b60d2417786288047) (ReplayFast.packedGroup 3 0x8d43ea40018002002e00184c68003000400587c30ffe004c59e8b5116a6119c36d86eb16c6001400682eb13b221dc0d080e901c2090c052400b82fe000e00380090006002c0e2896f0016000c007800d000a2dfc0e2856f07160b5c1c382a705d621e45798877004e070425c824306721b744dc812108f21402007c007000a000c00581c5034a25e43e3400b8002000c3e18013001600145bf856f08820fe443b887901d20c92005c007000a00040d28043001e1ffc0ec80130882122c3d9846109fe08bc26c83a708d6002c25b4003840a0014003801500060b4c2b7800f0faa06941c5881f0376073422089db0c1a)) (q (ReplayFast.packedGroup 1 0x1400681a5008600042b780030712003c43c8877004e004440f84ef018e136c1aa8841078e0ce461c86a912a22e1c25940118002000c11a400f8006) (ReplayFast.packedGroup 0 0x10012001a000c00b000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471839 : (runProg 6 (evenMask 217) (s2471839,get4 s2471839 0) p2471839).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H4 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h3 h27 h28 h30 h33 h44 h56 h58 h59 h60 h64 h84 h92 h94 h106 h110 h122
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u46 := (R u110 Z2329 110)
  have u120 := (R u56 Z2859 56)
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
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2471839 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4078,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u65 Z849 65),(R u101 Z1890 101),(R u56 Z2862 56)⟩,⟨(R u7 Z306 7),(R Z1075 u69 69),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z480,(R u121 Z1279 121),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3547⟩,⟨(R u110 Z693 110),Z1606,(R u84 Z2683 84),Z3953⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4113,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u84 Z892 84),(R u101 Z1938 101),(R u121 Z2936 121)⟩,⟨(R u7 Z339 7),Z1129,Z2267,(R (R Z3315 u120 120) u124 124)⟩,⟨(R Z515 u3 3),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u121 Z2519 121),Z3661⟩,⟨(R u71 Z742 71),(R u101 (R u65 Z1698 65) 101),(R u101 Z2745 101),Z3975⟩⟩,⟨⟨⟨Z87,Z4145,Z87,Z87⟩,(R u27 Z928 27),(R u56 Z2028 56),(R u57 Z3110 57)⟩,⟨(R u1 Z389 1),(R u71 Z1171 71),(R u110 (R u106 Z2362 106) 110),Z3372⟩,⟨Z577,(R Z1496 u94 94),(R Z2591 u122 122),Z3824⟩,⟨Z772,(R u106 Z1758 106),Z2771,Z4018⟩⟩,⟨⟨(R u84 Z186 84),(R (R u84 Z1021 84) u92 92),(R u121 Z2106 121),(R u121 Z3149 121)⟩,⟨Z446,(R u84 Z1219 84),Z2388,Z3445⟩,⟨Z628,(R u27 Z1566 27),Z2644,Z3924⟩,⟨Z796,(R (R Z1843 u44 44) u164 164),(R Z2805 u120 120),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4088,(R u65 Z21 65),(R u65 Z21 65)⟩,Z859,(R u101 Z1896 101),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨(R u71 Z319 71),Z1083,Z2219,Z3258⟩,⟨(R u106 Z484 106),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u110 Z2465 110),Z3610⟩,⟨(R u7 Z713 7),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u37 Z2703 37),Z3959⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4119,(R u1 Z44 1),(R u1 Z44 1)⟩,Z899,Z1958,(R u121 Z2940 121)⟩,⟨(R u7 Z343 7),(R u7 Z1139 7),(R u37 Z2291 37),Z3319⟩,⟨(R Z540 u91 91),(R (R (R u27 Z1367 27) u59 59) u155 155),(R u121 Z2532 121),Z3668⟩,⟨(R u71 Z749 71),Z1724,(R u56 Z2755 56),Z4001⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4151,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u84 Z944 84),Z2055,(R u57 Z3117 57)⟩,⟨(R Z410 u137 137),Z1182,(R u110 (R u106 Z2368 106) 110),Z3385⟩,⟨Z594,Z1553,Z2604,Z3868⟩,⟨Z776,(R (R Z1787 u3 3) u33 33),Z2784,Z4023⟩⟩,⟨⟨Z261,Z1028,(R u106 Z2152 106),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z457,Z1235,Z2406,Z3489⟩,⟨Z641,(R u27 Z1572 27),(R u56 Z2648 56),Z3936⟩,⟨Z801,Z1856,(R u56 Z2811 56),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4100,(R u65 Z26 65),(R u65 Z26 65)⟩,Z873,(R u101 (R Z1904 u69 69) 101),(R u57 Z2923 57)⟩,⟨(R u71 Z327 71),Z1109,(R u106 Z2250 106),Z3262⟩,⟨Z493,Z1322,Z2486,Z3632⟩,⟨(R u7 Z722 7),Z1652,(R u37 Z2716 37),Z3965⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4123,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u84 Z904 84),(R u37 (R u7 Z1974 7) 37),(R u121 Z2944 121)⟩,⟨(R u71 Z362 71),(R u7 Z1148 7),(R u110 (R u101 Z2311 101) 110),Z3324⟩,⟨Z547,(R (R Z1470 u30 30) u157 157),(R (R Z2562 u58 58) u178 178),Z3706⟩,⟨Z759,(R (R Z1737 u33 33) u42 42),Z2762,Z4006⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z4157,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,(R u84 Z1003 84),Z2064,Z3129⟩,⟨(R u65 Z422 65),Z1196,(R u110 (R u106 Z2373 106) 110),Z3413⟩,⟨(R Z598 u92 92),Z1557,(R (R Z2615 u59 59) u179 179),Z3902⟩,⟨Z780,Z1813,Z2797,Z4028⟩⟩,⟨⟨Z289,Z1053,(R u110 (R u106 Z2161 106) 110),(R u110 Z3192 110)⟩,⟨Z469,(R u57 Z1245 57),Z2418,Z3500⟩,⟨(R Z651 u69 69),Z1583,(R u56 Z2653 56),Z3942⟩,⟨Z806,Z1867,Z2824,Z4067⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4106,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z884,(R u37 Z1911 37),(R u57 Z2927 57)⟩,⟨(R u71 Z332 71),(R Z1124 u94 94),Z2258,Z3300⟩,⟨Z500,(R (R Z1339 u94 94) u122 122),(R u57 Z2497 57),Z3644⟩,⟨(R u71 Z733 71),(R Z1656 u94 94),(R u101 Z2734 101),Z3970⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4131,(R u65 Z68 65),(R u65 Z68 65)⟩,Z908,(R u101 (R u71 Z2000 71) 101),(R u121 Z3039 121)⟩,⟨(R u71 Z368 71),(R u71 Z1163 71),(R u101 Z2322 101),Z3351⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1487,Z2573,Z3757⟩,⟨Z765,(R u106 Z1753 106),(R u56 Z2767 56),Z4011⟩⟩,⟨⟨Z182,(R (R u84 Z1017 84) u92 92),(R u121 (R u106 Z2093 106) 121),(R u121 Z3138 121)⟩,⟨Z436,(R Z1203 u20 20),Z2382,Z3424⟩,⟨Z609,Z1562,Z2630,Z3914⟩,⟨Z790,Z1819,(R Z2801 u120 120),Z4050⟩⟩,⟨⟨(R Z296 u69 69),Z1064,Z2188,Z3231⟩,⟨(R u106 Z476 106),(R u57 Z1253 57),Z2430,Z3519⟩,⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z1595,(R u60 Z2661 60),Z3948⟩,⟨(R u1 Z817 1),(R u37 Z1879 37),Z2850,Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4080,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u65 Z851 65),(R u101 Z1891 101),(R u56 Z2863 56)⟩,⟨(R u7 Z315 7),Z1076,Z2203,Z3244⟩,⟨(R u106 Z481 106),(R u121 Z1280 121),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3551⟩,⟨(R Z699 u94 94),Z1614,(R u84 Z2689 84),Z3954⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4116,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u84 Z894 84),(R u110 (R u101 Z1939 101) 110),(R u121 Z2937 121)⟩,⟨(R u7 Z340 7),(R u7 Z1132 7),(R Z2274 u124 124),(R (R Z3316 u120 120) u124 124)⟩,⟨Z520,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u121 Z2523 121),Z3663⟩,⟨(R u71 Z745 71),(R u101 (R u65 Z1703 65) 101),Z2748,Z3978⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4146,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u27 Z932 27),Z2029,(R u57 Z3111 57)⟩,⟨(R u1 Z392 1),(R u71 Z1172 71),(R u110 Z2365 110),Z3373⟩,⟨Z579,(R Z1497 u94 94),(R Z2592 u122 122),Z3825⟩,⟨Z773,Z1761,Z2772,Z4019⟩⟩,⟨⟨(R u84 Z187 84),(R (R u84 Z1022 84) u92 92),(R u121 Z2109 121),(R u121 Z3150 121)⟩,⟨Z451,(R u84 Z1220 84),Z2389,Z3446⟩,⟨Z631,Z1568,Z2645,Z3926⟩,⟨Z797,(R (R Z1844 u44 44) u164 164),Z2806,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4090,(R u65 Z22 65),(R u65 Z22 65)⟩,Z864,(R u101 Z1898 101),(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨(R u71 Z320 71),Z1088,Z2220,Z3259⟩,⟨(R u106 Z485 106),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2471,Z3611⟩,⟨(R u7 Z714 7),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u37 Z2708 37),Z3961⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4120,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u84 Z901 84),(R u37 (R u7 Z1962 7) 37),(R u121 Z2941 121)⟩,⟨(R u7 Z344 7),(R u7 Z1141 7),(R u110 (R u101 Z2304 101) 110),Z3321⟩,⟨(R Z543 u91 91),Z1447,Z2541,Z3670⟩,⟨(R u71 Z751 71),Z1728,(R u56 Z2757 56),Z4002⟩⟩,⟨⟨⟨Z141,Z4152,Z141,Z141⟩,(R u84 Z947 84),(R Z2058 u120 120),(R u57 Z3118 57)⟩,⟨(R u65 Z415 65),Z1184,(R u110 Z2369 110),Z3386⟩,⟨(R Z595 u92 92),(R u27 Z1554 27),Z2606,Z3871⟩,⟨Z777,(R (R Z1788 u3 3) u33 33),Z2786,Z4024⟩⟩,⟨⟨Z267,Z1032,(R u110 (R u106 Z2154 106) 110),(R (R (R (R (R Z3181 u30 30) u46 46) u58 58) u64 64) u190 190)⟩,⟨(R Z462 u42 42),(R u57 (R u27 Z1239 27) 57),Z2408,Z3491⟩,⟨Z644,Z1577,(R u60 Z2649 60),Z3938⟩,⟨Z802,Z1864,(R u56 Z2813 56),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4102,(R u65 Z31 65),(R u65 Z31 65)⟩,Z881,(R u37 Z1906 37),(R u57 Z2924 57)⟩,⟨(R u71 Z328 71),Z1112,(R u106 Z2251 106),Z3263⟩,⟨(R u27 Z496 27),(R (R (R Z1336 u92 92) u94 94) u122 122),Z2488,Z3633⟩,⟨(R u7 Z723 7),(R (R Z1653 u92 92) u94 94),(R Z2722 u181 181),Z3967⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4128,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u84 Z905 84),(R u101 (R u71 Z1988 71) 101),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u71 Z363 71),(R u7 Z1149 7),(R u101 Z2313 101),Z3325⟩,⟨Z548,(R (R Z1471 u30 30) u157 157),(R (R Z2563 u58 58) u178 178),Z3752⟩,⟨Z761,(R u106 Z1749 106),(R u56 Z2764 56),Z4007⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z4160,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,(R u84 Z1008 84),(R u57 Z2076 57),(R u121 Z3132 121)⟩,⟨(R u65 Z424 65),(R u56 Z1197 56),(R u110 (R u106 Z2374 106) 110),Z3415⟩,⟨Z599,(R u27 Z1558 27),(R (R Z2616 u59 59) u179 179),Z3904⟩,⟨Z782,Z1814,Z2798,Z4029⟩⟩,⟨⟨Z290,Z1054,(R (R u106 Z2167 106) u122 122),(R u110 Z3198 110)⟩,⟨(R u106 Z470 106),(R u57 (R u27 Z1248 27) 57),Z2420,Z3501⟩,⟨Z652,Z1588,(R u60 Z2655 60),Z3944⟩,⟨Z808,Z1868,Z2832,Z4068⟩⟩⟩,⟨⟨⟨⟨Z35,Z4108,Z35,Z35⟩,(R Z885 u20 20),(R (R Z1931 u46 46) u166 166),(R u57 Z2928 57)⟩,⟨(R u71 (R Z333 u69 69) 71),(R Z1126 u94 94),(R u106 Z2260 106),Z3306⟩,⟨(R u27 Z503 27),(R (R (R Z1340 u92 92) u94 94) u122 122),(R u57 Z2499 57),Z3645⟩,⟨(R u71 Z736 71),(R Z1657 u92 92),(R u101 Z2736 101),Z3972⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4140,(R u65 Z69 65),(R u65 Z69 65)⟩,Z909,Z2011,(R (R Z3050 u91 91) u124 124)⟩,⟨(R u71 Z370 71),(R u71 Z1165 71),(R u110 (R u106 Z2356 106) 110),Z3352⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1490,Z2579,Z3813⟩,⟨Z768,Z1754,(R u56 Z2768 56),Z4012⟩⟩,⟨⟨(R u84 Z183 84),(R (R u84 Z1018 84) u92 92),(R u121 (R u106 Z2096 106) 121),(R u121 Z3142 121)⟩,⟨Z440,(R u84 Z1209 84),Z2383,Z3425⟩,⟨(R Z621 u5 5),Z1563,Z2641,Z3916⟩,⟨Z791,(R (R Z1839 u44 44) u164 164),(R Z2802 u120 120),Z4052⟩⟩,⟨⟨(R Z298 u69 69),Z1067,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z477,(R u121 Z1268 121),Z2432,Z3521⟩,⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z1600 u91 91),(R u60 (R u56 Z2664 56) 60),Z3949⟩,⟨(R u1 Z821 1),(R u37 Z1880 37),(R Z2855 u120 120),Z4073⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4083,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u65 Z853 65),(R u101 Z1892 101),(R u56 Z2869 56)⟩,⟨(R u7 Z316 7),Z1077,Z2217,Z3247⟩,⟨(R u106 Z482 106),(R Z1282 u91 91),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3608⟩,⟨Z705,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z2694 u120 120) u124 124),Z3955⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4117,(R u1 Z40 1),(R u1 Z40 1)⟩,Z895,(R u110 (R u101 Z1940 101) 110),(R u121 Z2938 121)⟩,⟨(R u7 Z341 7),(R u7 Z1135 7),(R u37 Z2287 37),Z3317⟩,⟨Z523,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u121 Z2525 121),Z3665⟩,⟨(R u71 Z746 71),(R u101 (R u65 Z1704 65) 101),Z2753,Z3979⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4147,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u27 Z935 27),(R u56 Z2030 56),(R u57 Z3112 57)⟩,⟨(R u1 Z398 1),(R u71 Z1174 71),(R u110 (R u106 Z2366 106) 110),Z3382⟩,⟨Z590,(R Z1498 u94 94),(R Z2593 u122 122),Z3854⟩,⟨Z774,Z1765,Z2773,Z4021⟩⟩,⟨⟨Z189,Z1023,(R u110 (R u106 Z2144 106) 110),Z3158⟩,⟨Z452,Z1222,Z2392,Z3469⟩,⟨Z635,Z1569,Z2646,Z3928⟩,⟨Z798,Z1848,(R u56 Z2807 56),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4092,(R u65 Z23 65),(R u65 Z23 65)⟩,Z869,(R u101 Z1899 101),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨(R u71 Z321 71),Z1089,Z2221,Z3260⟩,⟨(R u106 Z486 106),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u110 Z2473 110),Z3612⟩,⟨(R u7 Z716 7),Z1641,(R u37 Z2712 37),Z3962⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4121,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u84 Z902 84),(R u37 (R u7 Z1971 7) 37),(R u121 Z2942 121)⟩,⟨(R Z360 u136 136),(R u7 Z1145 7),(R u110 (R u101 Z2307 101) 110),Z3322⟩,⟨(R Z545 u91 91),(R (R Z1468 u30 30) u157 157),Z2548,Z3701⟩,⟨Z754,(R (R Z1734 u33 33) u42 42),Z2758,Z4004⟩⟩,⟨⟨⟨Z156,Z4153,Z156,Z156⟩,(R u84 Z950 84),(R Z2060 u120 120),(R u57 Z3123 57)⟩,⟨(R u65 Z418 65),(R u56 Z1186 56),(R u110 Z2371 110),Z3390⟩,⟨(R Z596 u92 92),Z1555,Z2610,Z3896⟩,⟨Z778,(R (R Z1791 u3 3) u33 33),Z2788,Z4026⟩⟩,⟨⟨(R Z270 u5 5),(R Z1046 u5 5),(R u110 (R u106 Z2156 106) 110),(R (R (R (R Z3183 u30 30) u46 46) u58 58) u190 190)⟩,⟨(R Z465 u42 42),(R u57 Z1242 57),Z2409,Z3495⟩,⟨(R Z647 u69 69),Z1581,Z2650,Z3939⟩,⟨Z803,Z1865,(R u56 Z2815 56),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4103,(R u65 Z32 65),(R u65 Z32 65)⟩,Z882,(R u37 Z1908 37),(R u57 Z2925 57)⟩,⟨(R u71 Z330 71),Z1121,(R u106 Z2253 106),Z3293⟩,⟨Z497,(R (R (R Z1337 u92 92) u94 94) u122 122),(R u57 Z2490 57),Z3635⟩,⟨(R u7 Z725 7),(R (R Z1654 u92 92) u94 94),(R u101 Z2729 101),Z3968⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4129,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z906 84),(R u101 (R u71 Z1997 71) 101),(R u121 Z3036 121)⟩,⟨(R u71 Z365 71),(R u71 Z1158 71),(R u101 Z2316 101),Z3327⟩,⟨Z551,(R (R Z1472 u30 30) u157 157),(R (R Z2565 u58 58) u178 178),Z3754⟩,⟨Z762,Z1750,(R u56 Z2765 56),Z4009⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u20 20),Z4161,(R (R Z165 u3 3) u20 20),(R (R Z165 u3 3) u20 20)⟩,(R u84 Z1012 84),(R u57 Z2080 57),(R u121 Z3136 121)⟩,⟨(R u65 Z427 65),(R u56 Z1198 56),(R u110 Z2375 110),Z3417⟩,⟨Z602,(R u27 Z1559 27),(R (R Z2618 u59 59) u179 179),Z3908⟩,⟨Z785,Z1817,Z2799,Z4032⟩⟩,⟨⟨Z293,Z1058,Z2170,(R (R Z3206 u94 94) u122 122)⟩,⟨Z472,(R u57 (R u27 Z1250 27) 57),Z2424,Z3505⟩,⟨Z653,Z1589,(R u60 (R u56 Z2658 56) 60),Z3945⟩,⟨Z811,Z1870,Z2843,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4109,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z887 u20 20),(R u110 (R u101 Z1933 101) 110),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z334,(R Z1127 u94 94),(R u106 Z2262 106),(R (R Z3311 u120 120) u124 124)⟩,⟨(R u27 Z509 27),(R u27 Z1353 27),(R u57 Z2503 57),Z3649⟩,⟨(R u71 Z739 71),(R (R Z1658 u92 92) u94 94),(R u101 Z2738 101),Z3973⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4141,(R u65 Z70 65),(R u65 Z70 65)⟩,Z910,Z2022,Z3105⟩,⟨Z386,(R u71 Z1167 71),(R u110 Z2358 110),Z3353⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R Z1494 u94 94),(R Z2588 u122 122),Z3821⟩,⟨Z770,(R u106 Z1755 106),(R u56 Z2769 56),Z4015⟩⟩,⟨⟨(R u84 Z184 84),(R u84 Z1019 84),(R u121 (R u106 Z2100 106) 121),(R u121 Z3143 121)⟩,⟨Z441,Z1210,Z2385,Z3427⟩,⟨(R Z623 u5 5),(R u27 Z1564 27),Z2642,Z3919⟩,⟨Z794,(R (R Z1840 u44 44) u164 164),(R Z2803 u120 120),Z4053⟩⟩,⟨⟨(R u7 Z304 7),(R Z1070 u69 69),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z478,(R u121 Z1270 121),Z2435,Z3524⟩,⟨Z680,(R Z1604 u91 91),Z2676,Z3950⟩,⟨(R u1 Z823 1),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R Z2856 u120 120),Z4074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4084,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u65 Z856 65),(R u101 Z1895 101),(R u56 Z2875 56)⟩,⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z1080,Z2218,Z3254⟩,⟨Z483,Z1288,(R u110 Z2463 110),Z3609⟩,⟨(R u7 Z710 7),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2700,Z3958⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4118,(R u1 Z43 1),(R u1 Z43 1)⟩,Z897,(R u101 Z1941 101),(R u121 Z2939 121)⟩,⟨(R u7 Z342 7),(R u7 Z1137 7),(R u37 Z2290 37),Z3318⟩,⟨Z526,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u121 Z2529 121),Z3666⟩,⟨(R u71 Z748 71),Z1712,(R u56 Z2754 56),Z3999⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4148,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z940 u3 3) u20 20),(R u56 Z2031 56),(R u57 Z3116 57)⟩,⟨(R u1 Z402 1),(R u71 Z1175 71),(R u110 (R u106 Z2367 106) 110),Z3384⟩,⟨(R Z593 u92 92),Z1499,Z2594,Z3866⟩,⟨Z775,Z1773,Z2778,Z4022⟩⟩,⟨⟨Z247,Z1025,(R u110 (R u106 Z2148 106) 110),(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z454,(R u84 Z1225 84),Z2394,Z3488⟩,⟨Z637,(R u27 Z1571 27),Z2647,Z3930⟩,⟨Z800,Z1852,(R u56 Z2808 56),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4094,(R u65 Z25 65),(R u65 Z25 65)⟩,Z871,(R u101 Z1901 101),(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨(R u71 Z322 71),Z1103,Z2222,Z3261⟩,⟨Z487,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u110 Z2477 110),Z3613⟩,⟨(R u7 Z720 7),Z1642,(R u37 Z2714 37),Z3964⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4122,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u84 Z903 84),(R u37 (R u7 Z1973 7) 37),(R u121 Z2943 121)⟩,⟨(R u71 Z361 71),(R u7 Z1146 7),(R u110 (R u101 Z2310 101) 110),Z3323⟩,⟨Z546,(R (R Z1469 u30 30) u157 157),Z2560,Z3703⟩,⟨Z758,(R (R Z1736 u33 33) u42 42),Z2760,Z4005⟩⟩,⟨⟨⟨Z159,Z4156,Z159,Z159⟩,(R Z969 u91 91),(R Z2061 u120 120),(R u57 Z3124 57)⟩,⟨(R u65 Z421 65),(R u56 Z1191 56),(R u110 (R u106 Z2372 106) 110),Z3412⟩,⟨(R Z597 u92 92),Z1556,Z2613,Z3898⟩,⟨Z779,Z1799,Z2796,Z4027⟩⟩,⟨⟨Z287,Z1051,(R u106 Z2158 106),(R (R (R (R (R Z3184 u30 30) u46 46) u58 58) u64 64) u190 190)⟩,⟨Z467,(R u57 Z1244 57),Z2414,Z3496⟩,⟨(R Z650 u69 69),Z1582,(R u60 (R u56 Z2652 56) 60),Z3941⟩,⟨Z804,Z1866,Z2819,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4104,(R u65 Z33 65),(R u65 Z33 65)⟩,Z883,(R u37 Z1909 37),(R u57 Z2926 57)⟩,⟨(R u71 Z331 71),(R Z1123 u94 94),Z2256,Z3294⟩,⟨(R u27 Z499 27),(R (R Z1338 u92 92) u122 122),(R u57 Z2493 57),Z3641⟩,⟨(R Z728 u143 143),(R (R Z1655 u92 92) u94 94),(R u101 Z2732 101),Z3969⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4130,(R u65 Z67 65),(R u65 Z67 65)⟩,Z907,(R u101 (R u71 Z1999 71) 101),(R u121 Z3037 121)⟩,⟨(R u71 Z366 71),(R u71 Z1161 71),(R u101 Z2317 101),Z3328⟩,⟨Z557,(R Z1473 u157 157),(R (R Z2567 u58 58) u178 178),Z3756⟩,⟨Z764,(R u106 Z1752 106),(R u56 Z2766 56),Z4010⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4167,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u84 Z1015 84),(R (R Z2086 u33 33) u42 42),(R u121 Z3137 121)⟩,⟨(R u65 Z430 65),(R u56 Z1202 56),(R u110 Z2379 110),Z3420⟩,⟨Z605,(R u27 Z1560 27),(R (R Z2619 u59 59) u179 179),Z3910⟩,⟨Z787,Z1818,(R Z2800 u120 120),Z4033⟩⟩,⟨⟨(R Z295 u69 69),Z1060,Z2185,Z3211⟩,⟨(R u106 Z473 106),(R u57 (R u27 Z1251 27) 57),Z2427,Z3506⟩,⟨(R (R Z674 u46 46) u142 142),Z1594,(R u56 Z2659 56),Z3947⟩,⟨(R u1 Z814 1),(R u37 Z1873 37),Z2847,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4112,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u84 Z891 84),(R u110 (R u101 Z1936 101) 110),(R u121 Z2935 121)⟩,⟨(R u7 Z335 7),(R Z1128 u94 94),(R u106 Z2264 106),(R (R Z3312 u120 120) u124 124)⟩,⟨(R u27 Z512 27),(R u27 Z1358 27),(R u121 Z2516 121),Z3651⟩,⟨(R u71 Z740 71),(R u101 (R u65 Z1692 65) 101),(R u101 Z2742 101),Z3974⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4142,(R u65 Z71 65),(R u65 Z71 65)⟩,Z917,(R u56 Z2025 56),(R u57 Z3106 57)⟩,⟨Z387,(R u71 Z1169 71),(R u110 (R u106 Z2361 106) 110),Z3359⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R Z1495 u94 94),(R Z2589 u122 122),Z3823⟩,⟨Z771,(R u106 Z1756 106),Z2770,Z4016⟩⟩,⟨⟨Z185,(R (R u84 Z1020 84) u92 92),(R u121 Z2102 121),(R u121 Z3144 121)⟩,⟨Z443,(R u84 Z1213 84),Z2386,Z3443⟩,⟨(R Z625 u5 5),(R u27 Z1565 27),Z2643,Z3920⟩,⟨Z795,(R (R Z1842 u44 44) u164 164),Z2804,Z4054⟩⟩,⟨⟨(R u7 Z305 7),(R Z1072 u69 69),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u106 Z479 106),(R u121 Z1271 121),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3545⟩,⟨(R u110 Z685 110),(R Z1605 u91 91),(R u84 Z2677 84),Z3952⟩,⟨(R u65 Z843 65),(R u101 Z1889 101),(R Z2857 u120 120),Z4077⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471839 ok2471839)
