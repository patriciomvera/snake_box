import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s2228511 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3473791) (lf 286725) (lf 286725)) (lf 1335331) (lf 1597507) (lf 1144045712428351662)) (node (node (lf 112710479093893) (lf 138548935098396) (lf 112710479093893) (lf 112710479093893)) (lf 58826892337187) (lf 8707854109071898083468) (lf 1720444884832075838)) (node (node (lf 99516339626117) (lf 14362001475) (lf 99516339626117) (lf 99516339626117)) (lf 106114751783085) (lf 761947) (lf 3522847)) (node (lf 1286173) (lf 105015911276699) (lf 1071984270166999206) (lf 3473749))) (node (node (node (lf 1409359877) (lf 12886007872) (lf 1409359877) (lf 1409359877)) (lf 55528357404707) (lf 6778560517) (lf 2056403)) (node (node (lf 1695919) (lf 100067638165556) (lf 1695919) (lf 1695919)) (lf 11068262641749675245580) (lf 14430134419) (lf 141304291885304)) (node (node (lf 84023517546408279781031942) (lf 15435874383) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3959840787) (lf 1826911) (lf 3440941)) (node (lf 990878240020267148) (lf 69823350956079) (lf 8255299691) (lf 3440993))) (node (node (node (lf 13221798021) (lf 16912539772) (lf 13221798021) (lf 13221798021)) (lf 1368103) (lf 647245) (lf 8523833435)) (node (node (lf 1812111379) (lf 13087719478) (lf 1812111379) (lf 1812111379)) (lf 1062944631225090188) (lf 119311441748167) (lf 3514795)) (node (node (lf 1261025489527685128) (lf 17046683748) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1387137825643986964) (lf 23623090208) (lf 3391803)) (node (lf 12819112095) (lf 140200686117047) (lf 68726792478821) (lf 3539303))) (node (node (node (lf 84122371432581) (lf 16644243480) (lf 84122371432581) (lf 84122371432581)) (lf 11208532105) (lf 1925339) (lf 208915598884972)) (node (node (lf 3556941843) (lf 126456320278586) (lf 3556941843) (lf 3556941843)) (lf 11745452199) (lf 1794139) (lf 3227927)) (node (lf 32437673631771) (lf 105015642742935) (lf 59930162274341) (lf 3227975)) (node (lf 4362346525) (lf 1581121) (lf 130307833036972) (lf 3252619)))) (node (node (node (node (lf 1106053) (lf 10201653272) (lf 1106053) (lf 1106053)) (lf 2886000675) (lf 811075) (lf 1657385143260479536)) (node (node (lf 385055) (lf 102266124582956) (lf 385055) (lf 385055)) (lf 10994736881380318601250) (lf 909391) (lf 141304358887647)) (node (node (lf 810733704834072708) (lf 15435874371) (lf 810733704834072708) (lf 810733704834072708)) (lf 106114751766673) (lf 761933) (lf 3227941)) (node (lf 10478164982626875768844) (lf 1126004372998078618) (lf 1908841) (lf 3408215))) (node (node (node (lf 4630618117) (lf 1695751) (lf 4630618117) (lf 4630618117)) (lf 55528894275589) (lf 1630279) (lf 1728691)) (node (node (lf 3288473613) (lf 13087703092) (lf 3288473613) (lf 3288473613)) (lf 11068532857727317475340) (lf 186923151409220) (lf 3162371)) (node (node (lf 100615985504407) (lf 16912449615) (lf 100615985504407) (lf 100615985504407)) (lf 12148170899) (lf 6376054815) (lf 3391797)) (node (lf 2214846487) (lf 69823216705583) (lf 16040960235) (lf 3539297))) (node (node (node (lf 188423) (lf 94568200896536) (lf 188423) (lf 188423)) (lf 10846928735012479320070) (lf 876623) (lf 114248139091603012690067514)) (node (node (lf 10134659219) (lf 12214632502) (lf 10134659219) (lf 10134659219)) (lf 3288719399) (lf 119311441649815) (lf 3227913)) (node (node (lf 88520954929289) (lf 16913465468) (lf 88520954929289) (lf 88520954929289)) (lf 99517749035156) (lf 7181475939) (lf 3244351)) (node (lf 14966579355) (lf 105015911309471) (lf 7315693613) (lf 3285391))) (node (node (node (lf 684626317392527492) (lf 98966515908636) (lf 684626317392527492) (lf 684626317392527492)) (lf 15637733513) (lf 7315497029) (lf 141304224768237)) (node (node (lf 1677893637) (lf 12885450816) (lf 1677893637) (lf 1677893637)) (lf 16040452263) (lf 6107586587) (lf 3408153)) (node (lf 10404368998033204142098) (lf 100617260679318) (lf 13134568224772871192612) (lf 3408201)) (node (lf 4362346513) (lf 1441187619047604256) (lf 8523735147) (lf 3277179)))) (node (node (node (node (lf 1204359) (lf 11543830572) (lf 1204359) (lf 1204359)) (lf 11208532131) (lf 1859779) (lf 1007715)) (node (node (lf 1187975) (lf 11543371820) (lf 1187975) (lf 1187975)) (lf 129205167038635) (lf 1958095) (lf 1153061709118554302)) (node (node (lf 47830433718291) (lf 16912449603) (lf 47830433718291) (lf 47830433718291)) (lf 3691421747) (lf 6241755165) (lf 3260711)) (node (lf 121506572230805) (lf 1564735) (lf 860261) (lf 3359067))) (node (node (node (lf 9463472261) (lf 14362402902) (lf 9463472261) (lf 9463472261)) (lf 11611185315) (lf 1035941177349128326) (lf 17181909208)) (node (node (lf 9731940489) (lf 12080414772) (lf 9731940489) (lf 9731940489)) (lf 95119232770189) (lf 186923151294484) (lf 3260675)) (node (node (lf 118209782145171) (lf 14362116182) (lf 118209782145171) (lf 118209782145171)) (lf 12550824099) (lf 122610245099679) (lf 3522869)) (node (lf 4228112411) (lf 96111964126363120197550110) (lf 16846282987) (lf 3457381))) (node (node (node (lf 1237127) (lf 105563317338136) (lf 1237127) (lf 1237127)) (lf 15503515811) (lf 1695949) (lf 16980598971)) (node (node (lf 10403111059) (lf 139650191573046) (lf 10403111059) (lf 10403111059)) (lf 4228243499) (lf 999917878962176150) (lf 3211535)) (node (lf 119307817394325) (lf 1396149973036711974) (lf 7181459491) (lf 3375425)) (node (lf 1318945) (lf 140200551833775) (lf 68726792429645) (lf 3457393))) (node (node (node (lf 24740957888517) (lf 10469531676) (lf 24740957888517) (lf 24740957888517)) (lf 127555161342116) (lf 14027432133) (lf 140754468946156)) (node (node (lf 3556941829) (lf 117660629778496) (lf 3556941829) (lf 3556941829)) (lf 35737416622125) (lf 16846135515) (lf 3522841)) (node (lf 102815008792731) (lf 34638576050203) (lf 13208364209916567371846) (lf 3539273)) (node (lf 106113677910169) (lf 141300197744801) (lf 69826438324327) (lf 3441021)))) (node (node (node (node (lf 1597603) (lf 12214919222) (lf 1597603) (lf 1597603)) (lf 15235113123) (lf 827461) (lf 811059)) (node (node (lf 1302663) (lf 126455380754476) (lf 1302663) (lf 1302663)) (lf 1053944579064430763) (lf 745555) (lf 141304359002361)) (node (node (lf 47832446984211) (lf 14362001487) (lf 47832446984211) (lf 47832446984211)) (lf 3959873587) (lf 139103053766813) (lf 3244331)) (node (lf 720662262378037388) (lf 69823350956091) (lf 7449976939) (lf 3318163))) (node (node (node (lf 11074117765) (lf 15436144742) (lf 11074117765) (lf 11074117765)) (lf 11611185285) (lf 180324605132808) (lf 8389615723)) (node (node (lf 11879587985) (lf 139650057355316) (lf 11879587985) (lf 11879587985)) (lf 792728653582860428) (lf 1540282755446358038) (lf 3350935)) (node (node (lf 7896026205551422750854) (lf 139652339056726) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 29140480991253) (lf 6376103969) (lf 3473719)) (node (lf 6375858207) (lf 106115691405471) (lf 1941613) (lf 3408231))) (node (node (node (lf 13745036271621) (lf 13892780056) (lf 13745036271621) (lf 13745036271621)) (lf 127005875298467) (lf 1794255) (lf 16846250171)) (node (node (lf 7748434236364146507923) (lf 12482895930) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7449600047) (lf 136903762043033) (lf 3326223)) (node (lf 972861642219094152) (lf 11437260579116744491030) (lf 1053968771877191842) (lf 3506497)) (node (lf 35736342732825) (lf 9371810785588751548574) (lf 139104127639725) (lf 3359091))) (node (node (node (lf 95117487743109) (lf 117658213859356) (lf 95117487743109) (lf 95117487743109)) (lf 127555161325704) (lf 15906480325) (lf 2089087)) (node (node (lf 99516339626131) (lf 138551351017536) (lf 99516339626131) (lf 99516339626131)) (lf 3288702993) (lf 14698569883) (lf 3326235)) (node (lf 120409073868947) (lf 11585104751532957843482) (lf 13208364209366475784230) (lf 3342667)) (node (lf 106113677861009) (lf 140750441922720) (lf 140203773485231) (lf 3359103))))) (node (node (node (node (node (lf 286727) (lf 3506559) (lf 286727) (lf 286727)) (lf 2617548835) (lf 565315) (lf 7449976881)) (node (node (lf 112711552966797) (lf 139648446742556) (lf 112711552966797) (lf 112711552966797)) (lf 58827831877675) (lf 1695823) (lf 1720444884831944766)) (node (node (lf 702645114753925252) (lf 14362894422) (lf 702645114753925252) (lf 702645114753925252)) (lf 12953460911) (lf 8389369947) (lf 3178785)) (node (lf 51129505521685) (lf 102816351084699) (lf 1044962122311188646) (lf 3490133))) (node (node (node (lf 2483101701) (lf 1597447) (lf 2483101701) (lf 2483101701)) (lf 55528894275619) (lf 13691822274) (lf 2056371)) (node (node (lf 927837191354318982) (lf 102266661453876) (lf 927837191354318982) (lf 927837191354318982)) (lf 11068532859376786292772) (lf 981902380672499858) (lf 141304291885248)) (node (node (lf 87421443301523) (lf 15436734566) (lf 87421443301523) (lf 87421443301523)) (lf 12282405043) (lf 6376087639) (lf 3457325)) (node (lf 990879889489035404) (lf 69823350956063) (lf 7449960491) (lf 3473761))) (node (node (node (lf 7231862348606289805445) (lf 17046683655) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 30239724199971) (lf 630851) (lf 8523833403)) (node (node (lf 1812127763) (lf 12214460470) (lf 1812127763) (lf 1812127763)) (lf 1062946280693858444) (lf 119311441748119) (lf 3547567)) (node (node (lf 1261025489527668744) (lf 16644882534) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 169328347742228) (lf 23623073824) (lf 3440955)) (node (lf 14966595743) (lf 140200686117039) (lf 68726792478765) (lf 3391851))) (node (node (node (lf 9731907717) (lf 138548666662936) (lf 9731907717) (lf 9731907717)) (lf 15637733541) (lf 1053962173398220994) (lf 208915598884956)) (node (node (lf 29139004497941) (lf 16644522042) (lf 29139004497941) (lf 29139004497941)) (lf 12819226795) (lf 6241869851) (lf 3277079)) (node (lf 32437539397651) (lf 855784546461073558) (lf 13134568226422340206660) (lf 3260743)) (node (lf 35736342700049) (lf 35738356162593) (lf 138554371571884) (lf 3449251)))) (node (node (node (node (lf 1204357) (lf 10469212167) (lf 1204357) (lf 1204357)) (lf 3422871587) (lf 1614019) (lf 202317522370608)) (node (node (lf 647199) (lf 105564659515436) (lf 647199) (lf 647199)) (lf 102816082665643) (lf 1712335) (lf 141304358887615)) (node (node (lf 810733705035423876) (lf 15436636262) (lf 810733705035423876) (lf 810733705035423876)) (lf 12953460881) (lf 1024093) (lf 3309861)) (node (lf 88521223397525) (lf 1126004372998013082) (lf 7047274597) (lf 3424599))) (node (node (node (lf 2483200005) (lf 1105999) (lf 2483200005) (lf 2483200005)) (lf 10773132750418740527108) (lf 6912925767) (lf 137454121795762)) (node (node (lf 2214731785) (lf 12080242740) (lf 2214731785) (lf 2214731785)) (lf 11068532859376786243596) (lf 186923151409172) (lf 3195139)) (node (node (lf 118208171548823) (lf 16913129596) (lf 118208171548823) (lf 118208171548823)) (lf 12550856883) (lf 8523603999) (lf 3424565)) (node (lf 4228128799) (lf 69823216705567) (lf 15906726115) (lf 3375461))) (node (node (node (lf 319495) (lf 98966247473176) (lf 319495) (lf 319495)) (lf 10847144907794593103878) (lf 876611) (lf 17114833147)) (node (node (lf 10403094675) (lf 126456051843126) (lf 10403094675) (lf 10403094675)) (lf 4228259887) (lf 118211661586583) (lf 3178765)) (node (node (lf 119307817394327) (lf 17047683198) (lf 119307817394327) (lf 119307817394327)) (lf 99517749035156) (lf 6778806307) (lf 3277119)) (node (lf 12819095703) (lf 140200551866551) (lf 8389501005) (lf 3375473))) (node (node (node (lf 1155085) (lf 100066027552796) (lf 1155085) (lf 1155085)) (lf 15637815461) (lf 5167947789) (lf 141304224768221)) (node (node (lf 3556974613) (lf 13087801408) (lf 3556974613) (lf 3556974613)) (lf 16040583343) (lf 104576584825608357357961242) (lf 3424537)) (node (lf 10404369013426501156891) (lf 104465886920854) (lf 13134568226422339960868) (lf 3424585)) (node (lf 87045020344130017658339344) (lf 1441187619047604256) (lf 8523735143) (lf 3375485)))) (node (node (node (node (lf 1335431) (lf 12080021511) (lf 1335431) (lf 1335431)) (lf 11476967587) (lf 1613893) (lf 1007699)) (node (node (lf 1302673) (lf 13892943916) (lf 1302673) (lf 1302673)) (lf 129205167055019) (lf 14027440332) (lf 1153061709118423230)) (node (node (lf 30238650343447) (lf 16913031292) (lf 30238650343447) (lf 30238650343447)) (lf 3959857203) (lf 8389369885) (lf 3309863)) (node (lf 121506572230797) (lf 35738356244535) (lf 16712016103) (lf 3539291))) (node (node (node (lf 10000343173) (lf 819207) (lf 10000343173) (lf 10000343173)) (lf 12148056227) (lf 4765294601) (lf 16712007896)) (node (node (lf 10805715085) (lf 126455917625396) (lf 10805715085) (lf 10805715085)) (lf 130303739125925) (lf 1761367) (lf 3285391)) (node (node (lf 118209782210711) (lf 126458199326806) (lf 118209782210711) (lf 118209782210711)) (lf 12550824083) (lf 140202699579551) (lf 3359031)) (node (lf 6375596059) (lf 96114251522628260181950494) (lf 16040943787) (lf 3506533))) (node (node (node (lf 1368199) (lf 10201096216) (lf 1368199) (lf 1368199)) (lf 12282355879) (lf 1679555) (lf 17114816747)) (node (node (lf 12013723795) (lf 105565599039546) (lf 12013723795) (lf 12013723795)) (lf 7449468971) (lf 972895731106496662) (lf 3244303)) (node (lf 119307817394313) (lf 1396149973036711958) (lf 15772475619) (lf 3408193)) (node (lf 35736342749213) (lf 140200551833759) (lf 68726792429613) (lf 3482023))) (node (node (node (lf 9887797112474236461060) (lf 13087506460) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1044931881714614408) (lf 14832771277) (lf 140754468946140)) (node (node (lf 83417800140907063963435012) (lf 12885721152) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 4362477615) (lf 14832853147) (lf 3195163)) (node (lf 102814874558611) (lf 11584834533905444192282) (lf 13208364209916567371814) (lf 3195211)) (node (lf 88521223381137) (lf 141300197630113) (lf 69826438291503) (lf 3473789)))) (node (node (node (node (lf 873787397950718084) (lf 12482723847) (lf 873787397950718084) (lf 873787397950718084)) (lf 8338730055520019054755) (lf 565253) (lf 679987)) (node (node (lf 1433735) (lf 16644407340) (lf 1433735) (lf 1433735)) (lf 1053944579064422562) (lf 679955) (lf 141304359002305)) (node (node (lf 47832447049751) (lf 14362992726) (lf 47832447049751) (lf 47832447049751)) (lf 3691405347) (lf 139103053652125) (lf 3309867)) (node (lf 8117288054694580748428) (lf 35738356211759) (lf 7315742819) (lf 3342687))) (node (node (node (lf 13221601413) (lf 2031623) (lf 13221601413) (lf 13221601413)) (lf 12148056197) (lf 1477237857080344584) (lf 8389615707)) (node (node (lf 7674638256168252833928) (lf 102266795671606) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1062946280693907620) (lf 1540278906820018198) (lf 3416479)) (node (node (lf 1253401) (lf 15435874404) (lf 1253401) (lf 1253401)) (lf 169328347856932) (lf 23623090268) (lf 3506487)) (node (lf 86441664369572614550798358) (lf 140200686117051) (lf 7315742821) (lf 3424615))) (node (node (node (lf 1677795333) (lf 117657945423896) (lf 1677795333) (lf 1677795333)) (lf 127005875364007) (lf 1925327) (lf 16846119099)) (node (node (lf 1220629) (lf 13893058618) (lf 1220629) (lf 1220629)) (lf 11879702699) (lf 16644776150) (lf 3391763)) (node (lf 972865490711134344) (lf 105015642841255) (lf 59930430971973) (lf 3522881)) (node (lf 2214830105) (lf 9371810785588751483038) (lf 139104127393965) (lf 3391859))) (node (node (node (lf 95118293082253) (lf 10469802012) (lf 95118293082253) (lf 95118293082253)) (lf 1400875) (lf 15906611405) (lf 69827243663423)) (node (node (lf 86321931657349) (lf 139650862661696) (lf 86321931657349) (lf 86321931657349)) (lf 4362477585) (lf 16846119067) (lf 3391773)) (node (lf 981871590655615122) (lf 11585104749883086422042) (lf 128108608643239) (lf 3375445)) (node (lf 725166411895472272) (lf 1153027620231053472) (lf 140203773452463) (lf 3383707))))) (node (node (node (node (node (lf 548899) (lf 3539327) (lf 548899) (lf 548899)) (lf 2885984291) (lf 581699) (lf 7449944113)) (node (node (lf 253969) (lf 98967589650476) (lf 253969) (lf 253969)) (lf 10994520702001000833058) (lf 647239) (lf 1720444884026638398)) (node (node (lf 810733705035423890) (lf 819267) (lf 810733705035423890) (lf 810733705035423890)) (lf 12953460909) (lf 6241869853) (lf 3359011)) (node (lf 10478164982626875818004) (lf 855786745484361882) (lf 1071984270166769830) (lf 3539285))) (node (node (node (lf 4630585349) (lf 1105987) (lf 4630585349) (lf 4630585349)) (lf 29140078338053) (lf 112163408068740) (lf 1859795)) (node (node (lf 1187857) (lf 105565196386356) (lf 1187857) (lf 1187857)) (lf 90673421184014633310388236) (lf 6241804309) (lf 141304291852480)) (node (node (lf 100615582834835) (lf 2031695) (lf 100615582834835) (lf 100615582834835)) (lf 12550840499) (lf 8523604059) (lf 3178801)) (node (lf 1302559) (lf 34638576148527) (lf 7181459499) (lf 3490145))) (node (node (node (lf 1105927) (lf 17046757502) (lf 1105927) (lf 1105927)) (lf 56628540137507) (lf 876621) (lf 8255266875)) (node (node (lf 5570256915) (lf 13893025846) (lf 5570256915) (lf 5570256915)) (lf 1433647) (lf 122610110881991) (lf 3383707)) (node (node (lf 88520954929301) (lf 138553901154406) (lf 88520954929301) (lf 88520954929301)) (lf 12148162724) (lf 1859683) (lf 3506491)) (node (lf 10671579287) (lf 140200686117023) (lf 8389501029) (lf 3457387))) (node (node (node (lf 10268778629) (lf 139648178307096) (lf 10268778629) (lf 10268778629)) (lf 11879637129) (lf 1679437) (lf 1711436586065690716)) (node (node (lf 1946361877) (lf 138550948364346) (lf 1946361877) (lf 1946361877)) (lf 16040452267) (lf 8255168603) (lf 3326231)) (node (lf 50031738724379) (lf 104465887019174) (lf 13134568226422340206628) (lf 3342663)) (node (lf 2214797329) (lf 175926223028272) (lf 1957999) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 10470088732) (lf 1335429) (lf 1335429)) (lf 6644129827) (lf 1630403) (lf 202317522337840)) (node (node (lf 647215) (lf 11543273516) (lf 647215) (lf 647215)) (lf 102815948431523) (lf 1695943) (lf 141304358756543)) (node (node (lf 1237015) (lf 2031683) (lf 1237015) (lf 1237015)) (lf 864788446912544912) (lf 761885) (lf 3211559)) (node (lf 88521223397517) (lf 1126002723126591642) (lf 7047274597) (lf 3473751))) (node (node (node (lf 4630683653) (lf 1695879) (lf 4630683653) (lf 4630683653)) (lf 10773348923200854310916) (lf 98531217821735768159698950) (lf 141303956185305)) (node (node (lf 3288473609) (lf 13893009460) (lf 3288473609) (lf 3288473609)) (lf 97318390292645) (lf 186922480205844) (lf 3227907)) (node (node (lf 118209782161559) (lf 17046683727) (lf 118209782161559) (lf 118209782161559)) (lf 12282388643) (lf 105785658223678075989245982) (lf 3473717)) (node (lf 6375612447) (lf 69823216672815) (lf 15906726059) (lf 3391845))) (node (node (node (lf 581639) (lf 100065759117336) (lf 581639) (lf 581639)) (lf 11745419427) (lf 876635) (lf 16980599019)) (node (node (lf 12013707411) (lf 16644489270) (lf 12013707411) (lf 12013707411)) (lf 7449485359) (lf 122609976533143) (lf 3195149)) (node (node (lf 119307280507017) (lf 139654889193596) (lf 119307280507017) (lf 119307280507017)) (lf 12148048020) (lf 7181492323) (lf 3326271)) (node (lf 14966579351) (lf 140200551866543) (lf 8389500973) (lf 3408241))) (node (node (node (lf 24740152582149) (lf 102265050841116) (lf 24740152582149) (lf 24740152582149)) (lf 15637717129) (lf 7315628109) (lf 141304224653533)) (node (node (lf 29139004465157) (lf 12885549120) (lf 29139004465157) (lf 29139004465157)) (lf 8781505959783715651750) (lf 14967087323) (lf 3473689)) (node (lf 10404369013426501148690) (lf 855784546461073558) (lf 1892455) (lf 3457353)) (node (lf 88521357631641) (lf 175926222913568) (lf 7449927727) (lf 3391869)))) (node (node (node (node (lf 1335443) (lf 12080701492) (lf 1335443) (lf 1335443)) (lf 11476983971) (lf 630853) (lf 1007667)) (node (node (lf 1433745) (lf 117659287601196) (lf 1433745) (lf 1433745)) (lf 129205167022243) (lf 1728595) (lf 1153061708313116862)) (node (node (lf 47830836387863) (lf 17046683715) (lf 47830836387863) (lf 47830836387863)) (lf 3557187619) (lf 8389369933) (lf 3326247)) (node (lf 88521223348365) (lf 35738356244527) (lf 16644907238) (lf 3211615))) (node (node (node (lf 11074084997) (lf 1106020) (lf 11074084997) (lf 11074084997)) (lf 99517413499043) (lf 7047012361) (lf 2056315)) (node (node (lf 10805715081) (lf 16644472884) (lf 10805715081) (lf 10805715081)) (lf 130303739125901) (lf 52232641372183) (lf 3293443)) (node (node (lf 6715326495144419672198) (lf 16644751446) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 6863008549520194945170) (lf 1004422578034032798) (lf 3408183)) (node (lf 4228112407) (lf 106115691405495) (lf 15772442795) (lf 3539301))) (node (node (node (lf 1630343) (lf 13087473688) (lf 1630343) (lf 1630343)) (lf 15503581351) (lf 1794253) (lf 17114816731)) (node (node (lf 14161207443) (lf 12482797626) (lf 14161207443) (lf 14161207443)) (lf 4228243495) (lf 999917878962077846) (lf 3260687)) (node (lf 720660063086346376) (lf 1396146124410372118) (lf 15504007331) (lf 3440961)) (node (lf 2214846489) (lf 7084410014100092207262) (lf 59930162339885) (lf 3506545))) (node (node (node (lf 9887797121270329483268) (lf 10469629980) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 127554490237064) (lf 15906513101) (lf 139105000063196)) (node (node (lf 86321931657363) (lf 126456722931776) (lf 86321931657363) (lf 86321931657363)) (lf 35737416605713) (lf 14967070931) (lf 3244315)) (node (lf 120407060603027) (lf 11585104751532957909034) (lf 13208337187768711561254) (lf 3244363)) (node (lf 106113677893785) (lf 106115624206496) (lf 140203773485287) (lf 3506557)))) (node (node (node (node (lf 1089541) (lf 12483354682) (lf 1089541) (lf 1089541)) (lf 1351717) (lf 6778560517) (lf 1666398938913718322)) (node (node (lf 1433759) (lf 138550008840236) (lf 1433759) (lf 1433759)) (lf 1417261) (lf 5839151123) (lf 141304358969537)) (node (node (lf 84022336846697872777953286) (lf 819279) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3691405331) (lf 138553297944780) (lf 3375405)) (node (lf 990879889489084564) (lf 35738356211743) (lf 7315742763) (lf 3375457))) (node (node (node (lf 11074183301) (lf 2031751) (lf 11074183301) (lf 11074183301)) (lf 99517413499013) (lf 180326886850568) (lf 8389615675)) (node (node (lf 1204243) (lf 105565330604086) (lf 1204243) (lf 1204243)) (lf 8707655931444491223180) (lf 1540282755446259734) (lf 3449251)) (node (node (lf 1261025489527685140) (lf 2031716) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 169328347856916) (lf 193520355475488) (lf 3522871)) (node (lf 10805829787) (lf 106115691372719) (lf 8389501035) (lf 3457383))) (node (node (node (lf 1677860873) (lf 10201366552) (lf 1677860873) (lf 1677860873)) (lf 8486322024707295297670) (lf 1794243) (lf 2072701)) (node (node (lf 1677893651) (lf 117660227125306) (lf 1677893651) (lf 1677893651)) (lf 12819243183) (lf 14564376728) (lf 3195157)) (node (lf 972865490711117960) (lf 105015642841239) (lf 59930430971941) (lf 3547567)) (node (lf 35736342732817) (lf 9371810785588483047582) (lf 138554371817676) (lf 3424627))) (node (node (node (lf 112711552868493) (lf 126454307012636) (lf 112711552868493) (lf 112711552868493)) (lf 32438747504683) (lf 14832738445) (lf 69826438225983)) (node (node (lf 99516339658901) (lf 1695811) (lf 99516339658901) (lf 99516339658901)) (lf 11215908654132681342992) (lf 9224371956933029675162) (lf 3490077)) (node (lf 981886983952629915) (lf 94905178124557991190806554) (lf 131407277777063) (lf 3391829)) (node (lf 864779649745649808) (lf 1153027620231053472) (lf 1076488969238724782) (lf 3408255))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10200743943) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6644080675) (lf 680003) (lf 202317522370664)) (node (node (lf 647185) (lf 100067101294636) (lf 647185) (lf 647185)) (lf 10994736874783114616866) (lf 778319) (lf 14093884496544365527102)) (node (node (lf 810731505810817156) (lf 1597540) (lf 810731505810817156) (lf 810731505810817156)) (lf 11879686289) (lf 8389369947) (lf 3178789)) (node (lf 10478164980977407000588) (lf 1126004372998078634) (lf 1071983720075411622) (lf 3359063))) (node (node (node (lf 2483134469) (lf 1597575) (lf 2483134469) (lf 2483134469)) (lf 55528894341157) (lf 13222035588) (lf 1859763)) (node (node (lf 1140957193) (lf 12080144436) (lf 1140957193) (lf 1140957193)) (lf 11068532859376786292748) (lf 6241689621) (lf 141304157634752)) (node (node (lf 118207768879251) (lf 2031823) (lf 118207768879251) (lf 118207768879251)) (lf 12148170915) (lf 8523604055) (lf 3375413)) (node (lf 2214846491) (lf 69823216705591) (lf 109412288176133265261609002) (lf 3514795))) (node (node (node (lf 73735) (lf 85772107743256) (lf 73735) (lf 73735)) (lf 56628540203047) (lf 745551) (lf 8255135803)) (node (node (lf 82814444134824463330082835) (lf 117659958689846) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3288719403) (lf 122610110881943) (lf 3211529)) (node (node (lf 119307280507029) (lf 139653412798566) (lf 119307280507029) (lf 119307280507029)) (lf 12148162708) (lf 6913040483) (lf 3522875)) (node (lf 12819095707) (lf 105015911309487) (lf 7315693645) (lf 3539307))) (node (node (node (lf 10268844169) (lf 94568469331996) (lf 10268844169) (lf 10268844169)) (lf 15637815463) (lf 6241755205) (lf 208915598770268)) (node (node (lf 29138736029701) (lf 139650460008506) (lf 29138736029701) (lf 29138736029701)) (lf 12819226791) (lf 6376087579) (lf 3375385)) (node (lf 10404224882845128286226) (lf 104465887019158) (lf 13134550210374361710628) (lf 3375433)) (node (lf 4362346521) (lf 175926223028256) (lf 7449960551) (lf 3219847)))) (node (node (node (node (lf 1597573) (lf 11543085063) (lf 1597573) (lf 1597573)) (lf 87650737709102135901454371) (lf 1728707) (lf 202317388120112)) (node (node (lf 9961593105864873607174) (lf 13087637548) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 129204227498147) (lf 1827023) (lf 1153061709118554334)) (node (node (lf 30238247673875) (lf 2031811) (lf 30238247673875) (lf 30238247673875)) (lf 1466419) (lf 8389369933) (lf 3227943)) (node (lf 121506840682651) (lf 9224227823600260169882) (lf 860263) (lf 3490135))) (node (node (node (lf 4630814725) (lf 14362001415) (lf 4630814725) (lf 4630814725)) (lf 10773348927599370608644) (lf 963883583311200390) (lf 17181909224)) (node (node (lf 3288604689) (lf 117659824472116) (lf 3288604689) (lf 3288604689)) (lf 130304007577771) (lf 1531274456344330260) (lf 3252619)) (node (node (lf 100615985488019) (lf 17047347326) (lf 100615985488019) (lf 100615985488019)) (lf 12282388627) (lf 140202699612375) (lf 3506485)) (node (lf 2080595991) (lf 69823216672799) (lf 16040943843) (lf 3424613))) (node (node (node (lf 1122439) (lf 102264782405656) (lf 1122439) (lf 1122439)) (lf 12282290339) (lf 12175328519692063703106) (lf 16980599003)) (node (node (lf 14161191059) (lf 138550679928886) (lf 14161191059) (lf 14161191059)) (lf 3154468903) (lf 999917878962176198) (lf 3162383)) (node (lf 88520954912905) (lf 1499191) (lf 6913024035) (lf 3350935)) (node (lf 14966841503) (lf 140200551866527) (lf 7315497005) (lf 3441009))) (node (node (node (lf 24740957921293) (lf 105563585773596) (lf 24740957921293) (lf 24740957921293)) (lf 96768164659336) (lf 7315496973) (lf 1153060609606910172)) (node (node (lf 3557007381) (lf 13893107776) (lf 3557007381) (lf 3557007381)) (lf 1450033) (lf 14832853203) (lf 3490073)) (node (lf 87421711769747) (lf 1531963) (lf 61029808136231) (lf 3490121)) (node (lf 106113677910173) (lf 141300197744817) (lf 8523735087) (lf 3416479)))) (node (node (node (node (lf 1597587) (lf 12214255623) (lf 1597587) (lf 1597587)) (lf 15235080355) (lf 6778626117) (lf 811091)) (node (node (lf 1695889) (lf 11543543852) (lf 1695889) (lf 1695889)) (lf 1053937981860438178) (lf 712787) (lf 1148555359906676926)) (node (node (lf 47832447000599) (lf 17047249022) (lf 47832447000599) (lf 47832447000599)) (lf 3557187603) (lf 8389369885) (lf 3195179)) (node (lf 121506840682637) (lf 35738356244511) (lf 1925227) (lf 3277151))) (node (node (node (lf 10000375941) (lf 15435874311) (lf 10000375941) (lf 10000375941)) (lf 12148121765) (lf 180326886850628) (lf 8523849851)) (node (node (lf 11879456905) (lf 138550545711156) (lf 11879456905) (lf 11879456905)) (lf 130303739076749) (lf 1540282755446358086) (lf 3326211)) (node (node (lf 7895918115861830975622) (lf 138552827412566) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1482805) (lf 1144036915530023070) (lf 3424567)) (node (lf 6375596055) (lf 106115691405487) (lf 9224444023324234498218) (lf 3359079))) (node (node (node (lf 1122313) (lf 10201194520) (lf 1122313) (lf 1122313)) (lf 15503646887) (lf 1925325) (lf 17114816699)) (node (node (lf 14161240211) (lf 13087752250) (lf 14161240211) (lf 14161240211)) (lf 7449468967) (lf 999917328870719638) (lf 3293455)) (node (lf 972865490711134356) (lf 1396149973036613654) (lf 15772442787) (lf 3473729)) (node (lf 4362346527) (lf 9371810785588751548590) (lf 68726792233005) (lf 3539313))) (node (node (node (lf 86321394720901) (lf 13892812828) (lf 86321394720901) (lf 86321394720901)) (lf 127555161342088) (lf 14832738501) (lf 140754468831452)) (node (node (lf 99516071190675) (lf 16644571200) (lf 99516071190675) (lf 99516071190675)) (lf 4362477613) (lf 14967070875) (lf 3277083)) (node (lf 120409073885339) (lf 11585104751532957909018) (lf 13208364209916567142438) (lf 3260747)) (node (lf 106113677893777) (lf 140750441922736) (lf 131407411994799) (lf 3539325)))) (node (node (node (node (lf 872488965) (lf 12885426183) (lf 872488965) (lf 872488965)) (lf 29140078338083) (lf 6778626117) (lf 2056419)) (node (node (lf 1695903) (lf 139649520484396) (lf 1695903) (lf 1695903)) (lf 24741897609229) (lf 14698602707) (lf 141304224751809)) (node (node (lf 84023517438318590189256710) (lf 1695844) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3959840803) (lf 121510666272924) (lf 3391789)) (node (lf 990879889489084556) (lf 69823350956087) (lf 7449960547) (lf 3408225))) (node (node (node (lf 13221666949) (lf 16912449543) (lf 13221666949) (lf 13221666949)) (lf 810742502000967812) (lf 180326886834184) (lf 8523833451)) (node (node (lf 1543675923) (lf 12214362166) (lf 1543675923) (lf 1543675923)) (lf 1062946280693907596) (lf 122610110882003) (lf 3482023)) (node (node (lf 1261021641035644936) (lf 16912449636) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1387137825643986964) (lf 193520355475488) (lf 3359035)) (node (lf 10805829783) (lf 106115691372703) (lf 7315742765) (lf 3506535))) (node (node (node (lf 9739988966106397196292) (lf 126454038577176) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 11879637157) (lf 1925315) (lf 1711436586065690716)) (node (node (lf 29139004465171) (lf 12483067962) (lf 29139004465171) (lf 29139004465171)) (lf 16040468655) (lf 16644776088) (lf 3211543)) (node (lf 1269787) (lf 100617327796375) (lf 57731139018789) (lf 3211591)) (node (lf 2214830097) (lf 9371806279240076607646) (lf 138554371817644) (lf 3473779))) (node (node (node (lf 95118293049477) (lf 16644276252) (lf 95118293049477) (lf 95118293049477)) (lf 32438613270563) (lf 15906480269) (lf 1720444884832075870)) (node (node (lf 99516071190661) (lf 1695939) (lf 99516071190661) (lf 99516071190661)) (lf 11879702701) (lf 1810525) (lf 3522845)) (node (lf 981886983952621714) (lf 105015911276715) (lf 1071984270166999238) (lf 3424597)) (node (lf 864779649745617040) (lf 140750441808032) (lf 1144045712696787118) (lf 3441023))))))
set_option maxRecDepth 524288 in
private def p2228511 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ec457c85670a8e251a586c64b0c9a245c49788b9162e03bc5864ae1913e17245704b178c96193448b892f162e2c365868882941328242b34b178c96194447388b906260cf439786c10f062c444a04b158c96252c326865111ce245c49788b912821a7c586888301de0c4c19e872f0f4e1e0c5884b1388322842588c50d161f10642584b0d92ae19da585c2f707d92c260f383e6960f0e441b24b0589b218c2581c13d021a0d9a580c69f0ced2bf6328864b11ce0c4c48b892f15fa29b257fc08305820b0c13d82ef06f60fb40af81d1033d2bf62ed8941134a227a57cc64b125e193430f8af9086e10a457dc5830afe0ba42ff4af98832250257bc13106d12bd607584ac95e728cc4bb4af1825a0d9a23fc1f50cee11fc0d14149829209ba3bbc24f06c91ace22786b30eed2bbe04182c295db0b8410a829a82ff07140bf4aeb8f4e1bba574c9810dd52b9e14882c095cb0c8c1b44ae3825a0da2570c5890ac615ac2a382270b26226256fc63d072619844c783e495bb0124025835495b71594308866093ef18544fb49878622261a56cc0eb06851e1e3fd878695af0cac1da838895ab11ec2d6846295a7032c279817a95a307e418583fc8e97023c1d986d50f921d2a567c1c3159b02e40514acb8252028a564c1d107cd2b1e1cf83e48ff31fe43fd8726958b16c43154ac38aaa09442c14ac181720b7c0514abf8bd6149c3424abd8fce1aaa55dc2fb0c1d2ae61c484f70d2d2ade31b8660956b1f8c3f84ab38b5217fc17582e5070d2ac605680ab07d52abe10182488393072427b8536955b125c25c4aab83da028a554c0eb067a186c2564aa78a8e15ca552c64306e92a8e30a86829543184430a8567153f25ec19d4a9d85d20b7c13b4a9b8fe21dfe3f1877e95330c145404a97874e0d4a54ac6150cc52a4e54480a3152305c41e4838895130a2c5444a8f85ce09da546c5eb0c0d2a2e34d89e28ee71dcc2274a89878e0e1a37ec6c10df92a1e1918346950b0c4c1a04a83879a0f3c0514a81846209ba53fc32f06cd29f6146838c87730edc1dc4a7b8a4e1a0a53cc1bd14af0e241c681c114ad29de17f80a294eb0f2c1b34a7384a60f1c1b1459d85420aac2ce828894e303e41a34a6f868e0d1407c895e94db1934327846294d727243f54a698d360fe4533c3c3078a028a532c277042209e2531c50b0a85298634f862e93df13fc2a147b793de1eda52fc3b506cd297612980a294b726b42564a59935a0d0252bc2e30145295611a83448df71fbc37d4a538b7213fc3374a5184ae09d2527c64b0cdd29361a189d393a61ca23b1c7c90ec5292e07b83489493195c1c749d38d76274a523c6370ba61982522c98b0ae9290e28b8a418c7a198a51fc7d30fe528f6127832d06d10936126826e94770c4419f4a398d3e18c2512ca250f6128de1e08690946b0cfc519c97b0acd28c6191834487730ee40514a2f8f621f4c3c04a2d84a60ef41b54a2b8f4e1fd2514c2dd144f07040514a2586821afc39646ff8d861bfa511c7f30e471f4c3914a218606028a50fc7cd143b1fbc3d64a1b84660d1250cc7ad0d761f343074a1787760e2250ac6bb14271e7c2a146bd8d7a1e82508c4970959283e2a388f4941b1b7c379c7e70de5282e3a9871f8fde1c7a504c6170959281e19480f7068d28162a189d593aa1df2501c305046e09ba500c9650ea51c5e3f3871693ff0c14137499393261bea4fec32506891ebe3f187ae91af235c40e801a93f71af43bf84b093f3229445b869f11691c463e4871093ef27341f249f58cfe27ce4e4879c93e307240bd49ef8ff61f2a4f6c3a70d0527ae09e89e98e661fec37349e7811e113c36887e70ee527961b28369039604da4f1c64b0ce127864c783ec930f0e7c4c383e493bf14fc4eec75913b71e9c3d249d98a7e275e3f689d58fde1e7a4e9c75307d927464c687cc939f27243e549cd8d0226ce4d987f88f771f8c3dd473d8d861cf24e5c50d03c214fa4e4c7fb0ff1271e3dd87e30ffd271619183669387194431549c18f6e15ca4dfc1c501a204d239bc7e30e6d26f6191825706ca160c2c2855305d617fa4ddc4b913731ffc4dbc7e30f1526d62dc867093671fec3a847318d861cc24d8c729135f1fbc374455d8c3a198c3ec87fb0fd5156e2ad87f10d7a1cac3bf833b0abe12a22adc6630cce18542ae855b067612a44d6c99b0e5d26ae28b86629353087413c49a78d8a12543b2c7d90c391b663b286b9811e1ae436c49a5844e0cea4d1c21504b926862b08666933f125c30e499d92d21fc24cdc6c10f052666189833c932f0b0c15f8213053526460f38990932b263c1f349938fde1d4a4c8c3e70cc6263e3a9898d8fde1fb24c5c7ab13131fec3db498786a226163a889838ff61cca4c0c7e30ea925fe003808f0d561f9c36846af800e1ab635786ac92fb15944bdc72d12f31f4c3d8497786260cea4bac311067525ce188833c8eb71b0c3ad49718fde1df24b7c007089e1ab43f0877492db036c1a4496b86220cec4b4c6bd0e551ade00386b90d6d259e31e866092cb1fbc39447258d9e1f943924963846e0d124b0c32d06cd257e119823b0035257646f895b883212a222fc45f0035256630c835092af146428d846292ab091c2f685728a2314442a149538a0a148c29f495185ee0f924a7c345068e03dc07f82330035) (q (ReplayFast.packedGroup 6 0x23a367c6cf011d1ad6369808e800f1ad400346b18d62001a591c04916452a4e1958a92965310245944ab389222aca55cc65b157129e604f8a7888ff146c23f4bb186560d9a091c1ed02452abe0238aae95cf17645734a8986562a22539c32b14e52a5e18c8a968493012c124411d80920472125c04b049514b6243852c80bf011c02f442d809a10b2090c0490241047e024811e959f0f2c5d84ac189222b0252ac48f159d124e1938a5480d3013c034448b8916124a09bc051026d04e60288138826b014409a49a385c2268a2fec4910bf90976029825c8a6f123c29b44a3881e128a211c40b084510962058424884f102c21345ff892217fa300c4910c01156620885588a6b123c29a442f881a10ba218c40d08612d7e1728b5e9697013c5a54ad383222b4a0e4c48f039126fe02889be977b17ac5534bbb964a198a5dcc25704e12ede24b811709712ed6371838b8716023a5d9c11f157b001c55e86de9763195c34b46ab8d56001a5d7c29b057128a6031826e85db179417647478eba1d1a39fc7fb0e7d02e605c8a2894ef0c1c53b4bad8c321592383c13106cd1aa6003822d0d521f943834b85970a2c9a3b2c7fb0ec92eae14683868d5b19641c3428f851e086a1ecc169000e1ab437a43d787b202741eb4ba980ca056a5d3c521099d2e9609983669747188c34944f189e213b43494b1f963e0cf25d0c47b08fa0afa5bbcb770d26094c3118364973f08e41374b9d825a13525cdcb6501460cac1b14b6591b62d925ccc32b156b196414883868e572ad4395436380a2014c1b14b978cb216a43484b9580ce0552381c49912dd07ae04781eb0d9e1f943814b93812a024c1ef46d58bd623821c5c7c90da90e161c5862307092e462938b58956b2ad45204b8f89e213cc1c44b8d91ce149c46e4b8b847209e24e0c7fb1381048e07a812302ad2e2631b8662970f01fc11c82c0970b184c32f4b83892212342c24a5d86ce0d940948a5c969f2d3c06c4b8184a60d925b1c63716c52dfe0e580a296fb0efc1de80a296f7014c02a858496f30c2c5104b778d2a1a4c24886230b620d9412b85fc96eb0f441e980a296e7019c05d4b718b9a199a5b7c66316db184c2544b6b892e12ea5b4c2ef0c1d2d9e12a85fb0b012d9640e80a296c71cac55a866296c3043429084d096bf16cc14b4b5d84620a3415c4b5b851a086a5acc6370d052d5e03d81f303452d5616486088d931f843644b538b1e10ac5a8c437096e1e1c3b3478b8a7e1af635e878a95ab188420786730ce213bc56a4b4f833a0664277847d0a39285626984d5093e14da3f6ca150fd92d3618283f6969702d4019814f00d12d260778497168f0cf45a2c9ad09551e962a187a50f4e1d641f347798eb60f9a227c779089d2d0e0a08ae907d92d062dc8674967f03ac59cc1430ddf2ce43774b3d86222cee075833c96731e9c397833c966f0c441aa4a2786d20d9c1738a26966b0d8c13083489667196456b4b3186460d22597c0eb02852cb63d885649657125c20c84ad145e158a594c54d0a9e25ba593c50b09552c9630984aa9647044c087897e95fb106457e478389561e0c3d387f50cc52c8619f8b1f8c3612aa58ec52109ad2c6e08b8352963310ac2ba4725849e2792180c3090602028a17ec2fd0e4a023a51fc5630f6328fc3d846eb8dd61f8c3d08542945728ac3774b158b8a1982378c7e30dd51b0e36186f08da31b4404747339362050a362c7330d8a1d441f34b0d8856151c2b84a6f81060b024c0c5db15dd253e06483468d77192c35d89408d8327742a146bb8b221aec36080db0c460d1a35dc6c10c462c3435d477d83ce10fc1f586bf93021daa35dc4190efa1aec3cf864b12961afc360864b108a245c311862f14de253c34f888310ca23ec57dc1d9135f14342a146bf8c961afc4a547758eea113a3ecc1d907cd1eb631183448efb1df43d68a088d7f1b04328864b11ce188c35f862d068e1f641a2495f940a2c3a3ecc589125e211448b86350c4618844af859304c603244a3843106d2134c468893906321f624abc9af0ef91afe2c486c10c96188c35f8347068a036c10e8afa8d7f1064360862312ae1ec435f8781162a036c1a34b15896213fc33b49578d82188c4ab8b0d843a0d1257ec5470ac5255e3258afd11f6162420c86c1125e245c3268623068e19dc06d84ff12ae2824441877d03c2285257ec58908321b0432586230d3e0d1c1a280db043a2bec33b84ff161e1e0435f87b10ace151c2c9894695f7106442289170b7215ac3d886bf0f0212c42868a6f1105267e326864b0c3e2bea3ecc42b0832151c4cf87d90d8a1d9c21b4a6d825a134a360c64b1172245c4978a6d0d8216e42ed8afd1282227c396822715ff1afc3d88ae095f314e409e4ae1883216442b54aab81d61ca60f3813c8d83192c4a58b0d0cd62c5447d865111ce245c4978a6d11722504189864f0c6a10642c88aab06762be4394872d0e5e18b435d86bf0d821da43d88783087e2b84504805701b603bc075888310ca020c0ac81a102ff03440bf4aab862624bc422821d044e227c57f833d01b603bc075888310ca020c16082c303460b6c1838aaa95ff1cac4c08227113e087418987270e5e1b14360873f0f062bfc4418b1781de2c4257cc64b0ca2239c45c89410b221064189833b0e521cb435d86bf0ed2) (ReplayFast.packedGroup 6 0x29c43cc4c9d90fa040464e4cb190d604043e94caf8a1627ec32f4cad8eda1e02655ca4313ae3292654c329064e1f6a653c1e514c532960ed8a6299471a743174ca196fa0fe24c8c50b132127ee4fd87f0993f1fc43bf84a8993b21f407c87c49937126c2564c9987f20ffc1848a66992f06a40db853e834f0e5c0d383e6992b0c7c2a5870099270c8424d8700834f069c1bb4c918a92158a647c6170ae932363ba854b0d5d318e1a2834d06520c9c6314c8b86521f72644c3a70d01078e0f183ec990f17a43404c8587820d9a641c5150b96197a640c4870a7531fe19487d298fb101c20184a898f712243034c51982a31444f34c799122203c44689e698ef01740a14c758c2619143238467089d30fe6148c3f0b8e1d72639c0dd12dd31c62e385bb0ac2113c35b849b01ba12b2637c92b0032003c00b801a98db14843414bc18c9e193442c800f178131ae326864f17a531a6326864f17a9319e2ec8bd498cb0ebc1d686d098c7040446b4bc190b219343278bc083bf077c2a14c6183c20f9a62fc0f902021f7262ec5010a7d316e02480470281316620784110c55315e243854098ab142429d44678956119c2564c5387222f72628c407080612b2627c0eb133113ae24c85010a4a13aa626c4970936312e55e8120984b190c0db8c24989306ac0d68682988f1224243867e988b101c20487649887190c2958c249883190c1d485ef0d0130fe614856b083e1d7261ec7050ffd1c4611e834c8def190c1c9831907ce1d444c1873f13922a5c1a88aa506ee30d43418681021e044c16b820909ce05a412587110ded30ee0758c109873171c3ba4c3787321a0a61ac39917e12f8e0ed850d17c530ce5fb860c98630d1c108803d01f2006a617c7930e5930b62f5867e985707140cf4c298b7615242b24c27893214042554c2587561a0a611c07d132d30864e78608983f280419d47d987321f6260ec3ff07f20efc1804c17982e24ca60dc10d06d92f4e4778bd2982326641cc8c10983328041f24c17892e2fd2574c00f15d130560248047027d304e4e98998982328041f34bfb97f6134a607c52b024130361d083a30d69302e50e876898131e044bc8566980f190c1cc8a7a97ab22b45ea4c058b5217f2601c36506d2072c600c0c9026d2ffe4628019001e005c3e946e78f0e1b9a5feca1f0c112fee0998bf98a6e133a5f1cbe30c192fde4ed87d497eb039428684aa97e7190c53d4bf18c862f725f7ca7b118d2fb62bf858305d217fa5f5c67f137212da5f4c4190acd2f9e25486b717cb1404284844e9367190c1cc83e513662f725f1c7d517c3276c2a14bdf8bde1ad25eec5eb0d012be608b84970e4e1cbc3c38aeb13362edc57c84aa97971dac3ff4b9b801e2e6a53cc00f14f12f0e4938bcb17852f6e292852b13cd083e13f854f041d2f260078bc897b3126c2554bd78d3e1a6447d4bd58032005c00787c897a7006400b800f0fa12f4608080f90fb52efe46d8bbe979f172457046bf8d7e10fa5e6c76d0dd92efe5e58bbe94e30ca4538471b8b460a1e003871b050d2f2e33986770c9a193c2ed800e9793005c00c8798978f05a4506811e978b10fc2538542978719cc33b864d0c9e176c53c4bc18032005c3ee4bbf8ce619dc326864f0bb62e6e00c801711ad2ba600c80170f852ad627383d894f3006400b87da9493106c25846d9890a1b642164a1785ee183a4d1cae90285245e0e280d10271244e17985bd13cd243e18382ff1735242e18283f4920f0a34356801892070ccc55a801691ff0c443f4833d12ca1cd2475c65b09f9230619583cb149122a6199833108b9223e15a82b3008521ce18a83170d5d215619583cb0cae0e1a413c0630175208e32b8a16901b15243b247fb8772028c0b8838482f313cc32d81790fdf0cc41c647e986220d4a3f3c31106a105e632d845d02f21f96199838c82f305e422e47e385160a343b980a28fc3026453c401b9082006a3eec8090fb91f6e41e87da8fa720643e947d190421f423e4c8150f911f1e41887c68f8b20e43e247c3901a1f0a3dec8350f791e9e42287a68f3320443cc4463905a118a3a7c0450e9d103602a840c8803209420047df80a6268a217c48d085d10c624684308ee720b43b9442d890a10142164463904e118a00cc01908c5003e0078462802f005c231401b9226006a3eec85500351f6e487801a8fa7230400d47d191d6006a3e4c8a900351f1e481801a8f8b242c00d47c390e6006a3dec90700351e9e48b801a8f33223c00d477391fe006a3a7c8230035117622e801a881b103400d44018802006a207c40f0035114e229801a8817102c00d44118822006a3a6c74f0e991c563a787148df31d3c37c46e58e9e1b92047c799011d001e3cc80068d631f24358470f8fc21c3a384c7e10e111b863f086e08ec31f843b0475d8fce1dca355c7e70d551b763f386dc8d9b1f9c36646cf8fca1b3a0ddc75d03751c163f187048ed71f8c3b547018fde1c0236bc7ef0dad031e3f780c68e831fbc3a0478f8f4e1e3a3b7c7a70edd1b6e3e986da8f271f4c3e847918fa61ef23b6c7d30ed913ae3fd84ea841f1fec10746498fd2192230ec7df0c391c163ee861c8e031f6c30e45a78f8e169a36dc7c50b4d1b5e3e185a689d71e4427546d38f2613aa107c705041d06ee38081ba818f1b6c063408f8dae))) (q (q (ReplayFast.packedGroup 6 0x30c0b34021892e18fc2f48cbd0ffa200c4b8876f186610fc256802100bd153631f8d32849315043ce87a1130627243b582490bca17ac470854d0b0a10a446f8419086d187624b84b68a9b090412b88bb073e2a8c1a842498a821e8c3c987a10ed61e744e489890d0a18341cf82ef1176092402b8c33087d092613b824104ae238455388de841730cc46c88d510361b5434c88e7082e2e3451088d309b2213c0f3862d0efa2f14292852b1872082c3b689790f2610fc306805705de0bcc13c86d1043a30fc46f420b83ce206c46a88d90eae1e8c4008c910a861ad436885090e1e1d7469d863f0a9a0e441cf88bb041615cc4c487cb19f5082e376824104920dac105810d0c3a129409e4d15886e15c4686c9890ecd30e646c88d510362f14295852718721d5c3d185430a12324436c8bdb086e1dac3e78cfb8c0e16ec46f4c9187420bcc1f54c398eda1e4c21b860d05e61b625e2c52b0a4e17ac2f785e90db22f6c28484150a8633ec21b477d83ce0bec02e8bc50c1a19f43be8c338832237a5e2c7d70f9e1f54361876b13b62f140a1481d8b7630e220bc6331a1a1b5434c88e71442234c69b83a10722345445d86330b12236c40e881b11aa23642b685eb086230cc2908b8d09aa133c099862906ca090412988df0146105c2a38419014a2f6c2b985bb0f7228746484c338bd60e841d185891036235446c8d3d0cfe18fc3208c3313ce105c46f4c3383d20bec61985409a7b200c40089db0f2615041f1860c9a6f1b5434c8a2111a618cc2c488e71036235446c859311c2237c2f585471a6e0bec17984171a7620043c885730482106469a4d3b8bd62f74342863f17b5105e2a385c7082e2a3450f85629a6f17ac30687cb0fae1f344e4875b12e22f7434283eb0c2614e44ae4d338c82279a68ac6330b261b5434c88e711c22884469839f0c66162440e84311a2a34dc6994d3993e6150269bc5eb0f821eec39e87ff17ba1a1430a852106a6043426a4d339a6617ac1cf85891036235446c89550ae6090446f84191a6a2f7434286150c2618fc29084d5021a0d4c39a8739130625c43b6875112ba10fc2848ab117b534d63fe8803100228743b787930ace10fc306821d00ae0bbc1374d338a8e237a68ac8e70bd623745c68abf0856200c400878f0f2212dc660c6170ae1318e320867e935326a42b34bbf822e2c6c30d84b88ad3185c2b44aa98972184c53d46d599f218bc31888e10b12237c36a884f09b2237420c842b092e10dc5a9876919822efa36ac8df1442234c36a82f711122aa4451823718c6042c4364bbf99f214842938d149553288446981e711be1b5417b888908322aa43cf854309fe2efa377c6ef0279346e1888d1a9a2b239c35d868f0d2619bc2d48d148dab1b544278cf911c2163c69a8d330b72183c3e68a1d15fa237a69ac60d0f96262467c88e10c62136446f8b0d11b934ce67c88e10bca17ac47386bb0d1e1a443378631039e13b426c853499f3164c31746d59442234c0f38cf907da1d644ed854309fe34cc2dc866f0d7618bc2c485930daa1832699ca2111a6079c67c860f0b1218ba67cca2119f2234a698cd230c1926161f589850fd134be290868e9a5b078407783ed1a57280419e4d298b921822693cbbf111134964b884aa9a471edc2b84d21878617f2660c4ff12e22572510ca2111ba125c53085890d3e164c46f88e10a8e1064215843716a61d9c2908b8d1312192c6604d098ae21efc3dd878f0ffe12dc534c6131979288634f8a21160a213a3d6c7ad0ce1288653085890d3e236c40e859311be23842a38419021621b468e8d090b72158c3d787cf151a239c5348a671441342646d86770ce2146428d8d08821703940854d1f935a2c3a085c1db0a1a257a082c1050016042a650cd1d19422df4510c1ef14420fda68ec1f706160ffa301c6030ac9346e0758af91675346624b84ab096e345e4b887889a2b0bac2fe4d1392ca2cea688c5631a1f28bc2544d0d8b2623824abc1d90956255c09e4d0b8eca1c9a5f4c54717d134263268b9a97ef14340f08bf69a0f12e4373813c9a0b09c413a80b700d1340e0ed813c9a031e3c3df4cff8d321a425fbc54317ee183a67ec6990c6133ee3b687a299f333ac1f64cc199821a3a67bccf5130a1f9a67ac39d19e7075c1f34cf1935a0cf2677c1e7167d33b61f4860f19d71e4c3ab4ce987ce280462749a393060d42170c2e705d21a42073c0e7149a0fb401189a2842b0b8410a4ce781ce333c0a186e912ca25c419f802f15e93396114833e999f008c0128cce99c7338400d8bab86622eaa670c33302e60e2266fc0ef19bd085610a829699bf0e7c47f4cdd86220e7c1a94cdb839604d266cc419085628443c0876d086d335e11b89fc99ab1d5c3c9860c955325944b88aa899a700f40814cd186460d9252fc32b14bd333e52d833e80eb06140c481b100ea1b343684acb81ca076c286895f127d096e0df813481a7034c09c411596fa0d941b3825b1595044608a811112fd0c6e18d831d0d5527864f08666999b19fc665c9cf0c0d33262fc8690998f2adc662c9d10c11330e37887a0998317942b84cbf92f21fcc3304cbd8a4e19fa65dc66113a2181a65cc4b1184e10544f349fb81ca145c4fd8a42996f158c30b84a88a0f12642838c9f0cc532d64e7860c93eb27d429d4cb390ce) (ReplayFast.packedGroup 6 0x37a6119823b0f4d286e1938a1a9bcf04046ee4de5874e2fca6f1c7bd01f221ea6f0c6511b55377e4358ddb94e2376c19387d31962377611d834c9bb721ac5388345068e08cc6584c3d8c86301c18c8c3c9bb313fc3394dd78bca16126eac8f105ee22523dfc4970f7d374e6e882f717ae23e26e8c89d0d32227a3dfc5270f7e17ac12086ce9b9f23d417b88989b9b23cc17b88968f6317143d88dbe9b97362c1fa47bf8bd636dc3df87bb021a1ffc1b38391157d37261d38bf09b8f16d417182969b8b34dc3e34dc3876a0fda6e0c6990c5d2aa62858aa89b7f17146de4c6598ca1b4429586829b7b151c2c58564996b32d429f4bc5978a200a534c5c50c6e29a26ddc64313e536e628689f29b6b0cbc6da4a6994d2197a6dacb7d1b6a028a534c5eb0fd626246db47bf8a4e17ac6db87bf0f761e3c3ff8a6909710d6618c83a706b136de2a3858b0ae536d609783668f2b101c20184ae8153121c35586af0f2a14b41cc837507d20b1c05486b49b6707a41f18375040a0b1c4bf4db1838a04da12cc25906d12eee397896913361fc45dd4b7b865a1032264c271016e09d2217c2570b2613245bd836506d6189c028842f0b052dee2c98b7b04ae0bac4e68daf8b0636b602a842e939b33e412b89cc96f7095c2c98d2516f610ba680c52703c218dc57bc51313b12b1631b89aa953b2b142ff44c984ae13244a7c32f15ed13262c98633137a33e412b894f04ea09dc54e8257139a160c264836906d60cb419583ef081a340411c809306192736313855306ca1a2c2ff49bd84ae164c69285810992189c1b4494f8b2618cc26c894f19f2095c5c18057009e26f4264836906d6189c187832d06560e442c0840d00421794345803500c609c45be82ef139a211c4378cef10d127366d681e107d21d4c4b88daf0c8627326d7c941162e22e24e6cdad03c227341f44dad91e621442c88be2937b013c12b8593170634942c1861f0c4e15541b4836518b2072c17580630145253e2c9863319f2095c5c1832306d20d944a78dad0992349434589bc9b5b095c191836900a2164c31989e5029a10bc5288583047608cc30f8c58929f095c191894f06d136ae192838895d321dc5744d098cee19d4316899e97d713ac29d4acd8856149c68486110c2e2faa0dec1bd159931b624a861318da13f26d4c6510cb631ba6d3c2e305ce086a19ac019002e003c231833518b1170631c85c10cc136962568da38c2e158a6d0c56118e212642564c8d8a9232326cfc30b06062df40518d9d82520daa6cdc5051b33149429d41dd83ba09226cbc12902b536560ae81bf02b1364e12b83649b23106425640df844608a443986ab01be0cf26c7c33b0c32159a6c6c2230d5d362e0fb81ef0145238e01088e29b1302b43074d8783ea0ffa4f5c3c107f20fdc4f58ac09a4313b42788d210d1d3616055854096971a7467c8305193208dc1a2834d07ee0c9c5a583c304ba09ba6b2c24104e9244e1ce89130a0635926c1c6390b861982489c6630cce18ec4894d8183ce298a6bfc1e707d935f63cb852c9af70c2c181869d14ce0fe452a86930d2a194c6bcccf90bf935de2c58c209aeb09c413b803500d12d162858b448f631ec455b4d73931a25c42858bba9ae325c44c68bba9adf088c19d49138b96244a6b6c1e71ad7142c29f4d698c3612ea4f9c68313e614fa6b3c0dd01d21aaa610cbdd0bd63082605c56312bb302c21b40218042239446f85910b8a1064285895d0cce185c51f4d658a1e35026b1c917033935862e289d18a1627426afc5030c76198a6aec50f0b96199a236c6630cc211b428187749ab718dc39a8737131a1ffc331853916b135664b884a893a318dc32f89d11519355e1f283ed19ea0e6c0f489e68aef17ac2bb4d55839a04e26a9c69d0c61354602b8d4f83a2055235ec6bd0a753536294852313cd352e3c887808e671ccc1a14d49975a0cea4f5c1bf038627aa4aec4190b221714285895d0f021dfc4bc87f10ac6184432f4d47883216346a2c42b086d2d160758b450fee1fc4398877f163d2d160758a950cc62cec3098b449a87079c2a14d3f8b7a34fa6a0c2f31226279c69fc6390cc134f62f785e913cd34de24b850b0f0527664ec86629a6700cc01e82749a63163c5464d2b8fd627245ee4d258b261612680c68b05d60f6a67dc143028203740904cad995a10fa65dc5eb197533ae3b7843e996b34943cf49d794c6275c33349c78b8a2bf453189db0f6515de5ee89c70aed30e62c7842b0bda34c2619c0bf023910f62c7842b08792f164ed853a8d1b04b453684d50c521a341b34bbd8cbe2e8e4eb853a8d7b1af425b4b8d8b162ef2586c5eb16192aa63d88666954f2adc1cf89949443142c33349eb97460d9a4eacd01097926ee4f587e891b334ac58447798ef2201246ac73b0e6e1e3c3ff8aa8903727742a046d589aa134c50a8629039e2e92367c36506d20e4408689bb0d091b2e36786cb00e518162c98632882f1e743d489c90eb61a1430283ea84930bec1f640218042164446f420b87d633ac30541678eb60f92010c6d5082e18b451088d30d32239c40d88d511b2082c12481d703ce07840f4884f09b2237424b877d0f461ad436886c90de600840b3875c8f470e842f782f3196a1a123bec509082a3154275c9d50951059e32085010a761e743c384eb155a)) (q (ReplayFast.packedGroup 6 0x227c17b8e3b02ce1ed2559c5c916cd130649f84c1156623e2260c38f128a286c45b892b120e227471d87b50e62089c19883e112ea233c1278365079623e417b84c1129a17ac49f8b679c76162c5fe4ab39256241c44e838f128a004c50d88b70bee1a744a6858f1c9a24fa2fbcd1d077238da260c5c9127d0e3e6d7855504a2164c2c1858117060cc400a838f0ca218cc3158cf91d3a130434c89e5156617da264ce29078e028a1c7cdaf13d222742c984c9071e1a8c67c438f84a22e0c4f485550662004c32b8b671506028c6fd817104260e3a264c2510aaa164c2c085e50992087449f8eb98b923ade57085911d671ebc3e786069b5f155412885930b0616041988ca30c663a746d784c10c56196475b8eb3012a35d26d7c55504a236ba4f0c50b13c117de2aa83310c4219d4277851b00320a543f785b70bee0e1c0b883dc9d5f0f944c78a469d1f06d409e4a7d9d1e36f253bc0eb10b9241e53e8013051a241c7578b5d017208c453b82c102e23ae2500ca0112e53abe14689071d5e0e1253ec013001a29f4146890700323abc3f74ebb8e5a25a44bc87f115b526c64d8813c9d53241c5ae8013051a241c754833114ee05c41c2838d017236a475cc47b033d3ade32c86570bfd3ad64c189c919ba2d865b086829d670b7c2ff4eb181d62182754c28d120e08c41604c3381e2038455ecabd1865241e009800d14fa020c754890693d309444f44eaf82e229de0098a7716b90afe15f82b90b7208742b24ead927a17144a44eab86222c6a754c28d0026003453e8331010601ec00c83b91506155c3f78659038e2a4c1ee8da705d60adc2db4ea791f62b3447a4ea58bb6176400c4ea397ba22ca750c5c50ad53a7e1888c1f158d3a7626c8dac9d371a643258e998ce211ec3394e97874e0d4254ac965131a2a5419e4e95864a0d1a076c0ed10e53a4e4d8834294fb05dc32d88a914f936860758ce51b420cfa748c0dd17b1376e0c08dda9d1f17ac5fe4e8d8862135a745c177033d3a2603f82c298ff0c9c63f4e1f8ba6387a590c97116411fbe32c87ee9d0f0a2c15c4e858cb63a0e0bb83888d5b16b4356407780ee068a5bfc04f07fe0fe416e80b716fd3a061c586e3024139fe4a0839f119139f628786669cf7084400d4b5b94e2286c6f3801a93d30cc42aa823116b505060a089e906ad39e639e87b4969314345a44d4182ee23aa4abc0e512ad348632a8d20989b101c62649bd8b2626f25d1c6570ca619545cd45e38a1618dc33185271745177e2ef84570bc532e617d8d408f2b1e5465c49c78b1e271a70dc5911c3534862308d209a7b122469e4d4d890e3532088c0490221333e0788cce97b7121c5ed4db5802236d264cc69d193133662c78cd8989b012462649078662241a513ce03144d1c960098724961b162c58645078c76141a107c31f041d28a61838a2895fb163457e46d9809a1b623f0c0930fc1317e07e8c5e9793224c5e44b9b91b62e6a53cc92714f136a632c8da8886301542184e7787ca0fb41ca81e90d693986497800f1cc1255e28b89569a97151c24b842b083215d46a584ac897710ac24b85470b1a10642b387ab0f661e1c3b7899b097610ec256810d00ae036c0ac4e7581fe08ec1a44e739ab21da2738cbcd028139be148838c9cdb2f5c3394e6b83c2150a734c5d90ce1399e08b8d029ccb163c21b46c58d8a1f9a731c99d0ccd107620e82290acd39864978019002e1e9a72fcacd115d39765668930890329c450d8de70f4d0ab603c800b008200d415682b3071202ec240818f02f513d60e784f50a6d396e1cf898499831e1c4c48cc10975396619787da9caf03ac6c84e55876a0cac1b24ccb99961a12514c2391451394e6fa827104621f6a3ddc7bb0ffe2fc26d0c2231b413946314835f09ad393e39887a89c9b172471d8e4b943e2a324f2ce0313c939265be8ba501450f1e1958253078e0d92723c7b31c8b276c2a04e438aaa1042656ccad0951390629385409c7f146c33b4e3d8c52133a71dc2270b9236f271cc69f194137b65f88d358a8e200469a87911bd938de1fb83f90606362a566c58f0bd62b3271ac0e5162138ce5358bf0945f28bc5704725802a1c92718c4a10262135a5f4c58d17d126f64de86329c5f07a42a14e2d8b1a151c58c4e2b8a4e29ec30984b69c530da40e583649c4f073c26b4e258832142c2c686649c4709740068e2180d2299270fc4190cc9378e43d81011bc538167028b309c3b0ffc1fb83c31b15386e20c8cad161d386632586930d1e0bac2fe85a90ce1385e251862a9c2b1e3c3d94ced83ce33b2709c5e51a5d38462e48227144a36f2707c32f026d199633287f10efe1ebc65b4e0d8c7a32fa705c0770331348e69186069c131a4434781cf0a69381e119823b081d275e28981e113ad2dbe4b8898d16dd381610e8df69c07014402983689c030d346ffca1b196137f60ed851313ad37ee13884c9061937e612983d106c92aa62c58aa915f937de2e28cbf1b7d37d6138803504ed1c9619687249be70c1c0318b8a8eef0cb43bb4c8f991e12ea3dbc7b70c1137c610f86ae9b63173455b4b3381a236c23fdc32b076a0d9c1b28253049e372c182830b01461fec0e28b33052d37be1b289891bdb09046db4deb874217cc3404cb583c2143465a4d778c6e17146bb4c8b869a0d1c119823b1915) (ReplayFast.packedGroup 6 0x3044934183931a2e22062c58f13a1030606088ef091a123c2488183115a0314491850f1a4a164c2bf891f118a090431285c50622328c4978ab70fd61fdc3fa89830e62276c3f38355134a0e44086889309ae0c141fa891b03a23902062c91f018223bc1ea877901890f562c58d608307247c2e280c111de12342488183043a0f5449185930afe328c2a2892f156e1fc43d785910ac90f5610e891f018223bc3d880c50c7a37da0c1c3450306164c49180c111de27f446d891f091e12443118323118a0f54497869d0d1d0f5631e85c5156e0e9c6954183818223bc4fe88db123e12342488ca3125e0d143138d05064615fc13888c512460bbc1d38d76818b2e6c49740c183062314060889305ee1fbc48f40c18182249c0c188c5123e17141f0848d0142027c247849119ae236c1ea863d0cc21fac4c180c5124634942c982410afe187c34b8e97125d03160c188c50182335c46d83930c7a0c6448f85c50cc21fac39f837506ee1fc43d7829d066e23f441485470b1636fc2b18765005e0814062822b800e1c2c11548558bd6331a0c1c183123d069e034826e8307392c2e286610fe21ebc42a8afd124503065c189230182215446240c1915a060c46d863d123e171433087f70e621d6c3f5873f062623f4414848307262b7c4b98975034e0ddc17d82f30056088c060897e97072e0c48f4def885612da5c1c18311b61de631e846d8b8a38920c1c8ad030624bc2368391073e2314195892f10aa248c2f5891f0b8a2adc6f787ea88db22b40c1892f0c6e11b43bc8bdd124621544628ee5154d2156287892688db22b40c1846c8a1f095c2c98b8288db11b4462892f1dca18dc2468491156e1fac4e48bdd1246095c692892688db24bc0f38d5b10b21fa43f3810d0482249c246848f092234944918acd123606a626c84d4830712442478acf118a11b442a83e71dbe23f44148483030625cc47f896903521fc4773850f0a0632e20c1c491091e2b3c462846d1d8a21541f38edf05e60bec0c18ee70fd61fdc4c187311dc625d2773c6671dcb171448f418381b6074422c845b08a213fc0c18ae902e6067242ac85511893b16248848f159e23142368edf05ee224c177865d1d893b8e01588fd1052120c1f387e90fce02fc0d48ee1840625fa762c491091e2b3c462845108b621542ee8ebf04723b12236c8c50ea21d4c4c18965131a25d44b98855005634fc47e882909061fa43f380bf04061abc236863b1aba1dd276fc85507c92e8e03f81a09737116c22c84511736123c2488ba307761a5a76ec5cd0cc10e3e247849107220e9c1c7892e9db713fc5a04ed98dca2f9276bc1f507e93b562dc82a481db03b41a14ed381fa2a1a768c61318593b3e32886749443123424784d917391fbe2e287ef125e21541f28753131a2882766c0ff06993b2e20c85c509522a6c32f4ec981fa0d32763c48d013e123c26a84a102692156247845109222152416c12506d11f8e416809f012e03ec07a8ad30fc60e32762c82d08b2027c04b845b08a20f941f382ef03c20aec1618ae900fe1f8a761c3250142027c22d838707120a5c5698213069535be6b786ae9d8307a435c42b185620e32744c2391d113afe416809f012e1dcc3f1823105753a7e11b834c9d2f0c6474b4cd39462334c5434e5d807a1dca522c5470856291457e4e4b88b2116c2478451092218f431b8b9b159e24ba6d3c0bf06a9341624680a10922189c19183270afe0972676c311073e0d4242ac39107262e8c34b47ef958e263c55b44c192f625da25fc05d087d0e3e34d8694831f0cc41c784c10ca21fbc25f845108b623bc34f86710ce617841468305071a063c1ff44bf8026215467684bf11f533b6009885511ea286c4528907111623cc5fec58b1c99257e75388f090ab1a7c2fb47ef89820e3c42a86018cf2194450d83310fde19d427f851b0a32257c5fe8557052a16dc300838692bf19e41f0833108b6027c05088ad1246247c4af8bff07ba37ec5d5889292bf093c3df891b15c621640f380eb12bd1fbe2dc87ef124633b4336862f123e16247254ced8ca2028404f845b08a219e41f0867319da0f745d585e099db114422d8ced091a123c198800d049e1784146821b0c4a3414566891a9a0b133c571862d1a0933b611885e08c030bac30047ef866219441f08ebf17fa0a541c383910fde05c42ab862b08c2241c33c8a1b002a16e42518ced07ba369c10e8e5d07c237344588e9f119133b61f0824f06d22b8c2618e5d0c6616246e68ced10b93afe48386510a3619d42dc8a1b0cf20f8472e8dcd127617ac2c786090fae1d6c1f283910eee39fa72ec3e11cba3af62c58e4b9c962bf272ec8991166373c1138ae11433164450c4daf8bd6397c6d78ab31bab2b3444a4daf87c22b346ea4c199cba24ea5fec9070ca2006428c85e10ce92156260865116ce241c42a8941097f19445b38331002a1a6474d86710ce6146425f801896cf1244247892f0d321a3a42ac3e10982194450d838f06622d9c44c88b31b9e251c11386991d3619c42f082950d5a21541c888cb183225d25b3c4c10ca2286c198801516ce36bc5fe88b9113e37ee1888a9f9c76089c54f4b67849e2d9a6d7c651066200544688bfd8d323a6c33886730bc2146425fc5570b5218ac34784a3097e18c25b3ca1b06620d941c883cb1172)))) (q (q (q (ReplayFast.packedGroup 6 0xdac6cf8b4a9c4b17ec6824a8194520c1c54087da9a57195c6954e238bb2299c00b800f0fb93886701890311b5387626c868d0c6107f604a81fc9bdb0e442f285210d2927764ee83ec9baf03ec030815c9b67075c6d94dcb8a6a1a5a662ccc50cc128fe2c88a3e9b6b019412b836b06d22fec69980b902a9367e0328ba902b202e401e826e9b1704b436a8d7b8c6635de2c984309aeb02b45ed49cd8b061614313836505d62732608c1e11821358612084291bad327e64f8b889a6b17246054d2b96ae2162684cb4b0e0e1f6a682cdad0b0d33562fa85530b0d331e2ec8a7899431a6c32589ea9933004400487c4983f146428d8bfe983b146428d8a788ff71fec0298e5497f7189c12b85831bea2de25cdc27b05712dfe1e5832b06d92df612980a296f706740d081bf016607fa5bcc32f16f52dd6007801700321f1a5b3c0170032003c3e24a75865629d25b1cebb06752d2e1968e5893d727ac51b4b0d80a2014c1b54ad589fe2b5256fcb3307112b562dc8a4e90370bdc6bf45f783ce206c1f3406980d217da264c0690991241e0348906952701a45bf4a8380d22de2533c0691d4929760348e1c94af01a47544a2780d2372a0dec069037928860348d9e942b01a471b4a0d80d238e219ac06906691fee03487fa93a701a46da49d180d239224cfc0691a1125f60348ca0925f01a45a5492b80d235ea36ac0690da9249e0348d8a924701a460e491f80d2326208ac0690229003e034800e802f01a400b430180d20c02487c069121d00660348018923701a45be40b980d202e2481c06916e923f60348a8291df01a453348db80d2297246ac069133d23160348a26915b01a450a489380d22b5243bc06914ad21660348a92877301a41dc40a380d2028a414c97d06751f8e17983e48ee7142c765462580d22e3c00b800f08c63162287c0691732240c0078c58892326b472b448f92f2158a246c5bb13cd120e17b89d31675116e5a2894488b32d8c19d4451893e35021acc9ad167504d63268e6881af030c0b48a0d0241030660f83ec81430e641f3409f86560da2034c92700d224bc06b88ef0cf20304495848d0142027c22d84510922149c09a89230a1e34942c9857f123e23141ee82510a8a187c313835910b2108c20c849717d630f427f850d11b621dc6708675070e1dcc2f0806501f6223a1acc1351246143c4628069022e035c477892f026a248c28788c5073e12342488d25048201a41578adf06b2236a157c52711a904d65b38069925e035c4778679018224ac24684590142027c2478451123601a451084d907ba18cc26a84cf123e108c2c48593024e18a43108419124617ac69a8c3511b6025c2dc85c911262eac1c486750ee605ec0c987e30472019402140979d662bf2034c91b125e12440348097137a248c2c785eb0b72181c3e68a1d1619025e03485b910b224bc06b88ef11fa20a424188c5073e079c31285eb0b1e181c665820b0f961f5429582fb05e627244ed86b91a76150c2228be480d3246c157892f01ae23bc312856d0bd6163c03480c1125621640f3892f115a025c177860d026a1f544e889db13de19d2456c1e70142116c44982f7026a0e444e883990eee236c14b87ef86560e1a04bc48f091a38c442c892f0cf2116404b87ef17f618b44568e210ee522b611c827900620b0a3f7c1e7018224ac22c84510c5218844b188ad1876236c33a8ebf1d12147a034c85901ae23bc0f3892f0142025c462839f00d23b1c316813505de388c6ba413599aa0faa034c0d7118a216447781e7125e1234050809f012e123c26b84cf021a04d4316800b002a01a412e827704ea0bbc18682371cb622b2312c859091a123c48d80d711de079c49784911246143c6928593123e2314120857f083216441cf862509ae04341ab81410e721cec4c1805d0eda276c3a884370a82324429586d8855f0abc67c8922871f0c4407588d8855f163c49785eb01ae23bc060892b08a2247c20c8d35186a236c6d4867081af24bc060892b0d3e33e449180d711b62e6c48d8a61123e16241578391071e2d3446288930fde39344564b9b818224ac34f8cf912462d9e566892e855f035c46d892f018224ac34f8cf9124617ac20c8dec81af0abc06b87ab018224ac2288da9170616e434f8cf912462c3657e891e855f0304495869f19f22d9c5cd84511b522e0c22d833106661dcc2f08305169a08e4137837f00620ae206bc0c112561a7c67c8b67173611446d48b830ce613fc22d8cc701ae1dcc530891f0bc21624586830504721254137841900ae32b206bccc71312030449584511b521a7c67c800b055e0e3406b8b0d88b6156431542af818224ac34f8cf916ce2e6c2288da91706248c49780a1012e116c14b82b3055e09bc48f8069161a2c1448d4cc7818224ac2288da91706116404f845b002a063c0bd838d051a17825cdc0c108a236a422c80a1013e09743ef8015031e0cc40bd838c95bf231406084511b5224bc33c892b0142027c47783dd19da22b466b8adf1d8619d25c1c69f0ce12d9e060892b0d3e39541da8a6104ce0fda497c0c1125624bc3258b6695bf116c2288cd70bc12ade311896293a30304495864b0ca224bc1cc88da8db717a436d424983d209223f7ca1b091a123c7188a871cba28c23d8c49701de12aa3bcc9630bc10f5611d8ecc8183) (ReplayFast.packedGroup 6 0x21f407d80f50f89169656680db09b222bc780887903c20b7628680a98a862c7c3cf40779a72136412c895f1a72136412c8077186e13643c58acd09b221e40f085a51e0901de054814b02520494028810d1a72136412c82dd1266125c79e852709721e1c4db879d0ffe301c47183c7014614ec30084ff00ee1f1216ec0a91a722b340a68129024a014426c86e505ba1ddc3e3895d06be09d411c8f5692bb236c6f98f5685bb01441b0827705ba028c1838f568dcb162431689310bd6025c2dc85c51e7624da054cd3909b20964054895e823b05547a68efb03da3d245be40a99a72136412c80a9065e0d9c1c8811d0dca22cc4998f0d10f91b9656684d9023a1e2c43c81e10dc91e2e45788690a4e1e2a372c4d91e0a2b342d2c4d910f20f26286895c823b0cbc1b3839106d2094c05e801109b20d3c09d8f4d1e2e028c0aa81a5079205bc02b802101b2190c24a8a73116624244908933062636d42938c07023a20143fe8bc50dca1d1c3808be50b4a0dd2539c02109b229cc1898e5e94e7190c5398527180e200c3c78dee94e724c42a3858d08321c043b4843e815334e451e84d904b229cc6048065015230de45989331e1621f2604c7c90f8e3c2c3e140a994e634e451e84d902aa36bc010839903fa0d9c1878f410042190c0e884d9003a3c142a380a9180e1ff424b87008153136478285470042190c457882f120230dc43c85250a5603bc2868c09162e088c3bd87850e7e1d943ad86ff093602a40c441fd838207f41ed4daf82aa29cc69c8a3d09b20cac7018367118a0e4405c80b31b5e3d063e487c70f863c362938f429b5f1364786804308463c1423c82c31b5d3c3626c82391b5e3c1678688b09813136445788791262163420c8b170a8e3022539cd39147a136412c8a730042190c1cc8f05116620dc484892112661f1418984971b6a149c603801d1e8220143fe85090a021d1c380837706ea169410680c312dd3c1669c8a73004228f426c8f0500ca1f1c603842b10061e3c30e4f059a7228f453980211e9a13640aa81d11e0a07b41878b7d07b60d6c16e826f1eb23d6e56687c69eb30e64321823900723d5c2938c0713e6201427f874706ee057c0d04f579b5e24c27a8c25304dd29ce7a6832b14e62ec41e48e0301453c5e7a68f509df308cc11d87d09a7334e41918f171df13d56119823b0f8d3be669c82591df13d4e2f189489df310c426d8323147a3c4c77c8f14986f3d4c46e8c370f393d4e4e588789a7334e447b4f4b80ca03ec7a54f5183da028a7a7cacd12853b463c389c91da212e27a6c06703e6055261bc9c9186d3d2e0aa8e4b83da392a77cc32f1df1353e06d8d4e96fb2c345be836a9e930cac1ad83db1e8f0b7413b4d3989b604b412c84311a723d1c314832b09ae148445a887f11c60e647a14f4784b234e426d812d08620d9c1c888b510fe078428680ef1e86148426b84951e8b28142554deb8d0237ac2f88bda9e8714340f089f30c263bc269cc4db025a34e407a80fb16960da4713c24f0fb534e626d812d0862389c314832f065a0cac26b85210fb6238c03286430732055434181d11a7130de3218c369e8323843e280650c860e640aa81d113e5389e0968e0306ce0da47828ef9049e0b9c0aa806500ce103c71380a29a1f151c20c8d0f0acd1e2e21581e10a1a1e2c30e4db983c236e2799c323068e0d140a38ae504223cca685cd0b12ed3cfe0778b490c2a34da79ec5e312892c7e4b28971163d3cee33b86710a32146c3268b749e7307b40cc4eed8a323bb279bc51b1cc13cd628c819c95ef078457b4f338646380c3288a8701ee03fc62c4f318d021a1431b8527126d1ec628687b09e5f03ec3e44f2d8a4e095c53d867f072217941b286271a093cae1d18cf28c3b149c30e4f298bb63b3a715c9c90f0e101471589009e4f01240268b6b105d03b6076833a9e4b1a943394f23926e301c4724f219392301a78fc53709ad3c766d983e49e37146c04081a29e33075c29f425984b20c8c12b89cd15ca3c5e09281471e2b3bdc1a44f1381ee03fc3ed4f118ca219c2787c527092e178c440893f03c2143420c84eb0a7d36d62938bf313722ab212cc9cd11ee273445a825910fe273428681e1127a25765028b1684b3273441e82571e1e04b4763836904b2189c5a5832d1b6a0194720893d0b12055420c81ed0172028c13782eb043a08e42c3889b085225745e74f0f89b6273612b8e9d0b262732786c93110f63c2e2938efe9ab310646ac4f098bd22f92783c0f11b653c160a58efa9e0703d407d801a9e0303d407d87c69dff125c778425981ea03ec5a582590fb53bf60d180430a36108a77dc1f311893be6250813101b207247184ef7846608ec3ed4ee994360d1c77483449deb015c0aa4ef382e60362778c0ef19693bbe2ed82c299430f045868ca09cb7003c00c8e5a9ddb146c007450f88c6143a775c25714413ba601e87da9dcf095c5108276965b2cb43304ee580ca0572771c65719c13b7e23b851c9d8f095c1b54ec580ce056a761c1f903e2028a75fc12d14bd3aee32a852f0d1d3ace60e887e9d5310645f54ea5805201d272ec419181528fe2e28a3e9cb7005c3ee4e5982ae0574095806701451f8e1cd87e29c9707cc0514e49801e005c00c87bc99ff192c67f4e4183e6055471cc0fb01ea1f6a71bc83d06d2)) (q (ReplayFast.packedGroup 6 0x22f44648123079221aa4cfc4a1024e18cc6bb84d2824701dc7ab899f119222f440c865d02462fbc6da87d30402063c01083db0626190c46188bf102e18cc2c48593119617ac5f88547012e1ff464985bb0b8e2874381c701083a1c0a6dac06501f601fc6ca815d008607cc05182ff1dde108a5f7c23904621f4a091c077117a048c55e80f500420f6c3218ef1118e2fbc2938db5100604344ed8f5982ae07442a04ef1824e18cc6bb88ac933f22f446188bf102e13644638527092e3bc44358f591192267c01086430626301c3fe8bc512e21c042848501162603c40708c8c933f3a7426c88c70cba295c55e87d300ca03ec03f8acd15ce010c4658c1f0846176c4cf4f59917a136446384970a4e3bc443588c3117e205c10e8239046223243e980bd157a00843218313180e20143fe8bc50e621c042848501068203c46464f5780ee23327a7c963046e3b3463f4e8785fe3a1a7a4c2f71df93d0e1928a1b068e39d407b87d29e8321ac700ca711c013cf629c854d0d053cee439821f06753ce6293853a96c3260c4e48b610fd13cd64888637188905ee1c3817b07193ad61cf8eb4932b078428989949e670abc3f44d6193061e1c4e48d609b5f14340f089f30c2636ba739c591083239cc21b4f2d9a7a15343404f0f848233b2246cd3d0b221e8c2468cca9e1b1a1434185ef0c261df42a64eff892e126c08f4bd981c22f62275c9f30a7e184c2754efd8d820fa20bdc1c702f53bce07f87109dbf3cf44994d618fce18746b08684957b194407a833302e633841c6829105162af40cc819d0106146400b4ed3890a122448c861d13721a1260ccc19105d3b0619981731cde005a73cc0fd1d29399624d8b469c87149c4e54e37916a28060778a0107cd36e611e834a974703ec5d14b9f81ea2e7a6d7c643196a008406d8e949a03233c68088c6917721ac4408879073e22ea6c5c0ef12e534e60eb8ec0932b26545c44d3596da1a021abc04900960d5a62ec57f0b0a151412085631cf21f9a60cc049055e2b725e5c6511e492e7e1998127036d2e4619981b6957b07041ee4aaf82ee3cd24e1c325138522ee293850b178a2e42247c7810c22123a38ac2d704950ac60b980d90332188415846e580fe3bf2279c07f0346066402184f31dbd1b5620c88968d9f05cc67084b78c4203621edc39f073222ea0dbc4a11de501de1ed8077096e18144a089470a8e06dc45c83230c6610c42c484190daa24e44b1842b1a6a227a0dbc3db00ee12dc3028d8b1272125c4a389410a8e24b448a8843069e06dc2c6842b0976106437287670ed2302c68a898912e216ec2f68e2d09522f9438a8aae899315bc30644b792960f6e03b83db06461324302863308621b5460c89631da616241918daf096e149c62e84970a1a3aa225bc9330bd6172404b43db80ee13241ed86051a710f6e03b84c90c0a0f6a0dbc42b0b1a04ec24b8419097610ec11182290ece1da43c3897116d612dc25681b7017e2af21edc3db099201dc6c58dba87b7132403b83db1b163c14367878b90f20f260f083c88d9f149c5668eff10f90f6e1ed805700ca019c03b878b09923bec367810d0252028c1e38021073218cc60c85891b6a24cc20c8c35179610fa367ca3d0d9e055c462832f1eb61f12367c0f50d9d0f6e03b84c91df61e2c6dc8129021a39945cf80a303e6057407d8e37159a1f143bb85e3031e0f6a5cfc253078e00841cc8db512663d5c2d282ff173e1f1a71bc12912663c0412785a51ead36e67328159147a03ec367cf01159a1f12264c8f7099201dc6dc8efb1e1a21fc0f089350a4e095c71b810d0d9e1e742a046cf8a4e1e1c4e484b90c263cb2264c0771b723bec78682571c6e24d408681250a4e095c24b84b9136e1ffc60388e306561324367806703e617940ae8d0501f6390a786c257025a1b544a78ec7147a367c2064efb80a2014c04c809b161a027c1ed4e65824a03d40ac4db980ee10c436a8db89b77397c4594db99e9e24d26d7cdd51131342e1898d0a90531854308882893ab0d94086824113a9317662e887c9a7310c475386d511e12756716842b13a93436566887c98bb1efc43d46d5825a1b5261bce0318b130260da84b892bb05c479c478b825a10c436a4259825a05640ab80b5118907f62928c5c828f1c143a140b98c522de4536407784b201dc4a381fd1272257445c80b901ee03fc0a3878a8173257445c8497166208744a0858d1a1e02e4539c50d1105257647d8601110602e40a380fb01ea1e2e51e87a6817310ac05c810d16d61e343b686e5928210647324601892e04760f080ef0a1a3d1205cca3d085602e402b80650f4e0cbc1b482411282163420c8e2d1a1a10ea05ccf4d147a21140aa811d1df63c5c0f68589065e094c5be89410f4e02e42a3841904de302c11c85c9113d1696118826f05fe0c1c05141fd89b2252a03bcd3904b201dc0fe8ea70a4e16945988acd046608ec3e28ed31e1e049443e8f33138a07842868021072236ea2d2c3231c0603dc07e80ff028e271451e839118b21f0c31a8db883fb136449981fd01ee03fc0a38a3d0f8d07f626c8b31043a08dc7aa8895126204942a3858d08322714572856704c2098c3d78155023a1fc40fe8a471e6624da03bcd3909b2096403b8147147a169447a8acd11e1169626c85a5116624cc24b85271de2) (ReplayFast.packedGroup 6 0x29ec401878f0c3a10ac459859311a91df645784970a4e22ac45388131b76164c458877d083216445f587a309fe140433a85b9199617942f4857f089e151469c8e470ac5123626c839f02760c4460c848d17970084275c4eb0a4e125c7998c071da630f408c880508121d6c3988747133203c426844eb8c860e7c1888c191232240406187270ea21e744cc8977014233d41f280f101c207a46d987430e821cdc3fe8cdd1eb633b2246c4d9073e13ac2938f33021a046c2468acd10fa164c6b08f050ece1dec3ce84190b222c4c2a0843f01b635425e3c39f0a4e260c3c389c919da187434282410bca15bc6928eef1275046e1cf811b0ea2254208dc39f1e66046c2938ed3062230644e48e2b12a23c343ac81e91c8912361cf8f330236043426c85271da6125c328831118323a7432e895b14ae2af45e3879d130210043de877d1e72150428081e909192f1e32e8a57073e3ccc08685271d3a260c3c389c919da187434282410bca15bc69287c5130303ec4c0495b873e3ccc08c85271da6125c1888c19112e1b545da89831e1e256a5dac88d0e4e1dec3d58ce5095213fc28485010cea32342dc8ba38b22158a4adc5270f0e272430e868508561794692889889d70e7c26c83111832246443c890117461fa44c184eb05e22252275c65d14ae2af44ad8f010f8e052c0a684ea9747136448c839f027604344ad88951262089c20c897516c31cbc4b4899b0eaa2ecc5da495b8cba295c55e8f0113021f1a273c1770a322e8a0a3c14711ed0f6e101824a828f34d40a342439ebe226a0a3c147116903ce1a880f306a5051e091839f00ee0c44492890d1076337c43f8243126a125c799811907b6226c49e8a5b09ce1c9c3a8877b12b613fc28485011796051c47144e7927a125c2938123073e01dc4e48bf311c62f2c27f8ea887b73bbc49e40c38c860c441cf89830e7e272466e837718861a0c06184e7178d0bc6393875112e633d40708f4e8487048c1cf8cdf10fe20ec486892506220f6c03b813b05e2226c49e824309fe14242808b610e4e1d446728bcb11c6266425280e1028f190c646814709a12f2e32e8a57157a1f6c032823901f601fc0218f2908452d8649e883b121a2494188839f08722d8452d8c8d058e18d47924a5b81e2108452d8ce496c324f4070841917661e143988999134f2f2c4714439892a184c5b042c78622269c75a4243927a12cc18889ad08721d443b3877b0f3a2f643b182c7073e33741218cec8ec714ac78c44d18c86028478e8976858f1cdc3ff87350e822f64188893d135a226c1cf8cdf10fe20ec48689250cba10645878e2f0952036c24a86130d06148426881270a86074437287db0402295c35586af11c631941ba82c71ced1b9603284eb84721b9221cc311127a26b4259839f130633746768c970f521e7c3d0875b12e21dac5ec82430a56075c20c84ea848720ec48689250276047c36f86e30dc21aac3b18243048a1ad42168ab1083210e264bc98319da33744e48311127a26b409d8f3d192d26b6078842119ca26b42584f3d8622399264bcc97096620ec48689251eb90bc6259883b121a24941cf893d044e25d4393872f12d2260c4e4899b0eaa33741f283e719ea2ed417a82f101c2126c5ec84671e793d7e41d890d124a0c441cf8e651ebe1d4467a8f4e9ebf0c44732883b124a0e7c4c189c919ba33b45da87530eb22c7c4ed80f11ebd2ed61f28cf505ea0bc45da811e9ebf20ec4868925192e3d767178f5a9ccb03847324f5b810a047c1218bb499cb03c467243db87b623da7a1ca1b140e0f543e84d3594363c4c1a6834706523bda1edc123073e0f6c45a8d3510fe38de0f0850d0d82318269ac0fd14e2326e77b834c8dbb318443440f39eae03cc25586131dfe1a0437182d7071503ce7ab80bf023e1b7c37186dd071603cc16b802d1a69260611c806500fe010c00489810dc90f6e1ed88f69767038464d40858d6e1ac435586e3023e02240428c9718ca18fc5f243db87b6136a4c3c9770ff2301a1edc123027612cc486883b130e24f4111822907b638dc6768735130625943a8897319ea03845d94e37927a106441d890d124a0e7c09d8e3712e61c9c39789691392266c3aa8b0f095a0f9c29c86130d0538de1cf831101c2001c35b86b10e261b8c08f80890a5633d40eb824b09d61d542a384a517ca18fc38243db927a08a41118419073e20ec48689250fd21cd44c1873712e21d443ff88ff19ea0f941f380e103d21abc35a82cd0d0a0f6c3404cdf83c238da4c3c4b302460e7c4c3807719be3d0c7ad8cec9e8724f420c883b124a04ec4ba872f12d2266c3aa8cf507ca0f9c16481e91e85337e41e839f0622197466f87e910fe1cd44b2833f12ee036c4718a57157a1f6c032823900fe1b94021814b13033c5c21182ff13013d6e39a896512e93d5e24484870d09261e091889b11ee261c26d4f4f8e4e1d444b9897507ca03c410f82f505e225fa7a1c38b0dc6047c77f80e10959261e259839f02762494486883b12a20bdc3a887530eb2261c4c189c912ca276c66e897312ea03c4070821f000e1ac438986e3023e0224042852b0496315469d43db8a722db2091c077117a048c4508f431bbe0f6c77882f71e9e221a778c50d03c23bf2091c077117a048c44388c91ddf089c50cc5c905ee28645e7412380ee))) (q (q (ReplayFast.packedGroup 6 0x1b4435a80df01d902860b486f917c900b61cf89950059021604284f50236021447c80a10236021447c88f301e62b143f8877f162d03ce042886f0236051c03b88bd01e623cc47c850b0832054c0e4824311a60e9c52087eb0fe21dfc21c84a884872e7c48387d0839323e403280fb047213cc0e88605138e23d20a9c8f91116089c2e98a4709a21fc2079c8f909b202862f188f0810b046c04283d70a1602840f087ed1589028608d808507ae0ac404280770236051c0a984b307ae090c09d802d8a162e243fa89db0ec61fc43bf8c7d073e18dc3f589c90d023d5c3fb875b13060d5c5638e2f059a03cc368861b06362c9c01684a8810b046c0a3807702a6090c1cf813b0622072405086370a160bd42f18b891cca11643f587f10fea260c4e48f3508720b1c3bf89db06ae33747ab8b27040e03c404241c983c22802050c11b125220fc488814700ee054c121839f0276220405081c9126e0084799810d058a227417889830f0e2724676861d1e62090421485e50ade349476f42c59082295c781815902ae019478b801b05160ccc0b984b70719028608d814700ee054c121893f096622044208929107e2444188813b083213ac2b4802101861c9c3a8877b12ea339419e8cf501422ecc11180db03a207a43558e59058a1b422b4c841173e295c781801b00ca01fc11c84f31b2a010c0f980a308460bfc23c8aee89d724a441f8911073e22741788227130625d45b08cdc848701dc2758243114113ae50d83d5140e1f4a121c0770486233c03b850b17121fac3f887f513b61dfc5ec87f70e62272446488c3117e205c20c8b0f1c5e12a407884950c3613ac2908b591ade3032275cd7b099d13463d7877f0ad212a20a9c4d902a60784680839f14020ac41eb415389b204ec45d824302a60ac417ac50b073e0c442f18c191cca24644808b890fd61fdc3fa898313921d6c39889db19ba33b47178cf512e603c47ad42b18bc622bc50d83d5140e1f1a0a9c39f1d3a136409d8841126e0f5c0e48f3305ea00840868a571e063d34158815302aa3c5c17f8acd04f2164c76f41539e06054c032801b066605cc5a742b194ae210411c801b066605cc15880d90c4221da1ebc8b714360f54503801a85eb227449b8929107e24441cf8bc705e1090e46785e3118d051e08d807711ee233433d84d1119a0e7c09d84b3129221fc285824309d60c441eb8b8908b2051c3fb821d00ca03ec279875b1591090e09d824305e919ee1cf81e1140215fe69a88b489eb3d0c45244eb916a08dc1a680fd10fd135648387c885eb21fc45a80fd069a22d4259839f027620ec4a4889b1dee24f42858b9f0ba6291c75788e3154e1fac3f882f50632075c6ad89c90efe03ca268cf531269090e4a485e304850f5e4a486370a16198c47180c30fd5090e4a4850b0485051e5cf89070fb5048e3ad87310e8e134208dc11b1e8622941eb811b028e18144af811b028e181447a85eb103e23a409186330b1223cc04b85471c9a16ec2e3888b09aa21bc28680ef162e386c3bd87810efe26243c987a112aa18346ba853a89ab181447a88f30a8e18cc2c4899f0622208440f88e911da1e8c3be88d30fa2190c1d3820117ba1ff450e8c930e050f5e08d81471e862294091831100ee136474e88f10a4e125c753859311aa23cc20c8beb09fe19d42dc83d7074e234c26a850d111621bc55e89e9091a1f4226ac2271d6e2f3c2f2867b0f5615fc2a28764891b03ec372814b13010f5e29384190b22332c2f28c5c85db16442e48a1683930e7c1888c1909d5046e091839f028e046c50d8a0707aa10340e487c31b5e148429387c709b238f426a84cf068a014470341c9940e286c07e8de7069a087411b879914321ef208dc123073e051c08d81e10a1a28040e486051162150c20c879d0f3e27244b88b6d1d45072628684d9115e125c721879f1ab222c208dc123028e01dc2468605023622cc4348dbb0bd622ac4538813102a267c31985891162025c20c85470b9216ec2e388850f461df401087c90c860c6461a82010ffa200c50e8c930e021dbc2b38499087e113c01186b68237051c3028123073e04ec18881c9183209a408d8bca84d3343443c411b828e048c03b826902363bbc49842699b5a19441cf865d05da1cd439d897113b609a42938f3312b6043452b8abd07ad09a632e889504d2063c55e80510efa1f1a176cdad0ca20e7c32e8cdd19da0434120826912b6295c55e852705da1dec3ce83d79eb2036c07d8b130f790bb6293878713921874342842b0bca349464c877d0f8909a632e8895031e2af478087c700ca05620e4c12306220e7c0a38077027612cc31981c907ae008432180c30e4e1d444cc80a107ca036c0e882ef02ba055c0278269021a39643f487350e6e1d043ff83750d0209ec17641c9828e18cc6bb85930b12048c1cf81c9101621d4438887b10fa17ac20c8547012e16e42e38ecf09fe13d408687e90e721cec39b879113b61ffc4aa8e2f1a7513d626984d5092a14845f541c98ca218cc6bb859306220e7c0e4810d0fd2260c3a887a312a2203c27a47a38c6635dc0e4812b00a2267c32e8a570efa103c22e8bf88efb08e46da44f58e6e1ffc7ab873512e2260c36a889711322ecc5ee86131769072632884d309aa18a40e484f5071112361cf84d91d3a1234457877d0c6a) (ReplayFast.packedGroup 6 0x1b5c3ba42858d7e0e7c1c884070186079c61d80210ca203ac67082850ea61ba43cf87cd1afe206c39482ef021a156c483850f0fa601fc5f78e7f058615042c885b90cfa181a142c6bf073e030c0f380eb00ee25944b882851676054c40d87510eaa1d643c386f113b60214394802502851b965d8886a8dbf2e3c28f455b9762221a142c6bf073e0e4420380c303ce30ec0108285102e143c4074285880e030c0f38c3b00421afc1c8865119c201dc4b88153073e03ac1428087014a156c48384c90a1e1f4c00e807f0dbe08745738c1f17fe05dc1c4819f0c5207fc0e18d408dbf25c461389650ca210e419f84ff0a120c3c30a861910e619d41c387750b7209ec36bc5e90dad156e4b8865101d6221c19583870ab613fc33a86ad042a0d922adc1e70956150c24a87a90c561b0c2da8729042a306a142c1e7187600841c8865119c203ac4b88c2707420e8c1cf86df120e1b9428787d3003a39fc11188c312e20e841d18c0d0da21c5c63882850d5e156c2848e908a1f1944264890706562e641c481770a1d1b964b88c2712ca194421c833f09fe142418786150c3219d469e8387188e16e413d86d713cd1b7e0f38c3b004219444b880eb0cba224444386b906560e1c0c783c7052e165c5f287948d7f030c03b867b83ce03ac1f388d90ea21d4c3aa86150c360c4418a8317139225944b886f114f61a0c57a8ad902a60214394852b005e312a30ec41f0961174628485428b83164c5dc44f39a7a13cc79645998bd634ec279c2f304150c6e64885691e59048e2958d3c8187101c03b80c3073e21341cc8021065619441c8838902be048c5cc831b108e03bc0f084d18a1a12de0c286fb14250c6e32884c902ee396a0cac50d030a1bec3a98b0a824721241c8839f109a0e64010832b05ee0d9412b885f0bd62acc42e40c3880e01dc0ca884f018603bc60840c386362174111812313321c9c4e480c3096e2132091c80710a6215c07880e10d621abc3718123100a2fcc6218c41096e047c35a884d03d20bec4c241238626048a25bc64317e6170442d448d8a36146472d431b8c86261c4bb885b0e4e272406185c11099065603b880710a6215c0ca884701de07842868c610ea21d4c4e486fb12ca25c40c48343067a009c30a861b062a0c5c5518681095e1adc29285e908d6113a0cac07709e6101c328829d0992217418d8ecf091a12dc2dc85d901b607440ca818b1cb60f9c3a9896509a20d0a061cf21018513ce03b8407109213d42798599109d17065ee868110be17944de45998c860bdc4a889b30ea2217c4e48bf30d02216c06185e5137a213227ac1e10a1a3d22279c077109225443a9896505ee201c429885709e62c7c19e8343062a0c5c4fb82250d6e3c22279c84909e6089c42e44f381e2201c429885709e6075c0f482f712a21d4c4b2833b10e62f7c4fb44f38ca20dbc403885307ce1d443a9875913921c7c4b289db0676185418a88730d021c644f786750b720bdc2f485ef05120a8a268c4e103a208a4111821d1092201c429885709a2142427982ef05f60bcc15c827b09ea1ff440189db0ab615a629585408ab715344f38d3d0a921b5a27ac2f305f60bbc403885310ae34ec42f85931e5a06940ff80b504f113ce0e883eb09d71d443a989c912e231b46c844d189a232441f582fb09d61ff4401897113b62f643b1897e89d731b47a244d18ea21d4c4e4897118da12aa264c51b0bb619d225bc6510cba295c33a85db0bb2396c0bb819f00fe0ad43f287dc891b194433a85db0bb2396c22cc177155e068403d82b503fe07041c2443992ca2c82203c40700ee21845a28948880f01dc430840709fe079c61d89a6880f01dc43080eb03ce02a21ebc12106af0c5c73240258c360c5418b8af5004a1aac36f84330a821874607431b8cba295c328851b0a323b0472d87dd0bb20a445c342c58c8214943414153880e100c57a8852810b0124555880680ef02141628153010a253428588fb00ee234418d83570ea625944c68b6f134225d21abc3110a1626b4732892d122a210c67a83570fd61fdc3fa89830e62276c4ba89730446051c357839b1c5e1ad21abc3110a1626b4732892d122a210c2e086630cce184c31d85d10ab6113c35b822308322a8218dc08512810bc64d285d31cc5051e01587e9017e051a0a9c08502a60b1645c82b19436281c6f48ecd0f4d074e07b80ff0f4d054e042815300ee234447d8311125a2454421813b03a618cc30289410b12251c20c85471bf6227c121822905ea088c35b82c512720bc469682b111060e4c3d188e685e30bcc17d82f085eb03846788bb285e31abc35586c70d6a017c35f8cf485630f943a887550eae260c3b587930fce132421b4243946625d20e9c6bb11a223ec188892d122a210c26c8e9d1272125c5a4888303a6227c246894114b610642c8824311ce0ac411182f1128e0b1c3d380bd000e1aac389839305ea0bcc17d824b19ee1b4217ac3e50ea21d5c4c187930fce1c5430642f18b22106424b842b0a8e39cc76d8c0a858f164c56142c58b22106424b842b0a8e39cc68a8c0b0b322f92158c31114b625d45508d0b0e5e15242a5899b17662f9a121c65d157a063c3d341d39dde25020e4c2271281054e042894a828f0f941f387e7015e0b24770411b83a6037a079c329149503b656688c681bf)) (q (ReplayFast.packedGroup 6 0x286c6ef81410e82048c40286c30e7a050c74b8057048209bc01e823719651d0643880f90202100238cc021064a14343818a1b19ae1c641a246ed8e2a101a36ec1e70dba1c543608ab10dda38ba39dc2fb1df91b7636e802103ce1b043ec873b101e05044058817150e124c53881010e9d1cee36e802103ce190c4f9852b0a4a1c54201cd430f3a1e7c4e489710d0212c420184151a791ce63818a1b146201bc38cc03d19651c5606d870394360d341a3823b046e0ca43cc46f98c8627cc29285d118fa048a376ccc302851b96295876313e61e7c36fc97116491b761928651068e286c66b8345007a1e6406580cf1bc20e346e389c282830124023804b02811afe00f86ca8d4b194419283870cea09ec76a406d80da0e641cf8391080e23344718de106463a540658ee88cb70fb44c981848c0719cc3288d2688a3226c037c32312c501b6036887f0a1a07fc072883b121a079c2288c610ea21d4c3ac89c90df625c44ed818909622c940fe846b00de048a228c89b00da21fc28681ff03ce101c360887f0fb204d666b88e280db07fc3528925121a20ec09a889b05ee079c1f587510ea61d543ac89c90e3e1bc44ed81fd0ba2105c27f86730dae19dc31a88e30b7201b4091441783ce1b0209acbc3026a3072036c2ab054601b4053828304fe31cc0a141b7864a06dc78a440788a200940ff840707220e7c1cc88a10042105c43484bf821622c220bc50f110a28644584407804a07fc203886915f6196c3d44407804a07fc0f388ab114e204c33d85090a02101c3ce87a90f3e27243ad8a1d07d6324417d8f2d024614ac30884170d0a180c4584407804a07fc228867b0a02142427f81e71156229c40985410a4214ac29388af1162164420c8a19110a101c01086430d7e1d443aa89c90ed612fc09146bf87d6324418d82fb13ce1ff450e8c28880f194476784070992319a33dcd430f521d6c584465b8eb61b72228c02511690c6e1f582fb0635101e28c845086b308cc11d87dc83ff01dc012884b06b207fc286884707af0b74645435987220e7c4268323138a0d941a383450192084401e87dc83ff009404280771096201c429885703fe036c16e884703c236bc292852b0a861e743d4879f13921d6c4b883eb192212c417d84151e590b7650d8c5e83ff009403b8c8b1095021603b8860804b01dc0128851010a2d1447c418f8cb605dc454838882d70b542b94085880e0f5c03b80250dbe021446983a707560c4c321839110a223cc0b58d130a0214241148223117a03ac40f88e90dd21ff40ff813d031e0434626877b06d61d9412b8a0e83ff079429c8d3d0cfd063e3748229044603ac09e8c4d1cad05ae18980eb06b22c3a042c85101d6021443780c783b60b72042c65106de0e4432e885101d6207c47488ed030233840c788f30dca1f441118229044e3b3c44585d90bb6143c03f8bd3117a13840bb808506220ebc1d6838903a218a46a081c303fe02943688b230de61aac09e816b0936031c374455b8bb62f4a203c3d7072201dc01288510ab613fc286886f11ee2b6439689790cf6234c1d388bd11e62b842dc83370cea1afc311888b080e0d9233dc67b11e51afe3bb86750dda188c327823906ce1f440bf80c916f519ee32e885101d6063c76785b90cf62bfc396467b8ca20cfc51d830f117a0e1c356850f078e0a5a2adc02500ee21440758ad90e5e266c58788f2880f095c71d88f487af01dc012867b10a203ac36f84070a1214041eb88d3189e1c9c39789c915d6156a1ebc4070a1a21bc27f80eb0ca219d42dc88f3044608a4113888b099217645e9817707ae185467886be87af1404284881f11d223b41eb880510021cc459d830f0c3221cc1c6877504f61b6a35fc6131cad101e0758b1f0f3e1ff420387850e622cec4b986150d7d0f5e075881f11d223b434083d70d0617a445e853917ca26ec08786b68ddb208433a864f0c9a2f4c0418a6f15de0b6c14d8015001a041c0d181bd03411b96328821d0a36146437288f3044e222c5738ec100fe1f42372c51b0a322f4a36fc02511ed19ee012867a8daf194433946bf87ae22f233dc07710a203ac56c872f13b61c9c4e4899b080e14246138aeb0ab6234c03b885101d62b6439789db0e4e27244cd840709fe1cb44bc8ecf0b722b84479455b903e23a43218683024614e463b4407903e23b425586130d061a0429585ef0bd2150c0f2879487af29ec3408bdd11e217944de88f482471a040918682804b009420380770ab600841cc83d68ab7101c012855b07220e7c33d86a3168a233c1958cf9127e0d9c1b28945021a09042f58aab1b6e1e44376467b8d4601dc431884d0a160cac67c885d06ca217c1208a688ab70094203807707af19ec42b8853100e218c31b85e30a16216c5c487eb0fee260c4e4875b0e621a043418bdd0bca14ac42f89bd109a25cc0a38974850b19cc74c86de8187176414882ba810b146474540258d7e030c0f380eb00ee0a1440287fd10061cc436189710f1e276c04287290286054c4b8839f03ce009459d42858d7e0e8c1cf8391080e030c0f38c3b004203ac03b82850ab61d4c374879f049202143948c57181a043437086e51e1614341eb455b8ca203ac4b28971163e2cec56c8153184e13fc2868509061e185430c861b0cea202c43a838715ea16e413d802f10e6) (ReplayFast.packedGroup 6 0xf406481028283270c4fe8e95019e00f420741238b1a352a068c23b0f850216274849b02d901b611b823304761e62016c67907c2009404288b507c219e403b8025010a212c0f388ab114e204c01688b700da03440918b090ea21d543ac89c90de2276c0fe85d103fe06540a1805d028107fe2e488b0832b0f8433c8077004a021442580e901ba079c016806d116e03440918b090eb2276c2a187570f260bdc45588a71026182c2f48be51162088435b41418ad213ca091c0850cf20f840128077005a22dc425806d01a2079c4538813032a0504010864303fe140428488b1045e1d443aa89c90de231dc091422f8c86079c45588a710260fac64882fb0246200c40089db0f2615a44f38d3d0b2216ec30341ff83ce1b940ff4141832a021433c83e1004a22140368077109600b445b80d1028221a432884c90cf613fc76785d911622f540bb84eb16110656042867907c20094442806d00ee212c01688b701a205040f388ab114e204c06d80dd01d206540108643045e140428484a5116208ac64a87530f3e1ff418d422f83ce1cec11787510ea61d644e4897113b61be2117c64303ce27cc292852b0e76037464886d10de6359c0b4831f040a0df45f08744832b021433c83e1004a01b403b884b005a22dc068814110d21944264819509fe3b3c2ec845917a90656016867907c2009404288b700da01dc42580d103ce1b04584884a8283079c40980e50a1a2bec372879f0dbe07fa068c39f11420e64451832b07220d9412b88b30bd60d9c3bb83c70ca20e8c1d0884b03ce22ac453881510260e241c381c50146029460686b90b1e1c24068829d05ee0a5c30685970faa2f945f040d18eee0cac1b38651071203443e4801d110a08bc287810b10d1035e0f380e50a1a196a042c06d043a0d3404280d710fe286c5e84085810a06540a0408581ae02120ffc1e70e7627cc292840281af0f8433c8077032a07fc010835901ae01b410e8a311e82079c37b435987ae38dc423420b841622020ffc0a100d906560368399043a27f4471402d805a19e41f080250c6e01dc42589910cf20f84012802d0732228c1cf88a106560e441b280771096095c459824103ce22c42a3850b0c6e2e244ec87eb0cfa16344e0413597a221fa016c359005a02161f08679010900b61ac850b00da087433c83e1004a01dc40388530bc62e243f589c9005a213459880db014200841cc8b590a162e243f589c90c6e0e6429287f513b638bc3f8877f0962105409140a1843a27f2036c67907c201b40ca807710c604d401281ff01420ca419283270042006c06b8de71101028633c83e100da065403b8135004a07fc43181e71252244420380210c86035c1cc8881082e227458487510eaa1d644c1873f13921bc44ed8f23180e310c0fe85990a121a9418c8a9706ea0ddc087828301411a9634085e50d06079c4948911107e233c4de89450be237ac359805d0dc633ea2ccc3990cf5101e33c83e100da065403b8135004a07fc4318b5b1102050428681950cf20f840368025026a07fc03b886303ce0e441cf88cf06ce0d940868407110203943758728882f0d141a38a71007a08d400d4407864a30c41a243dd807a39ea152c0491d01065628586370cf20f8409a802500da07fc03b819507220e641cf88e3064a0d644268365054a198c42387f503c22f821accd810a16060e0c1879e832b142c31b867907c204d4012806d03fe01dc0ca880710ae178c331885b0fd61fdc3f887f513921d6c3bf89db005a2d643408e2f07ca3cac42685210bca0b3419189bd0862217c71885f106b225b43ca432193722a8a152ca871462084462f41ff916e142c0ff8391073e0e64450802106560d94458824104ae29a445941ff916e18dc03b8991109504d603b802500da22d40ff813510c225242858b890fee1d6c40d4135873204d444d42138df61ba2105c101003507fe4308949032b18dc4c84121864619446f08213070d035e2868399024101b603681ff03ce101c36e80d707220e7c1cc80211bc2057c10580e50329084e54380cb0425082e1928651070e378474a80cb042637fa06bc0d702831434090c41718c1035e0f381410042190c1f387510ea61d543ac873f139225c437889db1eae310c5f981fd04160d3c1918a871462036c09e810d01ae0da41bb83790422186c19082830e8212ac76c81208417079c37b8dde82833a5406d820b069e0c9432881e705ee0fac3a987550eae1c7c37887930286015c0a0873b014e13fc35286750b722aec152858904f60e340e383dd05ce3d1a0a0c1e701b61d54378813d02261d644ed85d103fa1d444e48f570282194420b84ff0cea16e42798a1b0e81082e74a80db064a19440f382f707d61d4c3aa871f0de2050c09e810d0b321cec05384ff0cea16e410582a50bd609ec1c680cb143632746588257013d16660f380db0eaa1bc409e810d0eb2276c2e88c5b0ea227247ab83250ca2105c27f86750b72286c3a08ddf0b320da412b8c9c8dbb01b420386dd07220e7c1cc80210ca20c946f083871d2a032c1098cd7110d084e5188efb007a084c62c46dd83fe101c36e81e705f60fac3aa86f10e2a31da36ec1ff080e01b436e85010a12143437687190c861c0c39c87510ea61d544e489710de23d5c6218681188217a462847398c86079c1f582ef0e72))))) (q (q (q (ReplayFast.packedGroup 6 0xb435d8469074211446bf87550de20c8c1b3810d0e1215a443f4469805a1aec466869919fe1a4c2978e9b088f19c42d48bfe87431a641d043dd80f20af206bc01f116e032c1c989370722233c1918365138a04c454383dd1461032e00f81e3019622bc45188b50722007c45b86990d2614bc34c8e9b0ce22e5c5ea40cb91c6007c1c8813b01ae111c49b8de11666032a223c325003e078c1c885b4836f04344e240d7864a007c0f1839101ae24dc1c389350d3233fc74d86730b662e3c5ba40d783ce035c1c8801f03c60c942238699036d11261c58797184e21da0dbc13b072237844df815f119a0e6c1ce81b701ca13420dbc925064a0e1c13d8de110fe22ec74281b702e2206c17b80db026a2b4c3a98755052a00645a0871f0de2119415380a70285035e00f81e3003e0c941c8838902be2d6c66b8881113a0bdc06b41858a1a0612223c3870d261a4474c86730a5e16cc00c862483c7192c32b88e4803f00b40f1801f06c72d1445c41e383c618d422441e3968a079c2858447003e0d8c25981e30722228c195813b0ed50d8e5a2836280fb01f44878e8908ea209a1b1c50b03ce0d8c223c63d088d0d8e471801f115e142c0f388ab03c60e4401684d50a4206e434b836307da1d4c4c684691abe35f226ac50b03ce35b445f87a90f3e036c072875b131a21a46bf881b0cce1bb417788850b723a2426a46e791822ccc53a46a789663c9c3738c148c730cac39d434983720d222bec0951bf2383c5be41ab83563a3a2accd5f12dd0d8e00f839106560bdc4428d9315122e642fe41e3803e0d8c1ce839b08922d144558813114e079c28585430f521e7c3ad898d1aba078a224c1e70a16111e3f68662886b15e421a857286c72d1445041e38c7618e40f14349835606d4683408781d62cf408b89b0803f0d8c3118391003e18d409d8d9306ca0d9c08684490ab2021c22383488ab309044a189350a16198c3f589891c5a24f2224c62306ce04340988449010e2cc2224c06d03ce0bdc46a408781b635cc3748728803f021c00f88e283c7279c65c81e2888f098c26e863286c7021c47183930722007c1918365138a238c31e8447150e28c406d80c9007a08446e2412f938a0c8c6c9877706c60354097862b0ab211842d78dca85c30c8c1b289c50d261a4431782e1039a15f429a84610bf9111e4e2813b0262334c4e2813106c7060419183630eee3164474844184762cc21d0c9c50d26131c318401f872a0e4c31e88c303ce142c33187f70eb60fb417b8887003e21ac11b8e00811b16a42d982bc81171a9c349408787220e8424381e7010e21d407288be810f00b44968657105611242238441011a022c043832519c2256c63c8bab120231624adc1e718ae1e7c4c6850b0cce174c48e495789ee27c2480c1011b7123a60808cb106c6316246ccacf157227c22ebc10d14e9145628a85d688df00f410887a68743079c1d04073854e0a8c013807287430e8423788d58b9a27822ebc5d70ccd11be17b83a1917611bc3a983a105960fb2237c0e51ae50e8645d801f8a2e039400f83ed0ea625c44c68b251355007e1d080490a2e039423787f70fe21b0c37f877f0286062425880ad003e11ac03a446f8742012428b80e51356199c59287850d861bfc0a18189015a007c237807487430e843098956917f35cc3cf8d6a9177335c50d8cb31bce219a448cd5f1aba32e243bc52d0a8111a64c68d5f12e2198c3338b6f18fa18e423486b2805f00bc56c485b988e18dc49448078dba159a3fcc0db150d1f9632c8e6e8fb31e8c3e9c0f1044a0d0a3d1cf3b0d5d1e5600880090fb91e3e1918af086a70d441a98247048a2c8a228c2f708a11df60728cb4855f045c29382ae8ae30c8c2b844919afe282c15143a39132241c1d187c48643125c2488c4e855f0abc58d8321177d1cce07187328ed72b7c1b345038a06170e2eb85c3089d1d0608b89830f0e1d023b1cb5b11011d163c38dee8e8335a458d40418082102a2bac04d009615d239dc25706d91ce64b988cc8b6b0d9c1a2834714362c34098803d18b108662da82190ab1032e3288325070e378439c8345068e286c586803d0196117a39cc06f042a0daa38cca1b14e22f4464d47158a1a2812384ca711dd11be650d8c9c8def003c00c8c5888b31714765851508b11bb60988b908dd7273430241af9392260c0d981af15460d4a1acc41f0b8e0d622bfc57f10c10ab622a82ac8dcb07a439d46df8b1a343a053c047014d0ab604982ac8d7f162c53e40978b1e025a053c0a70d7d1b762048c8c8d9f00246cf43178b1a291217ac31705e91b060048f4a8b4b004c2d246a586661b3a0b7c32f02dd19f61958a908cf707e45ca422f81fa08ba32dc651170516ae1918c7e8b33038418b833c8ae329c44f2456983b2039409e44f38b561562275c7f9189d13a6252897288b310642c88da50ac603740748c8c82371d6c39883e507ce0bec179811a880f176c5ff43a183b203941d089aa8417220407c820a8807082412543eb9b523a0c637402f805e21ca1d1cec10cb2005a1d0ca2b027905be097816f01b10e7e3bb8d0883ff16440ff43998b8a106433087f10efe1ebc6d243599b4612ba18fc06702b90c6e17b8d28845f03d479742218c3e155473a8c5883ff10642e28cbf1d4107f620284090ae1065624b8dee82db) (q (ReplayFast.packedGroup 6 0x25341c888d10726238c6f0815f096d00be0168047003e001c4a680590d760e44441802f069e0c8c5188a8706ca0286538821111d100be016801f005e001c4a685b90d760e441f088d10726238c1928e85070e1ab4730827b0bb6227c6e980a109210166003802d022222e4075801f129a1aec33a84ff163e1d4c374879f01ce06ac1cd8b3d0e5e266c02c4111800e00b449c839102220c8c4e28365026228c42378a86822300b400f802f008e079c003894d0d760e44468839311c63784767815f09fe032c44180e5096d032e192894d070e09ec5c78de107c2064428d834b1cc20874148889f1ba612442e48940805f001c016802f069e007c4a686bb019622e407580e71bb22c7a073c1e7005a001c48a892d10861d4c37480e71afd032e0168007003e253435d8391005e0c8c49c894b0c6218bc4e284c306ca18ac2bd821709e6001c016801f129a02b635d8670805f00b400388d10722007c4a686bb0726239c0178063917203ac1ce839b167a1cbc4b4899b13b61d5402cc1e7005a24b44218062805f0c946f0828502ee3a640178670808f001c016894a805f1ab473040078276001c017804709660e82023c1e7019602b44718c4f0e5e276c4cd8aeb072a011c1a7813b02a603ac60a8c5700b102b60168391000e1aec01780470d320cac17040878bae2aaa023c007005e00b41c886bb0d321a4c67f81e7008e231c297827e80fb089c5e7404781962cf439789db005a00bc1c880070d761a6434985211bb214fa017c1e7121a032c023808701d6125c1a486a7005a01f437486f112ca25c43aa8b3b189e28441f6802f05961d241d9407d921a249406580eb008e125c1a486a7027a050c03e88e3072a313c1898c130e4e1cbc6738b47015a1cfc4cd81110d72119c63a87650aa2083462884e306f501f602380cb01d604f4086808714ea2332023c1e7008e032c41d802d121a01f437486f112ca25c43aa87a11676313c1f6861b05962bd40178749076606e42a0407d921a2494065883b01d606ac09e807d01cf0b2c02c407d81ce0fb43a989650b32062c59d405981d6050c0d58059189e304c056844680b300b43a583b3049201643a481a50ea5011e065839b073a03ac59e89690eaa0c4459c83ed124a011c05684471679001e0f3801f0196001c0f18393119e188c03e400783ce001c00f8451119e0cb4197801b0656239406580eb061e2cec3978aeb0e4e262459c813d045a04341ca80cb003e0e441b5824104ae251402b801d122224a407584831826227417782fb047209e408885890a9e2c62116c007003e1144467832b11ca0e5406580eb061e2cec3978aeb035625a43aa89db133624a441f802d00c70924224400783ce032c0758063003e125c1a48451119e2444494883f00fa0fac16c82cb05a2293407383ed0ea61d6c4b289710b322cec61384670c2a186418a896f000e169c3858c710b7e08b21f5c01f122224a441f802d0e960ecc12482fb0e921d4c07381a590e6344a031c01f03ce114446780cb01d601f447281a500c611a444086e90a1a2c7a0d2c01f122220fc07580890596039c1f687530eaa25943788599167604f40c5c315189501f60758391189e1cbc5758b0280c7079c00f88cf1252210441f8391005a0dbc23486e90de225944b8875516760fb440d82490c360bbc44e874b15ea338c5cc8859034a104c0318e89070e0e241f5888f031601f2234c01f119e03ac1c88b0288a3032c68d80cb167a25a43aa872f13b6266c188839d073600b400f8929107e03ac0f38cef07da02b4224444783ce1cbc4ed899b01d600b422444178d320b82097c3230b69035e1c988ce8197032c06b812f116a032c06b84b302760e8626e8cfc86e31a6474d86710b522f52170c6910ce613c4153ce990ce216a41d041b78b660b942fe412f805a1aec2598391025e0b8422881e71afe1d5437881b70ff204f20dbc391036e04ba14ac6730ce216a460e412f805a1aec1c88371025e1a64466839307360e7447183251bc20e1c0af827b042621fc7718e85054e0a5409a8f14854f21fc0f38925183a29e47678465099216e444d881b05ee1d4c5a1871f014e0a9a109c1e701ca15a41098184825f0dc401686bb092e0e443498691082e238c1c9812f10d615a4374897117e9105e1928de1070e13dc74c85b30743118c2344371805a1aec24b8391022e233434c8cff0d261484097877d10d509fe74c8446825f19cc33885a9183d037610b80151c2d035e00f88b7125220fc06584b30722035c4e2810d025e18d432a865303c631bc1ca846503ce037444080e50ad2143437486f10df625c43aa81890962206c1248ea481bb079c1cb8395072227140868323003e2444494883f092e060420b889d10360bdc3a987550eb62d0c38f86f1014e1ca406d80dd01d22cc410e82a105060dc413f896f0a02148c369412f8276007c1c889c516660434494883f03ce11d4472839507420e441a7812e88eb0e446d540d7803e24a441f88cf0736045c0f380d70743220407285690a1a1ba437886fb12e21d543d081890962206c12485111d49035e00f8b5a8197032c1c98391005a035c35d83a1115e231c49a82e18d320b821d0c0d701960e8445a839101ae032c1d0869919fe179401686bb19f222c445989b5012d0e861c88393074111a600b86f68743) (ReplayFast.packedGroup 6 0x25140f18514894f129c2a7894503c609322a7c943049a129c0c0849302760514268854f156e13ce34f86730ce23a6428f84f309da13bc2a8454f89a2232c41c8933182e1dec3c3892f0a9e2eda2a8c62b1d1a0ca466d454d8c9e19345b3450f8c7a18dc47083bb128d093642f8a0714360f543e24145828a24ea0a7c30307ed05162a68839029e217c0a283f3142a042c43e4145829e217c2a6883907ee0934493887d028a22644a1869f0b9237f44a24145829e217c2a68839049a249c43e80e507ee134411b8e9f028a250c497869f068a251c4a286290c6e143a126c551029e153425b824c8aa3053c2a6823b04661f14538824d813a02540fd414f8a9a20e47618303029e08ec1198a070f89053e1a680ff01ee053c12687c4894f129c43e454f8a4e251a2a6c93b07f20fd428889450a2a250c28b869d128e18dc18288990b22387a28ac87d098329c46f384c08a231a7c4a1450f83b6143469b89d91266148474644d587fe0fe41df8a8289a3250c191834509aa23d400384d110bd13562878323068a0d1c01e862f09aa14440c081030192098c1b44511907225f443e450f86460d1c37c8323068a13440c0869f128a0c8c1a28347007a217c08180c914be32ac47045079276140e28584190b221714271c6670cca1fc430887af05a91356191834509a30d1c503803d0983286c3e244bd824a0cbc7a68e20896f06041a68345064e3272253ca710926327438887c489231a7434943db8d3e0a1403b43558cc6140c33042d58b8a2e8a0d5c1db0e6504fe2cc8558827b360c28a8d5f0ee902ae32182830db5023e08b80eb06221dec3c289830f0e1cc43618eab06aa2dac19f813f027a06ac16a80ab011e10ac38983da8907128409384d288eb144c5b8425b87fe0fdc0fc83b8823f38b44c58dbc817f0d541a881b5023d00ae169802b074e2a5c74b8aa50d0202fc101871a828b0514064825a88df194c66442118422341221dc43b111511ae2ea82ab08d615aa234cb6310521864596445989b22b8c3148a6c88a3190c64444498d320a62223c0e31ccd10ee2ec855a81d303a4524443598d6146c4374433822e1e1c3a08cc11bda12f214cc02511f5086e14c821a87d726346d841b387560ddc0d9868287bb0c4c4d243b3805a001c43242d387520dd41698680874319dc339864f14cd0e3e35d8e6c86e3192c03b436d88aa11842f043538cfe1a14165854c8697093c2d24349805a226c34f888a86430c8c38343158ba62b6a174c2551c490b861918c3685a30f2c1da894d005a23e214acec300ed0a1634c864b0ce509fe2c982571b26189c2c1427b8c7a238a116c32f0e0d081610286a8842f176c663421584720f72109c3931486263c63041e7952a1e7a0f1c5c51bf90726520899d133106e618886ee834b089c2608e3a8323089c4ba418b8c7a3b720b6c5d3044e36f20afc2271bed054e1148d8c8283265c03d80a2826f094c1e8836c8243142428084a7100d02b610e8a18808f17140904007805a011c0f3800707ce1d644ed85d10eaa1bc43a9897112ca1d444c48915125a210c0568883090222e40758b3b15b2166459e8aab0286309c18786190c360c5401188d1021a2bd44b783690482095c4a385e7086615e2097c5c50b222cac3088398824310642c885070ac6184430b8b1515361162073c9df07cd037650d814109e619c2023c047015b14340ec80070f49021e45a887f06461c22023c007008e021c07580ad0d32039c06e83cb03ce2c2441d87510ea61d544c4896512e22c7c3788925121a166456c8b3b184e142455581430046186418a810d12de2dfc31c82411286179c21a40dd866e001c584875312ca0372073c1e701cd0446284861c81cf001c67488e2810f011c04380e70d3222d2073c08710d200b402386bb000e079c1f3875913b622d407384ff0a3214fc29083710d1d039e01680470d7619ca043c047010e21fc34c80ad805a001c0f380470d760f9c3ac89db13de19ca043c087008e1a6438c4087808e021c0038cf91c3214842fb4087805a1aec33984ff000e0a540f383e70eb2276c697853e808f001c0568047116e079c07388cf12920f9c674875500421bc404340e7800e0e3a06ec8b5167a2332065c05d00b60d4a056c0470ec50286738843a80b30f2c1b24047800e079c28587a4805f0ba41b2401f8e3221fa003c047003e143407281d9005a001c05488b8803f011c0c08007072200b409d801f11ce0e4c46889c5146205b4543401f808e00bc016801f000e25341c883e11bc204840af88d1022e084a023c007005a220c01784b3003e253435d83910276011c02c88b91a36234405088e706422502050cce10cfa0cac287813706da0e1c356821480b3220c1c8813b00b2239c1c988d1064628c454380a10ae1011e0178497005a007c003894d0d7624b44218047117203ac68d83490cea13fc58f8b470ea60c4c1248d7f05961d2a023c02d000e007c4a6802f015a011c25986bb108a0e4409d86750a36032c28c88e71cc20e4c468832314622a1c2b88a71007a037422f406381d60c4c5a3402f805a007c003894d005e22e4075839100c623440738965163e313c56c88e714e6143c0e4889e80c700b4003802f00c501666708de913f900be016801f000e253449c86bb072200bc097850d01ca079c016801f000e))) (q (q (ReplayFast.packedGroup 6 0x25c3e185c51c7e2102184cd5310790b8641e8455013214d441880130012004433c81eb09220eec46b82e11d362102170c4970a1618f476541eb892e18d435d87731081079e1dd86570d2106a6422883d013201540288537159a06a441841b3864a208a04fc8190026002400881eb013e1e9c1e08b0c813f014c40c805103d6027c1b486230c86079c0d98809107a0144029836b0722015434f84591062149c53d8dd9178906ce40c805100a606cc40a809f06d60e441b486270c860154627872713920c220f5c81903d619e477d41eb8026002400887a703ce20f432580090026004440c82e1102a1f4434c81ea85532d447098d1483d720f440c883500aa33e4012805100a60dac1c8809f000e202422c81eb10621dc46a341e790820aa441081e710622064029805106d60f042f1884486131a042f2858717e20092154c0130552001c3ca42a99082027c31e8819107a0d4c3f987930dd6009441a8053009e162c6fb85c5040708745b4826e83d7013c028875b0e620f9c6a7899883cf210440c805500a6004c004801103ce1f44003880908b220f20f3c09f10320154029805106d20dac31483910782135c422852116b229ac1a941b3903200242d58e02813f206404d80990122014c028809f16c9063e12d83f906160ee20a2c6570d221a4c0a28b5f070e0e141998956828b00541988957071102a630b82d4808f192c1e0869b0d2500ae321802a804b250c02388b31276141c4a280a910be009427f8909107220dc28a8145092e0d5c2c88419095232b43c287810efe1d6c39889790f42363c0c78f390046088c44c89470d561b1c02f80a5049223d44778b4c831f269411385c9175902a605480471166001c5a288f50a22251209fc3b50fdd02a609f887d03b6011c45980e3004a13fc054413f8612251401284ff008e22cc28c851b0a9a2d9c07586710bb2226449d82271a3e0d0a012c13f128a00942a04147813a15f209fc0471166009442f80eb1286001c47a850f11c2313c397899b184e1cb44bc876f000e23d402388b301d62484484883714c224ec2c484191412369421f8023044631c2055c6991c11009602388b3128602ac4a2813f0a2a0514012814710fa1ec43bf87a10a1a3ce40f5414788fe153433940ab828e232c012813f1286142c41c80ab1266125c2f189470d3a0f04568893b11b63b2c195863d11c1051e02388b30622142c09f8943004a0e3c43e81f5028e063c2f189330e6a07d426c8157021a011c45988390fd20e44082418f9072251c34e818f1132173433387f70e62011c45989a51275063e0fa8b5711de0fe20a3c50b004a26345c483530cce068c4a388e10b9a063a09fc04711662484484883711ea01dc0d988cb03ce25142858357071e21f427980f1096e25a439b8975027e051c3a9898d16de199c2b0893a828f009402388b31242242441b824919ea1f8c0a383ed0d6a0e4c0e887a30552238209fc047116620dc4848921096e25a44ba873701e2142c09f87f70fea1d6c4ed8cf5028e0f8c2a1413f85f612dc4b489750e6e34fc6ae8913027e080c3f344b78eaa1fc467a8891096d13ce5dd8972871f03bc5dd8d8a83cf01dc1428942836701dc4a181b3050a25120d9c047116623d428581b310fa03bc0f384f2836706cc6e78047116623d4285835700ee00944908909107220dc1c78d2b0fd61fdc3fa88e10e7e1cc44ed83130c7a07244bb8f0714c506ce47a850b0366250c012845b03a207840ae887d09b224cc24b838f0fe21dfc254841912750e3e2858077004a20e41a9866711c217341c7445b93ba150a0d9c1b300ed0e3e695889886a7142c52041b380ce06cc1978e208553063c0d141c59d86052c51641b39072019403387c512061dda082c19d07ea071454140ab907204b433d8a3d145a3b0c4e9815500ca1f12012c0251285029e69e83530c11009602380db1166248422d802510be041400381810a9e251436b88e1127619cc33b838f0626313c321854d0b721c9c397872d08ca176c39f89c915d6266c391889905a606cc61382270552029c59f81e518a2152405542a985560aa417c828318a1153e012854190be0c260238b45116504be1ff83f906120ee2012c45b028a036c09789450a9e24ec20c858901b62c4c3c0876d087e1dfc3d0877b13921e1c09d802503d70a144a34025808e22cc49088370cf200b401285271e72143c55685411b0a14344708c25188207aa2a7c45b0c5d04be097893a88b7116c02388b30a2a251428580db0a9e18543098b468a9f142c6b8879f0a7614842188d370f0624cc24a84d9099d116e02388b310be001c47a869f08b5145634f869900ed143e328869f0ce513461b783db0c050e8e1da8ed686f70c4c1bd418f913220e403f807b01060e8c47e818e896f34fc6ae8d5f1aad011e26885071276250c02388f5005a251c003885f128a1a643258dd9028a125c6e08589083212a43c0877f12f21e842b5821d096e39ac43e44f38a1639aa268c5b909a225142e2893a89a3250c02388f5005a251c34c89e2898300d405d44a78c8627b2126c1db13e505165828932808f24ec25388990b92011c4a285151286093409d814509a2130443e84f3068a08745178e3489e7286c311863109e61372023c24d028a248448488370a1e2c543f887af008d14564a1824d0d3e) (ReplayFast.packedGroup 6 0x122624484850b1224742e286388cab122424285470b1a106468a46398a8e348a14cc29900ee0eca1fec69d07820ff2312c30705fe014a0a4c5a504a6052451640a9883202a4257445f87fe117c17381a68c3b049453a461980ce3882302c32f105917f628b8b84863f07e418f45fb864628b433d85a503ce2cd40aa45f782ba05540e685f589b204e20dec6511b860ed456b83f9060606f21d6c3ad0bde2d543f3437d88b20cb43154287862603c407780e1050e2ad41be45ed87de367402845df8d82175e094805282d717b40b545d588562dac70a8afc8ba31e1c4c48c8e8b8304bc12d81f1060105ee00a828d120e05ea2dac29d0bbd16ce02883f48b5f16945b980551215135602a80530fc20fd2004c00909a9063e004818e838b00240e2410580120412097c009025d0a5600482948b4f002472540418012010212dc00904b50506004814081bb002406e4221801208822aac0090aa916960048ec28b2b00244f5454d80121532034c00900d1164e0048a5c8b0f002451341bd801206f22c2c0091441160e0048a148b030024506457d801227422bdc00912f915b6004892e88c70024495445f8012249a22ec0091245114e004891e822b002408a441180123162207c00911510c0600483008817002420543b980121042174c00908b90aa6004845e840700242074179801205e20f5c00908a5079e004891a8157002448140a3801223f204fc00911dd026e00488da8133002456040918012295202ac0090771014e00480a280a30024541404f817204b45d440458a56312429f401381c6340a008c12d1e3d00260088009002620f402787dd000e1f4402280531aa61e9a022c83d00260044004804f0fba001c3e880450f7a15b404f834f0136026431680510cf217ac04b85b90b8a172400d87991e220f7c5a640518026004400487a700a202ac329865508c5014641e80450c5a004c00880090f7a01442dc85c50ce2006a028c013001200443d380510f7a025c2b6405180260024008883d008a1ef420c804f09ba18b43ee80070fa215b42a38589013e02ac2f28ebb03ce118c471865306321a441c8805115fa302c3d5856f1345014641e80450c5a004c00880090f7a17142e4801b1cd21e62027c0130012004441e80450ada1ef42a38589009e136431687c7159a10ac20c81eb092e0aa43d3404f907a004c00480110f7a15b4027805102b6074402987a719fa271c00d405380260024008856d013201540288679159a22b43e340458ada004c0048011107a026402a80510122080c3d38045159a0ba2022c013002200243ee809100a6013c41e8277060a1e6410187a70ada17ac177809f01562094415804514c2006c31b85cd0b1e34c42bd8c21199a1f343ea8463075e0eb4292898d13b6165c6418ca713cd15ee0098009002215b42f5805500a22b342c787c7199a127c58e456d907a026c02a8053086613cc1a185af0bfe080c04842e98f8e136445642198ada08620dbc56d036d009617480248423084401245798ada30122b4c56d1d1903762b680dc84ff09fc01245618dd60092110c2210049156e6c980248ab3170401242c7858e0092134c56d04d1155677580248aa72fec01245519d8e00922a7ccd50049153677380248a93341401245418c0a009228ac9e9004910be21780248a2315b4690450797da0092279cd25004912de5288024891f33e40124115822a009212ac25500490946128802488ff17ec012446d8bea009222cc5550049095e12b80248867164c01244318ada1f7a1f5c56d0bf909762b6825c87cf161c01243e38b0a00921c7c58100490d0e2c18024861315ec01242e18aa600920d4c56d0b29032e2b684308157032c05581a9108220f400388210d3e20d42dc8cf9004a3a6c04b85eb108906a641a84190b22001c41085b900a6013c32e81a90bbe184c5018caf01d62052055c0ab101106a620c850b1d96123c25440ab907a115c22a809b00aa014c0d480ab107a115c22a809b0cf21a74184838f09b220d42fe883103d63822055c01300120044065883d0b72115c22a809b0fa2024401685930f4e00942fe883515fa02ac20c87b31082266c2858b6d08d9032e22b8455107a026c00980090022032c3e8802d0f4e001c40480910b2600942fe8835015621042e28aa88157192c67e84d90155024641e8013002200243e8802d0f4e027c04d809100a6013c412882b008a09dc13a8dc1061a087411b8841102a25ac25b4203994620f2065c4550132032c29a8831107a004c22b809b05c21e541a1869d071e20d401285fd08561a3c32588410b2220d42e2838f004a027c029804f08661eac3e582031b7d0d0e41e809b00aa014c42285ff159a0d0a170c45708aa20f404d805500a60b840d4c5ff03520d0e692883885c3032c1708834819720f41a1869d071e032c40484d906110e3e67c883c819720d42c880130022002420c8053009e00942a380cb15fa159c2e4821d13fe1e62065c09f00260024008883d06861a7404d84570bfa079c46b8319004a20d42c88419104a20ac3d587b313061dbc4cd843f1c6a032c3e183911c7e1a44420863508d90d0e41e801308ae026c04c805500a6013c02888450bfe22b469284d9004a1e542c785eb06861a7c316884104ee0bbc182860d10220fac3e643438026002400888350216)) (q (ReplayFast.packedGroup 6 0x22d443f8c850902033c7188391077e0c4c286894b014a004429083410c861384393872f0e7e27244cd83770d0e12c40b085f10be61054342404f822a013c092812900a2055c0a681c5029207140278009127a24d40948051043a045411c889b035217246fa8241023d0716027812902ae071408a805107fa0434004821d04c208442158b6b1c2a2fa2130c04f025201440928009043a04544988f550832151c2c688af0ace1ecc3d7899b0fe22c5c43c83a30b02238c1a9893682af002410e811502ae18c434e869f04c224c4132c503126d098625d8211959a25020abc009043a045449a84bb127905263ed81a914c9013e0278009145a16940848155007a2d2c642894b06fa24d2027c04f02130024130806703ce0daa027ca2d0b4a013c0aa40ed8bc624fa027c009007a28b42d28149147a045407681090482013a084c36915ca0cbc08441498d3a0ff4135862e809f036c52f88e3147a0454027893902462502027c11501da033428680db0c86013c21585271a3103b637d8acd1e0103361348882809f1434004803d043a04543e389390bf603342c780ed115d002602780090e32052204dcacd1295013e027821101360904129824f0b4a055c132831f093a1a6c34e8f131c72252445a8f3f10fd1276108809b0482093c1298157009e1694132831f022a0f8424e894b17ae1bec4a688831282144c2e286670fd62624716449d8422026c120824f04a6055c02785a504ca0c7c1becacd02290c7e08a89351e021a7434f8879127224dc498851314d109960968ec50901055e2d2831f0bae055a04dc5ed04de019c0f3804f0135084608a821103ce0fbc03382790c5a06a2108c1c5042204a42d94211809e0d9a0f8c4ed0a69013e02781f104de05241ad83f483f3145c6b841f1809e0c8c187811500a216140f8812904ce05540fc8ca301b622d4182893d1c22226a0fcc05103e2013c094815501b6365c1828323061e04540fc88b91282384444f41f986461614120830505de04540fc88b1110a17ac2c58b8d0b921eda0fcc58504ce0904182832b022a17ac0fc88df0c8608443fe893d09b232f44984211931a24f41958a61097107e608a85eb06560c3c6db85470f821ee43988a1d1c76203c44688890c86324c38083410932054c36e8afc809f013c1328584809f0524197832d00ca013c3d383fd1695013e197832d00ca045456687c7009e13645a5411584ae15540fc855904de01940338b4b022907e62aa81f900ce09b42a9811483f3127404a82570e0e156c5718369078204940fc8459042217fc23085b109460df20fcc2570e0e2b8c2ad83c106d2049424e80950e6600f40fc815d0a9a10cc26d473385520ee42ff85488e0f12740fc80930c520cbc1968707025a15440aa83c1007a2de417480108e0f0cb41978627093a07e404a82570a921c1c1e0835d0bfe055401e82a88e0f12740fc855507e912762aa8257022a079c3138551025204b40298549004a179424e83f4897324fc46f818b112d1276096854d08660c240fa894b10fe238c49a86430a4e14344fa413d931a1c1c09e40d1940e286c3e180d11d99046624e811909711ca65db850b10c51c6618185a48ba71c644a644698ba611a238dc2f318711c665eb83b30d3e01da1bfc497085639ca184c2571ca904be0978651060a06f45a68055016602d415c826f04f2224c1bf8431061218aa389ca071de6124c3d34469844e11a2385c5191e6d12060f38b810af90ac64a08419056221940038481129a1c2c5eb894a8e1712044a686bb0e161e044bc86710b72252c388cafd091d1206385877f0fe2120444182b110ca27ec4738cd708ea227a385c2b110ca120444180e50a1a12c2384c971143a32da2fdc0f7024a17ea0b7c12501ea3d340b780528e0f16643ec46fb81f603d43d345c38b8639f237cca8d139e2fc237bc58b197505960b181650db51bc61e280508ddf1784230851e872f0e5c679456d80de15b2376c2c3057602cc2ee46eb88ae0fdc1de8c2303cd17760e086ea88ab115423085dc82db25ec0b646eb85c6014a242c4f70a6d101e2ec840680c3018402140ed862603bc1a087270e5e26244e4899b0956185c2f5857308a22f741208b0701d90d562428354811f1214047413d890a04f236ec4851039048624281208b8712142e146db890a25ba08dc4850235037e24280de854b121415246d3890a1b72368c4851a711b2e2428da085fb121417e46c7890a39da35ec4851b651ae62428be48d6b121463246b3890a1b2a353c4851aad01d624280748d0b12144f34683890a30fa33fc4850d6519f6242875c889f1214227467b890a1ae21c5c4850715199624286d08cc712143ba4661890a1ad227dc4851651112634f8448818f03bc06344f989f213ec315465581fa198432a80f90202124c3e8466181fa195407e8007020203e424987dc8cab2124244c0071115121e34d8a8b07ee0fe418180910af21a52242c9250caa24a4244862f0caa24a4243848510ad19563308655123919864928661125a1a642474661924a00b4247869f11d9029e63d80a681bb037424743998b220e62169c64305a518e61e588d889131224219414787a2051a14ac09505290a666e08a610531121e32e80070a1623b4640869d0f3a24b44e4885a890b18cc243848509b2246428584970d79) (ReplayFast.packedGroup 6 0x226c10e82f7107624342e4858b047e3c4c0aa81d107d21d443a987591312083c38f8a1d13b636dc155846b12a6179c03886da822b00f40128ef7001223dc01d889b127a02ae77788f6804b00f400488f7005a252c00e84b3004a2d2c6fc811d022a095c3028dad01561f6a08ac01d1136002447b802d12962d2c7108067022904765a5800911ee00b44a5861d1c4e0162055c4590a9e086a012c03d0156002447b802d1296009400e80651136045649e81a90b92359418b40b9809e24f2055c0ab127a019425b8589017104262f28cc4817300f444d85c9001223dc17b8eef17ee021a055c01d0966002447b842b09b602ac0e881f3021221fa055c065001a002447b801d02ba056c07f8e39021a00ec43f811516d500f605580b90fb600f40328239038a169c43f81d1001223dc00e8109829200ec38a87b081730074259800911ee00b44a5803d065e388409281370b4e21fc03381d109b6125c286815901b63d1201ec0ab001223dc016894b003a12cc01e832f024a388403384db02b502ae00488f7005a252c1968619015500f63ed806501722a041208257007a3c4c220403d803a10ac259800911ee02e46f9858900ca00ec26d815b02ba043471c85d1007a21fa05cc0650472071400e84b300a6136c6cb40ab802a0cb41278a811c41009612b801d09663884055862706d600942eb403f81b6048a01dc03b021a204c45388b5005a22e4458803f01560294084403f823a22d401688b9007e095c2198d33017100fe458803f0039047601d81250f9222d401688b9065a3884052810d1026229c4588109803a125c20c85610baa151c5a985bb0b8e1c6c6a640b9807604943bb87c90172052c45a802d0c6203cc45c40b980ca057445a801d00123a7403b88b104fe00fe20c858d0a06151c21588b71a2a179467f403b807625841b58253017221a42d3822f007d02e600e803b0aa2143405c40f38d32036645b80bb8a0622c201fc96102aa019453f87c8807700ec127811d015600fc286801d04ae02e61bf88b080830dcc30a8378807700ec51e86050f9100ee0068391004e02ac514803f09ea2212013c00900ed007601d812d147a02ec06c80b909b200740658257129e2b94016840d129622d449e80ab1dde28a444d401d81e600ec05c84d901b20e4405d812d09ae148400e832f129e0984129804101b603dc016894b10fe22d453a81e10a1a238c4e587a90f3e1cc437f8971150a06240138108823b00b445c401d807604b405c84d9147a1f6c01d812d01e6135c032801d01b2148401d80b909b20e4405d812d147a00b44a58a750156238c720887f03c2272c3cf89710f520524084c50d1076243445a80ef162e2c9407783130a1a1cc43a386ff150a06240c2816306ea0a7c10240f3807602e426c80bb025a28f431484950c421284571841104a639d436088b5023a21fa05cc03b01722b8c12b80f301b2042401d80b904b204b446281f301b6070405d852102ae29b424f85371c3a125465a887e82af00ec05c8ae30196095a05cc0d9007604b41ad86cf0171042606c803b025a056c5d4806701722b8c129825700a6073c079c0cb1739036601d80d909b203ca06cc03b0f1e04b42a880d901760dac1298af1045a28f445a87db0d8221fc0f0850d01962c5c728877f0a421e8429e40d9807603cc26c893c817700ec00480bb001200ec0968a3d01b21f44032815b01e61b3c0e0825304ae014c06582950d1a18c447b40f3825a2bc42a88629019629b206cc0090076253c12b84a1019629b405dc4d911ed010609684a102de036471881c709ee121453a817c807f21a41178f4c80770d2c01d800d084d00ee1a58413126209a400488f1007602ec3028157008209bc13a82ef0b1200fc1ae805906ca23740b38545044222bc1138af2807f02ec302834b0082102c01f80f281770d2c05d840b007e010412b80f38076002449888f116620bb445740bb84ae00ec14e82690c3a09ac05d80f3021102ee131831e80770d2c134889500760cbc30e8e211bf20c1c05d845708f2308a05dc00b084900ee44a834b04d2055c020840b007609bc51486250156367201dc89504d2055c1a5803b038a099443c85a70bbe0c1c05d84710845099644a826904ae0604132865707960cac1c3838912ae0532132c34b007624c4134831b08ae11e457682bd04ce099218dc4230695059e1c885490bca0c6c0b387d686bb095c31383230656152445788dd0bca0f74617831a86970c7c4988269001223c449a843306963884191832f065a22bc0ab87c705da225411c81c50bbe1e2a176c2ed143e38ea1a5c31f126a10cc498800911e20d2c44a85c915fa1ebc3e782ec8697019c0498931001223c41a5835d047201e402180ff1e021e2c457435d9262002447887c70c0a098c1358879079203cc457426b84d609a218fc2691262099649a8dc104c90bfe1c8895084d73c0425e4269801223c4016893882af019403381570f8d09861978ae30942094c0b741c585fe3d420a6c1b70299055e1968e20829b1a5c567865315d9052607f8440825301945c541159a2e1ec2084c8af11ba21e4498889501de013e1898e10807b1dec3d8401187820d743df894a8013002410e81150196013c0968ebf145a042451e88e30b4a056c0aa84d901b600f4486883b1e2638e45a587db073e)))) (q (q (q (ReplayFast.packedGroup 6 0x259c3f987930fee1cc43f589c90e7e260c31e831310e2202c2348977067a004410e80b3110600ac303886b0bd610ba059c3050d3a04dc1fb8391013e0dd40598b9a826f0fe437883fe826b1d8436e4133825a328447382b1117204cc4418313001221944a088b901c60cf4397899b1c6904ce2c0800a825b06f434f800a82471494631411f83ae07a4332411d8a0212a208dc4a90936126436d41158a822522089c3290551042617c860e820f28e4452410586261134141864506f60dd40d883d881cb10cc14c40df8016233206ac719031d02f60ea83af0179031e4c4898312aa091c1cd8958817b044c0d7852b037502e6398875b023607743f1839d01bd02ae55780fb081d02a6236869681431c3c3304071863a369a01fc3f5001204140288107006e30aa008c0710022122432e803f1136004444b80a1110a02a4433848f1c6a1e044bc8be915fa08742dc87ac8153028444281811436379c65940a18cba00fc0508887002215ec06388668143197401f889b0142219c24780690b0634744448391013e227c53085890df216e43388e3f0c9a193c5e440a1912e004471a87850e622cf2046c08f1cad021e1428e9b0dde2a2a023c50f0cb611ec377402f8782124434a86230ca600bc1f540118022212201fc89b113a0d246e840119136225c008889f007e140c6e840118022226c44b802d1116375426c8a39008d01c644e8503112d004644b8047113610cc6e080110692227a01fc897007e10cc6e080478a06227201fc8970b1a151c36a8b05112a140c2158497113a39cc00acad518150046247889a801702840088015001624d4120893d007e2a1a005c0471296028419b801104820054005886100e2238c3218087011a076c49e8321072214344a589f30a4238c4214858b0aed01c6050832300e20ed41908ee8808f02841918011049e094c0388047002a002c43083c1090e252405e80b901520c8477b80d50d1202ac47185870c7206ca055c0ab06a503561e083f6815302f405c809300e202841918c850022002c59985350366118457680a8817b01c405083c1008e00441298323190a014c0df83f48173024c03880a1002a0f042438011049e002c430814d01520c8477b89490a1602ac756866681571fd44ed834d194a04d2054c071014200541e0848712920c8c642800b18021b9c471863d1c0a24f2050c00b002a011c038801110c202844a48b451169028643088b501d6093c12982410142238c1da832b037a19442c3869b07ea135409f838910fe252c059850d01520a5c05582c3043213e410b40ab843a10e449e87b9171902a61da832b0ca2115c23086ad0a3e19d2050c25301421a6c3258a370af615e41f5845708c2147c52740a1916a094c120894b01420e441d483ab1296218456680cb09be24d41cf80a9174a04cc31484d28153252c56689350196163c32185eb1076243402980a50cf602a424f84cf0a4230b44fa8ccd10021ae43c8859b0ae502a6054889b00f208e410b82c2815303ac05c40a190c202a445a4011802a01c400888b5001602841b2886107220f041da88e30153252c2758bf08143011c00a8b4b035237d204dce33031500460388a311dee253c49a893d002a0c8c668801106d1023677b8a30808f0bbc00a800b00e20c14028889b077e023445a80a106d604cc0e68e29126a163c0548047013502a619588e30c4625242e6863d10aa252c084869681430c1444d805105de0904050862906560d7c47180a9129224f431e815e8153032c43080a912962b3449a84df09a502a634d857b10fe038c05c40a1877e2e9449a80a1013632140e6804681430efc5d289350856163c4a485cd10aa252c642810d0ba21f2c307408d80e20144046825f146102361918e2880e323dc0058059800e218200ac00b10c2005400388f6802b005449e403d83b62f82012c2e10b6d00560058861002a226c18488e304ae009401e80e5010d00f645a8323007a1ecc4cd8b13126a253c774403d979e0874518403b8e5e1cb44cd89791b49009618982271d62289403e401584ae0c1401281e70ab62d2c11c826f00620b0c01281e70ab62d2c1828257047209bc0188033127a334445a836b0612238c4308015129211540bf85b9057216b44b3800f0fe211ec3bf87af03423ac4054851710fd00562ad8b4b060a095c11c826f0062015c1b5810d0c4e1ddc00a893d0b120c242ec83f50572074414d82e507ce106421480a0804b0c1412b809514522d2c1b48365078200944a787db150208c422c828f016a02c42ff83e7099613341618a930d42085c334866d09f213f2012c30904ae28a45a5836507820e441b48093012a00542c4830510c224d439287331806035474f88b5004a09bc01d8a9d0a9100ee10e88e30626252c32185450c3e0b8401d803d028219d4293887f09fe093201ec93d12923ab470685648077087449e85b90aca1eac24b8764804b0254182826d016200942a482e1175d009604685fe802b0c1412b8e530aa6253c1b283c1077a36b41a183e305c217fa005c03d1136002447b802d12960074012821d00160cac02c824104ae24f42e4811e801700f444d800b127a002447b832300760024055400b807a002447b88e3004a00b44a5801d1c42019c08a81250c0a0d9c12b8391127a00540928e4110fe181412080bd0016) (ReplayFast.packedGroup 6 0x24fc65588e282070ca413540f382761c0c081814f0caa1a7434f87a70036142c07987bc8243084c423411b985215ac50485670b8e04842a5811a802f005c00782bd800e1f7215dc54505a9026e04d88f28537193414d4129805a0ac2008c12900210a7614e836c808f0a7402342b9880e004215bc56d00210ad63898010825f04bc00842b38dda0042157c5c1002105ee0bd8010855b189400842ab8b5e004214fc51500210a6e7348010852f0e840084215842a004214ace870021085e10b801080df01bc00842918fca0042147c4c90021030e0618010851b139c008428b857e0042141c2ad002109d6514801084db2d34008426b92c60042134c29d1b99099e22e801084cb114c008426392160042130c3010021097e5d0801084b72d740084259853a2d7a127cae7002109365448010847f2a64008423d9406004203dc07b002101e603c801084730ad400842378522004211ac2b7002108c62ec8010845f0acc008422b853a178203fc07f00210886146801084370c140084219853a0c32102c2c1002107ae15e80108107020c00841e78bb600420eec2bb002107561618010839b08e400841c7846200420e2c235002106fe11e8010837b0c1c00841bb846e00420dac2eb07d506ce4718cd7002106c63dd8b8c835f24d449c802d11e21a7c06a418f8516004206ac0d504b5062e16b82d90fcd059e15c801082bf007445e415b8c7e321a073c15b0192057206ec3250dae3a643388b8f0d5a3922043c85d01ce21340af86710b720f5c04380dd10ca213c1d3816682fb19cc74c851e810f15b40434135826a10b20afc85d02be0044073884d0ca2213c3258865074e1724430814702cf123c2c586f882bf2f042ed830502be2c04430415f9782176c328864d0cd6123423e8ba1132e025404e82e303f60fea0a3c6990d3e057a073c86102fa21943258699091e051c1e880e703121a3a073c17d10ca051c1e9839110c2217407381f10509039e29088650d32123c65088510c9614bc0c5884b02ce376442381e101cd062e17683c90022211c2648e230ce1051e430817d10ca1a642478cfd19fe2ddc0c58095013a051c2638b7c8317219434c864b031315e4338417d90c200b4428869f025a123c42e85eb012e16e42e489b500222f0418286ea82df09241cb816b8d8e0bcc330416785ba2a1a0b1c1e707ed057e432802d10a1055e01d8998829f124c008414d8a26078457b853f0c261d143ce4041874a260c39f87e7059e01020a5c60f059a181a08bc941005a23ca058c5cd1cc625d2053c72b12ed026e003885c807f360c01f406388b20ee201fc3550c76170c353402f888e038c7494021896636b416385270042233c24b893f0b2210645f584ff0a1a220401789711626036c03181f51ac600fa031c4dd022900fe0fa8f4d02aa015c032843f00361d9c4e48de511c60154352402f8a1a22043c48769155a1ca421f810d03ea3c0c77a4021804210bc017869d159a174a017c93f004210bc566894d005e148401f86230b2900fe1e089d519090086010809b159a2532010c2570ff600840048863096615ec053857107de0fcc185830300d20dac4e9803f09fe125c03140a78af6002421982570aa60d94601827706d20fc40f38b3301620662047c0eb0a4e125c1578117176e0c440478af9075e341c3c689b7067e12b423386cb184e07943c987ff0abe029a0a4ca6504b90516281885c82833d0c428413f83d60ba428e41378a523022083c0691169036629389c9131217ac2a38abf1da230b4091816b036a190c227874d076102ee32b80a30d2d01a605d80d9117200b4034884b13f22c14083406981b222e401688a5097e21a403480bb116e27e424785830b1e0e4437c85b90ce238fc634406991c6036445c802d114a12fc4348069017627e2083ce5f091d03ce20c86370b8a3b2c32f8617147d0366079848f020e04dc452813f115e036400a88b0826f04dc425869d1162041c26c88af0a0622dc00a848e826f22c409b869d091e04dc34e81410f66266c71a809b10d105062818afd116e192c4da413f89b2001c4254137800e2292083c0bb116e041c67e88b8820f00b408340d18b723c42063c7e3018e1d42059c69b07762d340a2409f826e16941e1814e81371a74231859280db00ac6f38a7114360ee43de840d055202cc00d806d0d3a0ac404d84330a0d026e31e85c50ded01b631e85c514e2379c68e8583091e0e4404f858b0562308404d82ef00da361c22f40b39bce286c53881eb05521ef434f80b30ce619dc3118778816716046ed869f091e34742c1809f0562190c1c88bdd10021e445c682450f261ff450e89710ffe0c642a38a711436379c200874f066e13fc6498705092e1f1c58283d701d234c45f485c9045500ae1b7802b01662204066c50310f502ce43f887b0d3e123c0598a8b0ce2220c31185eb12c60d14008821d1d7102ce2dc869f091e21ec05982850ce6220c31185eb068a087475b40b388f6147c1b6869f01a20c140378b4d0ada0ffc0e08b9303f500ae43f887b0056220434f848f0166220c35d8a8b0ce63a6404385d90a222ba200ac42b0b16151c20c801506fd02ce01588810c861a7c24785eb0cf221a40668b0517fa211c00880eb012e0c145a685b907fe0e4458086ed0d0213fc10e84390ff900ae43485910b8a)) (q (ReplayFast.packedGroup 6 0x2e5c051c0a301830e0470540b180fe03ec03b819907062574040c2ad039a059a03bc5a701fe07d4195832500ee041c04088bd11f223cc113850b016102061928077020e074418782f70182089c46a893e80ef01dc0fa8eed0dae02041ed88f6810301dc77686230cea03cc0e8830f01760bdc03280fb027608ac74d808108f2010c10e80c10afd03ce311828d051e003a05dc02d004d01de2d3862700ee03cc0f981f501f6019412a854907ce0e3c21980bb01b3036401340bb81761314266815881e7169c14986230c4e01dc2db81f3064a0c3c0798027014611bc0818699046222d454f893c8207169c14980770c46189c2db85b501ff01fc0e6829481e719e402381f501b101de2d381f50bf201da06cc02d11ed03162fc80ba815f10641a08a350e5e185c4cd8d90808f009c01680c5008e112434f8f4300d1011e2478027015e162c062802d01da190c471804700d2112406880d913121f2c54640d9815e009c01680c501da190c471804700d218fc320844901a203cc26884ff0c262c140d7858b0bd607f42a385750316088c11485271a22107c36d8bd90ef61e1c08c80d881e717ac1138eb6808f04ec00681411cf2011a076c02d027603b4034800d0282172434f8a0701e608740818ec9069a188c19380ff05d205f2076c547005a112408a87fd0ffe25c450e8e3b01da125c382831311c6180c06884ff1b7a0ce425540ed88922c14478826d043603b41ff41158bd61a041c88cbd005a112475e80d10b92238c1d3826d02bd03160578503004e02bc0c18115018a2ff4034418b8bd63ada0c1c027005a23e4488883f015e031403481150a8e162c2f581830c6635dc0b48419012e120c2dc85bb0b8e062c02b8065087e006c3b38769040227244b88a1d02462ecc0d9c41d0db5062e10d8009036607340c5826e8367086c004801b038e08fc0c5c43103b9060e26c8168822b00b447c80db804224dc26c8540818b140c062800d0b9224dc26c8ebd0229031609d802d0282178c2598169004102be01380af09b2031400680db126224fc29386370a1617345de40db815e01dc26c869f1262084424740c580d202bc26c8931042210cc14c80da815f15040c58027019602bc2f5850b0c6e03142e685cb13ea0034290852500d2133c5ce8495106623241888637193e1e0c2ae841b01c213ea057c50b0c6e00b42f580c5159a163c2e689f5105e14ac0c18a6317121fac3f989c90f262f7430682cb015e0bf20c5c93f147201da0b4cacd126d034e48b838d070a072c069414784360ffa013c0270b222502013c0270a062502013c02710ca253403b894b0d3e2c1449c894b0d3e1aec33984ff12820dfc247402792960ac445c80270622001c07588fb02d200540a3894d0d761a7c33886730b721c2c11889410832089c01d833e82d3250415888b901d605a4397872d12d225e43f8899b000e0ac445c80eb0366062c4a641b38b8a17f20c5c8fb12961aec34f89b50e2105a615888b912e6009a0a8c1e51b12050a0a4ccf50cc1009e01388fb000e01dc432402791a200244328027129a051e1588362804f23440a3802710c9051e468813b076604cc47d41458316182416482cb0fcd03361d682fd0c1d022633d879a80831cfc4c1831307260d44125808900820b3c0b4864706e902ce322880c802b005443f402b85ce097200ac87b005621bc0168883002a10cc6e085031101005643d802b10de00b44418007108e140c4408699160a005443c402b805621b406688810d3e194424789b5028a02cc44141459d7a21ea094c2070da61aa2081c21d044e0d1403440ed95fa2fa42dc821d044e0aca01fc6d1007d036e0768940811b0c4c31e850b0ab9021e5f487b30ede10646a2406f829209da036c497011900664988d1b10b9005e00c8016801b0034381808700da0544318406d801a1c0c06d808701ee01bc0a7806d18be03fc3e1850d160a1f1c24b84ab0efe1e841328f3903a5021e037806d0206003404381218a06218a081c06d10ba040c3818329029e03fc3de410380da053c3818345037e217407b87bc81e736f435f87ab05de272462983f680db01bc0dd89fd11c603cc085806c81e706cc006870300de053c6f1850d03b603cc2a1879d139218bc2198bf1072209b2079c06f056e0ac2037c06f028223cc3818655041501be01687030caa01bc07980ff028a0ad438180f701fe053c74d828505d2147a079c06f001a001c1d9886313c63a6c32582850462396c27684f10d1e0bac6bc406f8e061954037800d0a16001c38180db108e03fc07b8b050f8621e40e2849713fa09ec3c1406f8e06036c0f0850b03f2284a006c00d01e6040c34f800d00de233c28188c8820701bc45e8007109903ce006870301fe16ac135400d836600343818103028204a434c80f310c6195409040f38e0603dc07e800d02060504094869901e6051428583530fea276c0a78e6b0f85051638180f7029e006a081c0f3001a1c0c06d869d0d3e053c62f810303a6281c321801b081a080c3e18a431a6e1fac3e389c909b22e9c2534103829e1f744328863065218dc1a2821d03fe2172079c00d0e0603fc0a3814510c5003610980070e06040c0798101001a082e085886e801b084c381810301e6003434f85030216082a109c10301e6001c0df800d0e06378c479869f13fa) (ReplayFast.packedGroup 6 0x23cc0a088a5117a013c428815f0a0623e4053c44906e2123c215837f14a6022a027c8f30832050445280eb009e23c46d68b1319b21e04219825712f20a641a182bb11f1013e0a088a501d623cc02780a70892123c098c5eb012e042c2dc8671086a19da053c0eb11f218dc1cc404f91e60504452850311f21aec2248631091e052409c84c7147a04c41b3836b045a05f45be832b04a61f440db857911a6013c053413182822294479850311f21124318848f0292131c51e8139022e053c46980530262013c1ad832f04ea1f420a4c141114a112435d81830316053c0c4413191e6050445286bb08920a64318848f1aee013c0f68149029e014c0988a3d03de04f421d867083df062c26b8e31036e15e40538202826307b40a4814f00a604c41b084c3098e09d431581b50aae1f420f6c367098e060a0ebc08303a905060a081d7143607b408588f283db040407c87d0836b062c0da818283af0d341a383291df1074e2e48ebc839703f43814181830207ea0ccc1810a3d00560cc8014833f067c00a41a1834200520cec19d002907260f68014838f07bc00a407b80f600520cbc197002901fe03f801481f703ec00a4101820200520e2c1f7002906fe0f98014835f07d400a40f581ea005207cc0f9002903f607e80148107020c00a41a38a3600520bbc1770029064e0c9801482e305c400a418d831a00520bac175002905ce0b98014833719e435141958cf20f7a0c8c6790a6d009e34b802683171a3c01341838d26009a0bec691004d05ee236802682df0f34013416d879e009a0b3c3c5004d05661e18026829f0f44013414987a6009a09ec52f004d04e62998026825711fc01341298776009a08ec3c1004d04663458026822f0f2c01341158d36009a082c699004d040e34e802681ff194c01340f78cae009a079c4090251021e2c6808681b3086c15540c586320362055c4990239009632c8024814f06f410a408d866205ea044c2cf080501ce00680aa80070c4419b8add0005017e24b8313000e01cc124816f0d9203cc397876f087a333c02f407388560c4c00387510ea61e1c4b2819516d6266419d8529043e30ca025c50b06a61fd44ed854303ae1fc43bf8bd90a761fdc3ad87eb018a1cfc31e83130392029c07886bd0d520f94103839501120232020c249007f1f8c0a440298a1a362c7278e6a801f12d421640058d3637240134003820e001418880030ea21d4c3ac873f12ca276c6c587d30322166419d80f3002a087c37a86ab0d6e00c4386800f0fce00a408280410d72091c08f85428053041c001875913b61d4c4b287d303220c440028d8b002a0cec018800f0fce166410f86ab005a009c4718029048e047c49f869913de1b5a014c10708660a6449f400f87c20e441c988e3013600b4013800f009624fa001c107000a0c444a8839307360e74001896501e60924330400385ee041c00283ed07360c441ce82490cc203cc4b487f1007e1cb439187270f9a34b433d86650d9a01cc0168003005208941ab86ae80530c441cd839d04921984079872d0e461cbc4cd82f71a5a19ec33286cd00e61c5c2ce80f701e200a425840f78cca1c5c2ce80f70d661114144400387360e7433086e106220bdc696879f000e000410f80f704120a041068b371dfe1d94001853a81ef0a8c15085cf0d6503ce3e985991be20cea039c3110a121ae42df860b0b4616842cf80730e3a1c843b2896909d100160168027121a03cc3a989510726001447140f392ca0644482400586220bdc6968015000e214c007844b088600144a887e304920fb41c8811f0d9a1c5c144804b1222142c2e68667144601ca025c657082d0126024804b166e205a044c499092e12942968e2f0111000e002800309ca19241c5867f0a1238ba06cc39306a1024e04982ad00f207340ea402b84f209bc015843281a711cc2454025846e0092062c63d06263112060c3d501820d341198a070f7903061ea80f714361ef2023c09f0cf2011c49e409f804e027c34e893c817724f4142811681631ce408340ab8376053c789834c8153068c00a40138626004c16982a4806f146400a4033837e1c0c0198037047a086c57681668147089c0b689748117151c2c68e5c80ef198416c860a8063259409e400f86660cc400787db008e00c400d82850d3213fc582848f0f7a0dfc3e340318a061ef2007c03100ee03ec00788f7018201941fa815502ba014409584da801f02ec018832500ee022c05580fb1e36003c06280b10656188c05180a9116a23346fd893c811700c41f080c500ee03ec06c86230146022a062c07701f60ccc19580c48183030402a40c580ca00e60ae8155098e3552018c07701f60ccc195803100ca17da018c07706660cac018809301f63d342fa8dd6806301dc01880fb1dc900c601c83310162188c07d8077008e028c34b825901fe1a740798333064a0cac18786270c5a136474e803100d203ec0328155021a04e448b809d033608641f584ff0686090413c821d06761c9c4c18b37119e0bc4464403180ee03ec19586230062034c0aa40398c4603ec03b8047014603cc05880ff0d3a0cc4195845708c20314054851d00a6086412e8171033600c401c8d950c5a09ca07fc0fb00ee011c05183330656188c349806502aa2c146aa40f3808e01dc07d862301563c6c34c800f0ce2))) (q (q (ReplayFast.packedGroup 6 0x1ed421f8ae10ac6008c07940318eb600c4020400f88321c2437287530e6a1da43cf803f0fd210dc29d8761001d00d600a801b01ea0ccc0388079006900c6398873d12e625d410e8153006209c204dc07f0fb50236124897502a600fa044c503000502061cb815302d501de0ea81dd00f601fc21881a6805303e4014402582f60092009c01300e306fc01a406d8a461b72030c12b02f9017e3388e990315012e7888e990455011e1ba837704fa02240b080a0807703fc0bd817c807300340398860806b06dc0c4805280630904038402982020af2013c03b11ed005607b808c802706dc0c481a30151000e013893d11e6001c42e800303c2004c49f8513120a20cc00a88c9003a12cc6d689d708b601b42e585bd05f60bcc6a6814c802b026c45880290007000c04d88b1002624fc00a89051066142c0188b450ea61e243e6885d0012007447984970b9a09a4333895104920d5c3fb81370e621f4c3d18076804f026c4588013017624fa001c09b1162004c49f809f002a011c04d88b11192004c49f8905106600c449e873500050056067802d127a004c49f801511be026c45880cf1066012a00ac0cf000e217400a81bf0392014c07b816f031e0624046838506661ef40c68080802b026c45880cf002624fc41980150096237a00ac0cf000e217407b808d002a03ec07a87bc802b03dc04680cf000e217400980e900be00540bb817302e2064c28e87bd08ee11cc013832b049a0e1c029828300c1009e07b801502ee147423d819302e205cc05b810d00a60b7c16d8027040a00d401c4015802a0e2423e807f081e1472086c17702e21474029818f04bd02de03d8079002a02dc0ae815509b2245a074c01302da05bc02981bd00f1011e02388f280f301ec054801502ee05cc28e825f00f2088409f40cf802624fc479809b116202ee023809f968a217202fc19d015205cc0674013802623cc49e802d020a027c04d88b1000e21744828833021a232431884d9053224c405d88df00be10ca05dc93d002623cc074802d020a1aec1958117017600dc153410d802623cc49e809f013622c401681050d7619c474c80030456260c2d4875105fe05f204fc09f127a03a600988f3005a041404d88b1000e217458286011261027e00988f3005a1aec49e810503d9004e009869f12790236198808c8123079c0eb404582ee04640cf805504720e1201ec09107ed004e022885d127a123c01e85b9013622c400988c9025a04cc46f8313167630bc6984013808a217404d88b101d600f449e8013053a123c2dc890510662cf4393872f0e5a266c3c98c271a621aec3398e9909fe39241ab84b101d2165c2d4841500321b6c46f821f048a083a00cc12902f9004e022893d091e00f404d88b10462079c1368e490722193c0f6867314ee13bc276809f11be006446480130265006604d88b111fe00640868568813f04bc11781cd02f1011649e848f160a24c4566809e807b00f43268670807b058c724803d02fe24f478888df0262004e2868643013622c418980ef16920cf41ab8b1f12621c9c374879f0ffa2c1439f81df008a004c42e417f807a232404d88b102c639240988f1111be0c4c07786bb029219bc29084ff127a2d2458f89310f3e2c1442e81db0a7900f60b18e49013622c40988f1111be0c4c33b84ff127a026c4588b491b1624c43978b05007a21720b1c64f0ce103760d780a902aa005401b817e8137026c49e40cf80fe1ef2060c1c507fd02d613381c7038a09840b1409b801a026c49f85cd0182286c05a885d0f7a37746fe810081930c2c0a740b581822174006809b127e173419483471bfa03e204dc09b11e61a7c06e80c103b20bbc1fb83ff0382060450d80b503de07d419483470332033c06486bb0c9e298451c81911aee135c26e41ef946200aa0ecc09b11e61a7c24780c110ba03740cc86bb14c217ac2c48be283331a7c00681258ce619c474c829d0331037606e8329064e378c0f940dd868e0d1407c81f48137049446481ef127a0bdc016809b03b21aec0828ef107220e4c06e88e283b3078449f85130fda11d2092c1ef05ee026c092885d03b20fb43a98757131a1e4c04d81d903de24f417b802d08ea24fc35d81050c5e16243078a5308b5049604d812503c21d644ed89ae824b07bc17b809b03c20fa41c889c5024a0c8c73a87770f7907d611d82330f79026e1f081f501360d1a0fbc1050ce107d61f0809b064e0ca40f9cddd0f7907be006893c836f03dc0b681b6831303dc0b78188813703f404d41ed8ce219cc74c8231006e39220dbc1710711068e03d805281af035c472419b8b2224f20c5c5a9045501e603c847b08e613040ea4189831e0e1a0afc3130622239418488ce82b325a43d78d48829f059c0ac8052802f005c5e94149823a060a0a0c22701de29645884139835e0ffa098c1a30ced046603d819e822f045c0be408d844202340bb838c80db123c12b827f03360464279404f82e60a4201dc8f302822294036803b160a140c22488f88077013c479859108320504452885101d604c42e48227007628ea098c141114a23cc28188f9089204e403681310d7619c421d8231027a06d2098c503026223e209cc141114a23cc2198299027101b647988f100da04e628188f8814f10ac045406d8282229440f804f11e601b40538850809f) (ReplayFast.packedGroup 6 0x41c0018bfd01ca000c0038bfd005a009c0098017044e17244888021083201f475b87b30f5e17bc2f4876f1336276c3e784370156042400e40178b22000a009c00300260cdc00f810b0afd004e00380df002a000c20c819b121a00b401385c9020e004c113807d0622218475b87b30f5e05040d785e50bde17a43b7899b13b61f3c21b843f015604242148057002e136c259801d885a1b643af852b18aa19f200bc0e702ba03ec018806304a20f9a00ac00703a6000a009c13b020e3ac441d890d000e000c11385c901be004c393872f0e5a260c4e48aeb133625e43c98c270aca05440a286830c221ad2007c3ff07ee071402a40078006140c0078015001a25240078007022a0a6c00681bb04d627f40198ca8802b003c0038003002e007400a8acb10c5005645b801512920abc47183130a1a03bc488883f043600242c88b171c3602bc3c2878100ae087411482230dfe25e413c826f086610c457e85b90b8e16ec0f5816500d6061a00ec00f000e005c001801d005e1aec08a811d04ce0524030803c805f041c072802f1199007609981150d7600bc06f801d053619cc15c84ed036900be0838d8b0e5e266c58b4019843604e200bc007001e005410d8038802b040c08a8948801f001c00a800f0206005a007c015001e123c00bc0891291005600a8007022a1aec01a4015801e001c00a8103091d005600a8003020e089c4a480370e5a25a44bc87f10b220c5200ac00f000e0454247800f000e1aec08a801511c604a401d804a802b041c06f8311002a000c113801710c2038c1a0872d12f21cbc4ed800b107600bc49a81db001e001c2e486bb022a0dbc00c803b0306148409e833508ca06ac0dc819b00b6043c2b2853d0a0a1b4a00cc0030b92003c0038391029e02940cd803e802b001c08a8039061601440a781c70029005e0038115002e03544714017802e041c1898018807f0c4c113833b1052056439387431306011c3f340198282000a007c019001e001c001803f0242078c565403f807e040c4a4850b0b16172420c84e2807f00e41858051029e071c1fc403987ee0ffc0e2814e80331aec0038019022a00d60928e990ce208ac50d8035068e3774089403581f2040415440198006001c01a81070072040c00c81a511c5006607b81290032060c1fc83f70386026201cc10701be028c4a44037820e25d406f4035820e000c01a80070d76045402f817d02ce053c02880c08027041c06f8eb11475003e0018007001e004c08185031291004e009850312922c1449b850d06fd004e0d783f901920ffa007c0070026003a01ac2270a1a050430d86de8053140c4674017801e001a00ac11507f1004e00381150d760492007c1af022a0fe40648138800f009c003800f0006172417b859117ed0046547806e800f003c01380110026001c6458a1b0051004e01380fd000602b41a64011801e041c0018eef004d003e0138003001e004406f800d079201a2008c00f0022037c0068069003a005407282310081003e013800f0006004c00380390792212a009c027001e000c03981070026162c063831103c20d3c28680ef1402362c6968393073a1c9c397872d05f6260c37e899b12f201240c283590cca01d43798421010a12ba009c073020e009c007801100060394486883b01721e140398b17020d003e01380070022003c0098861002b1aec00b40138396000c00880270d76041c01a80411d6619d4759883b121a16e40f38a790026238c1c9803f048a00dc2f3809680270054018801280831aec08281b50ce62c140f8809d039e0fac0be40358462007401a81cb0006041c2cb890d1076238c1c9803f048a00de2c580c70a8e106417a824304521adc35586b9023e1e9201ac015006a0aa4199804e806b01fc0e6824e803b1aec0fb400f8022009c35d8039020e003c02c8017820a3a643388673046200dc00b400f8022009c35d80e5003a238c01a800f1d6619d2007c597001d00fe1c986c5018a07a439a898312ca1d444ba85990101003e41d890d0622000c0cd841905ea003c28085090cc6054c057824301e21b4a007c41905ea0e4c188800f0dca008c3ad8731010225d201ac0270022039400e88e31076243435d80030b72079c11882171d66138401a849703360c4452d83930832003c17a85090da6158c12187ab044602cc36d403589c2238c0018935093e04f427e8175006a066c01f403581f600d201fc393107624343ed82010832003c2848157083203c407086ab0ebe1b4c2168c0a806b01fc03281cd0846010a00ec015003a3acc0188013042e3b3a018c0fb01ea1f6a009c1770026068403f840e804b1b643b086dd0295007611880248023009c00380270112000c00e85910021007604488cf0112218c00e8039129201a4488883f0006158424b84190856021c17a8b530116054c03640118072252403483c9007225240348863122220fc00885470622106417a82430452088c0a986b10dc600c4011875b008100c61888afd0116029c04b87ab0ade260c05f401186222524488883f0866106400882f500461d6c398808c804710643c287b501561b740a980af01e2046a008c311107e106417a801105de183c3eb87cd0f9e1cc44b88a1d0e12056467280ab0ac61424079401188320bd41a78911107e004401a80d7001e140428480310ee2)) (q (ReplayFast.packedGroup 5 0x2447182d1078e0cac13181c50af900260038003062600646218c410011004602e81e50035003e00180070bd6025c2dc80eb00260d3c1888077043a0082005c007005a009c009869f04da051c0e083910bd600340838003001603bc0c08095001e06540688096801f1434083812d11c62fc458f87fc8017004c34f814703a209b41c880030b16151c003800d020e086c05a800f038a238c2ee8bf1100a1ff43618a1d0516065c0418b01052e19cc11a802b1782015c5974005800e00b4013801304360004001890d1076037c4a48861001610642c8810b003e041c0758311011e24d400884ff0a02142400c801d11c60014011c21d015d001604880c314f20014007402180061644057401d988611442538d3d0a72017400dc143179a10fa00cc0eb100a1ff400ac73112e228743658da48023001c001808f01d6164420c8013161e386c3bd87850f021dfc02e8983017a1db43c987a1019a10dc6cc813480170004430800b01be20ec48680070006162c2f584190216025c00f810701d60c4405882f50e62008a004c1230d0900160bb849f11d63b3c2988045038a0fc4029818f070900060448005000e00b4013801300e6041c00080e501b500060018419000a004c0398107000e243406f8949033600042868b170f021dfc3b687930f4210dc0ef8f391b36150c29d842d035a0092000c007005a009c0cd80130006106410d81af07ea0e4400488e30002190c49a84db14f60044401805719d500260d7829f00aa0edc018807b01b2034c05440018026086c0d783f50722001c0cd883b121a000c20c8073020e238c0048057087e1d9c3b4873f139225c450e8c43094e0b140ad8c41176600540008223023500565d980070c86004c00182870222282411486da801306bc004803102aa0374093809a802306bc0ae80310013094411f40058196000c2c68547000e00b40138009002601cc0838419000a17ac04b8d150b72171c2dd804d080a0044014816909b2120c00a850d162e1dec3bf89890f4225540ef8bdb0a75005600385eb0006025c2dc8013043601cc08381af07ea0e4400a88e300aa01ec049825b0035005600185470832163400385eb1a2a101402680970b76171c32181b108a209143fe8971143a324c05581b28023001c001869f01da18d43384005800610642c68547000e00b40138013043601cc08380df129206a400280ef0a1a2c5c70d878100ae25e44d440058012086c0d7801907ea004402b8067087e01543b388e313920012009c089000e0074009802d004e000c00a848f0a821a7c010893709b2218c0858762803b000c00e81070b2211a200ec0070026) (ReplayFast.packedGroup 2 0x1120004003802d004e004c001821b000a003408380090866039441f891110c6057c07580170832002c21f8057004609e2005c0eb0ee200543b44009800a001c01680010006002c431810b00260034083886301d6001c488883f0bd6000c2c580270436106404b81690b8e16ec00788cf0022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2228511 : (runProg 6 (evenMask 217) (s2228511,get4 s2228511 0) p2228511).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h36 h42 h44 h48 h56 h58 h59 h60 h64 h84 h92 h94 h100 h106 h114 h122 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u56 (R u48 (R u36 Z2028 36) 48) 56)
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2228511 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3884,(R u1 Z6 1),(R u1 Z6 1)⟩,Z811,Z1659,(R Z2857 u120 120)⟩,⟨⟨Z291,Z3978,Z291,Z291⟩,Z1030,Z1957,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z483,Z4087,Z483,Z483⟩,Z1210,(R u48 (R u42 Z2330 42) 48),Z3467⟩,⟨Z652,Z1485,(R Z2642 u123 123),Z3712⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3910,(R u1 Z37 1),(R u1 Z37 1)⟩,Z871,(R u42 Z1732 42),(R u121 Z2940 121)⟩,⟨⟨(R u71 Z332 71),Z4017,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1097 u30 30),(R u121 Z2106 121),(R (R Z3311 u112 112) u120 120)⟩,⟨⟨Z519,Z4122,Z519,Z519⟩,(R u57 Z1254 57),Z2382,Z3530⟩,⟨(R Z703 u94 94),Z1562,(R u37 Z2714 37),Z3760⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3936,(R u65 Z71 65),(R u65 Z71 65)⟩,Z917,(R u37 Z1873 37),(R u57 Z3117 57)⟩,⟨⟨(R u1 Z392 1),Z4037,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1127 u94 94),Z2198,Z3337⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4157 u114 114),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R (R Z1313 u30 30) u58 58),(R (R u48 (R (R Z2460 u40 40) u44 44) 48) u64 64),Z3591⟩,⟨(R u71 Z739 71),Z1586,Z2758,Z3792⟩⟩,⟨⟨⟨Z178,(R Z3957 u60 60),Z178,Z178⟩,(R u84 Z999 84),(R u101 Z1901 101),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R u42 Z450 42),Z4060,(R u42 Z450 42),(R u42 Z450 42)⟩,(R u71 Z1167 71),Z2276,Z3425⟩,⟨Z602,Z1384,Z2560,Z3645⟩,⟨(R u48 Z774 48),Z1606,(R (R Z2802 u114 114) u120 120),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3896,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u1 Z823 1),(R u37 (R u1 Z1678 1) 37),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R u7 Z314 7),Z4001,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1049 u5 5),(R u37 (R u7 Z1974 7) 37),Z3245⟩,⟨⟨(R Z491 u106 106),Z4093,(R Z491 u106 106),(R Z491 u106 106)⟩,Z1222,(R u48 (R u42 Z2340 42) 48),Z3491⟩,⟨(R Z678 u30 30),(R Z1496 u94 94),Z2647,Z3718⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3918,(R u1 Z42 1),(R u1 Z42 1)⟩,Z884,Z1765,(R u121 Z2944 121)⟩,⟨⟨(R u7 Z337 7),Z4021,(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1101 u30 30),(R (R (R u42 Z2138 42) u44 44) u58 58),Z3317⟩,⟨⟨Z525,Z4128,Z525,Z525⟩,(R u121 Z1271 121),(R u48 Z2389 48),Z3564⟩,⟨(R u7 Z710 7),Z1568,(R u101 Z2729 101),Z3764⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3941,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z938 u20 20),(R u37 Z1880 37),Z3129⟩,⟨⟨(R u65 Z415 65),(R Z4044 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1135 7),Z2205,Z3353⟩,⟨⟨Z577,(R Z4165 u60 60),Z577,Z577⟩,(R (R Z1338 u92 92) u122 122),(R u57 Z2493 57),Z3609⟩,⟨(R u71 Z746 71),Z1591,(R u56 Z2766 56),Z3823⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3962,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u84 Z1006 84),(R u37 Z1911 37),Z3186⟩,⟨⟨(R u42 Z455 42),Z4065,(R u42 Z455 42),(R u42 Z455 42)⟩,(R u71 Z1174 71),(R u37 Z2294 37),Z3433⟩,⟨(R Z621 u5 5),(R (R Z1391 u92 92) u123 123),(R Z2566 u58 58),Z3653⟩,⟨(R u48 Z778 48),(R (R Z1630 u30 30) u64 64),(R u56 Z2808 56),Z3870⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3902,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u65 Z840 65),(R u101 (R u65 Z1704 65) 101),(R u57 Z2923 57)⟩,⟨⟨(R u71 Z319 71),Z4006,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1058,(R u101 (R u71 Z2000 71) 101),(R Z3259 u123 123)⟩,⟨⟨Z497,Z4099,Z497,Z497⟩,(R u57 Z1239 57),(R u48 Z2344 48),Z3503⟩,⟨Z685,Z1553,(R u56 (R u36 Z2659 36) 56),Z3733⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3924,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u84 Z891 84),(R Z1814 u100 100),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨(R u71 Z361 71),(R Z4028 u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1108,(R (R (R u42 Z2143 42) u44 44) u58 58),Z3323⟩,⟨⟨Z535,(R Z4141 u114 114),Z535,Z535⟩,(R u121 Z1279 121),Z2421,Z3570⟩,⟨(R u7 Z719 7),Z1574,(R u101 Z2740 101),Z3780⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3945,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u84 Z947 84),(R u101 Z1889 101),(R u121 Z3138 121)⟩,⟨⟨(R u65 Z424 65),Z4049,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1143 7),(R Z2219 u123 123),Z3384⟩,⟨Z585,(R (R Z1363 u28 28) u59 59),(R u57 Z2506 57),Z3614⟩,⟨Z758,Z1597,Z2770,Z3829⟩⟩,⟨⟨⟨Z264,Z3966,Z264,Z264⟩,(R (R u84 Z1018 84) u92 92),(R u101 Z1932 101),(R (R Z3206 u94 94) u122 122)⟩,⟨⟨(R u42 Z460 42),Z4071,(R u42 Z460 42),(R u42 Z460 42)⟩,Z1184,(R u101 Z2310 101),Z3439⟩,⟨Z628,Z1461,(R Z2615 u59 59),Z3660⟩,⟨Z790,Z1642,Z2817,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3906,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u65 Z856 65),(R u42 (R u36 Z1726 36) 42),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z327 71),Z4012,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1073 u69 69),(R u57 (R u42 Z2070 42) 57),Z3291⟩,⟨⟨Z509,Z4116,Z509,Z509⟩,(R u57 Z1248 57),Z2365,Z3521⟩,⟨(R Z699 u94 94),Z1557,(R u37 Z2703 37),Z3756⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3930,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z902 84),(R (R (R u36 Z1840 36) u40 40) u44 44),(R u57 Z3110 57)⟩,⟨⟨(R u71 Z368 71),Z4033,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1123 u94 94),(R (R Z2193 u44 44) u59 59),Z3328⟩,⟨⟨Z545,Z4146,Z545,Z545⟩,Z1296,(R u48 Z2439 48),Z3577⟩,⟨(R u7 Z725 7),Z1582,Z2753,Z3786⟩⟩,⟨⟨⟨Z152,Z3950,Z152,Z152⟩,Z958,(R u101 Z1895 101),(R u121 Z3149 121)⟩,⟨⟨Z436,Z4054,Z436,Z436⟩,(R u7 Z1149 7),Z2259,Z3390⟩,⟨(R Z596 u92 92),(R Z1367 u59 59),(R Z2537 u114 114),Z3618⟩,⟨Z770,Z1602,Z2788,Z3833⟩⟩,⟨⟨⟨Z285,Z3972,Z285,Z285⟩,(R (R u84 Z1022 84) u92 92),(R u101 Z1937 101),Z3211⟩,⟨⟨Z472,Z4077,Z472,Z472⟩,(R u56 Z1198 56),(R u101 Z2320 101),Z3449⟩,⟨Z644,(R Z1471 u30 30),(R Z2620 u59 59),Z3670⟩,⟨Z801,(R (R Z1655 u92 92) u94 94),Z2847,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3885,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u1 Z814 1),(R u37 (R u1 Z1666 1) 37),(R u56 Z2863 56)⟩,⟨⟨Z293,Z3979,Z293,Z293⟩,Z1032,Z1958,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R Z488 u106 106),Z4088,(R Z488 u106 106),(R Z488 u106 106)⟩,(R u84 Z1213 84),(R u48 Z2332 48),Z3469⟩,⟨Z665,Z1490,(R Z2644 u123 123),Z3713⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3912,(R u1 Z38 1),(R u1 Z38 1)⟩,Z873,(R (R (R Z1759 u100 100) u106 106) u114 114),(R u121 Z2941 121)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4018,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1098 u30 30),(R Z2112 u106 106),(R (R Z3314 u112 112) u120 120)⟩,⟨⟨Z520,Z4123,Z520,Z520⟩,(R u121 Z1265 121),(R u48 Z2383 48),Z3531⟩,⟨(R Z704 u94 94),Z1563,(R u37 Z2716 37),Z3761⟩⟩,⟨⟨⟨Z87,Z3937,Z87,Z87⟩,Z928,(R u37 Z1874 37),(R u57 Z3118 57)⟩,⟨⟨(R u1 Z398 1),Z4039,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1128 u94 94),Z2200,Z3339⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4159 u60 60),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R u48 (R (R Z2461 u40 40) u44 44) 48) u64 64),Z3593⟩,⟨(R u71 Z740 71),Z1588,Z2762,Z3803⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3958,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u84 Z1000 84),(R u101 (R Z1904 u69 69) 101),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z452,(R Z4062 u60 60),Z452,Z452⟩,(R u71 Z1169 71),(R u37 Z2285 37),Z3427⟩,⟨Z605,(R Z1388 u92 92),(R Z2562 u58 58),Z3647⟩,⟨Z775,Z1614,(R (R Z2805 u114 114) u120 120),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3897,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u1 Z825 1),(R u101 (R u65 Z1692 65) 101),(R (R u56 (R Z2883 u40 40) 56) u64 64)⟩,⟨⟨(R u7 Z315 7),Z4002,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1051,(R u101 (R u71 Z1988 71) 101),Z3246⟩,⟨⟨(R Z492 u106 106),Z4094,(R Z492 u106 106),(R Z492 u106 106)⟩,(R u84 Z1225 84),(R u48 (R u42 Z2341 42) 48),Z3495⟩,⟨Z679,(R Z1497 u94 94),(R u56 Z2648 56),Z3719⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3919,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z885 u20 20),(R u36 Z1773 36),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u7 Z339 7),Z4023,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1102 u30 30),(R (R (R u42 Z2140 42) u44 44) u58 58),Z3319⟩,⟨⟨Z526,Z4129,Z526,Z526⟩,(R u121 Z1274 121),(R u48 Z2392 48),Z3566⟩,⟨(R u7 Z713 7),Z1569,(R u101 Z2732 101),Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3942,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z940 u20 20),(R u37 Z1883 37),(R u121 Z3132 121)⟩,⟨⟨(R u65 Z418 65),Z4045,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1137 7),Z2211,Z3372⟩,⟨⟨Z579,(R Z4166 u60 60),Z579,Z579⟩,(R (R Z1339 u94 94) u122 122),(R u57 Z2497 57),Z3610⟩,⟨(R u71 Z748 71),Z1592,(R u56 Z2767 56),Z3826⟩⟩,⟨⟨⟨Z247,Z3963,Z247,Z247⟩,(R u84 Z1009 84),(R u37 Z1912 37),Z3187⟩,⟨⟨(R u42 Z456 42),Z4066,(R u42 Z456 42),(R u42 Z456 42)⟩,(R u71 Z1175 71),Z2299,Z3434⟩,⟨(R Z623 u5 5),(R (R Z1392 u92 92) u123 123),(R Z2567 u58 58),Z3654⟩,⟨Z779,(R (R Z1631 u28 28) u64 64),(R u56 Z2811 56),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3903,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u65 Z843 65),Z1712,(R u57 Z2924 57)⟩,⟨⟨(R u71 Z320 71),Z4007,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1064,(R (R (R Z2058 u100 100) u112 112) u120 120),(R Z3260 u123 123)⟩,⟨⟨Z499,Z4100,Z499,Z499⟩,(R u57 Z1242 57),(R u48 Z2345 48),Z3505⟩,⟨Z687,Z1554,(R u84 Z2682 84),Z3741⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3927 u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u84 Z892 84),(R u36 Z1822 36),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R u71 Z362 71),Z4029,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1109,Z2170,Z3324⟩,⟨⟨Z538,Z4142,Z538,Z538⟩,(R u121 Z1280 121),Z2427,Z3572⟩,⟨(R u7 Z720 7),Z1579,(R u101 Z2742 101),Z3782⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3946,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u84 Z948 84),(R u101 Z1890 101),(R u121 Z3142 121)⟩,⟨⟨(R u65 Z427 65),Z4050,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u7 Z1145 7),(R Z2220 u123 123),Z3385⟩,⟨Z590,(R (R Z1364 u28 28) u59 59),(R u121 Z2525 121),Z3615⟩,⟨Z761,Z1598,Z2771,Z3830⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3967,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u84 Z1019 84),(R u101 Z1933 101),(R (R Z3207 u94 94) u122 122)⟩,⟨⟨Z461,(R Z4073 u114 114),Z461,Z461⟩,(R u56 Z1191 56),(R u101 Z2311 101),Z3443⟩,⟨Z631,(R Z1468 u30 30),(R Z2616 u59 59),Z3663⟩,⟨Z795,Z1652,Z2824,Z3877⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3907,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z859,(R u42 (R u36 Z1727 36) 42),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z328 71),(R Z4014 u60 60),(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1075 u69 69),(R u57 (R u42 Z2074 42) 57),Z3294⟩,⟨⟨Z512,Z4117,Z512,Z512⟩,(R u57 Z1250 57),Z2375,Z3524⟩,⟨Z700,Z1558,(R u37 Z2706 37),Z3757⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3933 u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z904 84),(R (R u36 Z1842 36) u44 44),(R u57 Z3111 57)⟩,⟨⟨Z386,Z4034,Z386,Z386⟩,(R Z1124 u94 94),(R (R Z2194 u44 44) u59 59),Z3331⟩,⟨⟨Z546,(R Z4153 u114 114),Z546,Z546⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R u48 (R (R Z2456 u40 40) u44 44) 48) u64 64),Z3578⟩,⟨Z728,Z1583,(R u56 Z2754 56),Z3787⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3952,(R u36 Z156 36),(R u36 Z156 36)⟩,Z961,(R u101 Z1896 101),(R u121 Z3150 121)⟩,⟨⟨Z440,Z4055,Z440,Z440⟩,(R u71 Z1158 71),(R (R (R Z2270 u100 100) u106 106) u112 112),Z3403⟩,⟨(R Z597 u92 92),Z1378,Z2553,Z3619⟩,⟨(R u48 Z771 48),Z1603,Z2799,Z3835⟩⟩,⟨⟨⟨Z287,(R Z3974 u114 114),Z287,Z287⟩,Z1023,(R u101 Z1939 101),Z3226⟩,⟨⟨Z477,Z4078,Z477,Z477⟩,(R u56 Z1202 56),(R u101 Z2322 101),Z3452⟩,⟨(R Z647 u69 69),(R Z1472 u30 30),Z2624,Z3707⟩,⟨(R Z806 u112 112),(R Z1656 u94 94),Z2850,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3886,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u1 Z817 1),(R u37 (R u1 Z1672 1) 37),(R u56 Z2866 56)⟩,⟨⟨(R u7 Z304 7),Z3999,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1044 u5 5),(R u37 (R u7 Z1971 7) 37),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z489 u106 106),(R Z4091 u114 114),(R Z489 u106 106),(R Z489 u106 106)⟩,(R u84 Z1219 84),(R u48 Z2333 48),Z3477⟩,⟨(R Z675 u30 30),(R Z1494 u94 94),(R Z2645 u123 123),Z3715⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3913,(R u1 Z39 1),(R u1 Z39 1)⟩,Z881,(R (R Z1761 u100 100) u114 114),(R u121 Z2942 121)⟩,⟨⟨Z334,Z4019,Z334,Z334⟩,Z1099,(R u42 Z2124 42),(R (R Z3315 u112 112) u120 120)⟩,⟨⟨Z522,(R Z4126 u60 60),Z522,Z522⟩,(R u121 Z1268 121),(R u48 Z2385 48),Z3545⟩,⟨Z705,Z1564,(R u37 Z2719 37),Z3762⟩⟩,⟨⟨⟨Z88,Z3938,Z88,Z88⟩,Z932,(R u37 Z1876 37),(R u57 Z3123 57)⟩,⟨⟨(R u1 Z405 1),Z4040,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1129,Z2201,Z3341⟩,⟨⟨Z573,Z4160,Z573,Z573⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2488,Z3595⟩,⟨(R u71 Z742 71),Z1589,(R u56 Z2764 56),Z3806⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3959,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u84 Z1002 84),Z1905,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R u42 Z453 42),Z4063,(R u42 Z453 42),(R u42 Z453 42)⟩,(R u71 Z1171 71),(R u37 Z2290 37),Z3430⟩,⟨Z609,(R (R Z1389 u92 92) u123 123),(R Z2563 u58 58),Z3651⟩,⟨(R u48 Z776 48),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2806,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3898,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u1 Z830 1),(R u101 (R u65 Z1698 65) 101),(R (R u56 (R Z2884 u40 40) 56) u64 64)⟩,⟨⟨(R u7 Z316 7),Z4003,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1054,(R u101 (R u71 Z1997 71) 101),Z3247⟩,⟨⟨Z493,(R Z4097 u60 60),Z493,Z493⟩,(R Z1232 u120 120),(R u48 (R u42 Z2342 42) 48),Z3500⟩,⟨Z680,(R Z1498 u94 94),(R u36 Z2650 36),Z3721⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3920,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z887 u20 20),Z1791,Z3095⟩,⟨⟨(R u7 Z340 7),Z4024,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1103,(R (R (R u42 Z2141 42) u44 44) u58 58),Z3321⟩,⟨⟨Z529,Z4130,Z529,Z529⟩,(R u121 Z1276 121),Z2408,Z3568⟩,⟨(R u7 Z714 7),Z1571,(R u101 Z2736 101),Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3943,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u84 Z944 84),(R u37 Z1885 37),(R u121 Z3136 121)⟩,⟨⟨(R u65 Z421 65),(R Z4047 u60 60),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u7 Z1139 7),Z2214,Z3373⟩,⟨⟨Z581,Z4167,Z581,Z581⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),(R u57 Z2499 57),Z3612⟩,⟨(R u71 Z749 71),Z1594,(R u56 Z2768 56),Z3827⟩⟩,⟨⟨⟨Z259,Z3964,Z259,Z259⟩,(R u84 Z1012 84),(R u37 Z1913 37),Z3198⟩,⟨⟨Z457,Z4068,Z457,Z457⟩,Z1177,(R u101 Z2304 101),Z3436⟩,⟨(R Z625 u5 5),(R Z1393 u123 123),Z2594,Z3656⟩,⟨Z785,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u56 Z2813 56),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3904,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z849 65),(R u42 (R u36 Z1723 36) 42),(R u57 Z2925 57)⟩,⟨⟨(R u71 Z321 71),Z4009,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1067,Z2064,(R Z3262 u123 123)⟩,⟨⟨Z500,Z4101,Z500,Z500⟩,(R u57 Z1244 57),(R u42 Z2346 42),Z3506⟩,⟨Z689,Z1555,(R (R (R Z2694 u100 100) u114 114) u120 120),Z3752⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3928 u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,Z895,(R u36 Z1828 36),Z3105⟩,⟨⟨(R u71 Z365 71),(R Z4031 u60 60),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1112,Z2188,Z3325⟩,⟨⟨Z540,(R Z4144 u60 60),Z540,Z540⟩,Z1282,(R Z2430 u112 112),Z3574⟩,⟨(R u7 Z722 7),Z1580,(R u101 Z2745 101),Z3783⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3947,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u84 Z950 84),(R u101 Z1891 101),(R u121 Z3143 121)⟩,⟨⟨(R u65 Z428 65),Z4051,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u7 Z1146 7),(R Z2221 u123 123),Z3386⟩,⟨(R Z593 u92 92),(R (R Z1365 u28 28) u59 59),(R u121 Z2529 121),Z3616⟩,⟨(R u48 Z765 48),Z1600,Z2772,Z3831⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3969,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R u84 Z1020 84) u92 92),(R u101 Z1934 101),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z467,Z4074,Z467,Z467⟩,Z1196,(R u101 Z2313 101),Z3445⟩,⟨Z632,(R Z1469 u30 30),(R Z2618 u59 59),Z3665⟩,⟨Z796,(R (R Z1653 u92 92) u94 94),Z2843,Z3878⟩⟩⟩,⟨⟨⟨⟨Z35,Z3908,Z35,Z35⟩,Z864,(R u36 Z1728 36),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u71 Z330 71),Z4015,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1076,(R u57 Z2080 57),Z3297⟩,⟨⟨Z514,(R Z4120 u114 114),Z514,Z514⟩,(R u57 Z1251 57),(R (R Z2376 u106 106) u112 112),Z3527⟩,⟨(R Z701 u94 94),Z1559,(R u37 Z2710 37),Z3758⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3934 u60 60),(R u65 Z69 65),(R u65 Z69 65)⟩,Z907,(R (R (R u36 Z1843 36) u40 40) u44 44),(R u57 Z3112 57)⟩,⟨⟨Z387,Z4035,Z387,Z387⟩,Z1125,(R (R Z2195 u44 44) u59 59),Z3333⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z4155 u60 60) u114 114),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u48 (R (R Z2457 u40 40) u44 44) 48),Z3579⟩,⟨(R u71 Z733 71),Z1584,(R u56 Z2755 56),Z3789⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z3954 u114 114),(R u36 Z159 36),(R u36 Z159 36)⟩,Z969,(R u101 Z1898 101),Z3158⟩,⟨⟨(R u42 Z444 42),Z4057,(R u42 Z444 42),(R u42 Z444 42)⟩,(R u71 Z1163 71),(R (R (R Z2271 u100 100) u106 106) u112 112),Z3413⟩,⟨(R Z598 u92 92),Z1379,Z2554,Z3620⟩,⟨Z772,Z1604,(R (R Z2800 u114 114) u120 120),Z3837⟩⟩,⟨⟨⟨Z289,Z3975,Z289,Z289⟩,Z1025,(R u101 Z1940 101),Z3231⟩,⟨⟨Z478,Z4082,Z478,Z478⟩,(R Z1203 u20 20),Z2325,Z3456⟩,⟨(R Z649 u69 69),Z1473,Z2627,Z3708⟩,⟨(R Z808 u112 112),(R Z1657 u92 92),(R Z2855 u120 120),Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3895,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u1 Z821 1),(R u37 (R u1 Z1677 1) 37),(R (R u56 (R Z2880 u40 40) 56) u64 64)⟩,⟨⟨(R u7 Z306 7),Z4000,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1046 u5 5),(R u37 (R u7 Z1973 7) 37),(R Z3237 u59 59)⟩,⟨⟨(R Z490 u106 106),(R Z4092 u114 114),(R Z490 u106 106),(R Z490 u106 106)⟩,(R u84 Z1220 84),(R u42 Z2335 42),Z3488⟩,⟨(R Z677 u30 30),(R Z1495 u94 94),(R Z2646 u123 123),Z3716⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3914,(R u1 Z41 1),(R u1 Z41 1)⟩,Z882,(R (R (R Z1762 u100 100) u106 106) u114 114),(R u121 Z2943 121)⟩,⟨⟨(R u7 Z335 7),Z4020,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1100 u30 30),(R u42 Z2135 42),(R (R Z3316 u112 112) u120 120)⟩,⟨⟨Z523,(R Z4127 u60 60),Z523,Z523⟩,(R u121 Z1270 121),(R u48 Z2388 48),Z3563⟩,⟨(R u7 Z707 7),Z1566,Z2722,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3939,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z935,(R u37 Z1879 37),(R u57 Z3124 57)⟩,⟨⟨Z410,Z4042,Z410,Z410⟩,(R u7 Z1132 7),Z2203,Z3352⟩,⟨⟨Z576,Z4161,Z576,Z576⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),(R u57 Z2490 57),Z3596⟩,⟨(R u71 Z745 71),Z1590,(R u56 Z2765 56),Z3809⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3961,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u84 Z1003 84),(R u37 Z1910 37),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z454,Z4064,Z454,Z454⟩,(R u71 Z1172 71),(R u37 Z2291 37),Z3432⟩,⟨(R Z620 u5 5),(R (R Z1390 u92 92) u123 123),(R Z2565 u58 58),Z3652⟩,⟨(R u48 Z777 48),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u56 Z2807 56),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3901,(R u65 Z23 65),(R u65 Z23 65)⟩,Z833,(R u101 (R u65 Z1703 65) 101),(R (R u56 (R Z2885 u40 40) 56) u64 64)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4004,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1056,(R u101 (R u71 Z1999 71) 101),(R Z3258 u123 123)⟩,⟨⟨Z496,(R Z4098 u60 60),Z496,Z496⟩,Z1235,(R u48 Z2343 48),Z3501⟩,⟨Z682,Z1499,(R u56 (R u36 Z2653 36) 56),Z3722⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3923,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z890 u20 20),(R Z1813 u100 100),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨(R u7 Z342 7),Z4026,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1106,(R (R u42 Z2142 42) u58 58),Z3322⟩,⟨⟨Z531,Z4131,Z531,Z531⟩,(R u121 Z1277 121),Z2420,Z3569⟩,⟨(R u7 Z716 7),Z1572,(R u101 Z2738 101),Z3778⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3944,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u84 Z945 84),(R u37 (R Z1888 u5 5) 37),(R u121 Z3137 121)⟩,⟨⟨(R u65 Z422 65),Z4048,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u7 Z1141 7),(R Z2217 u123 123),Z3382⟩,⟨Z583,Z1341,(R u57 Z2503 57),Z3613⟩,⟨(R u71 Z751 71),Z1595,(R u56 Z2769 56),Z3828⟩⟩,⟨⟨⟨Z261,Z3965,Z261,Z261⟩,(R (R u84 Z1017 84) u92 92),(R u37 Z1915 37),(R Z3205 u122 122)⟩,⟨⟨(R u42 Z459 42),Z4069,(R u42 Z459 42),(R u42 Z459 42)⟩,Z1182,(R u101 Z2307 101),Z3437⟩,⟨Z626,Z1447,Z2613,Z3658⟩,⟨Z787,Z1641,(R u56 Z2815 56),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3905,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u65 Z853 65),(R u36 Z1724 36),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z322 71),(R Z4011 u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1072 u69 69),(R u57 (R u42 Z2067 42) 57),(R Z3263 u123 123)⟩,⟨⟨Z503,Z4102,Z503,Z503⟩,(R u57 Z1245 57),(R u42 Z2348 42),Z3519⟩,⟨Z693,Z1556,Z2700,Z3754⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3929,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z901 84),(R (R (R u36 Z1839 36) u40 40) u44 44),(R u57 Z3106 57)⟩,⟨⟨(R u71 Z366 71),Z4032,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1121,(R (R Z2191 u44 44) u59 59),Z3327⟩,⟨⟨Z541,Z4145,Z541,Z541⟩,Z1288,(R Z2432 u112 112),Z3575⟩,⟨(R u7 Z723 7),Z1581,Z2748,Z3784⟩⟩,⟨⟨⟨Z141,Z3949,Z141,Z141⟩,(R u84 Z952 84),(R u101 Z1892 101),(R u121 Z3144 121)⟩,⟨⟨(R u65 Z431 65),Z4052,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u7 Z1148 7),(R Z2222 u123 123),Z3388⟩,⟨(R Z595 u92 92),(R (R Z1366 u28 28) u59 59),(R u121 Z2532 121),Z3617⟩,⟨(R u48 Z768 48),Z1601,Z2773,Z3832⟩⟩,⟨⟨⟨Z284,Z3970,Z284,Z284⟩,(R (R u84 Z1021 84) u92 92),(R u101 Z1936 101),(R (R Z3210 u94 94) u122 122)⟩,⟨⟨Z469,(R Z4076 u60 60),Z469,Z469⟩,(R u56 Z1197 56),(R u101 Z2317 101),Z3446⟩,⟨Z635,(R Z1470 u30 30),(R Z2619 u59 59),Z3666⟩,⟨Z798,(R (R Z1654 u92 92) u94 94),Z2845,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3909,(R u1 Z36 1),(R u1 Z36 1)⟩,Z869,(R u42 Z1729 42),(R u121 Z2939 121)⟩,⟨⟨(R u71 Z331 71),Z4016,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1082,(R u121 Z2102 121),Z3303⟩,⟨⟨Z515,(R Z4121 u114 114),Z515,Z515⟩,(R u57 Z1253 57),(R (R Z2377 u106 106) u112 112),Z3528⟩,⟨(R Z702 u94 94),Z1560,(R u37 Z2712 37),Z3759⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3935,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z915 u114 114),(R (R (R u36 Z1844 36) u40 40) u44 44),(R u57 Z3116 57)⟩,⟨⟨(R u1 Z389 1),Z4036,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1126 u94 94),Z2197,Z3335⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4156 u114 114),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R (R Z1312 u28 28) u58 58),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3589⟩,⟨(R u71 Z736 71),Z1585,(R u56 Z2757 56),Z3791⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3955,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u84 Z997 84),(R u101 Z1899 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z446,(R Z4059 u114 114),Z446,Z446⟩,(R u71 Z1165 71),(R (R (R Z2275 u100 100) u106 106) u112 112),Z3424⟩,⟨Z599,Z1381,Z2557,Z3644⟩,⟨(R u48 Z773 48),Z1605,(R (R Z2801 u114 114) u120 120),Z3839⟩⟩,⟨⟨⟨Z290,(R Z3977 u60 60),Z290,Z290⟩,Z1028,(R u101 Z1941 101),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z480,Z4084,Z480,Z480⟩,(R u84 Z1209 84),Z2329,Z3458⟩,⟨(R Z651 u69 69),Z1484,(R Z2641 u123 123),Z3710⟩,⟨(R Z809 u112 112),(R (R Z1658 u92 92) u94 94),(R Z2856 u120 120),Z3883⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2228511 ok2228511)
