import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2479550 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 138551887888456) (lf 155653) (lf 155653)) (lf 56628003282983) (lf 53331750363153) (lf 16577781975)) (node (lf 918828891648401540) (lf 16040583343) (lf 53332555817045) (lf 3211535)) (node (lf 10256777031044749778962) (lf 12953575599) (lf 9445746397716005191888) (lf 3342687)) (node (lf 12819112095) (lf 43985364631560) (lf 15906726115) (lf 13087604776))) (node (node (node (lf 4630585349) (lf 14362001492) (lf 4630585349) (lf 4630585349)) (lf 26391030841380) (lf 6107586579) (lf 140754468831452)) (node (lf 927837191354318982) (lf 106114751766673) (lf 139103053652125) (lf 3293473)) (node (lf 101715631349911) (lf 141300197744825) (lf 15772475619) (lf 1409159)) (node (lf 10625612834976808763408) (lf 876621) (lf 130307900350637) (lf 1695916))) (node (node (node (lf 40133852209157) (lf 139653278580836) (lf 40133852209157) (lf 40133852209157)) (lf 163830319898658) (lf 47834259308566) (lf 1153061708850118878)) (node (lf 14027202705) (lf 32988906012708) (lf 69825364418591) (lf 3178813)) (node (lf 155037179559963) (lf 55531042054213) (lf 1062977070778040516) (lf 11543969816)) (node (lf 106113677861009) (lf 5436448837) (lf 7449927727) (lf 125356405981236))) (node (node (lf 110511187435657) (lf 1062946280693907596) (lf 123159866687640) (lf 3195139)) (node (lf 99516339658901) (lf 105565532881064) (lf 1843297) (lf 3244363)) (node (lf 121506572181645) (lf 1026932878448541828) (lf 9076870068535266164902) (lf 12080873524)) (node (lf 124256223805603) (lf 8707854109071898083468) (lf 7382859824) (lf 1597519)))) (node (node (node (node (lf 1106053) (lf 14362001487) (lf 1106053) (lf 1106053)) (lf 6912598055) (lf 114912724066449) (lf 8389615707)) (node (lf 385055) (lf 3288719401) (lf 68725987057749) (lf 3326223)) (node (lf 118208171532435) (lf 140200686117023) (lf 9445746397715736690848) (lf 3178861)) (node (lf 12819095703) (lf 128107132035269) (lf 15772442795) (lf 11274977320))) (node (node (node (lf 10000343173) (lf 16912449620) (lf 10000343173) (lf 10000343173)) (lf 101716705222823) (lf 14698569875) (lf 140754468831452)) (node (lf 5435957257) (lf 864788446912512144) (lf 1135028616763637916) (lf 3227941)) (node (lf 101715094446217) (lf 1153027620231119024) (lf 59930162520101) (lf 13422878792)) (node (lf 88521357631641) (lf 1486246157188972620) (lf 130307497500845) (lf 15302230116))) (node (node (lf 40134926016521) (lf 129204227498147) (lf 122609976533143) (lf 1148553160883421374)) (node (lf 5570224147) (lf 12349513876) (lf 105785658223678075989245982) (lf 3309885)) (node (lf 14698127515) (lf 46734412128261) (lf 1892455) (lf 109961363914776)) (node (lf 8264866511433774596240) (lf 7315497029) (lf 69826438291503) (lf 13087801408))) (node (node (lf 7379454313395251101828) (lf 3288719399) (lf 6376104027) (lf 3260675)) (node (lf 810733705035423890) (lf 12819194011) (lf 53332555735073) (lf 3178833)) (node (lf 990878240020267148) (lf 1468229558850879559) (lf 128108608430249) (lf 1278031)) (node (lf 29139809902597) (lf 778319) (lf 1007699) (lf 15033983072)))) (node (node (node (node (lf 1204359) (lf 15301640271) (lf 1204359) (lf 1204359)) (lf 127005338427555) (lf 941365585509941392) (lf 68727732019261)) (node (lf 1187975) (lf 3288670225) (lf 12839492374438441861196) (lf 3162395)) (node (lf 1253401) (lf 1581121) (lf 7181475939) (lf 3309935)) (node (lf 1318945) (lf 8560262142083443769540) (lf 8389501035) (lf 126455112319016))) (node (node (node (lf 13221666949) (lf 126458199326806) (lf 13221666949) (lf 13221666949)) (lf 128104984289417) (lf 6174711890) (lf 8523825262)) (node (lf 2951695242168969035784) (lf 3557187603) (lf 69825498701915) (lf 3309863)) (node (lf 6789122479188201341064) (lf 1614019) (lf 59380406698020) (lf 14362402902)) (node (lf 123705863954585) (lf 1925325) (lf 1067481769849749676) (lf 105565196386356))) (node (node (lf 9740205152083120300036) (lf 15771984035) (lf 9076770979996205891734) (lf 141304224555201)) (node (lf 14161191059) (lf 409638) (lf 140202833862871) (lf 3227973)) (node (lf 981871590655615122) (lf 11953940565911115702276) (lf 60480052543526) (lf 117657945423896)) (node (lf 2617548835) (lf 15906513101) (lf 1076488969238724782) (lf 12885590080))) (node (node (lf 95117487743109) (lf 11879702699) (lf 4501428942933745877018) (lf 3350935)) (node (lf 1237015) (lf 12752076954) (lf 53332488618016) (lf 3227987)) (node (lf 2214846487) (lf 8486430125394151096454) (lf 128108407095464) (lf 15033663584)) (node (lf 10773132748219717271556) (lf 1827023) (lf 679987) (lf 17047249022)))) (node (node (node (node (lf 1597603) (lf 16912449615) (lf 1597603) (lf 1597603)) (lf 1384489) (lf 6107603027) (lf 68727664902204)) (node (lf 1302663) (lf 106114751783085) (lf 139103053766813) (lf 3178785)) (node (lf 17593863946248) (lf 4362469408) (lf 13060772241828668530722) (lf 3219847)) (node (lf 35736342700049) (lf 8560262142083443769480) (lf 8389501005) (lf 12886310976))) (node (node (node (lf 1368199) (lf 138553498501216) (lf 1368199) (lf 1368199)) (lf 1044931881915957384) (lf 52232641470487) (lf 141304358887647)) (node (lf 11879456905) (lf 33538661834789) (lf 69825498701855) (lf 3178801)) (node (lf 7969822190145161576584) (lf 1613893) (lf 130307497681093) (lf 16912539772)) (node (lf 123705863938201) (lf 1925315) (lf 7449960551) (lf 13893009460))) (node (node (lf 92919001325701) (lf 130303739125901) (lf 123709622509721) (lf 141304291655872)) (node (lf 86321931657363) (lf 106115288703145) (lf 140202699579551) (lf 3260743)) (node (lf 86322065875085) (lf 125907840311429) (lf 9076870068535266394310) (lf 138548666662936)) (node (lf 3615787041520735256611) (lf 13758931085) (lf 7449976881) (lf 126456722931776))) (node (node (lf 95118293049477) (lf 12819226795) (lf 14967070875) (lf 3326217)) (node (lf 5838675991) (lf 1423205656265465908) (lf 141302345490641) (lf 3244383)) (node (lf 6375596055) (lf 40136939708425) (lf 8255299691) (lf 17046929534)) (node (lf 1368103) (lf 5436448841) (lf 1859795) (lf 117661166649416))))) (node (node (node (node (node (lf 286725) (lf 139651399532616) (lf 286725) (lf 286725)) (lf 6912548903) (lf 5436416017) (lf 139654554501334)) (node (lf 253969) (lf 8781505959783715651750) (lf 68725987057755) (lf 3244303)) (node (lf 87421443301523) (lf 12953575583) (lf 8302034753247350751392) (lf 3228003)) (node (lf 10671579287) (lf 43985364615176) (lf 15906726059) (lf 109962437656616))) (node (node (node (lf 4630814725) (lf 15033172052) (lf 4630814725) (lf 4630814725)) (lf 22542538801160) (lf 12470404365078758055954) (lf 17181941996)) (node (lf 1187857) (lf 106114751733905) (lf 1135030266232520908) (lf 3326241)) (node (lf 119307817394327) (lf 141300197744817) (lf 15504007331) (lf 12080701492)) (node (lf 10625756950164884619280) (lf 745551) (lf 139104127639725) (lf 1409108))) (node (node (node (lf 40134925950981) (lf 138553901154406) (lf 40134925950981) (lf 40134925950981)) (lf 11745468587) (lf 51682885550102) (lf 1153061708850118846)) (node (lf 7674638256168252833928) (lf 4026966052) (lf 105784551419033653416149022) (lf 3195197)) (node (lf 10671595675) (lf 46734143692805) (lf 127558718603460) (lf 98966247473176)) (node (lf 123705863905425) (lf 6241787981) (lf 8523735087) (lf 126455917625396))) (node (node (lf 110512261177481) (lf 129753983303820) (lf 119311374549144) (lf 3219847)) (node (lf 99516071190661) (lf 105565532881048) (lf 53332690051153) (lf 3260747)) (node (lf 720662262378037388) (lf 1630279) (lf 9076870067985174806694) (lf 12886179904)) (node (lf 29139809902627) (lf 1695823) (lf 7382630448) (lf 1695939)))) (node (node (node (node (lf 1204357) (lf 14362992726) (lf 1204357) (lf 1204357)) (lf 10847144907794660253730) (lf 123709085556881) (lf 8523833451)) (node (lf 647199) (lf 4362477615) (lf 68725987057741) (lf 3211543)) (node (lf 711652314142883974) (lf 17114325167) (lf 9445746396616225063072) (lf 3211631)) (node (lf 14966579351) (lf 128107668906181) (lf 1071986469458690218) (lf 117659019165736))) (node (node (node (lf 13221568645) (lf 17046683732) (lf 13221568645) (lf 13221568645)) (lf 101716168335497) (lf 981902380672499858) (lf 2089087)) (node (lf 3288604689) (lf 864788446778294416) (lf 1135030266232406172) (lf 3309861)) (node (lf 119309428007061) (lf 1153027620231119008) (lf 55531981545509) (lf 1105999)) (node (lf 106113677910173) (lf 1695949) (lf 139104127393965) (lf 15436447846))) (node (node (lf 40134926082057) (lf 15772000427) (lf 9076798002144061571270) (lf 141304359002337)) (node (lf 369322658980085779) (lf 1482900) (lf 123710025195735) (lf 3326269)) (node (lf 10671579283) (lf 55531042021381) (lf 56631493189671) (lf 10201194520)) (node (lf 8265006124671624773776) (lf 7315628109) (lf 110621361574202983892762670) (lf 109964048269376))) (node (node (lf 147339658526733) (lf 7449485359) (lf 6241869907) (lf 3285391)) (node (lf 810731505810817156) (lf 12752076954) (lf 53332622934096) (lf 3211601)) (node (lf 990879889489035404) (lf 1468229559387799623) (lf 128108474212521) (lf 1695900)) (node (lf 55528894308389) (lf 909391) (lf 1007667) (lf 15302418532)))) (node (node (node (node (lf 1335431) (lf 15302516836) (lf 1335431) (lf 1335431)) (lf 783718705347707014) (lf 1008921229322190992) (lf 68727731888189)) (node (lf 1302673) (lf 4362477585) (lf 12839492372788973043788) (lf 3195163)) (node (lf 18143619768329) (lf 35738221944865) (lf 6778806307) (lf 3342703)) (node (lf 35736342749209) (lf 7969930299079227113608) (lf 68726792478821) (lf 138549740404776))) (node (node (node (lf 882786900221427845) (lf 138552827412566) (lf 882786900221427845) (lf 882786900221427845)) (lf 128105521160329) (lf 5704925252) (lf 8523825246)) (node (lf 9731940489) (lf 417827) (lf 53332690034719) (lf 3326247)) (node (lf 7969714099905612644488) (lf 1630403) (lf 55531914428452) (lf 15033491552)) (node (lf 123708011454623) (lf 1794255) (lf 1135037413930401964) (lf 13087703092))) (node (node (lf 84122371432581) (lf 1053937981860438178) (lf 9076798002144061472918) (lf 141304291885280)) (node (lf 10403111059) (lf 409622) (lf 123710025162911) (lf 3342661)) (node (lf 88521223397525) (lf 125907840344261) (lf 56631426072614) (lf 123155503644696)) (node (lf 2885984291) (lf 14027432077) (lf 1144045712696787118) (lf 117660629778496))) (node (node (lf 95118293082253) (lf 11879702695) (lf 14967087323) (lf 3178761)) (node (lf 17044108140563) (lf 1392794) (lf 123710025212121) (lf 3178845)) (node (lf 6375612447) (lf 8486466157489704943750) (lf 1925227) (lf 15302099044)) (node (lf 10773348927599102173218) (lf 1958095) (lf 67076786634802) (lf 13422420040)))) (node (node (node (node (lf 873787397950718084) (lf 16913129596) (lf 873787397950718084) (lf 873787397950718084)) (lf 26940786663461) (lf 5704933395) (lf 68727664771132)) (node (lf 1433735) (lf 106114751783081) (lf 139103322218701) (lf 3211553)) (node (lf 2147688456) (lf 35738154827808) (lf 15504023779) (lf 10201653272)) (node (lf 53328528744465) (lf 8560262142083443753096) (lf 68726792429645) (lf 1597612))) (node (node (node (lf 1630343) (lf 139653010145376) (lf 1630343) (lf 1630343)) (lf 1044936279962468488) (lf 52232641372183) (lf 141304358887615)) (node (lf 14026940553) (lf 32988906012708) (lf 69825364451415) (lf 3211569)) (node (lf 7969822190145161560200) (lf 46734412161093) (lf 130307766132933) (lf 17046757502)) (node (lf 106113677893777) (lf 1925339) (lf 8523735147) (lf 12080283700))) (node (node (lf 110511187370117) (lf 130304007577741) (lf 119311441666201) (lf 141304157438144)) (node (lf 99516071190675) (lf 106115288703129) (lf 8265145767599913156766) (lf 3342663)) (node (lf 121506572230805) (lf 1026932878649893058) (lf 9076870068535266394278) (lf 139648178307096)) (node (lf 11476983971) (lf 15906611405) (lf 7449747505) (lf 138551351017536))) (node (node (lf 112710479093893) (lf 16040452267) (lf 14698569883) (lf 3195149)) (node (lf 2080563219) (lf 173731159212093) (lf 123709890961617) (lf 3277151)) (node (lf 423355959239458838) (lf 44535120437257) (lf 7449960491) (lf 11544100904)) (node (lf 25841275035683) (lf 6510223437) (lf 16510632146) (lf 123158724870216))))) (node (node (node (node (node (lf 286739) (lf 688207) (lf 286739) (lf 286739)) (lf 3154436131) (lf 6510223377) (lf 8523849851)) (node (lf 385041) (lf 1450033) (lf 68725718605909) (lf 3260687)) (node (lf 118207768879251) (lf 17114341567) (lf 9445746397716005191840) (lf 3309923)) (node (lf 12819095707) (lf 114912455614661) (lf 16040943843) (lf 11274936360))) (node (node (node (lf 306264566675865605) (lf 15301640276) (lf 306264566675865605) (lf 306264566675865605)) (lf 26391030841352) (lf 14698602707) (lf 17181941980)) (node (lf 2214731785) (lf 864788446912544936) (lf 1008927827197264028) (lf 3178789)) (node (lf 101715094462601) (lf 141300197695665) (lf 15772442787) (lf 12886007872)) (node (lf 10625756967207516225560) (lf 876623) (lf 139104127590605) (lf 14362706006))) (node (node (node (lf 22541666230281) (lf 139653412798566) (lf 22541666230281) (lf 22541666230281)) (lf 129204361732267) (lf 119311441748167) (lf 1153061708849987774)) (node (lf 1204243) (lf 1507509) (lf 105785658228184424664121374) (lf 3244349)) (node (lf 120407194837147) (lf 55530236715013) (lf 129757741859012) (lf 105563317338136)) (node (lf 123708011454617) (lf 7315529805) (lf 69826438324327) (lf 138550545711156))) (node (node (lf 110512261243017) (lf 129754184654988) (lf 123159866572952) (lf 3227907)) (node (lf 99516339626117) (lf 101716906541208) (lf 53332690051105) (lf 3293515)) (node (lf 990879889489084564) (lf 56630687899719) (lf 128108608659657) (lf 1597596)) (node (lf 55528088969251) (lf 663631) (lf 7248412720) (lf 1597524)))) (node (node (node (node (lf 1335429) (lf 15033172047) (lf 1335429) (lf 1335429)) (lf 127004935774371) (lf 123709085524113) (lf 8523833435)) (node (lf 647215) (lf 35737416572945) (lf 68725718556749) (lf 3227927)) (node (lf 963853893275631750) (lf 17114325151) (lf 1859683) (lf 3244399)) (node (lf 14966841503) (lf 128107668971721) (lf 1941613) (lf 123156577386536))) (node (node (node (lf 10000375941) (lf 123159664394326) (lf 10000375941) (lf 10000375941)) (lf 128105521160359) (lf 51132995625029) (lf 69827243663455)) (node (lf 5436088337) (lf 434227) (lf 1826911) (lf 3211559)) (node (lf 119309428072601) (lf 1153027620231053472) (lf 59930162274341) (lf 1695879)) (node (lf 123705863954589) (lf 1679555) (lf 1135037413930598604) (lf 16912842876))) (node (node (lf 9740061028098951421956) (lf 11745452195) (lf 8191327264458147414166) (lf 141304359002305)) (node (lf 10134659219) (lf 12349513876) (lf 140202833862875) (lf 3350935)) (node (lf 14698143899) (lf 11953868503918762827780) (lf 61029808136231) (lf 13892780056)) (node (lf 8265006124671624741008) (lf 14027432133) (lf 140203773485287) (lf 12885549120))) (node (node (lf 147339658502148) (lf 3154468903) (lf 8255152219) (lf 3293443)) (node (lf 810733704834072708) (lf 1556650) (lf 53332622934048) (lf 3244369)) (node (lf 1302559) (lf 127008023060679) (lf 128108541542600) (lf 1278036)) (node (lf 55528088969221) (lf 1712335) (lf 811091) (lf 15436636262)))) (node (node (node (node (lf 1335443) (lf 15435874383) (lf 1335443) (lf 1335443)) (lf 1035923583082487942) (lf 1728595) (lf 68726792364093)) (node (lf 1433745) (lf 11215908654132681310224) (lf 139103322218715) (lf 3277083)) (node (lf 2147688470) (lf 4362567728) (lf 7181492323) (lf 3252619)) (node (lf 53328528793625) (lf 8560226109437932765320) (lf 8389501029) (lf 139649252048936))) (node (node (node (lf 1122439) (lf 125359358771296) (lf 1122439) (lf 1122439)) (lf 828759099802173576) (lf 6174711876) (lf 8523726942)) (node (lf 10805715085) (lf 417811) (lf 69825498701911) (lf 3260715)) (node (lf 7969822190145161576596) (lf 1728707) (lf 486444291670442020) (lf 15301927012)) (node (lf 88521223381137) (lf 1925327) (lf 1135037413527748780) (lf 109963242962996))) (node (node (lf 92918464454789) (lf 97318390292621) (lf 9076798001593970114710) (lf 141304291885248)) (node (lf 14161240211) (lf 3355754518) (lf 140202833862815) (lf 3211591)) (node (lf 88521223397517) (lf 112713432342661) (lf 60480052314150) (lf 125354526933016)) (node (lf 6644097059) (lf 14832738501) (lf 1144045712428351662) (lf 123158187999296))) (node (node (lf 112710479126669) (lf 12819243183) (lf 14832853203) (lf 3211529)) (node (lf 1677910035) (lf 68723839311925) (lf 141302345490653) (lf 3277149)) (node (lf 2080595991) (lf 1646665) (lf 7449976939) (lf 15436316774)) (node (lf 10773348921001831055364) (lf 1712209) (lf 2023651) (lf 13893173320)))) (node (node (node (node (lf 1089541) (lf 17046683727) (lf 1089541) (lf 1089541)) (lf 22542605918217) (lf 6107619411) (lf 68726725247036)) (node (lf 1695903) (lf 106114751766697) (lf 123709890863261) (lf 3244321)) (node (lf 88520954929301) (lf 106115691389105) (lf 15772459235) (lf 1278087)) (node (lf 53330676293657) (lf 647245) (lf 13429788191944845590604) (lf 13423181896))) (node (node (node (lf 1122313) (lf 126459138850916) (lf 1122313) (lf 1122313)) (lf 8560118009301034123400) (lf 51682885648454) (lf 141304358756543)) (node (lf 11879587985) (lf 4026966066) (lf 52232909938719) (lf 3260721)) (node (lf 1269787) (lf 55530505183301) (lf 1062977070778040516) (lf 10470227992)) (node (lf 123705863938193) (lf 1053962173398220994) (lf 7449960495) (lf 117659824472116))) (node (node (lf 110512261111941) (lf 96768634470540) (lf 123709622395033) (lf 3162371)) (node (lf 99516339626131) (lf 101716973658265) (lf 9371954918371161129118) (lf 3162443)) (node (lf 121506572230797) (lf 918844288368394372) (lf 8781695141208057757862) (lf 11275567144)) (node (lf 15235080355) (lf 14832738445) (lf 7315529777) (lf 139650862661696))) (node (node (lf 112711552966797) (lf 12819226791) (lf 999920078253867162) (lf 3244301)) (node (lf 5838659603) (lf 173731159187508) (lf 141302345474265) (lf 3293535)) (node (lf 10805829787) (lf 43985364631620) (lf 4501501009324950700074) (lf 98967321215016)) (node (lf 2751782947) (lf 5436448785) (lf 17114783975) (lf 125357748158536))))) (node (node (node (node (node (lf 141839281831940) (lf 1695828) (lf 141839281831940) (lf 141839281831940)) (lf 6912532515) (lf 101553310987325458780586000) (lf 8389615723)) (node (lf 647185) (lf 35737416622121) (lf 53332555767885) (lf 3293455)) (node (lf 118208171548823) (lf 140200686117039) (lf 9445746397716005126304) (lf 3342691)) (node (lf 14966579355) (lf 119311039013061) (lf 16040943787) (lf 13892911144))) (node (node (node (lf 9463472261) (lf 15435874388) (lf 9463472261) (lf 9463472261)) (lf 26391030824968) (lf 14430134419) (lf 16980476124)) (node (lf 3288473609) (lf 797232803100295312) (lf 1135030266232520860) (lf 3195173)) (node (lf 101715631349909) (lf 869299194036617376) (lf 1876069) (lf 1597575)) (node (lf 10625756967207516225552) (lf 876635) (lf 139104127590573) (lf 15033794656))) (node (node (node (lf 40133852274697) (lf 139654889193596) (lf 40133852274697) (lf 40133852274697)) (lf 11611234467) (lf 119311441649815) (lf 1153061708313116862)) (node (lf 1812127763) (lf 12349513876) (lf 105785658228184424395685918) (lf 3277117)) (node (lf 10537361555) (lf 55531042086981) (lf 129757943210180) (lf 13087473688)) (node (lf 123708011454609) (lf 6241755205) (lf 69826438324271) (lf 139650057355316))) (node (node (lf 7379382255801213173892) (lf 1433647) (lf 1794139) (lf 3252619)) (node (lf 702645114753925252) (lf 105565532782744) (lf 53332689952801) (lf 3342667)) (node (lf 990879889489084556) (lf 1468220762757857351) (lf 128108608659625) (lf 13423050824)) (node (lf 55528894275619) (lf 647239) (lf 1007715) (lf 14362894422)))) (node (node (node (node (lf 1597573) (lf 15034081376) (lf 1597573) (lf 1597573)) (lf 127005338443943) (lf 1008921229322191048) (lf 2072701)) (node (lf 1216014783430770704) (lf 4362477609) (lf 12839366271999406669900) (lf 3277079)) (node (lf 963857191810515078) (lf 1144019871287591070) (lf 6913040483) (lf 3285391)) (node (lf 8191210140627843104918) (lf 128107668906121) (lf 7315742821) (lf 125355600674856))) (node (node (node (lf 13221601413) (lf 125358687682646) (lf 13221601413) (lf 13221601413)) (lf 128105521225897) (lf 50583239802948) (lf 69827176546398)) (node (lf 5436219409) (lf 3557187619) (lf 53332690034775) (lf 3227943)) (node (lf 119309428007049) (lf 1153027619828400288) (lf 59380406698052) (lf 1106004)) (node (lf 106113677910169) (lf 1794253) (lf 1135037413930598572) (lf 17047060606))) (node (node (lf 9740205143287027277828) (lf 15772016811) (lf 9076798002144061571222) (lf 141304358772929)) (node (lf 10403094675) (lf 3422871575) (lf 123710025195679) (lf 3178821)) (node (lf 14698111123) (lf 11953940561512800755716) (lf 60480052543558) (lf 10201235480)) (node (lf 1335331) (lf 14832771277) (lf 140203773452463) (lf 13893107776))) (node (node (lf 86321394720901) (lf 7449468967) (lf 8255168603) (lf 3326211)) (node (lf 810733705035423876) (lf 1556634) (lf 53332622835744) (lf 3260753)) (node (lf 2214846491) (lf 7896134315035445444742) (lf 128108541313192) (lf 14362574934)) (node (lf 55528894275589) (lf 1695943) (lf 811059) (lf 16913031292)))) (node (node (node (node (lf 1597587) (lf 15436734566) (lf 1597587) (lf 1597587)) (lf 1035923583015338118) (lf 5839167571) (lf 68727664902236)) (node (lf 1695889) (lf 97318524526761) (lf 123709890977949) (lf 3326235)) (node (lf 1677901832) (lf 4362567712) (lf 6913024035) (lf 3187075)) (node (lf 53330676293663) (lf 8560262138234951729288) (lf 7315693645) (lf 12081004596))) (node (node (node (lf 1237127) (lf 126458870415456) (lf 1237127) (lf 1237127)) (lf 1044936280432255142) (lf 1761367) (lf 141304358953151)) (node (lf 14026940557) (lf 1482805) (lf 53332690001951) (lf 3309867)) (node (lf 7969822186296669536392) (lf 1859779) (lf 59380406452260) (lf 15436144742)) (node (lf 106113677893785) (lf 1794243) (lf 1957999) (lf 12080242740))) (node (node (lf 110510650499205) (lf 130304007577771) (lf 123709622509769) (lf 1157564759124213952)) (node (lf 945840594210685075) (lf 311318) (lf 140202699612375) (lf 3227975)) (node (lf 121506840682651) (lf 125907571875973) (lf 131407143526567) (lf 126454038577176)) (node (lf 3422904355) (lf 15906480325) (lf 7449976913) (lf 125357211287616))) (node (node (lf 112711552868493) (lf 11745452199) (lf 14832853147) (lf 3227913)) (node (lf 2080579607) (lf 173727132655668) (lf 123710025212065) (lf 3211615)) (node (lf 6375596059) (lf 44535120453701) (lf 7449960547) (lf 16912711804)) (node (lf 10773348927598900822020) (lf 53331750395977) (lf 2023635) (lf 13422461000)))) (node (node (node (node (lf 2483101701) (lf 17047347326) (lf 2483101701) (lf 2483101701)) (lf 26940786647049) (lf 5839151123) (lf 141304224653533)) (node (lf 1695919) (lf 97318390276241) (lf 139103322218653) (lf 3277089)) (node (lf 101715094462613) (lf 106115691389089) (lf 15369789603) (lf 11275395112)) (node (lf 53330676293649) (lf 745549) (lf 139104127639781) (lf 1409103))) (node (node (node (lf 22541666164741) (lf 138553766936676) (lf 22541666164741) (lf 22541666164741)) (lf 1044936280432255112) (lf 51682885648406) (lf 140203773386943)) (node (lf 14027071633) (lf 3557179428) (lf 69825364451359) (lf 3326257)) (node (lf 155033153003538) (lf 42336097181701) (lf 129757943210210) (lf 92369177608216)) (node (lf 123708011454621) (lf 1679437) (lf 8523735143) (lf 123157382692916))) (node (node (lf 92919001391241) (lf 129754184655018) (lf 123159866687688) (lf 3187075)) (node (lf 86321931657349) (lf 106115288604825) (lf 9371950412022486253726) (lf 3195211)) (node (lf 121506840682645) (lf 1026930679425286276) (lf 9076843046387410583718) (lf 1409180)) (node (lf 15235113123) (lf 15906480269) (lf 7382859856) (lf 13423370312))) (node (node (lf 918820095555379332) (lf 16040452263) (lf 1810525) (lf 3162383)) (node (lf 5838725143) (lf 1423205656265465908) (lf 141302345474257) (lf 3318163)) (node (lf 10805829783) (lf 40136872591368) (lf 16040960235) (lf 105564391079976)) (node (lf 3154452519) (lf 6510223433) (lf 17114783959) (lf 126457259802696))))))
set_option maxRecDepth 524288 in
private def p2479550 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28d64f3873b11a928ce06183dd00e612a21b0c33106c128c6182832c945f00dc01a871d123e1c6a516c1eb128128ae0c8832c92130c14125885905e20a641508908944723cc05082990659286e50d8a230efd28a628d853e944f03c416a4a2584960bb2511c37508fe287c43581e303d210d421885e90836185c369c007079219bc1a786cd0da5286e23f8a1b0ad6287c3eb4a1b943611fc50f84350fae0ce42a34a2182ba0bca50fc86b086a10c429685e90c2d28762c689489437163423f8948943316342a34a178a36150a50ac1b7038a129a509c5b70c61233e195832f0312233a508c787141f220440b4a0d8f0222643ae4a0b86620ccc1c84a0987e60fc43234a078546233a502c40d0a11280e02f80c290c70ec44314a01806a04c24ffc5e9085d27f620b844093f70eb41db84a289570ffc2f244a789560ebc25349f98c0a186a4fbc0f1095a113a4fac58704a527ce03989f100360154061825d0816092c1de49f1848e09724f7c24703c127b60a38164923b247415e49eb883a12bc21e49e985a217ac30b49e78c0a18ca4f2c073036a05aa4f1c7170cba001a368c7150da1278613485e093bf03e408b49dd80ca08f24edc3ff0bc5276619c842e93af12244a4439b87260dcc1cd49d581ea045a33bc7150ced274e2fe85230bf527462288453084a13724e7c29d06512286450808e939b268415e49cb85b20b324e4c2f50fb9271e37383a8938b07ac11349c388fe27062c68626937f0ab416a49bd88020e024ddc5f90ac526e608d89b7807a08d24dac0df01b2006a4d9c065072d145e1a185170aa6153c10385b910cd145e28a851710cd26c62448430935f251c4d4487381ee03d443949ad83d621aa4bfc34112fd26ae1ff8382935310d430b89a7867226962c6854493470afc4d0c5f10861267e2568454933b07ac420499b81f20b4a4ccc3650aa5265e15082990141265621d83808d730a5435c808e93271a0404749918a1e153a4c7c08f0dd21c5c33f498d8b5625b24c5c4170861262616c82c4930f0f642a2498587fe13c24c1c6e10751260620b842e92ff143c297497d89ca04524bdc19d022925e629985ed086525de1a088c492eb0d0421a4973867210d24b8c04b023525be0db862907be05aa371c6f50cd70ea433586e292db01f4132496b8096045a4b4c3570a85259e2f1837d0b6e0d8c2b148978496098a0d8c1b1112d25961ff838092c7146c300836d0aca157a4b0c567046d257e30288fa92bb080c110495b8406088a4acc0cf08ee05424abc2db058925562fe82ed05de092c0c385d10c8d254e2ca861892a302f4050494f860a190a4a6c4cb084a112a4a5c02d005e112609984490725252630b89478bd210c236ec34f0dba1c5c367465f8cbe1b741d449458be610b429749438b7e12d431a49418a1e14c249fc2d305a203f4104820710e524f614984050bc90dce1b9856906dd24ee17784790c9124e63028618926f15fc2e9828104f60bb249ac36d11c617e42af49338b7e214a498c331066e1512497c0a7014a0c62496c18708f21372495c417087d24a61bf80a906f9249e15e85f1086524962f58632924706dc0dc87d491bf071446f4921852e08d248fc45d120524762f5861a9237090c48449198b7e177a48bc64d0c4524561b6845485d7091c17549138dbe0ea2488c4d50c89243e2b487d8831f050c0c7485f8616217a486c64b121713442ff864491ff050c0ac88ff014124260a180a0920f122421a4905848e0bca481c1b90265240618782ee91ff0a5c12e48fd875219c633886e691ab0c0446a48fb896a18ca475c2ef05e6060447548f9852e028247bc30b05d923d6326832b11e70c1c18480a091e3122427848ef85ea1d62476c2f50f5923ae13c80a091d3146c29e48e78b4e14fa310c58d08fe1882472c47d07791b6638786d891c70db4300845091c317a430d48df8ca20cba46ec50f0a65236e00d88d986620ccc1cb48d784ba097c1ef807e91ab0c0c05048d384ea060405048d187da0fbc1cc48cf85360282466c30505dd232e182864491930e641cb83cd06c1231e0e28132918b105c21948c38bfe113a349c7190d25230606d82c6917f0a7416c8234917b105421948bb8b4e188a45cc56b047122de16f88b5853a08d2459c2dd05be1ec23f2c7e5003522c63978807014122be32587d48d6b1c3c35a48ad88ba071409c48ab85b60b743bf48a98ad60b7411d48a78bfe1902452c18702a1228e04783a911431a0438c86de913f146c2b3855a8307060c069810a913b1634311489b8406154244cc49d092e0ef244bc1c30141225601e81189127023c028867f0e2e19ca448c14305dd223e2a885ef05a9223636d888b811e19c43444889861a01cc05048878206035a442c1db042d220e0d981c70141220610182d090ff0ce4219487d833a0c5a43dc0e1058d21e6039826490ef0b641944875885217ea439c007011e198438c86808ccf001c333866490e30ab415e486f88aa21b607882d290d70ab415f4869868e219e00383a90cca219638a86e090c70eec254486185be0cba42fc30d01411ae633f87170d712176174826090b706f40d680a090b306fc19648578772006a42ac6810cc7198c33081fd000d214e101855110a317bc168484f81f21102426c2090b821542425c0ff096e212621f85f105a5) (ReplayFast.packedGroup 6 0x57403c8243048e11d400d88870141049623f837514360a9c09282330f3e1e6c3d084fb113215cc4d18431086a17a420c80230c2e165436e423388fe08cc27dc4fb0ed21d744d1843103d2078c2f4841b0832001c30b866f0b22166447e44fb886210d42f483390c2e16342ca839b0ee508ce23f8233053a0a6427d8859006e1c9c01c803b0e3e22644c5886b0e6207ac22b87350496113428e85a112c6162c26885d490b311fc14e84fb056e13fa27dc4fb08ae29ca27fc2a1053206fc05088d502860bc412582551132058c00b800f01d508ce23f82330e4e1cb4229c899049610c412f85e9149508ce0df847f056e08cc172832f064e13f422984fb855a1e1c4c5886b101607ac52d881288a706fc46a8073149a058c1c8c2e904b908ce23f860f072208ca1cdc56b0a8d0e461f683ef086210d42f484170672185c405859508ae204c2b583908467125c0df839b08a6235442c832709fe293c1988333141608cc1c9439b881a0e6a229c1bf092e13ec27e832d11aa0e6e0318a32824b04943af82ad0f421e6c3078a1508fe2264229839b0ef60b4410187ab115a18143d7864f060a233e2fe85cd0c8522b630b85950f522974530439b8f421c843cd845d08fe0a6c15182df00ca028445688cf020e13fc3d288d10735114e3078a1508a618143d7886d8c9e28c2229c47f055a114c3bd86170b2a1ea45328a6088a70b7c032886d115904964aa847f0c1e285422e8125053a29d415082990e3a1d7422980a112221de44c5876f020e134c537844c92ab11fc3078a1508ba049414e895514eb1e1c27a82ad0c9e207c30286170b2a204c52d8a739316202a52dc3ef07e2113407882d503f2080c4b1881692ab049414c82a108a6183c50a811108fe296c0508a731223193c4aa891094b71c9c52d4a73814226d40a187f105e2181412b8a718c2e1654369c9310fd5114e22e860f142a0c8c18e845311aa13d61f883ed0a11114e01b80351159049636984530c1e2854193832d05be193c27f84f50c1e28fc431845d08fe28343bc82ad0c0a185c2ca877313161dbc537844d01e2049416a8399040615943ba4a6f86c60db43ba8a67840616fc2aa4a5b945e22640ad824b05e1234619c898088a7183c50a86d310b213fc19382df09ea193c468444d889a17dc22948d1949a117423f82ad14b60fbc3c3881f0c0a185c2ca881311a2049453383390722159440b8a6d840616fc2a88a6b8bda10c2533c3ef130210bc40584150899234622e891f11a203c42b282d50406205a52dc45d08fe293c198833506660e4c092844d13161f9a527ca2511311b4e22e860f142a0adc3698a4f14b6004401b8009006a03b40994a5b8c1e28fc46a4a4f8222127424b8a4f0e4e1cb451783bd02c2294e132858304b91a9e38c86a694a318041b68452949f0adc30786d308ba285423f830511aa207c30288b90c2e05842c68264947f0eac1d984a891730fc41f68509055a0b4c19080f102691b4e22e8a15081a01840618a3300e601c42398509064222b409d80cd01d90a9e50d837508fe0a9c369879f10d610c421a85e90832008c30b852d0b221b762cc86dd07511b4e3078a3b094e0dd423f8a47149e29440d588b9053a0a6436980a09173291c527837508fe28fc45c86d2947f291c51f4a51948e293c23f860f094e28ec1ba8a51053a0a6453486d38e661c7c4d18431086a008c0f1841b143e1b4c4eb4a51948e293c23f82b7064e0b9451f88b9806a00e445c8a1f0e69293e30784a7056e06ec150807314a2294a523c60f147611fc52188d5060a1cac399871b0e760ab416882d3134610d430286310046074430b85d70b8623c40cd88729487183c25381bb0542293a153c60f1476129c50d847f142a290c39087a7055a291c533828514b629ac3bd82a7131609c450f87a505e21ea422d8a5d02b60b5411280f1007a04ca535c29b14d322440504a5b88fe1e9c1568a470c1e129c50a806105461dec4c58a1f0f4a1ea422d8a5d05aa03c452d813294cf11fc3d382ad148e183c50a832705be1dec50f87a914c6299652e82d094c711fc530c98b0f4929760fc820312c61eaa52dc15b05dd29562b2853c948f291c18282d10f4a1ebc0fc86050c62185c2df85950f56258c3d44a438c1e286c50a8a4314aa296c14c860f147627ec2538a5d006a297a52ec60f1476297423f8a610076262c398845b12e60e4a530c60f147627ec2538a5f814226d60a182f1048e09544da816294b7286c30784a7142a11fc52f8037006a293452d813294bf286c3078a151486295417546858e1e1a1252ec3cf0825295e20282910bc5290e3078a1508fe295452b831d148600dc01a813914b7116c52cc98b0e61295e52a8a43006a295430784a7142a28ec52180370e662934099845b0e620c1439d84b51469295630784a7142a0a84030807314a7030c1e784a308ee058c3078a4d094d29460dd806305ca0c9a527c073149a058c23b8a4510b928fe30784a7149a129c51d8a3f02ae06ac050824305e1293623f8161086217a41328a4b8b1a185a524c1eb0f51291e182895f0f5d0bae4fd84a7147e03640ad80df05d6006a51fca3d147e29161ed84a29487183c51d88d494830ab44404a3f9476129c51e84a307ba058c48d8260947b11dc1774a3b87560ecc2514a39855a0b4251bc07302c5)) (q (ReplayFast.packedGroup 6 0x13fe2b383710895114e2b987a10e421e7c22987af0c0a185c2c685950b321ea428e8689065a0cac3cf84350dce0ce43bd822f0a81114e182890b14c10ee62c182ec854f0c14323412588fe0ee40928109054e114c3b384310bd2185c23f89a3086a0ce41a087730b1a151c19d84310832106c01187690c1e28fc43182ad0b221b9c1d48a0d0dc2159c38a87750cca001c10382d088a70adc22987f50e521f7c27f88ac88a711fc22983f107de1d342188435082a17a420b841b08320ce41a086171016204c2c685470d0203c422a85f5135d1a061a0881306760f8c4b581170f0e0de42b38517102d114e23f82b708a60a7427f871f0e4e1cac44c8573086a0cec373445388fe1a0439384528d0311fc3408431086a17a41a086170fd61634498468191322224340864f12110ee61538109024a0ee43fa87290ece22e414c82a111aa29a245cc7f50fbe22b644c824b144209721dcc2a70212049423f83b90e4e1cb438e88990ae6092c456829d0e3e22e439d88d1860a0bb245cc72b0c0a185c2cc86e6915b11fc38e8035006e183c50a8a4d0266116452c43b98c1e28541dc8a3f11721de43278305065a0a6415088ac917311fc3b486050c2e16442cc88d1053a22e2468c47f0c1e28fc3b486050c2e16442cc8689142a0c9c16f88b98eba1b9e4d1843103d2078c20d841910cd1a2630282ad11aa0b4c31889e70146170c0bc808f0d121b3437383a91143106421843b98c1e2854450829905420ee43278305141222b6182864f1222288a1dcc8a1053a0ab423f83b907e60fc41f7881f0f0e181430b85951026262c4058459089a03c416a81f904060bac40b485590aa023a1dcc2a105320a743078a1508fe1a0405088d5136a0cc41dc801906661fc42e982130c0a185c2ca898b0fd61f9c2a382eb0add22863078a1510da29343078a1508fe228440f86050c2e163445682df0f0e22e4132815d05dd22e6302861707c60ab445c82d305a218c44f3845903fe175c0bc880b130203f421d834307022154024808e915b0c9c19784fd1171228623f868111121fc43028a70911322641258a2104c11a0623f858d0c2e17a4302842f0fe20d0444c85a110810a9e084812508fe1f243e787cb0ec622641258a2104c616342d086170fae179c1a0852e8213049423f860f13f628ec08487990f4e1e7450f87a9054e11943a089b1086a10542f484170672185c3d2858d0a8e1a042ff88890ef6012c4b580f108a20d8c4b248898f3a1c842b3837107fe112c25684ea8d031e9c3a0843506721e7450f87a9136217a430b858d0a8e105c3d284650c1e0adc3d786810ef60b94025896b023603c4329856f03220cac4b2860106060d8c4e846818ace1eac253c5bf0c610a9e30784a70f321e9c23f879d0e421e7c51d86810c562224153830505360a8c534488988fe1e64182862b0c1e28543cf832705be0a9e3bd83ff130a13ac0b9898b054d1a063d3847f0f3a287c3d482ad0f3e1ebc302861711121e94450828507fe26142cc859109d6178c0b984b10b6e16fc2e183a90f560b4436f851b0c0207e438c85630ab61a041b18567011e0e04024877a91431e9c23f87af0c0a185c3078799142a04443ce87210f3e28ec329832d07fe26142cc859111aa13ac0b980a309620684338c3a90ce21a8a444c417130212d411945d58baa023a153c9a3086207a40f1841b0832001c264866f0d9a1c02119c4eb06ee10f2084c1250212183c51d84a708fe08cc1538465148e222401b803b0e661ca41ff898b09d61cc4256844c91130a8414c8a68854f0a74142847f054e00e401d87330e521c7c50f82ad07fe1cd42f185b714b20bac440873685d7146c3008562854f183c50a82a10532129c51d89fb054e297a119c1250212183c51d823308ca0bac01b803b01321ccc4d88415082e1cc4226845108e617fc26e42eb8c1e129c1538a3d09460f6c4b64233821204941758733046617a44d841d983fa0762119c2eb08fe08cc16f8a1f0e6a183c50a84a7149a00dc01a813308be1c7c15686170b1a222451e896d0945222601d8039060a220439d87370c62146c30088878b6e158a42cc96d06ba151a175c60f094e293450a89fb054e0bac51e80730946058c1e781471466014c1ed801b048e0982153c60f1476290c46a42338c1e129c52682ad142a28ec19383030602290c16980a101e22802084c12508fe1f3439287cb0faa08cc3a2897510d626c421a87d7082a17a42f6841708320ce419d83430c2e1f4c2c6854702120a14153877f009625ac0f1811b044a066c36ec1ff10e50a9e3e68567130a16443ec819503360ea442688a08213183c2538a3b13f62934132825f00e6057403c8243048e006c050810901ad08ce3ea847f055a1f3430784a7147627ec088865b07fe261450f84eb032205cc3eb84ad04660a142f285e30b2216642db82a70efe1b7432387dd096212d42df83a90fa61f6416886e10c02146c0fc81fd0e2a259c33287030686001c28c841b0c0a17ca36ec77f0f9a09d416882a903fe028c34cc08f0342175633f87170d310a9e2db8725052e0a7c05089b5061a1f7416884b50b7e07e43e987d90c02227a119c60f094e1c9452682330c1e129c3928a3b08fe16341ed86170946181423b8a3d0fba058c18588888467129c51d89fb12da099412f84a300e6) (ReplayFast.packedGroup 6 0xab4081874d04e204241f1886b1402203c1f883ed0a0e193c40f812904322162506c0f905a928061f787e307e212244d88435082a17a420b83391412202c2c6852d04be0994409824700f2006c0a38165019a11544f9c5f50a892516107828291cb25142f6852b0865216630282ad05a20b4c31889e71336074407a826f0b7e082c2a586ad086a1c6401186618cc2001a370c8e5020609c408482b710b20cb4193864f05ca0ab410c82b7021209c408188590dc2005c00787e10fe203ac094816b02ca01cc0a180a104ce090c12f858d135e16dc2df8283041e1fb24d7c5e10bbe259e05786b891cb040c138810911c9246e02a823491cb216415b86e1002e003c3f480eb091205ac0b2843100e6050c05082430bd2097c2c68a088dc30adc47241258c0a2822081c2710212040c1f683f1024a141c281864f08ba116440f880b12361b82012c34300491b863c38417055a18142f9850d07de0f8c1f982d11102279c31881f903fa205c25d85bb0aba15c429385190e061c54370898b126312341d4491b87e20fb409285030a0e11743fa864f103e181422c880b055a0b7c16882d313ce18c40fc843b0b7e08dc11a88170ace00f440986d386820dfa092c2ad0fc6183c40786d305be1e1c50a8813123626bc0b5816505da01e40a3812492370fbc1f9830505a2220440f81f9102e279c17584b510151b4e1978327060a194a27cc05f1169040e138810913e60cb419382df141a193c081412985a605e44f341038252040c3c086d310d504a609489670fe218144b387f1055a246c12c82f102862804050439b8bbe17942dd8291114504a62c689e5025204ac08f83f509f20e6c3f88863091a1214156893110d60af419987e10fe21e040f181eb0c2611343f385df082e16fc2dd85f30752146437087150e0528562448a1e825301cc4f281290185283613889f3064e0b7c0848a0d02061fa43c086d311a528361cd87e90b1a275a505c4ad0c912826244861694030b4431881f90b6e0a0a4fdc34106f927ce084827110b3216446a48d38912268a05ec0bd11a526e6244861a92ab095c17648ff8bde14c2472c8e512aa26e232ec023000e07d432e87170d4923f629886578bde0afa1cdc95513e509c63b182b704e20b8c084865713f6280447f80bd03221f3c3928a0110d623f4131824310b60aa43ea8489136213c421a85e907fe0ce437387cb07361f5a47ec0bd0e4a1f3c3e4825705e205f40a480a111fa0a5c3eb81eb0efd23fe39287cf0f920adc0b58167028605240a380eb006221ac47f82630486092c05083bd01820f8247fc1490e4a1f3c3e4825711fa1f5c0f5877f053e23fa4fdc7250f9e1f2408482b711ca16344aa825d1372090c42d89d70fa926e648d816b02ce09740a481470b0603ac1de8029132b0f4406148e584be0994123807900361af60a382ee8caf1c943e787c902121af413a86568d7b1d1435e8191055a0b4408d886b03f208744dc877e8d7b1d1415687250f9e1f343e4810913360b44169886b01ee03d435e807d00e6217c3ee86050c62279c25688e50912152a472c6170862163420a825f05d2092c472454b84de0744242848d09861be437b87150e32199435786df000e0ea40f485c5041509c62a587cf0e4a265450089fb124602f40d48489014209c44a4858d04c5280612a82ec93f71c943e4810913e726bc0b549b581e207e416a49958e4a1f3c4ca81b50352028412182ec935f036406f801b1353091c17649958e4a1f3c3e4810912ce1c943e481091261259e081891b12ab0964176491b82ce246c12e493180e6279406c80df13e2006a081c26500e6099412f896d00f2090c123824b0142006c1de814301b2040c21480d68a97152c08482750e4a1f3c3e486578cae028403980bd053e059c3bf814905d221ac0f582630fae23f62d485a10779195e0c0818502ce0954179454b8a961c943e7860f11fa06e40da885f0cad244625686329213103428148fd8a961c943e781090c1e216442f86548a9723f439287cf0a96064448489228a9723f42a5877f0e4a1f3c3e6810910b2217c22987dc91fb122449187d50a961dfc15687250f9e042416882d310b2217c3ee89e7095a141422e87cb11fa0874435485980e61af22a5c1090a962164270891090b324c439287cf0faa21640c88909836a13c442f87dd0c0a18c42eb861690b30ab43ea82d103f224c439287cf0f92042435e807300f2217c3ee860513ce18c425a86170b7e1f4c2c685950fb21f5c2b3896310b11af61c881668a9724c448482ad05a207e410c8111046a00f403287cb143e1f5c1ff898512c213ac1c081730fb2152c426854d0bc602ac14a81a10d7a1c3c34f493182121224484891192461f5439287cf0f922444256818d13ce1f7418584cd014227cc06c89e492231414283845d025627940b5807d0821242608489230faa0ab439287cf05a20b4c0fc8235007a017c03287cb11fa279c42f87dc91fb12b4282850708b20fd44ca87d29173181c2c88616915b11cc322489987b60f74130488987c6207c3c3845388a6218a369c1eb0da5218e30286168dcf165430b46818e7e07ac3aa4541936217a430b84538b321644373415782ae0bba092c24700350426092875f024a1e843cd8799021211fc0df889908a6193c3d786050c2e16543d4851d1351))) (q (q (ReplayFast.packedGroup 6 0xf1c2484acd8c662b2e55f84c2952318042b28a9095931ebc4208ac78b4e189a562c6610dee130a561c28d03320c62560c19302f2045255fc41908d210c255ec419090212c42384abb8cfe264c3678661083610c421983c7069d2ae60b98632956f17540d34ab587d60fa43174a898bca17841fd8a889567170c3184ab1954214dc1a386e4955f0e2c29f4aa98f0e2aa2556c1f9110d2aae2cb89829553003c00c80170e092a9e2df862e954b033c0754aa389de176c31a4aa18b1e14442984a9f883212042184a9d8b76163c2f04a5586a6295254dc59f0c4d1f8600787e094cb1f3c5324a47801e291a54cc3630b6e1562534c7b914d12a5e2bf85d0952b06743b84a938ab2157c13f85d295230db428d89630ab209fc2e9857f0a7d2a3e2408487138d2a361fa8506951710041fb8a7a951316ec3724a878a3617942f1858d0b6e14f42ac8339150b0d8c1be4a838cda2a0636b836894ff080c287855294fb0d044bc4a7b896212e44514a79808a29de0cd811a94eb012c11349bb93761152539c11b022a01144394a71883603d40654a59801e2962537c41b086129a600c8017001e1cba532c019002e003c3b24639889a114431c85f90ab129861fd88a2889f1134227803b084a109c00c833494bf12b452dc3630899296600b80190e05293e2fc844a949b16342f24a4b851e0c62523c019002e1c52521c04b12c91f8600c87e0947707fc51d4a3f8df6130a51dc1fd10e528ce1a1843494470f9c446836a9443150c29f83d706b9287e2fe85cd0ab127d6039825c93670a2c2c888a292df222c38049598b9a14842c5494b8a1618f42814937853a0b7c1934935944a005a498c2e906460982265c14f099611f2496c44d089e18041b84913855e0ac433347f18fca0bba3f7c05501851fae14c82a10fd51fb62ca878e8fd72354050814305e11fa63ae81eb0ee51f9e15682d28abb15742fa85608fcb053c1db47e3900e091c125800f0fc3005c38e47df860a257c40f47c98486091c37e80a08f67278c33386a51306166c0fa479b8f9e092c00787cf048e092c00b8764804f116c013401b8e66006a3c0c7390f351d1e38d87468ecb1c943c0472f8e461d9238ec72f0fc91c6639887188e2f1cdc38b47158e3a1c52387c7350e1d1c1e39d87068e0b1c7c38247038e421c0a37fc7290dfd1c9e018835c86e70fbc1b943bd8e5a0ef2366c72b0d990cce01d83328dcf00e4373436f87de0dba1b8c3ef06e11bf639686fc86d70f9c1b5436987ce0da21b3c3e706cd0ef639383bc803300641de400f801e0ef200bc0170779006e3f4801a8f371fbc00d47478e8e006a3c0c7c900351d963d9801a8e331f9c00d47178fda006a38ac76500351c3e3f5801a8e0f1fc400d47058f02006a381c79b00351bfe3ef801a8dfb1f8c00d46cd8fc2006a1dbc3b700350cce199801a866b0cd400d43ad875a006a198c33100350cde19b801a8cdf1b3433746cb8d9a1b2a35fc6cd0d7d1ace36686b28d471b3435146978d9a1a5a33cc6cd0cf10ea637f83a8811f1bfc04740078dfe001a350c6ff0d411bc637f86fc8cd31c3c33446ef8e1e1bba343c7150d0d108e38a84228d5f1c5435746a98e2a1aa2346c7150d191b5e38a86d68dcb1c6448946618e321982361c7190d8519ee38c867a8cff1c5c33f46918e2e1a4228cc7050a311a1e38185188d071c1c28c44238de2108a1d4c6e50751023e343808e8cff19fc047466d8d06023a003c66d000d19a633480068cdf19bc00345178676145a013c027129523661f989369193236446444f985be13e2454c6011269225e250896e910b159c47448658b46225a1b9c33306e5216603288a88b970fac2e544c987d21322261c3e9098513161f484c4880f0f9420344c787d2131a1aec33106b901a601a806880cf00d4033441187da1042209c3ed0825103e1f6840e821f00dc087410b806e042a373c2771109085601c82148ba30fcc2e842138072084a10bc039042d13761f884dc88570cd4215435b86620d6a1afc33106bd174e1f985d289bf0fc426f44db87e2136a1b7c33306dd0dc61998370821b00dc08646df84f627d236ec15b12b11a261f8892c830700dc0c144fb881a0282229c5bf04e3143c2a84129928e186a081c1030ed6040c2298271056e1da439e82ad10d613ec09482e50eba0c9c0f481e311aa0b4416980a30db904a615681030ef204a4302827108a61cf43b4860f10b2218c21884350dce16342cc8591082e106419c87730d120ea42a3832d0dbe159c32987190eea138437b85bf098618ba42cc219055a04a4435876909122162370c60106da156227fc41701f210fa27dc765056e28c4182864f064e1dc41728489136213ec21a84150bd2105c232876706721b9c504876f07fe1dcc2c685ff09d6151c25684fe88a7040c1388453126119961b689b288a7287c3ae876908a61da415686050c6222042dd866510ca1b8250fc2ad05be0c9c46a82d100be286e0fc823494031a3c342c685011d24c608182710ed21de451883050c9e0c9c3b882df0eba1506244854091130ac415781e90ccd1b8624289308ccb1c0c33282bf03d2078c0f580070a32152e20d85f28207040c13881090dc20fc41f683e30e9a0ab44358a01101e141c327881f0c0a04a450d888913360b4416989e70c6203d42a54a1b8dc2) (ReplayFast.packedGroup 6 0x1c1a2edc5dd0bb5002e0a7801500160eec3f88c3105e5310e2b58357188e310c2a34c278546309a631c5a704c92f0e2c68bc2970b12d42588b8498c315a42ad4c5f8ad614f25c7c567171d31762cf862298b714342f6887f0a8530360f38c0c86df00ec1b74c59896a2efa62bc2a300aa08fa62ac32906560a6c6024c538802067c2784c51828e05a25efcc1317bd313e19e834510cd313625a88fb0bd210f2625c7590e860bd43a24c398ee6039461c4c3d876230f2624c42b0bf5311e02e8357072931162e4863098870f442094c418c0a129a61fc0e50ec930f61dd84a49877165449c4c398e1e03743b94c3788fe189261ac5b70ab930ce1b68396986309e41294c2f8b2a2502616c993097218ca615c595141130a61f983f10c8103be077843e984f018c11f45db94c2176c2be406980d204e2612c135005204e2611c237017208ea523c76b148d308617a8951851e0c520bec17d12a11586300856906da15824dcc489136225242f48b271371307e20a85e9122211f260ec27904fa078260dc5a7122d2c762ff8b1c930f0f7c4c34c19877a005c00c833506661c6426885ff08aa112c22c810a982f10a4067847c982b2fcc16a4c138c0e164c30c4c118be2106c56d82bc981f10cc2f6852e981b14b4583841908652d2e2888b4a981717f460548df85be0a7446f46cf93c61b3c1a64c0b8b9e0c1c3214c09827605fc09b4c0783ce199a602c1bb035602825b6c51b12c62db43704c03814e02a42f24861836e21825b8c473115a2dc43204bdb97b61862600c0a9014a13ba5ffc2030aa92ff61b2843c97f70ab415d48e1891223844d84bf9855a266a4d9c2930b3226ca5fbc6f709892fd60cd811890ab07fc42a4bf3843a045a5f8c18b02152fa607c836517d10626268844b089a109c08581890c8918e61b6863897df10542174bed891213b25f5cb7713252fa616a8be78be211025f2c59303ca219a5f1c0f906ca27f25eec2ad17ba0c525f0c4830c12186a5efc61b0c320f2c241898297bb0b4410d82ba895f12dc25788a297b7179c2974bd98cda244c15e4a2d8b2a28b25ebcbc50a5d195e1a0865697ab07ac1104bd18b222f425e9c28b1366228c5e8c6070c312f3e2e185bb11452226161888905792f3620b89b097970ffc48c4bc98b82178a5e3c365070126462df8990978b179c30b4bc3867214ba5e0c3d50c4d2efe1ff84ee977b1144225818b177703340854bb989ce178a5dbc4a70bce153a5dac5db14c2182c3184bb3863218d447d8197033e170c2dd860d11462a2453083cb09d52eb63058bac9763105c21e4baf85160c62555c58f15552eb630688a297570cf41be4ba992260afa5d3caf513252e96078844c974700f41428234974314842fd4b9f8c1a18ba530c40514c12e7614285e2973703e44cd85f1087d2e662f88b1696e30c1c2e840ef8bd22dc2074c0e9001603ba5cbc1bb05460cba56dcadb05f52e56426887297270f542a34b91851e29d25c7c51b0abd2e360cb83169717105c20d85530cc21b541b34b8184ee2e025c4c1ef057d2e1e35e89a90f012e060ed82528caf07ac32b8b80970b0d9c5c1c6d713052e060f58532911b15442a7820111192dfe2cb858f10cd2236446836696fb05fc08544fb8a0a142c26a84fa96f717ac3184b7984a2078225ec983097a19b25bbc2b3056a19825bac0f905ad2dce101822496e312d43174a99887a2a643174b6f886a2a7c19d88a296db09fc1094b6b86822da629785ed085d2d9e242861a96bb1dd40728b5c96cb03741654b63880a066c4784b618aee17ca5afc485138d2d763ba80dd0e2d2d6e150887896b305c40bc84ec96af039406e871c96ab09bc135822096a714442974b5192d605c44b841f793c607da585c28916152d3e1f583e70a1a146c2a78814969b037407286cc9697260c2898666963f134458f4b49891227e2559cab311452d1e55c8b4581ee04525a1c511153a16ec14482410af90a1e143831496830d2c0f68978967f10642174b3d8a4a162a59dc19906352ce60ca80f702312cde025837e8dc716ec318448f8dc6123a59ac77101ba039400d4b3380960e02598c48d165f166430b4b2d815a1792595c3e507d213aa594c3e507d6177a57bc51315ed2c9e2c6861512e61512592c51b0aca14fa591c79f11452c8640888a2963f115c2824b1d884a17ea48ac60112292c6e2dc854e96332b444334b1785a228ec16941f78d4a07da58ac1990cd92c4e28f8544962300fc0f68226961f01e40194b0d844e07441124b0b8b7a1782558caa115622c262cb86e481e703cc08a4b078b2e163c29689c70cde2c1620d8432931f17842f2826f131e101a581c81b0032003c00b878096030c9413247e1900e1f8257fc28506592bf63cb85ab0b4629a257dc28f0f312be60f588fc95ef07942984af58d860bf2544c5e5151210144c94acf95a22b3a579c221003e0892578c0dd01ca1d1a577c6610cce264c2de898295db12042764aeb896613b2574c64d0ca220ea457c8af0fb92b9e1f283eb0bc52b961e183c108692b8e38885ca95b3067456c4ae1807e046a56fc335066e17ea56ec52d0bc12b6e00386c895b30f941f484ee95af0f2421a4ad5903a19343e64ad387f6121c2754ad188620f1c2194acf8cd61bd424846f3957e19fc34286f30df6130c20b88c50862)) (q (ReplayFast.packedGroup 6 0x97c40f81590b1a16fc16587b9055a0b4c42686350bc2177c0bc896684eb2e5c46a8c54817b0ffc2ef4095812a336405c4095997e004c4828247195e025405c89ef197a333c13a82ed05e6217c47c8523017a1b3c3d840bd997e16540098905048e32bc04a80b913de32f4667827505da0bcc42f88f9014604f429181cf19a2097413181e10fa21f3414280bd07b607e40b589e9044203840f687450a6a2c2c43982d691f3004c051852319521dfc3c7877d0fda097413181e1050a02f41ed81f902d62144670853089e7064418c40b98026091c6578cbb012a004c1238caf135227c405e80b911f2098c0a18cca8173004c4d48caf197e025405c89f1017a1dfc4f88285048e098c1ed816b196633543be40b98432335c65f8013120a091c6578ca9017213cc66f8a2d03d62d7c62087c696bf004c4828247195e32a405c8cbf09e60864147860f039e0bb442f80a3194528b661087c0817324141238caf195232fc516828f017102561238caf012a098a05ccc2119690256657824705e6050c47c8095017232f43bf40b9995e091c009825d0fd6091c00989050032149405c81e103f226a4657825d017a0a14179814311f202542c6813d0ae632a465f81cf0fae1f4466e80a3044207b429a89e985ce03840b5847f13d114d63e682cd01c21d145388949173219bc5688b5e89e709743f587d703d61ec205cc095120a32fc1238caf195232f43d88ccf145902561888013120a00642bf858d195e091c179814311f226a42928573195232fc3078095183a333c3be825d03c2337465582850172030405e81f9014617f429a8ce102d60b3425184f305ce04cc07882d699c31e243c7813d039e038439f8319032629c44a48c0f091a12142f0802315dd14d629a85eb05a114d63c787890a6a185c23f848902d61e34070894b0e7e33844cd878a99c31e3c22b8a7d0f0514d63c48785039e17bc15a85350c2e2cc41a5848510cd30761238c1c99bf20f40f587c2812b02544828019195e091c179814311f226a41238525183b078460e8214812b004c48280191352149465f824719b20254367885e99a332fc66c8cbd13de148c1238caf0d9e3372279c4f309fa1902661c1ed0696329a367c0a30b2a0a3c0e783190bca17840f08cc303f207b4168885105ae08942f582b50a5e05c430b83c106f633443674095997a27bc2918caf048e025466ec25d03c209cc1544095997a0254049830f1351336e3198ab908d2298266ccccf197a27bc4828247195e32a43e08cd78596335616280e105cd33462428aee999f32f465f8905048e32bc6548cd110d607ac3eb82f5199d334e08487d099a332f44f78caf197e1dfc17a8247199f09741428314999b0bd45a44c49802a3122665c3db02cd27de4fb8632998b278c3394cbf920a091c6578ca9198a32fc41f4cc584ea091c1768caf061a23e44688905197e3312664c131198f03c43f34cc5848e1f6c3c9828f062a098c12381cf0b1a330c0f581ed05fa1b1433382b511020b4442181f90a460782661c2210a6207e428681e084eb091c657827504b9330632c862284eb091c00982ed05e6061413a4cbf995a098a65ec013048e32bc65dc7eb04b932be65789a893df08344f748f9802627c414f88f89947328c3be879319661dfa651ccbb0f821ec43e1850f06322204429884d04060ad416b8171194532ee0f5883f18421f5a65cc2f5127128b63ec87b1145a1f5a65bc83d135a1f0a654cca904c532d64ae87c2996332c418c4ca98b4232a2659c2f5062932c60ce831511de1d0a657c2470026241403e80730032235442f852505e6061460e830e995b16ac2d18018995316a400c427584ea32a2655c2470026307412e8ca98fd60c3a653c5950a6d329631183db0c49328e1f589930cc20a3c5794ca1809226f264fc00900261bfa482c149120932762fc85450a7e15ac1ae4c0d9712303415f4c9b85220a2453d4c998c1a12c431785d709d5325e36382f6992b0c041784c93893e1892648c415086108ae28f822b03c1323e12882f2991b0d046074c8b8292059a644c07904c9321e4e38c858d960bda127c301049e0bb2641c24304b932060a482ee98ff0bd41614c7d8bd60aea63dc59b18f3122c30e4c7783d2078c33346798cf21b6a63ac4d108b214122eac5d5034527be29189ee98e70ab410182d498e3052423e4bf58bf214f25dac3e517692f4e0228bf4979f011c4de400b8022002a5bcc52516f116d601c803b0ab916be1f783f30ab90aae2d783b10b690a96152809505552ece25a8bb295cf0a4c5e94ab3956a2aca1cdcb290735176e1f285da931f2b9c4c746f387d21bca5c5c5ed17152bbe1f58aee95170fa45454b7187762dc2530c3eb179d13ee1f28a60895f0fa425744bd87d212f227ac4f509f529ee1f48a7a970b0fa45c246398bfa18e2637c81d11452f263b488a296db0a245e44b678aca2db2578c60916cd29c615a8a7092370a7c48d4abd8c1a2af252ac51b14a9132e21384ca95d3038457848af95d222ba50fc521143d29663d08a5886e700ec1b9437180760dc2636c16b02ca01e40a387068fe3207c00787f095930bd4564884698d7106420d866f16371b6c4e3836716352fae022803f17d531a607881910269319e2fa8a2098cb092c1794c478b46188a618c3ff06f91fc640f8019002e) (ReplayFast.packedGroup 6 0xbbc0698151036e24dc176825303b614d2077c0ef03060bba077ca0f103e01fc40d82a707da0fc4077881713761cb437ec80b0e9a203c25a84ff100d03be1538a0f103e32cc2df888f040e1bf44058c43101e12d40774c4380fe3392396c9e90ed51bf63a6831100fe206c3c383fd07de0ecc04e809707e210dc177844d08aa04f4396842706ea115c0a888070d9e29c437e801d188619bc40986db06ce2642659c74d062201fc40d878707fa0fbc1d9809d012e0fc407c80f510160bbc226845513761cb4213881706ea115c0a885bf0d9e1bf400e8c43102626441388367040e32be33786da96bf06dc49b42a7854e1e1c1da82ed17020b565af8936854f07e43c3874d054e202c07c82d5055a23e2153c78707de0fc41f982a705de060c39684550ad217e4370472d80fe206c1f783b3013a0fb41f88183089a1154213815113d21192153c6e705d901fe403872d103e01fc3e78a0f0e5a207c03f87cf0bfe202c20b82a70c9e26c44074cab853a040a396c07f0f9e1e1c39688f993121ee2396c605100e1dac03f87cf0f0e1cb43d0829d020606440df880f0c6228242eb88f08d5716445594007800e1aac0f8407f80fe23e41da83ab0c1e16b417a87b90f421dac3e4c72d013a025c5b282cb01ca1f24179815904c523e63c3872d013a025c03f82f50f721e843b582cb058a037407287c90dfa0bcc28f815903c208a412e407f8f0e0f8c47c8cab062a0a143d082c500fe0b742c6874d0c321874304831703262b9c246880680ff1cb404e80970756099412f8cb30f922d9403f478787fa1e1a655c2cb11f131e60338234977702941c148f990e21ee23efc59918f11a0e2cc861c87fb23e41fe87cf0d0633b43dc46838f4232ac3ef83b3076a0eac5238bbb05e50ff63d0868307fa33ba341ccab07fa1ee4341872d012e02743e483b3076a0eac0728a468d071f7c179443980f205a21fec2ad11f232ac3ef872d013a025c3d08ce7060a22041688caf0fce207c40580ff0c0a18cc31880fd097610e42dd85f307fa007466743fd83fa23e41f186670cde21544c182910d06166c1fe85e4995723e41da83b30756336c67487df05ea1f3c466881f0c0a1e8452380c50e5a201c0848b3119e218542448cab101e06fc0818167064609541784cf191f20f8c43189a30862164463b8419130533be16587b899d31ee416583b3076a0eac6744cdb87660ed41d58cdb0f720b2c674c0dd148d336e47c89510f9e1f7c466881f13f2181466d859917a203141f1863308d2260c63b82c299cf1f7c1774cdb91f21f7c49c881f119a25443e747df8fbe336a507c3f107e60c1432447df941e23e439683ed07e2339c3dc82ad0f4233a46108caf0f9e202c0db87df101e201c08481030646141a674cce70f7223e467487cf19db0bd44384ce98f42339c3dc8147141e33a44d486fc99d306dc18888f900f2037c0b58109100d339e5078cd181c20b2a5f5c0f912d5283e50787b90e9a0ab46684a0f941e2faa66dc3ab07660ed45234beb87660ed41d58a4705da1cb404e80970d7a0b2c07287c90f412eee396809d012e1f24508c0e50595283e10c809f012e0ba450782a907660ed41d587a1148e0b2c0ac825c941f1d340c18305103e0b1447c809d07da0fc4190831f141e202c4af880f0a0e1b741654a0f91f2181431885c3094e205c66885f107c626ec0fc82d7100e03dc5988beb044a10c408d829119b523e610c809f07e20fcc40d8a110f9e23e43dc8ce7101e259c40f8a0f12ae1d3466885eb094e23ec40b880b1776060c4dd821305da30a619082c49777255c04f809d05de0bcc1908213058e2eec4ddc3ef07e20fcc4dd4a0f94221f3c47c87b91036339c3128a0f0e9a188c2c683f307e2259c40f880f07c633442f589250c6212e425885c315120a443d08c2d11762ddc40981ed11fd283e1d983ab05b630a247cc2ad141e206c67487a1158e11fc2d38a110f9e23e4328880f07e60fc44b3881f055a2c943fa83ff09d612d4657880a99d7080c22948f9903623e4674c9ad102523e647c862299cf28443e78ce590360ecc1da83ed07e20eac4f48a4683b70fbc1f981df03b6158a671c12b0589338610c8cd785ce0b12508ca110f720ed41d983ab0622086416582c505ce03845234a11903608641568cd7101e338440f864b14213386156828f06220ecc04f809d076a0eac315830f19a20c643a681910f42291c4d486bd093e1bf466ec07901be05aa66bc2ad051e0f8c66b881f195e2ecc4054cd7935a204c15683ef07e62904168881703f2146c2fe856299ab31dc4c1421383b6084a668ccaf1336202a667c7c905e5332e2f38550997b11fc3134c2990f61292508cc291421293e52785629977067c4454cb584060b5a659c02d04c932be1f783f107e6220416882d3102e07e407889ba831317fc0c44cab88fe0ecc1da83ed07e20eac504880f148e06fc28342a787e20fcc1534ca3856a03d416a4c5582ce05ac0a380e50df930a62fe8c28937718044dd4c1d8bf211525afc3b3076a0eac0db8a46945b128424c80188a6b205c3d087cf048e0a7429a825f0b4e204a4f4c651037e127c2834967860a241632686468d9f1b3c409851f0bf61054482847f100e10bc19c88f90a89241631388f98b4e1e82367c7a10a6b143c3e783e3048e0a7417988d113e2)))) (q (q (q (ReplayFast.packedGroup 6 0x1c72654c16b006612841ad444786c6111c1c0803d026131d60a380d68cf30df41c1836b0cf2013260cc0310a85113e0078019183106c62688a070b9a134432588c3089a109401d81b118ea126c007844e98b312840074c5581be014c0da8132989f192c45d4c4389ae192261ac35d00fa0f540b54c3387aa128a60ec1c1035e0282587c0590c73037c58740d38ace116c1b6806512c618e41cb820d020a034a60cc0170e8d30461458314980b06d40504bf1801e005c00c870e92b3092c4ac4bd9947a31c23dcc00f0f71207e3ae881f0ef52e563d385a3120123e63b987a90932201c2d188f88ce319c40d14b7f8b2a1dca58dc06116352cee03080a0963706d409d4a5f851e276a524c1f906c630d251ac0d90ec90fc61f887ae91df23bc3a24a2d8b56027e250809e941f135c322493588ae24d2503c64b0c810dce2b183730ab527a62e685210ac527663e882f5105127460788a5e9393167c2a241cd82ca05a40bf80b5039926ee24c8624935f109c2fd49978c9e242a49ac36d03112416007801700321c62480c017001e006400d48f9802e003c38748f58b3e126452c48f391761eaa475c0170032003c38b48df85ea0af246ac0190dfd229e01b803b08a1220e411849f0ed9217e41d849f0ef1216e31285a309321f8240fc4990b462aa240dc82911761e8a40bca490ef5204e5f8844a901f13c423484c890170a3c18d406780ce28b213ac06704e9025603380948173019c05c480780ce33623fac067140d1fae0338cac8f9f019c65447c980ce32fa0bec06702f91ee60338c188f43019c602400f80ce003a00bc067002d1e1e03389348ed7019c4cb444f80ce113a3a6c0670fd5006603380188e5b019c42f46fd80ce23ca36ec06714691b3e03389d08363019c0d8460380ce220a2d7c06711d514d603388f48923019c46a40a180ce0282237c06710b50ff642182f50fb10fce02e835518650fc624c85a30fe10fbe121830e87db01f412e43e391da1e621dac5a906b2151a1d9c77705ea1d8a1d5c9c9108d03060338a3d002e003c1de8ade817702ec060823c871f09ec2e942d5892e0a9e2128c70839300bc4c3835c81a70d5c198409f8cb218a204ec7a3158e209203fc82f0b4e1e92033c06701a61ee40e4807f10361e1c1d9809f013a189c312858d058a0b743d08ac70596204c153830f05da0bbc4d48259019e05440a98c54854f1d343e7807f10360ff41f783e307e2192c407819d127a046c08a80f101f203dc405844d08ca201c18c8375181e0a2c118c0211125072603380d30f72201c23f807f1036027c04e83f107e61e840e482cb0c3e1b744c582ef1016229c18741c980fe206c1d586230766027c04e87c90596129436e864b1201043e15e82c30be210cc0118bd905262cea069c87100ce1e84069880b00fe201c40d83ef07e21dac0e48813158e169c087847f0bfe0ab416980f108aa17e420a89d90a89072640383e3039210cc2f885ed0832106c15f8b890a5e079c5bf41c9900e034c40580670f9e0d041a587f510d60ae429581e70a5a072440b83ef07c60fc416980f1089a116c22b874d101e24f45ca41c98f0e0fcc2b0815783f228e2069c0d3100d043e03f881b158e22ec24f865881df0a4c18c40d3882e01fc03387cf10361e1c1f783e307da10c4568843308fe0ce43d08ac710260d041a587f5055a21ac169899b0a56079c29680ff01fa1d342f9866900ca11b437a8395092215a449e893f102d025e0cf82930635019e03f881b07e20fcc0338967103d019e06980ef1016043c3dc87e7147203c40fc89bb102e16fc2538209040e18d42f3846f0c1605e40ab81c901e226ec40b85bf07e20fbc2268787075608d411b838f0ada019c22c8059101e0d7427d89190b1a15144f98c1c80cf1fd401e83e3012e1d3403380f5003a2e543378403138e177c1e48382839301fc40d831107fa0f8c19086230b1a26ba0abc07f10360a14191889d0bc1043e4c4878681df01fc40d83f107da1cb403f881b0f0e203c47d84b51286179c2f4860b0c1a18d440b843f0b8603fc07e84fb01f213ac3a6847f12ae1ee451c81f90b5e159c2b488130fea27041f185310a5e079c62740d380fe206c069810f103e03bc0ab86510dfa1e1c47c80ef01a6043c40f8601102e10dc03f881b02ae1944407831107c60ab40e486270b1a24641fd83ff100e0af454f87a1158e204c2878b1b03b71b2c17d41c981a601fc23f810f103e180440b85bf0622201c21a89a30862008c2f68551040e30420abc10f103e01fc40d86230c4a16340ed8601102e16fc2f08285065a027404b8c4302ae07220edcc43101e043c40f880b096a01fc40d878707de0fcc312847f09da0644195832d045e08a42ae8602821f01fc40d83f107e62412077c0d30f0e0b7c188807f10360ff41d9809f013a0ed41f683f105da0bbc16a8b8104a600540a889e9036e14d419385af0ad21804118810f08be04e2069c2a7141e207c07780d305de0bb403f881b0f0e027c1da86cf101632cc2d7856903b61fd4129893711be064462c880e996701fc40d83110f0e0ff41d9809f013a0ed416a8253002a14d40a842d585aa1e1a367c07f10360c443c383fd07de0ecc04f809d076a0fc422a89bb084e205c0a886cf036e24dc12940d38f0e01fc40d831107fa0ecc04f809d076a) (ReplayFast.packedGroup 6 0x293e134826b0b932dec1684137861e044409b875d0eda293c3bb86050912257c4f386310ede172425684b109721dd41198d5e949f04dc3b68a4f0ede23e625a88f8949f0c3c09b875d0eda044421b85c90eea293c3b98aad095a08cc67d8766955b18cc2f48cf30861293e09b8cee91f318d41f58633124a18d42f4860b0c1a0b44678826f08fe13ac276842f078232ec4e341ed83da351a3ffcaf3009d04de668813684670db452880f1149d04de09b87ff0f0a1e243c5877d096a34f45c186330c1628e4119863504de2a3c65d8bbe8fff04dc170830f1aae1ffc68b8d25096a24ac6348a4a8fff04dc69587ff0f7a1edc5d9488784de0b423ffc9ad105e20445d94137826e341409b82e1061e1ffc47c8111086e17241878887196e18041b68a4f01e2294436784ad0352279c09a8d130f89221e68688870f8a35143e04887999a26b441f47ff822210dc2e482e1155a221c3ff85271a421f0c4038b66955b1eec6108828910f221c3ffc7e701e2349469b8134826f0b8418787ff0f121df43f38c7501e2353c6ad87830ef6025438280df026d1ffe6958437061e04442e487ff196e18041b68a4f01e2294447184ad0bf2249431a8aad05a1293e30082d705a607e42f589250c6212b42db8a4e826f016c09b47ff9a561ffc47c443981be10e247ccd310f751ffe6958111086e1ffc47c8d0d8fe61ed468687fc9a6b016c69a4d378322292a63ac0d918e90c3e69b830f0ee1358e2b28d618a36239a69bc30f1a6e1d8a65dc197197534de1878d370eda1ddc302848912be279c318876f096212e422d8d5f8ece314c2234ce399c60b2a69bc30f1a6e0c3c3b7845b0ebe1d9c3b68cd919f61dca69bc43708be0dd44a1876c861f0c3c3ea878d1a6e357c41c8c2110f61efa6afc30f0f1a34dc43d87bf0f4e33646aec9ad10690c3e69b830f0efe1e246ae8793199a21ec3be48dd91ba144a6aec30f1aba1e241ba845b0f1634f45c14d5d8f121e0c6a78d5b99f61e3a6acc47f12e9353e67884a1093233045544d0989da34242754a3581be28d20bec0950e4a31d43b2807904c609940b58169048605f2187cd3710f60c3a63ac10518e935162448974861f044418787cd0f621f445208d4506ea116c6a787d29a8b28e40ff81f914821f643f387d10f9a117c3e586570fae20c43ed8605091228244f3863116b215d42db8a8b05d613c41b18ca10d3120c63e887cb0cae1f5c66c8798861f20c4187845b1a8a355e4028bb31041351622d8d44995f32bc1b44d4586ea15240888b830f7a202468b87a519b23434417430f861e1eec5ee89d91a5634c64d688249a1b07ac1478d44861f20c422f8d371a1a0c3c443c7b50f8a181424489e70c62314c25884b9088f18145988a60861f33346988a3903f2195c692883f0a36111a0c0c181061d111e3008a4b07fe297c0c88447110d343668687b51a5626b43fe4d0d906234ac47c4cfb99e625d247cc6590c463294312858d11f211fc5b548319a1a0dd422d8831128633ea69cc3c1085d250e4a18b82906334e44184d0d8222117c21b8d0d0b92209a686c45f086e04443ff8d570b9234343e147ff8b921f0c3ff86571079355e08885c9102a1f0c3ff87ab0fce28e456381ff03fa11fc000cc5316b2264c3368d430d1a00040804d55868e26046a9c3cb0a6d33e60a48cf89aa302b42ea4d4f989a0da46a786d49a4702ac6914d4f896a23ec305860d15a61b926a6ca8b06f9144e1a0853712ea14cc1e584810bce14442898851130618c413786af0415352e2db81f90ab92e0e62688fb07ce0da4305860d17061b5424386e4995301e46544d4996ee0b426a3c34b0a65351618c8221044e065c0cf81ff0cda19dc5a0804e986701e40b58163006611dc6194d4394de19826a0c9750f3934fe3d483410f3934f625a87890c6617ac1688c4d1a77153431a4d39822234e422d85c90f1534e62e487829a6f0b8409582ca8b93080c4408cb510a60ad449283eb0b9212e4080868b0d1e2ddc342828d15e531d62138c749a6b0d5c31c4aa78aa2179c5534d2b8cb234aa699cccd0f0134c64008ccd0fed34be06f87649a5b00d409b4d2b917623d63128ca511ea188a694c5211a15349e23d842a9a4b349406f80d91a4e1eec39780951a41349e6898cad012a1e8a689c0d9199a344c3e487ac9a1b34344134233882e08cc4c04d259a2a1db268bcd17104134060a18d009a4702bc2774d218f8a339c5a44d1f8db60d9a576c4b115d9347634484dd08e6059268dc0df1a39346668c8d1a9a3b036400d4d1b8352028268cc05f036a04c268bc7bd199a20ca68ac761199a1dda602c1a91809344e65f80df199a1cba67ac3b319e9344627283169a1f12644804d0d90860ff45a44d0b8496162a684c0ad0d31341e18a8317051a1752682cce50f262d243c44d03975a17ca680c1a902c5316624c8c5899ff02942ea4cfd86ca1d9a59dc03516752ece1478bb2946f00440a38a37014133ee4a1882699f312640b24cf781be1cba626c4b517612a0e1f38a82970712d447d8c4d130213ac305860d06d20f045c14cf58eda2d243bb4cf388fe33c632c862499df33643af4ce980f21c72673c8ed0f2d33963be82f50f25336e250807b02d5336632c88ba9983167c6604ccf832e13b265fc0d901be1e02659c0d901be1c62656c0d901be)) (q (ReplayFast.packedGroup 6 0x10c44c584350bd210640118a390fce03dc31981d115890dee3378700840b000447c82050e7a1da43af819d023625ec1bd847f158e1dcc1568a3910d60c644978b8913430744134887286f71db44bd80f1033a046c3b48cc1134610c427884ed131610d400f84150bd202a41bd84ad0ede1d9c4498915188a1dd2102ccf30409250e00f81d110e508160008cc1013e28e43f38123128606743a78a6f196e34ac102494399822802102c2ad16561d545c4820491f333cc6608b2b1472048c0ff866d11f233644d688dd1049248663b886a91f31e8c46eca6f18ee268a359c3c71aa5027e30684b10c650006000883b013e20ac35987c719a21de2359c84709120eac4e64355974a1c1a09bc04910a9027e000809f0ef104be03283550065027e30787af0f920604383807910ca10e451687f08003000404f87d5026e20e440681110ee204bc48787be825f0bd43f3812f147119e62df8bb6813f000404f8771000204dc3d380650302025468d801b00f2219401983551202052424c8168813f000409b87710f4e060404a8d1b00360164556807900660d6c1eb809e8bab14744e4412f862a0c5c13480ab02e21752000c137000204bc3e888290eda33ec17a8513921e1eea0bec0e116363024050412f800204dc0be812f0a2632dc3b7890f1a2d144e359851311f20b744d0451399ea33343f387390a2603c402c80df00f2315433c8c328d671acc490412f825e05f63b1817d116621ec3d8417d8fb618143b18633096a1f4c63a817c825f2374097845f06ea250c686890f0edd04be490812f13430b1447cc1110f8a122447c412f85ba04ac096812f0ec230cc63a80950e5d24863af8d2110f60b7469048dd856e345435989210a26002402c80df00f2344c46e4921856e117c1ba89431a2d237615b8d150d6630cc28946b3999a1eb2289cc75012a34ca21cc149093210e2000c137161e04dc00085130fa2183c3dd87e701e21db43d181810f921c74656800900b201e462a81330cf306440d4831901420a146414513826e268464f89a10f9a04dc10c811114721f9c49084b5189a23ec07f863511ba19e42a6860b04de1f2c3ec8d090ace2a3c3eb86b30a2634660e8820a92431f9c51c81111a0a1e6415687cd0c1e33643eb8b891242106c5378b0510d60af429585f30c160bec3658a8e9a0b0ab4667c1d1057d26860888cf311f326840918cc111f1280618c8a0109e123e616888f905a5330625c8cce976b0c64278826b176928061348bb4840b24840808205140132de52484b51a0a212c0cf8cb68247067c18c80af09e1000609b800102462c3c3dd4c9f916626f616287b08247000409b812308be0dd44a18b0f0f79048e09b8b0f00021d8422d8001193e04dc66c8cb300b2037c6548123137932ce30787c903021cba64fc001026e2e0e3cb8b0f85ba0b12487c2dd10f523e652484310bd231a4318868f04de1a12000c60f026e000447c87e7147203c40fc876d0f920604656871d00b201e4556803310ca26f422d890f06aa34143f0819119f126f602c8079006600244de8ca891f3000409b88f9161e117c3e988dd18992c3e3e682ad022210dc22d87cb057e33643eb834103ce07bc58287e7124319bc33486610d1e0404044808316b230b43058a8e91f304dc490845f06ea0ab40008111147229240fc88f910d6327c587890f8c1e1dbc48787c919652c3e6828b831096067c49f490f80ca183c3b787c903021c6403c803310ca0e2c1aa823b120a04b467c48f991f2243a4dec12d1a320d6c14b898c9243116c21b80010c1e04dc08887e7147203c40fc890f10d6327c4de876712421f240c080df0dfd26f651c87e7022226f4062841b08660ce41a087730f922c3c3874c9f8c1e00740f787730f92060438749bd937a29261f583e90c69248630787670f92060464f86ff00b232a409689211a3126f64de84b9032e2efa4dec1010d161a3c34686610db20814103836b0cda24bc4de490f94721f9c2d3886b03a2189c23f8a6f16b210d408080231a861a2a000c0010f45237625a8a390c6a19e42a6890e8cf312d451c8635149215343ec4001826e044451c867908b61e7451c86790f3e1f9c10c8cc10f5234fc46e81e703de0002660c75f19e212642508cc114b119e622f87a506ea12d46268d3b1705000621b879f0f32086400086590c4a0ffc23f8c530cf10006104897f13860002692cd110141344e091812d1a32344614b8c82826f04dc3ea878d1a2220e46108d129a2304dc6888d138f7e0b2c07087709a2304dc3c68d5d026e33643d349f793ee1f9a0a8c2ed02a20bca54dca5915361ea2686c7c512be1ef2682c4b50c6617ac305860d05a2212c31a84ef04de13ea67dc60513f234443194aa78b7e2a9a677ca61175a18c265bc6350c66170c5698bac98d3105c20d810082a306140a84bb38b7e18d2524ca39189a292431a418181b2051c35e82f30496090c0c0816302ca01f424c8016974b051c6328016955b2b1c24c84a100f220c6432800e861f080c2aa888f04670d8c5d24137826e1dfc187823284e3080c13842338ec61f440888aad096a1f4c63a8233106205f63ed8605141216345a4810907c605f404a8d2e846708cc418ccd10f6108ce25a87d3095a29043ec823310612ab63e689e7124a1f6c16882d303fe33c423f8b591a11) (ReplayFast.packedGroup 6 0x207a332c45b0cc90fce2b483f2993b0ebc64e4a058386281250bc567142d310e24c8ac6968b038467949e98bfe310a43dc5fd13d109de16d887a842709dc1094b1b893e0c640c88b1a83f70a3c18c8a4911a613840f58bd5138a24bc15f85eb0bde0ac455c81ed03f52bd624f862695372a6c67887a893f31dcc488cac70ebd201e2f085e3078a101a119c9f90466206440348ed96ee0b4a403c0ef11a613843e4caf503262d12119c9f9100e234c188875904661f1443888ed076606e43e48cbf1aea20cc69c878100b201e4019816b067224426baccbf0372116463a878100b21f9c07881328467201c4fc875911a635d42df86790c6218d42f584ad05a610ec41984590465130e25386350cf217ac30682d30876130a6bac8430f5a0b744f782cd01c6036c3c049f993f235c617a8a8c9a8b0a5c0504a298ace28a24fcc9f90c0a2ad44f38b310c6216ec2e180ef15822afc45140ef833203ba4fcc8071a8a27e2546c605151a18c26a2c8d30c0a129c31885b7161e1d843cb87c3037202546798d3b08fe125c24e861714d216346944a8d9a8a18624fcc73d0e8634cc3a0480791a6138440389f90f2620641478319151a064c0cc8af5959e18c431985c30de52a363c9881911a613845468acf8c16183456741fb99fe068c0fd86670d392b3e2f48ace951b234c14783191032138425386311572210c2e18cff138a2a3441f49f9900e30843c282f50c0a27e45988485062a0c5c55c8ae6900f201c3c98819051e35c418a8af50b86178431885e3078a2a8a57ac79310320a3c18c831515ea23e26b8c8070f8a1d646688776951b146c14783191032234c27086311572170c6a88cff0bca16342a28b2506720e0c400491188fe2602143c2870c65201e48888070c0a292c31886330332064c55f8446900f201c488cd430ef9201e3028d710c560c4432a88d3051e244429386310c660c5418c85b7095a0644546858d1aea1d0c3e187970ec2146c4038cf31a76125c24e8d0b14d135d605c851b164d244614786050c560c4432a88d31aea1f043a187610b2a06e44888a8c9aeb1814147862b062219544698633063212b40c88a8d0b2a30e2546c8630bca11fc5464d738e1216726b8cc411ae134ae2468d2a9ae324cc3c94d6f90ea1cba6b6c49718e135ae2d485a114d135a629f8a210b52168400742338cf208cc16948f9832623e2378c6f10415359e2d8858305e6054406782ca9acb169452c48d5802e003c46a4d5f893616ac3144d5d8b4612545234d5b8c461894652859f092a29626abc0530185354e0a381669a9f314403e8ba481731dd405c87aa9a8f0ba40b14b1583262c525d3cba70eed35162ec83149a87344c1654c398ee61ea404a8c39059534f623781669a7702540b5816500f2051c3974d39828e2d740b24d1780960892683c16519ef01cc2d74b5d892e12745d240b981722d741654287850e0c5c0b98d0699e7036467b4bfd8c0a18c2502c45d14092bb62fd815108f60bca574c87b0ee52b1620b8bfc91f306644c948d3862218ac3f582051a2a1efa434c7c9166907360a381cd18a2035c03e842917491fae3158311040a00043f588d30e851fae3158311040a345c3f58869033a0c5c5248cf311f1234e52488d291f323e456284f091a7067457688d28fd70c4431580011a2e0b2c39e8ae90f921d02124c0230869019e0b0849900ce1fac12482629a2f0c443158001040a34e468b8742805f00bc1ae4d398912181469c819d11f134e63158311000234de3a0873d1a670254698cae9059534be28f8702974f0374072878090d3067440c8ba7090e120443445938b26185a695c59b0c2d34860ce8a4a9a2f0674302848911f3027c66088f88de31bc43584cf1894233c2567cacf128d34563d38771012a2cd41654d138eba1dec04a80dd01ca1c1267dcb77162d2e9e0ce84f11982048c18c8a49062e2b14318826b174d2b162f48d391547182c30682fd0d96271a469cc4510d30c641498aa2854f12641534205840a00043a287d50fa221a446987db09122b12469c7d511a61f6a434c20519f61f4432c8c3710d134262d58a6499f708143e889a308fe0b0c15f85f119f610ca678c5a50c4d21a63ea8a9f086a29bc3b18cf110d23422686c6c505f521a601183390f9a15cc2ea87d703ce21a2684c4a109322992562ca9f0f9a10c44c584150bd21f4c3198631094e12b425c85c30b761f6427d84f103362dbc56287cb022e03c448a4cfb8c1e1e6417d8ac70d8a1f5c67ac34b122533661fd8aee999b00f411c4cb7812a1ccc4808ba510ca01e442b4c8b8b46092c12f4ac5803e10c421a85e9083218c42e18a61158a0cec4494c558932322a626c3470869311624383fb09e12a8e5d7831919de12e45514c33953e219a5dbc51d0a7d2ed62508ba38b56189a58dc6270b56168c227814902ce096417949a18c1e1f245638aad094212645d28746840b08144d0882313b233ec41449a1840a00044d08b1b101a20e415e8605123a17c4242848d058610cc65c80231226260c2ba8630963721f466687589343081415b800111de0bd441c8819033a25ec08d886b0572007c1688cb1125e2682562c01f03d6011402581e3157528b6330867500a1280615882bc91f32ed43184205840a208c67988f89393046c5d1831891f300043a98a6f1346))) (q (q (ReplayFast.packedGroup 6 0x25be051805090bb051c5ae8c508e331cc404a8a110e32037469c86bd061611ba399c73310ba1bce07c892b05ae0c5c18a8269032606640ce86f290bb1ccc3e48317062a2bc40c98199033a03e458d84ff05ae0f9c262826912dd1cce399858d10ba2c8e3bb87ad012a360242ec317062a2bc430e86190326066424685eb0c0e0b441348b2911451ee62ff846f09a2190416a857f18920f441ed85068e67361c42e87330e721ddc3968315050a3652399c7b90e6625b654a83168e6721f4399872d062a0a146c947b99b2218f41868317062a2bc40c98199050a30443418bd11af62c8c16a896d04be092c3dc485d862e0c540c9885d0eee1da46a3485d862a0a1442e87390e5a365643c87ac90bb0c541428317033a2174399872d1b2721e43d3485d862a0a1418b8191061a364c398872d0f4a025450880730e3221745ae81669b272bc418a8285062e06640c985ff09a2190416a868318222f44591896d04be161c3dc4d879b0e1ddc6c8c7691a970c5c18a828b1a95361e35e8c8105da36446c389a91422092c36687190bfe31241df8317062a2bc40c98ae69b230c5c18a81930f5a1e7c6a343f1994a0fc4311465989c219626c7c3e707d22ec26c6c40509e1362e2f184ef141716dc505425383be094c04d8d670595362665286230afe31226c1c58704f61742624c3bd1b0507760ee8c489b0f28445c34d858c96324a6c1c01709851ade3bb849d1071176e26b82a68483023c35b86850df619b433b811b153e176c2648241177e000c02845db8d0a1bec54f811b099213bc5df8893004210cc2f485ed0bb536065d382ca9aff0fa46bc4d7d95e2219a6bdc809114535e61f38d779762202256ccad91019229623c88a49adf03944c587189acf039456f4d4b95e206640c98d4a9aab320435e864305da10ac36f81df0bf535462c38b8088e3182424284709a972f4434188a29a8f2bc45738683891a1a0a69ec7611a7734ec3cb4d37956a181440c4d338c0a2ad25f2cd3f086514ce59f8b4b0a662f942974d298292341a67bc07904c5314600880dd18a233dc69c4d079a0e05a213cc149012a1c8c2fc85f71ade3204179807904f234f2693c6310c6609bc3794c4b801e005c073402f87b200ba1acc359148d234e04a87168a270c4469b8c4a850f234c3e4874f0eda06e469387c9050e1e243b6874f062234a44ec85129a531f245468828850f234c3e4874f0eda06e41438d27893e1e8c04a8cad02d634e467442878f92234c3a7876d100a138418888290c0a0a1c4ec8cd10f752cfe2428b3e9a170044004874691a718ac188800111a61d3a682c2d105a6082410388729a07153416b4b9b896a2e6a67fc7ab012a2e9438b40c7818e0452670c58305e533762d18d66998b060c23e4cb380fa34f2654c0731a8e27d25f3c5150a9d2c6e07c8b1a96f702545ab82ca96372f9c4cd4b0985162c5257ac0f90ce2352c16b49a1809a079c6624137808604da48fc51f0e29243e0a181668f9306040778a4911a61384119860f0f9108c60cc82308fd3115c528468188fe262a338cb7b1335035606a8d268987003c00c8ade83f71af438b41d58596306451041a38b2a32320c0c2330ce2234c24f89a1037218ac0fd84e1062229240d1829305161a0415687e7147203c40fc87e90986060404a8ac7123e1c3c0ea817901fe18cc31a87190bce16dc2df85d90a5e1c5c1a085610dfd130e0fc87e7098605e407f86330c6a1e942f385b70b7e17643d586010ac2227c69f852f0f51130e524808f11161ac438084c31a0a082a3f4c77b0302025466e87048d0306e4659890f0fd1068e46984e10ce2292418c8d750d0202142e181a30c6217842f186a30c1618341e289c68d03234c2708233093e2704340491f8372016406f891f19511fa6668877c8ce3234c11981fb0eba2684587876114721f9c156875f09c219c4142829305161fa44fc849b092a322c52347e983f21d743b481d502f203fc31986350ede179c2db85bf0bb21dd4297856106821d9a338c8d3046607ec3ae875f0ed2138418c8d750ce21dd46b08773153a1fa427086710eea35d43408d510b1a178c2db8627093612546948a4693431cf40fd873f11a608cc270874113421d546998743055a1f9c51c81f915ea0a4c1458b0902f203fc31986350ea2179c2db85bf0bb21d5c297856106821d22584c74b03ab023c44586850d621c0434784c318d2082c00281d103aa04046aa8d0295eb234c119873d16361d023f4c0850b86068c31885e10d36183458446819aea35442f241fb851e086446984e1046618ac188893302ee292418c81911aea354467f85e30bca089c2db858d19c21a0465981fb15ea1fa424f8181012a2b1c66e870e8fd32bd43ba89f90fd2126c24a851b1a16291a57acaf50ebd32ce3b08797093e32cc06f8d3a8d031d0c39e874113421a02670cce10c4e0b2c24f849b092a036c0718a4702a2094438a4d7582e22ae42f582d286930d2421a41778b8607fc2e4417582ee05d449282d288e3106423844c38b7e130a6b0c5671ac119c652485bf094e178c2f086350c1618341e280ad02e619c2635c41718d506c630081b08ccb15a43324d5b879e0f443144cef949233ba567c605159d2a8e3028aa2836311640d84d5187ca3542679c8bb1ab531b604a8c6c95d30b74574481f87b6) (ReplayFast.packedGroup 6 0xacc59884310866121430a802110ce23b457788f904da15f2012c10f062606640c987610432138407880f501f2044c3b784d104a6009413c85e1003a17043b987750fd208b2012c10f062606640c987690f9223e4342867f0cf61a4c35386fb0dd204fc2638471004a16442cc8bc8804b000c2f2801d15ca101c0f9806b0049094e07a810f062606640c9825304d209e65bf8b270a1a146c426877484d317842f2894904de2b9424282d105662bba129c0f90ede03d40788199032613843b487c911f21a14439869316ee1bec09f82d11a0a131c23881d10eea2ac43f48773045b146c2b381d484530c6414284e10ed21f2408d8115125e03c407b80f501f21dbc268828b0d0a1bec34a84c7027e11c44d9822d008200843b38229086508b63b48993007a08644498b77191a0b44682877303f21dd42b38238803b17946468c0f15ca0072114c41508ae230a003c007056e043c1148ce505ea2064156822d046307a4435422d95862c5a114c10f000e0bd41148839033a0adc188811105c608ae51c81f9139108a6087800705ea0c441f182b702220b8c11487390e5a0c3418582b702222fe451c883303f2134416a891b02b625b40754229800e0adc188811105c6043c1f182f5170e01e46888739147207e448d827a83eb13346b641df966a067406ac0d50631077625e84fe8313127424b83bc82b70284237829f195100764c7834b080e0b445bb86ea800f001c00e87bf0f8a06740888cb101ab122427885dd1291007600387c5021e339c13c80d519ca09e404a872312da1cbc00e87b7021e2b0c58b8b9919f60ad4159843115a219bc2428615138e292c58588f881ab0254391896d0e5e01e4688846f01aa1cb40fa40d580f20a7c43c87ef13ea160c2058a68800f001c06a809502b617fc5088b650596006c3c084891add056e06a8a11012a2d941658adf00360ccc3c08037033a12242188d6f17da10544cf40d58f4e03542ff87a501f225ea06ac0d5059502d60b480b502c903563d3819d15021f2407280dd0e062b6418c897b02362a7c14280a701ee00f406a84150be217ec16881df04d20bb4179888b0e5a05640a9870101860fd427780f9099103563d389b10f59001e003800c816f03e465a400d8622044466b4007800e17fc2fe80b7001a127424b82cb01ca03740ad8703191e006205bc219012a0b2c38c80b9169a03e427f82d717c6045408b8ac1118a0824118400d84320b2c2ff87a501f22a0408880e501ba13fc38184ad039e003431b82ef05da04f40a1824d163629c40508117118a028c0108379145900362ff800d06161cb42378908801b17f4176864704a209342e84007801a2a04003849d092e312416580e501ba056c6478ade801b13843e4809514220b2c42e87811ace003438c8d6f01f213fc4cd88c5090a045c560837a801b00dc508885d012a0ccc26882d508aa11342fc841508ae10cc3948339068230e42a285a90b420ef2003c2cb03122a0400680e501ba2b7c00383bb03ba2de2003ca8101ba039456f81cf031200343d288c5045a1cb4185846f022218f431d80b7081a035410c8c490b66052463882f30bf232745c0837304521eac61c899b185e0d2c15a8006845320fc421834b10f9035603a816b02ce039406e80d5118a2b7c2fd83390a3e0aac1f040b788c608a428180b702d6059c06e822b0292130a116c6bd05da320421585fb0b12094a006c4d1001a08b423786a50e5a09ee44880a0845b0c2c176827b0c91003626882d5001a0c2c31d872d08de08a462482cb0457039406e835d15be0b14128852516f2162c1168543055508a6205807502d6059c07280dd05d22b7c162835f0a3e08ac0f082290185003626882d505da0bbc324827b1aa2050c2c386df08de028462485d1001a102c03a89d30a0611145c7835f85560d7c1f041898312127424b8c49098a0b2c0ad8c64898b06245318497093a312426886410b0e0bcc0ad82ca831313843e481110312161438c80f909fe266c08b8ac1118a2afc1bdc2b5056600841bd84c48b0b04446aa8a81061611bc396858508c61034283863f895a13fc3d245858e5a0c2c23785051296133431f840b016e31240b5816716ba039406e82e9167a215a0c4c4d112161904185830d0b0a0254508885d0666042c0c4845508ae17e420a86ff08660d0419c8c39142e2a5c2a2458592160c2c268864105aa2a04237872d0f72141c58f840b016e31240b5858501ca17ec1ae84150a8a2f925aec58119c203542fd4a8180220024009870292df303460741f5812a1c8c35e82ed19020bbc3978243049629a40a1807901420a7c64483d107ae1fbc0a981f48a632f14298496d828e2d7435e8ba5061632ca13cc4cd092e09e463841f580aa00ca087c7c903ea25b43e3881d021d25b60fa87c9124f1de43d7809514222d9438349098a0e14142068462917b2a044c1487d81f21ce440c82d7196a23b45f182090cea23e4396896f02311cce45e85fa8de7105422a46a588ae2422158c487189907d6158896d056221f40fa860f0de620b42ed87a7176a32da158c1f50c96324c30786f30c4a1dbc24a85ff09a2362450341f58e6607d43e28819021f0c5414583170326043a0fac73318a20af418a85eb055e0ac416189270c32008c29689e30d4a0a3c0fa4d47895a24aa628c7b71a95)) (q (ReplayFast.packedGroup 6 0x20542a0496f8eea02e43e1873712de1d5c00387d90996210c24489490b1a1eac14e88f9195525be079877509c21cdc4b780010f562794447898f9a0234924b7c0b90f8603cc3ba81b705be33243ba81b701e6016402f816b12de210c6788ac7010125be18880b90f861cdc4a5ccab0f551fae03282df047d03ce3d580f3108a1dd441380b90f861cdc469888f0eae001c3ec8153099e03a40a1864d0ed6040c4214447800e13d43ec40f3904e02e43e18a9f0f5620540798447188a1fac4a5877512de20f4156898f11a61d5a4c7c11b181a17942ef80a714c125ee05c87c3102a2a844bc898306962ea24b7cac71085252e41380f3088e31144a58a9f080a138c53089470c6125b60898aa09217044c68647eb904e311454f848912921aac4784447929603cc05c87c3104e13843f58a9f0f561cdc0c884e71216066c4b68103088e2e724b6c82701721f0c4a584e5086217c415e89a314de13843f587ab10862b1c17d883d129b044c362490b92161eaa4a5c0f3104e2a7c3d58ad3129605640cd890b92161d5a4a5c82701e62a7c2778405072103ce05c87c309c218ac10288270fd62a7c3d588150e6e05b425c876b15a61dd446981530eae040c0ca884301e618cc4928ac70c160afc41e89438226260a1c8cad302b3298431a40e981d2054c0a181590ed60e44196415382a60cfa491c32f06560a84248491b8f56242e3ba88d381b2037c469427b892209ea484c2df0b2507ee0398079092207ea47cc7a1067e090c0aa826091870ce42ea488f8f561cdc03c807300fa33fc3968c8081c7038c165487d8b2a252243cc4a10ee921a630484830c2d1aae30284050d55217607b811502e6212242dc305132d201e41b86511abe189431184950b4623aa3f4c5ff0c851ee614e87aa8f370d2c33346e9800e209a353c33917de17ea34ac14919fd18f63288628899f0cfc0b344cb958e1eaa205c11318fd0c5e18b8b0906290fbe3e686170bd2181c304842f0c3a0d1c64341f583ea1f6c4eb87d083eb07d43d887d10fb616543eb8b65059626e428f8c3e87b3080c16ac85113310aa62fe8ba083eb1f6c0fa87d50f9a15043e841f58d4e1f5c3ed821919a61ba416a87cb12e206443cc80950d2a0f640fa876500f2059c0a485030c7a098c13283e10486102c15441f5828e03440b3807d174a07d460b8c8105e6133c1f743d98d2a0254018835d0eca0f646a942d58fa21f6c35387d719a61e6404a82d506720d4c1ab88c50eca1f4c2658ba485ab1ba43ed86a70fae1e6416a856514821f6216accd305aa1f743cd89e7095a31c42fc854285ab1c6426882d50f37140c2a3471997f21f4a374c6e90e891c165008d7c8dd3138449187db19a61ba43cc43e387c61ba604a8a350d291a9e0f587db0fa21a9616189a30c2a23f234ac09502d6059403c81470ec908ee0328569047511ae23585f28cf7268c0f781e712de0d1c5378c328c7b02545d2879b19ee1d922ecc4250896253426b8000823f04ac08f84508b67036406f89ad0e0916c614482910d090416213810508a1164e197832903821242034cc2500d113d63268624823b180c27a40cd823a03345be45898e4a1c8c17a8738898f131c3cc421d843a3462100c5c1040215522c2c0490a4b0a4411245038b52168453244c78b463422262c18705dd130e06782ee897b0a4414488a288df181c2c944458da21bb2215cb570ed90dee3e4874e86bf16e45f3435584961d34130433f8f42090c64a43338bfa318217ec5a5089d0aae2ca826c84f317644ae426d98fa1862134c3af077616c2129c417125610f407e8cae848310fc21e80ff150508b62df8203045708a455389d10aa908a62df8203111d07ce01b8d2c83bf05e43f341cd80820cfc1c1419987f2100c6774193976a216c311413f8b422eda087c595104900366118d45046d001e09f8d210f92001c0878311001a1f1c1d5813f1586207442f8ac903d6195c5a08a4b051e0afc48986ed162a2d54403413f8f92001c3ca80070f92043c00687c706220eac40e82ad039a064c0cc819d0626217c09f8ac8839b0034188811105c61f24003822b0f8d044e0f78c0680d702546218aad06a9003600387c90ef2001c3e483110222003442387af012a2ed4508801d0e0e21740e6802589322e9200ec0e501ba1c1a006c7c9000e1ebc006809503be0b2a006c09510ba28443834007800e043c012800d032606640ce8313152a192c67987730c46163400e400d800e01ac0898319051603bc0064113804a001c325875f1abe18946ae862280d70c64035811305260a2c52587c915b2045407b80f90481044e012877100d7001c01281110c9618943118ca5092a1d7c16585a318950096003810f004a064c0cc819d062601ac08987bf101a2fe415687a7105a176c65b8cf1106a04fe606801c82273614003406b8c1e36143d3886905950096012831901de0a2c03540d5803e0142035c0071b0a003656c800d0fce046c51c894310d5003656c860f021e00343df4025800e043c6c282b70c1e009404a82fd0d8e0b2c5a6886901de0c644bd828b01ee1a12012c0071b0a0adc3078319021e0a2c14987a70f3e003617e86c70d0a03dc4bd4007821e0c4400383b30eee1d840068025152a03543b84025821e08a40cc81930ed2009416b82d3022e17ac2f785f1056a) (q (ReplayFast.packedGroup 6 0x11941c88723057a046c08a886b01ea007c33d80a90912180a054c4ad0e5600dc27884310152105448a8d050001180e15e886b022a03d400386028cf7001c5f684ed0c0711fc39085f78e722b1c17d894d0e690e4600980090022006c38e8393045e1cc401d803707221ce42448bed09e212b42fb87070bfe324422a45f78912218c25884b9078a1aaa0f9c013001200440f9439180260024008801b1a161c740038725017211941c9822f0e62180c2fb847f090e120431384f50e76236433d84ef080a0e4407b82d28cf700e427185df0bca24642dd8c9b0e6e158438f45f780260024008801b1a161c740038725017211941c9822f0e6213b427884ad0cf61cec2028c450bed19ee2ff864d119517de25680070e4a12c425c8a6106ea1cc439580370bed180e003872506ea1cc439580370b1a189c48b847f0e7613b427884b9095a10142eb85f7840a10c438f84150bda2454446800087fb012c4ad4393817211941c987230026342c004801100360674392819b045e1cc401c872b0e3a081438f88810e6e258c39a8b41162d081601a803904090e4e0098d0b05a60024008801b033a1c940cd80b9007200d4435846514720e4c38f83fd0e5615a42b580010e6a11865c48d0487fb08e414e872087271cac0f48a3a845f02e421b846081db2504011852e817308bc05c801301da00240088099007600dc1fe85f70e6211341c987150bfe2d5c39d868909ba10c42398c1e872700ec009800900220e4c5de45f780260024008898b16ae1c521fec0ed00120044075422f8172004c00480110036026401d8037045e1cc422684ad09da064438a83fd0bfe34721fec03b0026002401b801108a20e4e648871c845f026c04c80911162262c05cc0130012004400d80ed1a1602e4398847f0e3a001c24484ff0e4a1ce425a81f38c4a193438340b9807600dc22684ad08fe004c004801100361c7400384890e4a1ce40f980b9114d07ce04c803b006e17dc27a86ce839713fc07c897c823f03dc0ca811481db004c0048011003600d401b871d03961c8c0f98133027203b454f811f08fe122439c822f06c3004c00480110b661cd45638702823f00240088035006e07cc099813900261c7401d898b0862251c3988415089a047c25685ff0c661cea0f9c0130022002438e801b007600d401b819103e613b427884ad07ea1134398898106720e4c4c2872883e70ff40f981cb00260044004871d003611fc24484810e2a1ce40db82e1045f004c00880090e3a072c3918091007600d44358703158e1cd421d8729119208bc4c6836108260e4a21dc72b06823234582811315550ff60c88013002200240e58723007200d4076812710e2057c0db85890eca1c0c56387350b660ee611a82850631072e0098011001200d401b81cb05b604e40db871483970adc0098011001200d401b81cb02662d1438a41cb813202440c881cb00260adc5a281f305ba0bae38f80110012292c3b2419982f200ec01c872b05d616d42b385650e621c7c39484bb01fa10ec09b81990701081645f872083f7004c004801101e5056e3288c9281e71f2438e40b98c0217fc0008bb30e75015602a8238800303cc3ec8205104e210c07980b90f8604243d580010ee903a616f859306560a8c2484001800220dc07480f30fb2071446981fb02d503ce3d58775000220dc07481b911a6025469c871700f205ac24e8497001e092c07983b904c503ce3ba8001106e03a40dc88d3012a34e438b8079062202e43e180f307fa209c3e488451a021cdc1858bdd02b61e42265c6430c8a132c36f82ec8997005445282ee81e71dd43d580e9000220dc0dc849f11a605ac34a816481d3209c26588430eae001c3ec80b90f8603cc00088370e6e1dd40df87ab01d20c9408140e98eae001c3ec8001106e02e43e184cb10861dd40df81090e6e07ec07444cb8eae001c10287d881e71d5c41380070fb202e43e18001106e1cdc079884302121dd40df87ab020607ec3b58143099d03ce3ab8827000e1f6405c87c301e61e4400088370ca223cc66f8c37134509f64d1862111f908163d58001100d03ce05c87c30eae000441b8737104e001c3ec80f30ca2210c3ba81bf129503ce4138757000e1f643dc8757000e1f6400088370e6e0cbc19481910c06046c13e89b681d305ac07484ce8003000405c88710f850006102875701e602e43e1873700020ff448d87750f5606dc0fd81631a0211dc3b584cb07b6294c47544cb8e6e1dac0fd8264800303cc43c800086ab138461e400181e61dd424c88eb0eea00043d587370b4607ec1aa4001840a1d5c07984e100021eac3ba84990942223c43288ea840b209c10280f308fe02e44e687c2840b03cc23f80b90f8620541028827134610d415c83390eea126425088eb0ae6175433d883c840b03cc10280b90f86210c1888109104d111e20282910bc9081637487d883f7025439b81fa81e7209c05c87c3099620f450a8843088e25bc3ba884301721f0c270862b040a132c3d58cdf0f220a744c680f30e6e189c2d18d2911d525be54f8979068e25ea34ac07900fa1a52223c9c1088e1d5c42280b90f86132c3ba883d01e61cdc47e87ab19be223c4f2898f0f21111e42284cb107a21f4223884290fb122443e496d8cda25b445144cb904e25bc3c889970996210a4cbc0b90f86) (ReplayFast.packedGroup 6 0x4438a80910136026401a88b0806f0cb4195829d05c900d605c8723015200d4084849f0e7100d605c87230152138401a872b02561cec5678039006e21ac008800901d61c940df87e7147218cc0e884ad157e141422c845d0e621ca420b88c501fa0d0c58c412b807200dc05c8723006a21ac008800901d602a439281bf040a1cac009885b060a1cc419584171316231409582df15a211fc01185050e3e12b40f1892b0e0603f42fb803b10cd00e601b80b90e4600d44358011001203ac0548725037e08140098573031200e4383885b060a1cc4196832b050a04ac282850b095a0fd4495870301fa17dc2c885e4807302a4270872b159e1b8a01bc0b90e4600d44358011001203ac39282ad0152004c328864f0e721cec3028703166208bc38f89ad03c600ec01b841b0be61b8c39583a91482146201bc6050e5631dc3718982806b02a439281bf01721c8c39580130012004401a886b006e194432787390e760424302816502d61c0c598813d029201f453883bd0ae6092c01c825f053a1c7c63b898300771214450403781721c8c01a886b022202a439281bf040a0ab42708091002600240088037021205940b58703027a052403e8a71077a092c01c825f053a1c7c1728c1518ee0cac07c80f70df20c1456586dc807315cc395858d0b42252439a848d090a250a01bc725037e02440048739093e18a40b2816b07be04f40408a710bed00d639080a9145e1c940df8035006e1c6c09882df0e3e0574398872902b602e439182ad05d61cd401c86510c9e13f439c873b02ca05ac4408605029201f439b83bd0a36092c2d08a130b1500e60548a2f0e521c9438d815d0e6206fc01a803702620b7c38f819905d61cd40048c3501721c8c04c8091007600e419688bb0e7204240b2816b029201f4096825b077a141c2a384df10f615ba175c72501721c8c0548c8d03d60d04653858d13021ce423f863c833302e439182ad0e560c1419087e71472290439d80fd01fe07fc09b873703321cd45c48341138a21540578382833322ec39c89e70c0a284c0cc4205817221c4391415b806a00dc48140b98122026c04c88b1015200ec01b80b90e62056c003871b08b2113426881fb83f61cea0adc7250012004400980a901721cc40ad885b0e0d056e39280090022004c38a80a901721cc41028d0b09c21cac567815b0e72279c5a380a90e6200ec01b84ad089a115c39484e10e562b3c3188acb0dee1bec38086a305d6069c342811b04de01046a442eb8dee02a4398803b006e12b422684570e5216dc55f872b010a011c08b811b015a0e0c19d834306821b945bb87350b8a0b440cc8736840b00d401b8459038a0b6c09c415d806a00dc22c88c68173004c004801101721d940038d310e2904b61e984108173105c21b82b70152004c00480110e2a06fc1c88d0b01f213fc22084ad0d02056c39c80b90e0e193c282850708c60e341ba812d131502e6004801100261c5415b83911a1603e405c898912d61c7a05cc0a9001200440098715056e0e4468580f902b61ce43028b3109fe12ec20b80b9088104b627f8469095a1ca407c80130012004424680b90e0e193c282850707ea0e1c09685df0b6e16d46818000825b16342ca85470e6902e6338872b0b7616fc45e40a980260044004871d0152044405c801b01221cac38a812d0e7212240ae839114de081418287e714721cec36e8b5912be181443184b10e620404318845b0d161a3c13785750e521b943428a8b06762eec27842058022004c004812d0e72006c38e8489086a057405480090022004c38a801b0e3a1c0c5af871f05d60d8454f820486c30024008801300361c74096873909120f244a442eb8022004c004812d0e72006c38e823b891222e2102c0130022002438e80a90e2a05741c8801b025a1ce42448a6f0e5624844c1415d825a1ce405480b902ba338c391415d802600440048ced0ec904b6004801100261c5438e80a90172006c39582050eca04b40958b4510d628e4175819f032e057438f836103d211fc537885482bb004c00880090eca006c054886b0e060bac0cb819f055a1c7454f80b900721cac0ae8ac70e6a2e2421d872908b608ec398893f00010bae01c80350632292c14282350e3d04b610280130012004438a80b901520e4c0968191002600240088765007200d41dc83930322004c17543938e4205740b5807d19f20ef42d1862682bb126425083bd10ca0574632420580120044009871501520e4410283930e61117e19082ec872702a405c845b0e52004c00880090e3a0e441c982df0e3e195c39a812b036e1c8461a85a70a8e151428d856e872702a40db8035006e04c41c9822f0e410e4e05483910172116c009801100121c7404c803b006e16cc1b0873508fe126425087030b4e306c21884dd06ba27cc3794391836e00d400980370e462d1416d8130840b1c8405c843708be002400880130e2a02a41028735045e26b438f422f807200d445b4205988633c41de85d50a3a167c55741f385b60b1a054c0130012004400d809b0132024468580a90be208144588007086226c4392847f03e61ce2102c0a90bd618cc04c8091013622c400980090022006c05482ad0e460acc2f88d0b000e1c94395820508621c7c2728ae102ee29ca054c22f0e62004c68580b90012004400d83930e3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d362448b2a8c430fa41f583e514be177c2758ad50c411ce61f283e716661d2c1c088051afe06c400d83eb156a17ac4ed821f057d06c61f583e50e7206c43e487cd0bbe194444e41b18c02085c40e84d1121a281c1408cc703611ce669b881d10b61ce43e6473b81f2110a398c3e907ca13ac24488048c032014300801b0e62143c4088b2b08fe122440c8ac70f3d180639d881d0e62143c40885ef0c021f343cf82bd05ea313c40c460187ce0fac2aa873b103a080c3cf8785053a18043b4473b8e62179c55a473987d60f9439bc28f0bc51cc61f383eb0a9d15b62d1856c87ef0fdc24584f08e5b001c414471f8cca1922136c5950a6106be2ca81eb04d9009617a8a0117f62bc43418bd119a9006e411801b0faa001c3a981af10761e9c012847f0e3e1dc2012c82300361f5400387530f4e1dc404a8d1b004a0b2c398401b8ee206bc41d87a7060a26a435e801b00f21a24121872d16b602840a188cc8e5b1e9c0d7883b060a26a435e801b00f21a24121824b0e6a009430782570e5a28f452246898d12097239ac1ab0dbe1b3c641472d8f4e01e40b584cf0052050c0a480a1132a24020d7c8230f921f5401287a70e5a1dc468a87bf0212019c0d781b7020506be0d782e48e5b0094411862b0c1e194c3d387c90faa1dc438d81ab0dbe1b3c1808328852f0a7c14b80a08b270a7443b41af8ee21e9c2c987d5012a1cb439a81af0f7d1cd659a89ca8e5b1e9c36f833f02aa34420d7c0250f4e1f5414e81ae816b02d42d781648b27164c39687be8e631efc17a891c8e5b33b401245938b262c3c3a9472b84961684131444587820d3422284068e4b15ac4b44723838218f2378c51f066d10e616f89dc835f040c41140e7812217ea033c6890d9e09540a184ce804b1dc403387a70de220e4250802480cf1e9c39287230de220e40d787bf0872006c165806701cd10e63d386f1107210e43ea87710942126403c8901172a2c046234725835e0b143df4723835e1efc21c89570fa91bc641c81af0f7e10e43ea86f10e4a1dc439182c48e4b20e45ca86268e4718941908c808de320e437885ab0f4d1bc63138838820b0db40824593800e208a2b4c5c308c3278451c409b845e17ec49d82ef05da026c1b8814d04ae015602a80a0835f20e40d7877108c21e9c3148499094232da230c771035e1e9c41c85a30b56118228bc49105dd1186687862486ef0cb42b4828512b906be41c81af10d607ac41a85930f4d06be3c687230ea6208c41c8439115e0ab443581af007a045c07b80f906ee129c318863305a2170c56581d10de10dde4068ace835f1e3439182ad107210e43948823055a1e343ea88af101a1c9411c81af042a081441a87fb181a32320d7c8230ea60ab43c6880d0f4e0ddc2c68c0d04ca20d42b58ac7035e1fec01a846508fe0f745f18431086a12944168415067211cc4f9844a86ef1e9c2df82ad0f1a20342f085df015e0ddc230883486ef20342b58ac70ff611fc53788a1086a0ddc28b472388721c8a394c1f905a11c9614e87a68e47055c3ea87a7053a0b7c11a805f09220c9c0db87708e43100c511471f812a346c4f286e90cca050c1768243014110e641187a71072001c3a98771176a025468d84390036051c5d284990dd110e603c84391061164e3b881af976a310c65b41518e36164c0d786ce81d30a8c5014015802a091c04a81508013002407441538012054a38dc009124509ee004827a8e2f00244844701801223e2267c009099d0cfe004833e8dfb0024602411d801204722c9c0090b251bce0048caa801b002400646e98012341a0bec00902f9034e00480d28dcf002460e4275801209d2370c0090fe91b7e00487a08dbb00243f246cf80121daa198c00906610cde0048336876f00241db46ab8012236a34ac00910ad0cd600483348d1300243a643ad80120eb233dc0091259040e00481028ccb0024396463d80121bf22d7c0090b5d14d600485348923002424840a180120282301c549045d18060df886c8bfb0024268890d140a1bf22fbc00907b601e40a1876b04c917463a380070e3907361fc81cc8b9f204c22845498a92360a000ca2900010aa6154800086670ccc00045cd8a922a5a2e2caf5000116d66b080008b67358c00040d381a600022c4c89f000115be49a80008adb256400041b1836200022b4c8cf0001159e43d80008acb285c00045638cca00021b9c37300010fce1f980008ac32944000455f922a00022aec9ef0001156e2b080008ab3302c00045578a922dc2291c6e10001148654980008a3723a4000450796ce000227eca990001139652a800089bf2c940004463943e000221dca8700011046548800087bf251400043d3910a00021dec9d300010ee64b08000872722a4000439192c600021c3c8e3000108461088000841f083c000420d841a00021b6c36d00010dc62e7800086c3173400042eb8a460002117c5fd0001085e3008000842b159c00042058ad200020fdc565000106662a486e68313152410a415d8a9217420adc549042d04b62b180008257157400040eb8ab6000205cc55f000102a62ac80008137155c00040998a420002048c51b000100e62a4856c806b15241b840138a9215ba008c3050fd1002605480b90e460ab401a8009057a0c442c48d8503f50026009800900221c5201ac0130012) (ReplayFast.packedGroup 6 0x89c1118289052207f43dfc30f022d007604a87dd02c6133c00e87c70f861fc425087be8f8731543dfc847021220aa1aac3550c4d1ee62ca8c0e8a6f0b74460450b98da1eba1e6c0df01b21c1a1cbc399079a0e5a222c9d9035d0e2e29b84450bc90e262a2853f00260e2c1c4850a8f6f06f405045af8a0a0f3c00d41c98b5e1e8a0e3c09109be07242a241b38366071c367863d06511ba624a86248c07191417686030c8d16be5bd876c888306cc0e380a0831b1c740a3876c813b052404e8c8082bf11043d1409d8f460c4404a8b7b0f7627643dc8c6505e61ba4121809d0f6e01e40b0807300fa1c7405087e3031a305a04ec74f055a06442d7815f014602743f3831910d60a2c5c481e7061d1ede62a87b702cd1ee604a8cad0dd3319437484990f6f12843f047b3837e0cb23d5c5ff09a219123d3c06304711e8638d8329038e1242359ccad0d65110604a8b570f3e353c22046b3812a05940b5814719d10f0e1e383c30d6614bc2f2821b10a11e7e0a480b48f23125424d823e8f1b11e426e46d98db21bea25bcc2905dd02ce0598234869b0d34221c6d107491106508871c80830d941ff8bc70882110c020841f096e199c1d147858b6e02a2043c0a50c0100960438024862f021c18b4541810e15023bac08712d91c1604387048b63021c2d84771810e2aaa25ec087097914ce04385328ed7021c4334769810e341209bc087026d1d5e0438ace8ea7021c551474d810e33ea3a5c08717591ce60438b4a8e6f021c65d4699810e1a62398c08718d51bce0438c0c8d73021c35c46e5810e2f7a366c087151d1a160438c2c8cff021c573466d810e2152335c08716dd197e043888c8cb7021c5834653810e2a22300c087156d17be0438b168b27021c55d448f810e123a2b7c08711450ea604383a88aab021c32f4501810e19aa254c0870dc911ee04389c6889b021c44543eb810e1a121f4c0871325023e043808e87cf021c33f43e5810e28ea1d2c08713050e8e043866c873b021c5394385810e1eca187c08710e50b3e043893e8593021c44942738c4218a211fca65002e006400780f282fb17bc1678552824301cc248411d88f617ea069c0d301c2033406e80e5012a1d92069c0e1019a001c07280dd012a1d1a066c741000e1e62046c0870df21bdc36b86e501170d9c1af4087900a155440283e907ce35dc08e8757010e194c3f9408782420e941d1839d011a022c04383eb07ce1cdc5908bff05921f34524881d024218043db8805000e1d2c3c282dd00ca033422b80d3023a15ac42c823f04e6056c0be851f163a150c1a9838509521402164c45701a604740bf830f0f0a0b2431e86cc861f04841f583e717fd0b2606981210c021edc2c9879e82ff10340e3801a819b115c08e80cd0de6112a066c457089a048430087b701a617e420a8427019a141423f8121100a0e941d1839d011a022c04383eb0e6e2c84187842f16521e1419c858d18bd03360bf80cd021504861f287371021033609080cd0591118e22b844a87cb024423187f307ce0f941be89a71651118e08e86cd074a021c046808b073a0e8c32d8d7b06da085c40281fb023a20641f583e508c61d342ef845709a216342258bf5084a0d4c2b74555823a1d4a069c11d0e62034c32786cc81a70e94043808d073a0e8c04587310e6e2c8432987f3100a04743e68655000e1d2c22e8d8f1af613442aa87b70c02034a2aac7cd023a194c3f987310caa0e94043808d01160e741d188051b1e35ec26880070e96117439b8b2107d60f9c069830f0aaa1e140fc885881a717fc1b680d303f60244231844b0a0e14fc2a1842507ae0062329c805074a0e8c1ce808d0116021c329873916411cc608e873110311cde08e881907d60f9439b475790321344699881c8e730fac1f383e5169e0df44d385de8e6f16542ef46f38bfe1b3669b881c817f141405f85008cb7363c402465387ce0f944fd411d8ca604743db4653900a194c3e680070e960fac1f28737161e1e12329c31107460e74045808707d2194c0ac8ad48ca70e941d1839d011a022c04383eb07ca177c2c6862908fe2cac24f8bc889973554265465186221bca082c45b020903a60e080e889c31384329446589c21192252c4e10949128e27084a28a13138432d441389c2104a207c4e1081d137627084dc89b7138426d401b8a12006a282c50500351406280801a8a17142c00d41c38386006a0e3c1c7003506b60d6801a836706cc00d4497892e006a24ac495003507160e2801a88b3116400d445788ae006a22ec45d00351036206801a89ef13dc00d44d389a6006a26ac4d500351336266801a89a3134400d449d893a006a24dc49b003506e60dc801a837b06f400d449f893e006a325c64b0035193e327801a837f06fc00d46218ca2006a2fec3db172515be00c8017001e1b3208ec11d00360fa41f583e509d6270c2ef411d9492047229ec49105d906c610b836d0171047640283e907ce04746bb81b10fe620143e680070e96207432584d1121a2814332411d83621fcc402881d0c9618041f48559023a15bc6bc411d900a2074325845d0bfa0474340880883630f9c1f281b106720df20d8c80507ce0f940d889fb102106c60d887850c02085404883eb07ca14f42c685de83630f9c1f28b330e9620146bf81b100361ce431087539032)) (q (ReplayFast.packedGroup 6 0xa0e1568231057e078c60a839d061e09360558b2c842304a44a48489091a00ec1d486c9042226b443886130779084600382f712721ebc182864f0c061eac31f407582521dec4a4875f0912123423f803b0c1e06e41a787a9191a330c3dc8af915ee1e74216879708ba01d41d2876b09960ea438883a50dae1d7c3cb80e10f3a059409e8143019603c407d80fd026a04cc25e836705b62cec2f08a7f0f32099c11985ca80eb03843bd860f0ae605ac0b28277028e050c0a48799054a2bec52c82330bc201ec03a87af0b6e16e438180a10cca08441268282869f04a44a484890ebe06e4246847f00761c243cb88710c260d3c06c89ec877b0ab41d28a410d650d3e3bd886b03c607a415681b9069e15cc2f780df0e060ef436885e0877b16ec2dc85770f5e17cc20a83bc8da3086c16845ef82d605940a48a59130e01ec697434f855a149c1d286b30ed61b442a58b05069e316c1ba8012825304a43a085910b3217bc3bd803b074a1bd4394c7970e1333443af45ef8b221654094874104321c2401d8b0f0e521e5a2a5c2b50a95132e2f882b3056a1e6c21941298b2200ec39a81290c0a1c1c1d286d70b2a05dc3d484cb0c621e9431585bf0bae0dac2088b330f39132e003800301f221740434389856617ba094c73504321ebc38383a90d920e942c685950f521bd408880cd060a1e5c46680070ebe0bdc508814711c204a4381864f037e11fc28f87ab071208bc2654735822203343bd873513121e5a39ac77b0b2a1c24394c2ad057a21ac30a8a6f086a008c1c2820714711c263d4858d00011c1e2468ad68deb222430a88dc8d670afc0f18c770d0e152a228c451084a13721e4c6210c490f161e483c507051a8605786b88d130814110467194de15cc4d18a9f086a0ce42ea87a90562044c1d24663934610d446188168cb70ce450c418b8316137232ac59f1ac9108e1ff89db141613aa064c0c901f2108a059c0b318c5183604c858a8bef192c312459d89522fda2a6c7c90ef113f62408aea899f16fc66584a686b317d41ac441d80ca117409c43599832319a12bc3c9078a0df20e1c0df19b502fe22c87ab017e199200dc1c3081a006a114c0d90d7a1994185830d036a28da110c2eb041a06c20edc1b10ac207e407889be81df048439e80f901de069e3f387608303076c23d40ef82421cf407780070ed903be090873d01de1ddc30282b70006060430c82f70d921a840d341cd93121d720d3c76301f226243ae8117022a217402281a6830303e43b186050b32262408b84cf0eba0114025841d097605dc114824081df000c07787630c42189423f898b110503be090873d01f22c6c33882d71092153413784c1097603bc1f48a61150607344764121844204844ab876082a3321423d4121800605443ae818102420ecc4384121838a1d7c14e8937024212420c0c76d02a21d74088800303021d8c0e286210011054600181510eda1d5c3184151855a22040a889ad0ee5088608882870ec5054608880030b3a1ddc0a8876307662a320a8c0030eda04442db859d0eee0ab43af815104ae024418881c502060a1419186cf02ee05b41ac822103f61ca407542578eee18ac2c685a10b5232e432a8a47038a040c19186cf04ae05341784151800604442ce87770eda1d7c302841704661d8c08481c502a2040c18e82850d9e05b427e895506b113f60bb8091044211740fd8505095a13f2110c43706de1d9c09681f9137e161411080fd18ee0e8a1acc2a10d9e0a6417789a905da0cfc0a6824b0e2a0d644f9459d8eda06043b185258c42244424d849518ba291a21fc41f01fa10fa249c7a3012a1aca0fac1f50ec510f636b83a487cf12243dd429b85361b9a016c165005a059a1e5c2c511561d1416c873e826f0f2c27640838a021bd424984ea80072e6c25a884911f618d449280ff01fa17a4306860b05a210f4137854d09f613ac04183e7011e09043a586730d620f1c1c18137009a000c1054083896a23ec30686350c16212407f892505a209bc2f4843d0a9a13ec275895f010614946008383078e14042aa85e50dea1c2424983410b390f2e05684ea8107020c25a88fb0a4a17a4306860b087a13ec1b484eb0daa12a41e585e48a4b12d4691428d851a2dca043c115010e045a267c0f910ba045408b80a514c218c2259c60513ce18c416985bb02f2140451f401d8f5e00743bc43ed96ee23b416880f50cc50cfe28b814b0141075e23781530b360e943b5816103ae07660fe82d082c3199c39c81e5056607620a9c46f15ee185c2f3852f03da0d1c3b5412185be017c50d8a3880531244196401d812a00741d883bb04962e9438380790d11007600e80670242054c01487f10292133c03985168053025403e8167028e050c38383ed0052099412183d101860282090c01d18da0cfc0aa8734803b149419f84b307b61fc423a8473003a2f640908162803b149419f831102c20072259c525067e0c445ad849109660bc412a801c8a4b05243f88095028e17dc38344b3812a099403c86bd0e0d088e5a082230442079465183e5153e196c2f28cd90bc1088e111821f15422a7c158811f0979088e1f28b41044608940f282890f7d0f960228524844f2d041f2822717e62a82113c1ff03fa089c336866f032a1b342768c4509661daa113c41b15a22a7c08f856e8447) (ReplayFast.packedGroup 6 0x3632049c0030f4a323415884350862047c3ce834b082a17b4530855f0aa2081c398406f89b61e8c0b0829305521d7c24c861f08fe149c01387990c9a1ebc00187a50222128452c824f04f6024c26e806f021609c41f6410b842e026464885fa80df009c3cc824f04f6024c36f864d0f5e16dc2df8217013217ec2c589af082a0944085842f058a1c0c69f832500ae01bc2918561071a030a26dc2a9004e1e6432687af0f521d7c67884db0c4e11fc24c8a590a3a009c3cc829300061e943d189890ef629b410b86a70ba9136e013879905521d7c3d48655029212da154c161043b1d7c05bc2930f4623d43d4862508fe12642508a591a82009c3cc88f50f52188c2c0857f0b1a0dd405b82a913121dec5a0821c816f009c3cc88f50f5202dc1f6c9890ef50aa607c87a501ee085c1b68523025a08140fc82230ef50a4e01387990c42195c312421d87da0b4c16b86ad11fe07fc10e811683e7009c3cc86210cba188a05bcb41016e0a4a0b0c74102c21d0401381f30f310a4e53f836707da1b52134c479030f061c26d42418b7e226a086c59517b5009e01380cd821a1eb200dc01b0cc9009e18887a3019a009c394416181c21d7a013c1610552009c32a84670f4614e42c687c90f5e0ab43af85db0f4a105c42585e10bca034c44384fa82c30aa401386550f4614e43e487af06220334149828f0ef62c3c3cb82ad0ebe176c24c86250f4a212c0ab8c810c7618dc2c482cf10d6008c46240d38af22d82013c7a3055216343d48c8d004e0efc29c82a90b1a1ea449e87a30622033406983a70a222d4c1a582410bc209a42bc85bd0af60e8c2a581610eea2e0c3bd42418f521e8c154858d01a62d4c1a58aa10f3a14e449e8311019a0a3c145877b161e1e5c15681e70482198416980fd01f614ec2268d1f06bd0906147877b0516034c3ce82a9004e0f5c29c858d127a1e8c18880cd0daa0fa442587a506ce0d7c2b140d38f3a0aa401383d7077e14e42c687a9127a1e8c18880cd04820a3c145877b161e1e5c1568b8901a60fa442585f70f4a0b4416986cd0ac603ec103866e8483009c1df85390552163449e87a30bc209043cb82ad04d2221c2a94269832e0c62120c2a90b1a178401383bf0a7224f43d187c9062203340038b0f0ef60904101826f0b961c2c38984a9089a1cdc27e42418aee19d4069ca9f0951009e3d482a904d21e8c29c858d0f921ebc18880cd14b215cc2c1857f0b02009c11782410f4a159c0fc8c8d0f3a148c08282050ef60a3c5ea879701a62bb2120c93d1096090425583410516260422686cc8483303c20b893d068e0d2c1208baf051617842f2826f09ce0b441598252848312bc12040278ae614e4154858d127a1e8c4bf863f0a1e03b42978339068e009c3d2884b0aa72a7c2b740278f3a10dc013855306ce352436a40278f461f243d785ff055215fc2c18539062203340fc820316f21dec032875f18ea1c0c06f803300de199420982f10c92055401345678ace0d8c1b6879d1a7e30c229cc7a30f9214e43d7465d8dd21952154c7a30f921ebc154864b0c52195e24f875e85530aa4313453b960a03f419c85630f490cce0518293033e10143328d8a85531e8c29d875f05521f243d7847f0932128452c865701320d8451c81f90666198a32bc53b055a1e8c23f85f70246001c31f83eb0d1e195a124ca6f0cc20924435465794de1f9c4c581008c7f213410488508bef2d6416945ef971610c229dc7a30f2e14ec3af45778ffe089229dc31101a7034c16542a98f461f243d78311019a1e7429d87a90c46189c325847f0ebe33c424c8a590a3a14fc2bb8797161e004c64882a88aef15cc4c2819718a60ffc2bb85e3147209bc3354577862621c229dc7a31ab2189a29cc4cb0ebd14d607b8175097205ea265c49f0bed04d63d1803f0f5a188432686570f5e1ea400187a51536189c212858d1796024410b85fa8263132c09881f30f2d04c63d184cb036e00fc3d685350c420c843f380f1026a04c43ce803d07fe0e0c19c8d3f0baa33c467c8a588a6b23d443087a9135a1dea265c21b05be03843cb835d855a0b440fc823500be124210dc0e10f2e0ab406f80d90e061e8c3bd89ad0f5200fc3d688f519e218843268a410f5e000c43587a505a2104410d879d06ba0ffc5268b12896709dc3cb879d0c56000c3d2845b045726b43d4841114ba16fc11543bd830e1e3209ac0f1069e1dec0db83bd0f5e000c3d2845b026a03843cb89ad0f52290420843bd836e1934182832a869f06dc16f80650272116c3d280030f5e19345cb85348423177c13586b8831f0c3c08a41298b1a14ec29c87850bbd043601f87a280eb181c30483a4807f04a44eb803f00ea262403a803f0ebe06fc108834f0f5e193c182832d0d7a1eac370810d09aa063a1a7c2110e8204a43cb8949091a09d601d8274849b300c126811a854b178435085de84eb0ab45fc84b284231e5c435821102522524309848d007601d43af82ad007e0b7c13a864f0f5e2394156821905a21f9c0e884b3118a03f432e421184220a0e4388796842300fc4c48075807e183c3af821110e21e5c0698074842303343cc8b0f19cd01d61658796807f1dec09480750e820334003821117a22c2c14182f70d8e1b0415280f7022e0b4c01f82b3056a278a152c5b107d6179460180ad0235))) (q (q (ReplayFast.packedGroup 6 0x32842c2836303f204aa041c4db07fe000c307809f0a76179c30583450c5a020c1be852f04e20daa041c33d0682020a1a2c5df0bc61dc436b867706d60df41c08345014e013229dc4db013e0ffc00186330c6212e42e1853b06fa0e0c1b58a2304e2300a29dc3410e9d14e614886988a6b11fc241451587d629ec34f81a1177d13f6511844d175611ea26dc4db0c9618843ad84fb86f61d12065c0fd0195136e31284dd09b5138e2d1800a89bb311c00544db892a126c22744b783f625a225ac34713fe34aa259c5ab0015120e563800a88d316d4005426b8bca09ac2ef40bf89a202fa22fc56b0fd5114611780e6840316fc31a85bf07fe10141fd84b50972197c28a8a7b170a0802221c1091412019c2c68701020510ee1b58a230daa01241e284a8887312e45ac81751aea05ea217c49517e1104e2d9800a8803306c00543f3892e0e3a1f6cc4300150e66003875485d70bac19b4393875a0edc251438f871e126c35b438f9606127c523438d82e605c4424437789063264434435189162cba010c3ff095215bc36a836b12520e040538021014a0d44478825086cb16fc535854e84132894005404186ca2f3c5f480f9040e082402043518b2a12aa1a7c0070e850bfe3a683e883e3012c36987210705074e0e981f085f3025437e8073168a05aa00dc01b0c89054e30b860902a50aa62448a6f10d2054a153c5bf05490a762878341068e1cc214dc64d05be002c14e89cf0e460cba149c621065e09de14e800a84e31b5c3b8425188860d42116c0d30951087610e84f0845712c45cf422198a6100410ec46909dd086e240842e83e710bc20d84190ed5072e24f8ac6831712244a4865b120d05be0d687b6826b169c00540cd98060132063c26f061d02de3ad809380061d42040c003104101be00187bc807f083c11a402788061792005c7a3019a1d7c01f849f004e1e6431086290b1a07cc3d4800b191a1e7201fc00b0f3a024c08880cd0c1e1d7c03780270f3202043cb82ff0d8a1b5c23280b7007e19343d287af07fe0b1416c877b166608b41b540818f460ab4005879d019a1d7c0638081153604c63798c8c8103024c09881cb0f4a020406680270f3204d43d7864d0bfe283a09ac0930262072c3d2816f0ebd04c6063800b0f3a024c1ff811108ca03343af8975131610c427587a5082a12b433d8cc51535031e066875f08fe1264250867114b1024e04080cd0ebe002c3ce80270f321d040db80930c9a188438487af0f2e031c142832705be1dec0bb8135052211fc4c28d750d31031e06680270f321d0404986210c9a1ebc00187a500161e743af87a307fe1c243cb85e50bc616342df8217018e33c421d8627042a11fc24c866314b1031e0138799019a024c32687af00161e743d1862107fe178c2dd85e50e121e5c15687a91a7e29f45c48597160a079c54f876a81031d7c013879901021d0404983230261024e00580cd0ebe1e8c3ce88f50f5234fc607858d1ab218a2040c0cd052603343af80270f321e8c04087a911ea193419087af00061e94162816f0f2d02063d180cd0ebe02043cb821b03150206066860f00de009c040400b8f46002c049403f804e1e6414980030f5e193410e400b80161e9401387990f460a4c00187af0d0213d2005c0270f32031c3cb89890016115c3d1845b0e82031c3af803f0f5a1e5c05b8375086e009c03782ff0d8a1b5c1b3821b0f521e6432687af0ef6299c208421b804e1e6401f87ad0c9a1ebc03782ff0d8e2a7c15885010ea61b8a063c75f00161e8c01f87ad08b61d0422b80270f32031c32687af02df00fc3d6802700de02043d48cf1153e0bec365816f08f61b345698671095a0a9c52c416f8ae6182c2dd8a590c5e12b415340c78f4600fc3d688f50f520ab401f806f004e0afc0638a6f1215031e01f8c370f5901863b5847b14e21a5c063816f0281002e3d1809300161d7a004c71705360022005c00b137601843a0800b004e23d43d4818b0f2e183c0378081855a0b4c15f80f512150186005818b0f2e009c3cc81b70442018416f834f083901860138799036e23d41ba877b102e086c44b813314b2018402d808102d6127c25987af0c7a0dda110c00b0316331c3cb418b804e1e6405b82770e81002e013879900161ebc32680cc801718ac128827100161dec0c587970e121d043d1822d049e10443d4822303f2089c1c980f117a5062e005877b0c5608aa005c2710c560944141822106da085c213800b070e062c225422184a20aa4110836d042e009c3cc87030b9e0fcc02e85f9073206c429184131aa2117c61342a984420db410b80270f32041403282df0e060e5c1cc8c57082509c61388205050716fc25385eb0cf20b4c4e8863484e318ac12884e10c1e10dc1ba806f004e1dec141862b06da085c12880270f3209c4190830305521f9c07884510ac10aa616287968507290417c86c50dae0d9c533427184a20db417682ef077a09c413dc587071d09c610b844b0bf204b410982ec84a3009c3cc862101990586107843880df0a0c3d1806f012700fc3d6406f8f46009c3cc816105260aa432687af0126121c240806f0216093c530815909c6177a127c1950a6901be03789c08217066c601811a812701bc26d87a302c20a4c15480270f3219343d781110c4e12dc2c6813d03060ef455e80930336) (ReplayFast.packedGroup 6 0x187430c8af102f21234303859c82fb1d840088763000e1cf422c81b302fa2c3c3ae41b3895a13444f38778816700443b180070e7a02cc17a8761161e1d740eb81b30ee5075e16580e301b6247c59341b38c2a184428781ed0a9600ec0eb40b380221d8c003873d12a21d744388b0f0ec10236365847a802300443bb8c410166023409ec2c50ec102ce3bc80b300221ddc244808d0ec20b6416d875d0e7a214c2db8305119a234409e80b716c616e42e081b30bfe27a43248a47095a0efc2768471032a15ba0d9c2fd196902ce046876101660b6416d875d10a616dc182839b196902ce32781b30b85023605980110eee0f0c0c8808d0c0a0794220848909da26145048c4506ca16445c241e5811a02cc00887770786079439e8191022a09dc10c831104ce090c07b825f0b1a0a9a046c0b300221ddc1e181e50e7a064408a8779060a023432787ab05f9023601d8489179a13b44c28c45011a102a0f2c0b304ee00440e286e70e2e090c0d388d10ef1069e31584e0816729043ae40118022092c059875d0c9a24cc3bc40b3802226243b081a703ca1934191832109221de426781f9016507960088527034e1934310877903ca1d9c4fc856b0bfa28f425241e58b7e0ab41ff8bcb0bc61634142862708fe26140c880ab064e0b7c39e8a330ed1069e1258011802219343bc85bf10a61dcc008864d0ef2188422981f906221d74001827106ea0d041ff8039070609dc66640118ee607943ae80090e7a0044287884d04f226240d34279862203dc44e82a4802316dc2df87790022259c3b782fd1a8d07963b9850f040624cc3bc81ed04f2079431184f50b1a11fc4bf85ee84f3214c13c89408ca316442cc876a8c7312cc52343e587ca0c3a205c179099109ee415800704f501d6500840b00e918de24a838e80eb1b9463d80748c6b03fc16946338e5a1d62317c749000e1fda122c245014118b63c58bcd0f25003e00c800e8bdb04d42a243998596038438a42f985f2209200bc34b12f1003e00b800f0ba10be61cc87d681a317e40688c19066907c61a081f080170be400540b38166002a2f4cd6b0015179e631800a8397072c00541b38366002a114c2290015176e5d1800a8b9f1e8400545c98e56002a2b6c56d0015019e033800a8137026c0054015802a002a14bc297001515762ae800a806f00dc00545c38e36002a2dec98d0015140e281800a8b6b3444005400d801a002a09fc13f001501ae035800a8327064c00545b398ca002a2d5cc89001516a66b4800a8b4f2ed400545a39916002a2d0cd350015167e556800a8b0f2e9400545838c72002a2bdc8e70015025604a800a876b0ed400545799352002a2bbc7cf001515c63f1800a8acf1e1c005455f926e002a2abc6cf00151556498800a8aa7226400541038206002a2a8c9f1001513e627c800a8a772794005453390ca002a290c8bf0015143646b800a80e301c40054245848a002a12cc2590015096e12d800a84ab095400542998532002a27ec5a1001501e603c800a848f091c005426384c6002a130c261001501f603e800a80ef01dc00544ef8b52002a12fc25f00150996132800a853f0a7c00542a18542002a0bec881196a03c452d817c8973036c165448b89321e7a228c3410a65110e58d83630b8910ee45a800a882b0a040ae407380e6002a030c5e90c1610cc568802300c10f2e3ab8d268787194400543bd96be002a121c243001509be1378a3884bb097400543ab8aaa35ca1d0c60b0dc508b6307801d075504de4c58a9f086231a4347868d07d61be42648136819303e410084f1043a1be437b848b09120324116439f8d32029405582248737002c327864709a2135436787b305fb1cf407c876e852b002c367832c84f700743ee424b9176002a03fc8330fa601fc3108622848307243dd4201901e13ba0ecc24907d1060e221800a816f092c0054083810602dc10081830b4a0f5448b875b0a8a1434048898903b1060e041844f0106080428e85fb082a175443f874e816f020c31381830eaa167c17e408389b6020c27a81830eb61d5405b84250bf62624073850d03b3090439f408388ee28f4466875b185207640418754830713d40c142018eaa08043268182840336244a781838eb6020e0c1808283b3136c311858d062207643ad827b123208041e5427b8c4a329462e844f08ea039a0ecc625194a317422784750aae11420c3c93b030e19220c1c37506f61d1414a862b09b6076405b873f040a0dec3a2862b03060db410b862b060209ec2fc80990ba604ac0fc82d705a203c44cf892484f70db410b80b90a4607e42db85c883070db410b82ef05da060c1de855f0bf2148c2c3852083b308641bd87450c56136c05b821706da1d3c0ec82ef05da060c1de82130abe17e413d812c83b305dc24880a303b2165c1e18c4508721a620ecc09f02ee33bc25c81751aea18cc492817b0bce182c0ec80fb03da1daa14acceb09b6000c18882718a1e16fc4c8884d04560d9c36d86d70d7e1dc42ef85e1080a0a52041c4db06221d241ff808319d616fc2878bcb0456178c426858d0b1e165c25486bb052a02ac65e84f08107136c3a483ff0006149c1888083043205dc2b88271097235d4277427187fe09c41cf83a10b1e0e6a1cfc3ff09fa0d161ff8ca1052210ec2f24271873e0e9c11585150b6e)) (q (ReplayFast.packedGroup 6 0x30ec615861705ee121436386ef0a022d4c2dd8a9d0682177c05784068137006c3bb80110ef208bc0528763000e1cf404d87730b2a275c060409b80aa1d8400880910596038c06d809b0e2903063bc80a50ec6001c39e80550ec2031c16e875d051e0044117801b0eee16542f085b701820ad420d888701a6172c38980d7095a06cc21f876e81af1c7c051831905a605c422640c180361ddc14785950bc216dc2f28cc315ee004411781530cce12343768451080e0304051871e818f015409e40c180361ddc00884ad0366094c3b740a5802208bc4688243014a02fe00d877709120044470887d12921dcc0488b26814b0c1432784410c8a02fc5184069840a019434481050d55015600d877700aa1de41198763018201a406380a50e79031e060801b0eee01543bc8605166209d2034c0c100361ddc02a87790c0a2cc403482750e7901a600d8777018201543bc823302121d8c00881c5020603bc2ab82a10ede134c08384590a0a158419280688183006c3bb80c10a821d72060c01b0eee01543bc860518561dcc00882150315015600d8777002201542448541120e21f44a4875d06721dcc2c683d280ab015439e801b0eee001c3b18305002208bc32786450ab213542208557020502960e283c280ab02943b180c10eba006c3bb80110786070437382770c7a0dc402a40c1814a1d8c008822f00361ddc1828541038a193c0818645017f13542ab40b395e21a0c5e888890749029600d8ced0eed015612183de80a3090c050403f85862be430a89a2803701443b0801b135a00fa028c03f0c1e00440288625113a3294090847f094a2dac23a84730ece262c218876f0be2085c1b6886e80a3004402880550ec61964003822f0e7a12e4071839905d6026e1238aec80ab014400d803f0c9a1de44ab873d049e088c53c822680a31884325854d0ec500fe3b9803f003600443bc80ef0ede10443b387c90ec6149429a81770f922a7c21c8985009e0a441a285bb13b5013e5118a430d3100fe3b980110122006c315822f026a092c4fc84010c9611fc3b18123007e1d8415685f7009e1d9c0fd86a70a35013e1478a5f095609bc2ba808f15c500fe04882cb0bda104c1ea8726803700443ae801b08d21dca00dc03f000e1d7439e8b0f0ec2055c3ae803f000e1cf45878761055a2e2400887c90ef215b402780510ece015452384b300360194102822f0aba026c332863b0fce0a7c0c4807708120dcc078823d04c21c5406185f905d2049c06b409b8eba00fc003873d161e1d841568b8900221f243bc856d009e006c325822f05de061c01f80070eba1cf4587876100221f243bc856d055a2e240288767040a013c3b784170b6e019411c8285057e2b742194055807e1f243bc8011045e006c003873d0eba2c3c3b082ad171201443b38065040a15b4027876f0aba28e40fc809b06c62ec425680b30c920dc4177814d0dba0a5c02a409b845e02e4095863b075e15b4117855d0bf20304177862701361b7200dc03f000e1cf43ae8b0f0ec20ab45c480510ece019400882050f921de42b6804f0ede08bc00d8333014a291c05f88ad0c4902fe3328a39053e07e411c40b38cca0a7c11c40a5855a18d41df8d5b096618a423f83d514de0e541b18bb113d61dd4443808b85162ee45d7401b802208bc22e801b095a13345d88a4706c60e5a028c0110f921de42b6804f12ee1dba027c0110f921de411780070eba1cf458787610622183c027876706822c14028864b0c6e02fa028c341000e0ccc1ff8a7d13420e0a027c20500ca116c1b685d9072e291a01fc75d0ec607343b0804f00a200443ae82df04ee157c0e086e7048600fc02c850c80a31d8c0e68761055a1cf415f82bd0eba183c0458773171204c417d86c50cee044c07a89d5022a0294028408b802211a2027c2ad0c1e0c142488a390ef2028c15181f9057e013c16f873d00c31f9c07b8a3903a20e841e5809f00c22acc31884870692031a027c0110772308c3b9820502621d9a008c04f00221d8c0598777000e1cf458787610f921de40ae80a30c7e28e410381d70b1a04d43b9897f0115075e15686230c4e192c23f85f703b1062614f80710b4618e4132415d83ae0624008876301661ddc3e487790cca02840ae85ff05de0bb43b7814d016e291c34085da82bb192432285cd02ba0d5432541d780221d8c3e487790cca0402045c08b1281062600887630f921de433284c50142040612182ec8117143c42682ad1712079c0808347053a17cc218846d0fce062407f80fb0cc21dac36a808a83130e8c5e482cf0dae022a080c50f181e10cc2cb8730809f00443b1875d051e080c579822511022ddc3458675056a32d40038319125e05c402783d9020105f6325824a82431ddc3128623194a12541c78c5d19b902ce09080110ec60bd405986190bd60af2090c0b313ae1d8405980110ec6001c39e817d0ede04840c481d70c3a1864578848d0bd6181c31a84a90b3a24ac07881e50eba0b7420e81910cfe0c6a0f2c8530406221c1f4828f10160294112418980221d8c003873d02fa1dbc09087790ec204f416e875d03ca1dcc16580e301b61c5428f8247031215e20f2c8530166143c29780ed15ee0d1c0f28613128d079605986170a9612142dc876a83130784185818883af00443b187c901661d9c67e8ac513fa) (ReplayFast.packedGroup 6 0x1bf46ab80a080eb011424484a90dee02241338baf00ea01dc27540eb8e86004463a80ad93161ef203bc4890f92262c264407580b20044022800705ea1d0c04a8b450dfa34ec30784e713ce0074114872f00f234040b180a10292014c25183d5006501664708045839201643dd8011008a02542cf83ed19e2161c38e4045808a01d431f8311105227643ef8bd117c22e3403b404584820164022801d02fa03cc438407580b2011400e80ad00ea1eec048822f0bf607ec16580eb01a2061608e81ec81d707ec26f813f031101d6022801d00b2024403a8789051e02b40fd80eb0b6e17842c684de81d708bc0ab80ea80eb01d40c781850fc1063e02c80ad03f604fa03ac05900ea02b20c2c045003a08bc02c80ad01221c942fd8429031d02b6022801d00b202b40c2817d82fa20a20c2c1850f1203cc4a841858fee0164022801d045e06143fb8059042a02b404883f908d200042d488290b1a119c0798bd1091e1872056c7f7008a00741178059015a1e241ff81858aca026c00040ad8622061428480ad008a007402c801107da15b43f04185830a0162056c059015a06161208c21103502b602c8091062214242d28bc10a8901d627784e480b32094188807500b21e2400880ad1052111412040ad8e9e011400e8229012a1c74656848b00f2057c37e8cdb0159057e12188f6815b14cc3f04059904a01d43a7815f030a143c00880950e3a32b402c80791a0200cc5e180ac82bf01d43a7818500ea1d3c0af855d00221c74656807900b2340401980ad07ae0d6a0c7c55d0e39061602281e50039057e022801d0022157465682290e3a01e42da8d01025e1bf40c58163029215c203ac82500ea20a40af804502e30074265801082bf20a4120815f033a2ebc1568b8910d6079c0c7415f8246270c49e4075904a01d412040f385ea0902022c0450c1e05c4120409d89260042022c0111052064c0228789093e027403e85bd0b6a0a5c0b7890e813b20a40c98311093e057c3dd8185013a025402287890ae208fc27180f2813b027418a4193905218ac18880110cb2064a0c2c829030a0a1c41281f7050a081c2de87e1013a0c5c50081130585081e271862683ef220c4144185850a20a4188862b0496120c2d186590f2103ce17682f3030a0a5c00885ab028e03ca090c0b70c1901160e48044821b087c08d40458f7604343158011104a07ac143882906220a3c5c889c51622064c0228659110627041c5410d8c5620a4188812080eb043417a8074821b043417a85eb12a5043617a8c131402001c15d8b8903ee1824103861d091e0f1c086420783ce07ac1c241f79826186c30c859b0a5211ac24741c389a20072056c2970b55002e3aa83ff062202b43c7800b09d613c40b981c3060a007400183a102ee24cc28a8a23067635320e1c3ff09e213ac0b9878f06221a641ff817705122db400e822f0845002e3aa80ad0f1e11fc2438489002220fc04a81b70016082435e8c810e1e070c5f8400b86220c142488301003a002c1d0812b02ee1452056c3ff062208640fb8481090e1224574883f0f820a6c00e83a102560eac05641f784ee1c5c16f8219062213ac278817303220c9c182801d09c22a7c1d0860f161e1f040568ad7075506fe0518491077a0042052c10b0149019e00881bf00cd060e1888605030507d60b1801083db091c17941e5845200420ecc16b002105960b2801083af084c2c541cd800620ca0c1c1830021072e24c8010838301f400841b987e600420d9c1490021057631987da829703e4410406786220424033810280f70d2c1a0814b02b900b6016816308e601ec251419f8f62334c3ed418b852e09720c4c4ef0fc1061e0fa877e82e31f246b88828829b1dfc003878881c3038400841318c4a125426386228257077c6ba8bbe818f1374063842f0c49049e08f82ad057e2e2409886f303ce02bc085830f022f0b2408b406b83c621aa00ec12b029a01ac00e8658820f1c341d185cb14ad01ae49387c700d61e540938847055a217c083414d824e211c125884100d61e5449389ad0f8d049e49387c700d61e54116812680d701ac42389270f8e08b4438413d86ae158a035c06b012e004442f81b9079a142a04bc095002101a622d821700d101ae04b8847027a21040358010827b025c4238011029a196409e415d83ce0ab4089866f0cc20e8c36d86ad0bee212c51c86cd06ce0d7c1054153855a2e24582897903ce19bc607858f0b2e1b340f9414f868229f44d58b0503ce044c3308675009a067c110877112790536415814f10060d044d5803d0299053e032814d85be249c3e38a3903f210ea0a5c52d015d025e30784e1012e00243ee4097924e1f1c1168be1012e30445c68bd10fbe31ba09ec3f10c4904860908010825709ec3ad412983720042093c0b31055048612586590395041e49387c7057e120c4ce40ef83960042035ccf100d5035e0df8010818f126c2ed40c186220b7c455877c817f16ec01040af84de1182056c569014b1ae42f2409b86722a140944077812e15ba02ac2ed05de090c0a7814b0142159c14b807704c90046008876c803709dc22f401180aa006c04d82330ec618ac3b08777002202943b9898912ae02fc3ae80ef0e7a05dc3b784110ece012c4b889d51aea180414880ad14ea2c341c1802303ed02963028b310b2a)))) (q (q (q (ReplayFast.packedGroup 6 0x8a2005c309001602560e5862680170bf43108c390f82183c0a480030eaa20940db882f0622005417d86c50dae02543c782df0abe06fc248800b0fce017c3fe80f108b604e204ac30905fa18840a480030eaa20940db882f12660dac18587fd08b6025438780df00f208bc0ec81f5064a081c17c430b9942002a184c2fd0eaa06dc30f84e309662fc4183c1b304f20044248825905e1076e07c898b12fa13fa052cc390f821ff41ff80af0149015e22b81c303b500ce02b8032860b075c1ff8985067613ac0cd84af009d0bb60ce82ed03a2152409142d7820205f42ab80a103760cb20bdc19d035e04141344175957205d40bd82d7074212fc0fe876a810f021c55c81148603145c0a180a085eb06ec0504189854605aa0bec17d05e904060c481008243063c09042fd8c46189465284e303962fc217cc1b317e202dc12f42f582860bba175c07301410b760e181d085b7001c04742bb80ee1f4a0ebc04b135504b6091818f03ae04b2038c07107b609920abc07901be076209ec793100220fc09e815710b20b6a0abc0910f2620042b581b110661d6441480f913fa0d8c05c85c5024504f641f8793100207e409e883302ae083415d82db8f8a006c167c2c30fb5055e3ac80f9059e057209ec20d107e04f40ab815c859f26fc4c487c48593109c3928334827b04f403442c380a621c215dc53701a61e020abc1570f8a0b645d382cc82c3058437342af80e601e424885790f02051c28b42a787820d3214ec07706f50a6e400883f16d620a20f2c1c3020a0792145c8530f2505ae0b7816b0141003e0078a64850f053c0d7427b867a15ba13cc073002104c63ed88af026109d6113807303b10956008825505e1099e0a3876484a701e4019421f840e087a124c173073d08fe0a383ac847b051c2d9422f80b6037c09d422d861e1f9a110c1630441018e031840d00e6030a114c1c104c9089e07280dd0ec908860f2841503a1087e0e58a6482cf037c06c87648023059c008416982d200420d6c1ad002106f60de80108437127c0084213893a0042104c497002106a60d48010835706ac008407380e6004203cc0790021037e06f801081cb039400841bb837600420dac1b5002106de0db801081b3036400840dd81ba0042103c4a1002105160a280108287050c008415582aa00420a3c147002107de315865883db18ac2e9401d8c9200720f2c64100390746322801c835f190c00e419d8c8e00720cbc4d50039064e327801c831f0d8400e4189861600720bec30d003905be184801c82d70c1c00e416389ae00720afc4d90039054e1b8801c829f0c1400e41498c9a0072091c22f003904162ff801c809f013c30040ed8a1e03b207dc48d096903ce1f183b281d7106410d40d3812212da065c053035d02d624a83c8812b085c08240458f920112047c0450fa1022e21b836e811305bc0084077800e0112029c2b700a601dc03ec045000e01d426d407780a6004415b811100ee01cc0da809518aa01f41d885870d2a0a1c06f801d0116032a03ec01100ee06d4039805318aa0c44044807c811701d424f4089856e00440298075099501ee325801c80ef044403d8077041101ee0088053062201ec0a481430142057c03ec01d0b4e08fa03dc1110111014e00882f5056e025403d8cbf00a601f404780d3011602d2069c095028e050c3c080a100f2090c0c5408f812a32fc039805f0a7606d414f8163018605241e78b0280fb0adc67282f5051e014c008807b012a32fc047879f160601f4279816a811f0adc17a80530022022e03a83f280a7004404a82f507620eec2c3878100f202dc03d85b30286062c04581b5197e014c15b831105c23322045c07b0412044403b407b85ea18ca03ac0eb008a01d4045807b09da065c003843114721f9c63481d104921a2a03dc075011600b40758045002203cc003831108fe1204243817d055a079c0f581ef029e054c296852b085a24f4057807b087e28e43f380fb089a023c2b786db0d62034c1b3854f041503ae435807480b32a7c15f897919ea0e92016c059008a001c3ac808b00ea004418882330a12007404a822901d6057c65f87810dfa01e40168d0102d6052413480a108fe128c02984eb079e0f541ff880108b61122045c04500ea004402c8007062212b404587590466142400e80eb812a08a4301815f197e1e04332830d0dfa01e4029816319920ba40c582e0811701d40c4808a8197057c29d80ea811701140ef80f30c56004418880cb02fa11fc091824901160fa20bec09502be05f2065c2ad03be054c5c4808b019624f4296886a81970ab41d183e907d6199c34982490df6106c24084c90282032a045c26f011506261578ccf147105f624182f9045203ac38780df0a7501d603a801081e71f2400e407580ea01140038743050e007404a82290e5d03ae0508665112102261778077850e199400e407580b21f1402280070e86037c03c8287003a057c37e8d3b0a66316202cc60f008a001c02c82f500221d0c04a8b4501121cbc03c80771a0208ec03a8b3f067208cc00e858302be014c0504089891203aa03bc05905ea011424484b50f82004400387430b421ed41fb83130b3212aa03ac0590022011400382f50e8602545a2848908f603ac39780791a0201d403c81230e6e1134278831919820fd4142801d02be) (ReplayFast.packedGroup 6 0x164076802d0222183c1728277012e0a64039826504ba02dc2d683db07a200443f7823e81930a9408b819b080a300c0648118822f0c3c0d440ed8016016401f802d062203b41f3859502a21eea076c00b00b203b408ac1eb0227165447e40ed805a03b43a781b70f12053c2af40ed801601640168311007e122450a859502a10166016803f00b2045404b8299174e014615081bb00a1011e53c82b1153e15bc1878c15154100f64ab8758802f1e4c16c8829039e09dc08f8017041a148411b803d040a277c0898800802f047c54f82b10a1e213402380f501da005c2c7801f14ee15ba08ac02d01f7052407d40f58196066c18781168197045407a830f0cce042c202821d0ee1016601f800b01961f14414813b0eb20164093413b805a002c06587c5026226b43c94131836e1f142af816b147207e427c40cb8276002c0b080cb135a1eea065c02d0292032c0bd81cb040e04c4534417b805a052431240cb801600b40a480ca826305ec0984161805a05240b0813a82f7053c0164161807e00b442985b7029e05ec177413b805a00fc005813b0292058426e8ca50c4a06260e587e082c3052426e8ca50c4a072c227812714d104ee016814903120b5a032c065040a058409d429b83560bd20b0cc090dc20582117c2d9045e0a8c370816b03560caa117c329065e06ec0b541a991da0fa20c4c1b705be052419581890e2d045e08f811682d3025c0a2c145047a1a520a2c0790a6500b601682a7007e01d458780ea825f048c212816306da1152075c097045d03360d4814502c900b6047800b007e0a9c01680cd03461ec2023c34112fe03ac4d5858f0b2e011c2b7411386820ffc07589ab06fa011c1b58a230dae1dc413540cd8432049a016c03f001600b41538745161e1ec43a280cd012e059a066c74504320ab45c480cd0f96025c089876500f204bc2998a65043e05a2089c23d053503361a08a7d160a03ac4d581e70226278c3b88673019900b616e82db007e0b9c3ac82a705ba2c3c01641b5812e1e0406c81b500a20a62173c03f001621f404742dd85ba1f6a170c26504be01cc03c819918f10a562ca886917ae14c42378023069a0a541fd819b032a084610885e484f70ffc2ca886909e22f5c237819b032a09ea16ec03f011e12240058a150b2a0fba153c2a70efe00fc6a18074829b12cc0a642d78c46207c31242a7854e0b6c00582ab054d0ae631286230396131a02cc1eb13462a8424380588557044417389ad13790a9e15382ab19ad08be16580dd045d0aae13682a7854e01d401f42a78e8a002c13689ad0f610a6e10f81b505d505a60d98168852b21a4278846f054e2f5a0dac1b5053104de5ac8136851f00b40c3428d84f22a940ec427d8326065c27b829481ab064c06a4275820a0b720f8c27702e107464198457100207c4414417181ae0cb2098c123031e06ba01fc07b007d040606b81930246053c1968557032e074203dc193029e0404220832d00f60bb207dc14f05ad00de0c9814f006d00fe0b8800b007e03ec047827502620b0c58787c482632c3c0984275800e033c2ca8c8d0c5e0a640de829f00c504c62ca8131191a1ed4113c12902fa040414b80a100e6103450141318b2a014c14740fb8262002c07d81a3812e089c16540fb8b2a023c3d886a5129203ec60781e703de14ac216816f18261c120b7c2b90c2617ca0a6c4e31551032e0f5827c807f00fc0b7814d0e7d00fe0b7800b007e032c04740cf89b61d62065c00709b605740658743053201cc0de81a3012e09e40ec80cf045f03942e841a3800e136c0ae859508fe068c1ba828c83472dac3a4403f82e21f6c005803f011e1ec42ca815108fe068c0d681bd045d068e04b8275053105460a8861c807f002c0f5803f011d05be0b781a302e21e4a0d1c1a302de05c413687c483e72004005834108fe06e414d85730b2e07ca0d1c16f0262014c4a8416f811e05bc00581a30fda09b43078ce50efa0a3e15581e703de187430c848d0c0e1c120d1c26d03450a3614785950bca17845eb846f0c2e0d1c2f58609110e12a4375870b080e172c601828c845f040405041a382de068c00580cb045e037c06c80970e5d08be005816f019604a469e845d001605bc06581290412084c53482e1045e025c11e872e834709b40d14299820205f405041a38016032c0d187b482df05bc14c42eb83b204040be82ea85331ec4136c0e1059505465eb861708de0d1c304815082df1dfc094800b03d6183c155826d08fe03ca06ac2770b9d01c606b819302dd002e06a800a80a301cc0ec81f50366051c251855300e20142063c0df01b20e4a028c2470725002e3eb80c7001620fc412848918721f044a485410b1a1e3c1e18277037606ac028825e82df0cbc195816f0aad031e06a88250fae035c063800b107e30e43e082298212040c2ab83230283050c12a40c7818e035661c82c30f81031e3eb80d7104a1f5c2e1800b107e30e43e080c7065a0a8414c8300818f0c74081407b832e155a005c00b0fae30e403a800b0fae011403d80c6814b16042bf85228017002c61c88710f81002e4128c390f820bf43108149001621ac54f824f000620bc188860f05f61b1436086770d2205045388c770f1e09dc2d1813917e210940e581b308fa189c256858d060e02940c883750236300406a41398966)) (q (ReplayFast.packedGroup 6 0x32205ac62700a1025601c8083001607bc0f380cb0051020e47e800a80cb171c5fe4051802e20a40a8805100ca00e2019c491060600ca032c017105200a401680030016165412082ad00ca02bc5c4811303ce03d2028c05100d3005c1204051802e0144414403f835606ec2ab84910142090c08c82608073005c3a78069001600a40168311002e06dc01f80030f7626b43c4845305be157c13881f906ea124401c8073017603a2034c029005a005c3a781b70006208401f87bb016e1e2413b82df0abe0e8404f8a3903f201a43fb89b700520ffc005838113560dac19e843c807f005c01f82ca80cb00b43028029001616541ff8377015e0d4409580bf0bbd014600581eb005a1814014800b0b2a05dc5508351088e29ec4f34047831a199a00bc02d0052043c0228051008e005c00fc01f1312344a00fc9cb1a85005e09d8017003e00b40148003049e1ef4005802d0052011c3be82b104ee007c54f81390b460194534858d039606cc212847d021612b40ac404d812e013439740658272168c04a8a68802f00a40058047003e043c3c981270f8a272c00b8ba680a306043ed404d828e145c0398140808f00b40058029003e2d0454f824f02ee088c0fe804d056a011a026c1fd0052002c33686670ee2111a00fc02d008a04ec041801f0efe327c27d401f810604ec00f873f13121d0a00fc13b01060304028877d04ee06dc2af849100be01cc06183f5005a002c01483a1037e0ac454f84a90cea01941a0838312f2007c0264065805a00a4001800b008a09c43be87bd00ca1ed2041c0b5005a01140148083030307dc15c4083827602d4005802901062d041588a9f031206040c6c1fd05660b420c4c1b7018a106c218847f02ae025c4ab872e810700a4016800b0e86000c6758083042e1d4209dc18d001607bc014802d153e0ac4087804510e2062409d8b050a56152a0c6c00b005200b454f82b1021e01145508979074a11ec1a589130d960bec160418b836e06c205ac10f005a01143ed8759016a043c014802d034e01143ed8009016e1e4a0b3c0a319dd05060dd81f4821f00b430280291856002a07bc1410aad00ce039827905d2062a014c00b01ee00a404780d7005a00cc414810f10c611fc4d687bb012e10ac0c640f780521e2404780d701ee2c3c0d887ba81ef00a43a781670f7603dc0e9800a831b07640b280790319074e1568b8910d6079c0e8c0af049a08b20b3c029039103de01480f7021e20a207bc0290067082c0474029805a03dc0148129006600b402287db0436059a014c00b005200b401984fb0432011415541cf81ca0b2a019c033005a03de302800b005234ac022859512a6218c57b848515f203da0b6c0790e5d03de64b802d00161ad45a18500806700a401980b7935a002a019c033041602d64ab87c480a30384166403381ae00a410c80330f8a0b9431085c28067033c105800b00522d04157805115ee02d423f81b9041207cc5b480b7002a08f419c853d174e00cc34a40b5801603dc64680b480a30abc0168029001605dc4998b410b1a014405a80f7037202dc13140f7805a00a40bb8933008a03dc043c757010d03de06b800b01e203dc07c81d110660e1c213816d055e03940ec40518b1e165c1a0804b0da627541c185dd08062c34028866703b9059e04b806182ce0582014c02d0016073c02280290f620ab45c486f3181e08741a38204805300b401480d7039e0114005859510c611fc030877d0353040c0a6c2a10aae050c248825480c3002c0148595005a218c24684850c0a254c06b80450786074a014c0d700521e4c10d8273060e0532014c02d01ae073c0228029036206a2014c1cf019e08fc005802d04ee035c0f68b69068e0d2c1088621043600a411b80a300c2268a108c7c5040b228410241ed83da086c10887c4847f002c23f823703da087211bc0d70f8a09cc1838afc843b00b400588fd055a1d5c47241ed83da084615686f2839f073c01680450345073e0168045056e073c302800b12a616544318485091a074e17b800b005a1b1436386a90a0214445508b530b7615f401181d2839f073c105c21b0791073e016879313962e9c3ab84a70ab902d640081cf0c4202d424d84dd11a908165378189134507b62c682730f89073e1e4880083630b7c13b835d0abd06a60e2877d0f8a22cc14941898016079c0c0c02d07421daa0bfc02d0016143c2df884d054905ee2018382804f0a44013416d8f020b141238579002a14f4179832108f205fa0b0c1d902ca01e41334151988200b20a4c12901e504ee016860b030103261038188814b028412182f081330fa41d186610d5e082c6514069840a06c42ad8099050207b2032c8b30ac6116c034803100c9016629180a5036209fc0f64047808e06541ce405196a2288a01fc0e10e9d00b601f800b00b200b4064813b0c1e014209dc0dd01ca21f408bc0970e390146028829881db053c2bc40c9807e0164064800b0b2a03b415487ba81db002c01f802d00b203b4064859506220f9c08b83ff04d609ea08ac1950229045e2ca8151052904560cd84e904210326076800b00b200b401f8117022a1654089814f03de079c06483270322032e05780ca81930c4414285570bc205b413782ad0191045e01680ed022e06ac0dd831f0142044417285b5048604660aa82f0822f) (ReplayFast.packedGroup 6 0x23c11987b08053000c1ba80d7062208640008277017e03a4014802103de00b608187e0804308240d5401980b2066a001c01900060244111821b03ea0f5439382ca8033008400c8187000609b4047800702ba144c4704021800600640df8b0f011e024401e815c80070064001802100ea1ec410a821b0f960ffc3bf8091026a07d423f821f130a13ac09681df0116010a010c01900ea023c04887db030e06fc01e4019800603ec0108019000600e40e4806512ae1e4c400875917d600b201ec0cb01760ce42c6803c807300e40c481230122032c19c8732807b12244ff8a088073034c0c481230122066c09f80bf0fc221d408b40219312006600180fb0042000c01e80390f26006440083ff10520c4404f898509d6077c4c58043805a013c02183a706d61b64264409f88fe02845fc809e814311fc016809f8eb206dc04f4019807a20a400c8833131620cc5fc8759036e11fc04fc157036e053c07b81b48033062404881810a4605fc0c781f9137e03c409781e10032027604180b48073000c010803d007202742a08085862204242448783029e26140c88084813b150404b81810c59021607b81028073000c010831102461e2404287f707fe02745f5874f036e00e44c284eb071a12b40a7801d0b6e276c1448538813b0ffc188802d0e9e06dc01c898509d605cc45c804e807311fc04e402d87fe012c5218b39005a00e2042c021000600f40c48789024601bc042874f013e053c04b82ef08ee051c251813b0e39027e0db8157013e036408b409f836e05940ec8269038201cc0b5809f031e054c3f080cd0141027e091801c810b208415680910462052c5068bd303f202e41b1873b109e077c20f866c80df025c0c0403d8f8a1eec24480ad0f761df42448311086e00f43da898507fe08ec275817300de0444027c04306d61b6c36b86a3020e02140d0404392ca3284021804f034207fc6a4869a80df1ed43be87bb047e090c3a18379005a0c1201ec0ed030100860018021007a02a404f806f106604c40ed87588153048c0a981b0813f1f143de848913020ce40f9403d807a027c092858d04320c444eb813100521d641ff810b015e179408f86b8813f06fc10c809106ea148c0a9802900df0a6c1e1403d82461f1401e82410f6900f60bf81f9000216340f78a09025e17ac51340218f760ab40018021037e048c048803d0fee0dbc09280a90b1a16dc05e403d9042006c4cd874e80430ab409180010b1a02fc07487e102c600843fb83ff0bbe16dc0a7801c804305fc4da812e8007000c0ee80208007008400181350436189c31180910446071c1ea872703da0c941634003804204d4010800303ea11fc0488973016d000e3dd813500060c440cd87f707fe04ac10a878902ee189c23f898509d612c430780c9009e15cc0248447078a0812010c021011e00f4028c2330fb500f60478605141216340008233030d0086010808100ca0732010c02100de014401e88290b1a085c188824f00b22a7c40083ff04d6177c2f285bb013e026c3c9409f83ae12f41e3830480df0084028803d0122066c0008801016e1e4c19c81d680a30144032c091024d01460e4802181ce08b403781f7086e039c0cd80210f8a20040928793105206dc15781a7153e04ac0bb8051077e019457f89db0ca615d4102406582ce1242028c4a31606055c0088015028e1a52010c1250c0a01940c187f70f120ddc1a8812b07fe05dc028802080cb0494188809f00c907de07381f7045b163405f80e903c2218c24487e083ef066c0fb812584ee08b410840e781ce01be037808103060732032c7bb0f8a1ed43be8b490c0a049417b86c50d861b2c36b836b1942095c342806508f5039e212821701cd04963dd81250f8906ae0d98307014b06ec0d5849101490166048818900b1092e04881bf00b20512121c7430f6a290c3be422d805e09920fbc2e5034e08b20eec1f703b906c610781b083c302fc0748b02823b078408e8259002109061ff809b837e024404d423f8efa1d0c0eb87b48137000404d80ca846f06cc008422d807e170a112c07903b1002e378800a827b0b240054029805204f2077c0ef0015026e04d800a844717b400540d181a2002a10ec5d50015006e00d800a80ff00a403f421b8826002a09ac13500150856234800a84230f4c005420580520eaa100c577001507ee4d2800a83eb120c00541f38aca002a069c0d3001507be2f4800a83db179c00540e781ce002a0f5c02904a1071e0e3800a83cf0d6400541dd8496002a0eac5c90015074e392800a837f085400541b18b12002a000c00100150246048800a8337137c005418983f6002a0c0c507001505fe1c8800a82b3140c005413f827e002a0a8c1d500150516510800a828315ec005413b876a002a09ccc5b0015049e4dc800a823300a42c9411380521a1a087c0290a3103d64f9800a81d313f400540cb8a86002a060c357001502fe277800a817714fc00540b78a8a002a05ac5470015026628f800a812b1474005408386a6002a034c56b001501462dd85910bbd00e61b58a230dae066c37c8200805b07fc14482248053149c005401780860dfa005c017011e002c01489ad00d100a6016800b007200a400b878913121eec02880af0622093c0bf82ad1712020c04a81e703360262028c58d00a2005c04b80b5028a))) (q (q (ReplayFast.packedGroup 6 0x16dc1778269003a17d40fd80210c2d000e008895700061f14008801b004b003c3c940038002000c008802b01ae0c4442985b7004e009402c819301ae005c0a78032804b0094000403384fa0672015c0d70622006c016877c8023000c008801f00f6009e49980008023009c0018011000200ac3c94011855e0042013c003004e000410c802b85ca24cc03840278006009c015402d80b21e22013c0d7062201643c48027000100ae00180010efa009e06b8c41009d000e00189570002000c00d80270f8a29043c94027836e009c1888059012e005c063804d0182016c12940278002006c3c4802594821eea003c0a30531000e003800300322c8a010c5eb110100360068099039e0cda00cc00d039e002c09340038002001c1ba80030eb21f1415782ad00221e4c14582bf03d2078c2e0811f14f20462008c00100d209dc2a885b502b608e43d3805d067e1e02001c0070912000c1888059143a00fa001c001000e0044172877d10a6000c0dd803f092207bc51e81aa8007170c00c81ef0006128c1ee8265034e0a8414c401989120c4423388e112920bdc38385750119004613b8015000201a401e85f5000a06cc0084007839200043dd800f0f1201a413b8015000e128c23b801185e6145c0cc87a6800f005400385f50022001200ac069017e0272008c1b303560bbc01f8032801f2904000400780d204fc06580bb010606ac3f04005812a3122001c5c3029a0c9c24880730aaa09e2000c00301de001c00280010246024416585fb01c6036c19a81850029000600080070006001403d8cd6801b03741654001800e2c3c0018007000a00340548089000206fc04880cb07ae048c09f800f041221d400883b701ca0892008c0010122083408e400d832608ba002c003000a20a402880d7001a08240dc81e1038e0752006c2af029a08dc0f08264800b001c0068003000a09b466b4005839200440c48d4312ae0c4415b82cb039e037400c80050e9100660bb808701f2014c04b86fe80230724048813f0176032c1eb8339002200640a8401180422314482400d800e262404782330345001e0018007001a009c008802b059e00b40478025011e21c40cf87cb007205243a240398462012c03581d100762754328402d85861dfa015c2cf00560624047809100ae00b4094802510e2067c079402d811e02cc012871911dd00ae3bf8ce510e100460068010804f003400187bb002200bc09480170412084c0f7812114d1005e04b8d3d02ae0364397401180060402006c00700060034008808f007201143ed8871033e1f2c3bf82ad0c0a005c07984fb00962fe415f8b5113aa31dc37c8acc802f0644094897109f500460038003001a005c00880670f26200406b8311055e009c3ac806103aa06e2013c2ad00960af4118806b13aa2b6a008c0170006035c188800d000e20a43c487f70c0a010c008802b074208c40888177055a28e43f381fd01fe00b4013402b8c0a02444108459042e00aa016c6050226199c2f980c5084200b40f5856f009205ea013c67d0d3a0e8c0d2804908060a4401380b10b3201b2015c9f70fce011c07880df026600ac05b4047884e025c19a402d8b32218c04b847f02ae1c72008c78901ae0b943a7823100d600b40084017801a001c3e287b50efa1eec1888005800a011c17b86c7031a005c031866901fa0b4a023c60516622f4457883a908f6005c0c6866f021e152a00bc34311890016302806505ee1b1436b836b002e011c002854b0dc6044a032c605166205dc30c8bd115e20e9423d86d706d618c400b85d7070201244f3844d02f20b4c15a817480c70acc15a8668802f0d0c00b40538096275402982f70d8a1b5c1b58b3716660d0c20183890ccd014e3028b310c322f4457883a50dae0dac31885d71665003600380030312003401c804510e2067c03787d30886052427d40298412084c534400d800e000c006802900a620a406b831100de01fc3408061855e055c11b81d901b21e04123820080a7035c188805300b304240d440538336010e05f80e900421f82014c7c50c0a1df43dd831106ea01bc3de8b3100520bdc36286c70d961b5c1b48bb10976130423d85b10b2216ec2f04029927216340cd400d8006001c172800d0052033c156831100de266c03f402981ae0c442e1806f04521d3c5fc882080230c9c2ab80f702860824109857105e100360c48743088601bc3de40078006001c0068029008602a404481bf0022016410481b903c20482008c05301520224161801080b302440ab81448023004404740538152022409187b502fa0a6414b807314060fd404d4043805200340038003011e00bc0ae80a9011221c40298010805f0d3c3d8400d800e000c014800d0252023c11987db0f6200460cf8010801b00a40478007037e000c14e815d05c61ec40cf8011035a0224107800c8023040c14b8143002200bc12d82108053000c0038028805b12443f38631014609bc187402981ae0c4413b8125017e03a401081ef005a0782003c003008600a4113809700b2001c156815d037e018446f874480c30ab404782bd057604e4435898b082e05ba02cc1230122070c1b6813d08c5001e04787b1000e089c3a1404f832609dc0f8806302d5010e0018029008a067c02181290aba0182021c1bf01220a7427d84430fa6074c12580008073) (ReplayFast.packedGroup 5 0x1f6c24489490b1a0a64039829f04c9001e21a8339043900160018005000e0572002c00303ba03ba001c00f0006006407d8b230009000e00080190016214c10185b70012064c00180150035000e0c980030e92079400e40098002006400580030432004c0028035001200340a782cb0af2130c068874708ca1d3c0f38031177a1224008400d83ae0ce400680ca8037006c000819304060ff468b8285029e28ac086401d96ea1fe200dc751020a0a1a00cc0011266002a007c9570009002e00f80048013000c00280190fed00160008005001e07140048193000600d4005801b002600740e1810508b2112c2d785f9084a312405d857f03c9007600180fb000220043c983d91065006e0028009003a003a005c005001e0024010814f003600040c981710aae065c0ce85b710a6002a010c0010326000c3da801d0efa080c0a78275002a1ef200ec2df01a9005616a8000801f001406b803700130014000820b000e20a43ab84a6800f18142538000800b001407d80050012001c00d8025001e002e0db83110059001e0048005000e002c0008a410e7d002e000800700160a2c3c985c1040631cc118806b07c9002e001800f010a1e22003c277002a001c3ac801d04ca002c039816a803b16344eb874e800f0ffc13b821900060c44003816b014606ec03982650b1a02fc2f2826b003a103c35c80c3032a05e444a400784320c44005858d095602bc00e81df000e1ae200ec3ff177e0454275400b8af209dc132805500f2002c19880b6802b000c40080030622005402c87f68013000400280030f6a0ffc004801b0efa2db41018111062206dc00b847f09e20924275401b800209dc16f81b70abe05ac02f8073046a066412e40098002000c3da83ff0e8601043de80090efa08fc5b6804b040616141fe8b3900460bfa004c001000a041413b8009003607bc074822080370004132825f00e615240b581ae801300040028105000600d400481ef084a058c232844a8013000413b810500060b84132825f064201cc0e08549003a058c0af824514d1001600480050035002600085bf034e008401380090515009e00d802700420c440db8058804f00042df8bfd0f890086000801b062216fc013802107fe178c01589330256293c35c402b8156029c478811b0eb1009e00085bf04561f143a1860516622d8c11d824f1565008600181831001006e01087bb0316006a010c001000611941418080802b0a6c05281550b69000e00180fb002a006c0018005826a07d423f81cb040e10d419c80b701ea001200dc00112661e2200ac069000605040fa80150bea072c002401180021cfc0498853029e)) (q (ReplayFast.packedGroup 3 0x214c63985c1026d00260018009026a189c0b4821e8023000c0ee40098006067c3d88009001e21c2004c0110012002a008c001000631043ed400f80060524002400d80060a3a005c003011d001e0888005800a03ac001800500fa01dc047802f0a2621c2002c00d0002000c0058007000a03bc0cf8097053206f40398279001e058414681b3002600c40ac80b4801f000c077819f037a01cc2068279051a06cc060815907c20754532400b8016003600181a28017000c00280070f62023c14c800301de1f6c0de829f0205001e001808f0016061c00180068017000c002808f00060024003c1f508fe001c10f40098006) (q (ReplayFast.packedGroup 1 0x8f404b816d03a90006001800101dd000e001800b000200243bf87b1033e1f6c00780b28003000c00487b1001a000c0fa847f00221dfc000800b000e) (ReplayFast.packedGroup 0 0x20b2c0708004800300041618005000201d409480170052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479550 : (runProg 6 (evenMask 217) (s2479550,get4 s2479550 0) p2479550).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  intro h3 h10 h14 h22 h27 h28 h31 h33 h44 h52 h56 h58 h60 h64 h82 h89 h93 h94 h106 h120 h122 h125 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479550 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4112,(R u1 Z5 1),(R u1 Z5 1)⟩,Z924,Z2029,(R u121 Z3039 121)⟩,⟨(R Z296 u69 69),(R u71 Z1175 71),Z2330,Z3384⟩,⟨(R Z515 u3 3),(R u93 Z1581 93),Z2482,Z3757⟩,⟨(R u71 Z739 71),(R (R (R Z1843 u44 44) u52 52) u164 164),(R u101 Z2732 101),Z3986⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4132 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R (R Z992 u28 28) u52 52) u148 148),(R u57 Z2083 57),(R (R Z3205 u122 122) u125 125)⟩,⟨(R u71 (R Z333 u69 69) 71),Z1222,Z2375,Z3473⟩,⟨Z578,Z1639,(R u121 Z2525 121),(R Z3902 u22 22)⟩,⟨(R Z779 u14 14),(R u37 Z1876 37),Z2786,(R Z4007 u22 22)⟩⟩,⟨⟨⟨Z156,Z4157,Z156,Z156⟩,(R (R (R Z1044 u5 5) u22 22) u29 29),(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3258 u125 125)⟩,⟨(R u71 Z370 71),(R (R (R Z1313 u10 10) u58 58) u154 154),Z2401,Z3598⟩,⟨(R (R (R Z623 u5 5) u14 14) u29 29),Z1726,(R Z2590 u82 82),(R Z3941 u22 22)⟩,⟨Z801,(R u37 Z1906 37),(R u56 Z2813 56),Z4028⟩⟩,⟨⟨Z185,(R Z1126 u94 94),(R (R Z2272 u106 106) u124 124),Z3319⟩,⟨Z478,(R (R Z1442 u91 91) u124 124),Z2435,Z3665⟩,⟨Z696,(R Z1763 u106 106),Z2645,(R Z3962 u14 14)⟩,⟨(R (R Z859 u82 82) u89 89),Z1957,(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4116,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u27 Z935 27),Z2050,(R u57 Z3111 57)⟩,⟨(R u7 Z314 7),(R u56 Z1189 56),Z2341,Z3390⟩,⟨Z532,Z1589,Z2486,Z3810⟩,⟨(R u71 Z748 71),Z1856,(R u101 Z2745 101),(R Z3990 u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4138 u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1001,(R u121 Z2109 121),(R (R Z3210 u94 94) u122 122)⟩,⟨(R u7 Z341 7),(R Z1233 u120 120),(R Z2380 u106 106),Z3491⟩,⟨Z586,(R Z1654 u94 94),Z2548,Z3916⟩,⟨Z785,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2798,(R Z4011 u22 22)⟩⟩,⟨⟨Z160,Z1056,Z2214,(R Z3263 u125 125)⟩,⟨(R u1 Z402 1),(R (R (R Z1338 u82 82) u89 89) u122 122),Z2408,Z3603⟩,⟨(R u93 Z635 93),Z1730,Z2594,Z3948⟩,⟨Z806,(R u37 Z1911 37),Z2824,Z4066⟩⟩,⟨⟨Z190,(R u7 Z1135 7),(R u37 Z2278 37),Z3323⟩,⟨(R Z489 u106 106),(R u93 Z1487 93),Z2450,Z3689⟩,⟨(R Z703 u94 94),(R (R Z1788 u3 3) u33 33),Z2683,(R Z3969 u14 14)⟩,⟨Z878,(R u37 (R u7 Z1973 7) 37),(R u57 Z2924 57),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4120,(R u65 Z25 65),(R u65 Z25 65)⟩,Z956,(R Z2060 u120 120),Z3167⟩,⟨(R u71 Z319 71),(R u56 Z1201 56),(R Z2353 u14 14),Z3441⟩,⟨Z546,Z1606,(R u57 Z2493 57),Z3824⟩,⟨Z758,Z1865,(R u56 Z2755 56),Z3994⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4142,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1015,(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R (R (R (R Z3233 u31 31) u59 59) u64 64) u191 191)⟩,⟨(R Z360 u136 136),(R u57 Z1245 57),Z2385,Z3505⟩,⟨Z593,(R u101 (R u65 Z1692 65) 101),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3924⟩,⟨Z791,(R u101 Z1892 101),(R Z2802 u120 120),Z4019⟩⟩,⟨⟨(R Z164 u3 3),(R u93 Z1067 93),Z2220,Z3306⟩,⟨(R u65 Z422 65),(R (R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59) u155 155),Z2414,Z3635⟩,⟨(R Z647 u69 69),(R Z1737 u33 33),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3952⟩,⟨(R u1 Z814 1),(R u101 Z1934 101),(R Z2855 u120 120),(R Z4070 u106 106)⟩⟩,⟨⟨Z285,(R u71 Z1158 71),(R Z2299 u173 173),Z3328⟩,⟨Z493,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3701⟩,⟨(R u7 Z710 7),Z1814,(R (R Z2699 u120 120) u124 124),(R Z3973 u14 14)⟩,⟨(R Z885 u22 22),(R u101 (R u71 Z1999 71) 101),(R u57 Z2928 57),Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4128,(R u65 Z33 65),(R u65 Z33 65)⟩,Z970,(R u57 Z2070 57),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z327 71),Z1210,Z2365,Z3469⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),(R Z2511 u33 33),Z3868⟩,⟨Z775,Z1869,(R u56 Z2767 56),(R Z4002 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4151,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1019 u82 82),Z2183,Z3245⟩,⟨(R u71 Z366 71),Z1293,Z2392,Z3545⟩,⟨Z597,Z1712,Z2573,Z3936⟩,⟨Z797,(R u101 Z1899 101),(R u56 Z2807 56),Z4024⟩⟩,⟨⟨Z181,Z1112,Z2256,(R (R Z3315 u120 120) u124 124)⟩,⟨Z467,Z1431,Z2427,Z3647⟩,⟨Z683,Z1757,Z2641,Z3958⟩,⟨(R Z833 u145 145),(R u101 Z1938 101),(R u56 Z2863 56),Z4074⟩⟩,⟨⟨Z290,(R u71 Z1169 71),(R u101 Z2317 101),Z3359⟩,⟨(R u27 Z503 27),(R (R Z1522 u22 22) u29 29),Z2469,Z3753⟩,⟨(R u7 Z723 7),Z1822,(R u37 Z2714 37),(R Z3979 u14 14)⟩,⟨Z917,(R u56 Z2023 56),(R u121 Z2942 121),Z4106⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4113,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u27 Z926 27),(R u56 Z2030 56),(R (R Z3050 u91 91) u124 124)⟩,⟨(R u7 Z304 7),Z1177,Z2332,Z3385⟩,⟨Z520,(R u93 Z1582 93),Z2483,Z3769⟩,⟨(R u71 Z742 71),(R (R (R Z1844 u44 44) u52 52) u164 164),(R u101 Z2736 101),Z3987⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4133 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R (R Z994 u28 28) u52 52) u148 148),(R Z2086 u33 33),(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨Z334,Z1225,(R Z2376 u106 106),Z3475⟩,⟨Z579,Z1641,(R u121 Z2529 121),Z3904⟩,⟨(R Z780 u14 14),(R u37 Z1879 37),Z2788,(R (R Z4008 u22 22) u106 106)⟩⟩,⟨⟨⟨Z157,Z4160,Z157,Z157⟩,(R u93 Z1051 93),(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3259 u125 125)⟩,⟨Z386,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),Z2404,Z3599⟩,⟨(R u93 Z628 93),Z1727,(R (R Z2591 u82 82) u122 122),Z3942⟩,⟨Z802,(R u37 Z1907 37),(R u56 Z2815 56),Z4029⟩⟩,⟨⟨Z186,(R (R Z1127 u82 82) u94 94),(R (R Z2273 u106 106) u124 124),Z3320⟩,⟨Z480,(R (R Z1443 u91 91) u124 124),Z2437,Z3666⟩,⟨(R Z699 u94 94),Z1765,Z2646,(R Z3965 u14 14)⟩,⟨Z866,Z1958,(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4117,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z940 u3 3),Z2052,(R u57 Z3116 57)⟩,⟨(R u7 Z315 7),(R u56 Z1191 56),Z2343,Z3424⟩,⟨(R Z540 u91 91),(R u93 Z1594 93),Z2487,Z3820⟩,⟨(R u71 Z749 71),Z1858,(R Z2748 u125 125),Z3991⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4139 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1004,(R Z2112 u106 106),Z3211⟩,⟨(R u7 Z342 7),(R Z1234 u120 120),(R Z2381 u106 106),Z3495⟩,⟨Z588,(R Z1655 u94 94),Z2551,Z3919⟩,⟨Z787,(R u101 Z1889 101),Z2799,(R Z4012 u22 22)⟩⟩,⟨⟨Z161,(R u93 Z1058 93),Z2217,Z3293⟩,⟨(R (R Z410 u10 10) u137 137),(R (R (R (R Z1339 u82 82) u89 89) u94 94) u122 122),Z2409,Z3604⟩,⟨(R u93 Z637 93),Z1732,Z2610,Z3949⟩,⟨Z808,(R u37 Z1913 37),Z2832,Z4067⟩⟩,⟨⟨(R (R (R Z271 u5 5) u14 14) u22 22),(R u7 Z1139 7),(R u37 Z2281 37),Z3324⟩,⟨(R Z490 u106 106),(R (R u93 (R Z1494 u89 89) 93) u94 94),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3690⟩,⟨(R Z704 u94 94),(R (R Z1791 u3 3) u33 33),Z2689,(R Z3970 u14 14)⟩,⟨Z879,(R u37 (R u7 Z1974 7) 37),(R u57 Z2925 57),Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4121,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z964 u91 91),(R Z2061 u120 120),Z3168⟩,⟨(R u71 Z320 71),(R u56 Z1202 56),(R Z2354 u14 14),Z3443⟩,⟨Z551,Z1620,(R u57 Z2497 57),Z3825⟩,⟨Z764,Z1866,Z2758,Z3997⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4145,(R Z87 u82 82),(R Z87 u82 82)⟩,Z1016,(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R (R (R (R Z3234 u31 31) u59 59) u64 64) u191 191)⟩,⟨(R u71 Z361 71),(R u57 (R u27 Z1250 27) 57),Z2386,Z3506⟩,⟨Z594,(R u101 (R u65 Z1698 65) 101),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3926⟩,⟨Z794,(R u101 Z1895 101),(R Z2803 u120 120),Z4021⟩⟩,⟨⟨Z178,(R Z1072 u69 69),Z2221,(R (R Z3311 u120 120) u124 124)⟩,⟨(R u65 Z424 65),(R (R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59) u155 155),Z2415,Z3641⟩,⟨Z679,Z1750,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3953⟩,⟨(R u1 Z817 1),(R u101 Z1935 101),(R Z2856 u120 120),Z4071⟩⟩,⟨⟨Z287,(R u71 Z1161 71),(R u101 Z2304 101),Z3351⟩,⟨Z494,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z2462,Z3742⟩,⟨(R u7 Z714 7),Z1817,Z2700,(R Z3974 u14 14)⟩,⟨(R Z886 u22 22),(R u101 (R u71 Z2000 71) 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4103⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4129,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z971,(R u57 Z2074 57),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z328 71),Z1213,Z2369,Z3470⟩,⟨(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u121 Z2516 121),Z3896⟩,⟨Z776,Z1870,Z2770,(R Z4004 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4152,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1020 u82 82),Z2188,Z3246⟩,⟨(R u71 Z367 71),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2394,Z3546⟩,⟨Z598,Z1723,Z2579,Z3938⟩,⟨Z798,(R u101 Z1901 101),(R u56 Z2808 56),(R Z4025 u106 106)⟩⟩,⟨⟨Z182,Z1118,Z2258,(R (R Z3316 u120 120) u124 124)⟩,⟨Z469,Z1432,Z2430,Z3651⟩,⟨Z685,(R Z1759 u106 106),Z2642,Z3959⟩,⟨(R u65 Z849 65),(R u101 Z1939 101),(R u56 Z2869 56),Z4077⟩⟩,⟨⟨Z291,(R u71 Z1171 71),(R u101 Z2320 101),Z3373⟩,⟨(R u27 Z505 27),(R (R (R Z1524 u14 14) u22 22) u29 29),Z2472,Z3754⟩,⟨(R (R Z728 u31 31) u143 143),Z1831,(R u37 Z2716 37),(R Z3980 u22 22)⟩,⟨Z918,(R u56 Z2025 56),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u125 125),Z4107⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4114 u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u27 Z928 27),(R u56 Z2031 56),(R u57 Z3106 57)⟩,⟨(R u7 Z305 7),Z1182,Z2335,Z3386⟩,⟨Z523,(R u93 Z1583 93),Z2484,Z3773⟩,⟨(R u71 Z745 71),Z1845,(R u101 Z2738 101),Z3988⟩⟩,⟨⟨⟨(R (R Z61 u10 10) u130 130),(R Z4134 u106 106),(R (R Z61 u10 10) u130 130),(R (R Z61 u10 10) u130 130)⟩,(R (R (R Z995 u28 28) u52 52) u148 148),(R u121 Z2102 121),(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨(R u7 Z339 7),(R Z1230 u120 120),(R Z2377 u106 106),Z3488⟩,⟨Z580,Z1650,(R u121 Z2532 121),Z3910⟩,⟨(R Z781 u14 14),(R u37 Z1880 37),Z2796,(R Z4009 u22 22)⟩⟩,⟨⟨⟨Z158,Z4161,Z158,Z158⟩,Z1053,Z2198,(R Z3260 u125 125)⟩,⟨Z387,(R (R (R (R Z1336 u82 82) u89 89) u94 94) u122 122),Z2406,Z3601⟩,⟨Z629,Z1728,(R (R Z2592 u82 82) u122 122),Z3945⟩,⟨Z803,(R u37 Z1908 37),Z2817,Z4032⟩⟩,⟨⟨Z187,(R (R Z1128 u82 82) u94 94),(R (R Z2275 u106 106) u124 124),Z3321⟩,⟨Z483,(R (R Z1444 u91 91) u124 124),Z2439,Z3668⟩,⟨(R Z701 u94 94),Z1773,Z2676,(R Z3967 u14 14)⟩,⟨Z868,(R u37 (R u7 Z1962 7) 37),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),(R Z4086 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4118,(R u65 Z22 65),(R u65 Z22 65)⟩,Z947,Z2055,(R u57 Z3117 57)⟩,⟨(R u7 Z316 7),Z1199,Z2346,Z3425⟩,⟨(R Z543 u91 91),(R u93 Z1595 93),Z2488,Z3821⟩,⟨(R u71 Z751 71),Z1861,Z2753,Z3992⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4140,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1005,Z2122,Z3225⟩,⟨(R u7 Z343 7),(R u57 (R u27 Z1239 27) 57),Z2382,Z3500⟩,⟨Z591,(R Z1656 u94 94),Z2560,Z3920⟩,⟨Z788,(R u101 Z1890 101),(R Z2800 u120 120),(R Z4015 u22 22)⟩⟩,⟨⟨(R Z162 u3 3),(R u93 Z1060 93),Z2218,Z3294⟩,⟨(R u65 Z415 65),(R (R (R Z1340 u82 82) u94 94) u122 122),Z2411,Z3613⟩,⟨(R u93 Z641 93),(R Z1734 u33 33),Z2613,Z3950⟩,⟨Z809,(R u101 Z1932 101),Z2843,Z4068⟩⟩,⟨⟨(R (R (R Z272 u5 5) u14 14) u22 22),(R u7 Z1141 7),(R u37 Z2284 37),Z3325⟩,⟨(R Z491 u106 106),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3691⟩,⟨Z705,Z1799,(R (R Z2694 u120 120) u124 124),(R (R Z3971 u14 14) u106 106)⟩,⟨Z880,(R u101 (R u71 Z1988 71) 101),(R u57 Z2926 57),Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4122,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z968 u91 91),Z2064,Z3178⟩,⟨(R u71 Z321 71),(R Z1203 u22 22),Z2358,Z3446⟩,⟨(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),(R u57 Z2499 57),Z3854⟩,⟨Z765,Z1867,(R u56 Z2764 56),Z3998⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4147,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1017 u82 82),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R (R (R (R Z3236 u31 31) u59 59) u64 64) u191 191)⟩,⟨(R u71 Z362 71),(R u57 (R u27 Z1251 27) 57),Z2388,Z3522⟩,⟨Z595,(R u101 (R u65 Z1703 65) 101),(R (R Z2566 u58 58) u178 178),Z3928⟩,⟨Z795,(R u101 Z1896 101),(R Z2805 u120 120),Z4022⟩⟩,⟨⟨Z179,Z1105,Z2222,(R (R Z3312 u120 120) u124 124)⟩,⟨(R u65 Z431 65),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2418,Z3644⟩,⟨Z680,Z1751,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3954⟩,⟨(R u1 Z827 1),(R u101 Z1936 101),(R Z2857 u120 120),Z4072⟩⟩,⟨⟨Z288,(R u71 Z1163 71),(R u101 Z2307 101),Z3352⟩,⟨(R u27 Z496 27),Z1513,Z2464,Z3746⟩,⟨(R u7 Z716 7),Z1818,(R u37 Z2703 37),(R Z3975 u14 14)⟩,⟨(R Z887 u22 22),Z2011,(R u121 Z2936 121),Z4104⟩⟩⟩,⟨⟨⟨⟨Z35,Z4130,Z35,Z35⟩,Z973,(R u57 Z2076 57),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z331 71),Z1219,Z2370,Z3471⟩,⟨Z573,Z1637,(R u121 Z2519 121),(R Z3898 u14 14)⟩,⟨Z777,(R u37 Z1873 37),(R Z2778 u22 22),(R Z4005 u22 22)⟩⟩,⟨⟨⟨Z141,Z4153,Z141,Z141⟩,Z1021,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3247⟩,⟨(R u71 Z368 71),(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),Z2395,Z3548⟩,⟨Z599,Z1724,(R Z2588 u122 122),(R Z3939 u14 14)⟩,⟨Z799,(R u101 (R Z1904 u69 69) 101),(R u56 Z2810 56),Z4026⟩⟩,⟨⟨Z183,(R (R Z1123 u82 82) u94 94),Z2267,Z3317⟩,⟨Z472,Z1434,Z2432,Z3661⟩,⟨Z687,(R Z1760 u106 106),Z2643,(R Z3960 u14 14)⟩,⟨(R u65 Z853 65),(R u101 Z1940 101),(R u56 Z2875 56),Z4078⟩⟩,⟨⟨Z293,(R u71 Z1172 71),(R Z2325 u125 125),Z3375⟩,⟨(R u27 Z509 27),(R (R (R Z1525 u14 14) u22 22) u29 29),Z2473,Z3755⟩,⟨(R u71 Z733 71),(R (R (R Z1839 u44 44) u52 52) u164 164),(R Z2722 u181 181),Z3981⟩,⟨(R u27 Z919 27),(R u56 Z2027 56),(R u121 Z3036 121),Z4108⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R Z4115 u106 106),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u27 Z932 27),Z2033,(R u57 Z3110 57)⟩,⟨(R u7 Z306 7),Z1187,Z2340,Z3388⟩,⟨Z526,Z1588,Z2485,Z3774⟩,⟨(R u71 Z746 71),Z1855,(R u101 Z2742 101),Z3989⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4135 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R (R Z996 u28 28) u52 52) u148 148),(R u121 Z2106 121),(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨(R u7 Z340 7),(R Z1231 u120 120),(R Z2378 u106 106),Z3489⟩,⟨Z584,(R Z1653 u94 94),Z2541,Z3914⟩,⟨(R Z782 u14 14),(R u37 Z1885 37),Z2797,(R Z4010 u22 22)⟩⟩,⟨⟨⟨Z159,Z4167,Z159,Z159⟩,(R u93 Z1054 93),Z2205,(R Z3261 u125 125)⟩,⟨(R u1 Z398 1),(R (R (R Z1337 u89 89) u94 94) u122 122),Z2407,Z3602⟩,⟨(R u93 Z631 93),Z1729,(R (R Z2593 u82 82) u122 122),Z3947⟩,⟨Z804,(R u37 Z1910 37),Z2821,Z4033⟩⟩,⟨⟨Z189,Z1129,Z2276,Z3322⟩,⟨(R Z488 u106 106),(R (R Z1445 u91 91) u124 124),Z2444,Z3670⟩,⟨(R Z702 u94 94),(R (R Z1787 u3 3) u33 33),Z2677,(R Z3968 u14 14)⟩,⟨Z873,(R u37 (R u7 Z1971 7) 37),(R u57 Z2923 57),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4119,(R u65 Z23 65),(R u65 Z23 65)⟩,Z950,(R Z2058 u120 120),Z3158⟩,⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u56 Z1200 56),(R Z2351 u14 14),Z3427⟩,⟨(R Z545 u91 91),(R Z1604 u91 91),(R u57 Z2490 57),Z3823⟩,⟨Z754,Z1864,(R u56 Z2754 56),Z3993⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4141,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1014,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u7 Z344 7),(R u57 Z1244 57),Z2383,Z3501⟩,⟨Z592,(R Z1658 u94 94),(R (R (R Z2562 u52 52) u58 58) u178 178),(R Z3922 u106 106)⟩,⟨Z790,(R u101 Z1891 101),(R Z2801 u120 120),(R Z4016 u22 22)⟩⟩,⟨⟨(R Z163 u3 3),(R u93 Z1064 93),Z2219,Z3300⟩,⟨(R u65 Z418 65),(R u27 Z1355 27),Z2412,Z3632⟩,⟨(R u93 Z644 93),(R Z1735 u33 33),(R (R (R Z2615 u52 52) u59 59) u179 179),(R Z3951 u106 106)⟩,⟨Z811,(R u101 Z1933 101),Z2850,Z4069⟩⟩,⟨⟨Z284,(R u7 Z1148 7),(R u37 Z2290 37),Z3327⟩,⟨(R Z492 u106 106),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3692⟩,⟨(R u7 Z707 7),Z1813,(R (R Z2698 u120 120) u124 124),(R Z3972 u14 14)⟩,⟨Z884,(R u101 (R u71 Z1997 71) 101),(R u57 Z2927 57),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4123,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z969 u91 91),(R u57 Z2067 57),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z322 71),Z1209,Z2359,Z3449⟩,⟨(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),(R (R (R (R Z1629 u28 28) u31 31) u64 64) u160 160),(R u57 Z2503 57),Z3866⟩,⟨Z768,Z1868,(R u56 Z2765 56),(R Z3999 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4148,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1018 u82 82),Z2170,Z3244⟩,⟨(R u71 Z364 71),Z1288,Z2389,Z3524⟩,⟨Z596,(R u101 (R u65 Z1704 65) 101),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3930⟩,⟨Z796,(R u101 Z1898 101),Z2806,Z4023⟩⟩,⟨⟨Z180,Z1106,Z2254,(R Z3313 u124 124)⟩,⟨(R Z436 u89 89),(R (R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59) u155 155),Z2420,Z3645⟩,⟨Z682,Z1754,Z2633,Z3955⟩,⟨(R u1 Z828 1),(R u101 Z1937 101),(R u56 Z2862 56),Z4073⟩⟩,⟨⟨Z289,(R u71 Z1167 71),(R u101 Z2311 101),Z3353⟩,⟨(R u27 Z499 27),(R (R (R Z1521 u14 14) u22 22) u29 29),Z2465,Z3752⟩,⟨(R u7 Z720 7),Z1819,(R u37 Z2712 37),(R Z3978 u14 14)⟩,⟨(R Z889 u22 22),Z2022,(R u121 Z2937 121),(R Z4105 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4131,(R u1 Z38 1),(R u1 Z38 1)⟩,Z982,(R u57 Z2080 57),Z3198⟩,⟨(R u71 Z332 71),Z1220,Z2371,Z3472⟩,⟨Z575,Z1638,(R u121 Z2523 121),Z3900⟩,⟨Z778,(R u37 Z1875 37),Z2784,(R Z4006 u22 22)⟩⟩,⟨⟨⟨Z155,Z4156,Z155,Z155⟩,(R Z1022 u82 82),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3257⟩,⟨(R u71 Z369 71),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2398,Z3551⟩,⟨(R (R (R Z620 u5 5) u14 14) u29 29),Z1725,(R (R Z2589 u82 82) u122 122),Z3940⟩,⟨Z800,Z1905,(R u56 Z2811 56),Z4027⟩⟩,⟨⟨Z184,(R (R Z1124 u82 82) u94 94),(R (R Z2270 u106 106) u124 124),Z3318⟩,⟨Z477,Z1437,Z2434,Z3663⟩,⟨Z691,(R Z1762 u106 106),Z2644,(R (R Z3961 u14 14) u22 22)⟩,⟨(R u65 Z856 65),(R u101 Z1941 101),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z4080⟩⟩,⟨⟨(R Z295 u69 69),(R u71 Z1174 71),Z2329,Z3382⟩,⟨(R u27 Z512 27),(R (R Z1526 u14 14) u22 22),Z2475,Z3756⟩,⟨(R u71 Z736 71),(R (R (R Z1842 u44 44) u52 52) u164 164),(R u101 Z2729 101),Z3984⟩,⟨(R u27 Z922 27),(R u56 Z2028 56),(R u121 Z3037 121),Z4109⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479550 ok2479550)
