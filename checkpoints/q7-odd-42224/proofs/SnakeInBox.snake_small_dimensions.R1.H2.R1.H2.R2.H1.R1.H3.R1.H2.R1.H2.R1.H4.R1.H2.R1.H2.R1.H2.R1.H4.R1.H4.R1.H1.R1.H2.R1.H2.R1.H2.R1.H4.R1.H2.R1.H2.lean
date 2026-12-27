import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s2296096 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 102816082665643) (lf 53332690001951) (lf 1106016)) (node (lf 1187857) (lf 11363464596172608667668) (lf 1657386792661942320) (lf 12214255668)) (node (lf 31338296188951) (lf 680003) (lf 3408169) (lf 14362001492)) (node (lf 1335331) (lf 62128917192777) (lf 3408225) (lf 1335331))) (node (node (lf 2483200005) (lf 3288719399) (lf 7181492323) (lf 10201194520)) (node (lf 1812111379) (lf 31339772813337) (lf 3113020) (lf 117659958689846)) (node (lf 32437539397651) (lf 98531217821735768159698950) (lf 3506485) (lf 32437539397651)) (node (lf 2751766533) (lf 12544182333624451366932) (lf 3375473) (lf 2751766533))) (node (node (lf 1122313) (lf 1450033) (lf 130857387475110) (lf 13892812828)) (node (lf 83418980732527781374738436) (lf 4094124085) (lf 3326211) (lf 13422362691)) (node (lf 8117414157133615939724) (lf 114362699792520) (lf 3178821) (lf 8117414157133615939724)) (node (lf 127004935774371) (lf 48934106603545) (lf 3473789) (lf 127004935774371))) (node (node (lf 86321394720901) (lf 3691421747) (lf 16040960235) (lf 117659019165736)) (node (lf 100615582834835) (lf 11732412989545260630046) (lf 3211543) (lf 13422461000)) (node (lf 12819095703) (lf 14832771277) (lf 3227987) (lf 12819095703)) (node (lf 89464347826474012186542088) (lf 6241869853) (lf 11543085063) (lf 89464347826474012186542088)))) (node (node (node (lf 1597573) (lf 1417261) (lf 53332690018385) (lf 1106032)) (node (lf 5435957257) (lf 34638307581975) (lf 974899) (lf 647220)) (node (lf 84628054144109948558278664) (lf 1613893) (lf 3244331) (lf 1032276)) (node (lf 11476967587) (lf 101553901283135817486237712) (lf 3375461) (lf 11476967587))) (node (node (lf 13221568645) (lf 7449468971) (lf 195720049868868) (lf 10201333784)) (node (lf 84672462880915) (lf 1405154423445192728) (lf 25502122044) (lf 12214845494)) (node (lf 102815008792731) (lf 8486466157489704943750) (lf 3424567) (lf 102815008792731)) (node (lf 95119098552453) (lf 103367511432038939215151174) (lf 3482023) (lf 95119098552453))) (node (node (lf 40134926082057) (lf 62125695672337) (lf 7584161895) (lf 126454307012636)) (node (lf 83572884127876) (lf 4094074925) (lf 3514795) (lf 688195)) (node (lf 4228128799) (lf 1679555) (lf 3227975) (lf 4228128799)) (node (lf 100617059360931) (lf 53332287332377) (lf 3383707) (lf 100617059360931))) (node (node (lf 112711552966797) (lf 3959873587) (lf 62129856929895) (lf 11275321384)) (node (lf 118209782161559) (lf 12819292335) (lf 3490073) (lf 13422690376)) (node (lf 1318945) (lf 8707854109071898083468) (lf 3424597) (lf 1318945)) (node (lf 97318121824393) (lf 6510321741) (lf 12214919222) (lf 97318121824393)))) (node (node (node (lf 1597587) (lf 97318390292621) (lf 12986944728738600517712) (lf 92369177608216)) (node (lf 9731940489) (lf 93696104703966975552176150) (lf 1666396739890462770) (lf 786484)) (node (lf 84628054252200188107194376) (lf 5704884293) (lf 3178801) (lf 14362329174)) (node (lf 2751766563) (lf 5704933395) (lf 3506533) (lf 2751766563))) (node (node (lf 73735) (lf 12819243183) (lf 195720049623076) (lf 92369446043676)) (node (lf 46732801122323) (lf 855787295844155546) (lf 1720444884563509310) (lf 12482895930)) (node (lf 981886983952621714) (lf 99135754527527676485877828) (lf 3277113) (lf 981886983952621714)) (node (lf 30239724216359) (lf 103367511432038389123694614) (lf 3252619) (lf 30239724216359))) (node (node (lf 110511187370117) (lf 11216124826914660876304) (lf 62129454243881) (lf 11274715176)) (node (lf 30238247673875) (lf 103916399599773) (lf 3178765) (lf 1597536)) (node (lf 6375596055) (lf 1925327) (lf 3457353) (lf 6375596055)) (node (lf 6715398561535624495238) (lf 12765570287955625000986) (lf 3506559) (lf 6715398561535624495238))) (node (node (lf 1187975) (lf 33538930286629) (lf 69826572574767) (lf 109962706092076)) (node (lf 118209782210711) (lf 1564861) (lf 3277083) (lf 14362992726)) (node (lf 10625473221738958618640) (lf 778319) (lf 3359063) (lf 10625473221738958618640)) (node (lf 92919873962120) (lf 14832845004) (lf 13422878792) (lf 92919873962120)))) (node (node (node (lf 2483101701) (lf 8707709976289488486564) (lf 12986944727638820388896) (lf 102264782405656)) (node (lf 14027202705) (lf 12752183446) (lf 7986798679) (lf 102266795671606)) (node (lf 87971199107208) (lf 1630279) (lf 3375413) (lf 15435956326)) (node (lf 29140078370853) (lf 46734814781461) (lf 3424615) (lf 29140078370853))) (node (node (lf 1122439) (lf 12819226791) (lf 108203214755541699262988326) (lf 102265050841116)) (node (lf 46730922074117) (lf 103366643761306) (lf 3227907) (lf 12483035194)) (node (lf 88521223397517) (lf 114362699792580) (lf 3277119) (lf 88521223397517)) (node (lf 88858040197222780681601030) (lf 14430027926) (lf 3375485) (lf 88858040197222780681601030))) (node (node (lf 110512261177481) (lf 11879686313) (lf 62129453998121) (lf 109962437656616)) (node (lf 47832447000599) (lf 69823216705583) (lf 3260687) (lf 1597552)) (node (lf 12819112095) (lf 5436448837) (lf 3342667) (lf 12819112095)) (node (lf 22542605918217) (lf 1810525) (lf 10469212167) (lf 22542605918217))) (node (node (lf 1433735) (lf 11363464596172608782372) (lf 62129856913457) (lf 11543511084)) (node (lf 1253401) (lf 1450145) (lf 3211559) (lf 15436734566)) (node (lf 88521223381137) (lf 1827023) (lf 3359067) (lf 88521223381137)) (node (lf 32438747504683) (lf 1826911) (lf 1106004) (lf 32438747504683))))) (node (node (node (node (lf 1106053) (lf 102815948431523) (lf 69825498701855) (lf 15435874311)) (node (lf 5435957261) (lf 1499191) (lf 1657386792259289136) (lf 12482723892)) (node (lf 31338296188949) (lf 811075) (lf 3457321) (lf 786516)) (node (lf 2617548835) (lf 53331750363153) (lf 3490145) (lf 2617548835))) (node (node (lf 4630683653) (lf 4228259887) (lf 7047241797) (lf 13892780056)) (node (lf 1812127763) (lf 31339772715033) (lf 25502122044) (lf 12214599734)) (node (lf 50031738724379) (lf 127008023060679) (lf 3522869) (lf 50031738724379)) (node (lf 3557138469) (lf 12544200348022960848916) (lf 3408241) (lf 3557138469))) (node (node (lf 22541666164741) (lf 62125695688749) (lf 15503769766) (lf 10469670940)) (node (lf 86321931657363) (lf 33539064438813) (lf 3350935) (lf 13423370312)) (node (lf 8117414157133615890572) (lf 114362699776136) (lf 3195205) (lf 8117414157133615890572)) (node (lf 100617059377319) (lf 53332287348809) (lf 3506557) (lf 100617059377319))) (node (node (lf 95117487743109) (lf 3959857203) (lf 15906726059) (lf 11275075624)) (node (lf 118207768879251) (lf 12819325111) (lf 3375385) (lf 117661166649416)) (node (lf 14966579351) (lf 15906513101) (lf 3277139) (lf 14966579351)) (node (lf 89464347826477860678582280) (lf 53332555767885) (lf 425991) (lf 89464347826477860678582280)))) (node (node (node (lf 1204359) (lf 11068316686594672508964) (lf 53332689952801) (lf 1032199)) (node (lf 3288604689) (lf 65425170161703) (lf 811091) (lf 1695796)) (node (lf 84628054252200188107210772) (lf 5167980613) (lf 3309867) (lf 14362083414)) (node (lf 11476983971) (lf 114912791199888) (lf 3391845) (lf 11476983971))) (node (node (lf 11074183301) (lf 4228243495) (lf 195720049868836) (lf 126454038577176)) (node (lf 1220629) (lf 11584834534455804051498) (lf 69826438225983) (lf 12482797626)) (node (lf 102814874558611) (lf 1646665) (lf 3473719) (lf 102814874558611)) (node (lf 94569074278532) (lf 103367511432038939215151126) (lf 3539313) (lf 94569074278532))) (node (node (lf 79791760605864921497911300) (lf 62125695639569) (lf 7047274569) (lf 10469900316)) (node (lf 85771907383428) (lf 4094074909) (lf 3547567) (lf 1597524)) (node (lf 6375612447) (lf 1794253) (lf 3260743) (lf 6375612447)) (node (lf 127005338427555) (lf 48933972287513) (lf 3408255) (lf 127005338427555))) (node (node (lf 253969) (lf 3691405347) (lf 69826572574827) (lf 11543150636)) (node (lf 100615985488019) (lf 12819292319) (lf 3522841) (lf 13422805064)) (node (lf 53328528793625) (lf 1695823) (lf 3473749) (lf 53328528793625)) (node (lf 792726454291169416) (lf 6510321693) (lf 12482723847) (lf 792726454291169416)))) (node (node (node (lf 1597603) (lf 103915460059301) (lf 12986944728738600517664) (lf 94568200896536)) (node (lf 10805715081) (lf 93696104730988573316399126) (lf 8523800679) (lf 15435874356)) (node (lf 720660063086346376) (lf 5704818693) (lf 3211569) (lf 15435874400)) (node (lf 29140078338083) (lf 6107619411) (lf 3539301) (lf 29140078338083))) (node (node (lf 188423) (lf 16040468655) (lf 1892455) (lf 94568469331996)) (node (lf 29139004497941) (lf 104466222637226) (lf 1720444884026638398) (lf 13893058618)) (node (lf 1286173) (lf 99135754527523827993837576) (lf 3359035) (lf 1286173)) (node (lf 56628540153895) (lf 14899929286) (lf 3449251) (lf 56628540153895))) (node (node (lf 110512261111941) (lf 97318524526761) (lf 7584161865) (lf 100066832859176)) (node (lf 47830433718291) (lf 12684992669) (lf 3162383) (lf 15435874371)) (node (lf 6375858207) (lf 1925339) (lf 3195211) (lf 6375858207)) (node (lf 8486285992611741450374) (lf 14967087323) (lf 3539327) (lf 8486285992611741450374))) (node (node (lf 1302673) (lf 33538930286613) (lf 69826438324327) (lf 13892943916)) (node (lf 6715326495144419672198) (lf 1564849) (lf 3293467) (lf 786511)) (node (lf 88521357631641) (lf 909391) (lf 3408215) (lf 88521357631641)) (node (lf 96768366002312) (lf 14832844956) (lf 1695751) (lf 96768366002312)))) (node (node (node (lf 4630585349) (lf 8707709976289488486540) (lf 843875) (lf 10201096216)) (node (lf 7674638256168252833928) (lf 12282282134) (lf 7986798647) (lf 109963377180726)) (node (lf 87971199090824) (lf 56630687899719) (lf 3391797) (lf 15436071014)) (node (lf 3020234789) (lf 48933972254741) (lf 3457383) (lf 3020234789))) (node (node (lf 1237127) (lf 16040452263) (lf 108203214782563297027211302) (lf 10469531676)) (node (lf 46732801155093) (lf 1548349) (lf 3252619) (lf 126456320278586)) (node (lf 121506840682651) (lf 936859236700815496) (lf 3309887) (lf 121506840682651)) (node (lf 88859811084653856798556166) (lf 122060220711062) (lf 3391869) (lf 88859811084653856798556166))) (node (node (lf 110512261243017) (lf 97318390276241) (lf 1925227) (lf 11274936360)) (node (lf 47832447049751) (lf 69823216705567) (lf 3293455) (lf 1032259)) (node (lf 10671579287) (lf 5436448781) (lf 3178833) (lf 10671579287)) (node (lf 31339370061863) (lf 53332555817045) (lf 10470088732) (lf 31339370061863))) (node (node (lf 1433759) (lf 11363464596172608782356) (lf 62129856716849) (lf 126455380754476)) (node (lf 18143619768341) (lf 104466222547104) (lf 3227943) (lf 1695856)) (node (lf 10805813401) (lf 1958095) (lf 3490139) (lf 10805813401)) (node (lf 10994520702001000833058) (lf 53332690034775) (lf 14362001415) (lf 10994520702001000833058))))) (node (node (node (node (lf 1204357) (lf 129205167038635) (lf 122610177917086) (lf 15436144742)) (node (lf 2214731785) (lf 34638441930791) (lf 974947) (lf 1597492)) (node (lf 31337759285257) (lf 1614019) (lf 3522857) (lf 15435874388)) (node (lf 2886000675) (lf 62128917192721) (lf 3514795) (lf 2886000675))) (node (node (lf 10000343173) (lf 7449485359) (lf 6644342821) (lf 10201235480)) (node (lf 10134659219) (lf 31339638497305) (lf 25502122044) (lf 126456051843126)) (node (lf 10404368998033204142098) (lf 7896134315035445444742) (lf 3359031) (lf 10404368998033204142098)) (node (lf 3557072901) (lf 12544200349672429617172) (lf 3441009) (lf 3557072901))) (node (node (lf 22541666230281) (lf 62125695688745) (lf 130857387475110) (lf 117658213859356)) (node (lf 86321931657349) (lf 4094124077) (lf 3449251) (lf 1695811)) (node (lf 1302559) (lf 12175328519692063703106) (lf 3227973) (lf 1302559)) (node (lf 127005338443943) (lf 53332287348761) (lf 3539325) (lf 127005338443943))) (node (node (lf 95118293082253) (lf 3557187619) (lf 15906717900) (lf 126455112319016)) (node (lf 100615985504407) (lf 12819325103) (lf 3408153) (lf 13422559304)) (node (lf 14966841503) (lf 15906611405) (lf 3375445) (lf 14966841503)) (node (lf 89464347826477860678565896) (lf 6510321749) (lf 1105972) (lf 89464347826477860678565896)))) (node (node (node (lf 1335431) (lf 11068316686594672459788) (lf 53332555800657) (lf 1106046)) (node (lf 5436088337) (lf 93696104730989123407855654) (lf 811059) (lf 688180)) (node (lf 84628054252196339615170568) (lf 5704851525) (lf 3457325) (lf 126458199326806)) (node (lf 1351717) (lf 5839167571) (lf 3424613) (lf 1351717))) (node (node (lf 13221666949) (lf 7449468967) (lf 1603338648525766692) (lf 10201464856)) (node (lf 29138736029715) (lf 11584834534455804051482) (lf 1720444884563640414) (lf 13087752250)) (node (lf 120409073885339) (lf 44535120453701) (lf 3522871) (lf 120409073885339)) (node (lf 1368103) (lf 103367511405016791359471638) (lf 3359091) (lf 1368103))) (node (node (lf 84122371432581) (lf 11215841098488869093392) (lf 7047274537) (lf 10470015004)) (node (lf 85772108734596) (lf 12685107373) (lf 3178761) (lf 14362894422)) (node (lf 6375596059) (lf 1925325) (lf 3342663) (lf 6375596059)) (node (lf 127005875298467) (lf 53332287234073) (lf 3441023) (lf 127005875298467))) (node (node (lf 385055) (lf 3691405331) (lf 69826572574823) (lf 100067101294636)) (node (lf 118208171532435) (lf 105015911309487) (lf 3195163) (lf 688207)) (node (lf 53328528777241) (lf 663631) (lf 3490133) (lf 53328528777241)) (node (lf 96768366002340) (lf 6241820749) (lf 12483354682) (lf 96768366002340)))) (node (node (node (lf 873787397950718084) (lf 130303739125925) (lf 12986944728738600452128) (lf 10200973336)) (node (lf 11879456905) (lf 104465886920854) (lf 8523800663) (lf 917556)) (node (lf 87971199107220) (lf 97926090784102505085681668) (lf 3244337) (lf 917600)) (node (lf 3020202019) (lf 102157552558725185994768402) (lf 3359079) (lf 3020202019))) (node (node (lf 319495) (lf 11745452199) (lf 108203214782563847118798918) (lf 10469408796)) (node (lf 46731190542357) (lf 104466222637210) (lf 3162371) (lf 12482936890)) (node (lf 85837127663781805736280084) (lf 99135754527527676485877768) (lf 3522875) (lf 85837127663781805736280084)) (node (lf 56628540137507) (lf 122060220711062) (lf 3187075) (lf 56628540137507))) (node (node (lf 92919001391241) (lf 11879702701) (lf 7584161833) (lf 102265856147496)) (node (lf 30238650343447) (lf 1564735) (lf 3211535) (lf 15436636262)) (node (lf 10805829787) (lf 1053962173398220994) (lf 3244363) (lf 10805829787)) (node (lf 8486322024707295297670) (lf 14832853147) (lf 10200743943) (lf 8486322024707295297670))) (node (node (lf 1433745) (lf 31339638464533) (lf 131407344877774) (lf 11543412780)) (node (lf 7895918115861830975622) (lf 1564833) (lf 3522845) (lf 1695840)) (node (lf 10805829789) (lf 1712335) (lf 3424599) (lf 10805829789)) (node (lf 96768365985928) (lf 121510666272924) (lf 1695879) (lf 96768365985928)))) (node (node (node (lf 1409392645) (lf 8707709976289488437388) (lf 876643) (lf 13087473688)) (node (lf 1204243) (lf 104465886920854) (lf 7986667575) (lf 13893025846)) (node (lf 1269787) (lf 98530627489893313900199942) (lf 3424565) (lf 1032304)) (node (lf 29139809902597) (lf 12544200349672429731908) (lf 3359083) (lf 29139809902597))) (node (node (lf 1368199) (lf 16040583343) (lf 15973802182) (lf 13087506460)) (node (lf 46732801187861) (lf 33539064504365) (lf 3285391) (lf 12483166266)) (node (lf 6936696433977169445004) (lf 936859236700815496) (lf 3350935) (lf 6936696433977169445004)) (node (lf 96218610196643) (lf 53332287348821) (lf 3416479) (lf 96218610196643))) (node (node (lf 7379382255801213173892) (lf 11879686289) (lf 7449960491) (lf 13892911144)) (node (lf 84023517438318590189256710) (lf 69823216672815) (lf 3326223) (lf 1597566)) (node (lf 12819095707) (lf 5167947789) (lf 3244369) (lf 12819095707)) (node (lf 89464347826477860678582308) (lf 6510321755) (lf 11274616839) (lf 89464347826477860678582308))) (node (node (lf 1695903) (lf 11363446580124630417428) (lf 1657386792662138960) (lf 11543642156)) (node (lf 13745439023113) (lf 565315) (lf 3309863) (lf 1032271)) (node (lf 10805813393) (lf 1712209) (lf 3318163) (lf 10805813393)) (node (lf 10994736874783114616866) (lf 69825498701915) (lf 14362402902) (lf 10994736874783114616866))))) (node (node (node (node (lf 1335429) (lf 1053944579064422562) (lf 53332690051105) (lf 917511)) (node (lf 3288473609) (lf 34638441930775) (lf 974931) (lf 13422362676)) (node (lf 84626873552489231146975240) (lf 1630403) (lf 3195179) (lf 917588)) (node (lf 11208532131) (lf 101553310987325458780586000) (lf 3539297) (lf 11208532131))) (node (node (lf 11074084997) (lf 4228243499) (lf 7046996005) (lf 117657945423896)) (node (lf 10403111059) (lf 1405154423445291048) (lf 25502122044) (lf 12214730806)) (node (lf 10404369013426501148690) (lf 8486430125394151096454) (lf 3408183) (lf 10404369013426501148690)) (node (lf 95119098552483) (lf 1761367) (lf 3457393) (lf 95119098552483))) (node (node (lf 40133852274697) (lf 62125695672361) (lf 130857387475110) (lf 10469769244)) (node (lf 85772108734610) (lf 4094124061) (lf 3482023) (lf 1695939)) (node (lf 2214846487) (lf 1695949) (lf 3211591) (lf 2214846487)) (node (lf 127005875314855) (lf 53332287332425) (lf 3359103) (lf 127005875314855))) (node (node (lf 95118293049477) (lf 3557187603) (lf 1957999) (lf 11275206696)) (node (lf 118208171548823) (lf 12819325087) (lf 3473689) (lf 126457259802696)) (node (lf 8191210140627843104918) (lf 14832738445) (lf 3391829) (lf 8191210140627843104918)) (node (lf 92919941079177) (lf 53332555767837) (lf 12214255623) (lf 92919941079177)))) (node (node (node (lf 1335443) (lf 97318390292645) (lf 53332555735073) (lf 85772107743256)) (node (lf 5436219409) (lf 93696104730989123407855638) (lf 679987) (lf 14362001460)) (node (lf 84628054252200188107210760) (lf 4899512325) (lf 3522861) (lf 14362214486)) (node (lf 29139809902627) (lf 6107603027) (lf 3457381) (lf 29139809902627))) (node (node (lf 13221798021) (lf 7449600047) (lf 195719646969892) (lf 10201579544)) (node (lf 46730922074131) (lf 105015911211163) (lf 1720444884563640382) (lf 109963645616186)) (node (lf 981871590655615122) (lf 44535120437257) (lf 3227961) (lf 981871590655615122)) (node (lf 30239321546787) (lf 103367511432038939215052822) (lf 3473779) (lf 30239321546787))) (node (node (lf 92919001325701) (lf 11216124826914795094032) (lf 62129454243913) (lf 94569274638376)) (node (lf 1237015) (lf 12685107357) (lf 3211529) (lf 786499)) (node (lf 4228112407) (lf 1794255) (lf 3424585) (lf 4228112407)) (node (lf 127005875364007) (lf 6376087579) (lf 3473791) (lf 127005875364007))) (node (node (lf 9961593105864873607174) (lf 29140480991253) (lf 62129856897071) (lf 102266124582956)) (node (lf 118209782145171) (lf 860289795624386718) (lf 3244315) (lf 1695828)) (node (lf 53328528744465) (lf 647239) (lf 3539285) (lf 53328528744465)) (node (lf 792726454291169416) (lf 6241820701) (lf 13422362631) (lf 792726454291169416)))) (node (node (node (lf 1089541) (lf 6936768500368374268044) (lf 12986944728738332016672) (lf 100065759117336)) (node (lf 11879587985) (lf 12752183462) (lf 8523800631) (lf 1032244)) (node (lf 84122707067016) (lf 112163408068740) (lf 3326257) (lf 1032288)) (node (lf 3557072931) (lf 51132995624981) (lf 3408231) (lf 3557072931))) (node (node (lf 581639) (lf 12819226795) (lf 108203214782563847118798886) (lf 100066027552796)) (node (lf 29138736029701) (lf 855787295844155546) (lf 3195139) (lf 117660227125306)) (node (lf 88521223397525) (lf 99135754527527676485861384) (lf 3162431) (lf 88521223397525)) (node (lf 56628540203047) (lf 14899929238) (lf 3219847) (lf 56628540203047))) (node (node (lf 110511187435657) (lf 11879702697) (lf 7047028777) (lf 11274838056)) (node (lf 47830836387863) (lf 69823216705591) (lf 3244303) (lf 917571)) (node (lf 10805829783) (lf 1679437) (lf 3260747) (lf 10805829783)) (node (lf 1384489) (lf 14967070875) (lf 10201653272) (lf 1384489))) (node (node (lf 1302663) (lf 33538661720085) (lf 131407344681134) (lf 117659287601196)) (node (lf 7896026205551422750854) (lf 1548465) (lf 3178785) (lf 15435874383)) (node (lf 10805829785) (lf 1695943) (lf 3490135) (lf 10805829785)) (node (lf 1400875) (lf 14832730268) (lf 688135) (lf 1400875)))) (node (node (node (lf 4630618117) (lf 1433647) (lf 811043) (lf 109961363914776)) (node (lf 1543675923) (lf 31339772813353) (lf 3113052) (lf 12214501430)) (node (lf 32437673631771) (lf 98531217785703672605851654) (lf 3473717) (lf 32437673631771)) (node (lf 3557105701) (lf 12544200349672429731860) (lf 3285391) (lf 3557105701))) (node (node (lf 1630343) (lf 8781505959783715651750) (lf 15973802150) (lf 109961632350236)) (node (lf 46732801122309) (lf 33539064504349) (lf 3293443) (lf 12483280954)) (node (lf 8117414157133615939732) (lf 110514207752328) (lf 3547567) (lf 8117414157133615939732)) (node (lf 100616656707747) (lf 48934106603593) (lf 3441021) (lf 100616656707747))) (node (node (lf 9887797112474236461060) (lf 11879653521) (lf 1630363545429098538) (lf 11274977320)) (node (lf 87421443301523) (lf 69823216672799) (lf 3178773) (lf 13893173320)) (node (lf 14966579355) (lf 14027432133) (lf 3342673) (lf 14966579355)) (node (lf 89464347790445215167578120) (lf 6241869909) (lf 11275395112) (lf 89464347790445215167578120))) (node (node (lf 927837191354318982) (lf 11363464594523139899412) (lf 1657386792662138928) (lf 11543756844)) (node (lf 31337759301653) (lf 581699) (lf 3375401) (lf 1695870)) (node (lf 10805780625) (lf 62128917192781) (lf 3375457) (lf 10805780625)) (node (lf 10994736881380318601250) (lf 69825498701911) (lf 786439) (lf 10994736881380318601250))))))
set_option maxRecDepth 524288 in
private def p2296096 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe2a07ac03b01e903de01d80f681e700ec0794743846a1d0a0e9c03d03a5074601e81d083ab00f40ea440586f2101223ac37b08e911de1bd847686530c1c1944325860e0c92193c307064d057e1bc815e90f311b443bc41b086d21d6191843c90e70c8c40644d989b201ba2cfc3ef0b3d137e257847f048a12b423f81530496137c17044b7896e00023d5c0550f5514d623e848308d6092c3b945338b8a0ab429f8534846317242994097812e08c2438c48d085521be07782988e9f17243a7486d84060aca25cc0bf024a000425c84ee90d70abc10b4869895a219e1fc83b290cb03c414c4863800e032a3c2c78504f521861b283670435217e07483b48fc302ac13b87e10235217603f885b807600f414a4859840a0aca27bc2cb058218e2196c411065a0ea20b8c06f02e2134c2da84f68e7f01d403982ee8b3f0b2c05e873e89bf137c03744d98b3e136242bc361071521561b283f090a709843e5485187aa0ad2427c6b90d7e0ffc35b484d80ca04f2425c2d50962183411b86be862f0c1418b40df8186037c08a450384fa140c0ee484981c60eda423c38d073d11161bd837708891e6e14c829701ca1e6a422c0e90229210e41b82969083070c14b483f82f60fca41ec02b019520ee16a8467095d1d7e233875e9073031408d483785d60ba403f4835898a09e23c0c25f0f0120ce0728298906303a408c43ad871a0eb2417c35307e10fde1c0848287e70fdc1a583f2905b0e6c13f482b819e0fe41db4829834e080c10b482780b207ca412c263058209fa1c9c39307f60ea2411c5bf093d20860328179028512d62da84b5000115162d88544903f016c0f9481d80b60d0a40dc39d0adb15b42c288198b86127a40bc71b09361aa23acc711093a1aa22acc3eb09450d162ac83448eaf0f2405d87588a370f2405d83e502221d5c28d475982221d6413d438384c20a4219ac38306691e2e14d829904721e2a40ac8090ad2128a409c2c10945204624684a7101f13ac215480d80b60cfa405c4690e5120261f2839e900f098429c480581aa03443994803833e1f9e130827c8e770b0439d4567861a1f9a28dc51b0ace200613e8785891e0e7a281c7850a051ffe2538569073d1ff625087fb8ed2120a3fcc1bf0edd1fde06c849d051d0ac609482b08feb097412a807e8e470934391806e8f2f13ac214458f893e13ae3cb858e8997132c27544d589aa01ba3f9c41b08691fc6398827e898f131c28147ef838e0a5a3f6c1ad0632110a3f5c0ef053515562aa83448fd31d5c2b347e7883610a23f2c0e907711f8e186845308611f8602081e48fa3029c3e847df817a1f761f387d88fb710b424583a08fb30f1c18683a48faf03a414c47d585aa0a5a2abc0bb074112f61a284bd0aad1f4e034821c8fa3056c09844e98b0a13a23e7c45907020cd23e6c0e905351f2e24d81b305191e9616b84970f4a12823e4c033006a0a423e3c49507fe0f9425887a309451f1605d82808ae317242b847c385c60ad229cc2c904f1137e26c859f0a71030600080c1096a16d426f47c181ca01fa3aac4a10eaa14ca3dfc1c708851ef607487988f77106c21547b984c60b043dbc27f07af1cf4250415f82be0f5c20247b5871a0eaa3d9c489096115a62df851d8b6615a2262c51d098a16fc25147ab84b21eaa3d8c49705ae0a3a3d7c25705f608e40f947ad88da11f22a9c55306891eae0d381ea8f1f080c15c423785ca1e3a0acc3ff096105560aa82b50572056411b47a984a601fa3d3c2eb05f51e9625887a38b8e16e23d0c1f3030e07d23cfc3e508311e7617182988f37070c03f47538ea60e8211bc23700fd152e2cf854a8f330c8c1dc450d841a143425047978b5217023cac1bf05351e4e00a8791860a0c1c19f478f85ce01fa3c6c58f0b5215aa3c4c1c30f1108c6118878b82b201fa3c4c2e905291e1e12b81c303e51e16263851e8f070dd41bb834089eb132c27a450d8b8216a4286478184ae01fa3bfc483086216f62d1858b8b7a162a3bec1f503e6061c0d5435f86820cfc1af83168ef70b2c3a844ed8646110a270c4e10b6e13b23b5c76b0acd1de612c867c8a0f16dc28346cb8d9600523bbc5f90dde01fa2c6c5b30b191ab635685ed00291dd616b84b08a4b042c29285c909c51dce037834509aa16dc2a9477186a60fd23b7c2970536058407a45838b0a160a3b6c4130b7716ec3b5c5bd0b011da639c85a28ecf11fc25687658b8e16822ccc5b30b3114b6265852c8b8f17242e347638b3216cc2e6476188da11fa3afc3f909591d762e685298b6614a23adc3ab0aeb17342d985748a47132c29147598a361d5e2de84e48b5b124425185ad0eab17242dc4753899214823a8c3ef09451d3e2d68490899b01bc02584d30b6a13323a6c12905691d2e24d8437091a0a423a4c065043913762a684c380de130c26e474785921d160d182788e87062c0ea4741833e09e239fc4a704f61cf639385be899313242b6473b84c609ea103c0410135062610e821b0312081a39cc5bd0b751cde2c485958b92165239ac5c90a491cce000806f096e16dc26a44bb800212e625d84b88e63147c397c5a90b1d1cb6130827a8e5716f42b3472980020d1425c85b10aa91c9e262851c8e4b16f428d472389a616d4288472185a20abc10d471f8d5e11be35a830d073906de0db846f086d) (ReplayFast.packedGroup 6 0x1f5c43d85c705aa1d0c35d47bd8d721d6e1e486b487271a0c22a819107ca17ac35586b1017602fc0cf80b10c3210ac21887e3112212dc25d848508360c4435785470aaa127c35d831f0b7215c41c987bd0d6d149629285b289a314a42e6815889670a5c14d82d5019e1d6c259405f89a6134402f463d871a0ea2198c3ff0da218f4185833083fb0e140fe48e781b222061e287f7091e0eaa3a0c48b085d16660cf8880875f0c641d7443584c21d02066c4350b32173446e40c7818e001406648e58e5615ca216c0bb08591fa63f4810a8a5711440d9846d052214ac21b44a5894a1da424047c187ca16fc2e1851d0b06202420c80ab02d2046a3c6c7d90f1a10c23a9c1a504f914fe09582b4885b0a940cf842d091a122c3a9827c885b067c21644e989d2160c085882b0825137626e831c8a571584295426d906e0a5c14c81cf0f8109ae135826d096d133e18a853f099d1d96256876508f9238e250876908fd238643f88df8e5e170425048dd892a0ffc25648db89421da423e48d9833e235e250873d04f1221624a85710b8e0ea444284ac91a70f1c1f284a30b7e163428e88d289c30b0427088d58e7a204a11dc443087a08ec0e848d3861a115c468c42909160e7245dc38f07be22ec25148cf848e1ff2466c38d07820f9424f85b90b7e170c2b8851d0b060e7c44b80bb0d2d232e33c82d30c8d22f61e483e5117a127a462c2c70b762312464c3c1108d231e1e4838502de1e7a462c3cb070205b43cf487b864610f4221887b04760d4c23b489787ca0e3424a83ff10120eac07d84128f9f0e0422c849f0b7e17042e1854f0ac6160c3e7848308fa1044122824b08da225a19bc3e50702127c19b854f0b7d138615284e091870f2440448c184d20b5c3e588bf8eba1d0a45ec5bf0a3a0e9245dc5bf0a3a0e723a4c25d0e9122e61c883a0916f107443f4147828e0544209475182d6043a163c2c70ea122d620e84289167155420f84ba9163073421f48af85ae12ba456c38f073922ae23584ae91530fb424f48a786da0dc4208430186020bf41ce47c98f92179a452c36d06e611f20c8c41f032111a623484348d0b0a34342828e91470fe425848a188ce21d22d7c6ef0b5d138613184e0913f0b7c16e84d48323064421543db87b6104a1f1c37f07c6104227cc4b709f1052e0a4814b096122761b983710959226e18083030e9d222e201888a91330b6423884ae912f100c31e46d58176067c36a489585aa12ba449c46d092612b2448c41d0855223e1c783db073d2236235847e91170b6c258476788a211b43b3488983ba06b421f48878eca11fa2d7c0090b5d10b621685930b22148c264827d091e155a36ac3cb0da91b1e00486c6806300cc018810c90f721ec1dc48858632119c21e48838ac2147a440c41b089a10aa2afc4c10abd21fe0cd842a90fb162c21545bd8b7a11fa43dc0f1080a0eca419c23903a5201621e8443047611da3edc4ad0aea0ea23bfc24707021dfa0acc49502b11d0e249846d095d1b7625f8549063d1b660d681e08dab115c18687da8b93172413e46d187fa100c3b946cd809211640f2404380860782285c391073d117622e811089cf125c0d88471051a1d7425744e1817609ea22ec55109cd07f61bf877281bb1174000850b03f9028e051812509c20372365c5c7095d1b1e00980110af516be00985ae8d0b06c434241f983f21cca361c5650afe0e9420c830906fa0d0a342c1af0f21196e12384828c7b0dbc26e82fe8c3b125c14645fd8cb6195c39945f982b6029c07b45f585a2019410b45f185c60b3417d88330fe9176e12c82fa8baf216400845c98e4a149a132c26504ce12ea12ac2cd04aa0974158c237056201fa2dbc3d5057116d60cf86308b67098414745b184c20a322d7c0110b51055603b8154802b182400a45a78c02169a2cec5d70b39166e2f2859a8b5317e436545858bfa16122bec6050af915ee2ed857a8af318342bc45538be2154a183c03f060d14f611e880486ab00f43a1432986ee0ca2192c37706490c9e1bb8326864317d429e42ff86de0bfa18fc36f063d0c761b7831c85ff0bfc190431f85fe0c7a18ec2ff0639004e0098354801300241aa401180220d5200ac6d90029169e36880148b3b187400a459b8d0a00522c2c6cd002915f636a80148af718f400a45798dba00522a9c6c3002914f63638014860f0c1c00a434986920052182c3050029130629e84c08a2f14f428b406f8afa01ba000c57d000113ce2be84f2872b16c41ca452f8b6214ba27dc5b109f515262d885488a8716dc2a944b78b6e12da29fc5b70a85134e2da84d28a6f16d429b45058a7e1412287c53f0a1d153e2d9854e89b7161426d45778b0a15da2b1c5a90b4d15862d4859a8aa316a42a8445f8b92117a1e8c5c907a112462d7849088bf167422f43d18af20f4226dc57b07a10e562b0839489af158c1ca406f89b601ba269c4d300dd12fe26b806e800312fc00044c189820002402c46108ed0cb61e1832c8fc309cc3f04791806620120aac07d02a90d7e3c8835e899b00c426641b7893606da06fc17301bd1ec613487b0837300d40dc41bb806a06ea1cac30107290e261b68388862b0bf418a404b8062012a190c03706410c7e01b831e863b00dc18e438786da0e1a06ec03301b9215e1ba885680bb00e402e438b86ea)) (q (ReplayFast.packedGroup 6 0xf061e483c10e151d6e3128629077a189a3abc03d00fa1cc4014807f038a03ac312862f0c5618a4316849707ca102424f40eb85421a341e4869080fb014c01e81bf00fa070c03f8029868e0dd41bb8029067101f63ab807d106e219414c80eb0b0a0ef42d3475780fa16a441b873381d60a62398c6170d460f2434f471f80b607d236ac05903e903d60ad80f48d8f0c8c3cc88050766039c359c353080910262e085630b72171c224846d0f5a102425646b1822a009408c402980520c5a355c65f0cc60ef43304699891e1ffa32ac663085b0f2c22b842c812f071c22287bf087e0a6c14b803f047a058403f8095031a1954070805503e6025c41e811a812b07b404a81f08cab071c14b86550d070b8c1c94655838e0a5c21f823d088a1efc01f829b02c201fc17981f300b21a0c32a86ab04c61a62355c68d0c2a1a1c46286948d330afc337827f0e4e16fc2ac46838c1e190c31a80bb0f7119be05e80b30c491956314869101661ee2320c3eb0ed918660e3843e8bdb190436340cd863612541e183ff019a122c3ed423b84760a422f5c19f04ce02b413e43a18742122c2144541883a22ca14ec25f04ae20dc03f80e50539146e40784a08a2b0b2c25044b5896a150418a44e581ca04620abc11b02ae045a205c225044210da1f1c197097506f60cf8430828b05f40ba807e8113021c044848281e70224042841680d70e4c34c81bd00d60a84341406b80d601040de83930d32145435c80f3031a1a0c13086b507ca02ec083c49f0e7a09f2079c0f30caa07d412c86d50cdd01ae35c806b0576041a07dc3e50f0901ae35a86b90a3603cc32a84e50d7a17b435986bf07261a6424b825f04ae01fc0a2806b037a17ac35586b107ca127c2dc85c50b7e17042e185c7099614742b18583118e03ec1f180bb0d050f8e088888f081612b41f188ec881712ac205848081f703cc32a84e50d7a06f435c85ed0d661afc1f2849f0b86160c46385b90b8e146c1c98699092e097c12b807f028a17ac35586b10c3212c425783fd08e211ac47681fd0f3e03ec18888bc8dab0b24341461987261a642dc87350b661a0a272c6b50d721b5403581bd07ca186417d81690d0602ec08884e50d6f1ce424f461987261afc35985ed05aa186435b873f0e3e01fc0b28161076d1c7e35f82d50d7a08f411c843f0d760bbe22482ee8dab1ae428dc75b037901ae0de86b50d720f2435a86b907ca15b4120851505761a0c35c86b500d606f405d85eb0d561ac41f288e91186223c1d286b7090e0c4435f86bd093e16e42e185c70b0613a4463816911da225417d45158d72041e35a81bd0d0601b61f283c90f0901ae35a868307261a6413081bd0d7205ac06a806b00da03cc2f586ab01760f943ab851b0792041c16481a5032e1394126872b0a2a0e7c1c884ba836306c40d787328477076408640f387261a640de80f301b21274398871f0d760a8c35a8683078202ec40185190e6a15c414887ed075903ce38f86bb037a0e4c34c82a303ae03e435b86b50d0602ec40185210a3e132439786d50d5e0c8c3cc823b0766003c0b180f28e630e4c34c82610d051c7e22686830d6a0e4c34c81bd054602ec40187310f751ab61e483e5082518661c98699037a036424e83a70d72213c0ac85d30ba214b42bb888084d709ac14842ef8e8611b444341bd8d7e0e4c34c84970c320bbc32a81bd0d5e1acc2f586ab0d621af435c86830d6a11540cf829f04c20f942cf88d9093e18e415d85b90b8a16fc0bd85c70a4614142c6827d0862224405587e10622046c120824b048a015c17d86d110950bbe34186ad093e171429182ef07261a641308619037a1abc02d871f023602ac13f818d03ea09640d1866e8e3f06f4357861905de0e4c34c826100b60be40bd81f50c72063413f80bd0d690bbe30c81bd0d5e016c1c982bb059213dc337817b0bb604643d7816105dd06f60de86b90d7a114c35a868307ca0c3438f827304e21e320dec61911e606f432a471f88a60c341f283c70e3e12a42458796837b1a0c0de851d0b7e127c356c6b907ca1ad2237c18d03d906f635a81bd07ca1ae20dec1bd078e1ae20dec6b907261a64130859f0c7205ec237838d0d6e1acc2f687d90156045408d80e701c60154027807f0d5a095c0de83930d3207b40c681a70cde0b24262880691eb1cac1ce48f38d721ad434183e5033e1af42c787e288030b540b482fa87f710041fd877290e3033c14d4845848e1f023fdc87104f11eee0cf87ba8f831fec254471f86560f942b6871e8f0b02ec25185c50b7e148c28e8784885b0c3421647bd8156046a1c9c7bd0d6a1a0c35c83e5093e16e42df85c10b2a14742b183930f820e3435b47c18d721af435f87c1074a1f6418486af10f61aec3f984490f5a0c641be83388f8302ac05e80bb0c7218640bd884487271ad435c83e50d7a127c2df858d0a3a1a0c3de839d0e3e202418483930f821952478c19f05011f062df851d07ca0e7c05d861900b620741be87c083bb11540cf81dc91df07ec22f48ed88e211ac3b948eb871a0f9440a48e9871a02ec404476d8eda128a19bc381089e1eb2082c30d08a622f4082833690f3114c3fe45bb893e16ec20847f38892124c23687f28faf112443c47bd8f7a1ae435783c70d691ef635f86b90d7a1ef430c86b507ca0ef424f86b70b72) (ReplayFast.packedGroup 6 0xf9428b408b8baa022a189c473049e0c4c34887030c021bd438980bb038e025c0ad806b052e1ee4179846e88e71884127431380fa0c4a0adc2e3059e0a6414b81c30b1e097c03f815b0f850c4e38a82e1892611b422482ef08fe0b542d082970b2a06b4075424f8c5201f4317824f0c4a18b4170862b038e1efc21f832308ce189c1e0849507fe0e3425942e18c4a112423682a987ca11fc3b4849e849f18b4317807d0c2e125c31283e5093e16e42e085c7049e158c139862b08921d82139c32310ea1d7c1d9424f8c4e18bc31283c108f5058e1f2827104ea2052093c3e5104503fe24a83ff01fd040e2338480820302d41f787fe81ff0e3407f810302020c4c40440ff878a0f94209857f0b0215c439587b501fe2322043c38d09320ffc0b1846d035a12ca03ec479055201f42988241010e0634239824f024e09cc09ac8df0f19049e0c687b9031a1444120861b050617540358297035a079c0e18127026a1e0c2c741358fc2190a093c46d092605b41f582cb094616e42e285c70a4613d43a184ad04fe04d4111815307fa099c09382e109e614ea30dc5d5031a1bd438180bb0a221ee40358297035a070c2c7864707de1f6a2c7c2cf028a0bea288c2d505c61d0c035859d0ba5093e12085d50a96144437a824f0e25152e2ea86ef049e1c12288c18d01760f241f288cd0a2201ac17182970532061c0e3870d01de15f40d4867b059214de3ff848f0a2d144646a882488e7175438486ff0e2e11cc127871a88e70f940c682518b1e1e320b1c49502c5093e0e3808b811607ca043c71d0a62090412780870e31093e2ea81c703e61114045c0591085021e383871507ca0f2405d8283031a075c043816902d6022c127837107fa15b424983e5079202ec18088c3074a123c18880ed0a2e0b0416482510a2614442a1853708e612bc11182e08a2f131413f424f89260f94120854b0602223c1d2831101da124c44e84ad044a11cc12785170689152e2b2851d0b8e16fc25884a305aa0aec17d431391ca1ed2043c7070e2a0f24043870f07fe23a43b586ac810f1c1c38a83e5079202ec04385d30b8e132c361804103ce21c408440878836124c383871507ca0f2405d81d7113a021c25684af07f20b541d98297063206b40f3843b0b2a1b0a043c71507ca089404386ad0d6e1602043c71507ca0f2405d832b07f2100c1db80cf093e17142df84cb0a3a04241d2808706261332298c6950d2e1a34141832b03ae0a9c29886910a960f241f284090d1e0c7443d849f0d2616e42ca87f288f30aa403e82410eda21a423c802f00a607cc0d6861b11661fb43ab8323067d186e03e847903520aa4310818d05421cc433682c909421714291889507ca02ec30d848f04fd22ce1d3880e90d31a5c15086a888f30aa43b6862100fa063444a83c907ca11e434b84090fda127c2df858d0f1a1a4c191844303ce0d7a23cc3e5054202ec35488cd0d42127c2dc85bf0b8e14742c688c30f1a121c24586a508560c8c23c8868847f0bec11f814491430cfc19c80590715225634f82a10d19188634882a10d45186e34080bb0ffd175601c803d03e516762918824855318bc312862d00fa0aa430b8497031a090431483e50baa184c0d481a70c2a167424f85b90b8a16fc2e384f50b1a1e34315861b02b212bc45086268c370b5416b806b059a0ad429f82fb023a183c0b482cb017a04d22eac07d0552185c31483e5092e186c2ea8621031a090c124849f0b7217142e385230c2a0984164827f017e02c444384b7083e212a443c497113e1354440c4030961212e24f85bf0b1a10bc1cc85ac8f1b106c224842a855318a4316862505060cac0eb83e5093e16e415485950a62152c42584090f1a189a425c62d0c4a0cac1e083bd0f1b21ec18e87f30c5507560f987a103a911ee24a83ff0ae2171c3da828702b110261ff80ed11ba11ec2dd40ed8d6e172a03ec78d01da01f412081ed035a189c317862907fe1024312838d07ca212a427c5b9093d1026313862f092a1022076c78d0c5a09040fa805303da06b436a862501da18ac31787e10c511f5e24987d681db188c0e381c1038a03b42ce484b893e22142dc478d848207d40f686d50f1a014c3d7c03d0df61a5415086a7037e070c39980148f1b1e3412081f503da1b5442587ae901f1a344078690909706b40df81c10ead1fb635082a10d1d1d5e3f682a1092e1a34348869307ca1d5a3f6c69f0d461a943f0c3e50fb51ebe029803d0f5e0c1c182834907160ce23d7c79f0f5e1f84346869107ca1fb4407c8cd0d1d1fb63408497035a03b40e286930eaf1d5c24f47e18f5e06b4150869f0d460f9446686a101da071435287db893e1f1e249875681db00f40ea807f01da1e623d7c68b05421a723cfc03d035a070c0e3873306f21bd437c868b0dde1e7c14c83b705aa0b8c37887c7058201aa3cfc49301de058c3784733906e1cca3c6c24103ea014c0f6803d0daa1bfc34b82a10d5206fc0e188370af21cce399807e8edb1a9c15086948ec70fac0b6876c8eb71ce4250475788da16e42ca80ea80fb09040f681f50daa01f2149c26905ae0a4a204c62f0c4e18ac314862d02c711b446e876301d7106c224843680fb01f439883c10eae03ac312862f0c5218b424b83e5093e102431583230f32058c1d943c18eb60f0438183c50e01))) (q (q (ReplayFast.packedGroup 6 0x170c2c1832d02b208bc3da814f06e600cc2098411011a12fc2a4831f06b2134c2ad846d0711137e44e84de89d3229429a423b854608ea26ec2a30d0912ee1de8896896b11643bf42a785fa0a9a1b6c37311d907f61b681fc87f70a84292437186e20fea0d8c035036112ce24e88e68903125c295447b89261d9a23cc3710da1097e150825e88e7002c399446f877a23aa234c4510f75113e17e84b485630b3c158444b8bba17f2222c0a90f15106615285ea85df00341774393879223a21b4c29f10050cc62258566805300a43c14293892e0a4a194c2d30e9105560398154864f00fc1944325807e0c9a097c2d1028604fc033812b0af1002637f8009025d0aa61c7839109820aa20e9c18b03a50aa62a68345063a11a212fc26101761724148425784020aca0abc15701ed084e10282b8825f1bfc00980110af103ee1e480f9002e03ec1098169057604bc35482610c1a1bfc05d80f9002e0f9416082c900d619fc12c82fb046e076c083c18d020d084e09786a9079202ec07c801707ca084c38884e91031084e1e480bb11d203643f4412f825e0e4c1e480f9002e0f941608784825f183437f83c901f2005c0ad864d07ca0b2c3c2406380c6001401780270426083c10a82b501360da409d812e83b7097c36a40a785c60a5a045c08b0552076c053424f88a60e041e6849f0b7616fc2e085c30806153c2b1858308fa1064235847102de0cc2053c0a70cbd076e127825703b6058414d82970152022c19580f905d2113c04b84450886051403f825f00fa0c9404b82e905c61fac30c8477069a0d4c1f887d105e2032409f444f814e1c120edc08b03b6113c1c0846e84af076c12781c70116029c1c08705089e11ba02ec7870386095c02e802703d911be23687ad11b6168c138843b8b161e321bfc0a90edd0d2601f832480bb01d402e8786862720dc432807e85db070c176829685530a940edc37f0115058e1c087cf07fe16ea045c163049e0aa4045868d049e058c154808b0ca20f94407887b0d261f6c0ed82e081170a9418986650cbe022c43d8660862711b424983130b2a171c075833d835a1f543a143138b1216e41a4878c85531964152868682c7093c07c801702c61a1a128c1a30f19058e07c80170d8217bc0eb82830dc20f2405d83e502c6127c37385b90b7e071c2e3851d0c320a5c1cf846705aa121c257416388da0f9422487db04a20aa41108183034a058c0dc839109f1093e07c8313002e0cf4127437f814e1a321a4c27109410cf6053889486270c4c34082a30ca10c4e15082a50ca50336227846d01990c163d187428603070421f42ef801e1fe2153c30b061e1ca20b0c29b02c20a5a127c69b05421a1a0f4c1a30fe21e320afc4a70b7e14742c688d0820b0b240d1827e8203114c186851d0b1a0e8413a87e281ff1ce425140f589d612a2054c03b007a0a6a053c3c9020901f60f6802703e5014e0d481f4802f005c38b8053014e093c00b807d0e3a1bf436d860b0e120f241f280a90e2221ec38d844904a209c40b18197034a1f041c7839106fe202c15440a991d214742df83e50176183437f881300d6056c32682cb11d5029e00b869680a7005c434824e802f093c03e8313002e014c15080a70d42225405d83e50eda127c2dc85bf0b8e1474461848704e61a94128844908da09c447140a781162252029c24f002e0c4c02987ed0d1a022e1e280fe80a7005c3408497049e0c4c03e889507ca1db424f85b90b8e09cc3498757050a0bba00bc313049e01f405380f50792005c2ea805301fe04040f481a70116070c054408b81160a6c37880ef064102a60d380f50792071c0f384730f061e4c077873305320edc03982f505e2057c20280a907a6031c032814083d317540f686d5037e1ebc3cf830706920c1445041018326014c2ea83c907ca128c2df851d03d202ec08083a5031a0c240f686d5037e1ebc3cf8307069222820f4c68b0d2a022c0df81ab0b361b543cf405380a607d40f9818d0352071c1f28193094616fc2c681010d2a1e34349410184c611ba00bc25905e6040400b819385820b14335410184ae097c1e480ff052e0a6401e81bf03d2040407786f10e6504061838349060a0e2c19e4017802e1a543bc8263034611ba00bc3c907ca128c2e18583114e16e42e3859501fe014c141832b03ae231c00b849308da222c44c810104c602ec23787ff031a122c0f881ad087600dc26e41018bc60a9c29784be802f014c00b81010d261a3c084c1c709d904061f284a30b86160c46383c9114e16fc28e83010b72171c13180bb08de1ffc0c68487072207c44458899038e180c33d84bf032612ea07ac70701ea0bcc170854a81eb0a5c0e38478814f0c4c127807d00d60b8c14b81c7014e0f2423c8706814f01ac17182970626093c03e80a710ca040407a854b05c21c1a080c1c304be07a43c1885c81eb0b8c14b81c3007a040417086950df6056c03f80f50c95040617182970386071c01e86930df2056c03f864901eb1b541658101031a123c23740a785c60a640678297038e00f4189824f00fa0ca405382bb059e03d41f280ff09461a3c387870d0c8a171405d846d02da132c45e84a502120c241be8041067903d6380864307fe1d8a053c2e305321f0c05380f488f30b843824473901e0b0405d88eb0e1e0b84386446f8176) (ReplayFast.packedGroup 6 0x8de014823680ff00a403f425b890e08fe1f28202847b0b2433f4131827a050c1ea813082c301a410b88610056050a03ec0a700d5016624b80590d3e02ec24380950d45016624980590e261c1405d8487012901761e483cb0dc9016601480f9092a0b8402c823d0c32071c04b887b01520a5c3f581610f02017417882f5106e07cc03e8477012203242988142847b0b84243865f0cc602ec04ac3e5047d016601486610f7e071c177803f06920dfc21f829702c2001411e807f012a01640d5825b03e50d3e16088d8868f0bd414c42e189260b841a7870501760d1a1a7c497069e1a7c24a870105c20a9443d86e1009211640cf84850912236421582c10b2601ac28286d9014d0d3e05d82e1068f0a94190c4850912067c22a827d0a3e1cbc21542e1854a075c24384890e0e02ec2a7827d0a4213244618714851b121414642b982d2042a147c45508550a3622a887e847f15b446141fd861a155a0c0c17b0bb503061c6820280531bfc37a86ef0df6030423681810de223742e885830aee172c39580cd0dbe00a41ba838d077a0f9425d839d0c460c2440e418186ee0de41d94029805219720a7c17b05f500a601480c1829e1be2014c0290d3a1a2c37d86ff018222fc0c040c1851a168427f823f0df61a2c014869d053e1bfc460806b059e06cc24d84510dea098436285f305ba0b7c0608291090214a421085cd11260ff40fe87ac81830b54014869d06ee0de4067828f0c460364060428f8d1600a434e829f047e05ec17d824103c6010408c428d8df61bfc23680290d3a06cc24d86f50d16098414f837706f21cd42e3829111ba033c06040298dea1a2c014828d0c460a9437780d7833e1752014c6ff0de2035c01486de82c7171c44940d78dea0ffc24a81630c460f14147868b054a1bec36285f306d611641c0819f07ba0fa43b2847108d6150c06b85870b56174c20b814b09d1035e02483c50df617cc1b584cb0a0a1b3412584d501ae1d42147c6f502c6188c37f83ff078a1a2c15286fb06f611540cf8409093e11ec2e286f90a0a22220b1c6ff047e1a2c37d85f3051e0aec16082c900d619cc0bd82e30f3a029c37a82fb01c2090417086f9039a0c8406280670236050c020805107b21b7c1e18162851f0a3c37a423f8d160d3c1a883470bda0b2c37a86ff047e0a9414f86230d3a0a34378828f863e1bba146c37706f2217a11fc68b068e0d3c1a885ed05961bec22a819f07ae14542e4827884070c3440d418b831607420f2c2690a6907861ff81590802104a0e5c19f053e07820c0c29f10a5053e1bb837b087903061da86f0800f072c0034081829e042a009c5110f19001e0038013069a11d41718180800f004c1a682d1001a001c101853b001e0954414821b042e21841b1818d08ea060416a823702fa026c0a180ab0192015c04080c10d4d020604084d303ca1a54349869708da1e3424d86cb0b11079614f83690a32147c39a872f10a610c4382830d0dcd060610182d10a76003412a8217030e08fa040c4d30cd2197c33286530cce1944249841b08da1e3413085890b2616342ca85c70e9e148c2df8437095e127c14283970fcd004e168853b0406003415c81290ace21b416a828d002609540e582170cd219940c6843a802714ec101800d051a115400982d1031a095410b4013851a0034296801305a214ec101886d05aa116c0c0825503960b8c11b808101820a7c34686930d2e06cc3f0869081831a9421d86a8810305f404080c10f1a156c21886a50d261c1436986030e361214188859b0a02168c2e581e5096214ac38940c18b12171c06086930e861a5a060c5930a46162414786a50182152a147c5c70e6a214c3a186a8851b0034168853b04060ae4094856710da0b54333825503960b8c10b84d30e321a9c0c6841b0d2a10ac14f845682a3067c34940c18182098414f84550156050c1ec8217031a127c2cd85bf0a4e168c2e5858d114a10c42ad82fd0046121414684dd051e18bc04f84b102a206c2060c261053e1154055813d023a050c1ec8217031a04cc07c849f0b3616fc2e185270b46163445284310ab60bf4011848509160a343e4828f013e030426081b10622054426d8344839717ac006820305a214ec12a821b03960bec29e843e8bd70b44006814505ca21b22eac0bb07ca0f2424f85c50b7e148c28e88008b9316fc246858d08550a362468485051916f62ca85c70fe6224c18c8866846720ac2584207846611da0f2c217031a120c0f2837d040d166e392873906d2127c05583d9028514ee168853b10d9159e006882904b61ea22adc217031a10aa2a7c667033e1a5221dc7430876172a2a5c69306d21a922a4c2610fed14ee0068065046d134e269844d08aa1c62269c6670892199222bc26109a61f2a158c45508ae1ba20e5c1870316072c2fa82b08a6b0b5c30e4531869a20ba297c34d0ee114b6168812d0f1d14ae125824508f1149617282b68a2311b42de4389861a0e22270c3e509c113d61f284f48a1b066c28644f9896208bc25644f58592068c262882489e7080410b44ed825a0ad2231c463056501860be8061028512d622684b489a714b42c944b58836126c0d98369110610e221ac0550225021e1de80868713066c25a4373853e10d218fc3e5094616e42e388dd077a15c41c6849507fe0ea42df851d073a)) (q (ReplayFast.packedGroup 6 0x3a414d45ed8d260a7c0ab45eb8d26054413f45d787ca1a4c3ff848f02a2145a2e9c5d30ba31a4c16082c905961aec2e8867a8ba702ac07fc3e50dce0f1c38c838101fe160420883f9064a11bc1d9870c8ba319242bbc0c3018a15da2cdc2c91089031e38287190dee1b4c301862b0e360f940fc87050c56031c259869301560f942d486bb09771a4c03682c90cf618142ea818d02a219940ed835c896718ac38c808b0e3510e617182b2875b098c160827886bb0b4c11b82570b350c6e1658438829f0b3c171814e85b3019403382370a7e15f2148c1450a4a080409c821a84cb00a4132423b87ba127a106c2c5094107e612786e683cb0c7c38641bb8eaa0ab20c1c12d0965047e1688525028102e61f2853c810b114c214406f815a02e200cc0d90176098401485650ade1cd42b885230996152414883ad04fa04340858081045608ec00c8085099a01bc18d84fd037503d601482630e9d037607a84ba813f0ab4155811f024207e2010c2d900420b5c3d881e5055612bc04f818301b90766106835d086106ee0ec81ba8b9b235c246851a8a83092c0f143a587de127c2e180b509920e9229dc2c90a7505b60b685408b931c5418f871c8abb1e5c24f45458a8a157212bc2e504ad0dd62768374829b0b6c156814d0961118e11b84628b67081412a821a8a4b0b440a282010a490b6616c82ab045212ba1d4c48d051d036e1d583a901b60dba19ec5950b8e0cf43eb45b18b2a1cd4236845103661d2a0abc2610b3d045e0ab81168b53204c39e873a87c706941f1459b8e9a01fa2b4c37d08f90f2e1e5830d08a622ec214848b094215a4057458f8caa1b922c3c6790dca05260d187e2810305240404577800e15f2296c69306461a3a268c3df115910de1ff8436896719ec00380110af910e62ac80b30ae910de26887f7086e12ca1f6c1a30a350abe435813c806f00dc01a8438819304ac15780c9005617d2057c3cb04060fb405742a9871a0aa2031c34b00c5121e123852c87cf0ef41f342a9890e0aa2119c0290465018e039806280271124009452d889a14b21ddc48707751506165864089cf0b74273453d859214f2190c2cb064110d6181854082bb0b440ae412f800e04ba1fdc02907f5097e014825e86df00dc1b7401185a200421d0c17f086908d601485b0831708d40c5426780aa07aa05cc26704f502be1e5830d08a60e8421480af017215022bac73d0501159e02888388677114c2b34317862e0cea2b6c0550235159e18688df0861156e236844911c514b60cd8012886f15d43d9442f861a14b424f439586060bf42174227845610da0fdc22703f503ce079810e84cb09941ca874e8aaf071c0f6454b87fa12c229ec4c50e8d07be0d381c103dd14ee1eb87468a5b14b42df453580b61ef2296c58d0a3a1d041ce41bb830606ea294c0bf0ea5148605888b88a2b094c279451188aa127c27581bc84671cd42e382330b65142e0c6878c842702c428540118256084c00844e986be00bc19f44db817a1cb2260c0e1022d0bc61788118801f003c43144578252115a25dc41b089a21fa049c0e9022e045404982e087b70ff41ed449b8e3a094433f4495819a005223dc0c50186169a0bcc05502f2044a23ac17308f5100642d840105290eee45183ba86430fbc190429b853620cc14c445b85660a5c0e9c23503a5115e0b9813c888b00e423a415d801604ac426807e826304c40ae813c87cf0f9c05e884686df0dbc36e443b806600dc1d685fa8843019c2d444178cc20c7c32f437f818603142c24347818603142d44321817a1a642cf42f182f20b8212dc1c7053a07ca0c4c2c1094103ee0bf817700fd01660bd864680530164014841706fe116c07483b9007e0c94048c299068e0bd402b8118805303ec02c844500521b1c22b8091092e108437540918d36096c34f4029864210ec074839f0f9a09b414c8347076e01ac0e7807305e60bc408a8119080a02ac048834b06a611940c480290f71111622286290c4a21ec12d861e88af1a8c24b87168843096c384439f81d21e7207dc39f093601642108457015203ec136439f8e2e125438540fb80b210840bf839f092a1c241de846f01f602ac244c05702350e7e02c842102fe121c244870107ca096c25186e30b8a16fc02b85230a3a046c055827f073e06340cf81db0d55126e02c842108ae0b04164806b014e00f4136817f06a208f424a86768903045408d80e700aa01fa23dc17900fd096e1e3825a87870f0c1de83c70dc50f0e38083c30dc10136062804d023511ce02b847288eb015c03f447382f2046a22dc8170926125c35244578eb2125c24a86a0888b18bc24b86168877071c3e644218c5e1254313437f86fe124c24a870c882f18bc249862a88130b0435a415b82b600f40534401838601fa1dac3e9093d0c8601d803f077103ee384871704b61baa02cc32100b21c5c38483c901f50c8602c8321054a19a2190c0590cd21c2405d83210e3903ee02c84870e1203ec11f86ea86ff1c6c24c871083a3061c0e841fd879607f2014c1a3033e193a003c029000d0dee014878086f300a42c7429d80520a720adc02902b50dde0148472862700a4189414580520512136c02904d90046014801086eb00a42eb436b80521fd212ac02904a90d4601485f085eb00a441b42ef80521e6a170c0290889) (ReplayFast.packedGroup 6 0x72c02284c282db0b2c164864b000e19f20aac3ff02d9018603082d08133014401f815505f5000e0018098818f000c06342ed80060d72148c0030521047e001811e85b3000c2d942d18006118a161c0030a490246001809081f7000c07d429d8006120212dc00304b50956001837a846f000c1bc421b80060a720a5c0030625051600181448183000c10d409f80060daa03fc0030f2501e6001825480ef000c1a8407180060bd2031c00305dd01460018236807f000c03f403d8586027a01dc00305a20d841b28067025204ec1b58161043a1c84100806300fd00e6201814b082500361f780bd059614da005c3e508a60c34028848b0ab9000e001800d001601e403b80710eee00e42a9803f001a000c01d800b007a0ee42c2403d801a000c00585a707ca0f1c0604039807a01c41c5803f0072000c18b400f8602003a157c557001d07be0f7800e850310cc22d42738fde003a137c873001d096e12d800e84db21d400741d38866074a084c109001d099e139800e812f025c0074253900a003a11fc885001d086e136800e843322c400742159112003a0fcc799001d073e0e7800e838b071400741c18382003a0e6c1cd001d0756191800e838f071c00741c98882003a0d5c43f001d060e221800e82a310f4007412788660c9a080c433064901461e3823e807b01442ef803d007207cc12c81f1001a000c0d540518c120d3403c803f007a11dc02884470c090146306805103661f5c2cb858b08d21792079c16f01e502a605b875280a302a42f4400f8e26072425981c9001e1a4c02886a5053e1994080805b0e0a20fc08d80ab0ba211bc0ea870c82031b9c3828719078e072400783d90d260404411409980b603a4418878901f5014638c869303920144332800f0e0a0fcc04c86e7078e0404093409980b60bc4074832709d20d0438f809910ad01460eb84d30d26003c1ec818302a20fcc02880ab0ba2079640887b683071c643738381064a1a4c0eb800f07b2166c33d81830d760b04382871b0fca07920e4c21b0a2a1a4c38c800f07b2072435d88130b7e1714291821b04c61d1433d83ad031a16342d480ab03f218ac30282150dce114c10c84250e0a0f1c0af42198e321a4c00783d9005216b404283990e09085602d871f0236094c23a83f28393086c0fc862b001e0f643498605039219ec25485c50a46085410c805b0e8a068c13082810d4a02ac17684750235086637387190392003c1ec821b0cf612a42df858d0d260524382421587e6003a0e4c7190d26086c0fc862b001e0f6410a81c9031a06a40d3857d0b9a12a422985c50dce148c02d82790502098405584c10d49072612c82cd001e181410e81c904320d9c1fa820107aa03ec3e185db06aa099c11b4215859a07e4315800f06ca08540e4852f08c9072612c82cd02f606042bb81c9055d08560078365042a06a40d384650b6e15f4008852e843707e431586930ba2003c1658649057605ec16086bb059219ec0e4813d07aa115c003812b0afa2154302836b0392003c10d821d07e208040138361013601fa0fcc70503f201b434941f98d260b0435d82cb0c921c1438d800f07b21c6437b86d30c0607e2089c3850496120a007c719001e12cc31586930dee1b4c301871b02260b2c16086490d761c141f281f9897607e20e4c0070c0a0b62089c00f0c561a4c259806d0e09003e007870481ff0ffc2b885c70756056406782d50531003e34983a1001e136c07f86a50226199413780510c9202f42eb40518c0a05ec239811b022a0bd402880e101ca15f40e4807e84df03fc352800f09b60f9438c83a1064a1b9c1c085d30b86160c20883f90e360c7c42f870c8307029c17182cd03a60aca089c0ff0d4a003c26d81130bda1c3207fc00f09b60f94349826103060a7c332826f0c9202f428b818d098a19ec12c871f01fd13161f2869304c2003c26d826f0c9202f4262810484df1a4c00784db03060a7c33287190742174c2df869304de040437344db8d26181415d82cb05820b2432486bb0cf605ec410813f046e04a41b582fa83071a4c13083e5001e136c2f586490be21c6c25185b90462149c41a817b022a033c3d886bb059e04fc0c181428be31ce42e945eb898a1cb22e9c3e509450e8638283bd0e1a17ac31583a10ba61b9c007869301261a9414f866504de192416580bd03a907260e482968bd70f2438245d3878e1c1228ac6930cca134c0a885cc8743003c349870507ca0ef41e3870d0dce024c35283a10c920b2c26dc4c509b50e86349817b04de045408d866509a6039c22281510b9a0aec16082c90d76095c33d426f82f6016c08d4183823a1a4c13b81a302a209bc33d866500ce01a40c0818305aa0ab435d43778352145219fc4bf067e1dca089c60501d20e843ca878901f60ddc089804f0af90cfe1f18890826f0db425640c7826e1492007c7050156031c2e885d3001e016c0ea8327067e00b41af41d580b60f9434984a90b8a148c2f586bb073e1a940ea8261020a19ea0eac2cd04b2095c0ea45eb8d2613d43dc867b0537063412c871e801f1c1434985d107ca02ac332800f0d76098c40985c50a4617aa007c6650d26174438283e50156003c2bb867b033212a42e2852304fe098423786a5073e1c32007c7050ba219242f6800f053517b618f871a8537199438685ed0d4a)))) (q (q (q (ReplayFast.packedGroup 6 0x2bc1a241fd815e130a0f1c0af09b1074e05784d4831f02bc2aa4179815e12fa0b9c0af0f21059e26680af815e1a22010c4970041058e226825e81b7127406d4019854200620afc2c907d9053e1e682f0828b125c457411d892e1dd2076c2a10a91032603a80fa815f1bb4014800107ca1bf4076889c810b0b241eb408188da16242c685c70b4a137a03cc081110101de22a819f0b9901be1668079042d00b61668175028a027c27940018e2e01dc35c802d059a032408e8647015e0004020c04105220bea020c20f00f1000603b86b90e2a0474016864701921a4402080010cc601bc120820307b214c4103808508aa067c24f85c50a0a0852042c11d0c8e00b403b86b9000e1c5417c82cd00f2084404f8129027a11ec31480ab048202bc34880410002198c37986cf08a2074c05386a304c2139c0d98503033a063c042411d8d221c0c0208001023a198a064c6910e06010400086630192191c08ec2cb017a1dec2e2852311e1032603b86b9026600b405782cd09da21541018257046d02be01682f3019101be01682cd043a1f4c0374085810a01140f184ff0b62058c06783f902cd021623684510f2216c42d0847e80ef0104348826300020d3c331406f805a001c03380650b4e01441ba40418e061a440008663054a18a4020817b0c8e0b2c38a83ef017a067c22a81e48083010400086630d220a7c35182a50c5200b410480770d7201bc17d88cb0e060b1c05e85c50a46067c412406f8e2a1c0c00086630d220a7c35182eb05d20a94314802d00ee1ae4160819f06761ee437280ab088a046a020c0010cc61a4414f86a3054a18a4016809f01ca0bac14c400180de18a400080170dca010438a406f80de191c0168209010a053c0bd88cb05f6032439f80af023a169c0af823901be00fa0afc06f0c8e00b4348808502f6082446582fb01921ae416087150e0607b440f818d04e104760168085034e07b4016806f0c8e1a440428001029e1a8c0bd820911960bec06486b9058204740e0414f80de191c016815f02e6021410488cb02f6053c17d80af00e2169c0df87aa82e703840618179007e0ba4200415f810a01bc323802d041205cc46587a6810b0964016406f805a096438187150d220fbc165808500de00340c6871f0dca0c34229815e823b1a44130871503fa09d409a40858c52000400b86e50e2a1c0c34882cb0de61b3c2ff82f480df1a4438182cb02660fbc05e806f0e160f041df86e50ef61c2c1c6802d0b8a16fc291851d07460c244068127012e1a8c130829b04fd01be05e83ef059600a438a84a90b7216fc28e858d00de1b94024871680df0c341d1848b01090006000864700de1ae434882630b3e1c0a037c69100de000432382cb05c609cc05387150e2e06b4059c7c7094101be08e80010c8e0b2c35182190c5202cc037421981f600b40ddc2cd04ad047601682cd0002191c12c82fb05c61a8c0ab870280df0f5c3964001805a096409982d300021ae403780c905f501be016800705a60514161812b02720ddc2d340018d22000411885b903110006160811d0c521b3c2ff81890b72171439a85950b8e148c037873b075a02dc0cb800109fa065c0c68263058200a4016825903ae082436785ff0e2a1c5c44c802103721a8c3eb82ae823b00b4169813304b205ec0c0869101921ae408e80ab0e7604c639385bf0311047613182c105aa00b416982090d9e17fc098806500e21c5c351821907b204fc08e81ba8433098c1608029102616a441a85b90e6a08c42e380208263098c1608143027a0f6408e8533102502be00280c500ce04c2016c02d0d2101761ac83150a8a0e1a02cc17f0ad900b638a867900b21a8c38b81a3059200a409a84a10b7216fc2e3858d015e00b2020c71700821c0a02cc67904320a8431481a30e2a098416487030942171419d85230dca041402e80bd00b109c619d86e4843319e4083c2610a750326323805102fa0b3c03280c9020e04f439083d510a9041e06483d90c8e001c02882e30d4611ec34886290a62041c194836508c9041e15082610156041a064c64700a20194003817d059e050c08f847b0191080e03c809f042204a408f41fd8d221c5425085b90b8a16542e3852304f61c5c3a182850fad07ee02a8118839b03ec08c410d80a20ad207ac0e5007d034e07a858904a1024615f827e805b0b2425085c10ac61714291825103460824381858701a6024406080e100ae05fc2d3811b04b600b4331834308aa0df432d40d38c521f1415280170cc502be0e6821910760a5a02ec26106e6041429a86628093171c2de826680830c3422985ff0d9e1bcc195805d009210a4020848b0b7e080c28e83df015d0126195805d061a0e9432385ff0de61b3c17a85890b2616442c685c70a4613242df84d111521a4401480bb0b1e0b2416081fd0a4201ac247848b02b61a8c31085290fce065c1f187290a1211ac22f81fb095d0106195805d093e12841ef88a9061a17fc36786f308a60cc43f18429116a063424585430aaa02bc2a3856f0ad6132c2a8804106660bfc34880bb04e20f8c069810c80830cac02080490cc61a440fa82590b0d0bd646f83ca85e3011c19a42ef859615620b6c2c102da1af2168c8090e29097e0d9841b053e098401480bb04be1f9c25a850301b2035428c851f063a1654263854d0816) (ReplayFast.packedGroup 6 0x16f4347408f878e0f940cd842e80bb075c02e84490836023c000802904c6062404b85b90b7e17040cb81a50b2a171c44d874f0b1a158c01b842901221c24224814a811f000404785b9093e0f94346408f8d2e11b42e3833d011d025e22481350f1a0b042c4858d0d2e16542e385a50295023e34b81450d010176224841b058a0174236815f01a6146c2ad80b311b6178c11582d705b6065404781390371017616282090836032c34b858d0e5e00a4131805d0b7e124425383970e11008601086348123106c186831104e900861608029031200842dc84530c7e190c000864d00920242010c2c1031216fc2c68021013a0394128813d012e0c2431b82a10c1e190c0a4863f04de0244000409d804209643268209031217042b185bf0b1a16e42e382310582098c014863b0bb2075c0a68899025e119c236846b012e18dc00782d7023a0a8415683cf0c1e014c321857b013a049427784f107c608541888430804306242e085630b8a148c2dc85c704621cd41608263005218ec2ec81d702420eb413d864d029a2264010812f0c6e11b404b414b8926106c01b888b08da22640974143845e089a09fc625002e050a09ec1a3086104ee0238172827313ec0bc412f88fe11f40478270824f06b443b81c681db0ff41ed84f900c200e40b840e58cd619d400080ed01ca19c2076c67f024e19b407680290cfa00042f0867507ca006433b8049109d04b60d984690e6e1f5a093c67d000203b4093867507ca19fc335819301160b2c035863302b6029c32786b7035a0b8c2cb85010fae07740e78241046d03fe20c84550b1603fc14784310322113c24680a8824f19d433f867d000203b4335811f811601b200cc3c900320e4a07fc4590e4a162c39c8419032206f4448823b04bd03b6000867507ca19fc33e849f0b7e163400586710c2603b4327866b0052166407f40ed800203b433a867f0cfa0f9400587db0ce2127c0d6805b0b7e07c42c6850a81db000433a80ed0ce219ac014867f01ff0f9433e849f0b72012433b80f5871a0ef41ff823e81db19d400080e5801619f200fc2c5094216e42e285bf0a1e163400f406380c601aa070c2bb05821a0c17d40db878a0552069c305041903360e3827305d601c412a882680a7013c02940cb89361a5a048c645063e193202ec26301d9000e02e8003025a1b8404880e901950246001805d0dc60e3434380cd01b6106c04880e10aa6061c0d380a70ce21abc06986e881c30384065c78903990246001805d019a06a4374800300ba1a1c33882c901b603340c681348007033406d805b0006049c274406384c6024202ec05d01d203d202ec12d00ba05fc031405d8002033408d802b01ea039412a80e101b61e8402e80ca81eb1e2407d8119019a079c02a80710529017602e837f01861252066c12f035a06fc0e180f501f604e409d80cd0e2e017434b864d004a0fac25485bf0a3a0f9c38440cd8002036c09781ad037e070c07a80fb027204ec24c80cd01561c1c1de838d05a203fc2b240cd825e06b40df81c301ea03ec09c813b07fe036c06688930b9e158408f805b0e3e139412a413b81b60dfc38780010c8a1c441f587da827303a40fd80c481eb03ec02c80f5022904be10d81eb025b0154031c07100c5047e37487d70dd503b615e81e881b7096c02a80c0818f0d5c22740af835a033c064409b85821852046c2bb056501be003813e80d301841c6839d065a036a030c061082501960d68289075e0722030c08d082101060558104807707cc0fa81c5031a03ec3de827e804f071c053402585820b2c11e86bf00121932008c19d016e1f9a004c00700120d341a98205002215e4033806f0056009c012803b0082046c31740418e12001c004834d06a600442bc820500ce01bc0d486690d2e0b3416c818d08c210e4354860b085a02bc0d5825703a100ee09d82c2804b001c004834d06a600442bc820500ce01bc16682d900560182004c2cd0076080c02080c7004a0024096811f00ca0432012c00700d2050409581290af200ac0b08025043a08041b1809b007d010601d8007025e05ec1618001027218bc095802d0af206a434b866901ae1c2201dc03b06ca058c004403b80760b0c3848007059a0104194805102960adc108813d0d2e017431782cd065201440a582590cd2035c000404180760b0c00382cd031a010416a805105ce0b8c03286a9027a02ac01586970af2030c052862f10d21f9c28c873501da1c440d08405076d06861e983b6807704b401d800880830b34020403b800e04ac01d85788297001c10e80670a7e15e206bc2a501ad048e15282c900d9010e0d080428243068c2e640c980520e0a022c0450a81031603888410295017e41880e901920b8202ec0c5018615e201ec5630e5e10c402e8482803f171c11882c50336091c22a88cf11c2143414688b70322076421888e3091a122c0418899003e05341b6805f007a04841f084ab07a1048609081230521058e1a5835308c9050e152865e827f0d1c003813f028604ac210404b899e012a057c0af02c50a5e057833e803302bc00c403d815e00f2148c0af0e510a16057843482e302bc0b84275815e0aa2138c0af0e45097e05782a6849f02bc1274239815e221a0d8c0af0361017e057805e843302bc26e4217815e227a10ac0af0979083e0578542840f)) (q (ReplayFast.packedGroup 6 0x119c291870102a2003c01d8849009e0c1a060c05f00061a7c014813300121c1c25087a50b720ffc072405f8cbe04cc3838077033e0f5c14f8825028a1a7c055809300bd02e607082c9013d01b632c83730d3500961f5802080131c2438b83e50d2e0094004806d054218bc14f86690e3a098400586eb0952016c2e285bf0a46163405c82f9013a0106020811a8173016c38f850b007501b6384806d023a030438e84530dd604b438f87090d2e0024130871701720272036c06d0c5d04b634b8025001209840c682790e4e16fc38484a907ca1c5a08ec0c10e3a115433440c181821c22065c0510041030638b806d0c5e1c7434b802501821bac09080770b9a19a40c6809d0e3d0306005871c80db1c5c34b802500d902260b780890221021607d80a480131c5c0048131010a1bac0058708810b1c5c00486a90cd2000c3178697004a005c0368708801b098c0424009823a1aa434b871d004a002431782a500ed002601080c10e2e00240358697004a1c7438483e508aa067c0058511028a0794375839b00ae0032060c7090e2e1c7422a8697033200941f283890952079437585bf0156163406580c0821b091c086411d8e3a1a5c22a819f0e12043e16583ef017a0792086c45907ed03c6086847f0442088c11a40ed82ce043a033c06705f500860438021000203b4325800101e218fa010c64b0c9a00842da8631026a04b415d84f70c6e0b8c14040218002008431f864b01e3002c3214021804203b632183e50c96021c014864d0272127a010c64b004218e4043864307ca1934224841b02be1f6c04e8045023a06b4413809880bf04cc246848b083604dc01187010e1212841ff85b90b8a1e9411f8523010e1a7c1e2819f04fe189405580c080470cac24681330ba617142df85230b1a00341de870f08aa021c0de819f1059003609985d30b86160c2df851d0b72171c2b883e5083e107420d83030916121424687ff08760e74211842500460c4402f8711010e1384006821301da0a4202fc1330ba6170c2c185c10ac616e42b8823107ca17240788385028e0914471822f00bd051e1b8863d0756051c1b740f18ffa16ec078824b06e104de09b88d30dd60c7c371413785620f0c1818485091a1c1c2fb86e10e021c24250838107fe16e43fe85bb0462171c12583e907ba053409b4145894213ac14740c1818205fc24441398b72012407a864481ff0a940cf80fe82670b0404341318032199a072c0490e0100b601680e480a7014c07240cb8412032a004c00901c901be03780e4825707bc072412585da039208ec1bb01c904060ae80e4800f001c07240f98bb6039204fc09f01c903be42c80e4816b08243be40a38422039204ec25901c9019e12e80e480a30b4c072402d85a6060200cc707003218b4028864b00c61a5200cc6950e0e03e405a864b00021c1c05d80f9003201ac01680170dd20f9416085d30b7e14743ec402d803201ac38380bb07ca16a200cc7070176181c16780ef0e3a0f940ad86a70eda17ac00c82c902121c3c0728779093e019c0d4802d023901463838051059e01ac31680030d4e1a54099871d013a0002028c0010e3a1a5438380ef0c5a000c353826102f604cc1f2809d00d6028c164831f09461c3c2e28523020a02ac03d805904aa014417d40a381ca1de40038053002902761f282610c5a00a436b860705ae0b042e9831f0b7217142df87350462171c291851d055a02740a6854b01460a4c0c2810109ea09fc3ec8779031a1c7c3744101816212e2077c71d00020404164831f0e1e038c316806d01de1db4179886e8203000438e8779024a0c7c38780ef0c5a038e0bd80c301c60452077c3e5094616fc28e85b90b8e0c7c38780f901760f2403688c30a6e1db400b818d055e21bc077810105aa0eea092c77901ca1c7400083e50c0e0b04035812b05860bec07082e705ca1a9c0ae80c30c5a1db400c870f093e047617d82d5046616e205ac6950c5a02d400083c905de0c842df80170a3a1f743744063817a000403186a704c20bbc16585c50b7e055c291851d053e09fc333818d0fbe041437487790e3d018e0018667000202f40cf871d0596156418f85c50e1e148c1cf806280f701ec0bb829c821b08b4117823481ef17e407b8073021904260b68014814b0464052811a81e3120c112847c81a70e3401480d30f690216042853881d304c41d640d391ea15ca057c1d503f202bc0c140b387ca1b8204dc62d07ca026c15d84a30b8a148c04380b30c1e0b4c16780e500d6098c005861f002e1d1a04dc6150166026c30740b380520f9433782cb063e128c31385b90b7e14743ec861f009218b204dc62f0166056c035809b0c5a0c7c005805d0c4e042430f40b38c5e00a41f2861704c218b4005849f0c3e16e42e180170b8e160c29e80e504b202cc024862681670ef40f0405f84520aaa02bc0e90532017c02b8070813b09a416b82aa80c313e403081d28123125c16f8217036209aa043c091010d025e1f2849e808b0b34072404385120114021817281231a3434a800b000101a624e8068810f021c34086950d0e000434b849701221a341f2849f0b72012407a868e81231a5c000869508da1a341f2849f0b72171c2de88dd0d1d021e34386950d1a000434b83e5093e16e404380f50d1e14b40fc83b304a603c43594087810e) (ReplayFast.packedGroup 6 0x154004800308aa091c0cd800d010e00a40af82c9091a0c0c20e841f09421434467875b11c60f5c13f85c50b7e0d6c04183810b02172c238850f0b1a17bc23c820b027a007c0ff86e10166141c1cd8038800f0a7c01640038002021c16480550012003400380170006114c00c802d00a2022c31240038dc21a6c001811f0135005e02a808703460b2425085bf0b1a0e5402d801708a600642fb8040802f015400482c9094217142918261020a02ac0d181350b7e16341ca85c10ac616e42e38029001a17bc37080b30c3e0c7c00b80b1017e212c02786e3083e0a7425b821f038a08e40d58249070a040a020c055070200240d182c902be098425083d710f2122c20e841f0b7216fc08282430492171c2c6823908620c2c1878479041e12dc1ee80428033068c164833a802f098402b400d80020034002808700aa11541238009090e0b2403b88e3054a04fc233831f04da189a006c0550012021c0d182c9094204d42e28523001a197c08f8040801b001400b800d100e006403580270d3e02ec30b405b80aa0024043808b020d01662a681fd0806224a02bc0bd0ef61cf408240558e0e021c09880010246001431640538222042c02380d901a2078c26b402b854a16842d585a30e6a148c35b802b07d200d2028c65f00061a7a021c0a107a10106002861080430104010403f808600fa026c2b905f5012e2e285bf0a4616343fd40218042028c15b401b8942127c1da823b03121124016841b08fa0e14206840f0096138c2c4878d085209dc00d81108097112423f841b00521cd42ca80f101d609340da85130a0e23bc107404988da16e42e085950b8e158c0db889300921d0a019c5c700520ffc1e2803308ce12b2019c5710e6a03641ff843700660322010c141004101160ba8020808705f401040418252008201cc03900c100ee1438042806b035c07f403385160192017c263069d004615280108037006c025402d85920482015c033006a03242f34025854a1752011c4550c59006616485750941005638080d90d3d001e098865f00161962002c009004a00140988019010e153c014871507ca008c00382c9011e025c2e480dd0dd216e438785c704cd001e031802102f604c40288007007e027c17d82e500e201ac353829f01d1001e03180210e2a0f940bd80df000e033c073870f063e0ffc1de80d302120c342b386e8800f05ec08a86b10156042400a84a3000e17142ce806a80470014012808700c600840bd802300a2019c0128005010e008c039807500c600840bd804d0056042409980c3020201aa015c0050e2a009409885c911a61c3c3748005004a021c031802101c6008c039807502f6015c2b3844500fe001c39f402380e601d403180210e2a0f940bd81310592023c2e480dd0dd21c3c0ea8567088a0d7a007c22308fd00160128009010e00a400080970b7216fc2e085950b8e16342b1800508361124236825108d200dc44987430f5a11fc2018143070a09c2002c009004a000400580970b72003c1f285710b8e16fc28e85c30b060014015858d010e03d4371866108aa067c1478023021e01ac0108007024a0dfc239402b810e00a4012800900060274029802b00b6207c09581c5010a01fa015c6e30d360f0c1ff84f900d1003e00280090002009404b85c50a4616e42e3800b010e00a4015800304ce027434d805304c2003c01080bd059609fc01d818d00aa07b40e281c101f600fc2a9884907f205943d280f9008a01aa007c09d00a6099c01680e305aa154c2578467001d00ae00280090002009404b85c50a4616e42e3800b07ca021c01482670cb211540cf810f004205ec071802b026601ac0038125009a154a015c1e500da02ac04940058012000401280970b7e16342e285230b72171c005808703460e54002802b059200a413385ef00da19641cf801f00d500ae00480250002001400580870592025c2df858d03460e542e285230b72171c1f280290006099c2f7869b04c2041405580bf0162212c02c807b083e00fc25b821f038a08e40d58249070a119c25240058016021c164831f012e16fc2c681a3072a171428785230dc600ac20b800300b6001435082f904c20102015c5fb0592068c1238455003e0dcc105810f00d61a840fb8021059e10e2002c05b016a1c7c002802b005e09bc08b404f82f60082024c153025d00960008009009e01ac01287070d1a000c34f826103ae00a42fb805d0b7217142df85c10b2a171c291858d0ac6012402f86e10702114c1fb847d0482119c0a881ab001e0d240e280fb053a02ac1a3810500420114165809900aa00ea02fc00300b6099c38088dd08ce06ac00781c501f6046c0528119068e20f407b82f70e3d012623684490836224c12881b7080604ba012c0090e0e013c035868d0cbe009402e85bf0b1a11a2012c65f0d1a00a436485f7033e115402e85b90b8a16fc01285710b8e148c2c686e10856122c024870107fe056446e82d508ce06ac0a883190762033c14c869f031602341b9405d89420bbc24f82bb059200841ec817b00dd00961c08455033e00a42dc85bf0b82170c2e3858d0ac6160c44881bd021a0fdc1858045048214ac25882d505f605a40bd80250829013e346870700be0174004870701821b841c0805f00061a7c13181330942114c43c87a511b6171412083f907fe))) (q (q (ReplayFast.packedGroup 5 0x400485f70d3e1c1c00384970546021c0cf845504c200ac273811300320f741f4801b006a00441b484190a4e14042e5800d043202440d780fd0395006e00080090a32147c2e3872f04722244107401980120a8c13084e708aa067c24b8013093e1adc05680b70b7e149c280858d043202440c8803a800b00143124017800a1894005c001002a021c0cf8025002a021c00083e50012001431680230016144430f80970d6e0c242dc85bf0b46163423480f50c4e09b40ea84670ad20ce200ac0070001004e24f85c50b7e148c2c683a904f9003e0658021013d00360048291096e22ac446824b042d001e0048005000e199c32b85dd0cbe184404380970792022c05d80290b7217142e085d5117a02542e384cb0ac606940cb842706220e3c1c8807901120a4422588ab04462232003c0050012000c04e8131010e0034312808b001e1a7c00384530026009c157806b08120634025818880270e042298029001211b419b88db0b4210242ca8127014d001e00686e1019a003437080290012112423680070e0223742e585cf0e7215842508127014e1022003c449074e001c0c681db0189003e098800900060014043800d0c4a022c36485f7013a003c22983810026093c1ee83e9002a02dc0568285002e11ac0c783e3085616240198264802f11f446d85a304ee21f200ac5f700121b2412783e907ba0f342298019074e0054238846b040e083c2a382ff002e085c0fe816b01aa0fea00bc3cd008e05bc22e814e802b0f341c0845304c200a4004876508fa101c2d085ab0b8e148c26584af01521f9c085811105ba065c09d4013879a0e04229826100520024001841b08da0cdc024876511b616842d585a3093e08ec20185950e9e132c2c58407036e1e3413b8052801f0a0c098800900060014043800d0c4a022c04e86e1001e005c00980150e02006406d843707fe00cc05b80cb05aa0b7c16e84e30afe0bec079816901d9004e014801280330a0c0018009002a1c0406d84370066032c16a84e30099005e01483c50e02004e057875d04cd003e37081310012000c04586c90bee00a420d844908da012400d85a10b8e2374072400d8052002404d80970792022c05d85b90b8a16fc2e085d5117a02542e384cb0b1a158c21382fd06220e3c1c8803100f202241b68297001e12ba003c41b00121e3400985890b1a16542e385a50fe600dc20587ad063a0e1402c4003810e002400b800300aa1154123819b001a057c1648007091a0c0c20f84a10a1a233c3ad83d704fe16fc2e0835b0106140400e858d027a00640a4832f0bee1a7c0ef801f035a01f200cc5ef007a0e1c058855e802f) (ReplayFast.packedGroup 2 0x5c00180cb001600442fb8707049e021c22a808b005e14440cf849f001e01ac00985bf05c602b405b858d10a203bc0c880c70b5d00460068015002e0f64008800f8002002400580030e0e021c045802f033e173403582e3014e073c00c8045001e038200cc03f0171004600a800b08aa1c1a006c0170016)) (q (ReplayFast.packedGroup 1 0x67c0018001054a0c6a001c00300161b22001c00d0506005c00a8003089a00242498001001617dc383808708d2022c0178080800700540008009001a) (ReplayFast.packedGroup 0 0x16021c0008007000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296096 : (runProg 6 (evenMask 217) (s2296096,get4 s2296096 0) p2296096).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h32 h50 h54 h60 h61 h62 h96 h122 h124 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u116 := (R u128 (R u124 (R u122 Z3089 122) 124) 128)
  have u108 := (R u128 (R u124 (R u122 Z3090 122) 124) 128)
  have u92 := (R u128 (R u124 (R u122 Z3091 122) 124) 128)
  have u64 := (R u128 Z3264 128)
  have u127 := (R u128 (R u124 (R u96 Z3297 96) 124) 128)
  have u120 := (R u128 (R u124 (R u96 Z3308 96) 124) 128)
  have u112 := (R u128 (R u124 (R u96 Z3309 96) 124) 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2296096 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1051,Z2389,(R Z3926 u112 112)⟩,⟨Z334,(R Z1314 u58 58),(R (R Z2883 u54 54) u64 64),(R Z4017 u90 90)⟩,⟨Z552,(R u37 (R u1 Z1677 1) 37),Z3509,(R Z4132 u106 106)⟩,⟨Z811,Z2028,Z3759,Z811⟩⟩,⟨⟨(R u1 Z43 1),(R u7 Z1135 7),(R u57 Z2499 57),Z3949⟩,⟨(R u1 Z392 1),Z1397,(R (R u62 (R (R (R Z3180 u54 54) u58 58) u61 61) 62) u64 64),Z4042⟩,⟨Z605,Z1791,Z3569,Z605⟩,⟨(R u50 Z880 50),(R Z2141 u58 58),Z3826,(R u50 Z880 50)⟩⟩,⟨⟨Z141,Z1182,(R (R Z2643 u113 113) u116 116),Z3970⟩,⟨Z462,(R u62 Z1507 62),Z3327,Z4079⟩,⟨Z702,(R (R Z1869 u108 108) u116 116),Z3632,Z702⟩,⟨Z947,Z2227,Z3877,Z947⟩⟩,⟨⟨Z284,(R u57 Z1239 57),(R u101 Z2729 101),Z3991⟩,⟨Z522,(R Z1574 u32 32),Z3424,(R Z4105 u106 106)⟩,⟨(R u71 Z748 71),(R u101 Z1933 101),Z3701,(R u71 Z748 71)⟩,⟨Z994,(R u62 Z2339 62),Z3901,Z994⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1076,Z2440,(R Z3932 u120 120)⟩,⟨(R u7 Z341 7),Z1358,(R u57 Z2922 57),(R Z4023 u90 90)⟩,⟨Z568,Z1712,Z3521,(R (R Z4139 u106 106) u127 127)⟩,⟨(R u65 Z843 65),Z2034,Z3775,(R u65 Z843 65)⟩⟩,⟨⟨(R u65 Z65 65),(R u7 Z1145 7),(R (R (R u50 Z2562 50) u54 54) u58 58),(R Z3953 u112 112)⟩,⟨(R (R Z436 u89 89) u105 105),(R (R Z1419 u32 32) u60 60),(R (R u62 (R (R Z3184 u54 54) u58 58) 62) u64 64),(R Z4049 u127 127)⟩,⟨Z628,Z1817,Z3575,Z628⟩,⟨Z902,Z2191,Z3830,Z902⟩⟩,⟨⟨Z161,Z1198,(R u50 Z2648 50),Z3975⟩,⟨(R (R Z490 u90 90) u106 106),(R u62 Z1518 62),Z3337,(R Z4085 u106 106)⟩,⟨(R u7 Z713 7),(R u101 Z1890 101),Z3645,(R u7 Z713 7)⟩,⟨Z954,Z2236,Z3881,Z954⟩⟩,⟨⟨Z293,(R u57 Z1248 57),Z2807,(R Z3998 u127 127)⟩,⟨Z529,(R u96 Z1584 96),Z3437,(R Z4110 u120 120)⟩,⟨Z758,Z1957,Z3710,Z758⟩,⟨Z1002,(R u62 Z2343 62),Z3906,Z1002⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1105,(R Z2456 u64 64),Z3940⟩,⟨(R u71 Z361 71),Z1365,(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R Z4027 u90 90) u112 112)⟩,⟨Z572,(R u50 Z1729 50),Z3545,(R Z4146 u127 127)⟩,⟨(R u50 Z868 50),(R u57 Z2074 57),Z3782,(R u50 Z868 50)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u71 Z1163 71),(R (R (R u50 Z2567 50) u54 54) u58 58),Z3960⟩,⟨Z450,(R Z1494 u89 89),(R (R Z3234 u61 61) u64 64),Z4054⟩,⟨(R Z651 u69 69),Z1839,Z3585,(R Z651 u69 69)⟩,⟨Z922,Z2196,Z3854,Z922⟩⟩,⟨⟨Z182,(R Z1208 u32 32),Z2654,(R Z3981 u90 90)⟩,⟨Z496,Z1534,Z3372,(R Z4090 u112 112)⟩,⟨(R u7 Z723 7),(R u101 Z1896 101),Z3656,(R u7 Z723 7)⟩,⟨Z964,(R Z2299 u61 61),Z3885,Z964⟩⟩,⟨⟨(R u71 Z319 71),Z1299,Z2815,Z4005⟩,⟨Z538,(R u128 (R u96 Z1636 96) 128),Z3446,Z4117⟩,⟨(R Z779 u32 32),(R u37 (R u7 Z1973 7) 37),Z3716,(R Z779 u32 32)⟩,⟨(R (R Z1020 u92 92) u116 116),(R (R (R Z2376 u106 106) u112 112) u126 126),Z3916,(R (R Z1020 u92 92) u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1124,(R Z2461 u64 64),Z3944⟩,⟨(R u71 Z370 71),(R (R (R Z1390 u89 89) u92 92) u123 123),(R u57 Z3013 57),Z4034⟩,⟨(R (R Z597 u92 92) u108 108),Z1765,Z3563,(R Z4158 u120 120)⟩,⟨Z875,Z2126,Z3787,Z875⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u71 Z1172 71),Z2618,Z3964⟩,⟨Z455,(R (R Z1498 u89 89) u125 125),Z3321,(R Z4058 u112 112)⟩,⟨Z680,(R (R Z1865 u108 108) u116 116),Z3610,Z680⟩,⟨Z938,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3873,Z938⟩⟩,⟨⟨Z186,(R u96 Z1219 96),Z2666,Z3987⟩,⟨Z503,Z1568,Z3386,(R Z4096 u120 120)⟩,⟨(R u71 Z739 71),(R u37 Z1906 37),Z3670,(R u71 Z739 71)⟩,⟨Z973,Z2329,Z3897,Z973⟩⟩,⟨⟨(R u71 Z328 71),(R Z1310 u58 58),Z2866,(R Z4010 u112 112)⟩,⟨Z546,(R u128 (R u96 Z1652 96) 128),Z3500,Z4123⟩,⟨Z795,(R u101 (R u71 Z1999 71) 101),Z3733,Z795⟩,⟨Z1025,Z2382,(R Z3922 u106 106),Z1025⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1054,Z2392,Z3929⟩,⟨(R u7 Z338 7),Z1341,(R (R Z2885 u54 54) u64 64),(R Z4018 u90 90)⟩,⟨Z558,(R u37 (R u1 Z1678 1) 37),Z3512,(R (R Z4133 u106 106) u112 112)⟩,⟨(R u1 Z814 1),Z2029,Z3762,(R u1 Z814 1)⟩⟩,⟨⟨(R u1 Z44 1),(R u7 Z1137 7),(R u50 Z2544 50),Z3950⟩,⟨(R u1 Z398 1),Z1402,(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),(R Z4043 u112 112)⟩,⟨Z609,Z1799,Z3570,Z609⟩,⟨(R u50 Z882 50),(R Z2142 u58 58),Z3827,(R u50 Z882 50)⟩⟩,⟨⟨Z155,Z1186,(R (R (R Z2644 u113 113) u116 116) u123 123),(R Z3971 u106 106)⟩,⟨Z467,Z1508,Z3328,Z4080⟩,⟨Z704,(R (R Z1870 u108 108) u116 116),Z3633,Z704⟩,⟨Z948,Z2228,Z3878,Z948⟩⟩,⟨⟨Z285,(R u57 Z1242 57),(R u101 Z2736 101),(R Z3992 u112 112)⟩,⟨Z523,(R u96 Z1580 96),Z3432,Z4106⟩,⟨(R u71 Z749 71),(R u101 Z1934 101),Z3703,(R u71 Z749 71)⟩,⟨Z995,Z2340,(R Z3903 u90 90),Z995⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1098 u54 54),Z2444,(R Z3937 u127 127)⟩,⟨(R u7 Z342 7),Z1359,(R u57 Z2926 57),(R Z4024 u90 90)⟩,⟨Z569,(R u50 Z1724 50),Z3524,(R Z4140 u112 112)⟩,⟨(R u65 Z849 65),(R (R Z2061 u112 112) u120 120),Z3776,(R u65 Z849 65)⟩⟩,⟨⟨(R u65 Z69 65),(R u7 Z1146 7),(R (R (R u50 Z2563 50) u54 54) u58 58),Z3955⟩,⟨Z440,(R Z1469 u61 61),Z3231,Z4051⟩,⟨Z631,Z1818,Z3577,Z631⟩,⟨(R (R Z915 u90 90) u114 114),Z2193,Z3832,(R (R Z915 u90 90) u114 114)⟩⟩,⟨⟨Z164,Z1201,(R u50 Z2650 50),(R Z3976 u120 120)⟩,⟨(R (R Z491 u90 90) u106 106),(R u62 Z1519 62),Z3339,(R Z4086 u106 106)⟩,⟨(R u7 Z714 7),(R u101 Z1891 101),Z3647,(R u7 Z714 7)⟩,⟨Z956,Z2238,Z3882,Z956⟩⟩,⟨⟨(R u7 Z304 7),(R u57 Z1250 57),Z2808,(R Z3999 u90 90)⟩,⟨Z531,(R u96 Z1585 96),Z3439,(R Z4113 u127 127)⟩,⟨Z765,Z1958,Z3712,Z765⟩,⟨(R Z1017 u92 92),(R u62 Z2345 62),Z3907,(R Z1017 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1107,(R Z2458 u64 64),Z3941⟩,⟨(R u71 Z365 71),Z1367,(R u57 Z3010 57),(R Z4029 u90 90)⟩,⟨(R Z593 u92 92),(R u50 Z1732 50),Z3546,(R Z4148 u112 112)⟩,⟨Z869,(R u57 Z2076 57),Z3783,Z869⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u71 Z1165 71),Z2594,Z3961⟩,⟨Z452,(R (R Z1495 u89 89) u125 125),(R (R Z3235 u61 61) u64 64),Z4055⟩,⟨Z652,Z1842,Z3589,Z652⟩,⟨Z926,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3861,Z926⟩⟩,⟨⟨Z183,Z1209,(R u50 Z2659 50),Z3982⟩,⟨Z497,(R u96 Z1540 96),Z3382,Z4093⟩,⟨(R u7 Z725 7),(R u101 Z1901 101),Z3663,(R u7 Z725 7)⟩,⟨Z966,(R u101 Z2304 101),Z3886,Z966⟩⟩,⟨⟨(R u71 Z320 71),Z1300,Z2817,Z4007⟩,⟨Z540,(R u128 (R u96 Z1641 96) 128),Z3447,(R Z4118 u112 112)⟩,⟨Z785,(R u37 (R u7 Z1974 7) 37),Z3718,Z785⟩,⟨(R (R Z1021 u92 92) u116 116),(R (R (R Z2378 u106 106) u112 112) u126 126),Z3918,(R (R Z1021 u92 92) u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1126,(R u57 (R u50 Z2490 50) 57),Z3946⟩,⟨Z386,(R (R (R Z1391 u89 89) u92 92) u123 123),(R u57 Z3014 57),Z4038⟩,⟨(R (R Z598 u92 92) u108 108),Z1773,Z3564,(R Z4161 u127 127)⟩,⟨(R u50 Z877 50),Z2132,Z3789,(R u50 Z877 50)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u71 Z1174 71),Z2620,Z3966⟩,⟨Z456,Z1500,Z3322,Z4060⟩,⟨Z682,(R Z1866 u108 108),Z3611,Z682⟩,⟨Z940,(R (R Z2222 u105 105) u123 123),Z3874,Z940⟩⟩,⟨⟨Z187,Z1220,Z2700,Z3988⟩,⟨Z512,Z1569,Z3388,(R Z4101 u127 127)⟩,⟨(R u71 Z742 71),(R u37 Z1909 37),Z3689,(R u71 Z742 71)⟩,⟨Z975,Z2330,Z3898,Z975⟩⟩,⟨⟨(R u71 Z330 71),(R Z1311 u58 58),Z2869,Z4012⟩,⟨Z547,(R u96 (R Z1653 u92 92) 96),Z3501,(R Z4125 u120 120)⟩,⟨(R u96 Z796 96),(R u101 (R u71 Z2000 71) 101),Z3739,(R u96 Z796 96)⟩,⟨(R Z1044 u5 5),Z2383,Z3923,(R Z1044 u5 5)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1058,(R (R Z2432 u112 112) u127 127),Z3930⟩,⟨(R u7 Z339 7),Z1346,(R u57 Z2920 57),(R Z4021 u90 90)⟩,⟨Z560,(R u101 (R u65 Z1692 65) 101),Z3515,(R Z4135 u106 106)⟩,⟨(R u1 Z823 1),Z2031,Z3763,(R u1 Z823 1)⟩⟩,⟨⟨(R u65 Z63 65),(R u7 Z1139 7),(R u50 Z2551 50),(R Z3951 u106 106)⟩,⟨(R u65 Z415 65),Z1408,(R (R u62 (R (R Z3182 u54 54) u61 61) 62) u64 64),Z4045⟩,⟨(R Z621 u5 5),Z1813,Z3572,(R Z621 u5 5)⟩,⟨(R u50 Z884 50),(R Z2143 u58 58),Z3828,(R u50 Z884 50)⟩⟩,⟨⟨Z158,Z1189,(R (R Z2645 u116 116) u123 123),Z3972⟩,⟨Z477,(R u62 Z1509 62),Z3333,Z4082⟩,⟨Z705,(R u37 (R Z1888 u5 5) 37),Z3635,Z705⟩,⟨Z950,Z2230,Z3879,Z950⟩⟩,⟨⟨Z287,(R u57 Z1244 57),(R (R (R Z2800 u114 114) u120 120) u126 126),Z3994⟩,⟨Z525,(R u96 Z1581 96),Z3433,(R Z4107 u112 112)⟩,⟨(R u71 Z751 71),(R u101 Z1939 101),Z3707,(R u71 Z751 71)⟩,⟨Z996,(R u62 Z2341 62),(R Z3904 u90 90),Z996⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1102 u54 54),Z2446,(R Z3938 u127 127)⟩,⟨(R u7 Z343 7),Z1363,(R u57 Z2927 57),(R (R Z4025 u90 90) u106 106)⟩,⟨Z570,(R u50 Z1726 50),Z3531,Z4142⟩,⟨Z864,(R u57 Z2067 57),Z3778,Z864⟩⟩,⟨⟨(R u65 Z70 65),(R u7 Z1148 7),(R (R u50 Z2565 50) u58 58),(R Z3956 u120 120)⟩,⟨Z443,(R Z1470 u61 61),(R (R Z3232 u61 61) u64 64),Z4052⟩,⟨Z635,Z1819,Z3579,Z635⟩,⟨Z917,Z2194,Z3833,Z917⟩⟩,⟨⟨Z178,(R Z1203 u32 32),(R u50 Z2651 50),(R Z3979 u127 127)⟩,⟨(R (R Z492 u90 90) u106 106),(R u96 Z1528 96),Z3351,Z4088⟩,⟨(R u7 Z720 7),(R u101 Z1892 101),Z3651,(R u7 Z720 7)⟩,⟨Z958,Z2241,Z3883,Z958⟩⟩,⟨⟨(R u7 Z314 7),(R u57 Z1251 57),Z2811,Z4000⟩,⟨Z532,Z1590,Z3443,(R Z4114 u106 106)⟩,⟨Z771,(R u37 (R u7 Z1962 7) 37),Z3713,Z771⟩,⟨(R (R Z1018 u92 92) u116 116),(R u62 Z2346 62),Z3908,(R (R Z1018 u92 92) u116 116)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1109,(R Z2459 u64 64),(R Z3942 u90 90)⟩,⟨(R u71 Z366 71),(R (R Z1388 u89 89) u92 92),(R u57 Z3011 57),(R (R Z4030 u90 90) u120 120)⟩,⟨(R (R Z595 u92 92) u108 108),Z1734,Z3547,(R (R Z4149 u112 112) u120 120)⟩,⟨(R u50 Z871 50),Z2086,Z3784,(R u50 Z871 50)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u71 Z1167 71),Z2615,(R Z3962 u90 90)⟩,⟨Z453,(R (R Z1496 u89 89) u125 125),Z3317,(R Z4056 u106 106)⟩,⟨Z675,Z1843,Z3596,Z675⟩,⟨Z932,(R (R Z2218 u105 105) u108 108),Z3866,Z932⟩⟩,⟨⟨Z184,(R u96 Z1210 96),(R u50 Z2660 50),Z3983⟩,⟨Z499,Z1553,Z3384,Z4094⟩,⟨(R u71 Z733 71),(R u101 (R Z1904 u69 69) 101),Z3665,(R u71 Z733 71)⟩,⟨Z969,(R u101 Z2311 101),Z3895,Z969⟩⟩,⟨⟨(R u71 Z321 71),Z1302,(R (R Z2853 u120 120) u127 127),(R Z4008 u106 106)⟩,⟨Z541,(R u128 (R u96 Z1642 96) 128),Z3458,(R Z4119 u112 112)⟩,⟨(R u96 Z787 96),(R u101 (R u71 Z1988 71) 101),Z3719,(R u96 Z787 96)⟩,⟨(R (R Z1022 u92 92) u116 116),(R (R Z2379 u112 112) u126 126),Z3920,(R (R Z1022 u92 92) u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1128,(R u57 (R u50 Z2493 50) 57),Z3947⟩,⟨Z387,(R (R Z1392 u92 92) u123 123),(R u57 Z3015 57),Z4040⟩,⟨Z599,Z1787,Z3566,(R (R Z4164 u120 120) u127 127)⟩,⟨Z878,(R Z2138 u58 58),Z3801,Z878⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u71 Z1175 71),(R (R (R Z2641 u113 113) u116 116) u123 123),Z3967⟩,⟨Z459,Z1505,Z3324,(R Z4061 u120 120)⟩,⟨Z699,(R Z1867 u116 116),Z3613,Z699⟩,⟨Z944,Z2224,Z3875,Z944⟩⟩,⟨⟨Z189,(R u96 Z1222 96),(R u37 Z2716 37),Z3989⟩,⟨Z515,Z1571,Z3390,(R Z4102 u127 127)⟩,⟨(R u71 Z745 71),(R u37 Z1912 37),Z3691,(R u71 Z745 71)⟩,⟨Z992,(R u62 Z2332 62),Z3899,Z992⟩⟩,⟨⟨(R u71 Z331 71),(R Z1312 u58 58),(R (R Z2880 u54 54) u64 64),(R Z4013 u120 120)⟩,⟨Z548,(R u37 (R u1 Z1666 1) 37),Z3505,(R Z4130 u127 127)⟩,⟨(R u96 Z798 96),Z2011,Z3756,(R u96 Z798 96)⟩,⟨(R Z1046 u5 5),Z2385,Z3924,(R Z1046 u5 5)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1075 u69 69),Z2439,(R Z3931 u120 120)⟩,⟨(R u7 Z340 7),Z1347,(R u57 Z2921 57),(R Z4022 u90 90)⟩,⟨Z567,(R u101 (R u65 Z1698 65) 101),Z3519,(R (R Z4136 u106 106) u120 120)⟩,⟨(R u65 Z840 65),Z2033,Z3764,(R u65 Z840 65)⟩⟩,⟨⟨(R u65 Z64 65),(R u7 Z1143 7),(R u50 Z2557 50),Z3952⟩,⟨(R u65 Z424 65),(R (R Z1416 u32 32) u60 60),(R u62 (R (R (R Z3183 u54 54) u58 58) u61 61) 62),(R Z4046 u120 120)⟩,⟨(R Z625 u5 5),Z1814,Z3574,(R Z625 u5 5)⟩,⟨Z891,Z2170,Z3829,Z891⟩⟩,⟨⟨Z159,Z1195,(R (R Z2646 u113 113) u123 123),(R Z3973 u112 112)⟩,⟨(R (R Z489 u90 90) u106 106),(R u62 Z1510 62),Z3335,Z4084⟩,⟨(R u7 Z710 7),(R u101 Z1889 101),Z3644,(R u7 Z710 7)⟩,⟨Z952,Z2234,Z3880,Z952⟩⟩,⟨⟨Z290,(R u57 Z1245 57),Z2806,(R Z3995 u120 120)⟩,⟨Z526,(R u96 Z1582 96),Z3436,Z4109⟩,⟨Z754,(R u101 Z1940 101),Z3708,Z754⟩,⟨Z999,Z2342,Z3905,Z999⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1103,Z2450,Z3939⟩,⟨(R u7 Z344 7),Z1364,(R u57 Z2928 57),(R Z4026 u90 90)⟩,⟨Z571,(R u50 Z1728 50),Z3534,(R Z4143 u120 120)⟩,⟨Z866,(R u57 Z2070 57),Z3780,Z866⟩⟩,⟨⟨(R u65 Z71 65),(R u7 Z1149 7),(R (R (R u50 Z2566 50) u54 54) u58 58),(R Z3959 u127 127)⟩,⟨Z444,Z1487,(R (R Z3233 u61 61) u64 64),Z4053⟩,⟨(R Z647 u69 69),Z1831,Z3583,(R Z647 u69 69)⟩,⟨Z919,Z2195,Z3839,Z919⟩⟩,⟨⟨Z181,(R Z1207 u32 32),Z2653,Z3980⟩,⟨Z493,(R u96 Z1529 96),Z3352,(R Z4089 u112 112)⟩,⟨(R u7 Z722 7),(R u101 Z1895 101),Z3654,(R u7 Z722 7)⟩,⟨Z961,(R u37 Z2291 37),Z3884,Z961⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1296,Z2813,Z4001⟩,⟨Z535,(R Z1605 u127 127),Z3445,(R Z4115 u106 106)⟩,⟨Z776,(R u37 (R u7 Z1971 7) 37),Z3715,Z776⟩,⟨(R Z1019 u116 116),(R u62 Z2348 62),Z3915,(R Z1019 u116 116)⟩⟩⟩,⟨⟨⟨Z35,Z1123,(R Z2460 u64 64),Z3943⟩,⟨(R u71 Z368 71),(R (R (R Z1389 u89 89) u92 92) u123 123),(R u57 Z3012 57),(R (R Z4033 u90 90) u127 127)⟩,⟨(R (R Z596 u92 92) u108 108),(R (R Z1763 u106 106) u114 114),Z3551,(R (R Z4152 u112 112) u127 127)⟩,⟨(R u50 Z873 50),Z2124,Z3786,(R u50 Z873 50)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u71 Z1169 71),Z2616,Z3963⟩,⟨Z454,(R Z1497 u125 125),Z3319,Z4057⟩,⟨Z679,Z1844,Z3606,Z679⟩,⟨Z935,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3868,Z935⟩⟩,⟨⟨Z185,(R u96 Z1213 96),(R u50 Z2663 50),Z3985⟩,⟨Z500,Z1566,Z3385,(R Z4095 u120 120)⟩,⟨(R u71 Z736 71),Z1905,Z3666,(R u71 Z736 71)⟩,⟨Z970,(R u101 Z2317 101),Z3896,Z970⟩⟩,⟨⟨(R u71 Z327 71),Z1305,(R (R Z2856 u120 120) u127 127),Z4009⟩,⟨Z545,(R u128 (R u96 Z1647 96) 128),Z3469,Z4122⟩,⟨(R u96 Z790 96),(R u101 (R u71 Z1997 71) 101),Z3722,(R u96 Z790 96)⟩,⟨Z1023,(R (R (R Z2381 u106 106) u112 112) u126 126),(R Z3921 u106 106),Z1023⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1129,(R u57 (R u50 Z2497 50) 57),Z3948⟩,⟨(R u1 Z389 1),Z1396,(R (R u62 (R (R (R Z3179 u54 54) u58 58) u61 61) 62) u64 64),(R Z4041 u106 106)⟩,⟨Z602,Z1788,Z3568,Z602⟩,⟨(R u50 Z879 50),(R Z2140 u58 58),Z3823,(R u50 Z879 50)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1177,(R (R (R Z2642 u113 113) u116 116) u123 123),Z3968⟩,⟨Z460,Z1506,Z3325,(R Z4064 u127 127)⟩,⟨Z701,(R (R Z1868 u108 108) u116 116),Z3620,Z701⟩,⟨Z945,Z2225,Z3876,Z945⟩⟩,⟨⟨(R Z269 u5 5),(R u96 Z1225 96),(R (R Z2722 u54 54) u61 61),(R Z3990 u106 106)⟩,⟨Z520,Z1572,Z3412,Z4104⟩,⟨(R u71 Z746 71),(R u101 Z1932 101),Z3696,(R u71 Z746 71)⟩,⟨Z993,(R u62 Z2335 62),Z3900,Z993⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z1313 u58 58),(R (R Z2881 u54 54) u64 64),(R Z4016 u127 127)⟩,⟨Z549,(R u37 (R u1 Z1672 1) 37),Z3508,(R Z4131 u127 127)⟩,⟨(R u96 Z801 96),Z2025,Z3758,(R u96 Z801 96)⟩,⟨(R Z1049 u5 5),Z2388,(R Z3925 u112 112),(R Z1049 u5 5)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296096 ok2296096)
