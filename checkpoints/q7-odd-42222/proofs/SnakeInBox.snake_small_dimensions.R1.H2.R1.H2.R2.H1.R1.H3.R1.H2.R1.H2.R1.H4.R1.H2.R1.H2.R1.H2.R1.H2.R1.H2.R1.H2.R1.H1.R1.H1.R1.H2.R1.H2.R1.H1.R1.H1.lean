import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2478455 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3211591) (lf 155653) (lf 155653)) (node (lf 106113677893777) (lf 16643981379) (lf 106113677893777) (lf 106113677893777)) (lf 11732417495893935505438) (lf 1013430876934635680)) (node (node (lf 95118293082253) (lf 3506547) (lf 95118293082253) (lf 95118293082253)) (lf 30239724216359) (lf 963883583311200390) (lf 136904835915945)) (node (node (lf 99516071190675) (lf 10201137176) (lf 99516071190675) (lf 99516071190675)) (lf 1062946280693907596) (lf 1744981) (lf 8121147447)) (node (node (lf 102815008792731) (lf 12080144436) (lf 102815008792731) (lf 102815008792731)) (lf 11363464594523139899412) (lf 1117012018962530456) (lf 3244303))) (node (node (node (lf 4630618117) (lf 3375445) (lf 4630618117) (lf 4630618117)) (node (lf 11208532131) (lf 14228774996) (lf 11208532131) (lf 11208532131)) (lf 140200551833759) (lf 13134550210374361710628)) (node (node (lf 1433759) (lf 3441021) (lf 1433759) (lf 1433759)) (lf 127005875364007) (lf 1794243) (lf 8389501005)) (node (node (lf 7822230218758660702340) (lf 10469531676) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12819226795) (lf 972894631594852500) (lf 2072701)) (node (node (lf 88521223397517) (lf 12214403126) (lf 88521223397517) (lf 88521223397517)) (lf 11437512784544503578646) (lf 68725718605853) (lf 3522845))) (node (node (node (lf 319495) (lf 3244383) (lf 319495) (lf 319495)) (node (lf 55528357437477) (lf 17047388244) (lf 55528357437477) (lf 55528357437477)) (lf 12953452704) (lf 108203214755541699262988326)) (node (node (lf 11879587985) (lf 12885426183) (lf 11879587985) (lf 11879587985)) (lf 128104447385737) (lf 14832738445) (lf 7449960495)) (node (node (lf 118209782145171) (lf 105564391079976) (lf 118209782145171) (lf 118209782145171)) (lf 3288670225) (lf 1777753) (lf 1024097)) (node (node (lf 2080595991) (lf 13893058618) (lf 2080595991) (lf 2080595991)) (lf 105015911276715) (lf 139103053766813) (lf 3522857))) (node (node (node (lf 79791760605864921497911300) (lf 3457383) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 99517413531813) (lf 136354877866086) (lf 99517413531813) (lf 99517413531813)) (lf 55531042086981) (lf 7047274569)) (node (node (lf 29138736029715) (lf 15301927012) (lf 29138736029715) (lf 29138736029715)) (lf 102266259734699) (lf 123709085556881) (lf 974947)) (node (node (lf 88520954929289) (lf 102266124582956) (lf 88520954929289) (lf 88520954929289)) (lf 3959873587) (lf 66526963769417) (lf 3416479)) (node (node (lf 53328528793625) (lf 125357211287616) (lf 53328528793625) (lf 53328528793625)) (lf 35738221977645) (lf 9298167940976408625308) (lf 3506487)))) (node (node (node (node (lf 1335429) (lf 3375433) (lf 1335429) (lf 1335429)) (node (lf 123705863905425) (lf 2080835) (lf 123705863905425) (lf 123705863905425)) (lf 140200686117051) (lf 6778806307)) (node (node (lf 918828892453707908) (lf 3277175) (lf 918828892453707908) (lf 918828892453707908)) (lf 56628540203047) (lf 48933166948361) (lf 136355080077480)) (node (node (lf 117110136283283) (lf 123155503644696) (lf 117110136283283) (lf 117110136283283)) (lf 3288719399) (lf 51132995510293) (lf 13798705064517816729654)) (node (node (lf 120409073885339) (lf 116560312827956) (lf 120409073885339) (lf 120409073885339)) (lf 11363464594523139899412) (lf 6241869851) (lf 3358995))) (node (node (node (lf 11074084997) (lf 3490133) (lf 11074084997) (lf 11074084997)) (node (lf 11476983971) (lf 16643981391) (lf 11476983971) (lf 11476983971)) (lf 9371806279240076607646) (lf 128108474425509)) (node (node (lf 1140957193) (lf 10201653272) (lf 1140957193) (lf 1140957193)) (lf 1384489) (lf 7315497029) (lf 68726792429613)) (node (node (lf 47830433718291) (lf 116558702215196) (lf 47830433718291) (lf 47830433718291)) (lf 16040583343) (lf 65427317907479) (lf 2072812)) (node (node (lf 121506840682645) (lf 117659958689846) (lf 121506840682645) (lf 121506840682645)) (lf 105015642841239) (lf 68725987057693) (lf 3457315))) (node (node (node (lf 1368199) (lf 3490145) (lf 1368199) (lf 1368199)) (node (lf 55528894341157) (lf 136353804124246) (lf 55528894341157) (lf 55528894341157)) (lf 680003) (lf 131407277777095)) (node (node (lf 1543675923) (lf 1597575) (lf 1543675923) (lf 1543675923)) (lf 1044931881915957384) (lf 647239) (lf 139654017630414)) (node (node (lf 7896026205551489900678) (lf 11274936360) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 106114751783081) (lf 48934106603545) (lf 991297)) (node (node (lf 6375858207) (lf 125356808634426) (lf 6375858207) (lf 6375858207)) (lf 104466155389082) (lf 139103322218701) (lf 3457325))) (node (node (node (lf 92919001391241) (lf 3457387) (lf 92919001391241) (lf 92919001391241)) (node (lf 125906229469349) (lf 17047683192) (lf 125906229469349) (lf 125906229469349)) (lf 117111747289221) (lf 8121032805)) (node (node (lf 46732801122323) (lf 16912449543) (lf 46732801122323) (lf 46732801122323)) (lf 90673421238059478307651620) (lf 5839167571) (lf 1007699)) (node (node (lf 119307817394325) (lf 13892943916) (lf 119307817394325) (lf 119307817394325)) (lf 3959840787) (lf 123709622509781) (lf 3522821)) (node (node (lf 35736342700049) (lf 17047224384) (lf 35736342700049) (lf 35736342700049)) (lf 68723839311917) (lf 12913153249393756454942) (lf 3244349)))) (node (node (node (node (lf 1335443) (lf 3490121) (lf 1335443) (lf 1335443)) (node (lf 8265006124671624773784) (lf 14362001480) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 140200686117039) (lf 15504023779)) (node (node (lf 647199) (lf 3473785) (lf 647199) (lf 647199)) (lf 100616656707747) (lf 99135754527527676485877768) (lf 7315742821)) (node (node (lf 99516071190661) (lf 138548666662936) (lf 99516071190661) (lf 99516071190661)) (lf 4228243499) (lf 12544200348022960848916) (lf 16712007896)) (node (node (lf 1286173) (lf 126455917625396) (lf 1286173) (lf 1286173)) (lf 12148162708) (lf 14832853203) (lf 3408153))) (node (node (node (lf 13221601413) (lf 3473751) (lf 13221601413) (lf 13221601413)) (node (lf 1351717) (lf 2080847) (lf 1351717) (lf 1351717)) (lf 4362592317) (lf 1062977070778040516)) (node (node (lf 3288604689) (lf 11275395112) (lf 3288604689) (lf 3288604689)) (lf 89464347790445215167578120) (lf 14027432133) (lf 130307497500845)) (node (node (lf 47832446984211) (lf 126454307012636) (lf 47832446984211) (lf 47832446984211)) (lf 35737416622121) (lf 103367511432038939215052822) (lf 2089198)) (node (node (lf 990879889489084564) (lf 136351656640566) (lf 990879889489084564) (lf 990879889489084564)) (lf 104465887019174) (lf 68725718491165) (lf 3211559))) (node (node (node (lf 40133852209157) (lf 3391845) (lf 40133852209157) (lf 40133852209157)) (node (lf 88255274378863047984037892) (lf 126458870415456) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1728707) (lf 1071984270166999206)) (node (node (lf 10403094675) (lf 1695879) (lf 10403094675) (lf 10403094675)) (lf 32438613270563) (lf 1695943) (lf 7449976913)) (node (node (lf 48930482233353) (lf 123156577386536) (lf 48930482233353) (lf 48930482233353)) (lf 106114751733905) (lf 48934106505241) (lf 3195139)) (node (node (lf 10671579287) (lf 17047175226) (lf 10671579287) (lf 10671579287)) (lf 35738222026781) (lf 121510330736797) (lf 3424565))) (node (node (node (lf 1155085) (lf 3375473) (lf 1155085) (lf 1155085)) (lf 125905692565637) (lf 954875284410613892) (lf 66527500738601)) (node (node (lf 29138736029701) (lf 85772107743256) (lf 29138736029701) (lf 29138736029701)) (lf 130304007577771) (lf 5839151123) (lf 679987)) (node (node (lf 972861642219094152) (lf 125355869110316) (lf 972861642219094152) (lf 972861642219094152)) (lf 12148170899) (lf 123709622509721) (lf 3211529)) (node (node (lf 106113677910173) (lf 14227767363) (lf 106113677910173) (lf 106113677910173)) (lf 68723570810909) (lf 6510321697) (lf 3408193)))) (node (node (node (node (lf 1089541) (lf 3244363) (lf 1089541) (lf 1089541)) (node (lf 2617548835) (lf 16643981384) (lf 2617548835) (lf 2617548835)) (lf 140200551866551) (lf 1876069)) (node (node (lf 1302673) (lf 3219847) (lf 1302673) (lf 1302673)) (lf 127005875314855) (lf 876623) (lf 59930565189677)) (node (node (lf 117108525670533) (lf 98966515908636) (lf 117108525670533) (lf 117108525670533)) (lf 11879702695) (lf 119311307415701) (lf 16712007896)) (node (node (lf 85837127663781805736280084) (lf 102266795671606) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1499191) (lf 1810525) (lf 3522841))) (node (node (node (lf 7231862348606289805445) (lf 3244381) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 55528357404707) (lf 125358553464916) (lf 55528357404707) (lf 55528357404707)) (lf 12953567408) (lf 1062975421309026468)) (node (node (lf 14026940557) (lf 12214255623) (lf 14026940557) (lf 14026940557)) (lf 92919941079177) (lf 14832738501) (lf 130307430383788)) (node (node (lf 118207768879251) (lf 94569274638376) (lf 118207768879251) (lf 118207768879251)) (lf 26941055115281) (lf 118761685926038) (lf 17114710206)) (node (node (lf 1302559) (lf 12482797626) (lf 1302559) (lf 1302559)) (lf 855784546461073558) (lf 139103322218715) (lf 3408169))) (node (node (node (lf 40134926016521) (lf 3539301) (lf 40134926016521) (lf 40134926016521)) (node (lf 125905424130211) (lf 126459138850916) (lf 125905424130211) (lf 125905424130211)) (lf 55530505183301) (lf 7047274597)) (node (node (lf 12013756563) (lf 14362402902) (lf 12013756563) (lf 12013756563)) (lf 96218878664867) (lf 5436448841) (lf 892977)) (node (node (lf 10330573015638421454856) (lf 138549740404776) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 3691421747) (lf 53332287332377) (lf 3293443)) (node (node (lf 1318945) (lf 13893107776) (lf 1318945) (lf 1318945)) (lf 68723570860085) (lf 8265136760400524181660) (lf 3359031))) (node (node (node (lf 9887797112474236461060) (lf 3482023) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1368103) (lf 56630687899719) (lf 7047028777)) (node (node (lf 46731190509573) (lf 100065759117336) (lf 46731190509573) (lf 46731190509573)) (lf 97318390243469) (lf 14698602707) (lf 1728691)) (node (node (lf 32437673631771) (lf 17047060524) (lf 32437673631771) (lf 32437673631771)) (lf 12550824099) (lf 136903762026649) (lf 3195149)) (node (node (lf 123708011454623) (lf 15033172035) (lf 123708011454623) (lf 123708011454623)) (lf 35738356244535) (lf 123709823844560) (lf 3547567))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3227975) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 123705863938193) (lf 16644595832) (lf 123705863938193) (lf 123705863938193)) (lf 106115691405495) (lf 1859683)) (node (node (lf 95118293049477) (lf 3539315) (lf 95118293049477) (lf 95118293049477)) (lf 56628003282983) (lf 1035941177349128326) (lf 136904835899561)) (node (node (lf 117108257235091) (lf 10201194520) (lf 117108257235091) (lf 117108257235091)) (lf 1062944631225090188) (lf 51132995624981) (lf 7986798679)) (node (node (lf 120407194837147) (lf 13087703092) (lf 120407194837147) (lf 120407194837147)) (lf 1387141674136125476) (lf 1117015867454554264) (lf 3260687))) (node (node (node (lf 4630683653) (lf 3391829) (lf 4630683653) (lf 4630683653)) (node (lf 11476967587) (lf 14362001487) (lf 11476967587) (lf 11476967587)) (lf 7084410014100092207262) (lf 13134568224772871192612)) (node (node (lf 1695903) (lf 3473789) (lf 1695903) (lf 1695903)) (lf 6715398561535624495238) (lf 119860593524930) (lf 8389500973)) (node (node (lf 7822230220957683957892) (lf 13087506460) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16040452267) (lf 990909030104334484) (lf 8389615677)) (node (node (lf 121506840682651) (lf 12214460470) (lf 121506840682651) (lf 121506840682651)) (lf 11437512780695877238806) (lf 53332555767885) (lf 3178785))) (node (node (node (lf 581639) (lf 3318163) (lf 581639) (lf 581639)) (node (lf 29139809902597) (lf 123159664394326) (lf 29139809902597) (lf 29139809902597)) (lf 1597507) (lf 108203214782563847118569510)) (node (node (lf 14027202705) (lf 12886007872) (lf 14027202705) (lf 14027202705)) (lf 792726454291169416) (lf 15906480269) (lf 7449927727)) (node (node (lf 6715326495144419672198) (lf 11274838056) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 4362477585) (lf 53332287348821) (lf 1024065)) (node (node (lf 6375596059) (lf 116560715481146) (lf 6375596059) (lf 6375596059)) (lf 105015911276699) (lf 123709890928845) (lf 3309867))) (node (node (node (lf 84122371432581) (lf 3506535) (lf 84122371432581) (lf 84122371432581)) (node (lf 95119098552453) (lf 138553901154406) (lf 95119098552453) (lf 95119098552453)) (lf 55531042021381) (lf 7047274537)) (node (node (lf 46730922074131) (lf 15436144742) (lf 46730922074131) (lf 46730922074131)) (lf 102266259726498) (lf 123159329751244) (lf 974931)) (node (node (lf 119307817394327) (lf 105564659515436) (lf 119307817394327) (lf 119307817394327)) (lf 3691405347) (lf 53332287234073) (lf 3449251)) (node (node (lf 18143888220177) (lf 126456722931776) (lf 18143888220177) (lf 18143888220177)) (lf 35738221977629) (lf 53332690034775) (lf 3522871)))) (node (node (node (node (lf 1597573) (lf 3408201) (lf 1597573) (lf 1597573)) (node (lf 123708011454617) (lf 2080963) (lf 123708011454617) (lf 123708011454617)) (lf 106115691372719) (lf 7181492323)) (node (node (lf 139271) (lf 3375481) (lf 139271) (lf 139271)) (lf 88858040197222780681601030) (lf 57729259970569) (lf 7181459499)) (node (node (lf 86321931657349) (lf 125354526933016) (lf 86321931657349) (lf 86321931657349)) (lf 4228259887) (lf 12544200349672429731908) (lf 2039929)) (node (node (lf 120409073868947) (lf 117659824472116) (lf 120409073868947) (lf 120409073868947)) (lf 1387141674136010772) (lf 8255168603) (lf 3522835))) (node (node (node (lf 13221568645) (lf 3539285) (lf 13221568645) (lf 13221568645)) (node (lf 12013854883) (lf 16644694136) (lf 12013854883) (lf 12013854883)) (lf 1581121) (lf 130307766132933)) (node (node (lf 5435957261) (lf 10469212167) (lf 5435957261) (lf 5435957261)) (lf 22542605918217) (lf 5167947789) (lf 59930162339885)) (node (node (lf 30238650343447) (lf 117658213859356) (lf 30238650343447) (lf 30238650343447)) (lf 8781505959783715651750) (lf 103367511432038939215151174) (lf 2072796)) (node (node (lf 121506572181645) (lf 123157516910646) (lf 121506572181645) (lf 121506572181645)) (lf 100617327796375) (lf 68725718556749) (lf 3178789))) (node (node (node (lf 1630343) (lf 3514795) (lf 1630343) (lf 1630343)) (node (lf 55528357404677) (lf 138552827412566) (lf 55528357404677) (lf 55528357404677)) (lf 811075) (lf 131407277777063)) (node (node (lf 1812127763) (lf 589831) (lf 1812127763) (lf 1812127763)) (lf 1044931881915941000) (lf 778319) (lf 131407076245678)) (node (node (lf 7896026205551422750854) (lf 13892911144) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 106114751766697) (lf 53332287348809) (lf 794689)) (node (node (lf 10805829787) (lf 126456320278586) (lf 10805829787) (lf 10805829787)) (lf 102816283967642) (lf 123709890863261) (lf 3522861))) (node (node (node (lf 684626317392527492) (lf 3211631) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 125905424130181) (lf 17047715964) (lf 125905424130181) (lf 125905424130181)) (lf 125907840311429) (lf 7047258185)) (node (node (lf 15944596496389) (lf 16912539772) (lf 15944596496389) (lf 15944596496389)) (lf 90673421238059478307602444) (lf 6107603027) (lf 1007667)) (node (node (lf 720660063086346376) (lf 116559775957036) (lf 720660063086346376) (lf 720660063086346376)) (lf 12282405043) (lf 136903762043093) (lf 3547567)) (node (node (lf 53328528744465) (lf 589891) (lf 53328528744465) (lf 53328528744465)) (lf 68723839311901) (lf 12913148743045081579550) (lf 3277119)))) (node (node (node (node (lf 1597587) (lf 3539273) (lf 1597587) (lf 1597587)) (node (lf 8265006124671624773776) (lf 15033172040) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 140200686117023) (lf 15369789603)) (node (node (lf 647215) (lf 3506553) (lf 647215) (lf 647215)) (lf 127004935774371) (lf 99135754527527676485861384) (lf 8389501035)) (node (node (lf 117108257235077) (lf 17046896664) (lf 117108257235077) (lf 117108257235077)) (lf 4228243495) (lf 12544200349672429617172) (lf 2040040)) (node (node (lf 51129237069837) (lf 136351522422836) (lf 51129237069837) (lf 51129237069837)) (lf 99517749035156) (lf 14832853147) (lf 3424537))) (node (node (node (lf 11074183301) (lf 3490135) (lf 11074183301) (lf 11074183301)) (node (lf 24741763391523) (lf 2080975) (lf 24741763391523) (lf 24741763391523)) (lf 11806208975238779502624) (lf 1062977070778040484)) (node (node (lf 5436088337) (lf 11543830572) (lf 5436088337) (lf 5436088337)) (lf 10920940888539839889416) (lf 14832771277) (lf 139104127393965)) (node (node (lf 47832447049751) (lf 136349911810076) (lf 47832447049751) (lf 47832447049751)) (lf 3288719401) (lf 119311441748119) (lf 17114710206)) (node (node (lf 990879889489084556) (lf 138550679928886) (lf 990879889489084556) (lf 990879889489084556)) (lf 104465887019158) (lf 105180088500219139439820828) (lf 3227943))) (node (node (node (lf 40134925950981) (lf 3424613) (lf 40134925950981) (lf 40134925950981)) (node (lf 88255274414894044026257412) (lf 136354475212896) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1859779) (lf 1044962122311188646)) (node (node (lf 14161191059) (lf 14227767303) (lf 14161191059) (lf 14161191059)) (lf 58827831877675) (lf 1958095) (lf 909393)) (node (node (lf 10330320810210796666888) (lf 125355600674856) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 797232803100295312) (lf 66526426882073) (lf 3227907)) (node (node (lf 12819095707) (lf 12885450816) (lf 12819095707) (lf 12819095707)) (lf 68723839311931) (lf 139103053717661) (lf 3473717))) (node (node (node (lf 24740957921293) (lf 3408241) (lf 24740957921293) (lf 24740957921293)) (lf 125906229436549) (lf 1026932878448541828) (lf 57731139051561)) (node (node (lf 46730922074117) (lf 92369177608216) (lf 46730922074117) (lf 46730922074117)) (lf 95119232770189) (lf 14430150867) (lf 13651140118577370775602)) (node (node (lf 972865490711134344) (lf 126455380754476) (lf 972865490711134344) (lf 972865490711134344)) (lf 12550856883) (lf 136903762043033) (lf 3227913)) (node (node (lf 123705863954589) (lf 14228676692) (lf 123705863954589) (lf 123705863954589)) (lf 68723570745373) (lf 106389051217826615441096736) (lf 3440961)))) (node (node (node (node (lf 872488965) (lf 3260747) (lf 872488965) (lf 872488965)) (node (lf 2886000675) (lf 16912449608) (lf 2886000675) (lf 2886000675)) (lf 140200551866543) (lf 59930162274341)) (node (node (lf 1433745) (lf 3375485) (lf 1433745) (lf 1433745)) (lf 100617059360931) (lf 12175328519692063703106) (lf 8389501029)) (node (node (lf 117110136348821) (lf 100066027552796) (lf 117110136348821) (lf 117110136348821)) (lf 12819243183) (lf 121510330671253) (lf 8389615675)) (node (node (lf 85837127663780156267462668) (lf 105565330604086) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 34638307581975) (lf 53332555817045) (lf 3244315))) (node (node (node (lf 1105927) (lf 3277149) (lf 1105927) (lf 1105927)) (node (lf 55528894275619) (lf 126458065109076) (lf 55528894275619) (lf 55528894275619)) (lf 12953567392) (lf 1892455)) (node (node (lf 10805715081) (lf 12214919222) (lf 10805715081) (lf 10805715081)) (lf 128104447402149) (lf 15906480325) (lf 138554371571884)) (node (node (lf 100615985504407) (lf 98967321215016) (lf 100615985504407) (lf 100615985504407)) (lf 3288703017) (lf 972895731106496662) (lf 1024121)) (node (node (lf 2214846487) (lf 13087752250) (lf 2214846487) (lf 2214846487)) (lf 94905178124558541550665770) (lf 123709890977949) (lf 3424553))) (node (node (node (lf 40134926082057) (lf 3359079) (lf 40134926082057) (lf 40134926082057)) (node (lf 99517413499043) (lf 136354743648356) (lf 99517413499043) (lf 99517413499043)) (lf 55531042054213) (lf 66527500755045)) (node (node (lf 14161240211) (lf 15033171975) (lf 14161240211) (lf 14161240211)) (lf 102816082665643) (lf 6510223433) (lf 663601)) (node (node (lf 10330573015638421438472) (lf 17047027752) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 3959857203) (lf 66526426865737) (lf 3326211)) (node (node (lf 18144022470681) (lf 116561118134336) (lf 18144022470681) (lf 18144022470681)) (lf 33539064438813) (lf 9298167940976811344028) (lf 3408183))) (node (node (node (lf 9887797121270329483268) (lf 3539313) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 25841275035683) (lf 98530627489893313900199942) (lf 66527500509225)) (node (node (lf 46732801187861) (lf 102264782405656) (lf 46732801187861) (lf 46732801187861)) (lf 130304007577765) (lf 14430134419) (lf 15168323762)) (node (node (lf 32437539397651) (lf 100067638165556) (lf 32437539397651) (lf 32437539397651)) (lf 12550824083) (lf 136904298930329) (lf 3244301)) (node (node (lf 88521223381137) (lf 15033983072) (lf 88521223381137) (lf 88521223381137)) (lf 35738356211743) (lf 123709823844512) (lf 3178821))))) (node (node (node (node (node (lf 1106053) (lf 3260743) (lf 1106053) (lf 1106053)) (node (lf 123708011454621) (lf 16912449603) (lf 123708011454621) (lf 123708011454621)) (lf 106115691405487) (lf 6913040483)) (node (node (lf 112710479093893) (lf 3228023) (lf 112710479093893) (lf 112710479093893)) (lf 56628540153895) (lf 44535120453701) (lf 136355080093924)) (node (node (lf 99516339626131) (lf 116558433779736) (lf 99516339626131) (lf 99516339626131)) (lf 1062946280693858444) (lf 46734814781461) (lf 7986798647)) (node (node (lf 102814874558611) (lf 12080185396) (lf 102814874558611) (lf 102814874558611)) (lf 1387141674136125460) (lf 1794139) (lf 3293455))) (node (node (node (lf 78582687194285503361908741) (lf 3424597) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 12013838499) (lf 15033172047) (lf 12013838499) (lf 12013838499)) (lf 9371810785588751483038) (lf 13134568226422339960868)) (node (node (lf 927837191354318982) (lf 3539325) (lf 927837191354318982) (lf 927837191354318982)) (lf 8486285992611741450374) (lf 6241787981) (lf 7315497005)) (node (node (lf 1237015) (lf 10469572636) (lf 1237015) (lf 1237015)) (lf 12819226791) (lf 990910679573102740) (lf 14020088513050138345532)) (node (node (lf 86322065875085) (lf 13893025846) (lf 86322065875085) (lf 86322065875085)) (lf 11437512784544503480342) (lf 68725987057749) (lf 3359011))) (node (node (node (lf 1122439) (lf 3342687) (lf 1122439) (lf 1122439)) (node (lf 55528894308389) (lf 125358687682646) (lf 55528894308389) (lf 55528894308389)) (lf 565315) (lf 131407277777123)) (node (node (lf 7674638256168252833928) (lf 1597447) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1044931881915957412) (lf 8707854109071898083468) (lf 13503516619794991923246)) (node (node (lf 7895918115861830975622) (lf 13087604776) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 97318524526761) (lf 48934106603593) (lf 8389402689)) (node (node (lf 4228112407) (lf 117660227125306) (lf 4228112407) (lf 4228112407)) (lf 104466155454634) (lf 139103322218709) (lf 3391789))) (node (node (node (lf 92918464454789) (lf 3539303) (lf 92918464454789) (lf 92918464454789)) (node (lf 125905692598437) (lf 17047535718) (lf 125905692598437) (lf 125905692598437)) (lf 97926090784102505085681668) (lf 66527500755017)) (node (node (lf 29139004465171) (lf 16643981319) (lf 29139004465171) (lf 29139004465171)) (lf 1417261) (lf 114912791199888) (lf 974899)) (node (node (lf 119307280507017) (lf 13087637548) (lf 119307280507017) (lf 119307280507017)) (lf 3691405331) (lf 66526963769369) (lf 3482023)) (node (node (lf 35736342732825) (lf 136352327729216) (lf 35736342732825) (lf 35736342732825)) (lf 68723839311925) (lf 53332690001951) (lf 3359035)))) (node (node (node (node (lf 1204359) (lf 3424585) (lf 1204359) (lf 1204359)) (node (lf 123708011454609) (lf 647240) (lf 123708011454609) (lf 123708011454609)) (lf 106115691372703) (lf 6913024035)) (node (node (lf 385041) (lf 3408249) (lf 385041) (lf 385041)) (lf 88859811084653856798556166) (lf 99135754527527676485877828) (lf 109412288176133265261609002)) (node (node (lf 99516339658901) (lf 126454038577176) (lf 99516339658901) (lf 99516339658901)) (lf 7449485359) (lf 12544200349672429731860) (lf 8121147481)) (node (node (lf 837756402579759250) (lf 123157382692916) (lf 837756402579759250) (lf 837756402579759250)) (lf 99517816152213) (lf 6376087579) (lf 3277079))) (node (node (node (lf 10000375941) (lf 3359063) (lf 10000375941) (lf 10000375941)) (node (lf 15235113123) (lf 16912449615) (lf 15235113123) (lf 15235113123)) (lf 35738356260913) (lf 130307766132901)) (node (node (lf 2214731785) (lf 10470088732) (lf 2214731785) (lf 2214731785)) (lf 57727649128487) (lf 7315628109) (lf 139104127590605)) (node (node (lf 47830836387863) (lf 123155772080156) (lf 47830836387863) (lf 47830836387863)) (lf 1450033) (lf 103367511432038939215151126) (lf 16980476124)) (node (node (lf 720662262378037388) (lf 125356540198966) (lf 720662262378037388) (lf 720662262378037388)) (lf 105015642742935) (lf 51132995575837) (lf 3227941))) (node (node (node (lf 1122313) (lf 3342691) (lf 1122313) (lf 1122313)) (node (lf 55528894275589) (lf 17047404630) (lf 55528894275589) (lf 55528894275589)) (lf 1614019) (lf 131407143297191)) (node (node (lf 82814444134824463330082835) (lf 1105992) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1400875) (lf 909391) (lf 139654017433774)) (node (node (lf 1253401) (lf 116559507521576) (lf 1253401) (lf 1253401)) (lf 97318390276241) (lf 53332287348761) (lf 3162371)) (node (node (lf 10805829783) (lf 136351925076026) (lf 10805829783) (lf 10805829783)) (lf 35738222026805) (lf 139103322218653) (lf 3375413))) (node (node (node (lf 756683911430455428) (lf 3244399) (lf 756683911430455428) (lf 756683911430455428)) (lf 99517413499013) (lf 125908377182341) (lf 7047258153)) (node (node (lf 29139004497941) (lf 2080775) (lf 29139004497941) (lf 29139004497941)) (lf 97318390292645) (lf 5704933395) (lf 811091)) (node (node (lf 7969714099905612644488) (lf 117659287601196) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12550840499) (lf 119311441764505) (lf 3383707)) (node (node (lf 53330676293657) (lf 1597512) (lf 53330676293657) (lf 53330676293657)) (lf 33538661785629) (lf 1843297) (lf 3350935)))) (node (node (node (node (lf 1597603) (lf 3162443) (lf 1597603) (lf 1597603)) (node (lf 8265006124671624741008) (lf 15301640264) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 105015911309487) (lf 15504007331)) (node (node (lf 9961593105864873607174) (lf 3539321) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 100617059377319) (lf 647245) (lf 7315742765)) (node (node (lf 117110136316053) (lf 92369446043676) (lf 117110136316053) (lf 117110136316053)) (lf 7449468967) (lf 117112149942421) (lf 2040024)) (node (node (lf 51129505521685) (lf 138550545711156) (lf 51129505521685) (lf 51129505521685)) (lf 99517749035156) (lf 14698569883) (lf 3473689))) (node (node (node (lf 13221666949) (lf 3539287) (lf 13221666949) (lf 13221666949)) (node (lf 29139809902627) (lf 117661971955796) (lf 29139809902627) (lf 29139809902627)) (lf 106115691323553) (lf 8707908163813707907236)) (node (node (lf 10805715085) (lf 12080021511) (lf 10805715085) (lf 10805715085)) (lf 10920940892388331929608) (lf 15906513101) (lf 138554371768524)) (node (node (lf 84022336846697872777953286) (lf 138548935098396) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 4362477615) (lf 119311441649815) (lf 2089150)) (node (node (lf 990878240020267148) (lf 17047142454) (lf 990878240020267148) (lf 990878240020267148)) (lf 100617260679318) (lf 105181121531399715726917660) (lf 3309863))) (node (node (node (lf 22541666230281) (lf 3457381) (lf 22541666230281) (lf 22541666230281)) (node (lf 95119098552483) (lf 138553498501216) (lf 95119098552483) (lf 95119098552483)) (lf 1613893) (lf 1071983720075411622)) (node (node (lf 10403111059) (lf 14228185172) (lf 10403111059) (lf 10403111059)) (lf 58827831894059) (lf 1712209) (lf 909361)) (node (node (lf 10330573015638421454868) (lf 126455112319016) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 864788446912512144) (lf 53332287332425) (lf 3252619)) (node (node (lf 12819095703) (lf 13087801408) (lf 12819095703) (lf 12819095703)) (lf 33539064504365) (lf 139103053652125) (lf 3506485))) (node (node (node (lf 24740957888517) (lf 3441009) (lf 24740957888517) (lf 24740957888517)) (lf 8412490009117514285188) (lf 1026937276495052932) (lf 8121032777)) (node (node (lf 46732801155093) (lf 94568200896536) (lf 46732801155093) (lf 46732801155093)) (lf 130303739125925) (lf 14698586323) (lf 1859795)) (node (node (lf 972865490711117960) (lf 136350985551916) (lf 972865490711117960) (lf 972865490711117960)) (lf 12282388643) (lf 136904298930389) (lf 3293449)) (node (node (lf 106113677910169) (lf 14362001475) (lf 106113677910169) (lf 106113677910169)) (lf 95509714830349899919622172) (lf 123709890961617) (lf 3506497)))) (node (node (node (node (lf 2483101701) (lf 3293515) (lf 2483101701) (lf 2483101701)) (node (lf 6644129827) (lf 2080840) (lf 6644129827) (lf 6644129827)) (lf 140200551866527) (lf 13134568226422340206660)) (node (node (lf 1302663) (lf 3391869) (lf 1302663) (lf 1302663)) (lf 127005338427555) (lf 1679555) (lf 7315693645)) (node (node (lf 117110136283269) (lf 102265050841116) (lf 117110136283269) (lf 117110136283269)) (lf 16040468655) (lf 990910679573217476) (lf 8255266875)) (node (node (lf 85837127663781805736230924) (lf 12214362166) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 11437260579116744491030) (lf 68725718605909) (lf 3391773))) (node (node (node (lf 73735) (lf 3162463) (lf 73735) (lf 73735)) (node (lf 29140078370853) (lf 136353669906516) (lf 29140078370853) (lf 29140078370853)) (lf 106115624206496) (lf 108203214782563847118798918)) (node (node (lf 11879456905) (lf 12482723847) (lf 11879456905) (lf 11879456905)) (lf 97318121824393) (lf 13758931085) (lf 1957999)) (node (node (lf 118208171548823) (lf 100066832859176) (lf 118208171548823) (lf 118208171548823)) (lf 4362477613) (lf 118761685827734) (lf 8389599329)) (node (node (lf 4228128799) (lf 12482838586) (lf 4228128799) (lf 4228128799)) (lf 94905178124558541550665754) (lf 139103053766869) (lf 3457321))) (node (node (node (lf 79790579942186610048679940) (lf 3408231) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 125905692565667) (lf 138553766936676) (lf 125905692565667) (lf 125905692565667)) (lf 46734143692805) (lf 57731273498697)) (node (node (lf 1220629) (lf 15033491552) (lf 1220629) (lf 1220629)) (lf 102815948431523) (lf 53331750363153) (lf 13577299093589848621104)) (node (node (lf 88520954929301) (lf 98967589650476) (lf 88520954929301) (lf 88520954929301)) (lf 3557187619) (lf 48933972287513) (lf 3350935)) (node (node (lf 53328528793629) (lf 117660629778496) (lf 53328528793629) (lf 53328528793629)) (lf 68723570860077) (lf 9298167940976811278492) (lf 3424567))) (node (node (node (lf 86321394720901) (lf 3359091) (lf 86321394720901) (lf 86321394720901)) (lf 30239321546787) (lf 98531217785703672605851654) (lf 136904835916005)) (node (node (lf 46732801122309) (lf 105563317338136) (lf 46732801122309) (lf 46732801122309)) (lf 792728653582860428) (lf 14698569875) (lf 8121147495)) (node (node (lf 50031738724379) (lf 102266661453876) (lf 50031738724379) (lf 50031738724379)) (lf 6863008549520194945170) (lf 1117015867454570708) (lf 3162383)) (node (node (lf 106113677893785) (lf 15301640259) (lf 106113677893785) (lf 106113677893785)) (lf 34638576148527) (lf 123709823778976) (lf 3227973))))) (node (node (node (node (node (lf 1204357) (lf 3342663) (lf 1204357) (lf 1204357)) (node (lf 106113677861009) (lf 16913031292) (lf 106113677861009) (lf 106113677861009)) (lf 106115691405471) (lf 7181475939)) (node (node (lf 112711552966797) (lf 3252619) (lf 112711552966797) (lf 112711552966797)) (lf 56628540137507) (lf 40136939708425) (lf 128108541542568)) (node (node (lf 117108525670547) (lf 117657945423896) (lf 117108525670547) (lf 117108525670547)) (lf 1433647) (lf 51133264076821) (lf 7986667575)) (node (node (lf 120407060603027) (lf 13893009460) (lf 120407060603027) (lf 120407060603027)) (lf 1387137825643986964) (lf 6376104027) (lf 3326223))) (node (node (node (lf 10000343173) (lf 3473749) (lf 10000343173) (lf 10000343173)) (node (lf 15235063971) (lf 15301640271) (lf 15235063971) (lf 15235063971)) (lf 9371810785588483047582) (lf 130307766132963)) (node (node (lf 1187857) (lf 3383707) (lf 1187857) (lf 1187857)) (lf 8486322024707295297670) (lf 6241755205) (lf 68726792429645)) (node (node (lf 30238247673875) (lf 13892812828) (lf 30238247673875) (lf 30238247673875)) (lf 16040452263) (lf 1761367) (lf 16980476124)) (node (node (lf 88521223348365) (lf 116560447045686) (lf 88521223348365) (lf 88521223348365)) (lf 105015642841255) (lf 53332555767837) (lf 3391779))) (node (node (node (lf 1237127) (lf 3408225) (lf 1237127) (lf 1237127)) (node (lf 55528088969221) (lf 126458199326806) (lf 55528088969221) (lf 55528088969221)) (lf 581699) (lf 128108608643239)) (node (node (lf 1204243) (lf 1105987) (lf 1204243) (lf 1204243)) (lf 1044928033423917192) (lf 663631) (lf 140203773452463)) (node (node (lf 7896026202252887867526) (lf 11274879016) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 106114751783085) (lf 66526426882133) (lf 991329)) (node (node (lf 6375596055) (lf 123157785346106) (lf 6375596055) (lf 6375596055)) (lf 104466155454618) (lf 123709890928797) (lf 3440941))) (node (node (node (lf 92919001325701) (lf 3441003) (lf 92919001325701) (lf 92919001325701)) (node (lf 99517145063557) (lf 138555109113976) (lf 99517145063557) (lf 99517145063557)) (lf 125908377247941) (lf 57731273269289)) (node (node (lf 46731190509587) (lf 16644104312) (lf 46731190509587) (lf 46731190509587)) (lf 90671650296583557193433100) (lf 1728595) (lf 1007715)) (node (node (lf 88520954912905) (lf 11543314476) (lf 88520954912905) (lf 88520954912905)) (lf 3959840803) (lf 66526426767385) (lf 3514795)) (node (node (lf 53328528777241) (lf 138551351017536) (lf 53328528777241) (lf 53328528777241)) (lf 35738221912093) (lf 52232909938719) (lf 3391803)))) (node (node (node (node (lf 1335431) (lf 3457353) (lf 1335431) (lf 1335431)) (node (lf 8264866511433774596240) (lf 14227767368) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 140200686117047) (lf 106993846205060452603936802)) (node (node (lf 647185) (lf 3449251) (lf 647185) (lf 647185)) (lf 88859811120685952352403462) (lf 99135754527523827993837576) (lf 1941613)) (node (node (lf 117108525703317) (lf 136349643374616) (lf 117108525703317) (lf 117108525703317)) (lf 3154468903) (lf 12544182333624451366932) (lf 1693419988264484952)) (node (node (lf 981886983952621714) (lf 125356405981236) (lf 981886983952621714) (lf 981886983952621714)) (lf 12148162724) (lf 104576584825608357357961242) (lf 3375385))) (node (node (node (lf 11074117765) (lf 3408215) (lf 11074117765) (lf 11074117765)) (node (lf 8338730055520019054755) (lf 16913129596) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 35738356260897) (lf 128108474179749)) (node (node (lf 5435957257) (lf 11274616839) (lf 5435957257) (lf 5435957257)) (lf 10920940892388331929636) (lf 6241755149) (lf 139104127590573)) (node (node (lf 47832447000599) (lf 125354795368476) (lf 47832447000599) (lf 47832447000599)) (lf 26941189365801) (lf 103367511405016791359471638) (lf 16980476124)) (node (node (lf 8117288054694580748428) (lf 126456051843126) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 855784546461073558) (lf 68725718556701) (lf 3309861))) (node (node (node (lf 22541666164741) (lf 3375461) (lf 22541666164741) (lf 22541666164741)) (node (lf 88253503491431971867082756) (lf 125359358771296) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1630403) (lf 1071984270166999238)) (node (node (lf 10134659219) (lf 1105999) (lf 10134659219) (lf 10134659219)) (lf 32438747504683) (lf 1712335) (lf 909421)) (node (node (lf 18143619768341) (lf 117659019165736) (lf 18143619768341) (lf 18143619768341)) (lf 106114751766673) (lf 66526426882121) (lf 3187075)) (node (node (lf 12819112095) (lf 138550948364346) (lf 12819112095) (lf 12819112095)) (lf 35738222026797) (lf 139103053717709) (lf 3391797))) (node (node (node (lf 756688309476966532) (lf 3285391) (lf 756688309476966532) (lf 756688309476966532)) (lf 125906229502117) (lf 1026937276964839618) (lf 66527500738633)) (node (node (lf 46731190542357) (lf 2080903) (lf 46731190542357) (lf 46731190542357)) (lf 97318390292621) (lf 6107619411) (lf 811059)) (node (node (lf 972865490711134356) (lf 123156845821996) (lf 972865490711134356) (lf 972865490711134356)) (lf 12148170915) (lf 136904298930391) (lf 3178761)) (node (node (lf 87046201075363972919820304) (lf 1597519) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 68723570810925) (lf 53332690051105) (lf 3375425)))) (node (node (node (node (lf 873787397950718084) (lf 3195211) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8265006124671490523280) (lf 15435874376) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 105015911309471) (lf 1035953273856082082)) (node (node (lf 1187975) (lf 3187075) (lf 1187975) (lf 1187975)) (lf 127005338443943) (lf 745551) (lf 68726792478821)) (node (node (lf 99516339626117) (lf 94568469331996) (lf 99516339626117) (lf 99516339626117)) (lf 11879702699) (lf 121510599237781) (lf 16712007896)) (node (node (lf 51129237020685) (lf 17047126068) (lf 51129237020685) (lf 51129237020685)) (lf 12148048020) (lf 120960977617050) (lf 3490073))) (node (node (node (lf 13221798021) (lf 3359067) (lf 13221798021) (lf 13221798021)) (node (lf 55528088969251) (lf 123159530176596) (lf 55528088969251) (lf 55528088969251)) (lf 106115624206496) (lf 1044961022799544484)) (node (node (lf 11879456909) (lf 12080701492) (lf 11879456909) (lf 11879456909)) (lf 10920940892388331913224) (lf 14027432077) (lf 138554371768492)) (node (node (lf 100615582834835) (lf 17046929436) (lf 100615582834835) (lf 100615582834835)) (lf 35737416605737) (lf 118761685926086) (lf 17114710206)) (node (node (lf 990879889489035404) (lf 105565599039546) (lf 990879889489035404) (lf 990879889489035404)) (lf 104465886920854) (lf 123709890978005) (lf 3375401))) (node (node (node (lf 40133852274697) (lf 3506533) (lf 40133852274697) (lf 40133852274697)) (node (lf 99517145063587) (lf 17047486560) (lf 99517145063587) (lf 99517145063587)) (lf 46734412161093) (lf 1908841)) (node (node (lf 14161207443) (lf 14362001415) (lf 14161207443) (lf 14161207443)) (lf 10994736874783114616866) (lf 53331750395977) (lf 893033)) (node (node (lf 10330573011789929414664) (lf 136350717116456) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 1466419) (lf 66526963769429) (lf 3285391)) (node (node (lf 855771900802187414) (lf 12885491776) (lf 855771900802187414) (lf 855771900802187414)) (lf 33539064504349) (lf 9298167940976811344076) (lf 3522869))) (node (node (node (lf 42334217805837) (lf 3457393) (lf 42334217805837) (lf 42334217805837)) (lf 8412526040113556504708) (lf 1630279) (lf 8121032745)) (node (node (lf 29139004465157) (lf 98966247473176) (lf 29139004465157) (lf 29139004465157)) (lf 130303739125901) (lf 14295916691) (lf 1859763)) (node (node (lf 1269787) (lf 138550008840236) (lf 1269787) (lf 1269787)) (lf 12282388627) (lf 123709622493337) (lf 3178765)) (node (node (lf 123705863954585) (lf 14362894422) (lf 123705863954585) (lf 123705863954585)) (lf 1564735) (lf 123709890961569) (lf 3522881)))) (node (node (node (node (lf 4630585349) (lf 3342667) (lf 4630585349) (lf 4630585349)) (node (lf 87650737709102135901454371) (lf 14227767375) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 140200551833775) (lf 13134568226422340206628)) (node (node (lf 1433735) (lf 3416479) (lf 1433735) (lf 1433735)) (lf 127005875298467) (lf 1794253) (lf 7315693613)) (node (node (lf 7822122132367603810436) (lf 105563585773596) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11745452199) (lf 990910679573217428) (lf 8255135803)) (node (node (lf 88521223397525) (lf 13087719478) (lf 88521223397525) (lf 88521223397525)) (lf 11437512784544503578662) (lf 51133398294557) (lf 3490077))) (node (node (node (lf 188423) (lf 3211615) (lf 188423) (lf 188423)) (node (lf 24741763391493) (lf 138552693194836) (lf 24741763391493) (lf 24741763391493)) (lf 106115624206496) (lf 108203214782563847118798886)) (node (node (lf 14026940553) (lf 12483354682) (lf 14026940553) (lf 14026940553)) (lf 128104984289445) (lf 15906611405) (lf 7449960551)) (node (node (lf 118209782161559) (lf 102265856147496) (lf 118209782161559) (lf 118209782161559)) (lf 4362477609) (lf 118211594469526) (lf 8389599297)) (node (node (lf 6375612447) (lf 12482895930) (lf 6375612447) (lf 6375612447)) (lf 94905178115550791936065562) (lf 121510733455517) (lf 3506473))) (node (node (node (lf 79791760533807327459983364) (lf 3424615) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 125906229436579) (lf 17047519332) (lf 125906229436579) (lf 125906229436579)) (lf 55530236715013) (lf 57731273498665)) (node (node (lf 15944596496403) (lf 15301640199) (lf 15944596496403) (lf 15944596496403)) (lf 95669055742114) (lf 5436416017) (lf 1007735)) (node (node (lf 119307280507029) (lf 100067101294636) (lf 119307280507029) (lf 119307280507029)) (lf 3557187603) (lf 66526426865689) (lf 3391749)) (node (node (lf 35736342749209) (lf 123158187999296) (lf 35736342749209) (lf 35736342749209)) (lf 68723570860061) (lf 9298154428528259072156) (lf 3473719))) (node (node (node (lf 95117487743109) (lf 3473779) (lf 95117487743109) (lf 95117487743109)) (lf 56627600613411) (lf 98531217821735768159698950) (lf 128108608659625)) (node (node (lf 86321931657363) (lf 13087473688) (lf 86321931657363) (lf 86321931657363)) (lf 8707655931444491223180) (lf 8043744303020015894674) (lf 8121147479)) (node (node (lf 10404368998033204142098) (lf 105565196386356) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1482805) (lf 1008925627905638552) (lf 3211535)) (node (node (lf 123705863938201) (lf 15302418532) (lf 123705863938201) (lf 123705863938201)) (lf 34638576148511) (lf 123709555343520) (lf 3342661))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x29b614486c30c7d 0x27244e1845b0a15 0x81421e4a6f937a 0x80c0f980a494e3) (w 0x29d644f87ce94e7 0x1f641d04a77911a 0x29ee44f888c94f3 0x1c9a53ec7630fa1)) (q (w 0x221c40c4a7f8b8a 0x2a06001849b0ea6 0x2a0e04c809b0845 0x2a162dc85c90945) (w 0x128a543c89f1045 0x1fda544c5bd0b9e 0x1fde41584330ed6 0x14fa545c3590709))) (q (q (w 0x21e442a4a8d89f2 0x187c548c7d3151f 0x1d563aa87529527 0x5ec3bd8a958006) (w 0x1ee0ce819900f6 0x2543a888990efd 0x5ec0bc8a978006 0x2a660ce819900ea)) (q (w 0x185a54dc88f0fe5 0x4413a4a9d844e 0x229c3ec4a9f800e 0x216a551c7ef1543) (w 0x2a96427885b914e 0x222a553c4fd0df5 0x15e438a4aa99542 0x227644f889c9557)))) (q (q (q (w 0xb8a556c89f0fe1 0x2abe18283010446 0x20a2558c35b0709 0x29f445048298ece) (w 0xd6c39283851567 0x2ade1228382956b 0x225255cc0dd0721 0x2aee3eb870f0ed6)) (q (w 0x2af60fc820d0149 0xe0a55fc229054d 0x2b0e1f78ac18492 0x1e1a562c23d0705) (w 0x201c3aec0950eba 0x2b1e04083048f0f 0x1843be88970edd 0x21f43794ac9812a))) (q (q (w 0x2b2e10480a490fb 0x2b3608184f70a3d 0x1cd2567c8290fa9 0x227c3c84ad1881e) (w 0x55c3e7c7cf15a7 0x2b5e279853695ab 0x128a3ebc76b0fad 0x1ca256cc5cb0b76)) (q (w 0x223c3ee4adb8d1e 0x184433f86508fbb 0x2b7e27b86fa95bb 0xef2570c36b0765) (w 0x1dac3f14ae382ee 0x217e447885e8fc7 0x2b961b881090721 0x1c5a573c4f30a75))))) (q (q (q (q (w 0x212c4244ae98af2 0x2bae33e87129093 0x1cd2314c6290df5 0x174c3954aed87ee) (w 0x2a26544872a95df 0x512578c6130df5 0x2bce1d883b503aa 0x205a57ac4bf0d75)) (q (w 0x25424d877f1132 0x1f64453878e95ef 0x1bea57cc1550fb3 0x15ac38a4afb844e) (w 0x2bfe55087b695fb 0x19f43884b018746 0x27841058a4e9607 0x26ec45f8016960b))) (q (q (w 0x214e44788529377 0x2c1e46a8a210149 0x1cba4f9c9f3002d 0xf8c2194b098d5e) (w 0x2c3653a87f09617 0xe061f18b0b0702 0x2142585c6af0e51 0x9841614aad955a)) (q (w 0x223c3e34b0f8696 0xdc408083909623 0x2c4658887d09627 0x1c923e2c89f0f89) (w 0x1cb258ac3f10b5e 0x13a42874b178b32 0x2c6e27a851e9633 0x272458ec4090e69)))) (q (q (q (w 0xdbc1c74b1f94be 0x2c8e20483c69643 0x2142592c257071d 0xd240524b27913e) (w 0x29ee53d88509653 0x1e823e4c8790f91 0x1d943e947a18ed6 0xa441ba83b49657)) (q (w 0x2cbe0e780a4965b 0x102c1db4b318636 0x209a59ac2951667 0x29259bc85510f2) (w 0xd641cf4407880e 0x2cee54886209673 0x103c3994b3d870e 0x82c2bd8172967f))) (q (q (w 0x2d0e1ac83869683 0x228a5a2c7d7070d 0x2a9432048a390f2 0x2d263b28890968f) (w 0x295a402c86f1009 0xa641634b4b8e6a 0x12ec25c8726969b 0x2d463478b16969f)) (q (w 0x1e725a9cb0d0715 0x96c1c7479d913e 0x2d5e357863296ab 0x18c25acc25b0729) (w 0xc840524b5b8c22 0x2d7e567838896bb 0x2d861f083e512ed 0x143a5b1c3e51221)))))) (q (q (q (q (q (w 0xa540524b65959e 0x2da620183b296cf 0x2dae16482210595 0x2db620884130149) (w 0x2a2449a4b6f8876 0x2dc62e6872a9513 0xeca5b9c74312b1 0x16643954b758832)) (q (w 0x2de61a280a496ef 0xf1c1e581cf16b9 0x10e25bdc1cb16bb 0x10142034b7d8692) (w 0x174c279851e880f 0x2e0616e83ca96ff 0x1db63b687e50779 0xb0a5c1c1810795))) (q (q (w 0x1cd44f44b8584aa 0x106c20e80a4970f 0x7dc0e78b4a9713 0x2e2e1e789ce9697) (w 0xf123b3c7670f3d 0x205c24d479f882a 0x1e7e16d879e902f 0x2940c08417078d)) (q (w 0xb741e244178f3e 0x2e3e1058440971b 0x2284412c88f1049 0x7f40ff89de9723) (w 0x264c1228a5a9727 0x2e5e5488382972b 0x1bc42874b998c42 0x2e6e07a855d070a)))) (q (q (q (w 0x2e7624780af0919 0x85a5cfc4e90a59 0xf12108c2110132 0x85e36683290646) (w 0xe0a5d0c6050c3d 0x126a5d1c35b079a 0x2923a7c74f102a 0x24d240ac0c1063a)) (q (w 0x44c2904ba58e76 0x2ea609d80a4974f 0x248c542ca850e55 0x1d1c4968bab924e) (w 0x11b431b4ba5974a 0x13cc37d4bad84d6 0x2ec627a8522975f 0x1faa5d9c0c10149))) (q (q (w 0xe3a3f5c78310de 0xd4421f4bb586da 0x12fc2514bb7840e 0x2eee1f783829773) (w 0x2ef61b98403078d 0xe2a416c8a71059 0x16f45d84bbf81ea 0x2f0653b83829763)) (q (w 0x2f0e14286670565 0x2f1632f8285055d 0x10fa5e3c67f0589 0x2f2604d834f0852) (w 0xe7a5e5c12f1499 0xed25e6c705050a 0x136c2484bcf827e 0x7dc5654bd18cf2))))) (q (q (q (q (w 0x12ec015847083ef 0x9ac16386330c6e 0xd6c5624acb975a 0x1b9c30f4bd387aa) (w 0x228442a8bd58e4a 0x1f443e987630eca 0x1f4654d87928ec7 0x4941fb81550866)) (q (w 0x1e5a54dc3b50762 0x7440c747979096 0xc7c11482e297af 0xa041fe839e97b3) (w 0x2f76043830497b7 0x20ec24d87571035 0x206e11f82b68eaf 0xb0a41dc2910761))) (q (q (w 0x130c0db416182c2 0x1c3a5efc1fd0e5a 0x1bf42ad86658cca 0x2f8e07a850e97c3) (w 0x18ca5f2c087036d 0x1bf45324be78cfe 0x2fae2bd871497d3 0x15745f6c05b02b5)) (q (w 0x2fc60f38bec97df 0xeca5f9c5730e29 0x116c2894bf5827e 0x2fe622d8b1897ef) (w 0x143a5fbc55517ed 0x2fda5fdc6210dda 0x2ffe07d8bfd8b4e 0x18925ebc0d517ad)))) (q (q (q (w 0x552600c45b0cd6 0x4fc29d45ef8bde 0x3016302861c9807 0x1894603cb270f71) (w 0x2b4e56988229813 0x302e3de88790f29 0x16c15b8c0d82b6 0x21445fd4c0f867e)) (q (w 0x206424d48239046 0x214638089b49033 0x143a608c1410769 0x1b843718621166e) (w 0x208c3b0888d0e1e 0x208e0778bf08ec3 0xe3a609c26f0729 0x223c3dd4c1584d2))) (q (q (w 0x7641fb843a8f77 0x306614c83b0982f 0x1ef218bc31705c1 0x2d243de47658eca) (w 0x306e04383029693 0xe225e0cbc10e1d 0x1f3c0ad4c1d9522 0x308653a880a983f)) (q (w 0x1e623bfc77f0129 0x223c3c9476b8ed6 0x1e662b18bf08f27 0x29242ac8a310a9) (w 0x1902451c34f068e 0x1c1c1d04bf188f2 0xa445794c23825e 0x309e2b78714984b))))))) (q (q (q (q (q (q (w 0x2e463928b910a19 0x2efc3decb2b0f79 0x30a6092853e9657 0xe1c615c6f10a19) (w 0x301622d8c04985b 0x2d0a558c3d91561 0x49c54b4c2f848a 0x37c0f74c318256)) (q (w 0x225c3a987a30006 0x2543c0877d110e 0x30ce1ac8bba8ea7 0x308a61ac6e90a19) (w 0xfe41b084331546 0x30de2d2850c9547 0x30e6305860d1501 0x143c61dcb370c39))) (q (q (w 0x30f6274854508b6 0x1bbc39288550c3d 0x1be42904c3f8dd6 0xc945974c418726) (w 0x1242597c3b50766 0x16f42cb44dd89ba 0x3b41eb83849887 0x282c5198a84988b)) (q (w 0x311e1ac83a2950b 0x31261ad83cd0709 0x312e0ad87cf0709 0x197c5e28c070c3d) (w 0x19b415b4c4d8c0a 0xdb41ca4c4f848a 0x156407a8c4a98a3 0x207e40f849a98a7)))) (q (q (q (w 0x27a262ac0ed1895 0x2b3c2864c5787ca 0x1f640ac4c59870a 0x59c0354c5b9846) (w 0x10e20b3c0bb004e 0x1c1c4da4c5d8696 0x1c144da4c5f949a 0x16445dc4c6194ca)) (q (w 0x2ee6228872b0e52 0x14ac631c82d1011 0x185437d4c65891a 0x1dce443877298cf) (w 0x55a634c12702ad 0x221c3fe4c6b825e 0x225c3a680028ffb 0x31b63a089de8e9b))) (q (q (w 0x31be04081fb036d 0x31c61ad83d90711 0xbf2639c2dd045d 0x1d8263ac25505ba) (w 0x116c33a8c778ab6 0x31ee20c873498f3 0x316263ec8bf0149 0xeda63fc6e50dc6)) (q (w 0x127c2ed4c818532 0x1b1c32845db8bc2 0x13a429745e1852e 0x321603480c49907) (w 0x292643cb6d0e69 0x2ca2644c41f0842 0x1c044d74c8b86a2 0x323e1ac8ac4991b))))) (q (q (q (q (w 0x3246124823d12a5 0x324e61f87630705 0x325639b83f71799 0x325e206840b0149) (w 0x2d9a64cc1d50149 0x2d9e1d983b10276 0x18d264dc4e90a19 0x188231ac2650c22)) (q (w 0xaba282c6ed0a0a 0x327e1c38c9d8f7a 0x2db405283470879 0x177e0c885de9943) (w 0x26a2651c4090879 0x2f32652c6ff0e02 0x9144b84ca786b2 0x155c2af89089953))) (q (q (w 0x1e0e43787829957 0x100620087eb0129 0x101a3f5c3330682 0x128a437c4091466) (w 0x5b2464c8c911a2 0x229c53c416d8246 0x26421448d187ee 0x269456c44298136)) (q (w 0x225c3d14a79933e 0x1cdc4f44ad98efa 0x156c2ab8a12995b 0x2b6656c8094995f) (w 0x142a658c5930359 0x102439b45058a0a 0xfc41ec891c9967 0x8ae11586fa996b)))) (q (q (q (w 0xeda20bc373082d 0x32e64778cb7881e 0x32ee47982451215 0x325a63ec9c118f9) (w 0x32f620788ef1466 0xdcc0238049075d 0x14f21d7cc7d014a 0x13041804cbf827e)) (q (w 0x30ac1c244c1897e 0x330656889789857 0x1e6a661c5410bf5 0x5fe0bf80030eaa) (w 0x183c3ad87ed1099 0x229c43e460f8006 0x1e6e0c283c68eab 0xeca426c67b0e1d))) (q (q (w 0x1bbc30f487d8282 0x331e309822e998b 0x2cc215ec2bd02d5 0x229c3f24b318182) (w 0x224454786248fcb 0x332e14282b29993 0xbf2666c0650585 0x1d440014ccf85c6)) (q (w 0x1e0e3c180948ea3 0x3346274812f0a59 0x59a669c40f087d 0xc8c16f4167808a) (w 0x1be022806e99ab 0x120a0a3c047028d 0x113c2404483889e 0x185e22986168903)))))) (q (q (q (q (q (w 0x1b3254ec4531539 0x134c36446cd89a6 0x11d622684748d93 0x11ba239c44d08e5) (w 0x114427f446f889a 0xa9e02482a689ff 0x1b2a151c0490545 0x12415246cb89a6)) (q (w 0x2afe18f8abe854b 0x50a0a4c0470291 0x11c0a54143808e 0x51602381448297) (w 0x1392271c4cf09c5 0x11403544cf899e 0x1b6022806c80d7 0x2d52238c44d08e1))) (q (q (w 0x134c40a44e586de 0x11ee021847a902b 0x11fa23ec04308f9 0xf402e447f8086) (w 0x17e01e805e80bb 0x1192030c03d00c1 0x132c2f44465888a 0x17ae26585ea8bd3)) (q (w 0xa32362c4cd0d89 0xfc09a428d8082 0xa2e020828a826b 0x1e7a147c041051d) (w 0x13d4621479f86e6 0x18d633f86349887 0xeca536c70514d9 0x17545ef4cd786e6)))) (q (q (q (w 0x3366210873497bf 0x2b22668c54919a1 0x28c5bd4ac9807a 0x85e26982168147) (w 0x30e2411c5551045 0x3d463c4b7b8896 0x2a264918a889873 0x2b2a5e4c0991791)) (q (w 0x19e46074acb8016 0x30c601f8c30981f 0x2a623f5c33f0fd5 0x1d6c0014a9987b6) (w 0xe3ac80028eb7 0x923acc75f0049 0x1e0404a40258ed2 0x1da63be80948ebf))) (q (q (w 0x33204ac7850129 0x1e2c066477d8f12 0x1e063d3821e819b 0x87a3c2c7a9043d) (w 0x207424d421f8f4a 0x163e41b858e8937 0x1a323c4c8690d19 0x220c379468d90ce)) (q (w 0x1e9644086f28f17 0x1c22379c87f0de5 0x221438447a79112 0x1df6453877c8e13) (w 0x163a10fc8a7043d 0x21e4407458f914e 0x203e43c88608f53 0x1e1240ec87910ed))))) (q (q (q (q (w 0x21e43c4478590f2 0x204642588108f13 0x1f9a419c84b1065 0x227c3ac47e7913e) (w 0x1e0644f87808eb3 0x1f2a406c88f1019 0x1fe43e047cb8ff2 0x963fc80248f83)) (q (w 0x20f2066c7f90199 0x225c3b447f9912e 0x1de644c87788ed3 0x205a3a8c8990ea1) (w 0x221c40148179132 0x1eb644387ac9007 0x1c223d9c8870f65 0x210c3ba4709910e))) (q (q (w 0xe42180028eeb 0x126a04ac8430129 0x1fb43ad449b9086 0x114e22980168eb7) (w 0x5a226c44d002d 0x114400b449d893a 0x110e221801688a3 0x5a227c44f002d)) (q (w 0x231400b44a18942 0x20de4f780168fdb 0x5a41ec9ed002d 0x251400b484392ca) (w 0x218650580169097 0x5a433c9ff002d 0x27dc00b48699246 0x21e64c1801690ef)))) (q (q (q (w 0x5a43fc9d5002d 0x280c00b4881933e 0x221647f80169107 0x5a443ca07002d) (w 0x4c251401793f6 0x2e00584a28027 0x11ea00ac0150945 0x111c23e447b888e)) (q (w 0x11fe223847e88fb 0x11f223dc4c908f5 0x132423f447d8992 0x120e268848288ff) (w 0x2afa240c4d10901 0x231c22144a38092 0x113e025844e8887 0x20da268c03b0fd9))) (q (q (w 0x233441e47ed919e 0x20f64598842906f 0x2182421c8b11095 0x2384433484b91de) (w 0x219e456886890c3 0x27ca434c8d910ed 0x22dc43c487791aa 0x21fe461887e90f3)) (q (w 0x220a440c8bb1101 0x22a4442488391ce 0x221e4758886910b 0x334200bc8dd002d) (w 0x27405148898e0e 0x223e4938a888147 0x128244bc01310ed 0xdec1e5418b8316)))))))) (q (q (q (q (q (q (q (w 0xe820c5c4a10316 0x914497489986b2 0x1be4291489f922a 0x62c1bc83ca914f) (w 0x6041e4418b8b26 0x254a456c407014a 0xd3c45648c58d36 0x19406248ad868e)) (q (w 0xdcc20c83c491ab 0xd741af8a9491ff 0xdec1bc84a09247 0x15942b08900928b) (w 0x24242b38a1292cb 0x29d43ed496592ca 0x260e1ac8899070a 0x11b401b86b50609))) (q (q (w 0x228c09d8cd6933f 0xb0a4eac403086e 0x10540528069069a 0xa441da83b10276) (w 0x211220ac37304aa 0x236c54b475d8eba 0xada422c9f9144a 0x2641a949ed8482)) (q (w 0x27ce25d847093df 0x18444fbc6370c66 0x17ec52949fb8cfa 0x13243c3847e93ff) (w 0x9f411982b28f0f 0xa0419782b49407 0x1174289432f9862 0x282e13e8c30940f)))) (q (q (q (w 0x2a2600a80131105 0x1d62505c2811415 0x1d422e8053047e 0x5444b423f81f2) (w 0x16c2b18bd08eb3 0x540098866912f 0x31e602d8bd0957f 0x334600a80131375)) (q (w 0x336e00980151079 0x13e427d801508a1 0x337629e85390096 0x337e1b881050721) (w 0xdbc4434ce1802e 0x339634f8c0099c7 0x204a673c0f50709 0x2c43f4ce98f82))) (q (q (w 0x21e2675c0150026 0x33b600a80130016 0x30861c38c210925 0x17ea66dc00b19b5) (w 0x1cc1754cef8ade 0x49c3be4cf18672 0x13c1594cf389da 0xb44306821e99eb)) (q (w 0x16c33c82b699ef 0x1540f5815a99f3 0x2a260058a8899f7 0x33f6220834f16dd) (w 0x2fea668c00b19a1 0x143267fc67308b6 0x19022f7c8890bde 0x20a42f74d018c0a))))) (q (q (q (q (w 0x1f343ea882d0f2e 0x17be09784e90ab2 0x1c14142865f1a01 0x17a43fc87a29a07) (w 0x161c02a81bf03de 0x14340ab81551112 0x1f8454387971066 0x4bc27485490fb6)) (q (w 0x1fe626a85fc8f47 0xa9439883290e69 0x341e22d86209a0b 0x1ccc684c31d0d95) (w 0x343607e8a809a17 0x47a687c36b071d 0x19f43194d118012 0xc941524d138c22))) (q (q (w 0x3bc2d3850c9a2b 0x41443f4d178ab2 0xc9411082a49a33 0x20b43c74d1b876a) (w 0x220268fc52d1a3b 0x269400a800b0026 0x7b40f2892c9a43 0x349635e87309a47)) (q (w 0x754693c0cf0289 0x55a694c3b1076a 0xe4c1da80dd024a 0xadc15a823104f2) (w 0x90430f4d2b86d6 0x261e4c38cec9a5b 0x34aa676cb370c3d 0x187a697c7c10ed6)))) (q (q (q (w 0x1a3c3934d31951e 0x1e445438bf69a67 0x34de42c86209a6b 0x34e64138a8f0c41) (w 0x208a69dcb271015 0x34d607785a71a6a 0x34f6302865f0c3d 0xada606cc0d189d)) (q (w 0xf40ab4d3f8f7a 0x8f46544d41807e 0x2afe0058abe9953 0x187a6a1c55d19fd) (w 0x27646754d339a66 0x33ae2cf850c93b3 0x110421d840d1145 0xb4c3a787769a8b))) (q (q (w 0x351e17582e900f2 0x20a41c386f117c5 0x188442c88570fae 0xfdc39a8a409a93) (w 0x353653a8bd29a97 0x1b323acc00b0eb1 0x2641aa4d4f8652 0x166c2864d518142)) (q (w 0x181c30f4d5389d6 0x3440904d558d22 0x35665688a689aaf 0x1ecc1474d5b9362) (w 0x2f4c6a289769abb 0x29aa6afc8eb145e 0x1cd45354d6195a2 0x4144434d6387ee)))))) (q (q (q (q (q (w 0x24d46b2c26d04b6 0xf44687839112ee 0x11026b3c36b079e 0x9146a14d69865a) (w 0x5400988429ad7 0x1a7440c4d6d8016 0x35c613683969adf 0x205a4a5c94b1ad9)) (q (w 0x35b66aa862508c2 0x35ce224844b0ea9 0x31220f7cad903dd 0x161c2864ad981ea) (w 0x71c0aa4c4989d6 0x11142874d7583be 0x31242c74d778892 0x163e275817d0b3e))) (q (q (w 0x35e628684a70a1d 0x114c37d4d7b902e 0xdac1c84d7d88a2 0x25bc1378a4e9aff) (w 0x1dfc36088189b03 0x2212360c751152a 0x526c1c105022e 0x26ea6c2c25b17ba)) (q (w 0x36260828d87822e 0x258a6c5c2370c3d 0x25ea6c6c33b067e 0xd6c6734d8f8e02) (w 0x364e05b84409b23 0x365602a81e302b5 0x1d6219cc339056d 0x2b444d347599442)))) (q (q (q (w 0x2c00988869443 0x143a6cbca2f002a 0x207c3ad84ed01c6 0x366634e86910c36) (w 0xec26cdc40f0765 0x205a6cec36b081e 0x35b66aa8d6d0d3a 0xad26cfc3ff0741)) (q (w 0x207a6d0c2b70432 0x1ba438e871f1af2 0x13c12382b6903f 0x11ee23d86409b47) (w 0x94a6d2c1e90ebd 0x282c1d042538f56 0x9f415747ab873e 0x13c40d4da78466))) (q (q (w 0x36a627c86fa9037 0x1c046d5cad11279 0x27f446f8af69b5b 0x35dc57b4daf944e) (w 0x18246c54d779a82 0x36c61b888809b17 0x24b40828117002d 0xe6e1cd83bc9b67)) (q (w 0x283a2d9c7570b65 0x4ac0ac47578ace 0x13ac2854db583c2 0x36e61b08bcc9b6f) (w 0x36ee1e983d912fd 0x2a1c231824717f5 0x9bc1c74dbd964e 0xdc41b78d869b7f))))) (q (q (q (q (w 0x2a526c3c38f072e 0x94a6e0c8190c12 0x1902129c2b70e9a 0x4ac6cf4dc38dda) (w 0xd845ed4d9f86c2 0x3716303861c97b7 0x21da6e3c1bb02ad 0x34b26e4c117020a)) (q (w 0x13b42874dcb8c0e 0x2284412850a9b9b 0x13f41b886fa9b9f 0xffc1fe875e9ba3) (w 0x30de2ac8c369ba7 0x1bb41cb80dd0a1d 0x214c312861d0462 0x325c21d4dd5904a))) (q (q (w 0x3766207843a9baf 0x34626edc34f0881 0x343c1c8803304b6 0x152464d4d1986d6) (w 0xdc41b788829bbb 0x37863d488269bbf 0xe526f1c36b0725 0x152458c4de5820a)) (q (w 0x246c08b88809633 0x245c66f883c9bcf 0x37ae613896e9bd3 0xdbc13782731079) (w 0x37b61c8839706e2 0x88468989f30c6d 0x193c36382a30012 0x1f824f9c6110ca6)))) (q (q (q (w 0x75421d4d139066 0x27ca6f7c53f0286 0x7945f749f38cfa 0x1bb42854df181de) (w 0x2b4c0ab4df38c3a 0x15bc3884df58a1e 0xa8e19382a29bef 0x34b26fcc6530c9e)) (q (w 0x115c57b4dfb8d52 0x37f62aa85131aa6 0xe426ffc6bd0c79 0x26ec6c48e0186e2) (w 0x24746c3826d04b6 0xfa41f5897d12c2 0x9fc3604d8787ca 0x115c26f8129025a))) (q (q (w 0x320c320863d08ba 0x20d4432848f0922 0x11e42ae805b1026 0xd8c1b287509b13) (w 0xcec34f8c4c86c7 0x4a454b4c4d8482 0x179c3af4e03825a 0xddc22645e79032)) (q (w 0x4fc5734e0586ea 0x13c454a85e695cf 0x2a022f3c52f0a62 0xed2703c4ef09e2) (w 0x1a646e54e0986d6 0xecc1508ba89b97 0x17ea5d4cc970762 0xd42394e0b8b6e))))))) (q (q (q (q (q (q (w 0x383e40787de9c1b 0x38461428bcd0c86 0x50a709cbf71435 0x385e6f78e15839a) (w 0x1b3c61882190c7d 0x1c1430e8a6d0c42 0x25643408a630c0a 0x1e6422d805700a2)) (q (w 0x195c5168a051436 0x209c547882110b6 0x1dac0f3815b02aa 0x29aa70cc5591056) (w 0x35844f34e1b881e 0x2b826b0ca550e96 0x38647094d1b9a36 0x345a709c5a701de))) (q (q (w 0xad436a863f0dda 0x1e5442d8a870eca 0x16c3cc878f0f22 0x298c50d8705050a) (w 0x195c7098a5d0cfa 0x384c52e4d1781de 0x26cc68b89590d06 0x352268bca551ac2)) (q (w 0x8dc6cc4d49848a 0x309c5254d618c3a 0x1a1a70cc5491c27 0x2d941c34e1d8c76) (w 0x9146a486ef0dda 0x20a458c8e1296cb 0x366430e4d4981de 0x1bb41238d609c3f)))) (q (q (q (w 0x144c2878d430b3e 0x350e22d855d01de 0x35a40978d2b1365 0x15745f7815703b2) (w 0x309c5258d6180b6 0x20ac3b58df113ce 0x35243df88571a86 0x157422d8b65132a)) (q (w 0x28b450288e91436 0x350e68b80ef0cae 0x17f26a4ce1b15c1 0x35826b4cddd0b32) (w 0x1efc50d80ef0cae 0x35244d94d619496 0x20b46418125025e 0x1c0c23c8d610f1e))) (q (q (w 0x298c68b8c271496 0x297450d855d0cfa 0x26ca6a4c9951a86 0xad411882851a1e) (w 0x279c0f2833f181e 0x3bc32b89951a92 0x16c2ae867d14c6 0x1efc6a18a5d1436)) (q (w 0xf8c6b18432981f 0x36226a4c1e5067e 0x167c22e812916f6 0x377458c8d791906) (w 0x3bc38184e908f2 0x1e3c416876b0aba 0x23a47098791150e 0x14f26b0ca2d140a))))) (q (q (q (q (w 0x36260928d638ade 0x273c5b4c37316d1 0x292c09789b31abe 0x55c0ec81251b12) (w 0x35244f38d6117de 0x195c3fa87d5181e 0x120c5318d1701de 0x16c2ae867d11d6)) (q (w 0x1fd66a18a5d1436 0x377424885990ff1 0x292a3fcc55d08f2 0x76409287f91ac6) (w 0x15740778bef02ae 0x1e5c408882900b6 0x298c50d84830fea 0x23ac6a18a5d0cfa))) (q (q (w 0x47a3facd170cae 0x2a1c5cd47f98066 0x9845da4b9b94ea 0x18f4368848c981f) (w 0x2084413885b0f52 0x1c0c23c8c3d1632 0x1b4622d86050aba 0xf8c0aa8b9b0f21)) (q (w 0x350e2ae80ef03ca 0x298c52e86d11c25 0x256434086831436 0x195c0778d170fea) (w 0x345e2b58ad68feb 0x22226a4c4130e69 0x1e6a444cc231a26 0xde45c6479b86f6)))) (q (q (q (w 0x344e3cd8887171b 0x18926afc24d070d 0x116c3398bf7166e 0xc9e19387329ac3) (w 0x34644b14d63864a 0xf7c6dd83dd123e 0xf344ca4d19936e 0xf4c6c34d679ace)) (q (w 0xf941e9897c9b0f 0x384e13483969b13 0x147a70dc5cf19a1 0x16f470d4e218df2) (w 0x388e30886529c37 0x165a712c9c119a1 0x37fc3984e2781b2 0x27444048dff90b6))) (q (q (w 0xcfc67c4e29891a 0xadc60581589c57 0x38b6339805b1817 0x1c4a717c7f30865) (w 0x20cc4314e318d06 0x386e4e08e1a90c7 0xe82612c36f1849 0x4bc6054e3395da)) (q (w 0x386e70d872a9c6b 0x26ea71bc5750e29 0x29ba71cc1110202 0x13a428089bd0a8a) (w 0x38ee3aa87cc94df 0x2d92569cad302a9 0x16e46684b6581ea 0x1f0467c4e3d8b92)))))) (q (q (q (q (q (w 0x30044de4e3f90b2 0x390e3de8cf89c83 0x260a722cb370a15 0xca43654e4781ea) (w 0x33e2724c7350e62 0x19f46fb4e4b8676 0x270471e872a9c9b 0x3946543882e9c9f)) (q (w 0x394e274850d0a56 0x39561d187d902ad 0x124c159845f1415 0x20443b2815719f6) (w 0x158c3ea87d30f2e 0x30bc12284db00b6 0x26fc33e89c9137a 0x30c272bc6571372))) (q (q (w 0xad411a82430616 0x1d945e68cfb1786 0x1f543e98aa10f2e 0x1c1402d8e550f9a) (w 0xc2e1ac8563050a 0x8f44e48b0b12c1 0x26fc1858387185e 0x272c1ac86571372)) (q (w 0x393c4e387131cae 0x15ac5bf430b937a 0x3b407a891d1386 0x2a185c30b01ba) (w 0x1cac4dd85c10baa 0xe4448e837106de 0x2dfe4e080dd01de 0x27042e085d519a1)))) (q (q (q (w 0x1b5415a4bc38e56 0x1b8c37682850c7e 0x1d94575850d1396 0x1e544e4885b150e) (w 0x34d42d3878f0f22 0x2dfc5e1891d0f32 0x15044e189bd00b6 0xc2c4be871515fa)) (q (w 0x1c4c32b8e4f138e 0x2dfe56889d08617 0xc2e1858bc39332 0x37407a8d7f12f9) (w 0x33ee1a8844099a3 0x2ca421c4e578402 0x375c64b8b2983e2 0x2b6c30e4dd79cae))) (q (q (w 0x169c5fb8827151e 0x270445f8dd7123a 0x181472789c70cae 0x26f422d86811396) (w 0x334438986831392 0x1b3c143863e99a3 0x187402b80511862 0x2a3c536815b02aa)) (q (w 0x20ac413885b0ed6 0x79c2d38bf71042 0x116c302856301de 0x2db459446cf8e0a) (w 0x247472b89d116de 0x270c66889990d9e 0x27244de89cb15fa 0xc2c49f86830d02))))) (q (q (q (q (w 0x270445f89b9137e 0x1c4c32b8e4f138e 0x1cc420886ca8617 0x29b64e886cf8e6a) (w 0xc2e1858bf311f5 0x136c38184791c51 0x27244e5860508b6 0x393c4e386830d02)) (q (w 0x26f438985410cae 0x271438a85791386 0x2ddc5374b298616 0x270c30c830b138a) (w 0xe5a537c7150af2 0x25f44b084e51c72 0x334611882450482 0x2a3c6688adb1c81))) (q (q (w 0x15e44e18a6f104e 0x29be594893f0e2a 0x29bc4e48aeb14d9 0x29be2bf871494db) (w 0x29ba594c3571571 0xc2e727830b14da 0xc2a536cb771bb9 0x1bbc611430b9c36)) (q (w 0x2a8459383f70c3e 0x7643db87b90876 0x33460978c0b056e 0x1cc439a841f0d95) (w 0x38e625f872a9c53 0x1caa720c7290d72 0xd6455b4e598b7a 0xc2c3a589b69cb7)))) (q (q (q (w 0x1c4a185ce4f138e 0x17bc6734e4f8d02 0x11c272ec35901ea 0x1b8c3d54e5f806e) (w 0x91469e4e618de2 0x398e07687989a7b 0x18f2732c85b0c79 0x13cc28e4e678dda)) (q (w 0x35be3488d6e9cd3 0x123431e885b1011 0x1dde3bb80789cd7 0x397c31847698ed2) (w 0x39b6130838e9cbf 0x2262737c23d056d 0x1ab42384af995f2 0x39c630986370c66))) (q (q (w 0x2f8c37684eb1c3d 0x19d422d8c390476 0x228c21c4c398ace 0x376420781f11c3f) (w 0x2dfe5bf89b69ce7 0x2724142867d1395 0x124273acc4f056a 0x38aa73bc66108f2)) (q (w 0x37842494b2b9656 0x98c0418cce9bc3 0x9c01982c69cf3 0x19b412282ae9cf7) (w 0xc2c3a189ce9cfb 0x26da5bfcb7f1cff 0x116c5b24e818e86 0x3a0e3a089c696cb))))))))) (q (q (q (q (q (q (q (q (w 0x325c70f4e858ade 0x2e8270fc20103e2 0xe0a5d0c69b048a 0x29d45938cc5998a) (w 0x1a6c1228c4f0f72 0x248c07083849d0f 0x3a263bf875f0ea2 0x209a60fcc1f0715)) (q (w 0x178c57b4e8b901e 0x1d044e74e8d8bca 0x3a464e38e8f8616 0x3192749c7150af6) (w 0x1a6c3124c6588b6 0x3a4e74988fa9d2b 0x1c6274bca870a15 0x34ec2464e998d02))) (q (q (w 0x20b46414d3b8c3a 0x38c07987509d37 0xad457f83a49d3b 0x4bc23c8c829d3f) (w 0x8dc5404ea18e0a 0xdc44dd46978d2e 0x75439a4ea386de 0x14dc29e84fb0286)) (q (w 0xe8c37786409d4b 0x20d441887e3101e 0x383c3204ea78e0a 0x14bc37886ed0746) (w 0x4bc2a884791d4e 0x3a144e74ea98e0a 0x199c75489c50616 0x2dfc4cc8e93050a)))) (q (q (q (w 0x37d2742c9bd0e2a 0x16c4e1845b1572 0x26f44e485410aea 0x4bc7488aeb0e2a) (w 0xd5c74289cb1d26 0x26641ac897d0de2 0x309c7484ab996fe 0x2ae655c89c5938a)) (q (w 0x2a5a748c2ab02ad 0x7ba54bc28104fa 0x30ba3a9c75301d6 0x6f46114eab95aa) (w 0x1dac3f18ead82b2 0x104455e4eaf825e 0x10e422089d11d63 0x8c41cb897c9d67))) (q (q (w 0x1fac73ac2b71cea 0x3abc0ab8c2301ba 0x26fc3b587e30f82 0x26640978ab9117a) (w 0x154402d865716fe 0x1c4c74989c5137a 0x1af405986dc9d6b 0x1fac14087370802)) (q (w 0x1c1c61183a307ee 0x39d44cc40b3825e 0x26f402d865716fe 0x1d4a39bce930e26) (w 0x1d9439b83410666 0x56406e80b30fbe 0x22f44dc89bf02ae 0x2dfc4cc812f1572))))) (q (q (q (q (w 0x27144de855100b6 0x274473f8e8f1d26 0x3ad442c8d8b10f6 0x195c18589cf0d36) (w 0x272c389867d1392 0x7e445140b39d0a 0x9044b08cfd0872 0x308c1fb87eb056e)) (q (w 0x1e3c3ca8aa10eca 0x22fc45e89bf0166 0x2ae45bf89991382 0x19f44e48657138a) (w 0x271c74989bd00b6 0x274473f89b71d1e 0x2ce74289cb0e26 0x228c1068b6d0871))) (q (q (w 0xadc120896119fa 0x272432b89c1117e 0x3a4c4de805b0cfa 0x39fc4db8e8f138e) (w 0x3a144e5871313a2 0x3ab239bc0b30372 0x1edc3df8aa10f2e 0x38dc4e14753825e)) (q (w 0x1cdc36d849308b6 0x3ad440980b30ea6 0x16c2a88e8f138e 0x195c33e89bd1392) (w 0x272c55c89c50e26 0x3a4c5bf89991d0a 0x179468f81588167 0x2b5467341e183c2)))) (q (q (q (w 0x1524097835901ea 0x1cde10284408bcb 0x3a0c4e088bf1d65 0x321a4e2c30b139e) (w 0x27144e88ab986a2 0x2cc49f89c1117e 0x2ce18589cf1d02 0xc2e279856b0a3d)) (q (w 0xb0a4e2c279058d 0xdbc0b38411054e 0x9841c783970872 0x59e727834b19fa) (w 0x1c3a56ac6e90e49 0x370c2954a7b94f6 0x2cc39d89cc96ff 0x39d60fe84409a3f))) (q (q (w 0x29273fc4110e69 0x19a44e64e8183e2 0x8047404e838166 0x3a1612286249d03) (w 0xc2618683090c7d 0xc3605987491399 0x5d2747c13b02e5 0x10443994e93817a)) (q (w 0x1fec2324ead8d8e 0x1d1c4e347fb8e9a 0x3ec22d8c769d67 0x1c3a63bc2450ce2) (w 0x273a5a4c2af1692 0x31dc4e18d1f1c36 0x2cc4e6893f137a 0x27343808bc2927f)))))) (q (q (q (q (q (w 0x2d442864bc38166 0x1bbc37889c30c3e 0x22543eb83871c36 0x31de4468b27150e) (w 0x26e44df8c391379 0x2a1c05989cd117a 0x386c4e1888d164e 0x22f60768c77049a)) (q (w 0x29fa4dcc34b171d 0x187c4e189bd8d1e 0xe0c1c586ef01f6 0x26e44b083ed0492) (w 0x2c9c44a87d7127e 0x26e618689b7111a 0x270c4dfc5c50e55 0x23ec45e8c398abe))) (q (q (w 0x19a405989cd1372 0x273a45ec0b3139a 0x22f645e89b99a3e 0x22fc4e08abd1985) (w 0x3a0c61c870e917f 0x2f0c45e80b3139a 0x30e618689b71372 0x26dc61c8b8f11f5)) (q (w 0x38f445f4b8f861a 0x3a0c3878b8f0692 0x270445e89b91786 0xc344db80b3139a) (w 0x30fc5dd430d927e 0xeda45ec2490ec6 0xd2464b80a50276 0x181c6e048bf86a2)))) (q (q (q (w 0x26e613c82c2927f 0x2cc4e6830d1d65 0x3664275850e861b 0x1bb430e461b8c36) (w 0xe1a5c7c50f1383 0x2f0e122835f01c2 0xe8a61cc40f0871 0x134c3984c779d22)) (q (w 0x23241be8d7c9987 0x165a1bec0130016 0xdf26e0c4fd01a2 0x11c546437d802a) (w 0x386e2508869089e 0x56a71ec25f1641 0x2eca741c05b0ac6 0x1ab45444bb38396))) (q (q (w 0x1d1c52b4e919456 0x249e4938abe9d67 0x2afe5438b2717f5 0x9ac12c844f0ca5) (w 0xddc6084eb58c22 0xfc41f189e69823 0x3ec07689049d6f 0xb1405e82c69d73)) (q (w 0x3af63a589e89d77 0x2d9275fcc6d13cd 0x113a5b2c55d0ce6 0x16bc6ee4ec186ea) (w 0x5bc01381729d87 0x3b1e03681729d8b 0xb5640c82d50ebd 0x3b26078805102b5))))) (q (q (q (q (w 0x6ba765c1d10289 0x17aa042c10b010a 0x14422f5c751107e 0x18fa766c449088a) (w 0x142a31fc6050cb2 0x196430f4ecf8b4a 0x3b4e34d8ed18c0a 0x10e276acad11365)) (q (w 0x4242264ed78806 0x3a0276cc51f0a3a 0x25c2195c4370656 0x25ca76dc9e1067a) (w 0x25b276ec9e3067a 0x221a76fc9dd067a 0x23ac0828117184a 0xe4412b8de69dc3))) (q (q (w 0x3b8e48d8cdf071e 0xf1a772c267072d 0x4144974ee786da 0x45c7724ee990c2) (w 0x2c961b78b249dd7 0x3bb612b82671095 0x3b2a777c26b0595 0xf744ae40d581aa)) (q (w 0xf544bb4ecb87b2 0xed2765cecb132a 0x2b444ef4ef18532 0x3bd66e1852e9de7) (w 0xb2a41dc3751075 0x3bde1a6806504c6 0xb1616280290591 0x3be614a841f0761)))) (q (q (q (w 0xed26f2c3711bc9 0x11ca77dc0470092 0x3bf6290851f0972 0x18f277fc4690071) (w 0x213c69d885b0da6 0x3c0622d8605180a 0x11026ffcdff1041 0x2ae655c84391d62)) (q (w 0x1cc203ec07d0359 0x9241c44eb18c92 0x214c6f94f0387de 0x37ce39288a1104a) (w 0xeda782cad11341 0x1cca783c0470092 0x3bc3684f098d96 0x92460e8ed09e17))) (q (q (w 0x1b2c3984c1d8d3e 0x3c3e41988569e1b 0x116c26d8de117ed 0x16bc0778b909bc3) (w 0x10447404f1189d2 0x1a32789c4410872 0x1e92346c6bf05a6 0x21723d2c52f1066)) (q (w 0xb4411c86410f02 0xd843028705050e 0x1e063a189de850f 0x45c774485d8e82) (w 0x49474d4ee9925e 0xaec31083b5109e 0x37ca74dc6570462 0xd42384f1588b6))))))) (q (q (q (q (q (q (w 0x3a8478786209e2f 0x3c66302865d08b6 0x3c6e22c845f1501 0x2fc632e860517e1) (w 0x14fa78ec1850369 0x34020a0c4fb0282 0x2cdc6004d018cba 0x3c860778bfc9e3f)) (q (w 0x18dc18c8611054d 0x9c73d80350596 0xd247404f238012 0xb2a792c4390876) (w 0x3b42793c35100ca 0xeca794c2490d3e 0x3cae1b98bbd01aa 0x147c01a80cf08a5))) (q (q (w 0x1ac1634f2d8a3a 0x12c240406b9d76 0x2bce77d8af28903 0x14fa75dc4031e55) (w 0x186a795c6f90756 0x19fc711461b8476 0x2abe0438aae9e5f 0xec2666c2631999)) (q (w 0x143a798c40306e6 0x5044414f3388b6 0x3cd614c8f2e8283 0x14ba79bc3771105) (w 0x399e416885b1cce 0x28f279cc66108f2 0x15544878a4915ce 0x2b9e2a085630a96)))) (q (q (q (w 0x3cee302865d0c3d 0x3cf651e84f31491 0x3cfe2ba84f31485 0x212a7a0c74114d5) (w 0x3d0e51980150026 0x5ca7a2c6671d51 0xa147a24f478296 0x215642a87249e8b)) (q (w 0x1f7c297880f1b85 0x12326e1c3a31d4e 0x381a753c4db0cc2 0x14bc35f848d09b2) (w 0x215c4168f391022 0x202a26cc479109e 0x99c1c94e979d2e 0x13406e81709e73))) (q (q (w 0x14bc247850f024a 0x215c41688111052 0x197422d8621109e 0x151423c84e90c0a) (w 0x1904745850e9e93 0x13a423c854508b6 0x1ef41c14e8b8c0a 0x3d363f1878a9e97)) (q (w 0xcfc1574f4f9846 0x8a41524f518cc6 0x28cc0058f428453 0x20c0c2884a9e87) (w 0x27327a9c1b70362 0x12c24149cd8166 0x3a8e1b68ea28907 0x336a515ca2b1511))))) (q (q (q (q (w 0x4346c1496992d2 0x336e08d8dc89513 0x1e1a051c0990145 0xf4c6b347878086) (w 0x34666c38d189acf 0x3332602c65d1809 0xd946794ccd869a 0x33ce1b38cf686cb)) (q (w 0x3a82622c35b1889 0x19fc75a4cf78a8a 0x2cbe77d8b2e9b07 0x381a368c6610da1) (w 0x446124d878892 0x37260048e78984b 0x1fea703c0091ce1 0x198c5d047fb888a))) (q (q (w 0x39c632c8f0a9743 0x3c6273cc6f51e59 0x1c0c7334ea18aa2 0x163e38f858e9ccf) (w 0x380a708c7051c21 0x11247304e03807e 0x2a5e0208a969cc3 0x3782746c4cb1d19)) (q (w 0x111478d4de18cd6 0x3c2e3818f489d6b 0x3c024cfc031133d 0x330c6434f018cc2) (w 0x330e3838dc2990f 0x37f2360c4cd0d81 0x198426c4dc39d9a 0xd96071836489b3)))) (q (q (q (w 0x309220ac00f0829 0x15546f04c25801e 0x267e234899e9bc3 0x1b2a6fec66d1d0d) (w 0x1c0c26c4e878136 0x3b362de872689b3 0x3ec274854318b1 0x6240da4f198b4e)) (q (w 0x3cb63f188589e37 0x31ca4f6c67313d9 0x31ce1bc861504aa 0x56407181df152d) (w 0xa0426f8c3102ae 0x1edc40482b50926 0x116c2ae805b0f1e 0x1d9452e827d1b46))) (q (q (w 0x1f7c55089f31d3e 0x308c531833f0cf2 0x2814154805b1e8a 0x28fc2408a1b145a) (w 0x292c4d9812f0e0e 0x20cc67b8a629e93 0x25643f087130d02 0x286c1fc8f491846)) (q (w 0x28fc5258beb1222 0xe3a7a4c9b306c2 0x37941cb811719c6 0x3d5638987f5126a) (w 0x1a7c7abcc071801 0x27cc52e824113da 0x16c7a2833714c6 0x120450d8a4b12b2)))))) (q (q (q (q (q (w 0x3d664f385011366 0x3d6e5f58f551221 0x99c12b8cdf110d 0x3d662158f5b1eb2) (w 0x116c23c87031d35 0x29745318de30c0a 0x292c71886811dc2 0xa9274dc36b1436)) (q (w 0x2b841da825f083e 0x14bc22d812514ba 0x18ec23c8703091e 0x2972770c36b09d2) (w 0x3b845318aeb19ca 0x216468786570462 0xcdc6978813106a 0x3d6474d895900b6))) (q (q (w 0x24d432b814d1436 0x3a6e52585490fea 0x3b8612d826d110d 0x24d44bb8d0f19be) (w 0x3d6638987f51d36 0x7a41fb8a971d3d 0x9b46058d1303be 0x3cc62889350462)) (q (w 0x37d406e80e301de 0x19e44f98a5d08b6 0x16c7a28a63067e 0x28b45028c0f12b2) (w 0x120450d854909d2 0x292c4d9812f0e0e 0x14047ac8f49139a 0x3a6c3894c0f8e16)))) (q (q (q (w 0x303e6138c0f12ee 0xadc140875303dd 0x16c74f8c0b06c2 0x1c1c09780a7139e) (w 0xfdc5b6840912b2 0x10ec55c89b3065a 0x24d41028dd90882 0x292c32b87f51436)) (q (w 0x309c38985410462 0x303c4f387151eaa 0x28b44748a2f0bda 0x3bac443475391d6) (w 0x38ba55cccdf164a 0x3d145254c0f8f76 0x29745758c2714c6 0x26cc3a9899516ca))) (q (q (w 0x286c3a58a5514d6 0x1ac427084c48ea7 0x2040c4800b0b96 0x28bc20b83c71a26) (w 0x2a74dc37311d6 0xf1c689818908d6 0x29541b98e9b145e 0x884443446b8e96)) (q (w 0x343c66f83b104da 0x11ac52e8b65132a 0x1d2c52a446b86e6 0x80c74dc9e7145f) (w 0x15c42fd4f498402 0x181453d8d2c9eab 0x90c11a8a9494f7 0xc6c05e8c989eb3))))) (q (q (q (q (w 0x326602284410876 0x22027adc2db05f9 0x1c92440c10504b6 0x2ace38d8c711566) (w 0x3c52616ca871859 0x15ec38c4c718d52 0x1db60bb876c9e2b 0x7ac7aec05502b1)) (q (w 0x36c61b78db09ebf 0x3c0a7b0c25f0729 0x2d1444a4f6386b6 0x3d96013806e968b) (w 0x379a7b3c46d114d 0x3da61cb838f06de 0x10d4209818f0359 0x10ec0f888149ed7))) (q (q (w 0x32c40db4f6d8e66 0x3c4c7b684351ed6 0xe3445d89a5136a 0x3da46d8802f06da) (w 0x268221ac19119be 0x3745bb89a59ac2 0x32c634f87411366 0x32c44d58a790bf9)) (q (w 0x10ec18d83530186 0x379c71e89ad0882 0x24f408b888112be 0x8c421a83911dc6) (w 0x29e60c88cdf1ed2 0x29e41028cb11355 0x45c440895f0462 0x26b4771893d1ed2)))) (q (q (q (w 0x10d41c88de71c7a 0xf2221ac19119be 0x10241e243c9880a 0x29e639d89b29103) (w 0x174c4d587411365 0x36c401b88a70b8e 0x2b9408d8f690722 0x10d60c88435134e)) (q (w 0x1432658c0f31b79 0x186c1c34db181ea 0x328230dc0f51abe 0x2e026f3c1b30102) (w 0xe2a5c0c189128a 0x3b8e07687990f9e 0x3da62de85cf1a41 0x13727b5c36d0721))) (q (q (w 0x38e439444dd80b2 0x3dbe2b984809edb 0x33e23c0c78114a9 0x2504339869b1812) (w 0x23f44eb89e713c2 0x19b433c8a149813 0x12ec57d8c1a9ee3 0xb741bc800908e6)) (q (w 0x3dce2e8801495f7 0x2e0457d8f758a3a 0x5257dc00f0012 0x2e0457d8f7508ce) (w 0x109a57dc00f0012 0x3cb45e64f75915a 0xc6c7ba4f2d86b2 0x3dde35880149eeb)))))))) (q (q (q (q (q (q (q (w 0x1cbc7bcc6b30029 0x3c0048b810ba6 0x245c080149ef7 0x21c00a4f7d801e) (w 0x245c08c751eff 0x2e047bf4f81801e 0x12027bfc00f0012 0x1bec10b865509e6)) (q (w 0x3d227c2cb891f07 0x26c0628e8110ba 0x1a1c00a8f85096a 0xbf43168221044e) (w 0x1c4c7c0806f0602 0xb7400780091702 0x1be7bf8f7b06f2 0x254a7a4c3591845))) (q (q (w 0x1e027c0cf710cd6 0x22b47bd8ebf0e96 0x1be007806f05ba 0x2e323c0c33f12a1) (w 0x2e247ba406f80de 0x3c63a8415069a 0x29220acf7f05ba 0x74c598831b1d26)) (q (w 0x3e0c34387109d27 0x3dcc6374f838af2 0x3ddc1108f831712 0x1054749830105fa) (w 0xf141e58f7f03a6 0x43c2bc8afb0dea 0x3c0048b8100de 0xc0a037c37905ba)))) (q (q (q (w 0x1ba20ac25d1eee 0x3cb45d0406f9c6e 0x278c4bf89e11336 0x2e863a48a6695f7) (w 0x1cec5354e9393ce 0x299a7b9ca691e5b 0x13127c1ca5b0d36 0x1d244f34f858ba2)) (q (w 0x3e2639d89949f0f 0x3c63a834d16f1 0x31ce1498c7296f3 0x27927c5c3e51335) (w 0x22045344f8d8e86 0x1bc39d874313ca 0x29aa7c7c2dd06f2 0x1d244f38f919102))) (q (q (w 0x3dec7c78a671f27 0x1be16e837900de 0xc042e688ad13bd 0x1d1c3a48f790e5a) (w 0x245c083791f26 0x3dee7bf82dd001e 0x2bfe5e28aff194d 0x26325e2c0f5121d)) (q (w 0x175400a4ca78e96 0x1cb400780091702 0x3e4e5b289d69f1f 0x172c5174f9591fa) (w 0xc0445689e7002a 0xb7400780091702 0x1b327c7cf8f1efe 0x131400a4f97863a))))) (q (q (q (q (w 0x105403784751f1e 0xb7400780091702 0xc6c5c644759efe 0x22b423a80c306aa) (w 0xc0c12a800f0602 0x30ba23acf7f05ba 0xfdc57f4f8f959e 0x29ac47f83c51366)) (q (w 0xfdc5c64aff94c6 0xa7c59c89b29f33 0x180c370822f04f2 0x2c9c69e861f14c6) (w 0x9143db87b91542 0x8bc30a8afe8c07 0x3e6430182af04f2 0x19b416e8379048a))) (q (q (w 0x4343a989108c07 0x180c4ca8d0f18a2 0x279c1968a5d147e 0x1d4e25f81b28c07) (w 0x180c4ac8b8316f1 0x1a3c1bc88ad05f6 0x11d47bd8f7914ce 0xb747bf841500de)) (q (w 0x180e004800f1702 0x1f4c5478c011435 0x265452e89b3185e 0x15ec2fd4b8392b2) (w 0x440db81211d36 0x11d47bc8a6700de 0x3dec00780091702 0x3dfc30182fd04b6)))) (q (q (q (w 0x2f3c4884e9b85ba 0x195450d848116ca 0x3e6626080149ef7 0x245c086031d36) (w 0x295274dc2dd001e 0x31bc0ff8b891d7a 0x26545c180f51222 0x10540378a3f0d1e)) (q (w 0xbf412d823118ea 0x11d47bc8f7f0c06 0xf1400780091702 0xf2c74d81a3033e) (w 0x3dea0d1c37905ba 0xde40d188ff042e 0x105452e806f147e 0x89c1108c7512b2))) (q (q (w 0x180c17e825b132a 0x11d47bc82dd1efe 0x2bfc00780091702 0x29741bc89e7067e) (w 0x8c463a8959082a 0x180c17e825b132a 0x11d47bc82dd1efe 0x3e4400780091702)) (q (w 0xb741bc84751ef2 0x68e00780091702 0x25fa10bc74313d1 0x3dfc18088ad0e86) (w 0x68c12d82dd001e 0x6dc2e5885c88eb 0x21643eb8c2f01ba 0x13142e58ebe8c07)))))) (q (q (q (q (q (w 0x30c3018e9508aa 0xc6c3a183551336 0x95439083c51662 0x3dfc18088ad0cda) (w 0xb740d18231001e 0x11d67be847506f2 0x276c4eb845b1811 0x19542408bcf0e86)) (q (w 0x95439083791f2e 0x89c20a8301065a 0x11d416e88ff0462 0x3dfc0d18301115a) (w 0x3c0048b8105ba 0x3e544ed422780de 0x13fc63344758e86 0x33bc42e44c58022))) (q (q (w 0x25fa262c1fb098a 0x6dc5398475194e 0x2e247cc84c50242 0x4410b83c50836) (w 0xb7411382fb06f2 0x96c00780091702 0x4867bf806f0346 0x552113c74114ad)) (q (w 0x10145c644758f9e 0x1102202c00f1d02 0x101400782dd115a 0x13165b289a0880b) (w 0x68c301c7431281 0x482539c40518e6 0x275a090c221080a 0x39f43dc8b271802)))) (q (q (q (w 0x2794090822f04f2 0x276c30a83790e76 0x29cc0d1869b00de 0x3dfc20a840513c2) (w 0x3c0048b8105ba 0x2bfe39d89e480df 0x1bc19682fd0242 0x3dfc20a81a313c2)) (q (w 0x3c0048b8105ba 0x68c3a18a73080a 0x9143a189e080df 0x3dfc20a8a7300de) (w 0x3c0048b8105ba 0x68a037c4050346 0xc641aa41218e86 0xe72539c2fd045e))) (q (q (w 0x2bea1cec3a50dca 0x68c5c683f70e86 0x2e0416e8f7f082a 0x3dd21d2c00f0012) (w 0x35441e2831b1e1a 0xde41d2825b05fa 0xaa400782dd1efe 0x105663a8602874b)) (q (w 0x180e0d183a50c05 0x2de418181810ea5 0x1054598860304aa 0xb747bf83a5171a) (w 0xe967be81a3001e 0x22b417e82210655 0xcae16e8f7f001e 0xcac20382010881))))) (q (q (q (q (w 0xe9445688810d92 0xe9600782dd06f2 0x1b2410b84030655 0xb741d288ff0346) (w 0x28e407a890a85bb 0x7160e281548657 0x25fa1d2c37916a9 0x1bc20283a50242)) (q (w 0xd641c1406f85ba 0x395c2038f248243 0x134c3988a3285bb 0x10162e08014874b) (w 0x101e12c82550d71 0x34f2202c5d50809 0xba220ac245172e 0x3ad2269c337047a))) (q (q (w 0x2d1c60246038432 0xaca364c60508f2 0x33243874753848a 0x35fa519c55b08b6) (w 0xc123fccd0f0ff2 0x14fa57dc263005a 0xb7c1e24b47827e 0x2de611e838a96ab)) (q (w 0x31525c0c1370769 0x76421d4b8383ce 0x30260868396971b 0xe5a62ac3530881) (w 0x11e42954c758222 0x6960d283029993 0xe00187af049d 0x3a9a127c12f1c8d)))) (q (q (q (w 0x1a0457447af88f2 0x395e1b58c1499df 0x24ca73ec45b17c5 0xf941f18a6715de) (w 0x3afe1b983b49d37 0x174c2de85cf124d 0x17442df8d968ba7 0x3dd651f8f25926a)) (q (w 0x25b27bdc7cf070d 0x38127beca450d5e 0xada702c51f006a 0x31fa7a5c6e51e96) (w 0x24c407a855d07c6 0x15bc5254f7f9476 0x31627c8ca6714aa 0x28d449580f507c6))) (q (q (w 0x1b942ba856f0b9a 0x3e562a085990dc6 0x3e5e1f08b0912e9 0x3e662e485b91455) (w 0x19b46964f9b8e56 0x19b430f4f9d8d3e 0x3e763708f9c9f3f 0x29127d0cacf070d)) (q (w 0x3e8e5088a3516ca 0x284c3ea8829186d 0x3d45b283871436 0x3e9612286e30dca) (w 0x2a4c1c34fa794ba 0x1b94122866d0d36 0x102c5834fa98dc2 0x110421c820103e2))))))) (q (q (q (q (q (q (w 0x313c076832d1252 0x1b943eb87c1070e 0x1e5c0ab4fab848a 0x3ebe19d8f4a9f5b) (w 0x2cf27d8c23d07aa 0x147428f80dd08aa 0x1e6259ec6e10dca 0x1a044a34f7b9ef6)) (q (w 0x1a0433e89529f67 0x39f422d8c3a9f6b 0x15747c088c51877 0x25344a3895912a6) (w 0x36c27c0c6e30dc2 0x3e847dbc6e30aba 0x284a7d0c6e501ea 0x30ea7dcc5590aba))) (q (q (w 0x2b2c0354c3b8aba 0x1872565c6111b06 0x2d3c7064fbb951e 0x28aa706c51d0a3e) (w 0x147a7dec5bd0b9e 0x39f27dfc51d006a 0x19fc5654fc1959e 0x3f1601584729f87)) (q (w 0x339a5e3cd83178d 0x3d0a7e0c55d1f82 0x24dc7e3cf6d0b82 0xf5c4e64fc98e56) (w 0x170420c891f1f97 0x3db439589d90e6a 0x249a7e6c70b13d2 0x1cac7b68b710b72)))) (q (q (q (w 0x315e62b8a6a9f9f 0x3adc49a83e5123d 0x28fc2358a1a9d6f 0x279a235c3e512b2) (w 0x1c2c4e68d19079a 0x279c1f789629a33 0x1c1c5254fd196c2 0x1c1c4954fd39366)) (q (w 0xcc0db4fd59236 0x130604382fd0982 0x269c7ebc0f51f51 0x187a7ecc93d135a) (w 0x63a7edc2450d36 0x3f760d681b70b26 0x25e47efc3ef14d5 0x3f8e7e3872a9fc3))) (q (q (w 0x5a7f2c3e31f91 0x1c1c4ee4fe78e96 0x3f541f18fe99336 0x3fb63a5892c9fd7) (w 0x3fbe48d87051261 0x3fc64cd870513c5 0x3fce7e983e51fd1 0xe0a7c5cf8b1365)) (q (w 0x9143368a939526 0x1ca4585868f14be 0x3d0a7fac6e10dca 0xe940524ff78b72) (w 0x105e1d28416814b 0x2d725b7c3a516dd 0xe9455e4b5d874a 0x7de1d281f6957b))))) (q (q (q (q (w 0x2cba5dcc3a51771 0xe941d74b2f874a 0x2d9e1d28b66875f 0x2e225b6c3a516d9) (w 0xe946504b89874a 0x32261d28c889943 0x325a598c3a51661 0xe944ea4c97874a)) (q (w 0x561d2801493ab 0x3372456c3a51159 0xe944514cdd874a 0x4e1d280129147) (w 0x3512005c3a50015 0xe946c24d45874a 0x2ea61d28ba89b0b 0x3a0267ec3a519f9))) (q (q (w 0xe947394e81874a 0x387e1d28e1e9ce7 0x375a0b3c3a502cd 0xe941be4dd7874a) (w 0x22fe1d288be86fb 0x68a5d9c3a51765 0xe946f341a3874a 0x3c4e1d28f129bcf)) (q (w 0x3de27bbc3a51eed 0xe946454f79874a 0x32661d28c989917 0xb72037c3a500dd) (w 0xe9420242dd874a 0x89e1138a6a874b 0x5a202c013002d 0x32a449c4ff986f6)))) (q (q (q (w 0x1c0c5314ca99922 0x290c38389aa9ff7 0x3ffe2b585751ffb 0x6724d4c7031351) (w 0x1c0c4b940218042 0x3fec525419d92da 0x26bc3838a4692e7 0x26a638289a8a003)) (q (w 0x400e522870314b1 0x2944802c7031485 0x2554381894ea00f 0x23240058d7c92ab) (w 0x1c1c52250098026 0x1c1c508500b935a 0x54434500d9342 0x285c2a88a46a01f))) (q (q (w 0x285c3818a10a023 0x24ac3818930a027 0x405e56d861ea02b 0x2a443708a1b142a) (w 0x285412283832033 0x1b64698501b8dca 0x9141c18f4b0fa6 0x16c698c6e10dca)) (q (w 0x277438189e2a03b 0x26a64d49000a03f 0x26b2800c5cf13b1 0x34ca810ca590e0a) (w 0x316454790238b32 0x339c2a482450fa6 0x283c50a8a1b01ea 0x409637186e10dca)))))) (q (q (q (q (q (w 0xcac51c8b7718b1 0x1b8c372824514ba 0xcfc7a55027829a 0x409402d8551204e) (w 0x40a65768432a04f 0x1abc58bcb1718b1 0x28ec531901101ea 0x2c5a808c6e30dca)) (q (w 0x292c07a855d1efa 0x6748088703146a 0x2c5e30c86e30dca 0x404651f8b0b12d5) (w 0x3222815cb0912dd 0x12c39a87311d0e 0x404c5b29002a05b 0x39f62ae8e7ca05f))) (q (q (w 0x40c64d387051475 0x40ce53187051365 0x9143e98a8f202d 0x269c51f8a391cb6) (w 0x2ddc52e50358dc2 0x3d42ae8b6518b2 0x1b8c372901b206a 0x35766ae877aa06b)) (q (w 0x28ec81bc7031469 0x8f419b8f4a9477 0x34ce3368d32a073 0x26aa81dc741147d) (w 0x1cac7e9503d8e0a 0x41063818a4ca07f 0x8a406a8647175d 0x1e7c66b83c70762)))) (q (q (q (w 0x258c1b9841911fe 0xf941f78d1913b6 0x410453240d58e42 0xec432587328f3f) (w 0xf344e683730832 0x335e2e0894a975f 0x1d62821cb0b12f1 0x41167b6872b0b82)) (q (w 0xe1407690479252 0x2952824c6e519ce 0x223e71b888f15de 0x412e52b85cd126d) (w 0x1d2c50985cd1249 0x24a2826c72b07c6 0x1012827ca370b9a 0x1bc5b885c10016))) (q (q (w 0x672202cca9113e 0x6765758b0b1bd6 0x32a65278c0514a1 0x3e542e687031efd) (w 0x6742028e4f1952 0x36c47d08827151e 0x1a3c2cc904d209e 0x1b8c3948f6d0e56)) (q (w 0x273444787150a82 0xf841f1870b079a 0x3fca0cec74b07ca 0x3e442938973175e) (w 0x1c2c1f2819d14d6 0x1d2c21587150e26 0x10168128fa2833b 0x3ecc5098e370ade))))) (q (q (q (q (w 0x1c4c32b871515d6 0x284a447c19d0e96 0x1d2c4479013184e 0x16c1228f4a911f) (w 0x37ae4a88781149e 0x3d2e4a690271469 0x39f44a990271489 0x41243ea88291e96)) (q (w 0x2bac6f58e370ade 0x195c38a86e30d02 0x223c0ce874b0e26 0x15bc8204f4b8e42) (w 0x401a7bfca5714ca 0x40aa7cac56b1c6e 0x316402d85992072 0x1b9451b895101ea))) (q (q (w 0x16c81c50258dc6 0x40942b78b1712aa 0x6742a087130cae 0x3d2c7ca8721111e) (w 0x293a58bc7150e96 0x2552812ca371cfa 0x40942b78a3b205e 0x2c5c82487d51052)) (q (w 0x1c84447819d0dc6 0x1c543a58f4b1f2a 0x28ec73e9002962f 0x1f5441490250ade) (w 0x3e5458b8e312092 0x1b8c390888f1e96 0x223e0ce874b0e2a 0x256251dc7431435)))) (q (q (q (w 0x38dc3a18f91204e 0x1a045758a3b1bd6 0x195c3a5819d111e 0x67638587150e26) (w 0x6743a18ffb1f21 0x1c2c38a874b111e 0x223e5678e7c833b 0xebc4b3809f082d)) (q (w 0x286c1ec83ef139a 0x3364060820f15de 0x40342078dd90872 0x1c54385814d0ad6) (w 0xebe50e819d13ae 0x3d47d49019070d 0x285412283af141e 0x2bac32b86e51f66))) (q (q (w 0x3aec7e54b178e26 0x37ae4f0900b125e 0xcb448f8c391fa9 0x1f041c382b701da) (w 0x91430f88590fae 0x3d2e37086e500b6 0x16f47a18deb1296 0x3db43958aef0d1e)) (q (w 0x3f4a6f5c14d0e52 0x3ea64f38f9595a2 0x3563898ad101a9 0x273406a8b1d1fe5) (w 0x5347a08fa907b2 0x1c542b58deb0a02 0x1a0457585ed162e 0x1c2c3898657033a)))))))))) (q (q (q (q (q (w 0x297c5b28a409f53 0x36d454b4fcb92b6 0xacc4d380f10682 0x3eac1c38bc3056e) (w 0x21643eb876b0f82 0x27c451c82450c3e 0x1b8437289db143e 0x1704204837c9f57)) (q (w 0x764497843b1bb2 0x20ac3b58e830f32 0x3d45b28db113c2 0xdfc371805b1f56) (w 0x67438a85410cae 0x17b458b8fa91f96 0x3db4389868115d6 0x1cac2cc87290d1e))) (q (q (w 0x3ed461d894c8f33 0x1a0432b86e30dc2 0x1c4c394868f0f32 0x1e667d485ed162e) (w 0x28e451f869b1f55 0x10245c68e829877 0xf6441589cd0ed6 0x3e947d38c3713c2)) (q (w 0x1b8c02d8c3b01ea 0x3f2c3cc8f810bda 0x195c3858b171f52 0x17b40ce87150a82) (w 0x1e663898aeb0d02 0x195c7d987412035 0x2c5e3cc871315d6 0x16c1228faf12f1)))) (q (q (q (w 0x2e364ad8a5f1fea 0x37664f08ad12015 0x253c4a087071b55 0x195c5c68dd9203a) (w 0x36ae3a08958971b 0x195c7a08dd9203a 0x1e6458b856b171a 0x1c540ce868115d6)) (q (w 0xe6481a4b8d8e26 0x31e423f88050f4e 0x3ed473e894c8f4f 0x1f5440888290f4e) (w 0x195c38586e32092 0x2c5c3cc863b0a82 0x15fc293868115d6 0x1c4c2f6814d171a))) (q (q (w 0x3e9a3d3c7210e2a 0x30ec07a8c590b4a 0x2e343d38f8100b6 0x1a045758799162e) (w 0x1c4c32b86e30dca 0x17b40ce87150a82 0x275c3678a1c8f33 0x201634387128f4f)) (q (w 0x1e9e3cc819d0f4d 0xf5c4e68ebb1351 0x15ac577901f202a 0x67438a870b029a) (w 0x25e411e8fa0962f 0x3fc25c6c95b1482 0x1b3c5c64c3b9f9a 0x1cac2cc8e311616))))) (q (q (q (q (w 0x39f263cc805171b 0x290475dcc05166e 0x1b3c7d0ca6514be 0x1a3c37187a7171a) (w 0x1e6461d8b170e52 0x38c47d047a7833a 0x351258bc6e312b6 0x24dc4da8b8d9c3e)) (q (w 0x29947f083f10e0a 0x30ee47789e914d6 0xec439983230451 0x34641b9841911fe) (w 0x342c21c48ff9fe2 0x40cc1ec89cd0812 0x67461d88ff0e16 0x67461d88ff15a2))) (q (q (w 0x342e3a089e691ff 0x14007834b1079 0x10243cd82dd0872 0xfc41f789cd1fde) (w 0x342c568903307b2 0x1e9c61d88ff0e16 0x314a3d3c799033a 0x17c602d8c7f0be2)) (q (w 0x290407a86e512b6 0xaa456d8b1691ff 0x293457e8a1d11fe 0x1c542a08a650e06) (w 0x17c247fc7a70f32 0x2bf44ed89d701ea 0x15043728941203e 0x1e9c3cc819d0e2a)))) (q (w 0x285c3828f048be3 0x17c447f8799162f 0x2e0e3728b829877 0x16c5c18aef2029) (w 0x1c542a0856b12aa 0x31e461d87a70f32 0x17c62f887991876 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1338767792904755849467804898082820),(5,14631403653),(9,14631403667),(10,14631403683),(11,1008895386771816544),(16,703177750153868048357413519365),(18,130868728892618215167950853),(46,9740061028098951421956),(47,9740205143287027277828),(48,9740205152083120300036),(53,8560050449808729768068),(54,92368641532036),(55,102815948365981),(61,212522434562944746281378621978594027842483066687766532),(62,5903665253400882323589),(66,66498483964537087903080581),(74,14942214005766452543494),(81,102816283893919),(82,95668115996806),(89,16711630906),(102,130869245464505973024653331),(106,5172630998385295115477368468643893),(144,1387141674270367780),(154,10256632915856673923090),(160,74961333807872046344994936),(161,819742003801809042),(162,963857191877664914),(163,963870386017198226),(164,963870386419859607),(165,963870386419851410),(176,53198971810228306418278551),(179,631424682789077917966160699526),(182,35893456202735479654127435789053788292),(191,1825580282690812405835944039596036),(197,8154447271713762754692),(206,1121461732519616537),(209,842268249014116476),(210,71333006696414731956347029),(226,84628054283725385901482004),(240,2393564520198096608101986939879432),(247,1947304459941199242945950717706246),(251,1013405584475758726),(264,1008911880453062808),(267,17047224445),(271,124825206662251983023669283),(275,17047716064),(276,1035923583283822759),(277,124258908168355),(287,126033652970105136648265733),(295,292180146544152111757304176665),(297,27038940065495941533316295137257773418283620417540),(323,257522661737771761182796259363),(325,10846928735012546469922),(326,10847144907794660253730),(327,10847144912193109418018),(337,1076460377775333538),(338,1035923583082487970),(339,1035927981531652258),(350,53501203269633363779174548),(354,1044931881915957381),(362,65798611401359282513404559324264660998),(366,869297543762387078),(388,108203214755541699262816303),(389,1121517267924459668),(390,837725059920863261),(395,102266461061291),(403,140200484659367),(405,8412670144302153113621),(407,27038940035551093305113510616247447296829231792132),(412,89464347776934416151093256),(433,14499438109751106387972),(434,15237393441090730926099),(446,981896881436541108),(448,1318510144822341965204441815818260),(461,6368978691052274403652117551333399),(462,1396149973036613654),(466,139103053308061),(471,616561847268866739475986161689),(484,869297544165146778),(512,193137991266184144307630505990),(514,310373079780961006251475103596338974367769),(515,1067465273215590563),(522,32644797613770723155132457),(523,6899906537417474179206),(532,1144019321196298385),(538,869294795788623926),(545,89070240825411),(550,887298196832829572),(551,109412279795844),(552,950348591616016516),(553,1022406185653944452),(562,11953868503918762827780),(565,2810182486034965635276498906816114477859512345),(567,125358554316997),(568,116561924366468),(569,125358017388676),(570,11400484171913575448596),(573,7261909810680061145035885890830374),(574,179227241021511),(575,179227241136199),(576,1753287),(577,1884359),(589,14942340130748496445506),(590,923326993851793540),(592,986377388634980484),(593,126456052408487),(608,61963942288379895728021637),(610,55009851417604175476105241),(615,14027423888),(616,89070240825351),(617,742796666966704734627153920041),(620,3980823228896160373821376453056495651047653380),(622,812120101421584147896101838865),(625,15034097868),(626,12148121763),(639,981902380739747986),(642,59157542089216054855065195877165727765),(711,1022641234502095135462077472788),(729,2150173130585465956269840052797468),(745,139103053717532),(749,1135030266232471708),(751,9298154428528259072029),(752,9408884439714182324393),(754,26297272793356932942602248),(755,2096542207670886640602117310564065585510080379310240219140),(756,1576312652513886238),(757,1927051767548320303795608844550148),(759,93393098625440303915671572),(760,76473745325844167506960409),(769,17614319690372887953074601550686601222),(775,2150187987981889525463080228667396),(779,126459139874978),(781,3791545929739032714090646036776848729871425542),(788,1049464621353025701),(794,8707903660212067082409),(799,13208400242012121243686),(818,13872496543862593617993),(838,1039906509222196338817910661165),(843,1393944954803470532306562123364968728857985028),(864,18444864046566870888793636277804122116),(866,1648378493627318318),(868,2393591759715254546336093397655590),(869,16040902830),(870,17047609518),(871,17114644673),(872,31133566489239492302675988),(889,15643388478538002350130),(900,14647255291908456103990),(923,123708011577501),(934,14351864145614343290884),(935,14352044320389790793794),(936,14499438098204019703812),(937,89464348029142592689324040),(938,15237560108916392214578),(939,954829647429402649),(940,119860996178004),(941,15089733908562725355524),(942,12949965645805820968966),(943,14610172612439680614406),(944,299612925305010673274476331028),(945,765084727195193116863389728804),(946,3481897),(947,3514653),(948,1582216129874555527191914881269764),(949,3547417),(950,124827309915346555676090418),(953,3252489),(954,3318025),(955,14315015690164528848900),(956,3219725),(958,124824616366432827151122451),(959,14462598659850004201478),(960,1008898681950707761),(961,14794640053176776130566),(962,128451984121095870547787811),(963,3763523139640452431888),(964,128452869835063674763231274),(965,15938536383717355175986),(969,3449113),(971,3514649),(972,9187518945648731136025),(973,104466155282579),(974,3416349),(975,139653413519479),(976,3547421),(977,51675685662887813990250139063127580692),(978,2474746155116704740840080767598614),(979,9187014530393421815833),(980,3481929),(981,421969742677092898114105378711087295365124),(982,3252517),(983,99135717674576324699168836),(985,3252519),(989,3449129),(990,2531625),(992,3547433),(994,3416365),(996,3481901),(997,3547437),(999,2531609),(1000,2629913),(1003,3547445),(1004,2547993),(1006,3449143),(1009,3547447),(1010,3383611),(1011,3416379),(1013,23576378033474275484352518),(1014,89070240825423),(1018,76171514163677233965932569),(1019,12580972226334580670496),(1020,7822243745500931227794),(1021,207996898847158477818741964804),(1022,3252549),(1025,3252551),(1026,136904634564776),(1030,3449161),(1031,3481959),(1032,3514697),(1034,1076457628526428294),(1035,14499618272979467206722),(1036,14610298737421724516418),(1037,89464347790447414392070149),(1038,3481969),(1039,8276064954694311554513083642109972),(1041,84628386424220445135052825),(1042,3449173),(1044,3514709),(1046,3383639),(1049,3514711),(1051,89070240825416),(1053,104465886945443),(1054,774708206148550700),(1057,756693807639068712),(1058,554626153516774707917492453380),(1060,3514721),(1061,139648849559684),(1062,13872496543861586862121),(1064,139650191532151),(1065,3449189),(1066,13171538285659498971196),(1069,3383655),(1070,15033958525),(1071,3449191),(1072,1026909785281298532),(1073,2941271),(1075,729668911339962396),(1076,963859390498111574),(1079,869299743993495686),(1083,954852191243370580),(1084,810737003167514676),(1086,968378385771675795),(1087,864780198695960640),(1088,1148524020402372778),(1089,1116981777828708472),(1090,729666712316706840),(1091,1134996176338190460),(1092,28412966877252667945926681),(1095,93393246190384046278090777),(1099,12101501001654193168409),(1100,11437512784544503603222),(1102,3416445),(1103,8412471988114417819676),(1105,869292046472691846),(1107,990909029164671124),(1110,58337570675921678262050950),(1118,309517654655852345188011122733),(1119,58337423101966889293914246),(1122,1026913082406707240),(1124,14631403655),(1128,15237870857287794835478),(1130,62870636635070970534658181),(1151,76776124719491984294060057),(1169,14647012061241271173124),(1171,119860458913820),(1183,2048768509300306193827614299308036),(1186,986391134744920196),(1189,119860459012136),(1202,123155503849561),(1204,119860459044908),(1209,1135033564296872055),(1217,35665599345142918407176212),(1219,119860459110452),(1231,9298118388183951843461),(1234,30242127654437238270323612432076144660),(1236,126458199982199),(1244,792726454156722215),(1245,837758600931737658),(1246,139103322153069),(1247,16980386005),(1248,13134568226422340083780),(1250,1044928033289469991),(1254,12483231802),(1258,58337570702943275355152518),(1260,119860459208768),(1270,89464237222574612355031048),(1271,797232803100295327),(1273,631424684191242153794681094312),(1275,8560320698774942154884),(1277,9187519006129589092484),(1279,9150575971235953311840),(1281,89464347821972611783745544),(1283,102762089264516543759417349),(1285,1582191373794258791633498526580740),(1296,1148534466164719670),(1301,136354073247864),(1303,138553498501185),(1305,299617156803705807899793629220),(1309,16912023617),(1334,12544925428662680100884),(1335,1121519466880598168),(1336,1013416031782568093),(1337,37554585544326720830197337870600110220),(1338,3416373),(1339,3088693),(1340,138550679904310),(1341,2454463748535957987331105765040169),(1342,3449141),(1343,139104060448981),(1344,2150158270771006118228631549427716),(1345,864796144299327633),(1346,17047724257),(1347,3416405),(1348,815240603533221912),(1349,1387141674270367764),(1350,120410953269398),(1351,3481957),(1352,2924853),(1353,267426484283635808378470940708),(1354,14647012050793696116740),(1355,1582191373794258791636246970105860),(1356,25942680003081725013854013281011702741382419578886),(1357,30409701083512092399134794173305266196),(1358,126459139874981),(1359,1026915284316102803),(1360,3383607),(1361,215421214094099937019488895001),(1362,2941285),(1363,124259512238227),(1364,3088695),(1365,16711852185),(1366,2924865),(1367,71334187360099641616343197),(1368,1387177408666705940),(1369,309517654212945821691847933972),(1370,309521886043754398990899519508),(1371,11363649245956354228265),(1372,1135006623242363004),(1373,1391678813230661720),(1374,1013416030708703366),(1375,1032473428561955796014757871636),(1376,11363649245956354228269),(1377,11363757354887399489581),(1378,11363464594523139973161),(1379,8707655931444088512657),(1380,193140408490553001469529890820),(1381,70126220964827780487512210),(1382,990910679572750483),(1383,2793781),(1384,17114341559),(1385,12581075792630986752020),(1386,14020088505352483135548),(1387,118761685950662),(1388,11363577191111498047513),(1389,2072685),(1390,1071983720276500646),(1391,124259109585043),(1392,104465887043734),(1393,94906395879884483602112562),(1394,14295670931),(1395,74960706550984906830979145),(1396,136904768659609),(1397,16711999717),(1398,2089023),(1399,16980287645),(1400,125908175700131),(1401,7896030720147173081234),(1402,138554371711148),(1403,2150158270771006118235229424582662),(1404,2393542229418190921537392270819348),(1405,8707655931444423991429),(1406,16711868629),(1407,136352327770176),(1408,10957897434779428896790),(1409,136904701681880),(1410,8412440461270913384512),(1411,954858789118541908),(1412,139103590645933),(1413,16980418733),(1414,2629941),(1415,7121258459103539544200),(1416,2531629),(1417,12147957907),(1418,114852565098906732856778781),(1419,1148544361769656392),(1420,12544177830023884120084),(1421,990912329042010260),(1422,17114341563),(1423,125357278396474),(1424,12148048035),(1425,1148524020402372762),(1426,12148088995),(1427,3416421),(1428,12147122197),(1429,210471871973069588414983340057),(1430,100616656674966),(1431,824256599149428880),(1432,105015240040582),(1433,869295345141858454),(1434,869295345141883030),(1435,2924885),(1436,11437512784544503603238),(1437,11400556267445663858724),(1438,4462664967283386840522650309533732),(1439,140203706032311),(1440,9187491964736656031880),(1441,1387138925356941332),(1442,1697886199932551188),(1443,968389381894627481),(1444,299617156656059768576068075556),(1445,88521357598816),(1446,8560329682331811217544),(1447,16980222149),(1448,16979435613),(1449,1445688469291827220),(1450,7010605019008161120418),(1451,9335097462319832473764),(1452,815249400700100756),(1453,1062977070912282820),(1454,6899884012822066233478),(1455,12580949703387970306068),(1456,1135001668459929653),(1457,9297843596031196307480),(1458,3726625148993387438105),(1459,57430728741759516167766150),(1460,106115422937238),(1461,1044931881915932808),(1462,1148524020670529670),(1463,1148524018590154886),(1464,16980385949),(1465,138549739921448),(1466,1148520721599053974),(1467,2072669),(1468,11363464594522804396052),(1469,255045572327589054522597621764),(1470,106115624198313),(1471,59489889687644719326842747075712040998),(1472,824256599484997779),(1473,294659049047943362273006002184),(1474,6494033129601171218568),(1475,12886458432),(1476,1148522920890466438),(1477,9297996750854388424749),(1478,869295345007566982),(1479,7221379650771543236786418746949652),(1480,2535603290470436162648534027829268),(1481,725165861937872960),(1482,9150611980239077974053),(1483,1607818055877279780),(1484,257522057164172482776318492708),(1485,126033652970117782307250201),(1486,99135754527523827993837585),(1487,103367511432038939215175702),(1488,138555109113921),(1489,1387144423317872676),(1490,10469974044),(1491,7969952822025031721093),(1492,69822587350213885338714246),(1493,139103321686044),(1494,8560320698775009304709),(1495,631419848487756479108661878837),(1496,1139531116543770772),(1497,797232802361991302),(1498,12550840484),(1499,869299193029795985),(1500,2072787),(1501,11363757328498919055396),(1502,106115422937242),(1503,11363577188362316185625),(1504,299617156656059775173943246884),(1505,11363649242107258019859),(1506,9150269673679700271125),(1507,8523427183136846692498),(1508,76773910826511002340950161),(1509,1144031956787470359),(1510,11437445230550093021225),(1511,968374537145335961),(1512,99135496273106796059893768),(1513,1387141124380270633),(1514,7708197100478522779962659396091940),(1515,119859250946199),(1516,12483649703),(1517,11437512782895236112425),(1518,8707786537483153735837),(1519,9334975845334053494932),(1520,1693419987257696329),(1521,102761941677051505598177305),(1522,8117490725474308169876),(1523,8707903660214080315556),(1524,139653412757623),(1525,16711950489),(1526,84628054328766330044620820),(1527,84627943648301887787311124),(1528,108203214751036999385817126),(1529,16711868569),(1530,968378385771675801),(1531,102762421346446116274118676),(1532,102762421305910970848714772),(1533,7221379649562506678158901750562836),(1534,102762421346442267177754644),(1535,102762421346442267177951261),(1536,13134568224771998818340),(1537,7969961829224420925593),(1538,13134568225872584286281),(1539,2924841),(1540,99516809453721),(1541,2109588490735310581555671108599816),(1542,2048741263435771121737145893683208),(1543,10957658747848140128288),(1544,118209782268051),(1545,1031423832416952468),(1546,125906229543081),(1547,12952526881),(1548,1040435979809603753),(1549,8707786535833684967581),(1550,31133566367624708634288148),(1551,217895582757038166813528195080),(1552,17281748995341499385611522403012345864),(1553,11437373172956055093273),(1554,7896030721796641939608),(1555,16711950551),(1556,118211594469399),(1557,841892317396766186440894095380),(1558,1032535083446714748774889324564),(1559,11363649243207575085076),(1560,1582191373794443236556237485244420),(1561,11363757329598632009764),(1562,12544339963460102823956),(1563,102763306790157805840179220),(1564,140200686051504),(1566,267426484283635823224025587732),(1567,309517654655852345188011106340),(1568,7969952814327443783828),(1569,139102919499930),(1570,1387141124380139545),(1571,11437512780696078565398),(1572,12544213862120780636180),(1573,217895582757101217208311382024),(1574,463926290647719977),(1575,10920927384338698674184),(1576,102816485245076),(1577,240186059508878591315727818760),(1578,7121226933356324978832),(1579,1144052856702607413),(1580,227807566732857313112256561172),(1581,1785067465428562224547626051878920),(1582,106115624181929),(1583,139652339515511),(1584,139653413257335),(1585,2810185),(1586,160630559199384287956843076351652633583686),(1587,127007687327907),(1588,84628054247692739853574152),(1589,84628054391824420939399176),(1590,123158188236864),(1591,8117346601489669456017),(1592,20771662145633012960815346511126167597),(1593,1040434329870999715),(1594,99516809420933),(1595,421996660355358394052522362193109764456468),(1597,17114292407),(1598,837765198806908986),(1599,35968937730808280984756244),(1600,1040435979809530006),(1601,103367511405016791560798230),(1602,62870636635070971071570060),(1603,140200685731974),(1604,1148522920622030982),(1605,869292046204256390),(1606,1035927977974489190),(1607,11363464595622852927529),(1608,1026913077574344741),(1609,309517654655852345188011122724),(1610,93701159931524692765458473),(1611,869299743725060230),(1612,106113610735753),(1613,12544200349672563974164),(1614,11400556238304780271652),(1615,257507548283359593711190442004),(1616,77076142222855768844140678),(1617,1148524020402356384),(1618,117659958976631),(1619,123157382438964),(1620,881482829618542760213879627849),(1621,1008889887535603797),(1622,130854770163776),(1623,123153423212629),(1624,1032473428561955796012945842181),(1625,140203706032315),(1626,837755300986986549),(1627,1148524020133838998),(1628,869295344537747591),(1629,8412471985915394564120),(1630,106115691372688),(1631,972895730301067417),(1632,106115154411564),(1633,2109625641027444592700024500305942),(1634,881506399244266231986502672420),(1635,8449410519962276364451),(1636,846786653983331405525146026057),(1637,89464348038150891455676424),(1638,779215655408902277),(1639,56221544649715656311455884),(1640,2152168930922727665052031237764877864583503880),(1641,1148524020133920928),(1642,131403183644834),(1643,9335047908976143605800),(1644,17114259615),(1645,815240603533221972),(1646,972895730703450244),(1647,12147990675),(1648,8264956585625412206688),(1649,9297974263098257735804),(1650,13134536690777708666916),(1651,11363577188362316300313),(1652,2695465),(1653,102762052371028396944367636),(1654,12581165904211053658148),(1655,1121523315103834265),(1656,742796666782169733297973993489),(1657,124825391170226766032961571),(1658,89464347758918368374235141),(1659,103366957998189880329822233),(1660,10920801280799883427865),(1661,106114214789265),(1662,1148524019462701190),(1663,7221379648655332684584615657373716),(1664,108203214751036998446268454),(1665,13208332683067693391913),(1666,1148544360092328098),(1667,107598235323386772274618404),(1668,16040902833),(1669,138551350796352),(1670,144294679113628446740587288344055836196870),(1671,12282405028),(1672,7822153659764220010642),(1673,76169337240737896247361660),(1674,1035932928931324066),(1675,136903627808966),(1676,76171513979063740681134133),(1677,69519986951421555606069398),(1678,2810137),(1679,12483272762),(1680,119860459126838),(1681,1008892082800304153),(1682,2089071),(1683,963857191877664917),(1684,7896030720147173081237),(1685,49187115371871671874265419533793828872),(1686,107598382910851810972770345),(1687,8782736499143282399422232867840008),(1688,35969380511199100804603912),(1689,107603732989050743517683748),(1690,30528955996465789566951449),(1691,15938455309578213556260),(1692,12581147888163075162148),(1693,2190757759251544668352068463411268),(1694,13134568225872584024105),(1695,11400556238304780255240),(1696,1261056275853246471),(1697,210471872083772570854572105750),(1698,869295345007591558),(1699,224496517633718386492145986908729745885438107503951876),(1700,17114341535),(1701,14227767359),(1702,1878033483763654697),(1703,17047609535),(1704,105564995911839),(1705,12544222869320035377172),(1706,1603340298196131876),(1707,7822230220408129495172),(1708,136352395354232),(1709,136352394838070),(1710,9924807708507631837218),(1711,11363649242107861958661),(1712,2190750330402161762012256058769428),(1713,17114194087),(1714,76169005136289776645873788),(1715,1135007715773882427),(1716,841867236465978068260494712852),(1717,7221379648655221950065982755250196),(1718,7971868418978875625020946746196004),(1719,14610312254268725903426),(1720,99517413359749),(1721,1860053724232704050),(1722,84628312650750550461325332),(1723,31060032041904160473561125012703293039438213578768),(1724,12544182333624451440660),(1725,65305221574669726230795419363173744660),(1726,801729803912790148),(1727,12282405012),(1728,8264956587270854148140),(1729,8523427179288354660498),(1730,71334666952927559860641949),(1731,262469585527588075253608267780),(1732,837768495126552637),(1733,13134568226422339739683),(1734,105564659392553),(1735,819754096349077556),(1736,11363577188362718978073),(1737,106113610686605),(1738,84628054184644544429195281),(1739,138553096503420),(1740,31058125321384038766863754439154514044222273798148),(1741,1148524020133937302),(1742,1148524020133961894),(1743,11437512782895235981337),(1744,10920940892388331905032),(1745,89464348029139843910148101),(1746,980472087565787576298069237766),(1747,89464347821974261319671843),(1748,124259512541362),(1749,138549740183592),(1750,9408708764687051710504),(1751,564532698138107373520033136656),(1752,102762089264516544363667481),(1753,8264956585624875040796),(1754,84628386437721347741392904),(1755,12544200351321898524740),(1756,11437445230550361497641),(1757,864790092890742843),(1758,1032473428561955796012945801221),(1759,125906229543085),(1760,120960977117331),(1761,3791270979592536053018604915250385118984011782),(1762,13134568228071808999492),(1763,84628054148616846921859080),(1764,56221544649715656646959237),(1765,13134563722822712401961),(1766,12544182333623511449619),(1767,14056833363716612964420),(1768,124259512262803),(1769,119686534117683002794442758),(1770,1042400220956592903248971210820),(1771,869295344739131526),(1772,9408866415962642743360),(1773,106114483224721),(1774,12544200349122673451028),(1775,1116992225403764856),(1776,30528956027997586175721480),(1777,100617461989524),(1778,99516809453715),(1779,5172559200885515615945678212251782),(1780,6678496062888065990684),(1781,23112537216564635072586954591263542575719472603161),(1782,125906229297196),(1783,532377692804023234221657227410),(1784,84627943648315082530856985),(1785,20771662155537440301522509057554415676),(1786,217903139613466025860607934472),(1787,136904768757975),(1788,70126220951332925597876386),(1789,107599010100150317097525289),(1790,37782658375505168960921608),(1791,103070334493106666562404422),(1792,12147916947),(1793,1764762774112797123438590556241924),(1794,544758907139085350567243309190),(1795,9335097462318892875939),(1796,100617462005910),(1797,1013430327178862752),(1798,9335079442972849905874),(1799,2941239),(1800,272378244514438206082985115689),(1801,125906229469332),(1802,819743653069250706),(1803,532377692804023234221120348306),(1804,76171514127648437215862809),(1805,986377388634964054),(1806,128108406833255),(1808,990910679572963476),(1809,1044962122512515238),(1810,119860459159610),(1811,990912328639078547),(1812,17114644663),(1813,10920801290145732263961),(1814,2048741269480400219812491260272662),(1815,15495557789980689825824),(1816,16711983273),(1817,11438129808479778914326),(1818,17281749012667219031494766579553607688),(1819,16711950549),(1820,16980484301),(1821,11400637341584805478450),(1822,15369412771),(1823,13171304057792448725017),(1824,16980410540),(1825,11400416626716331769881),(1826,13171389648178554486852),(1827,292179541232683067103909191702),(1828,2089190),(1829,10920801279150615986201),(1830,1121523316178034903),(1831,16711999657),(1832,2810197),(1833,292182262422707962826025648148),(1834,2393542227302386202213211216969736),(1835,125906363785385),(1836,16980336853),(1837,11363649245956488470569),(1838,29319661241962540315353113),(1839,71335183677961896250146981),(1840,6287752498754880331020211216056324),(1841,84628386370166254490329113),(1842,124825944802264998271008838),(1843,1022571721747150195846537592854),(1844,990910679707459780),(1845,19608344260406572436250161416688418884),(1846,99517749108905),(1847,89464347812967062064930824),(1848,31133566489239492302708761),(1849,9408708772936878891142),(1850,106114684526745),(1851,99135717634043377827258376),(1852,68614657803417266240544902),(1853,1044928033423794309),(1854,102762421292397422382063641),(1855,17114341551),(1856,869290396399935622),(1857,84628386370159656816549908),(1858,107598382910851808959569961),(1859,16040902801),(1860,3434420939639543337634424304236807586849013764),(1861,2393581855892634958362446972370964),(1862,2150175607069896720337866078683142),(1863,7969817686545936883848),(1864,9335169524312118607992),(1865,138555109671036),(1866,13134644787616005259300),(1867,12138371980050819596356),(1868,136904701575337),(1869,9150544393255627759669),(1870,118780098020886115820675078),(1871,2393581843499448031193139580682248),(1872,255046176679849920945535090713),(1873,99517815881786),(1874,9408812373322172383384),(1875,99135717674576323759620164),(1876,31435871731112846156939289),(1877,2048741264040418498981349084528648),(1878,140203236270255),(1879,1072082673599152034199323746312),(1880,140203370799303),(1881,17047486585),(1882,2150185509078721673959301611405318),(1883,1135012669683114037),(1884,954846687443263509),(1885,267426182052122370021991555097),(1886,17047224417),(1887,102816619479190),(1888,896316943174353028),(1889,102763306745121806009704468),(1890,972865490711134341),(1891,65288193085858804929790084),(1892,84628054328772927114387461),(1893,1135006073687089211),(1894,139104060399829),(1895,102763306790159455309414468),(1896,1603340847884836900),(1897,1603350193733672996),(1898,1148556456397602870),(1899,106115422937264),(1900,544758907139085341769740632196),(1901,1026926279700283441),(1902,1035933478955040817),(1903,963875884916981809),(1904,9297974259800998035580),(1905,240182432731419742480669843481),(1906,99517144924293),(1907,104466155479194),(1908,8412530538214551486492),(1909,99517144998021),(1910,1144013822497169554),(1911,8560320671284265549957),(1912,1040432131183288470),(1913,1148541062563496000),(1914,59489889687644719326815724927050891286),(1915,1044930232648343685),(1916,1148518522240229545),(1917,12282380423),(1918,8412688192243149996164),(1919,64382863798220936614838405),(1920,292186494068963530994658910278),(1921,93091900251237576618647572),(1922,140200685142070),(1923,12752183431),(1924,140203169136814),(1925,534836342184368728903346888740),(1926,17114644654),(1927,2924887),(1928,2535603290470288584192343247396889),(1929,1148524019664003206),(1930,136904768757913),(1931,116561924366485),(1932,29319661241962540181110813),(1933,8117553783565471350924),(1934,8117409651884117090444),(1935,12581165902560712269860),(1936,102762421346442267177754649),(1937,70126146966182303028650117),(1938,1135028616427438108),(1939,8560158537849054044293),(1940,1603338098971156525),(1941,968382783818195111),(1942,17047715961),(1943,1040457421292904614),(1944,106115422937254),(1945,102762421305909871135760404),(1946,1040457421293019305),(1947,9150409317708909805688),(1948,815249400431542405),(1949,13134568225872584187940),(1950,1117008714118381652),(1951,9187455946938645217366),(1952,17047715937),(1953,17047437516),(1954,3800421132487614603289),(1955,534854781217969167059611959432),(1956,11437373172956055117849),(1957,2843636320441098565845707082354535670781124633),(1958,11474424317879643684914),(1959,2474746155116667824822939088732185),(1960,10920936398134553395236),(1961,628940037776913479627451900052),(1962,1013430876867133593),(1963,10957852424074271727652),(1964,119988322805682997972582406),(1965,6899875013320668119180),(1966,84628054184646193696653329),(1967,84628386437713650757320721),(1968,1031423832416870548),(1969,93091900251240875354857492),(1970,92369178501257),(1971,8449599694786998206597),(1972,1139532216055283766),(1973,12550840468),(1974,2072781),(1975,136903761911961),(1976,15301681193),(1977,17047716088),(1978,1135028610454421532),(1979,1067479020399337635),(1980,1139541012483776675),(1981,1967574486820059665611604044750868),(1982,9335119972063175688236),(1983,9372067512210068267104),(1984,623990696393725849826863939609),(1985,1135043460841013357),(1986,71334482607099957166186636),(1987,138551351017593),(1988,138550545686580),(1989,9298023804337721360437),(1990,136352327770232),(1991,12581134352072405491732),(1992,9298136362446528184406),(1993,58032165966646245971009561),(1994,9408974502358665887863),(1995,626472621728818169759845031989),(1996,1139547060267884664),(1997,139104865755256),(1998,1603346895064113193),(1999,13134568224772870971428),(2001,68916667879307814205988889),(2006,15827702745755375796232),(2007,294661163635078490151694139400),(2008,35969380322044067627474952),(2009,1121524415822626856),(2011,102763085406710922584956953),(2012,123151275696153),(2013,15680218908594258329668),(2014,1139547059999383672),(2015,990910679573217413),(2016,250089580634908450249656123417),(2017,8523427179288354554002),(2018,125358017388681),(2019,139654957080733),(2020,17047724060),(2021,76775202215682049028038681),(2022,76473745433965740721414197),(2023,16980385820),(2024,1135012670756855861),(2025,1135024766056366199),(2027,37783322642956999748558873),(2028,4624914331221561319386302367834137),(2029,107599010100150317097590825),(2030,56220954281838906400981132),(2031,1144052847911280685),(2032,1144052855360430133),(2033,17047724189),(2034,1144053397935595573),(2035,1008895386771816513),(2036,963875885588340800),(2037,64684615718847867389452341),(2038,123155771826204),(2040,1035933479626268736),(2042,76776124377218410130874409),(2043,1144053408674324684),(2044,8264983616569360810080),(2046,1008923976489951328),(2047,9187455946936699248736),(2048,9335047916675745185856),(2049,1035953272983052388),(2050,1008923972261961824),(2051,1035951073959796832),(2052,119860459094178),(2053,1026938374999433316),(2054,117659958960200),(2055,8043744298617606799446),(2056,1031440871222575148),(2057,126458199466056),(2058,1035945572509343772),(2059,13135221248368308928548),(2063,1035945574925262912),(2064,1035953270835568740),(2065,107603732466633186743132196),(2068,11807064660817247338528),(2070,140203169210551),(2072,1035944474742546516),(2073,1135033562149388407),(2074,37887298201353731922968348495985319961),(2075,963886876476629076),(2077,138552692973652),(2078,1008906380075917408),(2079,990909577980510327),(2080,139652338999399),(2081,139654957146156),(2082,139102449279060),(2083,139102448680988),(2084,93096623117656289456857113),(2085,1144053408404865052),(2087,9335047913369357680668)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478455,get4 s2478455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e640ce8b1713ad 0x223c824495591fe 0x407c4f08afd13b6 0x1e9c3cc819d0dc6) (w 0x2c5e4aa85f11c62 0x1634222823b0bd5 0x187c06581c10a52 0x5540cc85f30c3a)) (q (w 0x1e5c3b38849151e 0xf402887d50fa6 0x3b40f38b83070a 0x2bbc3478599202a) (w 0x1b8437287290e56 0x5342bf900309b6 0x4082065c5ed0a82 0x20a456890311cfa))) (q (q (w 0x32c57e90490faa 0x17c47188955162e 0x195c38a86e311fe 0x32e3d387990e26) (w 0x70607a85a518fd 0x1e64065874112e5 0x29ac0e08a408a53 0x279c0e089da8bd7)) (q (w 0x40cc0e090308be3 0x2bf42f585f115a2 0x67438a85410a52 0x32e06587a70f32) (w 0x295c50e8e371f95 0x38dc6f583ae8383 0x1a040ce86570e16 0x3c121d7c71315d6)))) (q (q (q (w 0x3e8c7a589d90e0e 0x15fc5b885b91296 0x3db4395868f075e 0x376432b87150e52) (w 0x2bac06586810382 0xebe0a68713033a 0x14a67ff8e371de5 0x1c8432b84051f65)) (q (w 0x2bac0e08529075e 0x1c540ce80cb0d02 0xcb421c44058e26 0x16c81a8c4f081e) (w 0x101473e894d13b6 0x1f543e988290eca 0x37641d785292092 0x195c38a86e30e42))) (q (q (w 0x1a0457581c1033a 0x34c21d7c0cb0e26 0x284c52a805b01aa 0x3ffc71b8951149e) (w 0x195c38a814d0a02 0x1c4c3408aeb0382 0x3f5c4f040d58196 0x3f4a202c9e713b6)) (q (w 0x2d9451f45299fb2 0x2b4429445eb94ba 0x3e047d18707080a 0x7040ce83af01aa) (w 0x32c389868115d6 0x284c5b28a3681ab 0x309c57e8951149e 0x1c4c3408aeb01aa))))) (q (q (q (q (w 0x2b444d440d58196 0x3dfc0ce901f0383 0xebe38a80cb01aa 0x1c14202cad11355) (w 0xebc61389df14a2 0x67406580d51efe 0x1c1c4d340cb8e2a 0x1d0c52a40d5946a)) (q (w 0xebe74380a4833b 0x14a6023804b0a75 0x32c29dc74914d1 0x1d2c4f245f193d2) (w 0x1e9e3a58a528f33 0x1d1c424c0cb13ca 0x25563a489de91ff 0x3cda47fc84911fe))) (q (q (w 0x5441b4b1786ea 0x30ee09281589707 0x28aa63cc675128d 0x24cc698c5d50b82) (w 0x37ae1f18f971bb3 0x3d470fcb7718fd 0x32c6f589bf147a 0x3a1e2ae8a189bd7)) (q (w 0x27944df8a3d1bd6 0x3e7a6f5c8ff0196 0xe0c34787d3151e 0x1b843728e9b14fe) (w 0x16643708d329d37 0x1b8c3ea88291b62 0x3d41c387d3151e 0x1b9452d8e9b147a)))) (q (q (q (w 0x23fc1bf8deb172a 0x3bce065895713ca 0xe04782cb711265 0x32c19f8c4f02a2) (w 0x1b941c387d30eca 0x3d4779873507ee 0x296c5ca8e9b147a 0x23fc2f8837f1bd6)) (q (w 0x54606589e512ae 0x299a6f5c29f15e5 0x27940a88e9b8e86 0x3bce3a481518196) (w 0x26fc79bc73b13cd 0xf5c5b8891e9e97 0x13546c686dc9eff 0x1c9c2fe868f0d5e))) (q (q (w 0x1f4c2cc81d9103a 0x3dfc6738c7f1896 0x275c02d8b6513c2 0x1af420c89b70cee) (w 0x266c37287310e6a 0x3d2c4ed80f50e02 0x2dd61b98b749897 0x17c47798c4b1e6d)) (q (w 0x544386815111fe 0x1c363a489408be3 0x1caa0a8c1510be2 0x312e06585f19f7a) (w 0x32c779c74114cd 0x1d045294f4b94a6 0x32c6258f4a9eff 0x1b8433690169897)))))) (q (q (q (q (q (w 0x3a427a5c7d3151e 0x3e0639587290b7a 0x3e5e0658c4b1479 0x25d42e083ed1265) (w 0x1cac3948b0b1d22 0x3bcc7d2ce1f1f43 0x3e9e2ac80f50196 0x36c453385991a65)) (q (w 0x1f4c4148a8f186e 0x296c5ca83870faa 0x1b8c37086e51f4e 0x156407a80cb06fe) (w 0x34ce0658a531f2e 0x1cac7b685bd1e85 0x3e9e3708fda9f2f 0x173c7d4c6ad0e4d))) (q (q (w 0x5443a384049f57 0x11327dacd330e02 0x119c4648013002a 0x3acc6994fcb88da) (w 0x2c00a80169a67 0x3ed46994fd58026 0x16bc1f88c589a67 0x3d40658fa49f6b)) (q (w 0x1c1420789b09faf 0x3f5a7ecca610e6a 0x299c4df8a3d1d0e 0x38147344e878196) (w 0x171427985690df6 0x3f5e1f690429c0b 0x3fd44bc823d1f5d 0x287433d805b1fae)))) (q (q (q (w 0x3a1c5358b71126e 0x2c009900e9f5f 0x3f6e5688ca49faf 0x6327d4c5c91f51) (w 0x13e46d4859701b2 0x26bc3088d210b72 0x1cd420784130812 0x1bf45b88fa91fb6)) (q (w 0x1c0476a8fdb8e02 0x2cf2743ce871f5e 0x2cf62e284f30ad2 0x20a454790231b61) (w 0x157c1c387d50fa6 0x293459e8a4101ea 0x297c37f82450ce2 0x1b843728a6914d6))) (q (q (w 0x34cc74380cb0dc6 0x2b444d84faf82a2 0x3fce0658fef8e0e 0x26fc51e8b651431) (w 0x3a1c0658a6714b6 0x26b426289a69feb 0x1c044df8735081e 0x3ebc7fa87011daa)) (q (w 0x3a1e69981511d0e 0x32c5348ed58e76 0x1b8c3728fb49f5f 0x382c2e1837c9f6b) (w 0x10242088abd0bf6 0x15a42948735081e 0x3fcc5248f3d0a53 0x382e065837f147a))))) (q (q (q (q (w 0x138451584f90b2d 0x3edc50c4ff38bfa 0xef40bb8ff30b32 0x1f343ea87e51052) (w 0x1c1c1ec8ab11492 0x2db44d889cd157a 0xfdc20784090822 0x3d436f86e50e6a)) (q (w 0x3a1c06588e71c16 0x3b540a88d331f5e 0x256c6d681509a67 0x5460658d3312ae) (w 0x1bea699c3771d81 0x17043954dad89f6 0x3a1e6eb89369c17 0x3b060658eb314d1))) (q (q (w 0x4a76ac0cb0f4d 0x2927d7c5d10b7e 0x174c7ba4ff5852a 0x34cc7974ffb8a02) (w 0xdcc1dc500f8532 0x129c24650158832 0x40662e78fd4a02f 0x1bea80dca910c45)) (q (w 0x19fc3088bad201e 0x3fbe7f78a48a03b 0xb1469950218196 0x408e37b82990ca6) (w 0x312a7b4cf690e55 0x312c38084050e8e 0x2982625c8ff1d82 0x291a812ca490e06)))) (q (q (q (w 0x409681286fd0dfe 0x27344ba834b1945 0x6da813c3d907de 0x37240408de71aae) (w 0x24cc4ba8e811a62 0x322c4e683d707aa 0x1cd4209840916da 0x53475688e706fe)) (q (w 0x5447608c4b1092 0x3a046514dc98196 0x8c404182fd05b6 0x1e6c1a583871106) (w 0x25d43eb840918e6 0xfbc499882b139a 0x299c7da8c3707b2 0x54437186e51b92))) (q (q (w 0x3d4529855911ce 0x32c7608c4b147a 0x1cac53348499092 0x212463f85990b4a) (w 0x28f407a8a530ab2 0x2b1a424c0cb1896 0x6241318a2b0d66 0x1e6c1e3834d1106)) (q (w 0x10641b981a3082e 0xf344998975139a 0x299c47383e307c2 0x3b5456889e48347) (w 0x212453087051362 0x247a424cec10196 0x3482563c9b707ae 0x28fa625c5c10baa))))))) (q (q (q (q (q (q (w 0x273a651c9db07ca 0x1d1c4244dc9879a 0x21243808ec1080a 0x13847a1484991fe) (w 0x6240c2884b11aa 0x80c1a680810366 0x25e44e88c73082e 0xf841e689372096)) (q (w 0x17b447789e907c6 0x68e0d189e491ff 0x2b1c1f183cd1239 0x23fc39a841916e2) (w 0x68a47fc84902a2 0x279a0d1c9e507ca 0xf944db491d9b92 0x24761bf891d1b76))) (q (q (w 0x23fe47f8c5718f6 0x3c12563c85114d1 0x31ce06589e507c6 0x266c1f18b711235) (w 0x23fc4248c730e02 0x27941f28a669b77 0x23fc6dd8f8b0e02 0x2fa453448ff8196)) (q (w 0xf3463d89ca9b77 0x5440d186fd13c6 0x68e06588ff1b76 0x40cc63986fd1919) (w 0x23fc0d18ff107ca 0x185473c41a39092 0x17142b484f30df6 0x3d42af8e1e91ff)))) (q (q (q (w 0x23fc1dc49cb9482 0x21244e58e050dee 0x23bc0a882990346 0x32c53486ff149a) (w 0x13cc80e8e0c8773 0x21240a885c50ad2 0x32c53486ff149a 0x18446a7865091ff)) (q (w 0x287473e8a5f0cfe 0x290467387d51052 0x1b8c37283b911fe 0xee60a882990346) (w 0x387a4e5c9bf1091 0x272c51e80f50a92 0x31ce06581a31492 0x162416a81790b69))) (q (q (w 0x20a41dd83bd1af2 0x1f343ea8c7f0fca 0x339c4e680a70aba 0x322450c883901ea) (w 0x1c2451e83f70832 0x31cc29389bf0e6a 0x28a450088e511ce 0x32c37186df0dca)) (q (w 0xe6431d81a30bda 0xb5642483b90e42 0x1bfc1dcc74913b9 0x16d63a489da8b13) (w 0x9ac6c1900f1b59 0xa6433f86110c6e 0x1d244eb8e7d13c2 0x1f544148be308aa))))) (q (q (q (q (w 0x16242da855f19ce 0x1b8c37282d51396 0x279216ac1510346 0xb5406587099d36) (w 0x272e24086549073 0xb5479b87491071 0x157c3ab42d59072 0x21244df87088eaf)) (q (w 0x26fc53c48398196 0xb5442488390e02 0xe7427c8c289073 0x3a6c7d48aed1456) (w 0x1c1c52487310c9a 0x1f3455088490196 0x193613c86e519ce 0x32c3718e7d1431))) (q (q (w 0x165c06c8da897c7 0x3ea45158acb09f2 0x3edc2cc874314ce 0x19fc308864d1432) (w 0x1f544148be314b6 0x28f43838ce71492 0x54437289e51362 0x2b1c0a681a31092)) (q (w 0x68e41c80cb05aa 0xb5438087491335 0x38a46dd41a38346 0x298438289b105ab) (w 0xb52326c0cb0346 0x1bf438089af0196 0x14a20d1c1a30c9a 0x29a41bf902109e6)))) (q (q (q (w 0xb560d188490196 0x1f344e6876d1fe5 0xfdc2048b6d0b72 0x3e8439a8a2b19ce) (w 0x28f436f86e51f52 0x178455e8fef05aa 0x544534867f0c22 0x32c47388490346)) (q (w 0x27345718ff28a53 0x1cd41fb840916da 0x1f944148fb70b32 0x409c67387cd0faa) (w 0x178455e852914ce 0x1b7c372867f0c22 0x5447f78a1911ce 0x28f44248a690346))) (q (q (w 0x24ca294c0cb05aa 0x10244e68b7107ae 0x24ca2f0ca690e6a 0x299c8138fb5040a) (w 0x20ac3eb8ce70bc2 0x15742948a5b1cfa 0xb5451e80f51432 0x29a40a886e30dca)) (q (w 0x3f640d188490196 0x32e0d180cb14d2 0xb5614c8c111f85 0x14a647783d71d0d) (w 0x287437186e51f81 0x293429482d514be 0x3cc44e8814d0dfe 0x32c4288be90532)))))) (q (q (q (q (q (w 0x2fa216ac1510346 0x2904065885111fe 0xb560658f2d05aa 0x26645b883d71235) (w 0x14a656887350812 0x246c204834b14e1 0xfbc1f8899912be 0x2b4429489b307b2)) (q (w 0x269c7e089ac8a53 0x1b8c37289bf1fb6 0xb542948ad11342 0x21240d180cb0e02) (w 0xb545688a7902a2 0x32e06587010346 0x2e620a8cb6311f9 0x286c122845b0ce6))) (q (q (w 0x1b843728a3f14ba 0x3db42e090088347 0x23ec03783730e56 0xf841e688f111ea) (w 0x32c48942d587c6 0x14a622d8b98879b 0x14a22f0cfe513d1 0x297c5208a1d048a)) (q (w 0x195c37086e512b6 0x15cc3cf8aeb1556 0x17843898715079a 0x17863a18a6a8a53) (w 0x341a294c9e90a52 0x29a2326c6e10ce6 0x393c3cf45298a52 0x1db634084828dbf)))) (q (q (q (w 0x15cc09f853d0e32 0xf3636f83cd1073 0x5c459880330585 0x5aa36fc0671d8a) (w 0xed48118e7b1662 0x21260338299076e 0xf3629483cd14d1 0x24da294c74b14ad)) (q (w 0x1f5c72d83e316e2 0x2cf4520864d10b2 0x297c50e85e1048a 0x26d46fb86570cfa) (w 0x31844f4852912b6 0x155428545e198be 0x178247dc6e308b6 0x32c48985731d32))) (q (q (w 0xf345348c6118be 0x17863a58908879b 0x32c47fc7431221 0x68e0d1895894e3) (w 0x29255ec1fb02e9 0xec41d982a10276 0x5d2563cefb1912 0x32c2f04acb80c6)) (q (w 0x1b843728b988bc3 0x91459ec45b15c7 0x25445278a371426 0x17845558baf0e96) (w 0x1c4c33e8657079a 0x42c0318abc96c7 0x10641b98d13158e 0x346475b8fd107ca))))) (q (q (q (q (w 0x2aac59e89da80c7 0x91406588fd1f9a 0x277c4f089d71a16 0x195c33e8b631282) (w 0x1d144884abd8e26 0x17865f985e0958f 0x243259ecbf311f9 0x401a5b1c9070e06)) (q (w 0x17845ccd01f0e96 0x32c55e8b99167a 0x187c4de89048bc3 0x2a3c48086730c9a) (w 0x1b9416a83830fa6 0x242c65d80cb0dc2 0x2fac06588f315d6 0x68a538ca71137b))) (q (q (w 0x18c5758aab0e86 0x17844de8a710af6 0x2fac47e4063879a 0x18e2f080cb00c6) (w 0x32c0318beb16c5 0x2c3421940638bc2 0x178461380628347 0x3bec6448b6680c7)) (q (w 0x142c5a8861c8bc3 0x1f543e98829151e 0x2e624dec6e30dc2 0x393c5b18beb1c9e) (w 0x2c4424a718196 0x1ca42e08f790026 0x23d4478872b1eda 0x2b8c1c282491d72)))) (q (q (q (w 0x155448882d5137a 0x309c22d89090e8a 0x241438986571202 0x32c37288fd1216) (w 0x20e45388afd1c62 0x2862031c06314e2 0x3e6c52942d58cf2 0x273241cc74b0e8b)) (q (w 0x20e474d49bd98f6 0x18e03189e514e3 0x4fc2b8902d0a79 0xd345c28882957b) (w 0x1b1c4e54b0d999a 0x187459b8510967b 0x220a5b1c6e30dc2 0x5ac5c2c10b01fe))) (q (q (w 0x2ddc2854b9983f6 0x2f8e42b8829175f 0x32ec485864d08b6 0x32c47986e315d6) (w 0x24244828901158e 0x1c542a0856f0ad6 0x1c14383890d120e 0x2b1e06588fd11f2)) (q (w 0x30a649e8707129d 0x3f4a62fc64b0e61 0x1c1c7eb4c618e86 0x3db43958c4b0b82) (w 0x3b3480c4c739fd6 0x1a3c53fca7f0e4e 0x1f4c06a8a8f0c3e 0x31cc571838308b6)))))))) (q (q (q (q (q (q (q (w 0x2c0c80582450e96 0x26a47f486e10dca 0x19f47114c7f8cf2 0x403463f8c60991b) (w 0x3f4a630cc291fd2 0x116c3a18ae318e6 0x27cc8058f71048a 0x3dbc2bc900d01aa)) (q (w 0x3fa44d48c2918c2 0x335c48a49f3958e 0x2b1c5f989f295c7 0xdf24f9c3cd00c6) (w 0x544304ac79eda 0x27ca630c00b0026 0x1c1c48349f39c9e 0x1a40524c7391f2))) (q (q (w 0x31fe0b78175027a 0x243266bc0131109 0x2fcc689c8f90e0a 0x18c06589f31352) (w 0x27ce3588a2a9353 0x220a5abc26516ad 0x383268cc26b04b2 0x1e626a7c4f31f7a)) (q (w 0x3e647aa4dbb9352 0x239c39886c703ee 0x36ec52987091b93 0x1c1453087071492) (w 0x32c48780631362 0x2da2031c9a9079a 0xac77e43cd827e 0x20a45bb88fa9353)))) (q (q (q (w 0x116c122862110ae 0x297c50e8a4112b6 0x195c2bd8a570dc2 0x2bac38987151c9e) (w 0x23ee06589131556 0x23ec38a857b044d 0x2442113c0cb1226 0x2b4463948fb8e82)) (q (w 0x2eba639c0cb044e 0x2ebe37187150a82 0x309c2a08ecf1211 0x2bf448286e30e2a) (w 0x215c4148baf1222 0x32ec480864d08b6 0x2414389868111e6 0x32c4858c7315fa))) (q (q (w 0x166481f4baf95d6 0x193442b88290a16 0x30a406a845b048a 0x1504568900b201a) (w 0x1b8c39087151c9e 0x2ebc1138aab15d6 0x3f4c3a08ffc8c9b 0x2ebc1138f1515a2)) (q (w 0x3e541134c738c9a 0x16947fe464d8c9a 0x3e9c42b88290a16 0x403406a8c2908b6) (w 0x15ec3268ad12016 0x195c34087150a82 0x2aac57586e318e6 0x2ebc5f98227175e))))) (q (q (q (q (w 0x244c5f9879e81ab 0x3546898ad1044f 0x704113464d8196 0x35432685730196) (w 0x29206ac0630e2a 0x18e20e0c20703ea 0xb22113c46d04e2 0x1102326c299117e)) (q (w 0x3740b5879f817a 0x30a606a8a68975f 0xbaa639c06315a2 0x28f203bc6a500ee) (w 0x3e92352c0d51f02 0x37245298a190aaa 0x30a44d887071492 0x1a9406a80cb121e))) (q (q (w 0x24cc698872a9977 0x1a9465d80fb1a27 0x30a2352c0d518e6 0x15b46a74cbb8e6a) (w 0x5ca698ca49147a 0x35448780630f3e 0x32640ba479f8196 0x2e547a5838701ba)) (q (w 0x32ec5b6879f0dca 0x7043528a5b06fe 0x32c4878c291d5a 0x1b9603180d511ce) (w 0x1e7e4ab8c8b0881 0x70465d84130dca 0x243c61488e71d5a 0x1b9603180d50196)))) (q (q (q (w 0x20ac3eb8c2f0f3d 0x239c03186e30a1e 0x364c7ee479f81aa 0x3ec5d789330272) (w 0x10245b6879f01ba 0x286422d8cbb0826 0x292469886e50a82 0x296c63989b10e0e)) (q (w 0x30a475681c10d4a 0x35448788e700c6 0x15c47bf41398196 0x1b9614c88be8d4b) (w 0x3540318fef14d1 0x22fe22080628f3f 0x2acc3a0859913fd 0x5d411e86a301ba))) (q (q (w 0x322c05e897512ae 0x32c48788bf1146 0xf644738b6d0826 0x29a465d8409139a) (w 0x35409c8a6700c6 0x299c065890f0d4a 0x4e63cf80d50272 0x29a409c8ead0381)) (q (w 0x35448788e700c6 0x1c146ad41398196 0x18c06a813914c2 0x3562368ba680c7) (w 0x4e67978d330769 0x18c352c74913d1 0xa6442481388f3f 0x18c33b8fb08273)))))) (q (q (q (q (q (w 0x21246a289789093 0x1345b489d111de 0x1bfc526813f02e6 0x18c065891310a2) (w 0x1a464b48498f3e 0x5cc424895b1902 0x1bfc526813f11de 0x214406589130f3e)) (q (w 0x3acc031484980c6 0x1bfc52688490ae2 0x212603180cb1226 0x22fe0e082a11665) (w 0x293409f88490f3e 0x32c48988ef0dfe 0x18a3cfc06310a2 0x32c47e88498e92))) (q (q (w 0x29863a488fc93ff 0x18a599c4d50919 0x21244ef8ba78e8e 0x30a613c9014975f) (w 0x3d542e4800b19b9 0x14f427c804b03ee 0x107c39c41f78a72 0x7dc79b47398d8e)) (q (w 0x27744cd813f0e72 0x1bfc4ff8baf1092 0x7de031879f0e02 0x29822c4c58900c5) (w 0x7dc2c48baf0ae2 0x335a0fbc0630196 0x246a2c4c00b002a 0x1cac4af8c4b07da)))) (q (q (q (w 0x2b440fb47399616 0x1d1c4d5479f8f3e 0xd601a86369093 0x18c380879f1091) (w 0x27fe2dc8d209093 0x82c2ff85fb0966 0x1e7c65288f90ae2 0x212403187010196)) (q (w 0x1c0453c41f783ee 0x7de3cf81f700c6 0x29423cfc5cf0b11 0x24344d78ba7157a) (w 0x1c040fb902517d2 0x32c031870b0dfa 0x32e0088dea80c7 0x7de12b82671105))) (q (q (w 0xe2a424c26d1095 0x42c43b490d87c6 0x42c44349af81fe 0x3af452b4a6181fe) (w 0x404088888294f3 0x1b6014806c957b 0x2e9e04c81cf02d6 0x2ebe6c4891d1329)) (q (w 0x2c9c543850517ed 0xf944ac450588b6 0xfa44ae4be99276 0x26ba5b0cb61132a) (w 0x8dc54a49af821e 0x10c64188d697ef 0x42c43c4c4b807e 0x325e18689c898e7))))) (q (q (q (q (w 0x32662d380fb1935 0x329608081111af9 0x6b265dc26d002d 0x6c266bcfdd03a6) (w 0xf842694cdd8b82 0x34c623c892489a7 0xf141d8831f0451 0x15e451a422986e6)) (q (w 0x2a1c615431f9492 0x17047ea4c2b94ea 0x345668a8e089a9f 0x36267838ff5076d) (w 0x364e12b826710ed 0x36ee3a887b10515 0x372612b8267002d 0x2926f3c2950585))) (q (q (w 0x9541618345069a 0x13c4064852e84ab 0x1be46998c028193 0x12a625487fa9bd7) (w 0x1fee302865f1bf5 0x400227fc59509fd 0x1b9c5494e058b7a 0x3afc2124a938dd6)) (q (w 0x12404e809f1e0e 0x44c4414425808e 0x14c423c8a0e9c1b 0x38a602281709c3f) (w 0xa6433f8d831699 0x2e7e5cf8e1e969b 0xe2a6c1c7a91121 0xdc2904e1f8492)))) (q (q (q (w 0x97c4214e799dfa 0x118c02f4e7b84e6 0x116c4b34e878ee6 0x118c3104e9992e2) (w 0x2411089fa9d6f 0x27ee3088df90ca6 0x3afe41386e71f75 0x3b06009800b106d)) (q (w 0x1ca2767c36d0df5 0x9cc00b4ed58c5a 0x193c11082a29e0b 0x62466e42a38ca6) (w 0x12b6256862499bb 0x1a3c2cc8e451d09 0x109a783c7290e56 0x19f44fd4427839e))) (q (q (w 0x11ce018847293f7 0xe7601f80410739 0xe4278ac0fb1515 0x4062652c36d194a) (w 0x9b41ca4f378b7a 0x97c13988829e97 0x3ade1238eb69eab 0x109a7b7c4ed18b1)) (q (w 0x4347b544278642 0x3e0624089fa9eff 0x2a9a7c5c10d0721 0x4446b84aa786f6) (w 0x116c74b848c9ae3 0xf4c4b0448d8cd6 0xde437d496192ee 0x199c23c8b7e9d2f))))))) (q (q (q (q (q (q (w 0x62c2eb4b7f8a96 0x6b40d8808705e6 0x3e563478c0085e7 0x337c65dccbb072d) (w 0x3d6a7ccc92d1b66 0x3a46e64f5b868a 0xe441b881f69b9b 0x3e6e5928abd072e)) (q (w 0x2c4c43b8d9318e9 0x3f46af4d93964a 0x3dbe0748f6e9abf 0x357c7d0cacf0a25) (w 0xa326afc0fd08c6 0x4447724fa58432 0x3e9e33f86369dcb 0x3b947d8cb13002d))) (q (q (w 0x4041c94ee5964a 0x1acc3964fb586e2 0x3eee02c8a969f6f 0x212a7e0c2851ea1) (w 0x212a7e1c1010222 0x2c945898eed18ea 0x3f36139839698eb 0x9644254fd18222)) (q (w 0x3f6e2a087149fb3 0x3dba253c4a70959 0x29d4616435f86be 0x30b62ea8fb6895b) (w 0x3dbe2ea85c10b11 0xcdc11e8b530865 0x3f9635989d896a7 0x27f27f4c6730a09)))) (q (q (q (w 0x3fae22584450c46 0x1da27f7c36b1cd9 0xd8c3d54ff18036 0x9841b8883c9fe7) (w 0x2c941cb839104ce 0xcc1118d7c9feb 0x35fc0688d0f084a 0x3e662728f98884b)) (q (w 0x3ff66418d1d02ad 0x1ee45508cb11fe5 0x3bac6704ff38f6e 0x19ec15b4ce1964a) (w 0x45c4434eeb80b6 0x1e763ce8790a003 0x35961c78d650721 0x24d2018c03108e1))) (q (q (w 0xe5c5929001a002 0x1dfa803c9351bca 0x9a473d500983d2 0x7de0fb89569cf7) (w 0x11e464188630c85 0x197474548638a8a 0xcc067811e9d17 0x13a42a28cc8a017)) (q (w 0x139455e8390a01b 0x31ce07f8c72a01f 0x2a0280ac06902e9 0x270428850198b1e) (w 0x40760cb850a9383 0x35f2810c6d114b9 0x9469b5027822e 0x9603a824b00a2))))) (q (q (q (q (w 0x34de2dd85cb0025 0x6c4815c08116b9 0x40be16d8354a05b 0x6c2819c05b0569) (w 0x38aa81ac1851a6e 0x112c30e4f579eae 0x86c1465039888a 0x1e4c3dd8d2a851b)) (q (w 0x40fe37787aa9a57 0x400649a81052001 0x116c7158abf0f71 0x369255fc66d0aba) (w 0x21c0094da583be 0x3fcc15950439e3a 0x36927f9ca970efe 0x3a7c1988ff317ee))) (q (q (w 0xcc60ef81e9152e 0x261a5fbcf4514c5 0x36963958f6d0b72 0x25a2726ce4d1f01) (w 0x3db42dc892707ce 0xf8c7e74ff38e56 0x4136408848ea093 0x27fe3958f6d13fd)) (q (w 0x3b02828c5c91f6d 0xf9c760c9671ef2 0x1ca47b689250b72 0x2e0a829cb710e56) (w 0x3fca5c1c0130016 0x1ab44b44ff396e2 0xa2e3d9828aa0ab 0x339a82bc54517f1)))) (q (q (q (w 0x77c804505986b2 0x29d4543861aa013 0x3bc5698bf88c37 0x2fe2569c55d03ca) (w 0x2fe62a28a8b159e 0x416e0888101110d 0x41760f280ef02a9 0xf1a1b1c3630741)) (q (w 0x19dc15a505f82ee 0x418e2cc8510a0c3 0x2d5a832c6ed0a21 0x12f42394b578c22) (w 0x17162e28f3688e7 0x31ca5d7c42b175d 0x18c59c4c73821a 0x226603188989673))) (q (q (w 0x2c222b0c56115cd 0x1c0c5f84ae78b82 0x3cde381900c97e3 0x391a7d3c6111f4d) (w 0xf645594e4780c6 0x3a2e3818e8a9567 0x2b8a127c707049d 0xdd40654ae3897e)) (q (w 0x95600782548197 0x260a5e0c0631781 0x18c57c498380c6 0x3c8e1358f2295f3) (w 0x3d4a346c71d0d19 0x19743644f5380de 0x4e633f81388d93 0x2e9a36fc0050dbd)))))) (q (q (q (q (q (w 0x112c49f4ba783aa 0x2e7e3818b9e927f 0x218a7f8c0a91fe1 0x2c2c7f948638e06) (w 0x78609681e09fe7 0x2dfa53dc65f14f5 0xf845a94b7f8e06 0x10961b5842496a7)) (q (w 0x3d3a012c45f0049 0x150c64c4f4f8e0e 0x1a3634a868c9933 0x3fc2364c7030d91) (w 0x15340f04ff1807a 0x29ee37e8a7a83c3 0x1412519c66f1465 0x3ac01245058aaa))) (q (q (w 0x2d5e33f8b56804b 0x255c4878f9b1325 0x118434e89c09f37 0x3ec1f18a8a9383) (w 0x3b9c21283c4a01b 0xd44fb442586d6 0x2c00a8d7c806b 0x36e06d84fe93ef)) (q (w 0x143c5c784eb1b31 0x8dc1238a87164e 0x116c6f88abf0f22 0x13fe077866d0aba) (w 0x8ba55fc2411ead 0x3a748044d7d85b2 0x402611686169eaf 0x1902833c6a70c39)))) (q (q (q (w 0xe4a021c0430082 0x2212834c11104e6 0x3bf2835c11d0212 0x3d345e64efd80ce) (w 0x15ec53c4f4d8c0a 0x2b2e0898aca94f3 0x11327ddc0531f75 0x40c706506d806e)) (q (w 0xe3c1b78cda9c1b 0x13bc295506f872e 0x129469d50718b0e 0x290a839c4590d4e) (w 0x113283ac5630aa2 0x41de28e8fbf020e 0x25da76ccfbf1db1 0x46400b4ee19dc2))) (q (q (w 0x4640db4fbf820e 0x41de83b851ea0f3 0x18f283dc0ed1305 0x3d14528507d8c16) (w 0x29465098a431356 0x284c83a854d1421 0x42400b454da0ea 0x4244415075823a)) (q (w 0x16f44c3507f823a 0x420e0768c1ea103 0x303e19b8c0f13d9 0x24ac48d8f451261) (w 0x303e1e78c0e9263 0x223e274888f15b1 0x2b82607c05b181d 0x34a405083251a4e))))) (q (q (q (q (w 0x337c579508586d6 0x1714395508786d6 0x422e1488882a113 0x2212311c6ef0c45) (w 0x2432846c00d000a 0x16746db490d81f6 0x423e1f189949b6f 0x38ee1ad8e3b1561)) (q (w 0xc272fce5f0c65 0xfa45c54031897a 0xfac84744bd92c2 0x2e2e81681b492c3) (w 0x41478e902b2069 0x187278ec36d001a 0x36dc49f86210d2e 0x40ae49f86208d2f))) (q (q (w 0x1bea670cce112a1 0x235c57b502d845a 0x45c7a5503593ea 0x10ac57682169e97) (w 0x27ce4f98974a11f 0x253a752c56f1d49 0x11d27d1c98b1f46 0x3d482c8549025e)) (q (w 0x40d6511903488eb 0x394682b8e511e6d 0x35020e2c1bd0389 0x15242938c4b1a3a) (w 0x35062d381989a3b 0x424649a85cb14a9 0x8ce119827f19e5 0x33ce3368241055d)))) (q (q (q (w 0x14324fbc01313ed 0x309c52a509389d6 0xe4a84aca4b14ce 0x256461282692002) (w 0x23244fb4c2586d6 0x41743ce8d4093ef 0x1b720f6c1ed01de 0x408450d479d90ea)) (q (w 0x35067278e3114c6 0x2d3e5a786ad16b5 0x14ea810ce3112a1 0x29342948c2715da) (w 0xf447e4453b95da 0x79407781989f93 0x425e1ad8c588333 0x423c84ccfe314d5))) (q (q (w 0x7b284dcaed126e 0x10940bb89b5025e 0x2bb41fb842b1dce 0x7b684d853b0a92) (w 0x2b84687900b1afd 0x7b44e883f9136a 0x2bb41fb8501029a 0x295a0f6d09b0322)) (q (w 0x29ac0f68425950a 0x6620f6d08f15da 0xd6c3d089d120be 0x36c462c882b06ae) (w 0x29ac1fb872b0b32 0x14ec2a484e9211e 0x7b44cb909b01de 0x3a6a0ccc43115da))))))))) (q (q (q (q (q (q (q (q (w 0x3a746bd41ed8e92 0x1a2c10e85e9107e 0x8ba0e1c58d0386 0x19241d7421d85c2) (w 0x107420d87310096 0xebe39a8df71d4a 0xeec1de8c4b0385 0x112c3f38a871066)) (q (w 0x3d3c3ed87e10996 0x4bc1b083a11112 0x1c6c2a484e90a4e 0x107620c83b08387) (w 0x340a218ce4d0905 0x70a29dcbcd1c1e 0x421415241c38e0e 0x53c26a8d688b1b))) (q (q (w 0x1c0c23c852f0922 0x409a0a7c1d909d2 0x1e6c6878d7f0446 0xdac77d8419078a) (w 0xcc41188e2c8d17 0x37407180f3072a 0x393452e845b1bea 0x3d1402d867914c6)) (q (w 0x23a40cc85011436 0x256419f8a05145a 0x26cc097854909d2 0x61469b8f1c8663) (w 0x292c7e983308fcf 0x2ae40a6836d075e 0x14ec7588a628663 0x3a9423b843114ba)))) (q (q (q (w 0x26cc280814d1bee 0xa047ab443192b2 0x19e474f8da102ae 0x14ee19f819900b6) (w 0x1f843b287971436 0x4bc5518c230fbe 0x10c45258fd30a92 0xcfc19889cf06c2)) (q (w 0x23a40cc8ab912b2 0x28bc4d98a05145a 0x20fe3a181ed126a 0x297423c869f1e01) (w 0x25cc5318a1b0a92 0x309c7279095184a 0x2564385814d0bda 0xdac0f68d6512ee))) (q (q (w 0x28bc3a18935107e 0x53c53148898e86 0x1a7c55f49738a92 0x10cc4b9867d14ba) (w 0x1fcc409882b106a 0x286c02d8d2b1a5e 0x425438985490cae 0xcdc38581990bda)) (q (w 0x35944bb8889145e 0x1d0c49a883f06d6 0xc243ae41ed83da 0x15c2458b7b0bd2) (w 0x2c646bc8c490252 0x3cdc6418ec902b6 0x20b442d87971052 0x157407a87cd0faa))))) (q (q (q (q (w 0x38ea184c47909d2 0x309c5d0448b8e36 0x6644d9824f1496 0x3504525424f932a) (w 0x494614483f984e 0x2b640ab82b50166 0x1fcc53a87930f76 0x3c22444c0f50fe2)) (q (w 0x3a2405983070832 0x20a40a7497395b2 0x1f343ea882d1022 0x298c6138a4b12e6) (w 0x8d45028a2d11d2 0x7a40ef8b2b0486 0x19e402d88890866 0x299c41f8959067e))) (q (q (w 0x2bac0cc80f50e92 0x20fc4ac85010bd6 0x286c07a874914ce 0x93c3a48a671c32) (w 0x7b43a18a2f132a 0x3f520f6cfcf029f 0x17047b6824f8e96 0x393c72448898e56)) (q (w 0x53e444814e92e7 0x34b2444c1cf0845 0x298e3368f9d207e 0x7b47f681ed029d) (w 0x7b63a48992829f 0x2662542c5c1130d 0x24ca4ccc35906b6 0x9246004aa3974a)))) (q (q (q (w 0x25bc5098a4f1573 0x17545b8824e957f 0x2322127c72b0b82 0x34002800f1c36) (w 0x284c5b289509633 0x353c3954b2b949e 0x37c25d2c96f185a 0x29b23e8c4330fa2)) (q (w 0x4bc82e8791150e 0x3096241853e94db 0x1fd2538c74914e1 0x53c3898c298e86) (w 0xcfc3e84c4994e2 0x3a947588df68fa3 0x253c27f8a449897 0x235c51189f51422))) (q (q (w 0x27d60778a6c91af 0x268449e84ff1359 0x27d44ce88b91346 0x393c7268c4b11ae) (w 0x53c280814d1c92 0x378a27fcc4914e2 0x440048221023e 0x2b841da841f054a)) (q (w 0x2ab4602499d86d6 0x25b476f869f0866 0x10ac7188fef148a 0xeb419f8a9a9347) (w 0x1cd44d1899d129e 0x14040a68a11148e 0x3bc0f281910332 0x13fc613836b029e)))))) (q (q (q (q (q (w 0x35e480c49a394e2 0x1834305812900a2 0x1e4c3208c8302b6 0x9e4416885b150e) (w 0x11e43f787f10fe6 0x296451384331536 0x237c4fe8edb2006 0x3bc0f281990856)) (q (w 0x3b743fb405189d2 0x10ac02886d120ae 0x14607781e50332 0x1afc361812d1aed) (w 0x18fc6bc858f20ba 0x9e442d8a870f26 0x2a6c3f787f10fe6 0x404c50a833d0866))) (q (q (w 0x14450b8a0d12ce 0x7940cc8e311fde 0x146274836b01de 0x5146f180d70c51) (w 0x144343899d1a4e 0x108464489cd014e 0x5344d1873518f6 0x1c2c0a781910a02)) (q (w 0x3bec3898657184e 0x14627f8a7106d6 0x35e0f281990fa1 0x2b4c0928c5f0769) (w 0x235c1b580d712a6 0x393c389867d184e 0x53c53884ff00a2 0x259c3598ec08843)))) (q (q (q (w 0xcfc62f8a9a8c53 0x1447278421128e 0x3bc0f2871306d6 0x14627f8a71029e) (w 0x27346028a9115b1 0x4942198b750db2 0x116c5cd8d430fe2 0x29144c58a11148e)) (q (w 0x7940cc8e31184e 0x13fc538870b029e 0x35c4a7442180a2 0x29c40a78c271422) (w 0x3bc76144218842 0x24ec44789528c7f 0x2b6482b898e8f27 0x37c43c88a75150e))) (q (q (w 0x263a3c9c0ef0f26 0xc223e8c9910da2 0x1fcc79b84331aea 0x2964513882d0f2e) (w 0x34743e687d514fa 0x1f440318ad9111e 0xc2607781e50332 0x4b41a183350efd)) (q (w 0x1c7482e8433102e 0x29f43aa87970fe6 0x167c2d687cd0faa 0x181484b8ad906b6) (w 0x283450a89852026 0xc244f588cb142e 0x6647188c7b139a 0x1c2c0a780ef03ca))))) (q (q (q (q (w 0x14427f8a710bda 0xc2621084e90a4e 0xcd65b980d71475 0xd0e49d8b77212d) (w 0x261419f81a315b1 0x31ec4e6834301ae 0x3bc0f28199066a 0x13fc538870b029e)) (q (w 0xc2421084e900a2 0x1c2c3a18f908347 0x30a438843098bda 0xc26538814f0612) (w 0x262c4a78b531ef9 0x19f47d4856f1cbe 0x140430c86111606 0x309c7d143358332))) (q (q (w 0x7942808309066a 0x393c028814f01de 0xe02184ca710346 0x261419f824506b6) (w 0x2bac3c98947142a 0x393c1848c7b139a 0x66427f80510346 0x1c2c0a780ef03ca)) (q (w 0x1465388fdb14e2 0x393c50980d712a1 0x39240288a71029e 0x8c47ca40518e96) (w 0x68e1c7814f8e52 0x3fda184c63b0d95 0x29a219ac72b20a2 0x29921a1c051184e)))) (q (q (q (w 0x24dc52f8a1d1ce2 0x29ac5b88e311c9e 0xd0c5268a690e86 0x35c50e434380a2) (w 0x1d0c5358b71126e 0x35e028834312b6 0x14a21a1ce3114bd 0x1463a4805101ae)) (q (w 0x19603282630071 0x1c4a06bc45b1be9 0xcc449a83818fea 0x9848034331945e) (w 0x6642188a2e8843 0x16c29d81588863 0x1f843b287971436 0x15240978c230fbe))) (q (q (w 0x25642188a4b1fa6 0x27341e883610842 0x6644d98331097a 0x23a45028a2d00a2) (w 0x47a0ccc74314ce 0x2dd401980cf0d16 0x359c6878d7f139a 0x144280814d0332)) (q (w 0x265407a883e8333 0x31ec1d74331945e 0x26cc4fd8bf6875f 0x106423544219436) (w 0xebc52584810842 0x286c2f5874b14aa 0x2fa40288501029a 0x299c4ca89350662))))))) (q (q (q (q (q (q (w 0x2ebc5b089610e86 0x2e3a0ccc0510332 0x3d45438b270c36 0xebe41c81988663) (w 0x329a210c12f15f1 0x25cc1d744319b4a 0x93e127819888d7 0x31225ecc4b1c91)) (q (w 0xbc42718c511eca 0x2e2416f82f705ea 0x36a41e58b19045a 0x12f410885d90b26) (w 0x1ca43958f6d0a4e 0x84620c841b06da 0x27fc2ae89f511ad 0x10647f990531f9e))) (q (q (w 0xebc12787350422 0x1404028819908d6 0x1a1a116c14d0856 0x1cc476786270c8a) (w 0x17642bf85910e22 0x10ac0a68211045a 0x1cac7b6846b0a02 0xebc39a824f0e52)) (q (w 0x8460cc84310332 0x27341e88bab1fd9 0x8b6127819900a2 0x8441f190491fd9) (w 0x1440cc824f045a 0x6d405a81b08333 0x8b67bb86388423 0x93e3878aa91845)))) (q (q (q (w 0x168c2cd85092055 0x6663a4819885bf 0x353a178c1171bd1 0x109c1e542f78baa) (w 0x35fc17981850f36 0x4146f281850fce 0x25e40378f4b1096 0x14042158a6b07d2)) (q (w 0x6641b688ef00a2 0xebe5b8852885e7 0x212a179c19905e6 0x25e21e5c117020a) (w 0xfac53583e7066a 0x66402882f3126e 0x29aa179c1990a52 0xbcc4e883d31f92))) (q (q (w 0x315a179c19900a2 0xf8c49b842b075e 0x66402882f3132e 0x6663a18a3e80a3) (w 0x1443a18e37147d 0x6763a58e9b033a 0x3f52090c2490241 0x290a179c5d10b7e)) (q (w 0x24b219aca370ad6 0x28f21d7c9291c6e 0x6743d38051137e 0x1c443b68d1687a3) (w 0x16f44a543d38ad6 0x109e7e5863887d3 0x21f2218cfbd0e4d 0x267c01c446b86ee))))) (q (q (q (q (w 0x16fc78d44bd8106 0x14263a1893489ff 0xa6460c86f70ca5 0x3db4840872a8a53) (w 0xf464b983d08a77 0x3db41f4c3e90e55 0x6741e8894d0b37 0x161c296419d80a2)) (q (w 0x111c224852e8b0f 0x112612282b6888f 0x22622d1c36b0761 0x2bac68245ad838e) (w 0x1a1e0e681448c37 0x1142345c36b1e71 0x35fa38ec27304be 0xa5c59e476d8236))) (q (q (w 0x258c12089408f27 0x11c714479b93c2 0x95614882548f4f 0x33ca3e8c5671781) (w 0x2cdc82b47e78676 0x20e624f86b88fef 0x4a41fce050e55 0x19a4387487d8d62)) (q (w 0x232e2b2870e911f 0x244a46bc74713c9 0x33924b0ca4100a2 0x1e6c22d89919c8a) (w 0x258c7278aeb13c2 0xdac2c68d28933f 0x268e5758e488b1b 0xf2674082db0791)))) (q (q (q (w 0xd6c12483d50705 0x27d635f907c937f 0x2eea3cfc5bd0f3d 0x8f41ac8285193a) (w 0x1e7e3cf872a93ff 0x392250bcf451469 0x2fac6364a2f8c76 0x2e7418a8e8c9477)) (q (w 0x394434c86ab0c7a 0x18147458c0508f2 0x13a44cf89e3203e 0x1c5432b857313ba) (w 0x116c46089d30e26 0x2a3c27289630aaa 0x2084413885b0f52 0x2fac4ef8bfd0b4e))) (q (q (w 0x404088891f10fe 0x278e4f080dd021a 0x2c4c1cb826d10fd 0x267c7244a4789ca) (w 0x27742748a4716ee 0x277c2aa87150ae6 0x279a4cfc9e913ae 0x278c5f5899f1476)) (q (w 0xccc57b499f93ae 0x268c4cf49e38682 0x2aac4ed499f93d2 0x73c66b499f933e) (w 0x291e1b78b589477 0x415a52ccb3b0711 0x1f8c1d14a6d9a72 0x199c819478b8f16)))))) (q (q (q (q (q (w 0x281e0798a068fc7 0x3fa467f80e305bd 0x19cc6588b27150e 0x19c455d8c2e85bf) (w 0x12a43104a718e02 0x11f429786ed0c3e 0x9f414287511002 0x2a844168b270746)) (q (w 0x384078888b111a 0x19c41228a710e1e 0x11f609785530e02 0x562254c36b1a35) (w 0x1d520f5c05703d6 0x1af436e48018e36 0xe246e68d0c94e3 0x16ac2ce86070c12))) (q (q (w 0x37cc3aa87d71052 0x1514427885910ae 0x1a6c031845b1802 0xa143c54a9189d2) (w 0x11e4661478b8c0a 0x2aa61a082b49537 0xa0e36182830c85 0x3ca2155c2ab1f49)) (q (w 0x2ab64df87d3151e 0x1aac17584ab0c49 0x1134228851c8957 0x232400a800b0026) (w 0x2b4e11089ca8a3b 0x2b660ae80cf1c29 0x3cea58cc0cf028d 0x419a552cbf1154a)))) (q (q (q (w 0x13c42778d871d6a 0x203c4198b7e966f 0x2152419c7df0fc2 0x3b1476348558d52) (w 0x10e4103886e9677 0x21543fd4b3d8882 0x103c09b83b290ab 0x1d44029849096a7)) (q (w 0x137457b877f09ae 0xe2458882ea89bb 0x3c9a588c23d0676 0x1ed41554b5984d6) (w 0x2b4564809508f2 0x7141898c77003a 0x320c1c3815702aa 0x1f5c3b58f490746))) (q (q (w 0x20844158aa1105a 0x4bc07a835900c6 0x2563088be6803b 0x716593889d17a9) (w 0xaae34d866b0c39 0x1bd427b822d08a1 0xc4e501832e845b 0x41e2197c3c90365)) (q (w 0x3924532461d8106 0x88457e8af29407 0x4dc68a83b294cb 0x8b2564c36b0022) (w 0x3412116c4f50a2a 0x10346454b618022 0xe5a206c4410876 0x2f47a34b71823a))))) (q (q (q (q (w 0x206c5314b738132 0x3c7c7904a638676 0x1fde3fb8ce496ff 0xe5c1c786f70069) (w 0x4ac0ed8154806b 0x2e6e0f18f5c82ab 0x2a541b2c17b06c9 0x2e765508bdb0ebe)) (q (w 0x206a440c36d1101 0x16c8414bab8676 0x15b428f4baf8ac6 0x6841804bd589e6) (w 0x68674083c905b6 0xe0a180c0671ddd 0x21ba5f3c35b07b2 0x2fa6220843b069e))) (q (q (w 0x2cd20cfc19f0791 0x2f9a5fbc1c102c6 0x2a047ac8da10f7a 0x16bc6154bfd9032) (w 0x30fc5624c2787e2 0x21ba562c6a90ec6 0x30a659e843b06a2 0x2132624c2490fed)) (q (w 0x54171484d8ab6 0x314637c853e9897 0x32e262fc74311d5 0x31b645d8049008e) (w 0x34636874910fd 0x5a63bc00f000a 0x1d2c43f4c9d8e8e 0x34636cc6d194f)))) (q (q (q (w 0x237265cc00f000a 0x31dc4738cb91c6e 0x14465b88c298ef 0x3c0238beb211a) (w 0x2b444614cb78092 0x22ec65b88e70e92 0x344258c7710ee 0x5a45dc00f000a)) (q (w 0x1400688bb18da 0x7f443348bb801e 0x31b606e80fb02d6 0x30b439585c11191) (w 0x173c2de88c898ef 0x17442df88c8996f 0x17461fb8b548b7f 0x5aa5aac05b1995))) (q (q (w 0x114007804718e6 0x12dc2674c7383fa 0x31f658e8c7c896f 0x3c520cac19502b1) (w 0x229c1e24cb987ae 0x332e39d88ea9987 0x2322679c23d1781 0x3274464c5b90b92)) (q (w 0x3c002800d0e56 0x33fe1fb8438993b 0x332a681c36d1645 0x388c4704c9d993a) (w 0x124333867311c6 0x239a665c6570096 0x20f2682cc9d0e2a 0xcb419d8867155e)))))))) (q (q (q (q (q (q (q (w 0x1d943cb87e31046 0x1400687df0fc2 0x22ec142809f001e 0x32cc4dd8361192a) (w 0x21dc4fd8a030d96 0x34752856b002e 0x27c025800f000a 0x239c47782a90732)) (q (w 0x341445d814d193a 0x19f42338b5a8d97 0x23647a288e31f02 0x239c45d83990d96) (w 0x239a365c2a9193a 0x10fa3f0cc9d0e26 0xadc0ec87b711a2 0xd4c120833b1c5a))) (q (q (w 0xaa404f80971166 0x4bc383805b0cf2 0x16fc5f248239176 0x7640f380dd10ce) (w 0x14006815902ae 0x2a8471945bf801e 0x16c41185bf0f1e 0x16fe45d812f0e0e)) (q (w 0x5c2df836118f9 0x3c002800d0aea 0x22ec04f809d012e 0x15044778c9d11ce) (w 0x236436588e11a0a 0x6dc17c82748b7f 0x172c10283970e6e 0x22dc06e80ef10ce)))) (q (q (q (w 0x116c5b284e91bea 0x4bc2df88770afe 0x3c002800d11b2 0x16c45d814d0552) (w 0x1b2c4708d050a82 0x1d0439488ea8b7f 0x342df8ea5002e 0xe64025800f000a)) (q (w 0x327447388ef1176 0x23aa2dfc8cd029a 0x3400b87411eda 0x2d04365c00f000a) (w 0x32744738047008a 0x23460fe81229047 0x16fe2df88231151 0x3274473857b1fcd))) (q (q (w 0x3c006800510fe 0x16fc62f887e9047 0x23ae007800d000a 0x23242e7821302d9) (w 0x11c47587270baa 0x16fc04e8097008a 0x16fc4118005001a 0x1e9c544821282db)) (q (w 0x208c0b68beb02e6 0x25c02280471152 0x32742df88e7013a 0x1c9c62f416d801e) (w 0x2c1c3a588dd0b86 0x16fc43f816d00a2 0x274007800d000a 0x30120b6c097013e))))) (q (q (q (q (w 0x1a7c125823909b2 0x23844598ea108b6 0x393c7188b0f1406 0x11446388cf0076) (w 0x233464e88e70092 0x14446188bb025e 0x415c71888e08427 0x84c45b80f5003a)) (q (w 0x327472788e689b3 0x16fe04f88ef1e1a 0x142a0b6c16d1162 0x27ec47145d59d7e) (w 0xe6402582a91e8a 0x1e9e64e88e71176 0x239c02580491919 0x12fc2fc4049993a))) (q (q (w 0x17e6365816d096a 0x3bc4338205036d 0x238422d8df501ba 0x130c25f805b0f4e) (w 0x4bc2a088cd02da 0x15bc46c84e91176 0x15d443b80511186 0x15ec846800d000a)) (q (w 0x3c3658c9d11ce 0x5b426c88b082db 0x15bc846887711b2 0x17e42a0857b0aea) (w 0xec0078005001a 0x327447388bb119e 0x280a0b6c8cd0d96 0x18ec24144c395d6)))) (q (q (q (w 0x136631d86848907 0x185a2fcc6111405 0x18ec54e46118c76 0x191e3238a028c2f) (w 0x280a322c6451405 0x194c501464f8c9e 0x19463288a028ca7 0xa9a32ac6551405)) (q (w 0x18ec15242a78c76 0x128e31d84a2854b 0x280a340c6811405 0x19f4501467f8cfe) (w 0x19263248a028cfb 0x280a14cc2991405 0x1b1c50146158c2a 0x192e3258a028d0b))) (q (q (w 0x280a14fc29f1405 0xa5c50142938526 0xa861508a02852f 0x280a14ec29d1405) (w 0x319c50146c79606 0x18d631a8a028d97 0x280a411cba91405 0x393c50148a99bf2)) (q (w 0x22ce5ad8a029163 0x280a367c63b0d9d 0x3cbc50148b79d5a 0x23265e38a029187) (w 0x280a466ccef1405 0x272c50148d99f66 0x4e609c8a0291bb 0x280a326c64d1405)))))) (q (q (q (q (q (w 0x320450148bf917e 0x23ae8118a0291c7 0x32a2477c63b2061 0x2b7450149bb8c76) (w 0x2a7631d90249397 0x280a065c0cb1405 0x27ec50146e58dca 0x2abe7c08a0293f7)) (q (w 0x280a151c2a31405 0x18ec1144add969a 0x2bae7d38a028453 0x280a581cb571405) (w 0x30645014b419e6a 0x2d5e7788a02969b 0x2942498c63b1261 0x2d3c5014a518c76))) (q (q (w 0x14a62948a02969f 0x30924cec63b1339 0x18ec2c64b5b8c76 0x25604a8a028b1b) (w 0x12a2569cad31405 0x1e4c50144a98c76 0x2ea631d90088f27 0x2d82564c63b1591)) (q (w 0x18ec4024b618c76 0x18ee31d8d08900b 0x12647080491405 0x2182470cc9d11cd) (w 0x21e400e8e7d1c62 0x22ec467803b0426 0x15bc43484e90a82 0x2742ba8b07106e)))) (q (q (q (w 0x15ec4428097013e 0x3c00680051a0a 0xbe466b421391c2 0xe4439b843b06da) (w 0x219c1cb820504ea 0x37d443c80dd01de 0x16c430845b16ca 0x21fc10988430f4e)) (q (w 0x2214097805109d2 0x15ec4348b07106e 0x34142a0856f0aea 0x25c0078005001a) (w 0x238445d809f013a 0x84c53788e08427 0x20f239bc527029a 0x202c16f824118ee))) (q (q (w 0x136c3a08493110e 0x332c2ac88cf0076 0x34d4433845b00b6 0x340078213002e) (w 0x2c1c4308837000a 0x1404b809f013a 0x36fa16fc00f001a 0x12e025804718a2)) (q (w 0xfdc5f78b29073d 0x1e5c220843903b2 0xad43db87bf1542 0x12c41e83530676) (w 0x274583805110fe 0xa143828097013e 0x16c26186671176 0x21a447082df106e))))) (q (q (q (q (w 0x3c00688430e6e 0x1f641cf404b800a 0x10e40ec83f717de 0x305c74147378882) (w 0x1efc55087971672 0x1cdc19682b50f6e 0x14443f8213002e 0x16c007800d000a)) (q (w 0x21e407a88bb06b2 0x1c1414286670096 0x22ec16f84c3106e 0x3c006884311c2) (w 0x27c04e8b07000a 0x1d04443404b812e 0xe5c0a7888685bf 0x84c00b81690e82))) (q (q (w 0x53e0078005001a 0x1ca43478d250db9 0xcb43a088870f4f 0x136c425814f0882) (w 0x142c4138a8f103a 0xdfc63988670b4e 0x84c00b85551996 0x15cc43484e908b6)) (q (w 0x53e007800d000a 0x346368f8f20ad 0x1140078005008e 0x53c43c47d99176) (w 0x34142b988690fb2 0x274583883711c2 0x140068097013e 0x5a462a414f801e)))) (q (q (q (w 0x27c04b83911b7e 0x1c6c1ef8b908fb3 0xd4c34786af110e 0x5a41c684410c72) (w 0x169c04f809701ba 0x5c1bf8c7310ce 0x1bdc007800d0426 0x1abe00287d91d46)) (q (w 0xe5c316872905bd 0x1410980170d5e 0x1f8438a800d001e 0x5c2aa88e109d2) (w 0x3c002800d0426 0x5cc46881708d5f 0x1140028047001a 0x1ea42f184dc8fb3))) (q (q (w 0x1f7c41986c30d7e 0x327c59c8e11046a 0x110421d832d07ee 0x233c01d80dd02d2) (w 0x341098017118e 0x4cc23c800f000a 0xd641428a9b0262 0x20f201dc8bb1996)) (q (w 0xfc41f688871616 0x5ac0fe88671e32 0x21e41ac87d90076 0x1245f988690d5e) (w 0x114023814f10c2 0x11c442188e11176 0x221441b855502da 0x27c04e8b070096))))))) (q (q (q (q (q (w 0x341098017012e 0x3f9a01dc00f000a 0x14006887f0426 0x1caa01dc03b001e) (w 0x5c16f803b196e 0x14007800d0426 0x1bc45c840058b7e 0x30d4392400d8dd6)) (q (w 0x29f441488a1001f 0xfc400683890faa 0x2a2a006c5af01f6 0x70a01dc0ed07e2) (w 0x1d2c2e2404587ba 0x1d0c44380478e56 0x28aa024c05110ee 0x11a47c2404b8e92))) (q (q (w 0x16c1898156812f 0x2763e0876b1b2a 0x1c3a04fc3ed16f1 0x904519414f8abe) (w 0x84e2a7866482db 0xac35b88a30979 0x1408c846d006e 0xde00280a48057)) (q (w 0x105a052c00510dd 0x145b74313800a 0x11a60028b5c882f 0x2d9a238c0051029) (w 0x145b644bd800a 0x16fe0028b8889bb 0x32222f1c0051941 0x145984665800a)))) (q (q (q (w 0x1ade00289d48d5f 0x22b224ec0050939 0x140c546eb800a 0x114600284508317) (w 0x114a250c0050941 0x142264453800a 0x1f6600288a2889b 0x35123efc0051289)) (q (w 0x1441147e1800a 0x20560028cfc9017 0x39ca411c0051d01 0x140b34833800a) (w 0x20f60028dd682cf 0x2eca437c005190d 0x147894879800a 0x22b60028c8a9147))) (q (q (w 0x4e216ec00505b9 0x143264139800a 0x22ee00288be8c9b 0x70245fc00518fd) (w 0x1437241c1800a 0x231e0028ca48dcb 0x41da467c0051db1 0x145c548d1800a)) (q (w 0x239e0028b3c91c3 0xf224a2c00520d9 0x1438e43c9800a 0xcbe002832e8e3b) (w 0x682116c0050459 0x145c641a1800a 0x280e0028be893ab 0x2fda0cfc005033d))))) (q (q (q (w 0x146144a6f800a 0x16002840c9537 0x1f62206c3511909 0x7d650188e703ea) (w 0xc640e680c1006d 0x216c77a43198876 0x5643c78b07905a 0x2b841d8812504f2)) (q (w 0x1f5c4df4b2986d6 0x320c7878c049663 0x36ca59ec4790e06 0x2d761cb838f06de) (w 0x2d9e6e680fd127d 0x25ba5b6d08914a9 0x2de61ea8b6f9616 0x284c22d85451321))) (q (w 0x2fcc52184e90492 0x2e261eb83889323 0x209c5478adb1375 0x22c439585990a26) (w 0x293c22d855d1656 0xb8b81ea 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1338767792904755849467804898082820),(2,106115154387104),(5,14631403653),(6,37782916756040582982565917),(7,7708157486397265593743519800328212),(9,14631403667),(10,14631403683),(11,1008895386771816544),(14,6916519578589406715916121169666054),(16,703177750153868048357413519365),(18,257522057164194992526507319301),(21,623993416513844115968097493125),(24,14228693133),(26,1044961021859897508),(27,11678236816),(29,11363757329598631878681),(33,13208400238713586335751),(34,2535538911241274398372518397583385),(35,16980287553),(36,729663412841750553),(37,136354073247809),(40,5704785945),(46,9740061028098951421956),(47,9740205143287027277828),(48,9740205152083120300036),(49,974901),(50,59243748495756043683463301),(53,8560050449808729768068),(54,92370050875529),(55,102815948365981),(59,90672277539926908315402269),(61,212522434562944746281378621978594027842483066687766532),(62,5903665253400882323589),(66,66498483964537087903080581),(74,1062975417483559014),(75,71334482607099954548801669),(78,39553047818810238426199148487751283344807488028676),(79,11363433064927097757716),(81,102816283893919),(82,106115691405456),(89,16711630906),(100,103367511405016790553763859),(101,963870936511217766),(102,130869245464505973024653331),(106,8449581680390569140357),(107,2048741273108432201362531124674568),(109,117661972979867),(144,11363649245956488470573),(154,10256632915856673923090),(156,8449433037409784873062),(160,74961333807872046344994936),(161,819742003801809042),(162,963857191877664914),(163,963870386017198226),(164,963870386419859607),(165,963870386419851410),(167,13872496543862660702233),(168,9298023787845046935576),(170,84628054247696038992486420),(176,53198971810228306418278551),(179,77078208348276113032978601),(182,299617156803692288304012959785),(191,1825580282690812405835944039596036),(197,995415926722871428),(202,693274532771876569179268227080),(204,138552692867137),(206,1148483880039546905),(207,7121285480700766822549),(208,71333744642745472147267741),(209,107603732813452689449590857),(210,71333006696414731956347029),(224,106114550341785),(225,2535538911241274398373068421914649),(226,1032479775680835256241600561188),(240,35666890738840109945397256),(245,84628386437731242943365137),(246,136351521972276),(247,1947304459941199242945950717706246),(250,106115422855321),(251,9150400302811999830056),(264,990878240020267153),(265,13872496543862593609801),(267,17047224445),(270,559605119375428575655932231843),(271,124825206662251983023669283),(275,8707894651364685750405),(276,855786745819889767),(277,124258908168355),(278,69218862436267560658968708),(281,15237474508084322050083),(287,126033652970105136648265733),(295,2454463747326441799827081155461145),(297,27038940065495941533316295137257773418283620417540),(298,6752287546632903573640),(321,108203214755541697383751721),(323,257522661737771761182796259363),(325,14646958014196714102818),(326,10847144907794861588519),(327,10847144912193109418018),(329,92919941062758),(331,96218610196582),(332,100616656707686),(334,96218475946086),(335,100616522457190),(336,100617059360870),(337,70126036357782601903415398),(338,783718705347706983),(339,819750800901554279),(341,13134644785966536532036),(350,53501203269633363779174548),(354,1044931881915957381),(362,136347495768105),(366,106115422822557),(367,1134996176338190433),(376,54710239747192787537592348),(377,1008927826861334624),(379,1139533865859391584),(384,8560320671284265689221),(388,16040444007),(389,1121517267924459668),(390,837725059920863261),(393,842273747243344016),(395,102266461061291),(396,869299193566781591),(399,8006850782430895980628),(403,140200484659367),(405,8412670144302153113621),(407,66498041364285305107202188),(408,4649846948141562544714065507143339225802547206),(410,9187487474327342465108),(412,89464347776934416151093256),(417,139654688219236),(431,3394597273063037247507),(433,7971754532725210340484412470247428),(434,124824727087445609443172371),(446,981896881436541108),(448,9298280477632254681113),(461,6368978691052274403652117551333399),(462,170428463505415),(466,139103053308061),(471,1121482075565359132),(476,117660630065238),(484,7121285480700766822554),(485,1144013822027341973),(486,968380035307593881),(488,1148510821765619737),(489,136903627808937),(500,1139527817404678184),(512,193137991266184144307630505990),(514,1148541063234584630),(515,1067465273215590563),(518,62871263824369477196325004),(522,32644797613770723155132457),(523,140200685863056),(526,1148520721599053990),(528,217903743338447538825491324948),(530,17047724128),(531,8707894651365021622436),(532,1144019321196298385),(536,1139547061006016632),(538,869294795788623926),(545,89070240825411),(547,12618104419557713666070),(548,89464348029142593159110664),(550,108312768168068),(551,109412279795844),(552,116009349562500),(553,124805442584708),(562,11953868503918762827780),(564,842270997658943632),(565,118210252169363),(567,125358554316997),(568,131403519107230),(569,15302434957),(570,26297272793356932942659609),(573,7261909810680061145035885890830374),(574,1349332573044397114053131979480109000826232838),(575,179227241136199),(576,1753287),(577,1630311),(581,37783285735956404582653972),(582,250091696476507760027194957894),(589,14942340130748496445506),(590,112710814679172),(592,120407396073604),(593,100067035111527),(595,13134550210374026240036),(596,6752323574880300875879),(597,7221280614359363798183568682098724),(598,126033911292098154030465044),(603,14026932365),(606,7010587004609315938448),(608,61963942288379895728021637),(609,16711983206),(610,55009851417604175476105241),(615,14027423888),(616,89070240825351),(617,90673421260580225223573545),(620,136355080077415),(622,140200686117008),(625,15034097868),(626,12148121763),(639,8080633273820288024716),(642,1032473428561996332260836057124),(644,138548934615068),(654,990911779286196428),(660,8560181067393338253414),(669,139102516576308),(678,123159664336921),(688,9150476873897981190217),(707,846786653614383013252072882198),(708,119860458881048),(710,529893651848868175432467521639),(711,1022641234502095135462077472788),(717,139102516477992),(721,104465887043750),(726,11437409201753074081823),(729,2150173130585465956269840052797468),(730,116561118437460),(735,140200551866512),(738,139103053717600),(744,6899884019970099920959),(745,139103053717532),(746,2495003807733439070947687925432388),(749,1135030266232471708),(751,9298154428528259072029),(752,9408663734191557648528),(753,9408708767438448345232),(754,26297272793356932942602248),(755,2096542207670886640602117310564065585510080379310240219140),(756,1576312652513886238),(757,623990696393527666154492207129),(759,93393098625440303915671572),(760,139104865656952),(764,15369789542),(769,17614319690372887953074601550686601222),(775,2150187987981889525463080228667396),(776,125359560605799),(778,15235047526),(779,125359560630375),(781,9408960999804443615394),(782,8117526754271327133829),(785,13134568224770857787428),(788,1139541012482949164),(794,8707894634869326946406),(797,16040468583),(799,12544348967910376710169),(802,131407277744230),(803,128108339716198),(804,131407277514854),(805,131407277252710),(806,70124818805112594830000230),(807,1071984269831225446),(808,1071984269830963302),(809,1044959371652808806),(810,1071980969417031782),(818,140200551833744),(830,136904835899494),(831,128108473950310),(832,136904835407974),(834,140203772993638),(835,963858841145106578),(837,824258248953725061),(838,15495746963707577983021),(843,2182528079817193615768989173198098383392700791180299911172),(850,17047224441),(855,12819243169),(859,7121285486199130292377),(864,18444864046566870888793636277804122116),(866,1648378493627318318),(867,136904567357542),(868,32644797613785568709779494),(869,115460667629670),(870,17047609518),(871,17114341479),(872,31133566489239492302675988),(879,65289041676625739242455173),(882,7121267468501817434214),(885,7121285482900595490973),(889,15643388478538002350130),(900,138555109671032),(902,105564391546920),(910,1031440325292630162),(923,262727232672406567045430280382774125994004),(924,9335083925671353172021),(930,139104864895072),(934,14351864145614343290884),(935,14352044320389790793794),(936,14499438098204019703812),(937,89464348029142592689324040),(938,15237560108916392214578),(939,116556353445913),(940,119860996178004),(941,15089733908562725355524),(942,12949965645805820968966),(943,14610172612439680614406),(944,299612925305010673274476331028),(945,765084727195193116863389728804),(946,3481897),(947,3514653),(948,1582216129874555527191914881269764),(949,3547417),(950,117110270763165),(953,3252489),(954,3318025),(955,14315015690164528848900),(956,3219725),(958,124824616366432827151122451),(959,14462598659850004201478),(960,1008898681950707761),(961,14794640053176776130566),(962,128451984121095870547787811),(963,3763523139640452431888),(964,128452869835063674763231274),(965,2474746156628341608171440798244886),(969,9408857408767146664038),(971,3514649),(972,136352327729249),(973,8412580083309285474341),(974,15495760477255641989168),(975,139102516346904),(976,3547421),(977,51675685662887813990250139063127580692),(978,2474746155116704740840080767598614),(979,13577952195250410356784),(980,3481929),(981,421969742677092898114105378711087295365124),(982,3252517),(983,99135717674576324699168836),(985,3252519),(989,3449129),(990,2531625),(992,3547433),(994,3416365),(996,3481901),(997,3547437),(999,2531609),(1000,299612924271866886763781062681),(1003,3547445),(1004,106114751766686),(1006,3449143),(1007,120409074065540),(1008,106115154419872),(1009,89464311009550906924777497),(1010,3383611),(1011,1333121018059104294),(1013,23576378033474275484352518),(1014,89070240825423),(1018,76171514163677233965932569),(1019,30528587061584315644411924),(1020,7822243745500931227794),(1021,13134644787066249257001),(1022,3252549),(1024,124826203092707527279206450),(1025,3252551),(1026,136904499855463),(1029,7121267469050499432550),(1030,3449161),(1031,3481959),(1032,3514697),(1034,140200685969568),(1035,14499618272979467206722),(1036,14610298737421724516418),(1037,89464347790447414392070149),(1038,3481969),(1039,8276064954694311554513083642109972),(1041,106114550341789),(1042,3449173),(1044,3514709),(1046,3383639),(1049,1148524020133896349),(1051,89070240825416),(1052,130307430506668),(1053,104465886945443),(1054,106115154387101),(1055,139102516674624),(1057,756693807639068712),(1058,554626153516774707917492453380),(1060,9371761236095836373138),(1061,139648849559684),(1062,13872496543861385535529),(1064,139650191532151),(1065,3449189),(1066,309521885859327508242703425577),(1069,3383655),(1070,15033958525),(1071,3449191),(1072,1026909785281298532),(1073,272378244514514779922241994774),(1075,729668911339962396),(1076,963859390498111574),(1079,17114341520),(1083,954852191243370580),(1084,97318457319579),(1086,1067479020399337619),(1087,864780198695960640),(1088,1148524020402397354),(1089,1116981777828708472),(1090,729666712316706840),(1091,1134996176338190460),(1092,7084410014100092207265),(1095,1693419988264460376),(1099,12101501001654193168409),(1100,1396149973036736534),(1102,3416445),(1103,8412471988114417819676),(1105,140200685994141),(1107,990909029164671124),(1108,70126036357782601903390822),(1110,106114751733918),(1112,16711491686),(1113,1062977070777794662),(1115,140200685985894),(1117,7121267459704650645606),(1118,309517654655852345188011122733),(1119,65289927142860925175013524),(1121,1031433177661751398),(1122,1026913082406707240),(1123,102816485228697),(1124,8449401512213265662054),(1125,13872496543862660800537),(1126,1121513416546263142),(1127,8117540287063797440674),(1128,8117540287063797285021),(1130,62870636635070970534658181),(1131,136352327540800),(1132,1121524407165583400),(1134,1071980970490773606),(1136,66497819962824023946248340),(1137,855784545856962662),(1139,106115422879897),(1141,8560113507351143981158),(1143,954863184547471444),(1149,138548666441752),(1151,138548666179608),(1158,11363577191111095255069),(1166,1135012671696379957),(1169,14647012061241271173124),(1171,119860458913820),(1176,529893348694783285178199670809),(1183,250093812170447533423001124868),(1186,108312969625746),(1189,119860459012136),(1194,123158188204128),(1200,139652205051969),(1202,123155503849561),(1204,119860459044908),(1209,17114800297),(1217,2287666511357753344020),(1219,119860459110452),(1224,5050874634692005060884623106940973),(1228,102266795630643),(1230,5172539390822867684757583414083687),(1231,1121501872479477824),(1233,17114800357),(1234,30242127654437238270323612432076144660),(1236,68916741670855888057041033),(1239,729669461565677652),(1244,792726454156722215),(1245,881482225007536580004061814857),(1246,140200014446650),(1247,1387164214527172653),(1248,881516070503235680685217390612),(1250,1044928033289469991),(1253,1071982616738316390),(1254,12483231802),(1258,106115154419869),(1260,119860459208768),(1265,2150158270771006118236879430336518),(1270,89464237222574612355031048),(1271,797232803100295327),(1273,9150652539580336504876),(1274,13208400240362920927302),(1275,14631403698),(1277,75264081834668409968984166),(1279,309516445692932055387276156969),(1281,106115422855328),(1283,102762089264516543759458309),(1285,1582191373794258791633498526580740),(1291,529902413682989954691817087001),(1296,1148534466164719670),(1301,136354073247864),(1303,2089063),(1305,36574359961388218787110948),(1309,57733070791552625393418380),(1315,99517413482644),(1320,67707741924594544944685081),(1324,2109620692288900978903601092263956),(1328,9297888682611179692156),(1329,266419146334458931597916970298469557373862579842261008),(1330,616558521616323918335334088850),(1334,2109620692289602067779389063725076),(1335,8006756223334684565657),(1336,13577880057941779415088),(1337,37554585544326720830197337870600110220),(1338,3416373),(1339,3088693),(1340,1144051209113960601),(1341,36573991003988746660323369),(1342,3449141),(1343,139104060350560),(1344,2150158270771006118228631549427716),(1345,864796144299327633),(1346,9335047908976948912180),(1347,3416405),(1348,815240603533221912),(1349,1387141674270367764),(1350,120410953269398),(1351,3481957),(1352,93547249898938673756694247007770098217811803231256582),(1353,37178453918299658996064292),(1354,14647012050793696116740),(1355,1582191373794258791636246970105860),(1356,25942680003081725013854013281011702741382419578886),(1357,869297543762411673),(1358,136353804116071),(1359,1026915284316102803),(1360,3383607),(1361,16644276252),(1362,32644797613785567904186404),(1363,124259512311955),(1364,10920940888539839733768),(1365,16711852185),(1366,463926290916220973),(1367,75264081843683305805119590),(1368,1387177408666705940),(1369,37782916774040687840886804),(1370,309521886043754398990899519508),(1371,11363649245956354228265),(1372,107598382897332214319980589),(1373,1391678813230661720),(1374,9150400301163202388088),(1375,881482225007824813128992596021),(1376,11363649245956354228269),(1377,11363757354887399489581),(1378,2535558722513401578514652368019492),(1379,1139530564975902900),(1380,6752323574879495544935),(1381,7969952794534355280005),(1382,990910679572750483),(1383,2793781),(1384,17114341559),(1385,8781668110260350771302),(1386,14020088505352483135548),(1387,118761685950662),(1388,100066363891861),(1389,2072685),(1390,8449433037409314996326),(1391,124259109585043),(1392,104465887043734),(1393,9335119975916029411356),(1394,14295670931),(1395,1139536614504374429),(1396,136904768659609),(1397,1031432078150107238),(1398,2089023),(1399,16980287645),(1400,125908175700131),(1401,7896030720147173081234),(1402,138554371711148),(1403,2150158270771006118235229424582662),(1404,217896187293811511616619069460),(1405,8707655931444423991429),(1406,16711868629),(1407,136352327770176),(1408,10957897434779428896790),(1409,1139536611417333862),(1410,8412440461270913384512),(1411,8376927351593282970459234346778646),(1412,139103590645933),(1413,16980418733),(1414,614070551762994123787824332920),(1415,7121258459103539544200),(1416,267413184328516435352175673356),(1417,12147957907),(1418,114852565098906732856778781),(1419,1116993324915392632),(1420,963870386017198229),(1421,990912329042010260),(1422,17114341563),(1423,125357278396474),(1424,12148048035),(1425,1148524020402372762),(1426,12148088995),(1427,3416421),(1428,2118819910629172311890762205905877417676972040),(1429,68917036616036404498440217),(1430,100616656674966),(1431,824256599149428880),(1432,1950114167948484653),(1433,99139628415845147576156228),(1434,869295345141883030),(1435,32519805371484503681167478438865655560670323720196),(1436,1396149973036736550),(1437,7969750132551123648656),(1438,267426182052135883570458206230),(1439,140203706032311),(1440,1031433178601300070),(1441,1387138925356941332),(1442,1697886199932551188),(1443,968389381894627481),(1444,299617156656059768576068075556),(1445,88521357598816),(1446,855784546461098086),(1447,1139538264443166822),(1448,16979435613),(1449,9408708772937214402707),(1450,732891939128613175295111102489),(1451,824256599686299750),(1452,8560320680630114459781),(1453,118211594076263),(1454,1008905833339944988),(1455,12580949703387970306068),(1456,1148510275164594279),(1457,294662374184427781890899476500),(1458,3726625148993387438105),(1459,3791264174277464075806113353142517223489970182),(1460,106115422937238),(1461,1044931881915932808),(1462,123159597514848),(1463,1139536614839287852),(1464,117110136406149),(1465,534854781218045729352788885649),(1466,140200283398294),(1467,2072669),(1468,76473007708270151458054197),(1469,255045572327589054522597621764),(1470,106115624198313),(1471,267425577441638605167442239513),(1472,824256599484997779),(1473,14631403592),(1474,9150314730021503279224),(1475,12886458432),(1476,93089465064845414636953620),(1477,5132066192780473028406737547730969),(1479,7221379650771543236786418746949652),(1480,2535603290470436162648534027829268),(1481,725165861937872960),(1482,9150611980239077974053),(1483,1607818055877279780),(1484,614067226774209781192432091256),(1485,84628054184644544429211665),(1486,2531770939358466645066208969165477395044197816290347368452),(1487,103370979460460491859222550),(1488,138555109113921),(1489,1387144423317872676),(1490,1139533861563924524),(1491,7047412931614827815060),(1492,125359560679527),(1493,10920940890739064381445),(1494,8560320698775009304709),(1495,1967574488935790530401647559155737),(1496,1139531116543770772),(1498,12550840484),(1499,869299193029795985),(1500,2072787),(1501,11363757328498919055396),(1502,106115422937242),(1503,11363577188362316185625),(1504,36573843362459620236214308),(1505,11363649242107258019859),(1506,9150269673679700271125),(1508,76773910826511002340950161),(1509,1144031956787470359),(1510,11437445230550093021225),(1511,968374537145335961),(1512,99135496273106796059893768),(1513,1387141124380270633),(1514,990910129816936596),(1515,119859250946199),(1516,12483649703),(1517,11437512782895236112425),(1518,8707786537483153735837),(1519,9334975845334053494932),(1520,1693419987257696329),(1521,13172114727718561136708),(1523,1387177408666705956),(1526,84628054328766330044620820),(1527,84627943648301887787311124),(1528,13208332683068834390054),(1529,16711868569),(1530,968378385771675801),(1532,250090185208498722006635028500),(1533,7221379649562506678158901750562836),(1534,766327098550569934307880594401600376949089653028676485124),(1535,102762421346442267177951261),(1536,13134568224771998818340),(1537,7969961829224420925593),(1538,13134568225872584286281),(1539,2924841),(1540,99516809453721),(1541,2109588490735310581555671108599816),(1542,2048741263435771121737145893683208),(1543,2048704128861886609078791503609881),(1544,118209782268051),(1545,1031423832416952468),(1546,125906229543081),(1549,8707786535833684967581),(1550,31133566367624708634288148),(1551,217895582757038166813528195080),(1552,17281748995341499385611522403012345864),(1553,11437373172956055093273),(1555,126035128777207018860814356),(1557,126033911292098154500366356),(1558,139101979648157),(1559,11363649243207575085076),(1560,1582191373794443236556237485244420),(1561,11363757329598632009764),(1562,12544339963460102823956),(1563,102763306790157805840179220),(1564,140200686051504),(1565,10330856773201741160456),(1566,267426484283635823224025587732),(1567,309517654655852345188011106340),(1568,7969952814327443783828),(1569,139102919499930),(1570,1387141124380139545),(1571,11437512780696078565398),(1572,30528587061584316181356564),(1573,981896881436475563),(1574,463926290647719977),(1575,10920927384338698674184),(1577,240186059508878591315727818760),(1579,1144052856702607413),(1580,227807566732857313112256561172),(1581,1785067465428562224547626051878920),(1582,106115624181929),(1584,125358956970084),(1585,2810185),(1586,160630559199384287956843076351652633583686),(1588,84628054247692739853574152),(1589,84628054391824420939399176),(1591,8117346601489669456017),(1592,20771662145633012960815346511126167597),(1594,139650124816537),(1596,92367097765928),(1597,17114292407),(1601,103367511405016791560798230),(1607,11363464595622852927529),(1608,1026913077574344741),(1609,309517654655852345188011122724),(1610,93701159931524692765458473),(1611,1026922973514604573),(1612,12544222867120810532893),(1613,12544200349672563974164),(1615,257507548283359593711190442004),(1617,9298113881829370470453),(1619,864780198695960673),(1621,1008889887535603797),(1622,130854770163776),(1623,123153423212629),(1624,1032473428561955796012945842181),(1625,140203706032315),(1626,837755300986986549),(1628,11363577187812694728733),(1629,67706524398985722551484512),(1630,106115691372688),(1631,972895730301067417),(1632,106115154411564),(1633,66498779274589997997834388),(1634,881506399244266231986502672420),(1635,8449410519962276364451),(1636,846786653983331405525146026057),(1638,779215655408902277),(1639,56221544649715656311455884),(1640,2152168930922727665052031237764877864583503880),(1641,1148524020133920928),(1642,131403183644834),(1643,57733070796056225020788876),(1644,17114259615),(1645,815240603533221972),(1646,9335038892430503157908),(1647,12147990675),(1648,1008905832870182952),(1649,9297974263098257735804),(1650,13134536690777708666916),(1651,11363577188362316300313),(1652,2695465),(1653,102762052371028396944367636),(1654,12581165904211053658148),(1656,742796666782169733297973993489),(1657,299612924825269208975067684905),(1658,89464347758918368374235141),(1659,103366957998189880329822233),(1660,10920801280799883427865),(1661,106114214789265),(1663,12953452607),(1664,108203214751036998446268454),(1665,1148524020402397338),(1667,107598235323386772274618404),(1669,138551350796352),(1671,12282405028),(1672,7822153659764220010642),(1673,139104864895004),(1675,136903627808966),(1676,9150616477794412150904),(1679,12483272762),(1680,119860459126838),(1681,1008892082800304153),(1684,7896030720147173081237),(1685,8539347583899462354334865852407816),(1686,107598382910851810972770345),(1687,8782736499143282399422232867840008),(1688,702618172557680668),(1689,109413689352324),(1690,30528955996465789566951449),(1693,2190757759251544668352068463411268),(1694,13134568225872584024105),(1695,11400556238304780255240),(1699,224496517633718386492145986908729745885438107503951876),(1700,17114341535),(1701,14227767359),(1702,1878033483763654697),(1704,105564995911839),(1705,12544222869320035377172),(1706,1603340298196131876),(1707,7822230220408129495172),(1708,136352395354232),(1709,136352394838070),(1710,9924807708507631837218),(1711,30528771542542449228791813),(1712,2190750330402161762012256058769428),(1713,17114194087),(1717,7221379648655221950065982755250196),(1718,7971868418978875625020946746196004),(1719,14610312254268725903426),(1720,99517413400709),(1721,1860053724232704050),(1723,31060032041904160473561125012703293039438213578768),(1724,12544182333624451440660),(1726,68310876637341842658328739),(1727,12282405012),(1728,8264956587270854148140),(1729,3088713),(1730,71334666952927559860641949),(1731,262469585527588075253608267780),(1732,7010586999660775391376),(1733,13134568226422339739683),(1734,105564659392553),(1735,819754096349077556),(1736,11363577188362718978073),(1737,954862638147510356),(1738,84628054184644544429195281),(1739,138553096503420),(1740,31058125321384038766863754439154514044222273798148),(1741,1148524020133937302),(1742,1148524020133961894),(1743,11437512782895235981337),(1744,10920940892388331905032),(1745,89464348029139843910148101),(1747,89464347821974261319671843),(1748,124259512541362),(1749,138549740183592),(1750,124259243802771),(1751,564532698138107373520033136656),(1753,8264956585624875040796),(1754,84628386437721347741392904),(1755,12544348970109601751108),(1756,11437445230550361497641),(1757,1338772745269375909803418336673796),(1758,1032473428561955796012945801221),(1759,125906229543085),(1760,120960977117331),(1761,3791270979592536053018604915250385118984011782),(1762,13134568228071808999492),(1763,84628054148616846921859080),(1764,8264956589474239889504),(1765,13134563722822712401961),(1767,14056833363716612964420),(1768,124259512262803),(1769,119686534117683002794442758),(1770,1042400220956592903248971210820),(1772,1139547059998621724),(1773,106114483224721),(1774,12544200349122673451028),(1775,1116992225403764856),(1776,30528956027997586175721480),(1777,100617461989524),(1778,99516809453715),(1779,6752301060730723270792),(1781,7969961814379738636420),(1782,125906229297196),(1783,532377692804023234221657227410),(1785,20771662155537440301522509057554415676),(1786,217903139613466025860607934472),(1789,107599010100150317097525289),(1790,37782658375505168960921608),(1791,103070334493106666562404422),(1792,12147916947),(1793,1764762774112797123438590556241924),(1794,1139532216055365696),(1795,9335097462318892875939),(1796,100617462005910),(1797,16980336797),(1798,9150544416351278243960),(1801,125906229469332),(1803,532377692804023234221120348306),(1806,128108406833255),(1807,11363649245956354187284),(1808,990910679572963476),(1810,119860459159610),(1811,990912328639078547),(1813,10920801290145732263961),(1814,2048741269480400219812491260272662),(1815,15495557789980689825824),(1816,16711983273),(1818,17281749012667219031494766579553607688),(1820,16980484301),(1822,15369412771),(1823,13171304057792448725017),(1824,16980410540),(1825,11400416626716331769881),(1827,25691961333322227715874838),(1829,10920801279150615986201),(1833,292182262422707962826025648148),(1834,2393542227302386202213211216969736),(1835,125906363785385),(1836,16980336853),(1837,11363649245956488470569),(1838,29319661241962540315353113),(1839,8707908163813708038348),(1840,6287752498754880331020211216056324),(1841,84628386370166254490329113),(1842,124825944802264998271008838),(1843,1022571721747150195846537592854),(1844,990910679707459780),(1845,19608344260406572436250161416688418884),(1846,99517749108905),(1847,89464347812967062064930824),(1850,106114684526745),(1851,99135717634043377827258376),(1852,8412688192243150135444),(1853,1031423831544315944),(1854,102762421292397422382063641),(1855,17114341551),(1858,107598382910851808959569961),(1859,982954919705807997295122317321),(1861,31133566489239492302782484),(1862,2150175607069896720337866078683142),(1863,7969817686545936883848),(1864,9335169524312118607992),(1865,138555109671036),(1866,13134644787616005259300),(1867,124258908332195),(1868,1026915278745280556),(1869,138555109081153),(1875,99135717674576323759620164),(1876,31435871731112846156939289),(1877,2048741264040418498981349084528648),(1879,1072082673599152034199323746312),(1881,17047486585),(1882,2150185509078721673959301611405318),(1883,107598235323386772274356229),(1884,954846687443263509),(1885,267426182052122370021991555097),(1886,17047224417),(1888,9335119974269178150956),(1890,972865490711134341),(1893,1135006073687089211),(1894,139104060399829),(1896,1603340847884836900),(1897,1603350193733672996),(1898,139103859155109),(1899,106115422937264),(1904,9297974255401676275756),(1905,240182432731419742480669843481),(1906,1008905833675956320),(1908,8412530538214551486492),(1909,89464975092337560468619289),(1910,1144013822497169554),(1913,138555109081185),(1915,1044930232648343685),(1916,1148518522240229545),(1918,564565947767651419570452988041),(1919,64382863798220936614838405),(1921,93091900251237576618647572),(1922,69219268129524795267235936),(1923,5131707151780667931433246002683945),(1925,534836342184368728903346888740),(1927,2924887),(1928,2535603290470288584192343247396889),(1930,11363577188362450542621),(1931,116561924366485),(1932,29319661241962540181110813),(1936,102762421346442267177754649),(1937,8560320674582800539781),(1938,1135028616427438108),(1940,1603338098971156525),(1941,968382783818195111),(1942,17047715961),(1944,106115422937254),(1945,102762421305909871135760404),(1949,13134568225872584187940),(1950,1117008714118381652),(1951,9187455946938645217366),(1952,17047715937),(1953,17047437516),(1954,3800421132487614603289),(1956,11437373172956055117849),(1958,2474746156628341608175289424560169),(1960,10920936398134553395236),(1961,76774906955189633609343124),(1962,9150616484391481917560),(1965,6899870508621260685452),(1967,84628386437713650757320721),(1968,1031423832416870548),(1969,93091900251240875354857492),(1971,8449599694786998206597),(1972,139102516592694),(1973,12550840468),(1974,2072781),(1975,1139532212296941592),(1976,15301681193),(1977,17047716088),(1978,1135028610454421532),(1980,1139541012483776675),(1981,1967574486820059665611604044750868),(1983,102816485187737),(1985,1135043460841013357),(1987,138551351017593),(1988,138550545686580),(1989,99517748977817),(1990,136352327770232),(1993,58032165966646245971009561),(1995,17047724245),(1996,1008905833943924764),(1997,1116958681775538200),(1998,1603346895064113193),(1999,13134568224772870971428),(2000,11400502217102437416980),(2005,139103590588621),(2006,15827702745755375796232),(2007,121510330343571),(2008,8264956585625143771232),(2010,99516809420947),(2011,139102986543277),(2012,123151275696153),(2013,1582208708279871308746537518120969),(2014,1139547059999383672),(2015,8265100700813488201824),(2016,10920936398135492943908),(2017,1144013822027309205),(2018,125358017388681),(2019,139654957080733),(2021,125908712857797),(2022,125906229297285),(2024,125906229338245),(2026,123159933714528),(2027,119861130395734),(2028,9371977406678926770308),(2029,2039897),(2030,56220954281838906400981132),(2031,1144052847911280685),(2032,1144052855360430133),(2033,17047724189),(2034,9335119974268373672000),(2037,1603406818917769252),(2039,100617462063273),(2040,23576857594766550171230217),(2042,99517144924204),(2044,8264983616569360810080),(2045,121510330073116),(2046,2393542236975084175330592359088136),(2047,9187455946936699248736),(2048,9297974253752610160668),(2050,1008923972261961824),(2054,11363577191111229612061),(2055,9150400309960637620344),(2056,1031440871222575148),(2058,7969754636150751002769),(2059,812120101274010199155186147398),(2061,11400574281844173340708),(2062,841825826218405933858657837069),(2064,1121522216329805864),(2068,11807064660817247338528),(2070,115460667695267),(2071,58035339221018021035573392),(2074,529870376669163829950157144080),(2075,963886876476629076),(2076,1603340847951945795),(2077,138552692973652),(2078,1008906380075917408),(2080,139652338999399),(2081,66498963701488990584733843),(2082,139102449279060),(2083,139102448680988),(2084,1139534405145436213),(2085,1144053408404865052),(2086,129661131472793214655168520),(2087,9335047913369357680668),(2090,9335119980317432447020),(2091,12544240881519320178708),(2092,11363577188362450542617),(2093,9297974253752878801020),(2096,10921017453581997228040),(2097,12544781312374891642900),(2098,12544231877068844466196),(2099,107599010100150317097787460),(2100,1031423832416788613),(2101,7859128216003466666008),(2103,99516809453652),(2104,103367511427536988922372166),(2105,2535558722513623088081568187097158),(2106,8265100711259184210016),(2109,18740564061042715864014870),(2111,9150544426797242687608),(2115,7896030721796440563864),(2116,16980287584),(2117,74960153085638142573183096),(2120,9298154421375527026716),(2121,12544200351321898524692),(2123,227807566732857313112659238932),(2124,17046937724)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x284a202c40513bd 0x1f4c3b28b8d9c96 0x3d44a8823d1686 0x38c45c58a129767) (w 0x25bc5858b2a9717 0x24242028b8b1766 0x29545b68a57146e 0x2cae4588950880b)) (q (w 0x293c22d86cf1e0e 0x2ddc4c84b8b9616 0x1b3c261499192de 0x2e2c4c88a4f1767) (w 0x15045218a1309d2 0x1c4c38a8bf30cae 0x29544ef8a57080a 0x3f02202cb6d146e))) (q (q (w 0x8f41f08c8f0f7a 0x17a402c875c9323 0x14bc14182b7038e 0x20b442d87650a56) (w 0x236c51287cd0fa6 0x26f23aec4790cc6 0x13a43ae89bd9746 0x2fcc2a08a431426)) (q (w 0x8f44c889ab0e2a 0x24240318a570e16 0x1ab47ea858500a2 0x1644224b8b867a) (w 0xadc0e380fd04fe 0x14bc14190931ea2 0x216c41487650a56 0x1f543e9875d105a)))) (q (q (q (w 0x11e44d589bd0f9a 0x284c1af84e91322 0x2fcc32b85411486 0xf8438587130e2a) (w 0x1c9c2cc8337047a 0x242471889511716 0x130c0318a5700a2 0x33945094059946e)) (q (w 0x9fe12487d3151e 0x9fc09089bd1355 0x9241f08a570e16 0x101452a8059149e) (w 0x415a02ccb6d146e 0x290c30284791bfe 0x22c45098a4f0cae 0x9fe718871317e6))) (q (q (w 0x1c9a141c45b1425 0x188434786ed20c6 0x284c22d86730c4a 0x1f543e98829151e) (w 0x1d7607d8245121a 0x1d744c8cb0b149d 0x24b407d827f12a2 0x242402c896f174a)) (q (w 0x18c202805114ae 0x1665b68a3714aa 0x2afa13fc13b006d 0x1016527896f0d3e) (w 0x3f523aec3791ff1 0x24b45c98bdf19ba 0x26ac5a180dd01f6 0x178a4dec42b15a2))))) (q (q (q (q (w 0x17040d88c6f0306 0x24b45c98bdf1faa 0xe1c4b780dd01f6 0x26f44e3835b17a6) (w 0x1caa0c1c42b0fae 0x32bc38743a5874a 0x295452b8183112a 0x19dc4848a3700c6)) (q (w 0x293a0c1c05914a6 0x60c122823d16de 0xfb470f418394aa 0xf5c47389c68bc7) (w 0x2afe65e843e937b 0x2dbe5298ad11d65 0x150432b82311781 0x1a40b982c90586))) (q (q (w 0x9e420884dd0382 0xfdc4c1839f024a 0x2f845094b8b80c6 0x2e2c21f81c1116e) (w 0x29d4550888d14ae 0x2dbc4d58f150f9a 0x271c07d89bd06b6 0x28dc73a88e7125a)) (q (w 0x352452b49bd94a6 0x60c4a889bd115a 0x2dba0c1c0591212 0xa0c19849bd80b2) (w 0x293c334814f111a 0x236c4fc8a2516f2 0x271c1ac855f00c6 0x53c33a8a128663)))) (q (q (q (w 0xcc482c8a75111a 0x26ac52b87350812 0x28dc0318a55137a 0x60e02c8a530306) (w 0x294a198c0a5078d 0x1660c1805912aa 0x60e1ad83d70705 0x1bea02ccb6d00b1)) (q (w 0x30c21c1c61506ea 0x78e0ad815703c6 0x12f24decad114ad 0x1be40e082070816) (w 0x10ec1a4887896df 0x2de676b8403177a 0x2dc24b2c9650e1d 0x2e2e57280171b92))) (q (q (w 0xe441cb83711b91 0x2a025d1c059131a 0x31c376860919d6 0x8c46e48d550c3e) (w 0x118446d89f9144a 0x295a5d2cb8f08c6 0xf6c1dd8aed95da 0x2a04001881f05a6)) (q (w 0x236c4fc8a250eb6 0x2a1c3f28cab00b2 0x24244458365111a 0x2f6417e4003946e) (w 0x8e44b78b0f0696 0xd9449f861f0006 0x163c08f8027005a 0xe3c4e3835706e2)))))) (q (q (q (q (q (w 0x11842318ba5176a 0xaa446d8a25171e 0x2e8c6d9819101ba 0x222c5c58a371956) (w 0x25944468b27150e 0x26ac38089090cd2 0x1644c68b25137a 0x2bec1b8811e8007)) (q (w 0x1a7c4b7834b1cda 0x6445c580030d1e 0x26345928ba31b66 0x33dc521400380b2) (w 0x120c4458537105a 0x19fc4b28a130b06 0xdc408f8f230cae 0xc5278c150df2))) (q (q (w 0x36cc0c8870b1212 0x2c945c58a371746 0x26ac3808059131a 0x4447d84003937a) (w 0xc1edc059131a 0x1644c68b251746 0xdac834400392aa 0x160e2fc86fa8a6f)) (q (w 0x26346bf84e507b5 0x26f44d5466980b2 0x25563958a54903f 0x3f324b2c3db1975) (w 0x2c4c71e801707b6 0x39024dec059131a 0x26f452a8afb85ca 0x25bc27289649747)))) (q (q (q (w 0x26345898ba312cb 0x2bb43d54ba380b2 0x2254550876b1b2a 0xd5c380814f1116) (w 0x9b43fc838f1356 0x5c0c880ef0032 0x27e451284e51f32 0x32ac33b8059131a)) (q (w 0x2e8c4848b6d146e 0x39825d2c00312a2 0x25ba576c50d15da 0xbdc52a4ba5974a) (w 0x278c5a44bbd92aa 0x5548498d55152e 0x1dac5438b271b2a 0x1c040a78895111a))) (q (q (w 0x3bc3b0846108c6 0xa0c3b04b498cee 0x36045de892d01de 0x19dc02c898d0462) (w 0x24245b68a371956 0xa0e00189511746 0x1b0454083110f11 0x8dc6cc87ab108a)) (q (w 0x28945a48cb11382 0x2a8444888db13f2 0x5546ca8b271116 0x30d484988950ed6) (w 0x2a1c28686ed0de2 0x19dc380814f111a 0x26ac49680dd1322 0xa0c6878de5072a))))) (q (q (q (q (w 0x25bc5d280c706e2 0x166452a8059131a 0x2db451b8cab12aa 0xc4a88ba31212) (w 0x271c18385d0846f 0x14345ce88451cc2 0x36540aa8da71036 0x2a843b587c1150e)) (q (w 0x53c4458895111a 0x236c4fc8a250e02 0x24b440f80ef05ca 0x166433b874913be) (w 0x2db451b8cab12aa 0x8dc19d8ba31212 0x31c008800312a2 0xbdc02c898d06e2))) (q (q (w 0x2bb2063c95514aa 0x1f045438d951036 0x22544468aa10ed6 0x26ac380814f1116) (w 0x2ef449687f901de 0x32ac11b833b018e 0x25542cc8ba31212 0x1644c68a250cee)) (q (w 0x2db451b800312a2 0x31e71f8c008007 0x2a7c13a8a650ff1 0x5561c783910066) (w 0x18b411bc26d0d71 0xdc43948f6d002e 0x29541c8839706de 0x130a141c059131a)))) (q (q (q (w 0x2a3c0d142f796b6 0x293c22d8513104e 0x47c06780d305ee 0x25542cc8033071a) (w 0x24b451b80ef0a82 0x15fc3898283177a 0x294c52a8059131a 0x24245b68a130006)) (q (w 0x2f6c6c581e28347 0x209c550876b151e 0x144c5b188211056 0xbde02d80ef08b6) (w 0x130c2418e1716b5 0x1a3c00c82f7149e 0x2cc4d58729023e 0x2ed468786f906e2))) (q (q (w 0x254414181a3071e 0x2ef449689f9144a 0x28dc2a089550b32 0x15fc38986571426) (w 0x1644c6890916da 0x68e0018a5314aa 0x209c5478adb1809 0x1a04527845b0a26)) (q (w 0x284c38981a30d06 0x16640018a5314aa 0x28dc077854112aa 0x2ef4496890916da) (w 0x68e0018a530e2a 0x2594141c24119c9 0x13a42858827151e 0x284c2a08a3708b6))))))) (q (q (q (q (q (q (w 0x293c52187151556 0x2c4c4de8bf312a2 0x25542cc81a31dca 0xc5298059131a) (w 0xe5c5d384228347 0x19a427283db118e 0xca402888b11212 0x1cd451b8a2f0e62)) (q (w 0x1cac7b68fd50b7a 0x295452b8059131a 0xc52981a313be 0x25bc5f1828280b3) (w 0x290c274854100b2 0x284c22d8a5517e6 0x277c02889090e2a 0x1660018a530346))) (q (q (w 0x28dc02c897312a1 0x293c0018a5314ae 0x268c52b405996da 0x16400181a394a6) (w 0x5a02cc7430007 0x10fa17bc36f06e2 0x44343814513de 0x2b842d1861b0536)) (q (w 0xdac6df8a57081e 0x1e046958e2e8537 0x348c1f58b2907ee 0xa6c4ef876d125a) (w 0x2544528805b0cce 0x40142a0814d0006 0xcd450984790ad6 0xa6e71885010e2a)))) (q (q (q (w 0x130a183c5190725 0x22c4454429b8536 0x1fc13682fc8623 0xcb419d886f12de) (w 0xe5c1188cd0871b 0x22dc171838d07b7 0xc34d8a5700b6 0x195c340895110ba)) (q (w 0xbdc4d590750622 0x1bdc1b5836d06de 0x1504001829b149e 0x12045098501066a) (w 0x41d41c843118ad6 0x189424286dc871b 0x9e432a86bd0482 0x1bbc37683a30a5e))) (q (q (w 0x20b459388751a5a 0x1edc3dc87bb1542 0x13944b7833b13da 0x32c4d58fff025e) (w 0x1a6c02d838d0c2a 0x53432b868112a2 0x1504001829b149e 0x12045098501066a)) (q (w 0x1c5438983110ad6 0xc465928b8a8537 0xe3c579822120e9 0x29441b58ae50722) (w 0x1c5414d856b029a 0xa6c18889508537 0xc462d78c708537 0x24b42d780ef0a25))))) (q (q (q (q (w 0x26ec42b882919c2 0x1504509869b08b6 0xa6c51b80030e2a 0x38c452743358c32) (w 0x25444588951066a 0x18941188bb4866b 0x1c2c6f983df139a 0x209c54786570b5e)) (q (w 0x1504509845b0a26 0xc2d787150e26 0xe3614d8a3701de 0x204424986db056d) (w 0x300442c88570f82 0x1504509845b00b6 0x8c419a866d0e2a 0xc34d838d16ba))) (q (q (w 0x10ea1c6c29b146e 0x1024591843910f2 0x295c4e688b706da 0x1c2c001838d0e36) (w 0xa6c51b805113be 0x88c1768cd4871b 0x102444084390e66 0x1c6c4e68223976a)) (q (w 0x1a9c34b42ed8e16 0x32c4509845b180a 0x13b43ed8a87164e 0x40f41b08f4d179a) (w 0x1cd41fb840f1356 0x27e451282230166 0xcd41c6865f11b6 0x295c17687150a82)))) (q (q (q (w 0xa6c51b805113be 0x33c00b438d8006 0x35fc68784a90066 0x293c71e83350552) (w 0x1a4c6bb4423871a 0x424c3928d9508ae 0x22743cb8bdb0a26 0x1ee43df8aa1150e)) (q (w 0xcb409582b50f6e 0x3bc1ef87371caa 0x4ae02d83610b5e 0x24b45ae8cdf1e09) (w 0x15040598a130256 0x295c38a822305da 0x26ac81e82850cc6 0xc5128e3d0846))) (q (q (w 0xa6c51b805113be 0x130c1c68a4f066a 0x24b2095c38d149e 0x1c943a185af1726) (w 0x326c521429b8006 0xcd638a8bf30a82 0xdbc1c6c9450a41 0x15e41c883970df2)) (q (w 0x6da211cb13022a 0x16bc450892d0536 0x116c6388dd50b32 0x1c5432b85411426) (w 0x2cc38d83dd0e26 0x293c4b7836d0d52 0x9cc136802f0722 0x108c51b80030222)))))) (q (q (q (q (q (w 0x144214dc12b1212 0x214c41488a115aa 0x116c339862510ae 0x16bc1f986a91426) (w 0x24b406e8a4f12de 0x3e2c1c88e3d09ca 0x8c414d82f7002e 0x3b944a88b130006)) (q (w 0x4ac4848423146e 0xe5c08882f68537 0x4ac484829b071e 0xa6e3b183888257) (w 0x1f641778181065d 0x1cec52942ef8dd6 0x12a639d800285ef 0xb74548871b138d))) (q (q (w 0x290c509892d0cd6 0x236c2a08573001a 0x1c640018a2513f2 0xfbc34088cd146e) (w 0xc35189df06b2 0x1bcc2818724801b 0x24b416e89c70e36 0x2aac7818a3701f6)) (q (w 0x214c54787d71142 0x343028ed310b2 0x277c1ac83ef00c6 0x293c12480030d46) (w 0xc3a1896f1c62 0x2aac2028a36801b 0x130c32b89fe85bb 0x2a3c16e80030e26)))) (q (q (q (w 0x2544647833b0fa6 0xc4b783ef001a 0x4082006c00305ee 0x2e344a842dd847a) (w 0x2eec3e987651c62 0x2424001835905ba 0x3b445c68b2a85bb 0x2b0c3e98765151e)) (q (w 0x294c16e8a4f0492 0x1a8c00689090952 0x361ac800312de 0xb7607d85af18b1) (w 0x217217bc1030a41 0xdcc20e440595a2 0x3420289aa8a33 0x294a006ca570006))) (q (q (w 0x1ef41c544058952 0x186e10390148ba3 0x1012334c3611001 0x344c684058256) (w 0x1a1e15283b0801b 0xfcc360c5af001d 0xb7236dc89d150e 0xddc5c046eb89d2)) (q (w 0x1cde03485e08de7 0x6c23b0c13716e9 0x3ebc0d8c21108d2 0x1bc3ae8017030a) (w 0x228c52b4017801a 0x1644ef800d0696 0x10e42048a568423 0x1644ef800d0696))))) (q (q (q (q (w 0x3b4c30182aa80b3 0x216c5478bf113ea 0x1f343e984ef09e2 0x181423c8ab10916) (w 0x242445880ed0cb2 0x236c3758a371556 0x84449683df144a 0x18c0018e31149e)) (q (w 0x294c095898d06b6 0x284c02c89c70952 0x144c5678ab088d3 0x28dc2d780fb08b6) (w 0xc2348a4315fa 0x1644e38211125a 0x38c4527812b131a 0x3f6c50984a914a6))) (q (q (w 0xaaa02cc4a914a6 0x84622d85110dda 0x18f440c83150515 0x181433089f51a02) (w 0xa540b08b348517 0x1a455f41618382 0xd341a2803688d3 0x12a623b904c8917)) (q (w 0xa6a301ccbd0871 0x2e4c20b429b987e 0x2e4c6ed892d13be 0x105e496800d13be) (w 0x2ac43ea88290669 0x28dc20b85af01f6 0x294c3a18405131a 0x2ff219ac0030e76)))) (q (q (q (w 0x16c503909306be 0x1b6436b8a131f72 0x2c5420bc6a10d26 0x28944fc88db0b5e) (w 0x3d438d805912a2 0x29f445087d51052 0xf6419a89091b22 0x28dc202898d0006)) (q (w 0x236c20b87248dd7 0x1644a88a2513f2 0x1f5441480f50e36 0x24246c88a7d1142) (w 0x263400183d9066a 0xe6a20bca37080a 0x368415a812702fe 0x90c02d855d02ae))) (q (q (w 0x1f9407a835b19f2 0x1f4c3b287d50f2e 0x1f3455080631b3e 0x7bc05886791b22) (w 0x105c2ce8a1317de 0x1c6c51289f911b6 0x1f543cb80f50e86 0x367c02c895117b6)) (q (w 0x1bac49688331356 0x2a84031885d001a 0xcd44848d910f9a 0x10144c6800307b2) (w 0x295a058ca57146e 0x217405889c7163a 0x154473b40b18006 0xac16d8cc282ff)))))))) (q (q (q (q (q (q (q (w 0x18740f888230342 0x3efc0018721002e 0x3417780b100de 0x6fc07681ee802f) (w 0x380c0ac852d02ae 0x117c67c83330682 0x139c79f854100b6 0x14945098e851b16)) (q (w 0x1e5c3b28a8f0a46 0x1f543e98599105a 0xf645f387250f9a 0x1d0c51289f911b6) (w 0x18c0588aab1212 0x1cec529812b131a 0x254433680030d36 0x2c744e3402b80b2))) (q (q (w 0x295c45287d717ce 0x294c095898d10ba 0x2a4a0dfc0030e76 0x2b4452843358e46) (w 0x2aac484805912a2 0x295c058873b14a6 0x345c1cdc00310ba 0x1cec0d144058906)) (q (w 0x1fac67c41a38006 0x1f047578f4917ce 0x213c42c8aa10fae 0x5a20bc35900b6) (w 0xac4e3840905e6 0x105c7428455037e 0x4bc75580ed125a 0x1a6c19a8a2511b6)))) (q (q (q (w 0x68c52782450cda 0x284c02d812b131a 0x1534521805912a2 0x1cec5298aab1212) (w 0xc42e8a570162 0xcb40ec8cd2802f 0x3b4015cdfd183e 0x26ac419892d07e2)) (q (w 0x914006854d002e 0x4ac4c681a3149e 0x1644a88a1300b6 0x1cec5298aab1212) (w 0xc42e8a570162 0x2c439d8a5315fa 0x91401540178006 0xfc402d867d149e))) (q (q (w 0x15044968a130736 0x1c54419871315fa 0x263402c8951001a 0x294c55589090256) (w 0x217452b80b10e76 0x3600b80dd0006 0x39a43f585991565 0x54c2a0854d037a)) (q (w 0x117c3d58c311d56 0x362c140834108aa 0x2a3c3a98cf91d0a 0x1f4c55087970eca) (w 0x91461787cd0faa 0x28944fc88db0d36 0xd6400b80dd00c6 0x4ac4c6800d1356))))) (q (q (q (q (w 0x2544509805b0cf2 0x294c555890900b2 0x3600180b10e76 0x294c00684c3149d) (w 0x294a006c0030e76 0xc058873b080a 0x133431e4003801a 0xfb4560400d8992)) (q (w 0xae5178a30802f 0x216c29586ed0019 0x199c2488809105a 0x132c26484c700b6) (w 0x197422d8e6a801b 0x133426484c70c0a 0x15ec3a0800280b3 0x4ae2748c648163))) (q (q (w 0x54e3a590490005 0x68e3e9881d0db9 0x1c3a0dec64b0761 0x159c02d84911b06) (w 0x1cec51641bf8cf6 0x4c00587ec85e7 0xe6e2de8335802a 0xa1d8c7472111)) (q (w 0x15d40014205840a 0x105e2b78002880b 0xa266c57b0005 0x173400144e78aee) (w 0x80e10180028a57 0xa0ffc1ff0005 0x1724001452d8b8e 0x15be2e580028a9b)))) (q (q (q (w 0xa2bac5c30005 0x17d400144e189c2 0x15c62b880028aef 0xa2b4c5690005) (w 0x17dc001420b8416 0x16de2db80028af7 0xa2dcc5b90005 0x7e400145bb8b76)) (q (w 0x7ce0f9800283f3 0xa106c20d0005 0x180400142098412 0x171e2fd80028b87) (w 0xa2e4c5fd0005 0x17b42ed40038bfe 0x138e2f684e28b97 0x175a2bfc5ed0afd))) (q (q (w 0x17b42ec45cd8bda 0x17662f685dc8baf 0x83a10ac5ed0429 0x17b42be420f8bda) (w 0x176e2e2904e8afb 0x1032090c3e10241 0x1a7c55c440d840e 0x7ae2b181ea8bbb)) (q (w 0x3322109c7030425 0x1046dd45ed8e06 0x17de3338b548beb 0x2b1216ec3f105b9) (w 0x1c143c545fb847a 0x15342dc83348bfb 0x34ea19ac7470e56 0x1324263848d0dda)))))) (q (q (q (q (q (w 0x130c6d745ff88b6 0x287c33c8fdb0bfe 0x1ca44a4868f0736 0x3db439585991162) (w 0x12540498091011e 0xe6e5068499092e 0xcd61cd83351451 0x1d2c1cdc4050e29)) (q (w 0x1324263812a8bff 0xac19a412b8996 0x25247188dae8057 0x132e2668714866b) (w 0x1c52300c54d0e59 0xca41844667882e 0x1c8e01582f28dd7 0x1d04391839b1451))) (q (q (w 0x1c52391c02b145a 0x3448180b18162 0x367ed802b145a 0x130c32b812b144d) (w 0x1c8c50f8fdb0e26 0x16400683348e5b 0x24c048808f0e5a 0x3f6c24c8497092a)) (q (w 0x105a006c723143e 0x28b438a80598e82 0x1c0c00643358056 0x19f419a8a0d1446) (w 0x1a6c69d400d8e26 0x131c095845b0dc2 0x28b43918a1f0992 0x16481a412b8056)))) (q (q (q (w 0x345138a0d0256 0x1c5438985410cae 0x12540498091011e 0xac5168499092e) (w 0x341798a28801b 0x7e401b400d8056 0x23d402889628057 0x1d0c1d2891080b3)) (q (w 0x4140868051110a 0xb6401b408f822e 0x45c1d2887e8123 0x2c9443f4093820a) (w 0x4ae0478105022e 0x2466a880c10121 0x6ac2c8902d0605 0xc1404883028357))) (q (q (w 0x165437d4091834e 0x1e8c5438c3685e7 0x13a41fb8c230fb6 0xc0e4db899b06c2) (w 0x75c01b829d1af9 0xbcc0d980810606 0x17f40d586150122 0x51c1b0812f0d6a)) (q (w 0x64406e8d0f1336 0xdbc12d810d11fa 0x13a4293849f1282 0x278404989e70e36) (w 0x45c43f806f136e 0xb645394093820a 0x69c0f98203006e 0x20426785c8828f))))) (q (q (q (q (w 0x16ec0a382f30366 0x184c57389e70e82 0x21fc1b7825b0126 0x24e24f8105022e) (w 0x45c43f836f1b51 0x6920a3c9dd020a 0x18545d485970d6a 0x21fc12d81470c26)) (q (w 0x13e424f8105022e 0x16ec39589dd0b76 0x51c1d28d0a828f 0x24c082811710fe) (w 0x1abc2388cac8127 0x80c01b82d905fa 0x45c43f825b03e6 0x342a0a3c1a7020a))) (q (q (w 0x96c0a380911fca 0x24c082811710fe 0x51e2b789d88123 0x6966a8818f0365) (w 0x69e00a84b50b91 0x546c280870349 0x24c0a381a700de 0x41408b887f0122)) (q (w 0x21fc1d289e70e82 0x23c0958105022e 0x27a047c10d00b2 0x24619d823d1c86) (w 0x33e2049c0a113dd 0x156c387412b8f72 0x69611082a4828f 0x53a0d3cbc51479)))) (q (q (q (w 0x2a620d5c0f5168a 0x3461841d7801a 0xa760068b7a8443 0x206216cc00d0ebd) (w 0x345054303801a 0xe96006877e866b 0x205a24ac00d0f05 0x343a74497801a)) (q (w 0x126e006849a8933 0x35b2263c00d1a8d 0x342d944c9801a 0x16ce0068af68b2b) (w 0x7ba2fec00d0f55 0x346e941ef801a 0x1b860068e028d6b 0x1002391c00d1b85))) (q (q (w 0x342f34401801a 0x1cb60068d868bcf 0x2a5a3a7c00d0ed1 0x3475a475d801a) (w 0x1da6006893e8ebf 0x3eea3b6c00d1fe1 0x34540477f801a 0x1a5e00686968f03)) (q (w 0x35ba3c1c00d13c5 0x3400e4789801a 0x1e2e0068b36803b 0x2723d1c00d14c5) (w 0x345b3409d801a 0x78e00681e28f57 0x1432006c00d0515 0x2762145c4e90a8a))))))) (q (q (q (q (q (q (w 0x2b40f747bd8a9a 0x308c23a85e507fa 0x1f345508d9f0bde 0x2b6031835b070a) (w 0xc0a1fec4050e21 0x1bea23ac4650ffa 0x33a444b45e586d6 0x132a388ccf90bdf)) (q (w 0x1b6c09547eb8e96 0x24607680908db7 0x39e40ba89a91881 0x4540b747ed822a) (w 0x20062dc875882df 0x1caa0d8c1890361 0x105c24045db8bb6 0x328c1f19046902f))) (q (q (w 0x133438c481993b6 0x206e38d8ab48e33 0xa9240fca17141d 0x1d4a411c3b706ea) (w 0x20ce1ac80631602 0x200240fc417103d 0x1cd2400c72b1eda 0x3db43ac48458b7e)) (q (w 0x83401b485d947e 0x1d2c2dc487983f2 0x276c51f885d0e56 0x88c4ed87430446) (w 0x22062dc872a90bb 0x1cc242ec85d1481 0x2c4c43b489d8612 0x1d0410648c79ae2)))) (q (q (q (w 0x10e42208a4109ba 0x276c1b8838f05f6 0x22dc01b48cd8e86 0x1d0440f820d03f2) (w 0x29040b38815129a 0x9b468789a70e2a 0x231c48288cd10ee 0x276c39d8a3d09ca)) (q (w 0x107c18448c78e86 0x1c4c51e441f8e62 0x1d6439585b90e8e 0x23364638a3f0d66) (w 0x205420886af199d 0x9b41b8887691b7 0x191405a88db0df6 0x205436784dd09ca))) (q (q (w 0x29044ed87350e62 0x16442dc885d0e96 0x28fc35987590e56 0x59a42ec8cd118e) (w 0x1f6421c41679fde 0x662463c40f19b2 0x10e2466c85d0e52 0x7e410687d909ba)) (q (w 0x205451f87411207 0x23344ed8a410e52 0x199439a48cd90ba 0x28fc4668e409213) (w 0x10ec0fc88ac925b 0x200451f493f8872 0x5f43c048018e76 0x1d1c400494982f6))))) (q (q (q (q (w 0x32f4106800492a3 0x259626a800292ab 0x10e421d80a31159 0x364c48240a386da) (w 0x13324b7ca4107a2 0x1fac51e49738e96 0x2c9c3dd87a2931b 0x1fbc3f887f31542)) (q (w 0x16fc21989a7014e 0x79439a83f70832 0xcf434f89f107ce 0x28fa20cc66d12d6) (w 0x10643a1874b0bb6 0x25344c68905119a 0x263220cca4112de 0x38740de443392a2))) (q (q (w 0x1ccc4d3836b0e26 0x24141e883f707f2 0x10644e18a410866 0x6f651c8951147a) (w 0x7a40f281df0e9d 0xb3c22f81bd181e 0xba417584ab0c4a 0x38ac3dc87c5164e)) (q (w 0xcf434f88d3141e 0x90420c89c3079e 0x28e433688cd12d6 0x254452083d1129a) (w 0x179a0dec433120a 0x2ae05584850dc2 0x2a5424b81290b0d 0x1b74362886d10d6)))) (q (q (q (w 0xb3c22f86ed0156 0x18946fd8dcb1b16 0xba417584ab1f3a 0x1f1459381c510ea) (w 0x1edc3dc87bb105a 0x33e412083dd0d3e 0x27c415482411c3a 0x283c32b8a3911a6)) (q (w 0x15c6cf83a48157 0x41c40bf800d092e 0x1b4c36182d120e6 0x1a3431e82e90e4a) (w 0x216c3e588111142 0x215c4298aa1105a 0x1a7c79d884f10b2 0x3623c860507ba))) (q (q (w 0xb0c16c81b91159 0x1e2a0dcc04d00ae 0x3abc3ee88590d1a 0x77e1b086051b3e) (w 0x137c5cf8c6302fd 0x6e40ef82d90bd2 0x13bc2788a951082 0x4bc14482790f4a)) (q (w 0x234c4f883611d52 0x288450784790c0a 0x6e6118824b0472 0x25344589037001a) (w 0x25ac46989f10156 0x15041768a39119a 0x241450787130cae 0x199c51a8715099a)))))) (q (q (q (q (q (w 0x6f44ed8951147a 0x23340dc896a801b 0x1c4c32b854105da 0x1c542668a35120a) (w 0x2ae33388b1206e 0x3cec42786d51cc9 0x181481b84790156 0x3419d894d1162)) (q (w 0x28e434f8667146a 0x6f44ed87130cae 0x23344b58951147a 0x270a006c741141e) (w 0x6f44ed800d0446 0xa006c92d1482 0x6e62e380ab8966 0x2b820dec5990b91))) (q (q (w 0x97c6f1815f083e 0x38c429b8ac910ee 0x34389867d0e2a 0x9e4369864283bf) (w 0x40dc694847902fe 0x378c3a58417146a 0x34bc432881306d6 0x253419d890500b6)) (q (w 0x79461d417f8a82 0x337c4828929133a 0xadc43b87bf0f2e 0x5fc118825f04e6) (w 0x29040ef890500b6 0x1c542a0867d0cae 0x25ac718894d0676 0x343898a0f119a)))) (q (q (q (w 0x38f466d417f947a 0x103c19341df9afe 0x378c5b08d1083d3 0x168c0f481a5054a) (w 0x38c433e8a41081e 0x69600681df0e26 0x29046f1815f1b35 0x14dc564887704be)) (q (w 0x19f40bf89db034a 0xdac71887130e2a 0x320bfca3d001a 0x38c400641a59c7a) (w 0x352c1cf41df947a 0x283c3f187b71542 0x25ac19d88ef06c2 0x28f42618285119a))) (q (q (w 0x269c0ef894d001a 0x340c52041df82fe 0xe44139887701a2 0x77c4e1836d176a) (w 0x21da068c00d034a 0x24140efcb131fa2 0x34600681a501a2 0x25cc482874b103d)) (q (w 0x38c44a684c30e2a 0x5fc4d3800d147a 0x27ea006c0d113b6 0x38f40ef40d1902e) (w 0x6963a3800c82ff 0x6960d288010019 0x2b720efc203006d 0x212a09cc139026e))))) (q (q (q (q (w 0xe5a11cc10b01fe 0x337c5928eed0796 0x16bc3958a6a8497 0x24dc07785130b32) (w 0x244c543824b8496 0x92c489428998ea 0x33dc526424b98ea 0x29a433388b1143a)) (q (w 0x31d448989b50e76 0xa963a08289105e 0x2872176c851111d 0xbb453488b1180a) (w 0xa2444687290d1e 0x29ac1258827151e 0x116c50e424b854a 0x1094535424b8496))) (q (q (w 0x29a4144c73b0e8e 0x92c52f82a59c62 0x157c38a8a688497 0x244c12582ed8a82) (w 0x1d04202424b98ea 0x2dc442543278e2a 0x2b945928eed07f3 0x92e1258a410833)) (q (w 0x33c5ab86170df5 0x343c3fc8d7f01a6 0xdac63a84191cae 0x92c4f4883d0496) (w 0x29a220cc7490497 0x14452084190bfe 0x92e63a89130496 0x311a20cc0551551)))) (q (q (q (w 0x2b94425441f80c6 0x19f42fc8650884b 0x161e1238cf4890b 0x16ea2f3c7410add) (w 0x29ac2f38f430e82 0x1acc7a045e79f8e 0x8140d081891e86 0x179c1778f530792)) (q (w 0x12d406280368343 0x1304013830505b6 0x6140c0884b0066 0x21e03780870366) (w 0x20404187df0661 0x21c7a18189065e 0x179c17781a1033e 0x128c32386fa810f))) (q (q (w 0xb0c1658bb90782 0x29405a80bb05fa 0x280c1a58b7918ba 0x6163b18e5a814b) (w 0x3ada0c4cdb50eb9 0x3e607c846320ca 0x37c0ac81db0eb9 0x67e13e81e3066a)) (q (w 0x337c1e58fcd1095 0x1b1436e41a19c7a 0x90c0788b4283c7 0xbbe1b88dac8487) (w 0x3f844e88087126d 0xcbe39083d907e2 0x9043fd8c070bed 0x13a423c848c8663))))))))) (q (q (q (q (q (q (q (q (w 0xf2624c876e8783 0x246a246c8b70381 0x10e221ac97b086a 0x144aa81f9115a) (w 0x13062fc8632896b 0x7022f3c2930941 0x14ac39543498692 0x2f7405f902e8bd3)) (q (w 0x2c35880971836 0x11b4041803909fe 0x8f433d8bc0812f 0x16fc194888889ff) (w 0x17de39887350cca 0xda228c4f708a1 0x2b5a30bc2091696 0x58423446338ad2))) (q (q (w 0x1d1c53444698586 0x1b9421f820b0c8f 0x28f2328c64d0d02 0x1e4c32846c589ce) (w 0x238c09d813f006e 0x19464058cbd0dee 0x103c36646d3976e 0x26c14c88dd0da6)) (q (w 0x2d1a369c6f70ca2 0x4fc0b580331a66 0x194410386f90da6 0x114c36688dc8da7) (w 0x1384291857c88a7 0x3dca36ac6f50966 0x1ae427185770e4e 0x4e414c88dd0daa)))) (q (q (q (w 0x81c0ba864d0d02 0x24cc07d87f68aef 0x296c5248a3d12ea 0x15da326c9931432) (w 0xbc13188d50d9a 0x1b944a284530066 0x4dc32882070136 0x2f3c5a6840f076a)) (q (w 0x2b4a229c2990da6 0x103c22986150d9a 0xa643698b4d179e 0x202a229c6510136) (w 0x114c03482c111d6 0xa6437284690dca 0x11a61ea8c1c88a7 0x26522bbce0d1479))) (q (q (w 0x3a3c45646518e82 0xd240b046b9887e 0x1d1c2b84161800a 0x293474583428d9b) (w 0x1c4a1a1c0dd08a6 0x48a369ccd3057e 0x48e1da8e0906ee 0x48c13c83431481)) (q (w 0x7043698b2d0472 0x5ac0b08033166a 0xeda091cb350382 0x58415c8069197a) (w 0x8e42bc81228473 0x2c5c6cd8a688247 0x8e40b580330246 0x5cc0b08b350382))))) (q (q (q (q (w 0x48e59a81c10472 0x1c54441825909b1 0xcc091813708a6 0x1ae41d682c902c2) (w 0x5d4091813b115a 0x12742ec851c8573 0x3c2c51e43438942 0x1c5c58b84bc875b)) (q (w 0xa403482c1197a 0xeb452d43b582c2 0x2c5c4a2826b0a42 0x114c52484bd1076) (w 0x2dbc09b81610462 0x81c65e812302ba 0x57638a83b50572 0x4ec4568cd31499))) (q (q (w 0x81e0ae8a6f0246 0x3c3c302865d1a0d 0x297c52084791906 0x4940b08231040e) (w 0x334c82085790a82 0x5745378453115a 0x3f62103c1230276 0x584669820704d6)) (q (w 0x29bc09d88ad026e 0x2a92103c12302ba 0x136434f82c504f2 0x8c4229826312ea) (w 0x296c524813b115a 0x48c09b81611a32 0x13645b5426b840e 0x81c68c826b1106)))) (q (q (q (w 0x4ec456815d02ca 0x5842298123026e 0x15cc01981408247 0x2cb40e0817302d6) (w 0x48c09f8b350472 0x48e0b084530906 0x5aa0a0c35b1711 0x28620aecb350382)) (q (w 0x30e450e42078246 0x57409d88ad0246 0x32620aec1610066 0x2d4c50e426b9042) (w 0x287215cc12306ee 0xae441b883b081e 0x1c5a091c12302ba 0x584160823902ca))) (q (q (w 0x5d2091c2070246 0x1e920aec20b09ce 0x34ea0b0c71f09de 0x29020b2c4590d56) (w 0xd6c234420795a2 0x1d1c10580048473 0x1d244eb40058246 0xd146f342b9800a)) (q (w 0x446088868a8583 0xb1626c8317198d 0x17d437882191781 0x2c1c733852f062a) (w 0xe1407b882d0dfa 0x111c29786f109e2 0x222c44a882d0fae 0x1bf423c854f0426)))))) (q (q (q (q (q (w 0x143f589dc8427 0x141dc42199492 0x1b344f242198432 0x4fc5ad43178ae6) (w 0x864608829909f6 0x1be42418c02868b 0xeb609f8bf511c6 0xdc104871511ad)) (q (w 0xeb436f81cf052a 0xd1443f806702e6 0x1410c813f165a 0xd140028316868b) (w 0x120c79543178432 0x4fc47183b717ea 0xe9c59743458432 0x4fc76286df0412))) (q (q (w 0x4fe10c8571068a 0xd16034820902e5 0x2f3c14c8483197d 0x8642b8813f1bd6) (w 0x4fc3a58316827f 0x1d2c26581ec827f 0xc5e26c8ef68433 0x3c2c74582311371)) (q (w 0x3741a6813f0572 0x84c15c43a782ea 0xe9c4d7886707c6 0xc5c43088830cb6) (w 0x4fc1cc82a90e2a 0x5d404c82550432 0x84e1a28137024a 0x127425086810095)))) (q (q (q (w 0x84c14c8ccd0592 0x4dc04c8255069a 0x167c1e4404b868a 0x12441458d7900ba) (w 0x2c1c26a88091042 0x11e42a286bf018a 0x218c00c807f1266 0x220c5c28a1909d2)) (q (w 0x1d245008e0d147a 0xb2c13c86570d06 0x12c13281390586 0x5d4092813701ba) (w 0x4fc0a682a9068a 0xd34053821900c6 0x2cca025c09904aa 0x1fc03280c508aa))) (q (q (w 0xd3409b815f1106 0x1762a0809904aa 0x167c14e89490199 0x143c1458d7908ba) (w 0x2e6406e89cd1266 0x183402e816b16ea 0x208440786410dde 0x20d441886bf1012)) (q (w 0x9546418863160e 0x239450085410132 0x198409f847909d2 0xd3413282c304f2) (w 0x16bc5848a6680cb 0x412840c58b32 0xb643c687ad026a 0x50430686c3092a))))) (q (q (q (q (w 0x216c3eb86410c86 0xa2c0e388211056 0x273449980c51ca6 0x5ac5ba8b9901ba) (w 0x198413c8065024a 0xaa430c82650586 0xb94031814d0732 0x26412a834d014e)) (q (w 0x139c51e88e50a82 0x286409f847914d2 0x3747454001899a 0x4dc379816b04f2) (w 0x418b8a5b1106 0x28f404c8255027e 0x62668a1909ce 0x414c86f31619))) (q (q (w 0x8640258749099a 0xedc3c9827e8003 0x149c2f086650dee 0x220a025c299027e) (w 0x95416082630996 0x19609b813b006e 0x1334062c90914d1 0x43a4806502e6)) (q (w 0x1994379884a8003 0xa5412a80651b12 0x1d2401b82c104c6 0x600082091696) (w 0x1722032c5f90bc9 0x2c342f041358b72 0x4e600883750522 0x40b581130af9)))) (q (q (q (w 0xdc1b5813b1d1e 0xb0409f85270bc2 0x202209dc06704c6 0x5ac092805d160e) (w 0x195c0338acb1c1a 0x11e42938a9d1dee 0x9ac499405d827e 0x5d40928b85160e)) (q (w 0x17451e857d02e6 0x19c10c80010ac2 0x4ec77b86570902 0x2a7409189e514d2) (w 0x286409f84790a4e 0x17455e868a80bb 0x4ec58682790532 0x19c09189e514d2))) (q (q (w 0x1cdc09c405d9106 0x209cca6906ea 0x5cc08081030afa 0x4dc2f0806902d6) (w 0x4fc293805d06ee 0x4e409189e514d2 0x1763a582088003 0x29a41bb85e10002)) (q (w 0x4064ab812313ca 0x185c081c1230f31 0x220c03382630582 0x255c09c80010202) (w 0x4062cc85c68003 0x26e04d889d14d1 0x21209cc10312ad 0x864124864d0ade))))))) (q (q (q (q (q (q (w 0x30428081390222 0x2d0452d80670586 0x4240800b12ea 0x14640c7813f0a4e) (w 0x2794534809b0532 0x1c04c89570246 0x28f42bb8efe810b 0x2dc004800b010a)) (q (w 0x19c04d82990586 0x1d2c273408592ae 0x279451e8acb0273 0x374624413b8246) (w 0x11bc08880390432 0x21424f813b0a02 0xb0c52d80c1016e 0x279404d82991682))) (q (q (w 0x286403389750246 0x4fc29380010902 0x2714364403992ae 0x286452d84d90d3e) (w 0xe601c80c4810b 0x15dc09b813902e1 0x178403482911106 0x48c4f28a69162e)) (q (w 0x185410e409b947a 0x30416282c28183 0x14642f08069058e 0x1bcc4418a691df2) (w 0x107204dcb170136 0x2c5c53487612116 0x1a430c8084818b 0x26c5348b170bc2)))) (q (q (q (w 0x3a42042c13f12ea 0x1d2c39587290b72 0x26e52d874314ce 0x21609189e5010a) (w 0xa6437980c11105 0x2c5c77c80c5010a 0x44ab8a690072 0x2162f8864c8073)) (q (w 0x172439384e1080d 0x82411880850a56 0x27943a18a670e96 0x4fc29385e11a32) (w 0x1b12042c12314d2 0x150434f8b3d0e96 0x1742f040c19432 0x31609189e514d2))) (q (q (w 0x40c2738cd70c99 0x5d409280c1169a 0xbc01980c502d6 0x346452d80851106) (w 0x8c409f852703ee 0x1a400089750072 0x48c4f28a690bc2 0x1740b5408592ae)) (q (w 0x1c30c8277157a 0x21404d8011026e 0xe453485e100d2 0x44ab812313ca) (w 0x214c26a879c800f 0xafc2ee86bd11aa 0x3042948a3d11ba 0xeac1d484e70cd6))))) (q (q (q (q (w 0x5d450c8481024a 0x4fc293820902d6 0xdac10c86f7067a 0xbc033812313ca) (w 0x296c34f8b170066 0x17608183771a32 0x28f42a0852d11a1 0x39407480c91266)) (q (w 0x286455284790bea 0xba416782d10e96 0x213c42c882d0f96 0x1740258f290472) (w 0x640318a5b0d3e 0xdd458b82191a32 0x1c37c836b06ee 0xe6450089cd079e))) (q (q (w 0x279419e8a69027e 0x44ba89570246 0x2862003c0390462 0xa6452d869f154a) (w 0x1d8420e8d1904f2 0xe4118800706e6 0x25d44ab8a69027e 0x3ec5af40018002)) (q (w 0x67453440079932 0x12e17985968073 0x1f4c4148a8f171d 0xe44f2405d8faa) (w 0x6000890f1ab2 0xe62a486a91e21 0x28aa033c20d087d 0x10fa034c5b90a9a)))) (q (q (q (w 0x25d2015c0670056 0x2d4469d40679162 0x132c3a08976810b 0x25d204dc8f512ea) (w 0x3902060c8f50996 0x25d404d89791766 0x258c3a580c08137 0xe6c4b5409b8136)) (q (w 0x25d404d814d00b2 0x1b1c2028aae80b3 0x30615485271e8a 0x814220832d07b5) (w 0x37d406e80ef122e 0x3164ae84e9025e 0x257448b82f11afd 0x30041188d0e8193))) (q (q (w 0x32431f8827151e 0x257c3898e1d0196 0x16c5b2895d018a 0x16404d814d0552) (w 0x3a6420b896d0a82 0x259c335840512d6 0x3264b8869b12ea 0x3aec06e8d7f12b9)) (q (w 0x26c45886d101d3 0x10144b584e912ce 0x40e4ba841712da 0x257c0978b3d1161) (w 0x1a6c06489390206 0x259c2a0809b12e2 0x105c4b6840512d6 0x25d471880c992ea)))))) (q (q (q (q (q (w 0x3d14660895e8207 0x32426181031272 0x26c20b896d12ce 0x25d438a897500b2) (w 0x40e38a89748193 0x2cf449c8e3112e1 0x150404d812f1e8a 0x25ac4b3841712da)) (q (w 0x1a3c4ba8103080a 0x25dc44090548223 0x3a461e41238192 0x195c09189710c0a) (w 0x26c088895f0e26 0x10144b584e912ce 0x25d4081841712da 0x3244bb87290d1e))) (q (q (w 0x324394897681d3 0x48e1b581548223 0x1cac062852b12be 0x3a643398b6512ba) (w 0x259c02d814d12e2 0x3a403389390136 0x1a3c064897700b2 0x105c4b685410222)) (q (w 0x25d4081840512d6 0x1664ba80e90986 0x25e2033ced51a1d 0x39044ba84c30d9e) (w 0x169c0778de08137 0x258c3a58058818b 0xa1420f409b8136 0x38419a8eaa8193)))) (q (q (q (w 0x1d0402c40e98eba 0x1d7202cc09b12ee 0x2d0c159834101c2 0x1f0402d86790e22) (w 0x225c40987d70486 0x40e2dc89688137 0x162088c5691cd1 0xe3209bc9770e76)) (q (w 0x10e209cc4f308d6 0x30c2e4413b8632 0x13b48338696827f 0x1aec31c41558dda) (w 0x184c74b415f8bf2 0x1663a3805882e3 0x67a0c7c7b305b1 0x2f6c1d181ef01d6))) (q (q (w 0x222c55083611b3e 0x22543b5815902ae 0x67e08a852482af 0x1194011801f02b5) (w 0x56e1fd83a08047 0x71e27985690a3d 0x1ca439584bf0205 0x2a6a02cc13700b2)) (q (w 0x15a429c41038692 0x924312413789e6 0x7de00089b083df 0x4112103c207134d) (w 0x2cc442c420995de 0x866031884c8427 0x1ef20efc1f303bd 0x4b42d941f38b72))))) (q (q (q (q (w 0x11e42f6853109de 0x2a5409982d8825b 0x1d542c585ec843b 0x178a128c82d09de) (w 0x3e5c2bf425581da 0x12d43a38a690e2a 0x2902135c00515a2 0x29a450e8afd1e42)) (q (w 0x29d4414888d1196 0x3b403183850faa 0x12d452f8659132e 0x9ac1ad80051226) (w 0x265c41e893707ae 0x2de456889d10496 0x38c43a3800084d7 0x9ae25a82a904d6))) (q (q (w 0x1caa13bcc45192d 0x104c456427f8ba6 0xf02148c43b0882 0x1964302845b010a) (w 0x1b3c49b408588f2 0x82c21d42959162 0x75418d80368533 0x75621d84410852)) (q (w 0xa440e0841116f9 0xa762a1850a8523 0x261a15cc41b0789 0x1c9215fc54d0b72) (w 0x1cac4ca42c18202 0x262215fc995057e 0xb164bf80510bfe 0x3eac3478ecd130d)))) (q (q (q (w 0x17e433e864e858f 0x2cfc4bd8f450593 0xb1416386dd0d7a 0x12044c5867909b6) (w 0x3252163c6510ad6 0xa143f187b71542 0x25f459f897b06c2 0xad2178c2c51966)) (q (w 0xb2413c84770bde 0x16c33c82f1090a 0x19f45a78e5e8593 0x39fc18442f18bf2) (w 0x1d04347899505e2 0xb1c16486bd0dba 0xb1e33c82c509b6 0x25f2164cad112f5))) (q (q (w 0x103c204897b1b72 0x2a84162873507ee 0xb1e26182c710e2 0x26243a0853b1329) (w 0x2034249845b05e3 0x19e426d854110ea 0xb1e163898f00b6 0xbce3a087a71329)) (q (w 0xb1e163867909b6 0x1d046028adb1329 0x1164746812c862f 0x3a9c4fa863d062a) (w 0x11e43818bf100ae 0x26241e9898b1cee 0x216c593880d062e 0x21c44398875105a)))))))) (q (q (q (q (q (q (w 0x196426d8981116a 0x38c44c788b10c0a 0x22c44c7865905e6 0x1504163893b1c62) (w 0x1b3c162405789b6 0xe841b0897c825b 0x1caa163c3f70812 0x265448c8c2d150a)) (q (w 0xbc402c8741018a 0x22c449d805b0676 0x1942062c057025a 0x24ec19d80591616) (w 0x3144c780571c62 0x3164118d9a80af 0x2612096c2c70e69 0x1c1c096405780ae))) (q (q (w 0x15c20b898b025e 0x30449d412d858a 0x1da2163c3991c62 0xaac07980e30b56) (w 0x2c9c82b850b1b6e 0xaae22d84e9150e 0xafc15587db0259 0x150445a82c7131e)) (q (w 0x262c4c284051312 0xb141648057082e 0x205402c40578e2a 0x209c5478283025b) (w 0x22c449d8b770a16 0x13a44ca8085091a 0x262c3a0845b09b6 0x132c2a08573130a)))) (q (q (q (w 0x2aac4c4898f0e2a 0x2165d9805711ee 0x23dc04287eb12fd 0x554285405780ae) (w 0x116c5438b271962 0x265a042c6730aba 0x1f8402c405780ae 0xaae305868c82ab)) (q (w 0xafe6cb852b124d 0xafe15f854d2121 0xd2c48984cd1675 0x20540ea8bc90882) (w 0xbe41cb41d59406 0x139466f8a891476 0x172c0ea42c58fb2 0x10ec2208a03058a))) (q (q (w 0xf7c0e18a4c83ab 0xb1649b8a6b0166 0xb1e1cb82f90359 0x199c4da82c50796) (w 0x74c1fb8a03102a 0x1394220843b0fb2 0x7563f081d5034a 0xb1624e84a10b99)) (q (w 0x172c66f82c7022e 0x1f640e984e503aa 0xb1a08bc43b0882 0x145c1a141d58236) (w 0x21241cb42c7823a 0xb1e57284e5058e 0x74c08b81d50736 0x2054220843b0fb2))))) (q (q (q (q (w 0x7c439a82c6822f 0x74e3ec86af03f2 0x127425085d90735 0x2b94272839704da) (w 0xb1e28b871483ab 0x228c42441d583aa 0x2b940e981d520de 0x74e08b84e50a02)) (q (w 0x6a41cb826d0589 0x756272820519be 0x7542e5857b0e29 0x23f208bc11703a6) (w 0x67447941d3933e 0x996132805883ab 0xb161ad83d71e31 0x21a20c4cf5f0311))) (q (q (w 0xdc47b68729046e 0x18641c8839706de 0x15fc2dc8fd6846f 0x1c543958f6d0a2e) (w 0x242a11bc14d046e 0x3d541cb42c980a2 0x38f45898abd05e3 0xc561f68f1885e7)) (q (w 0x540058013089d 0xc6632b8712862f 0x97402c433585aa 0xcf61398dde84bb) (w 0xcd2068c0d10d8d 0x16ec15f43358cee 0xd262dc8c608687 0x15c410584f30fd9)))) (q (q (q (w 0x7b602b81ec869b 0x18e4137c26f00b1 0x16221bac68f0d46 0xe3639585b90a9a) (w 0x51a109c2130bb9 0x2b4448941478cea 0xea65858058874f 0xe9c47e874b0719)) (q (w 0x59626b8164874f 0xeae3958f6d0bad 0x191410787310851 0x11046e881cf0c22) (w 0x9b417d88850872 0xe9c7058729071a 0x1caa0e7c4e50e26 0x2d446d420f9ede))) (q (q (w 0x1cd427281cf102a 0x21bc10783ab1c82 0x73e4898223071a 0x244c0e786cf0cf9) (w 0x1d1c1c641cf8e26 0x1622107c1cf121e 0x16f410743ad9eda 0x2442107c3ad0e56)) (q (w 0xdbc7b043ad8e76 0xee68448756876b 0x14821e4cfc3072d 0xf3e08a8c410e3a) (w 0x11021edc1a51311 0x16e47f243fb8416 0xaa203c7290e56 0xae05084130126)))))) (q (q (q (w 0x2860b980cf02e9 0x24aa067c4830a79 0x221a0b9c8f1025e 0x11b4226441b9626) (w 0x5fc5898e3d079e 0x1c841978c5682ff 0x7d60fa8058865f 0x16b217ec2fd00b1)) (q (w 0x40c47341c98392 0xb6e16d80588207 0xc2e384b3099d 0x14ba20ec4cd079f) (w 0x37c27880cd106a 0x171a06fc36902f6 0x31a2214c20b0ae2 0x100c11440e381c6))) (w 0x111e15088788453 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136351723749416),(1,118761215754336),(2,106115154387097),(3,240186664894157129163659837469),(5,14631403653),(6,116560380231764),(7,7708157486397265593743519800328212),(9,14631403667),(10,14631403683),(11,11363649242107862163485),(14,844301706370777174356961468422),(16,703177750153868048357413519365),(17,6572193984604608457152236703973401),(18,257522057164194992526507319301),(21,9408708766889229410400),(24,14228693133),(26,1044961021859897508),(27,11678236816),(28,2535603288354631497357650615836697),(29,11363757329598631878681),(33,13208400238713586335751),(34,2535538911241274398372518397583385),(35,16980287553),(36,729663412841750553),(37,1017934476763349170),(40,5704785945),(43,16711581748),(44,1409068),(46,765079589112872284153543426068),(47,9740205143287027277828),(48,9740205152083120300036),(49,974901),(50,1031439775671165030),(51,1139538814198800565),(52,1139547059998621792),(53,8560050449808729768068),(54,92370050875529),(55,102815948365981),(59,90672277539926908315402269),(61,212522434562944746281378621978594027842483066687766532),(62,5903665253400882323589),(66,69288544831580892699687180014222254086),(67,1144020420774961309),(71,7084364962158684577836),(72,2693463350283608498201),(73,97318323159199),(74,1062975417483559014),(75,38053472008014293418654931751623884933),(77,16118370238124726336257050053208948761),(78,4828252907569507753503134519829415295063326724),(79,11363433064927097757716),(80,972865490711109768),(81,869299194237984937),(82,9334921798841064038564),(85,995414278663307360),(86,118432388034164585288510338971946262364166),(88,16711360637),(89,16711630906),(96,5050887022856925598909852499124249),(98,631407757716927348466458476647),(99,267425576998862690459324809241),(100,11437445226701668032534),(101,963870936511217766),(102,130869245464505973024653331),(103,118761685434471),(104,75264081834659612935897184),(106,8449581680390569140357),(107,2048741273108432201362531124674568),(109,117661972979867),(111,2393542236974530723470984396062739),(113,84628054382817221684649992),(116,1126307422886199267974486766842802156079218692),(124,7221379649562506696173298448048133),(128,118757994004573),(129,106115422822553),(136,990910129817288800),(139,9298280530965817630893),(144,11363649248705267540013),(145,616563055088160987842247622808),(149,15348019858490175815705),(150,140200685862956),(154,1139531116207931488),(155,118211795402848),(156,534855084593257325020419735700),(157,106115624132759),(159,990889235539173472),(160,11363460090922572947476),(161,819742003801809042),(162,963857191877664914),(163,1693419988264329289),(164,963870386419859607),(165,963870386419851410),(167,13872496543862660702233),(168,9298023787845046935576),(169,139092583489589),(170,106115154313260),(171,282115671689291080182425079992461217926004611588620294),(173,93696104744499372198453270),(174,7859182254250924245088),(175,76170776163349484648300646),(176,2393566996984906459601096933785622),(178,2109620692289971016173861495947309),(179,9408960980014106779817),(182,299617156803692288304012959785),(183,7969952806079697199254),(184,125908175773859),(185,7895909108656132816919),(191,1031443074071601236),(193,1387141124380196893),(194,20771378191898561837303293966025039908),(196,3122236371975499292792537209709832342381592580),(197,995415926722871428),(199,1328587180855132166),(202,693274532771876569179268227080),(204,138552692867137),(206,1148483880039546905),(207,8117540287062857916569),(208,139653346140317),(209,11400583292892121530416),(210,14228562004),(211,9150539907251877355541),(213,299617156656046260526568996889),(216,8117553783566880710804),(220,118761014427744),(222,114359947493469),(223,36574359835272035051053081),(224,106114550341785),(225,2535538911241274398373068421914649),(226,1032479775680835256241600561188),(227,990910129816895584),(228,1396168114978594847),(231,76473745524043238679445528),(233,1121501872478748696),(234,9408596165900206874664),(235,3166831053069703132748883200831401373210902534),(239,95668317429856),(240,35666890738840109945397256),(241,7464832938897479922142870482845742),(244,1148524020133912743),(245,10330613570575056158737),(246,12080128052),(247,107598382910851808959569965),(249,1139532214645293120),(250,106115422691372),(251,136347495350312),(252,106113677910112),(255,88521223381088),(257,88521223315552),(258,106113677893728),(259,116561185243190),(260,16979828820),(261,106113677860960),(262,106113677795424),(263,1139516820744765464),(264,881516071277998931781018525716),(265,3726625148993790189613),(266,7084274890716094791777),(267,17047224445),(268,13872496525718638207017),(270,14456693229382109350876470473903882244),(271,124825206662251983023669283),(272,163424709612943488351884935172),(273,140200686084277),(275,8707894651364685750405),(276,869297544702001255),(277,124258908168355),(278,69218862436267560658968708),(281,15237474508084322050083),(283,76473745533043835495170073),(284,3800484175185682210836),(287,126033652970105136648265733),(289,11363442076524398977029),(293,17047134377),(295,2454463747326441799827081155461145),(296,8376927351290867061626189736648754),(297,27038940065495941533316295137257773418283620417540),(298,11363649242107526488089),(302,125905155678252),(306,125905424130092),(309,1139516820879122535),(311,125906229436460),(315,11364221272378262659097),(319,16980287516),(321,13134536690777708666921),(323,257522661737771761182796259363),(324,2080889),(325,12544200349122673844244),(326,10847144907794861588519),(327,10847144912193109418018),(328,140200685936793),(329,92919941062758),(330,1121502421430009884),(331,96218610196582),(332,106115624018016),(333,2535568626940742411780187117355028),(334,102762273749972779681857604),(335,100616522457190),(336,100617059360870),(337,70126036357782601903415398),(338,17047527593),(339,819750800901554279),(341,1891570674280390701),(348,1148520721263485098),(350,53501203269633363779174548),(351,995415372738592796),(352,940899717754669319516704211004),(354,3579060210200438284317),(355,136904030462101),(356,1026904284635766849),(362,136347495768105),(364,1783450743219552262),(365,102816082649132),(366,37782178872765186451062813),(367,1134996176338190433),(374,139643950112793),(375,124259243827347),(376,9150616484390341066872),(377,1117018613817221240),(379,7969952822025031721107),(382,792727003912568876),(384,8560320671284265689221),(385,1783483732595408962),(387,8006846303024618815652),(388,16040444007),(389,1121517267924459668),(390,837725059920863261),(392,20771662145633012813227876524625338397),(393,842273747243344016),(394,29319661241958691689046045),(395,14631403719),(396,2039913),(399,8006850782430895980628),(403,16711852157),(405,8412670144302153113621),(407,139646365835317),(408,309516143387771241327747211289),(410,860201),(412,89464347776934416151093256),(414,9150616484392421597304),(417,995381837633945628),(418,7969754632302258954336),(420,9335079443521799487584),(422,68916704777358393715400800),(431,3394597273063037247507),(433,7971754532725210340484412470247428),(434,124824727087445609443172371),(442,8449626707039047622765),(446,981896881436541108),(448,9298280477632254681113),(449,115461003173990),(454,139098422247448),(461,16711852128),(462,170428463505415),(466,1765436344710070278),(467,139100503080984),(468,16980418604),(469,1139530566720520289),(470,138548666638360),(471,1121482075565359132),(472,16980287609),(474,125906229420180),(476,1139477232621395993),(480,255046176864330880180107739209),(484,1144013822161600665),(485,1144013822027341973),(486,968380035307593881),(487,118757994397792),(488,1148510821765619737),(489,136903627808937),(493,14227767348),(500,1139527817404678184),(508,9371905355681891631250),(509,106114684493920),(510,136904768659552),(512,19345137664821423367127046),(514,136903762026592),(515,1139516270451621952),(518,7674714822310257369228),(522,32644797613770723155132457),(523,136903762042976),(524,10920940888539839799313),(525,9297974253752878661756),(526,1121484278414311520),(527,1396146124611698710),(528,217903743338447538825491324948),(529,136903493329049),(530,1144031415488495748),(531,8707894651365021622436),(532,990910128474759264),(536,1139547061006016632),(537,116558500888641),(538,869294787264938012),(545,89070240825411),(547,7121267463003722006624),(548,89464348029142593159110664),(550,108312768168068),(551,109412279795844),(552,117112149655684),(562,11953868503918762827780),(568,131403519107230),(569,15302434957),(570,262470492258837264976979705860),(573,7261909810680061145035885890830374),(574,1349332573044397114053131979480109000826232838),(575,179227241136199),(576,1753287),(577,1630311),(581,97318390276254),(587,1769972933713297474),(588,1751958535203815490),(589,1824016129241743426),(592,120407396073604),(593,100067035111527),(595,13134550210374026240036),(596,129664636426233060046438408),(597,7221280614359363798183568682098724),(598,126033911292098154030465044),(602,106115154387040),(603,14026932365),(608,1062977070777532518),(609,16711983206),(610,55009851417604175476105241),(611,27404360062709431466254141568975897514718521327620),(612,973128469113632278444939690020),(613,16711360608),(614,136903761535072),(615,14027423888),(616,89070240825351),(617,90673421260580225223573545),(620,136355080077415),(622,140200686117008),(624,114912723607648),(625,14027423841),(626,12148121763),(627,119311307055200),(639,299608088568588428247082311721),(642,1032473428561996332260836057124),(644,138548934615068),(654,990911779286196428),(662,121510330343520),(667,1031424932129742981),(678,139103053652064),(692,119311441764448),(695,121509793472608),(696,119311441272928),(698,121510330736736),(701,121510598811744),(703,977398781111894113),(705,125908175700070),(707,89464348029135995418124293),(708,119860458881048),(710,529893651848868175432467521639),(711,1022641234502095135462077472788),(714,262472305979671137239836409884),(717,139102516477992),(721,104465887043750),(729,262470491963644309505084358662),(730,116561118437460),(731,121510733455456),(732,139103053766752),(733,121510732996704),(735,140200551866512),(737,990910679237263456),(738,139103053717600),(739,120960775880800),(740,120960239009888),(744,1337602078234935316),(746,2495003807733439070947687925432388),(747,8154442781860312612961),(749,139094664052764),(750,13134536690777708732461),(751,9298154428528259072029),(754,124258908299445),(755,8080435104440829116518),(756,16979828832),(757,623990696393527666154492207129),(760,139104865656952),(763,140200618762384),(764,15369789542),(765,309516445619311716127276900393),(766,51509978324425546537373823031492870148),(767,16711852097),(768,139104060285024),(769,106115154444432),(775,2150187987981889525463080228667396),(778,15235047526),(779,95668317397088),(781,7969862727489610219665),(782,8117526754271327133829),(785,13134568224770857787428),(788,1139541012482949164),(793,118211795796064),(794,8707894634869326946406),(797,16040468583),(799,12544348967910376710169),(803,17047683169),(804,131407277514854),(805,131407277252710),(809,1044959371652808806),(810,1071980969417031782),(819,16711868512),(820,124826203092707527279206455),(830,136904835899494),(831,128108473950310),(832,136904835407974),(834,140203772993638),(835,57430728741762265953615975),(837,824258248953725061),(850,17047224441),(858,14610105065593773359110),(859,7121285486199130292377),(864,7708157486397265575727470345429012),(869,115460667629670),(877,1393943591513905930966338069691375994540335124),(885,16040583271),(900,138555109671032),(902,105564391546920),(908,136904768168032),(910,1031440325292630162),(913,462801633251041998659313081271926728556550),(918,32039744327097051387052036),(924,9335083925671353172021),(930,139104864895072),(934,14351864145614343290884),(936,14499438098204019703812),(937,89464348029142592689324040),(938,15237560108916392214578),(940,119860996178004),(941,15089733908562725355524),(942,163424709428498568361369796612),(943,262473817026188621641226010630),(946,3481897),(947,3514653),(949,3547417),(950,2804112281281264459785),(953,3252489),(954,3318025),(955,14315015690164528848900),(956,3219725),(958,124824616366432827151122451),(959,180759195041015678651917811721),(960,262470491963644302907209203716),(961,262470491963644311155090112518),(962,128451984121095870547787811),(963,3763523139640452431888),(964,1783485382601162818),(971,3514649),(972,136352327729249),(973,8412580083309285474341),(975,139102516346904),(976,3547421),(980,3481929),(981,462800802524104501441175937416931626360838),(983,99135717674576324699168836),(992,3547433),(996,3481901),(997,3547437),(999,2531609),(1000,299612924271866886763781062681),(1003,3547445),(1004,106114751766686),(1007,120409074065540),(1009,89464311009550906924777497),(1010,3383611),(1011,1333121018059104294),(1013,16711360577),(1018,76171514163677233965932569),(1019,30528587061584315644411924),(1021,13134644787066249257001),(1022,3252549),(1025,3252551),(1026,136904499855463),(1032,3514697),(1036,954868679756455989),(1037,37782916774041237999493140),(1038,3481969),(1039,5050857321363184691848449624449049),(1042,3449173),(1044,3514709),(1046,3383639),(1049,257522055577684927996519170056),(1051,89070240825416),(1052,130307430506668),(1053,104465886945443),(1054,106115154387101),(1055,139102516674624),(1057,756693807639068712),(1058,17114292368),(1061,139648849559684),(1065,3449189),(1066,309521885859327508242703425577),(1069,3383655),(1070,1067469672067473492),(1071,3449191),(1072,1026909785281298532),(1075,729668911339962396),(1083,954852191243370580),(1084,106114550341728),(1086,1067479020399337619),(1087,864780198695960640),(1088,16980336736),(1089,1116981777828708472),(1090,729666712316706840),(1091,1134996176338190460),(1099,12101501001654193168409),(1100,1396149973036736534),(1103,8412471988114417819676),(1105,140200685994141),(1107,990909029164671124),(1108,70126036357782601903390822),(1110,106114751733918),(1112,16711491686),(1113,1062977070777794662),(1117,7121267459704650645606),(1118,309517654655852345188011122733),(1119,65289927142860925175013524),(1121,1031433177661751398),(1122,1026913082406707240),(1123,140200686051501),(1124,8449401512213265662054),(1125,13872496543862660800537),(1127,8117540287063797440674),(1131,136352327540800),(1132,1121524407165583400),(1134,1071980970490773606),(1136,66497819962824023946248340),(1149,138548666441752),(1151,138548666179608),(1153,1148524019462709344),(1158,11363577191111095255069),(1166,1135012671696379957),(1169,14647012061241271173124),(1176,529893348694783285178199670809),(1183,106115624149088),(1186,108312969625746),(1188,2150123604822501335320604474130436),(1189,119860459012136),(1200,139652205051969),(1202,118757994004561),(1217,2287666511357753344020),(1219,119860459110452),(1222,954847241695821889),(1228,102266795630643),(1230,5172539390822867684757583414083687),(1231,1121501872479477824),(1233,17114800357),(1234,30242127654437238270323612432076144660),(1247,1387164214527172653),(1248,881516070503235680685217390612),(1253,1071982616738316390),(1254,12483231802),(1258,106115154419869),(1260,119860459208768),(1270,89464237222574612355031048),(1273,9150652539580336504876),(1274,13208400240362920927302),(1275,14631403698),(1283,102762089264516543759458309),(1301,136354073247864),(1303,2089063),(1305,36574359961388218787110948),(1315,99517413482644),(1324,2109620692288900978903601092263956),(1328,9297888682611179692156),(1334,2109620692289602067779389063725076),(1336,13577880057941779415088),(1338,3416373),(1339,3088693),(1340,1144051209113960601),(1341,36573991003988746660323369),(1342,3449141),(1343,139104060350560),(1345,864796144299327633),(1347,3416405),(1349,1387141674270367764),(1350,120410953269398),(1351,3481957),(1353,37178453918299658996064292),(1354,14647012050793696116740),(1359,1026915284316102803),(1360,3383607),(1361,16644276252),(1363,124259512311955),(1365,16711852185),(1366,463926290916220973),(1368,1387177408666705940),(1371,11363649245956354228265),(1373,1391678813230661720),(1377,11363757354887399489581),(1379,1139530564975902900),(1382,990910679572750483),(1383,2793781),(1384,17114341559),(1388,100066363891861),(1389,2072685),(1391,124259109585043),(1393,9335119975916029411356),(1394,14295670931),(1396,136904768659609),(1397,1031432078150107238),(1399,16980287645),(1400,125908175700131),(1402,138554371711148),(1404,217896187293811511616619069460),(1405,16980410413),(1406,16711868629),(1407,136352327770176),(1409,1139536611417333862),(1410,8412440461270913384512),(1415,7121258459103539544200),(1416,267413184328516435352175673356),(1417,12147957907),(1420,963870386017198229),(1421,990912329042010260),(1422,17114341563),(1423,125357278396474),(1424,12148048035),(1426,12148088995),(1427,3416421),(1436,1396149973036736550),(1441,1387138925356941332),(1445,88521357598816),(1447,1139538264443166822),(1452,8560320680630114459781),(1453,118211594076263),(1458,3726625148993387438105),(1460,106115422937238),(1461,1044931881915932808),(1464,117110136406149),(1465,534854781218045729352788885649),(1468,106115422937257),(1471,267425577441638605167442239513),(1473,14631403592),(1475,12886458432),(1480,2535603290470436162648534027829268),(1482,9150611980239077974053),(1483,1607818055877279780),(1485,84628054184644544429211665),(1488,138555109113921),(1491,7047412931614827815060),(1493,10920940890739064381445),(1494,8560320698775009304709),(1495,1967574488935790530401647559155737),(1496,1139531116543770772),(1498,12550840484),(1503,11363577188362316185625),(1504,36573843362459620236214308),(1505,11363649242107258019859),(1509,1144031956787470359),(1512,99135496273106796059893768),(1514,990910129816936596),(1515,119859250946199),(1516,12483649703),(1517,11437512782895236112425),(1526,84628054328766330044620820),(1527,84627943648301887787311124),(1529,16711868569),(1532,250090185208498722006635028500),(1533,7221379649562506678158901750562836),(1535,102762421346442267177951261),(1536,13134568224771998818340),(1538,13134568225872584286281),(1540,99516809453721),(1541,2109588490735310581555671108599816),(1542,2048741263435771121737145893683208),(1545,1031423832416952468),(1546,125906229543081),(1552,17281748995341499385611522403012345864),(1555,126035128777207018860814356),(1557,126033911292098154500366356),(1559,11363649243207575085076),(1561,11363757329598632009764),(1562,12544339963460102823956),(1569,139102919499930),(1570,1387141124380139545),(1573,981896881436475563),(1574,463926290647719977),(1575,10920927384338698674184),(1577,240186059508878591315727818760),(1580,227807566732857313112256561172),(1581,1785067465428562224547626051878920),(1582,106115624181929),(1584,125358956970084),(1589,84628054391824420939399176),(1591,8117346601489669456017),(1592,20771662145633012960815346511126167597),(1596,92367097765928),(1597,17114292407),(1601,103367511405016791560798230),(1607,11363464595622852927529),(1608,1026913077574344741),(1609,309517654655852345188011122724),(1615,257507548283359593711190442004),(1619,864780198695960673),(1624,1032473428561955796012945842181),(1626,837755300986986549),(1628,11363577187812694728733),(1630,106115691372688),(1634,881506399244266231986502672420),(1643,57733070796056225020788876),(1647,12147990675),(1649,9297974263098257735804),(1651,11363577188362316300313),(1654,12581165904211053658148),(1656,742796666782169733297973993489),(1657,299612924825269208975067684905),(1660,10920801280799883427865),(1661,106114214789265),(1663,12953452607),(1669,138551350796352),(1671,12282405028),(1673,139104864895004),(1675,136903627808966),(1676,9150616477794412150904),(1679,12483272762),(1680,119860459126838),(1684,7896030720147173081237),(1688,702618172557680668),(1690,30528955996465789566951449),(1694,13134568225872584024105),(1695,11400556238304780255240),(1702,1878033483763654697),(1705,12544222869320035377172),(1706,1603340298196131876),(1707,7822230220408129495172),(1709,136352394838070),(1710,9924807708507631837218),(1711,30528771542542449228791813),(1712,2190750330402161762012256058769428),(1713,17114194087),(1717,7221379648655221950065982755250196),(1720,99517413400709),(1721,1860053724232704050),(1727,12282405012),(1733,13134568226422339739683),(1734,105564659392553),(1735,819754096349077556),(1736,11363577188362718978073),(1738,84628054184644544429195281),(1739,138553096503420),(1742,1148524020133961894),(1743,11437512782895235981337),(1745,89464348029139843910148101),(1747,89464347821974261319671843),(1749,138549740183592),(1754,84628386437721347741392904),(1755,12544348970109601751108),(1758,1032473428561955796012945801221),(1759,125906229543085),(1760,120960977117331),(1762,13134568228071808999492),(1763,84628054148616846921859080),(1765,13134563722822712401961),(1767,14056833363716612964420),(1768,124259512262803),(1772,1139547059998621724),(1774,12544200349122673451028),(1775,1116992225403764856),(1776,30528956027997586175721480),(1777,100617461989524),(1782,125906229297196),(1783,532377692804023234221657227410),(1790,37782658375505168960921608),(1792,12147916947),(1794,1139532216055365696),(1795,9335097462318892875939),(1797,16980336797),(1798,9150544416351278243960),(1801,125906229469332),(1806,128108406833255),(1808,990910679572963476),(1810,119860459159610),(1811,990912328639078547),(1814,2048741269480400219812491260272662),(1816,16711983273),(1818,17281749012667219031494766579553607688),(1820,16980484301),(1822,15369412771),(1823,13171304057792448725017),(1827,25691961333322227715874838),(1829,10920801279150615986201),(1834,2393542227302386202213211216969736),(1836,16980336853),(1837,11363649245956488470569),(1838,29319661241962540315353113),(1841,84628386370166254490329113),(1844,990910679707459780),(1846,99517749108905),(1847,89464347812967062064930824),(1852,8412688192243150135444),(1853,1031423831544315944),(1854,102762421292397422382063641),(1858,107598382910851808959569961),(1859,982954919705807997295122317321),(1864,9335169524312118607992),(1865,138555109671036),(1866,13134644787616005259300),(1869,138555109081153),(1877,2048741264040418498981349084528648),(1884,954846687443263509),(1886,17047224417),(1888,9335119974269178150956),(1893,1135006073687089211),(1894,139104060399829),(1897,1603350193733672996),(1898,139103859155109),(1904,9297974255401676275756),(1905,240182432731419742480669843481),(1908,8412530538214551486492),(1909,89464975092337560468619289),(1913,138555109081185),(1918,564565947767651419570452988041),(1921,93091900251237576618647572),(1923,5131707151780667931433246002683945),(1928,2535603290470288584192343247396889),(1930,11363577188362450542621),(1931,116561924366485),(1932,29319661241962540181110813),(1937,8560320674582800539781),(1938,1135028616427438108),(1940,1603338098971156525),(1942,17047715961),(1944,106115422937254),(1945,102762421305909871135760404),(1950,1117008714118381652),(1952,17047715937),(1953,17047437516),(1954,3800421132487614603289),(1956,11437373172956055117849),(1962,9150616484391481917560),(1965,6899870508621260685452),(1969,93091900251240875354857492),(1971,8449599694786998206597),(1972,139102516592694),(1973,12550840468),(1974,2072781),(1976,15301681193),(1977,17047716088),(1978,1135028610454421532),(1980,1139541012483776675),(1981,1967574486820059665611604044750868),(1983,102816485187737),(1985,1135043460841013357),(1987,138551351017593),(1988,138550545686580),(1989,99517748977817),(1990,136352327770232),(1993,58032165966646245971009561),(1995,17047724245),(1997,1116958681775538200),(1999,13134568224772870971428),(2000,11400502217102437416980),(2006,15827702745755375796232),(2007,121510330343571),(2010,99516809420947),(2011,139102986543277),(2014,1139547059999383672),(2017,1144013822027309205),(2018,125358017388681),(2021,125908712857797),(2029,2039897),(2030,56220954281838906400981132),(2031,1144052847911280685),(2033,17047724189),(2037,1603406818917769252),(2042,99517144924204),(2045,121510330073116),(2046,2393542236975084175330592359088136),(2048,9297974253752610160668),(2054,11363577191111229612061),(2055,9150400309960637620344),(2056,1031440871222575148),(2059,812120101274010199155186147398),(2061,11400574281844173340708),(2062,841825826218405933858657837069),(2068,11807064660817247338528),(2076,1603340847951945795),(2077,138552692973652),(2081,66498963701488990584733843),(2082,139102449279060),(2085,1144053408404865052),(2091,12544240881519320178708),(2092,11363577188362450542617),(2093,9297974253752878801020),(2096,10921017453581997228040),(2101,7859128216003466666008),(2104,103367511427536988922372166),(2109,18740564061042715864014870),(2111,9150544426797242687608),(2115,7896030721796440563864),(2116,16980287584),(2121,12544200351321898524692),(2123,227807566732857313112659238932),(2124,17046937724)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478455 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2da219cc0550671 0x114e2018f310276 0x1621a7c34f00b1 0x9c402c426184c2) (w 0x9b6136805884e3 0x16212dc25b00b1 0xc1402c426384c6 0x11a63598058860b)) (q (w 0x162235c6b100b1 0xb9417042ff85fe 0xd4e172835285c3 0x16213ac2e504e9) (w 0x20c02c434b8696 0xbd617a80588107 0x1aea17dc2fb00b1 0xb94044446f85ca))) (q (q (w 0xd1e1a380588113 0x16217cc2f900b1 0x20402c407f80fe 0x121658780588103) (w 0x162189c31300b1 0x1adc02c448d98de 0x12563ec80588923 0x16224ec2e51b19)) (q (w 0x39b402c44b39b7e 0x135e62e8058897b 0x162277cf7900b1 0x1bc02c44f19826) (w 0x13ee807805880df 0x162285cb0300b1 0x3d6c02c450f91c2 0x147e172879a8a33)))) (q (q (q (w 0x162294ca4700b1 0xb9454f452b90fa 0x14c61728af48a5f 0x16229dc61d00b1) (w 0x8b402c44e589ca 0x14f631a8058845b 0x162091c2e50245 0x35c402c448b8916)) (q (w 0x24e17280928a87 0x1622b0c9d500b1 0x25c02c40a5814a 0x15de8218058812f) (w 0x1622bcc85d00b1 0x3edc02c4227844e 0x59e0b380588afb 0x1622c5c2e51d95))) (q (q (w 0x21c02c45ad918e 0x172e4818058810f 0x20e20afc2e502bd 0x45c02c45cd85ca) (w 0x1662038058822f 0x37ba015c2e50055 0x2c6456c85350a66 0x175c4d185cc85cb)) (q (w 0x101e3958f6d0e52 0x2512299c52f1f69 0x1144290453584b6 0x6c60d885768a43) (w 0xe6c38a84cd12c1 0xdc4136884a8aef 0x174e2728391072e 0x30409780d714bd))))) (q (q (q (q (w 0x30602d84e9136a 0x5542c684471a51 0x174c06e80c106d6 0x133452684e51226) (w 0x1c543338a410a82 0x27a44ad8a1d0736 0x29b2060c5770496 0x1fd480040d788b6)) (q (w 0x172c09644479222 0x27822e5c0c10b1b 0x1a6c5c842c98592 0x13a406b85af0dce) (w 0x241c48088f107d6 0xc6c17e40d791fa 0xc8c17e431b8642 0xc7618d8733063a))) (q (q (w 0xbf41aa863b1161 0x1cd43988a8305c6 0xc741b68d0f09ca 0x23c1b8811f005a) (w 0x13341cd85cb034a 0x3041c783970e2a 0xe3402880588183 0x13341cd81a50b96)) (q (w 0x20a431f411f8e2a 0x300466f8857123e 0x275c4f3887f0d36 0x35a18ec05113ba) (w 0xdc466f839101ba 0x47c18e88851222 0x8c4137826d0592 0x105c26686570182)))) (q (q (q (w 0x1c4c27281a50a82 0x3062e5839b0e2a 0x37142d580e30f01 0x32c43cb8db71b16) (w 0x1efc5438b27010a 0x116c02d855d0f72 0x35e1368450810b 0x23c208fc74b0181)) (q (w 0xe5218ec9251262 0xfe206bc52901ae 0x1092190cb2115ca 0x96e190826d04b6) (w 0xb7a190c11f1c09 0x42408e80c106de 0xe3c3a08ee08647 0x1cac19181090182))) (q (q (w 0x229c06b85228647 0x2b9429a839681af 0x342a06bc32301ae 0x35c08f80c10642) (w 0x16c1fb8c5a8643 0x8dc7608439025e 0x16f463082fb06ae 0x15040ec8f6d0b36)) (q (w 0xe447b4839715fa 0x45c1d48729041e 0x35fc1908715025a 0x35c211825b1fea) (w 0x2fea06bc0d7058e 0x21fa079c46301e6 0x14a41cb826d1c02 0xb2451c420f823e)))))) (q (q (q (q (q (w 0x7f417d8440846f 0x30416f83ab0e52 0xe441b884a101ae 0x83c294839704da) (w 0xb1e45185d284b7 0x3041d5872905f6 0x9b429484a101ae 0x83c1c88371072e)) (q (w 0xb1e163820e8593 0xbe424a81f1036d 0xb2408b8397058e 0x34d441b4117841e) (w 0x21dc060811710ce 0x22146f6886101ae 0x14a47fa884304b6 0xe5c136839106e2))) (q (q (w 0x250469a89d6822f 0x1cc419483091162 0x278448f89e90e6a 0x69408b808f0752) (w 0x47c06081d301ae 0x23e060811f1a16 0x47e39886491519 0x59e04781670495)) (q (w 0x3040a6857f0e29 0x1cac223420f81ae 0xeaa12dc5990b4a 0x2b4456c81a9023e) (w 0x45c06b80c1025a 0x37820d4c08f0e26 0x6a44ad8a1d00b6 0x374223872b1c3a)))) (q (q (q (w 0x534389825b02ce 0x45c06b81a509ca 0x3043a086190182 0x96e3a084468353) (w 0x2d6a0d4c1a9041d 0x2b6470e84b30df2 0x59c09685ad0afe 0x23c38a81170e26)) (q (w 0x59e060814d01ae 0x6443a083ab14b9 0x59c33e811f1dd2 0x4b42d68ad90afe) (w 0x139406b81170182 0x23c3898715029a 0xea412d411f8352 0x1c4c0d4811f14be))) (q (q (w 0x35c0d281170182 0x96a08fc14d09ca 0x6940608713039e 0x23c272811f01ae) (w 0x4b47e140c1822e 0x45c060808f09ca 0x23c0b48714811f 0x1432047c1170182)) (q (w 0x1caa060c4ed01ce 0x1cec4f380d783e6 0x2e1a08bc7490e8e 0x1c04127411f8e92) (w 0x17dc267813482cf 0x1d1c39d89e7093e 0xe64541874913d2 0x144ad411f823e))))) (q (q (q (q (w 0x1a1a09ac9e91226 0x312008c01106ee 0x397448540c5881e 0x35343dc4169948a) (w 0x6a611e8337056e 0x73e4888051147d 0xf641ee808f00ad 0x56e099815a841f)) (q (w 0x8f40f383ed175d 0xe61f98038849f 0x3c0a056c0f50159 0x209c3eb8a8f0c46) (w 0x96e12486a91056 0x1bc4376901b1e05 0x3d4124825b1cfa 0x18da12dc6a908b6))) (q (q (w 0x3d1450e42c7860e 0x4162164c9b512b6 0x16bc1f88513159e 0x21c4e842df81ea) (w 0xbe61c58ab1047a 0xbee1b8810909e1 0x47411386f709e1 0x1aa41f981c4860f)) (q (w 0x7d465a41c58482 0x19ac4a3430987de 0xc8e30f8f9f0643 0x24dc1e884cb11e1) (w 0x1d2c14a891f0e16 0x3a214ac295123e 0x1d4c627845f0682 0x20443b28db50926)))) (q (q (q (w 0x19b43ea87d30f2e 0x3a62b184db00b6 0x11643ae872d03c1 0x124c6aa834108fe) (w 0x1ea45478c4f17a2 0x18c02d866d0eca 0x1d6c403856309b6 0x3a41218bc304fa)) (q (w 0x11fc09781ea83c3 0x1e546da809b0eba 0x9f43ad880703c2 0x2f0c121856300b6) (w 0x142448f409b81d2 0x7863a5891e81d3 0x3120f5c3290c2d 0x103c09283b71ac6))) (q (q (w 0x24c407a8d311ffa 0xe6c20b89291256 0x249402d854100c6 0x1c543a08295122a) (w 0x31647884c3126e 0x2c40628743123d 0x1c8456880e8818b 0x30044924243926e)) (q (w 0x246c72d87d3151e 0x2aac18489290486 0x1a6c14a889f122a 0x1c84062892f01d2) (w 0x5cc04d88328487 0x24a41cd8afd1262 0x2484455805b16ca 0xa5448a88f10cda))))))) (q (q (q (q (q (q (w 0x90c492809b9236 0x3144978295113e 0x1c84074893715a2 0xa0c3a083ae818b) (w 0x15c04787b9164e 0x27b414a8915018a 0x249405888f100b6 0x31402b808f0676)) (q (w 0x42074c295122a 0x3674207814503d2 0x132c1cd831d133a 0x247c49b86670056) (w 0xa5448a87430e82 0x130c0628057011e 0x23a008c0e9125e 0x130c008893515f6))) (q (q (w 0xe6c56881e08057 0x249414a889f0136 0x15c261892f1556 0x3c1a04dc9370056) (w 0x23c45f9892b09d2 0x15c492845b16ca 0x24bc38986570056 0x24a414a89150986)) (q (w 0x24d438a85410136 0x4649b8a2f0022 0x70420583470871 0x44551402b82aa) (w 0x26e19282a68023 0x1c72062c4090875 0x343c6bf85e501a6 0x82c24840d38bf2)))) (q (q (q (w 0x4b6105812c81d3 0x42408e804920d5 0x129480b4049822a 0x2bc20b9d0710b2a) (w 0xccc14741e186de 0xc34122818283d3 0xf2c70e829e8307 0x446bf81a1210e)) (q (w 0x2934107871b1e22 0x199c2a080b31226 0x1c5438984530996 0x23c351824b0e82) (w 0x38f431683c88167 0x108c39483ab0b9a 0x23c3a08a6b0e26 0x7440b5420f8322))) (q (q (w 0xbc01481ad1fba 0x6847c5822504ea 0x3dfc0fe810d1812 0x132c107801119be) (w 0x10da0e8c08f0496 0x83e7ee8cd70126 0x28742cc85050255 0x1d0453582090e56)) (q (w 0x19b404782410676 0x256c00881a114be 0x2872095ca690496 0x37439585991ac2) (w 0x68428b800c8343 0x1c543a08a6b0e56 0x92c4ad82410d3e 0x14fa0d0ca69011e))))) (q (q (q (q (w 0x189c2c882ef05ca 0x145c39485d70afe 0x1c5439580671eda 0x3d0438984c30906) (w 0x68452f8191029a 0xe5a0d0c12b14d2 0x1d0453587131daa 0x38b42b58bca844b)) (q (w 0x28744da8b7f001a 0x1a7c38a85410246 0x6841128a5f0482 0xcec095819103ce) (w 0x29a4047824b12b6 0x2582006cebd029a 0x38fc14141238736 0x9041cd8a41143a))) (q (q (w 0x23c125895b0676 0x29aa095c00d14d2 0xb2452080670166 0x1c4c261839b149a) (w 0x48c12589e90cce 0x534006812b14be 0x1fac4cf400d94d2 0x29a4006891303a2)) (q (w 0x19e2a6857c801b 0x16e2059c2050021 0x1cac7b68f430c8e 0x34796800d0e16) (w 0xcec11e8076801b 0x155c07d8d5280ef 0x15940f380228247 0x3d0c30081231cc6)))) (q (q (q (w 0x1e2434e87ff0b0a 0x187c310875b0d1e 0xe1c377835d1246 0x282447682451786) (w 0x344cb80ed0cee 0x29343fb8a1c8047 0x2872091cbf30056 0x914091891316ca)) (q (w 0x1c52091c00d132e 0x48c4f4896114f2 0x1eba091ca4114d2 0x3ec14d412b8a96) (w 0x28720d0c3f10b5e 0x74600689970122 0x1d24534874b0aed 0x29ac0588f72844b))) (q (q (w 0x90e2ad8a1c8163 0x3ec1218abb013d 0x27e006899700c6 0x19dc04f90891481) (w 0x274204fc4cb14d2 0x297c1ad84c30452 0x293407d87f7000e 0x2aac5f98a41143a)) (q (w 0xaa4058809f0c8e 0x344cb83ed047a 0x8944f481d11226 0x2c62658f72813f) (w 0x2c4114d04b0e55 0xe6c7b940b1813e 0x33e450e424395de 0x3f7c17c87d30eca)))))) (q (q (q (q (q (w 0x344cb823d14d6 0x4fc65e424b8676 0x92c825843b0882 0x290407a89e9040a) (w 0x89404f80110486 0x344cb80b11226 0x4fe3a090988163 0x27e058809f0022)) (q (w 0x3e5c75c812314bd 0x158401583a90022 0x1d04535874b13d2 0x344cb86470e16) (w 0x15ec39540b1813e 0x27a2091c71502aa 0x2c404f81230aee 0x293427490968247))) (q (q (w 0x344cb8541082e 0x89422989d0844b 0x290407d85af0e2a 0x85c2b080110736) (w 0x265c0918a6b065e 0x48e058809f001a 0x2a1c5938dbd0045 0x225444687d70ed6)) (q (w 0x42243878a5f1482 0x3b47b986770752 0x21c07480111226 0x27a4058809f00c6) (w 0x265c0918a690e92 0x19c40d54023801a 0x244c52f8a41048a 0x18c01583a92112)))) (q (q (q (w 0xd6c796800d132e 0x1d244f480b1013e 0x344cb812314d2 0x244c1dc8f72810f) (w 0x21c4e880e90046 0x48c534874913d2 0x8e4da809f0162 0x26d43a485770001)) (q (w 0x12d44f440878046 0x8c4ad89b5010e 0x27e2968010810f 0x256c7188647010d) (w 0x20f400840b18046 0x232c44a87d704ee 0x1a942158b79026a 0x256c4da80630cde))) (q (q (w 0x297c50e80870046 0x2c600689970162 0x3e5c4b0826b13d1 0x44ad88b1029a) (w 0x3a64da80230162 0x3a4489800514f1 0x26d405880010e2a 0x21a011c02312b6)) (q (w 0x8e0118a6b0e82 0x42043c1f513a1 0x3a61f680b18412 0x29aa091c3ed1e29) (w 0x2944e841359f2e 0xf5c4ad823114d6 0x5c6178b43065e 0x265c01183591516))))) (q (q (q (q (w 0x30144584017801a 0xa245348a1d15b6 0x1a6c36041ab92b6 0x8260068997065e) (w 0x6ac10bcd6b1439 0x265c07a820914d6 0x228441482ed001a 0x1f543e98a7d151e)) (q (w 0x344cb80f5002e 0xea200bc05113d2 0x3a0d5ca6b03a2 0x28742ae87e30db2) (w 0x20a43b288a1050a 0x1f543e98a7d01a2 0xcbc2d7874120b2 0x297c152895b0356))) (q (q (w 0x29a40118399002e 0x265c07a85010512 0x105c0674017801a 0x324092812f149a) (w 0xe64006899701a2 0x2a841448a690046 0x85c52f40c992b6 0x3d4280895b0192)) (q (w 0x2a3c3ea88290f9a 0x265c19790590fa6 0x172064c023001a 0x287434d855d08b6) (w 0x41640648e3114be 0x265c07a8023065e 0x1761448a69001a 0x5c02e822914d5)))) (q (q (q (w 0x5e00b8011027e 0x4418a82c5010d 0xd645f98a4d1fc6 0x29a400689970046) (w 0x244c5358ebd0512 0x29a42658741002e 0x3600b89130512 0x2904144839b14d1)) (q (w 0x1d0409a4017801a 0xc640068a41002e 0x42006c28914d2 0xd243954017821e) (w 0x7fc008402380ce 0x19e24d87c280bb 0x3cca043c0a116e5 0x29643ea86ed1052))) (q (q (w 0x23ca050c45b0712 0x255c02880c98996 0x43e1b786ca819f 0x1a3c351872912b1) (w 0x39ec5b88842826b 0x256209fcae51c7a 0x23c09f832715f6 0x3740de8b90827f)) (q (w 0x137405b80c3041e 0x337c45182050876 0x23cc2748f110022 0x1d0433384cd129e) (w 0x23c09a83dd0e36 0x1c542a0813f129a 0x1c2c0068223139a 0x6ae2dc894a826b)))))))) (q (q (q (q (q (q (q (w 0x6ac2038e0b1295 0x4d44ac8f6d0e56 0x4d609f808f001a 0x4d44a0874b019d) (w 0x33e09f894d0e16 0x4209acfaf0361 0x251418d411b8236 0x4fe16d8525078a)) (q (w 0x363a0d5c2630a31 0x7ec42241b180c6 0x98c17e41bd801a 0x1ccc00641d18916) (w 0x7fe39a800c83f7 0x1cd42df83c300f9 0x1f608581bd001a 0x6f64ca8e6f12b1))) (q (q (w 0x312102c1910685 0x329c062c00d03fa 0x8261bd837900fa 0x64444382bf0e55) (w 0x31443f87430942 0xdec1bc807d0412 0x31602b899280fb 0x1472104c5b51479)) (q (w 0x2e0a107c5c509ce 0x187a10bc7590ab6 0x13fa111c6070d32 0x268449e89990ab6) (w 0x22fa112c97b134e 0x522114c6170ae2 0x5260e68ad9038e 0x73616882d30f01)))) (q (q (q (w 0x90e07780ed1311 0x92e2d586a70e49 0xef416b817d00cd 0x19b40d040678776) (w 0x23cc06889051216 0x5f633b8cf281a3 0xee213bc1cf13cd 0x1cec50d42898aca)) (q (w 0xfbc64742898512 0xa6e342800c852b 0x1ab410742a58caa 0x2f6417e420f94fe) (w 0xb4153c4850696 0xb61368ff5004e 0x1792136c2050021 0x170400842bf89ea))) (q (q (w 0xb261ee89cc858b 0x3d5212ac2550189 0x4216bcbb51626 0x4b400641b7836e) (w 0x1d042c68f72825b 0x377a172cf8d0e42 0x299a176c4fb0a86 0x1de403c42e585ca)) (q (w 0x87c15682e885df 0x182416883671b16 0x1d0452e421f8482 0x22340a38a14855b) (w 0x263c3808f1514ea 0xc262f4801085f3 0x3217cca3905f2 0x3d40584315963a))))) (q (q (q (q (w 0xa4400640b181da 0x10b42178c0a8523 0x2f0423e816700b6 0x9141ac812f0aa6) (w 0x25644d98a4b0ce2 0x23a45028a5d132a 0xd6c6b9431980a2 0xe2a18dc0630e36)) (q (w 0x90e1bf83e30486 0x40a2104c42b0411 0x7941218a7d0fe6 0x1d0c51f90450022) (w 0x75440c833f048a 0x28f41e8808f00ae 0x34215814d0e92 0x26c34040579472))) (q (q (w 0x3204dc2cb0586 0x263448241d58e62 0xae202bc74900ae 0x2442ed41e585b6) (w 0x283c2198905033a 0x340cc83db0e96 0x1c5202bc0570e92 0x40420ccc905103e)) (q (w 0x31ec4e687430352 0x283c02d8199134e 0xf6c0ce866300ae 0x1fac482800d0e96) (w 0x82402b84c30e16 0x10420f88b880af 0x2b44006403f807e 0x168c09d83b28083)))) (q (q (q (w 0x3943c0413b86d6 0x41c44340f781ee 0xdec09a41078232 0xf9479281ce8233) (w 0xc2c5d0413587c6 0x73c09a806f020e 0x10ac48e83e507c2 0x299a09ac3e30022)) (q (w 0xc4c10a8319080a 0x80a0ccc1cf0856 0x464443853b0e96 0x247403781cf020e) (w 0xf8c00883e10856 0x9c404b419d87ca 0x664710813e812f 0x10ac01b81ab012e))) (q (q (w 0x20c0da853b0396 0x73c0838119110e 0x54409a819d00de 0x10ac48e83e506fe) (w 0x3dd41f1801107c2 0xf8c1f281cf0a02 0x443a582048107 0x3204bc3e507c6)) (q (w 0x143c0c0803703ca 0x1bc5308097091a 0x44041807d07c2 0xf94215891d07c6) (w 0x173c2be406f82a6 0x20e2db8d9680fb 0x17fc53340978aea 0x41e3a4805100ae)))))) (q (q (q (q (q (w 0x41a08cc1df0021 0x14402b80470e86 0xbda083c8ff008f 0x139c0cf413588a2) (w 0x5462fc88dc827f 0x12da02bc05713b5 0x159c14440b98172 0x60604782ec82a7)) (q (w 0x1a2a0ccc30f0519 0x1574503419d823a 0x6a607d8c26833f 0x41ea0d5c56717d9) (w 0x111423a41b587e2 0x1de1f680768397 0x720adc70702b5 0x1524788401d8a92))) (q (q (w 0x5b6380816c839f 0xf020efc3ef0bf5 0xf6440d41e58a8a 0x37e09480de8407) (w 0x59a094c44b0c1d 0xe741b141678aa6 0x8261f98310840b 0x2b210ac70304a1)) (q (w 0x103c00640ad80a2 0x946204800c8487 0x32144c4110019 0x61c008400d8826) (w 0x4360868010830f 0x42082c1050021 0x7f400840ff81fe 0x806100801083fb)))) (q (q (q (w 0x42085c10b0021 0x7c400840818102 0xa362dd801083e3 0x4215cc56f0021) (w 0x6cc00841af835e 0x460d680108367 0x2220c6c1910319 0x6442eb40898322)) (q (w 0x6b606389d68323 0xb6e0ea86eb03fd 0x130a176c4c313c1 0x12740d642f785b6) (w 0x1a7c45889410a3e 0xb6c0e9808f13c2 0xb6c45841d385ee 0xbdc7c9894085ef))) (q (q (w 0x23f2188c1d312fe 0x2772189c3110996 0x279c78384e917e6 0x275c3a0845b0aaa) (w 0x25040e9897f0cda 0xc4c18888fd05ee 0x36e06d83c683a7 0xa720e9c1d305d9)) (q (w 0x36c37d429d89d2 0x74e16d81d281b7 0x157402d8dc717dd 0xbde844805685db) (w 0xc460e9883f00ad 0x39a406e84551841 0x342a185c56b0616 0x74c02b84050622))))) (q (q (q (q (w 0x16640e2809e83a7 0xc4e2a88c6a8623 0x14920e9c1d30e29 0x2c6a18cc017013e) (w 0x9140c2431d8b6e 0x9145cb8e84830b 0xc9e0e98afe864b 0x235a197c01717a9)) (q (w 0x45c4f2433383a6 0x2040d9433f83a6 0xd0e0fe84408367 0x312115c6150455) (w 0x299a1a4c9cd07aa 0x15c40a542c98592 0xda1aac17502d6 0x110201bc00d0512))) (q (q (w 0x5b450d42898166 0x5b6533895914ba 0x1f5c1aec8531989 0xd721b1c8a51142) (w 0x146c78b435d94fa 0xde633a8a1a86cf 0xd4a1bdc29b03f5 0xe1e0fd843f0536)) (q (w 0x3bac15184a90f7d 0x159c15482310c5e 0x17e422a867b00b6 0xe7623784c0871f) (w 0x338a1d5c5310c71 0x90c0fd43af86e2 0xee62cc81b6876f 0x1cac7b682c518c1)))) (q (q (q (w 0x99c12b88608783 0x132c1cd823684af 0x10ac3a48a5b0e96 0x3db42e68c60846f) (w 0x23c1e1c72904cf 0x1cac7b68190878f 0x26a0c8c7290b9a 0x94468f409b9a1e)) (q (w 0x29140e7893f0e36 0x4141f987410cce 0xdc457283911472 0x23c1e38a5d0d46) (w 0x8dc4f082911216 0x9c04d8438820b 0x41412b8861072e 0x9e11b89e1164a))) (q (q (w 0x24fc04dc351006d 0x9e11b89e1004e 0x9c082c3c70559 0x94402289c8804f) (w 0x11c40fd404587ee 0x11421c843b0126 0x28e43338a45135a 0x9c265890b0736)) (q (w 0x4141e38a5d011e 0x2182022c23713c2 0x343c06580330a5e 0x1c4c70e80451afe) (w 0x9c08286670996 0x83467d4027811e 0x11639d8a5a8067 0xd1c43c4105804e))))))) (q (q (q (q (q (q (w 0xda0e7c4390876 0xd1e2208257869e 0x7c410084950c05 0x90c09d415582aa) (w 0xd0413e82528277 0x2f403642538832 0x9c3a38a5a80db 0x4141e18a5c804f)) (q (w 0x297401380228787 0x3772013c3c3020a 0xc544e6401d803a 0x263c1e083d7020b) (w 0xdc0ff43c3804e 0xf0c3a38022878f 0xf262dc84288787 0xeda1e5c4950881))) (q (q (w 0xf5458f43b78d7a 0xf0e013898f0786 0x8c1e08f191489 0x396451c8a5b17e6) (w 0xd64394846918c2 0x9c4c7802b135a 0xf443a382f887a3 0x39641e1802b135a)) (q (w 0x9c394846918c2 0x1e447318a1487a3 0xf042cc85591856 0x28e41e1872b0046) (w 0x11a46308e590656 0x263c1e8890b0e52 0xada1e8c953004e 0x4c40998a150efe)))) (q (q (q (w 0xfdc59c8899066a 0x7f455087650876 0x323c00387cd0fa6 0x32441e189fd06b2) (w 0x2fcc52284cb131e 0xcec0138aab1472 0x1e4a983d114b6 0x26b4099c2430875)) (q (w 0x58c45d43db800e 0x1c543898e1d07b6 0x1e52d8007135a 0x1d1c013908905f1) (w 0x4cc3a3820a82c7 0x1c1e18163135a 0x4ce1db86dc800f 0x285467c80b10ba1))) (q (q (w 0xf4464883c30676 0x9c4c780071216 0x2c6148800792a6 0x29417a82630315) (w 0x5a40928b5a814b 0x58e013898f1306 0xf5c0b1826b1359 0xcac2c880a51392)) (q (w 0x8c1e0872b1472 0x135c63083f71cb2 0x1ca4013898f08d2 0x2c40038a5b1162) (w 0x7607a801c800f 0x1e3948267000d 0x2600482e303a1 0x1d1c39482670045))))) (q (q (q (q (w 0x132c52d4007800e 0x1c4f080471216 0x1d2400389e10e96 0x16ca003c00713c2) (w 0x2cc1a340238e3e 0x27c2e340a583fe 0x8dc4f040b1880a 0x29720b4c0a502c7)) (q (w 0x10ea0c5c0070e76 0x7460fe844104ae 0x1c52e874102d1 0x95e00382ac82d3) (w 0x112131c33b1a7d 0x95c0038a5d0996 0x9ae12883c484cf 0x2cc156c2510875))) (q (q (w 0x291420b85c685eb 0x166417a89c9015a 0x1a8c50a855d001e 0x11c4f080b311be) (w 0x22843ea88290656 0xd6451c8ce714fa 0x1c52e816907de 0x1144858027131e)) (q (w 0x296a056c00714ba 0x2b41cd81698316 0x2b64d6826704ae 0x2b40b1c04102c5) (w 0x1d7436c82b4815b 0x67c0718d95001e 0x242c02d855d05da 0x3dc41458a4517e6)))) (q (q (q (w 0x16bc4a989fd142a 0x1f54414879701f6 0x29f445087d30eca 0x1c52e83f11e2a) (w 0x9c4c789ad015a 0x7ec1fb81b4801f 0x18cc09b8649024a 0x387402d8313148a)) (q (w 0x1e5c0768953142a 0x2b452e803b0faa 0x9c4c78007135a 0x62e55583fd1216) (w 0x1140c5800f1471 0x3e0b1800714ba 0x320c20e81250689 0x1c64416868108f2))) (q (q (w 0x242c4108b05099a 0x291400e828b0a8a 0x16bc07d8a150cce 0x237c11b839b1472) (w 0x263c0038a5d00c6 0x5a400780ad004e 0x1e12b8163135a 0xc82007c74303a5)) (q (w 0x3e3200ec0071ee2 0x2792007c73b001e 0xc24533402783a6 0x3e1a022c00f0996) (w 0xc24022800f801e 0x14043a18276808b 0x41c01340ad804e 0x41c023838c820f)))))) (q (q (q (q (q (w 0x1cec022c045004e 0x2442083c30913ce 0x1d240834163871a 0x7ac0ff4045808a) (w 0x78a083c1d50b8e 0x21ac02f808d015e 0x39c849408d8ee2 0x23426487510b3e)) (q (w 0x372c3128d8b003e 0x2a1c593881d056e 0x225444688910f82 0x151c3878a3314f6) (w 0x1a7c12086710dfe 0x15c40f98106803f 0x23040a6801f13ba 0x16424e802713a6))) (q (q (w 0x7c0d6838c803f 0x16434f849d0482 0x11419389e705ee 0x1754638401f800e) (w 0x2922013c6a908b6 0x18a439440598996 0x16482b8a1b1102 0x24343ea882901f6)) (q (w 0x11400380c5048a 0x3a1c16c40af803e 0x56c140832519e2 0x1444d0869f06b2) (w 0x1f243e68aa100de 0x1f5441480fb20ae 0xcdc224803d055e 0x91448687d30eca)))) (q (q (q (w 0x1ed43ba805e807b 0x3a14187828f08c6 0x1a7c2698cf11b16 0xabc01e83991e52) (w 0x14405783370892 0x16482b87c900de 0x3dc43e98765151e 0x24343ea882901f6)) (q (w 0x1140628007048a 0x914486403d803e 0x1d0c3a4803c80b3 0x41a01ec01f00ae) (w 0x188437685110b32 0x20a407d857108b6 0x1f4c54782450faa 0x16e45c1405980b2))) (q (q (w 0x16450d81070a9a 0x1c7b880c50ae2 0x1d0c3a4801f008a 0xf602b801f007a) (w 0x1662748545004d 0x4072057c743003d 0x116c27487f70a8a 0x1b7430b896481cf)) (q (w 0x7540ff86bd0652 0xbac0738a490ae2 0x214c3e5882910ea 0x904141885910ae) (w 0x1a408340e78d3e 0x3dc40738a1880d3 0x1140c0833707ce 0x132c0038057003e))))) (q (q (q (q (w 0xf600f8749007a 0x58c1c6873f0159 0x7c02b803d00a2 0x42245558a66807b) (w 0x7a01ec03d015e 0x58a01ec03d0e92 0x7c01e8743008e 0x250402380c8803f)) (q (w 0x1c344ab403d803e 0x9a00fc01f007a 0x16bc1f982090dd2 0x35c19389e6804f) (w 0xaa42658000807b 0x1443a18162808b 0x1d2438440ad80ae 0x35e01e84cb015f))) (q (q (w 0x2b606b80ad0079 0x286206bcdcf0e49 0x3ec0378a4917f2 0x60406284cb1362) (w 0x1441c680450612 0x1142b88068808b 0x1d24028838d0996 0x2b401e8057000e)) (q (w 0x177450c4045803e 0x1c09087d3151e 0x44d880451f36 0x1441c684cb0552) (w 0x7c056803d00ae 0x7c3a4803c803f 0x7c1cd8e9a803f 0x1d2400f9089007a)))) (q (q (q (w 0x604487401f807a 0x4040c2403d811e 0x24f2028c66d008b 0x5544d94057898a) (w 0x1be052801e80d3 0x110401b80bd010d 0x7c2668bf30876 0x29622d8324810f)) (q (w 0xd6447989051202 0x1aa41f78044815b 0x11410988d8808b 0x121c6e58172808b) (w 0x20b44088a8f0912 0x1f343ea87d31bfa 0x323c0c2833b064a 0x27c44a68a0f146a))) (q (q (w 0x1c644e68e1d008a 0x2b42668bf305ea 0x18c00f80b3003a 0x1aa406283ef06b2) (w 0x84c50d4045800e 0x11451f82f5139a 0x314037801f000e 0xce43bb8b10808b)) (q (w 0x167423189470932 0x7bc3b280f504b6 0xfbc45e84a70446 0x2b0c3e98a8f0d52) (w 0x392c50740ad8492 0x1d9400e80ad129a 0x2b0c3e98a8f1fd6 0x2b600386a90492))))))))) (q (q (q (q (q (q (q (q (w 0x314022835900de 0x39e2f58a1a817b 0x31402280bd12b2 0x28647b880a4808b) (w 0x28f41f786a9000e 0xd64022895714ce 0x1160378007018a 0x1fdc02c80dd0771)) (q (w 0x284202cc9071202 0xf7402c80c70386 0xcec336869f0482 0x58c0638a1a80b3) (w 0xfdc01b80b700b2 0x90434f833b139a 0x199c14482f50876 0x69405980cf0996))) (q (q (w 0x2e9c036835480b3 0xe5c144843b0a5e 0xada036c0b3021a 0x3dc402d80850676) (w 0x9044728a011432 0x243c0038a670d52 0x69402c895700da 0x7c0038399008a)) (q (w 0xd5c135404580de 0x116c1098325139a 0x1e43bd877300be 0xba4054801b059a) (w 0x2a4c12587c705d6 0x9241b18dfd06ba 0x6e19d86a907de 0x131c3aa808b0f55)))) (q (q (q (w 0x3f428185070b3a 0x22847b1824b0e4a 0xc6c3eb87cb1052 0x213c42c885710a6) (w 0x924031845b0506 0xd6c19d86a907de 0x132c0b140598e36 0x216265890480bf)) (q (w 0x214064866d0035 0x1bc00f800700be 0x1bbc191401b818a 0x1c3548249015a) (w 0xfbc5df87d3151e 0x2d9450d80070492 0x31400d806f000e 0x37f402d8a0e80bf))) (q (q (w 0x17c51f83ef0676 0x6c062806f000e 0x253412d894680bf 0x1c00d805f12b2) (w 0x286200dc0c500de 0xbd44e6800700b2 0x299c51e8957003e 0x6e03780c50036)) (q (w 0x6c1bf813b0869 0x2c400dc01f008a 0x3f12022c01f0166 0xc642e1815d0962) (w 0x27c05984e7002e 0x248c2328324802f 0x12bc03c877b0ffa 0x15402d804f05d6))))) (q (q (q (q (w 0x22f41ae8dfd0f8e 0xfbc124866d0676 0x299c00b890f0d52 0x1144ab8a0111ca) (w 0x1bc00f8007018a 0xe5200bc01b0a02 0x148c45386f50546 0xcc4344848108e6)) (q (w 0x299c4d8890f1432 0x71c0db839b12ae 0x5c08d813b00da 0x2cc037801b013e) (w 0x1df200bc01f000e 0x1d7c51a89490262 0x283c5f980f708be 0x34437685a1139a))) (q (q (w 0x362c25381a1062a 0x324c19290391aaa 0x19b434d8ed31f3e 0x2a3c1228359003e) (w 0x1f34550803f0fa6 0xe6400383f11cb6 0x1546fe401b818a 0x2f6c6cf83a50f06)) (q (w 0xc542d089cd092e 0x324c81c8d55094e 0x914031866d0d36 0x2a8401f87d3151e) (w 0xe641f88e5b0f9a 0x31400f80070036 0x3ec10181048037 0x6c4a688c50b5e)))) (q (q (q (w 0x68200dc0c5003e 0x116122866d0d36 0x156062804f840e 0x15402cc0411279) (w 0x6e00f80070036 0x286c5f98bf91495 0x27341eb8055800e 0x3ec00f891103ea)) (q (w 0x2d9450d405f802e 0x2564003805f00db 0x1be02089b280bf 0x7c00d8a3f00be) (w 0x21a00dc0c5002e 0x7c20a80d10416 0x1c354824907da 0x1c6202fc3590732))) (q (q (w 0x253447981a10cae 0x1c354824900be 0x216022800680bf 0x77c11185a10395) (w 0x19b45d580771d2a 0x1c12480850122 0x253400e81a0810b 0x1d943e48a8f010a)) (q (w 0x92402f803b0fa6 0x16200ec0070d52 0x7c003801d009e 0x7600d80c5002e) (w 0xfb400f805500dd 0x39c0b1404f81f6 0x744ac8a3f009e 0x6e00b80c50036)))))) (q (q (q (q (q (w 0xe431f86e719d9 0x7601389011422 0x150400e87f502c5 0x1c54389869f0cda) (w 0x33c26586670482 0x1c00d808f034a 0x114062401b802e 0x286200ec957000e)) (q (w 0x2284429862508b6 0xab44e6871b0e4a 0x1aa41f9820b1ee2 0x1c01e890f0482) (w 0x2862013c5af003e 0x228441288530422 0x28f407785af0e4a 0x27347c1871b07be))) (q (q (w 0x9c00f8007062a 0x255c5338a3d003a 0x171a00dc0170036 0x6a00ec1370292) (w 0x82c02840278736 0x1c1f8801f121e 0xffc2d9403992ae 0x652027c36100ce)) (q (w 0x14609783130aa2 0x742ba85b71455 0x4dc52440558ad2 0xb9202cc125025e) (w 0x7a4159405f804e 0x368a042c05b19f2 0x2140e5858703d2 0x362c6aa84970f62)))) (q (q (q (w 0x1f4c3b28a8f1d0a 0x324c1c585a10b62 0x3145ca83f101da 0x255c003866d1402) (w 0x1aa401c40859a7a 0x115409f4039800e 0x90459383110c4a 0xdc1c340878d52)) (q (w 0x2641a6814a8117 0x26610584e702de 0xac404c82850115 0x13404387b90676) (w 0x4542998f7102ea 0x9041cc8039018a 0x7c105800712ae 0x7c6ad890f09ce))) (q (q (w 0x9c533801b002e 0x1e5c028403980be 0x16c3dc87bf038a 0x14419d89ec80a3) (w 0x1c50c8f7100b6 0x5341cc80551492 0x2a3c042405192ae 0x140406282550fa6)) (q (w 0x14400386a912ae 0x6c533805f0072 0x4e2042c027002e 0x24c0a240878ad2) (w 0x378c21f852f010e 0xa7c150907f10f2 0x7c12183b30b46 0x1cb423d408786d6))))) (q (q (q (q (w 0x2a541b480cd0dc6 0x65c0c9805b1006 0xbac158830300ea 0x1f043e5833b0556) (w 0x16842d8885b0466 0x2154427885910a6 0x21c30287fb0cbe 0x273413c81250e36)) (q (w 0xdac22985a30766 0x1444d88243010a 0x1aa41f98039029a 0x2394533805f0482) (w 0x6c01389571402 0x5e00f8007002e 0x4b40b1401b8e76 0xe604b85c6804f))) (q (q (w 0x9a028ca3f09ce 0x142013c01f0036 0x82c385869f02da 0x146003801f002e) (w 0x58a02fc0ab0bbd 0x9e00d802700a2 0x7c013801b00dd 0x49409b8a3e804f)) (q (w 0x17f41d0824701e6 0x292c5508a87164e 0x1c3c0b3888b111a 0x273c053815306c2) (w 0x28141fb8251006e 0x26cc0ff87010ce2 0x6c4ac8007003e 0x7c0208027002e)))) (q (q (q (w 0x6e0198036802f 0x7fa013c0b30879 0x5e00f80170036 0xb3c0cc8179031d) (w 0x11c200dc3bb077a 0x14621d843903f2 0x762b485750039 0x165a037c29320fd)) (q (w 0x13d418e8dc1031a 0xc344be40858b6e 0x3140488a18810f 0x355c0db408b92ae) (w 0x2bec1a740938366 0x5c01b820d0882 0x1440fd4017803e 0xccc00bc01f002e))) (q (q (w 0x17c200fc0170e96 0x2b8c3954051811e 0x1f41f440978e52 0x42c07f88828133) (w 0x2ec445389f6813f 0x2ae0b08780814b 0x7f421d809b0685 0x2b61a883c68137)) (q (w 0x255a058caab134d 0x7c04d80bd900a 0x3bf473c82ca8193 0x28642a0854b1e7a) (w 0x186c1e340cd947a 0xa1c3af40d1803e 0x39e23c812b042a 0x334068856d1492))))))) (q (q (q (q (q (q (w 0x1c32c8605002e 0x2b451e84d91432 0x181442d8043003e 0xc7a056c0070cb2) (w 0x283c2a0857301ce 0x5c0568aab0e2a 0x1964302885b0086 0x2c40fb4043800e)) (q (w 0x37407d80e50086 0x21c4cc82390556 0x213c03180050206 0x3ca442988571022) (w 0x7c06280c9000e 0x21d40994043817a 0x313426d88531362 0x286434f8f290676))) (q (q (w 0x31400f8017100a 0x1c021865f0552 0x21e3a08a1a8087 0x10c056c747002d) (w 0x292c2d381e48087 0x299c5558bf3034a 0x21c04d874109b6 0x5c00f804315f6)) (q (w 0x33c4ab4087800e 0x2b402180870163 0x21e3a38ef28087 0x2bec02182a9100a) (w 0x2ab44e64043802e 0x1c00f80c5062a 0x8141d240bd815a 0x80401b40c98802)))) (q (q (q (w 0x28a066c4390882 0x10ea051c9cd04a2 0xd44456803703e2 0x1fd2067c0b1019a) (w 0x217c4fa40d18e82 0x59405540e58556 0xa1c07280df004a 0x286c525812f08f2)) (q (w 0x1c1432c860511d2 0x6941e9874106c2 0x1d04502402581a2 0xaec0848de28157) (w 0x67441d85a3110e 0x26cc3fa8a3f0486 0x150405580250e82 0x23ec77987130e2a))) (q (q (w 0x2c405180b1019e 0x1d044028a66804b 0x2f457d80250552 0x1c00b801f0086) (w 0x5a012c0170e8e 0x2bec53380438e82 0x36ac01288b10147 0x232055cafb002e)) (q (w 0x11246e580a905de 0x118c3b28a8f05d6 0x1f4c43a87c708c2 0x26fc109835d064a) (w 0xcec34f824907aa 0x2eac2fe408d8cda 0x5340468a3e8153 0xc544e6874106b6))))) (q (q (q (q (w 0x7c00b80a31556 0x2ac00380c5004a 0x367c6ae408d95f6 0xce4167876d00f2) (w 0x12ac0de87e71756 0x2a3c10f82eb05d2 0x1f4c3e38aa10eca 0x24444df835d0f9a)) (q (w 0xf54154824900c6 0x1d04336833b0d3e 0x3140558afb011a 0x4140038017004a) (w 0x19b445e4079803e 0x16a400386a907da 0x31457d8a67002e 0x286a046c0790156))) (q (q (w 0x1142d380fb1ac2 0x5c555869f2076 0x286a022c0070492 0x1143a08911049e) (w 0x2ac03c808d15f6 0x1160568017018a 0x2f5a03cc0ad0155 0x5ac0db80110b26)) (q (w 0xdbc13a8029005e 0x4341c88f6b072e 0x20a414e401183fa 0x30042d3845b10ae) (w 0x2fcc5558a4b034a 0x4457d8a671436 0x904154801f002e 0x114003869f00f2)))) (q (q (q (w 0x286c06389108023 0x1c34f824115f6 0xa600880790676 0xdbc4a28ffb114d) (w 0x46c5728391072e 0xa60228029034a 0x2442017c191002d 0xbc046ca670702)) (q (w 0xa40088045034a 0x168c32581fa805f 0x292c71a89b30486 0x3f6c02d81e715fa) (w 0x299c50d89110e26 0x44014802f15f6 0x114012801f002e 0xcec003866d0482))) (q (q (w 0x1d1c00b874100f2 0xd2c0664011802e 0x2562014c097004b 0x440148025804a) (w 0x74400f4029803e 0x2d9441b402f8022 0x1d6427780130016 0x11a439582c50b12)) (q (w 0x44003802f0e52 0x1b4488402f818a 0xa40178a3f03a2 0x4400f8007018a) (w 0xbe1a583428053 0xa600b87470051 0xa6c00681c10795 0x255c40281d503fe)))))) (q (q (q (q (q (w 0x116008801f0522 0x1ec03381dd0045 0x9f414083d713d6 0xdc59c89cd014e) (w 0x169c07d83f704a2 0x27046aa81ff06b2 0x2a3c01f8bff01f2 0x2a843f287671052)) (q (w 0x30bc3e687d50fa6 0x169c07d82450056 0x2b6c4d240238cda 0xac07d85a70046) (w 0x5ec3c04023848a 0x117c1de8d551b16 0x1f9454783f708b2 0x1f4c0ff83251526))) (q (q (w 0x60c2c283d70f9a 0x1a3c56389cd141e 0x1ca40fa866d06b2 0x8c4f888d3134e) (w 0x1c0628045048a 0x440158029002e 0x8e00b8747003e 0x1f544148bff1431)) (q (w 0x2ffc030402b9686 0x314c3ea876f1052 0x49c1eb8cb90e9a 0xdc57c89cd014e) (w 0x357c0f383f704a2 0xfe1ac85a70ab2 0x243c015823b03fe 0x31475c8a0111ca)))) (q (q (q (w 0x2dfa015c8b11362 0x7fc4a3803f0476 0x24f447987290d1e 0x3ae40158943115e) (w 0x22c451e402b818a 0xb6c020802b129a 0x118430380668057 0x9f4192861f1526)) (q (w 0x18c59c8bdb066a 0x23e201fc3d7048a 0x2a3c7f5803f00ae 0x1f343e98aa10fca) (w 0x9444e689990282 0x1ca434781ff07ee 0x9141548eb90022 0x7c020801f000e))) (q (q (w 0xc9401085fc807f 0x1f541eb8aa10ece 0x30bc4e680a70f9a 0xfdc128803706b2) (w 0x166402081ff134e 0x1ca4336868f0e56 0xfc48289f103ce 0x3140318eb90056)) (q (w 0x7c0148017000e 0x66a010c0ad0046 0x1a4417f894900e2 0x128c602868f0d3a) (w 0x2a3c16582c30d02 0x8c4126823b0f42 0x2844158827009a 0x19ac5ff85551bc2))))) (q (q (q (q (w 0x23a41a580051436 0xd6c2d380fb140a 0x2ffc50d400587ae 0x9140a087d51052) (w 0x7d44e6800512b2 0x26543a380fb14ce 0x2b40468a3e800b 0xa40108a3f000a)) (q (w 0x4400f8017000e 0x2aac3a385f0800b 0x9441be4021802e 0x3dea011c04109ae) (w 0xd5c0118099048a 0x3b439489f70c52 0x9fc72c807d130e 0x5c00380210f3e))) (q (q (w 0x1082010c011003e 0x90c21c402399fe 0x292c2a080231366 0x3b41a583d30e2a) (w 0x2444012895903ce 0x345a011ca671556 0x2044525889708ee 0x30bc75587d5025e)) (q (w 0x286c02d8563000e 0x3fec18540259222 0x136c1ac866d048a 0x244450d805b0ac6) (w 0x1c008802300d2 0x2654533801f1556 0xa600b80050042 0x33e41fa83410d69)))) (q (q (q (w 0x29d43b28f49156e 0x1e3c3c887951542 0x9f454a87e90312 0xa4525812f1066) (w 0x16c01280e101e2 0x1a41ac8a1b0ac6 0x91450288e90856 0x5c00880230cda)) (q (w 0x299c5558911000e 0x140108995003e 0x27341288438804b 0x3b8c60683d7065a) (w 0x3b450d856300b6 0x8c122802503ce 0x5c5338aab1222 0x844ca8011003e))) (q (q (w 0x160568007000a 0x12f45da802d1bbd 0x1d1c04780b104c2 0x7e008801f002e) (w 0x344c2bc8d351431 0x5c0038051007a 0x7c0088729011e 0x2ec1534007815a)) (q (w 0x11041288037016a 0x7e130834b09ae 0x299a010c0370875 0x106a011c08f0e8e) (w 0x5a012c54309ca 0x4400280070046 0x3424a80cc800b 0x7c424a8438800f)))))))) (q (q (q (q (q (q (w 0x12003c0070876 0x13a406b40058086 0x12443f40118a8a 0x8e098821c802f) (w 0xa639582c5158d 0x12015c053091d 0x119c1ce402d8c32 0x1bc035403d8c6e)) (q (w 0x2eb41348ddf0726 0x1cec06289570cfe 0xfe002814d0bf2 0x56407581db0191) (w 0x4bc1898b9b02ae 0x22543b5888b1542 0x16dc4f9404380b6 0x13c444183071ece))) (q (q (w 0x11600283b505f6 0x41fc08e822d021d 0x116002826f008a 0x377c23683ab1ecd) (w 0x1402285f9072a 0x1362ba85228093 0x1247aa833d15bd 0xb82024c0050bf2)) (q (w 0x9e40a8822f0536 0x395412f836f00a3 0x11402480dd20fe 0x29241b085510e0e) (w 0x286402a89cd00b6 0x17e43a08059062a 0x31400289b1029a 0x3e3201fc03f0e76)))) (q (q (q (w 0xfe01f80458e76 0xc1c7b3846b0105 0xbec29484f1110e 0xebc37d4049800a) (w 0x1d1c024811d045a 0x144ca85f904de 0x14541b388ce8093 0x119c1c982c70526)) (q (w 0x9a431b83af00d6 0x142fc867f175a 0x142fc803c80a7 0x16dc27a804a807b) (w 0x4bc0288e548097 0x221c6cb801d1496 0xe4c06e811d0212 0x16c0a987010096))) (q (q (w 0x53402989591436 0x17e418a89cf06c2 0x229a00ec0051366 0x11b408e86390a62) (w 0x142fc801d075e 0x4240268d96803b 0xebc44384510096 0x74139825f071e)) (q (w 0x256419d87471436 0x5342fc804900a6 0x299c7498005132a 0x17e4213401d807e) (w 0x1cec062403f800a 0x1458982f08093 0x14639d890e809b 0x1d04029c4e702fd))))) (q (q (q (q (w 0x12400e850100a2 0x1d1c0294049800a 0x244400289950a02 0x7600e804914ce) (w 0x7b44bf40498082 0x9a400240518092 0x15e31c800480a7 0x12030c6310009)) (q (w 0x119c00240678c5e 0x1ae235800480d3 0x12036c25f0009 0x964002406f84e6) (w 0x1e6316800480e3 0x1203dc62b0009 0x2eb4002407d8c6e 0x23660a80048107))) (q (q (w 0x12047ce130009 0x3c8c00240979c0e 0x28674880048133 0x12051ce3d0009) (w 0x1ce400240ab9192 0x2c67e58004815b 0x1205ac0d50009 0x2d6400240bb9eaa)) (q (w 0x31e2958004817b 0x12064c71d0009 0x19f400240cd95d6 0x3464618004819f) (w 0x1206acb4f0009 0x22cc0024035806a 0x37e2fc800481af 0x1204ac0950009)))) (q (q (q (w 0x19fc00240e19396 0x39e261800481cb 0x12075c5370009 0x160c00240f18602) (w 0x3d60af800481e7 0x1207bc1710009 0xdd400240f99a32 0x3fe12e800481fb)) (q (w 0x12080c3a90009 0x14f40024103844e 0x41e1798004820b 0x12085c9f30009) (w 0x9bc002410f8a16 0x48613280048237 0x12093c2710009 0xb4094412b83c2))) (q (q (w 0x34e06980048253 0x12096cf670009 0x83c002412f85ae 0x4ce1ce80048263) (w 0x94a002c0650009 0x1144002402d805a 0x4740848016800b 0x378c0378004802f)) (q (w 0x37c15f4017802e 0x15d408880ca80cb 0x1cf403280150162 0x1200bc0171f1a) (w 0x4540758de300da 0x1440248e93002e 0x1a42374005803a 0x160738004802f)))))) (q (q (q (q (q (w 0x392a00ec187035d 0x2c403e4049847a 0x19633b8c7880a3 0x37c04a801700f9) (w 0x2c4030401781ca 0x37c151844f018e 0x18609380ff0242 0x1a6487804713c9)) (q (w 0x165c00680d90319 0x12c2db87df03fe 0x394041805109ea 0x16c7d6404b81be) (w 0xec07689570faa 0x154402c80070096 0x286403480551492 0x16c131404b921e))) (q (q (w 0x255c32b8295047a 0x28640258017007a 0x1d04002873b121e 0x12e39d89b0807b) (w 0x1f3c189403d807a 0x154076803b1492 0x1a44ab800700b6 0x12c39d890f1432)) (q (w 0xf43a080050242 0x14624080d08097 0x255c19d8cf91431 0x1d941d1827900a2) (w 0x1f343e980551542 0x243c619835900b2 0x8c4031873b1362 0xf43a0804b000a)))) (q (q (q (w 0x9440e7403d8e42 0x1f5c0038c45139e 0x1c041bc870f112a 0x26cc02389e702a6) (w 0x273a025c03d1222 0x1f441ea8051862a 0x1244ac80170462 0xde438788950f82)) (q (w 0x1d1c50d81530096 0x1c04023835913ce 0xf448889b3000a 0x17c453340178762) (w 0x10400bc03d002e 0xf61d68047067e 0xf400b804100d1 0x12671c89f6807b))) (q (q (w 0xe9c0238041067d 0x5e0738017007a 0x171a01ec0df1151 0x2d425040478b6e) (w 0x12e27a8aa701ee 0x221a02ac06b1b2d 0x18407f8067026a 0x11c02a8103007e)) (q (w 0x139c3a489e70416 0x5c06f873b0e8e 0x148202ccef300ab 0x18407f80671c1a) (w 0x11c0858103007e 0x5c27380df0416 0x15453380591f1a 0x3a6c18a811680ab))))) (q (q (w 0x8202cc315067e 0x8600b820b0066 0x82c273873b0071 0x22841604033802e) (w 0x1a8c14a871b14fa 0x26c44ab89cd0592 0x82c010803314ce 0x1400b84e700aa)) (w 0x382002c08700b2 0x140224021852e 0x1602080051d26 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,136351723749416),(1,118761215754336),(2,1135043459834978406),(3,12952371228),(4,56221470840213115388338220),(5,14631403653),(6,12953575583),(7,16913006713),(8,2535603290470436158144933796544572),(9,14631403667),(10,14631403683),(11,14295433318),(13,28683330116921588575559842968912562771877379047430),(14,66499000473366203498332188),(15,106115020169260),(16,130853629141094),(17,1764733060227308270370662765346820),(18,1135006622168350764),(19,869299193499090972),(20,1139512972521406492),(21,812120101089475198925517692933),(22,27038940019215711943564555419314568451181684768772),(23,869287647083069468),(24,14228693133),(26,127557577384100),(27,12953575568),(29,11363757329598631878681),(30,8560181062994285052006),(31,1062969373122396262),(32,1581239),(33,282115671689291083671831127948179399025190536592171014),(35,986407079945437280),(36,139104127500466),(37,8338914728396662988953),(38,1116992223659065464),(39,1924905700249282627925939144232148465575876016908993167366),(40,138551418126394),(41,12148088997),(43,129757540286628),(46,88520954478620),(47,623988580995118677026908405789),(49,974901),(50,11275280489),(53,15906480172),(55,12148056197),(56,11342749859),(59,11068393250537116868637),(60,15906709669),(61,15906709701),(62,127558517031076),(63,79724056453164),(64,79724055724060),(65,1044959372659466373),(66,66196658576709775656747037),(67,16913465441),(68,918811848412078109),(69,74960042400644255386411033),(70,12148162729),(71,12148088980),(72,2693463350283608498201),(73,36558070200627937442969352434000166940),(74,129753714819174),(75,1139538263301980323),(76,1044935180450701445),(77,106114214731804),(78,4828252907569507753503134519829415295063326724),(79,9150314727822211350556),(80,1139547061073166456),(81,1482915),(82,9335043410326734798996),(84,3457018419702903449931891432092215770332995600),(85,792726454291021926),(86,1139510765376946229),(87,138555109670977),(88,14631477445),(89,106113677393948),(92,1712269),(93,1116992224464355448),(94,1044941227764621445),(96,12544200349672429297683),(98,12080578612),(100,116010624786578),(102,107763482263654),(103,16712015974),(104,108862993907814),(105,12282404966),(106,139103791849574),(107,129757942939750),(109,8338892208197959377074),(111,1859686),(113,84628054382817221684649992),(114,15637749862),(115,2039910),(116,1139456889307177005),(120,1044931881915850885),(121,14094319718),(122,9298077855236743807021),(124,1116985627394588792),(126,1017921280072982637),(128,2072620),(130,1062957275541192748),(131,136351589802104),(134,99516071190556),(135,139099563147308),(139,1572985),(140,95668316930076),(141,12148056108),(143,986393883993645111),(144,11342749740),(145,11363577185613537189917),(148,32040297801453765893603332),(149,14094344355),(150,990909028023566469),(151,1116995524073037944),(152,1139530566787604576),(153,9298203960424356692013),(160,11363460090922572947476),(161,819742003801809042),(163,1693419988264329289),(167,13872496543862660702233),(177,83571205996568),(190,36573252940544623472123945),(192,99516070953004),(198,837756402512576541),(207,12544200348022356516869),(209,11400583292892121530416),(210,14228562004),(211,9150539907251877355541),(212,15385147555811403669533),(213,84629271813875194875027476),(216,100067638714487),(219,990879888884989980),(220,118761014427744),(223,36574359835272035051053081),(225,2535538911241274398373068421914649),(228,1396168114978594847),(230,1825605051164074658084740332044292),(234,238),(235,3166831053069703132748883200831401373210902534),(255,190),(257,4612172457768638652436),(261,106113677860960),(262,106113677795424),(267,981901280690511961),(268,13872496525718638207017),(272,163424709612943488351884935172),(274,4300331404681534668342504513257517),(276,7932883670949271076960),(277,115459929432166),(287,126033652970105136648265733),(296,12953575611),(310,121504357154844),(324,106114684026908),(325,12544200349122673844244),(326,121510732496924),(330,11363757329598632009769),(332,106115624018016),(333,16040452198),(338,1017922379182293094),(348,121509792972828),(350,53501203269633363779174548),(354,139103053766684),(356,9298276008119836844077),(362,136347495768105),(365,103),(366,37782178872765186451062813),(367,309511609325629358112036331545),(382,792727003912568876),(386,1062946280089681964),(388,16979329052),(394,1581243),(395,14631403719),(407,990910129816936476),(415,1572928),(420,837768494790975533),(421,106114751733804),(425,797232802831663149),(431,3394597273063037247507),(434,124824727087445609443172371),(435,121509726691477),(444,138546787590249),(445,12752117862),(446,981896881436541108),(449,115461003173990),(483,1581200),(484,9335038907825880506464),(486,968380035307593881),(487,118757994397792),(509,106114684493920),(518,7674714822310257369228),(536,1139547061006016632),(545,89070240825411),(550,108312768168068),(551,109412279795844),(567,138554371571757),(576,1753287),(586,106114751643692),(592,120407396073604),(598,126033911292098154030465044),(616,89070240825351),(624,114912723607648),(625,14027423841),(627,119311307055200),(639,299608088568588428247082311721),(696,119311441272928),(709,1135006066237988909),(711,1022641234502095135462077472788),(732,139103053766752),(739,120960775880800),(740,120960239009888),(751,9298154428528259072029),(755,8080435104440829116518),(766,51509978324425546537373823031492870148),(768,139104060285024),(804,131407277514854),(809,1044959371652808806),(810,1071980969417031782),(820,124826203092707527279206455),(877,1393943591513905930966338069691375994540335124),(913,462801633251041998659313081271926728556550),(930,139104864895072),(942,163424709428498568361369796612),(946,3481897),(949,3547417),(959,180759195041015678651917811721),(960,262470491963644302907209203716),(962,128451984121095870547787811),(963,3763523139640452431888),(972,136352327729249),(976,3547421),(992,3547433),(996,3481901),(997,3547437),(1003,3547445),(1010,3383611),(1032,3514697),(1038,3481969),(1042,3449173),(1044,3514709),(1084,106114550341728),(1088,16980336736),(1089,1116981777828708472),(1091,1134996176338190460),(1110,106114751733918),(1188,2150123604822501335320604474130436),(1189,119860459012136),(1228,102266795630643),(1254,12483231802),(1260,119860459208768),(1301,136354073247864),(1336,13577880057941779415088),(1338,3416373),(1339,3088693),(1342,3449141),(1347,3416405),(1349,1387141674270367764),(1360,3383607),(1363,124259512311955),(1382,990910679572750483),(1396,136904768659609),(1417,12147957907),(1426,12148088995),(1436,1396149973036736550),(1441,1387138925356941332),(1445,88521357598816),(1461,1044931881915932808),(1473,14631403592),(1493,10920940890739064381445),(1496,1139531116543770772),(1517,11437512782895236112425),(1557,126033911292098154500366356),(1562,12544339963460102823956),(1569,139102919499930),(1573,981896881436475563),(1580,227807566732857313112256561172),(1615,257507548283359593711190442004),(1628,11363577187812694728733),(1673,139104864895004),(1680,119860459126838),(1736,11363577188362718978073),(1738,84628054184644544429195281),(1743,11437512782895235981337),(1747,89464347821974261319671843),(1768,124259512262803),(1772,1139547059998621724),(1798,9150544416351278243960),(1810,119860459159610),(1811,990912328639078547),(1820,16980484301),(1827,25691961333322227715874838),(1894,139104060399829),(1930,11363577188362450542621),(1987,138551351017593),(1988,138550545686580),(1990,136352327770232),(2000,11400502217102437416980),(2014,1139547059999383672),(2054,11363577191111229612061),(2093,9297974253752878801020),(2096,10921017453581997228040)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2478455 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1600280af067d 0x10341e340338202 0x26c06a808909c6 0x5c06f80e50106) (w 0xf201cc0050066 0x632022c6530456 0x2b346218539027a 0x15b42de804b065e)) (q (w 0x44c096405589e6 0x11606f804480b3 0x3cc095812d0941 0x37c27a85bd1ba2) (w 0xfa030c017022a 0x29427b80c91c72 0x18405881150a46 0x21402e403f802e))) (q (q (w 0x4c4023804b1696 0x37c3a3804789ce 0x1282025c005002e 0xe0c079837700b2) (w 0x16600b84f50b7a 0xe602580390f31 0x1f4c32a881d14e1 0x374706838b0456)) (q (w 0x37c347807b1762 0x14074804b002e 0x3b3427a80330a02 0x11416a823d0676) (w 0x154240803912ae 0xcc00b80df09ea 0x286400280c509b6 0x28421840338096)))) (q (q (q (w 0xce02580050066 0x12c0028fbd007d 0xe401980468073 0xce002801701be) (w 0x12c01980410f31 0x1401980590262 0x33c5744005802e 0xc12002c017000a)) (q (w 0x179c05540178062 0x412018c0e501e2 0x14090834b002e 0xce0298094802f) (w 0xdc404c844d0199 0x234592808f00a6 0xa6c010403981ca 0xa618a80288043))) (q (q (w 0xfe1cb806f110d 0x8c422a8fa10711 0x116072809501ae 0x21c3a38dd90e5d) (w 0x284162872a808f 0x11e3a38087008e 0x1d1c04380290f31 0x20ac3eb8f148053)) (q (w 0x3e406684550a26 0x11405080df154e 0x155408783ed01f6 0xd6401485a71432) (w 0x1451e80c51362 0x6a022c747010e 0xfdc01b8b39014e 0x7fc37487db0fca))))) (q (q (q (q (w 0x32e462c8c2b0f9a 0x3ec2d3835911ca 0x3141f68005147a 0x155408782a9139a) (w 0x28f44d880291432 0x1140438747000a 0x17ca00dc7470f32 0xadc3bf81c903ba)) (q (w 0xd7c3ed87b9108e 0xcec1f68c9f095a 0x169c07d8101047a 0x6c4ab86790052) (w 0xd6450c855509b6 0x1451e8a01018a 0x6e04387471362 0x21ec36e40298072))) (q (q (w 0x286426d8679013a 0x75444186bd0032 0x15640778dd10256 0x243c34780a10b22) (w 0x41c19d87290e56 0x28f450080df0202 0xa44d88957000a 0x11c043801b0e8e)) (q (w 0x312c14680928033 0x1ac04082fd0012 0x10ec00b800d006e 0x464002834b0242) (w 0x2600c83150042 0x51c1ea8a771b21 0x28fc0b18a1b139e 0x6c40048f890e76)))) (q (q (q (w 0x2600c8315000a 0xfdc09282bd0871 0x34413c839f0746 0xe1406e82290902) (w 0x222c44a8aa10fae 0x286c4e7814707aa 0x266439d8a3f1366 0xc54004802f1f12)) (q (w 0x8408c80050362 0xaa004c00f0032 0x8d4157401788ba 0x2cc2e3401b84fa) (w 0x6dc05b83528043 0x9c13680dd06f6 0x1f5c4e78b4304a2 0x8f427f88950b16))) (q (q (w 0x25641ac855b0432 0x1cec51f89b31436 0x1400c80b3000e 0x260078f890012) (w 0x403465c805113cd 0x286c0a388950fae 0x1cec4d98005147e 0x267c480090362)) (q (w 0x1f425d8133003d 0xcc07280df00a6 0x140728034801f 0x1174016401f8236) (w 0x149c07184930f0e 0x13542c0805b037e 0x9b42e480211436 0x2814474837f0166)))))) (q (q (q (q (q (w 0x22543e0876b0abe 0x2f6c6cf88931022 0x58c0a7888b1542 0x1451f8379004a) (w 0x25643808315139e 0x26cc00c8009003e 0xcb421f40218e76 0x17f43ae83f7056a)) (q (w 0x10c0ec8787002e 0x365450d81ab00b6 0x2f6c01080ef06ca 0x1dac3e088111b3e) (w 0x222c44a88931542 0x273c2af814f06c2 0x10ac012831502c6 0xde450288e9147e))) (q (q (w 0x7c4ac8701000a 0x1cec4d980190012 0x3e1a00bc73b1f0e 0xa941a9401f801e) (w 0xdc0df843d08ee 0x367c3ae80a709be 0x418413c8315139e 0x2cc50d805b01c6)) (q (w 0x157c19d8a0501be 0x2eac3b5888b1542 0x1c040a788950f82 0x7c4ac89b3147e) (w 0x286a010c00506f2 0x2eac01080ef013a 0x157c0a788950f82 0x1c0451f8379140a)))) (q (q (q (w 0x26cc00f8959000a 0x28c82d803e803f 0xd9c07a40219626 0xc2e380bf02ea) (w 0xe2b883cf0372 0x3e1c00f80211221 0x64004873b002e 0x25ec05682248013)) (q (w 0x7e0388096802f 0x128427e8e2701e5 0x7c1be85b9017a 0x35418a81ff006e) (w 0x2a200fc00501ca 0x222c44a8aa10f82 0xdf2010c677029e 0x8c4c580258792))) (q (q (w 0xfdc01b83a1014e 0xd8445a898103fe 0x25f400f893b17b6 0x9e71c86008047) (w 0x8fc0b18da70045 0x22340108aa10f82 0x51c1b0888b112a 0x24ec4c2897d0676)) (q (w 0x1c8400289891302 0x19418481010362 0xdc05383f7003e 0x28d2010c02703fe) (w 0x2442a78163004a 0x144a68a0f02fa 0x266400f80270e42 0x8e080830907da))))) (q (q (q (q (w 0x24042a380251421 0x22340a3814f0e1e 0x84011812314ea 0x19418481010362) (w 0xc5400b8027003e 0x240028101003e 0x27200bc1170032 0x6ec0eb401f81de)) (q (w 0xe7c05380dd0eba 0xfdc01b83970742 0x30400f81630532 0x2a1c11f8bdb1b4e) (w 0x223455087a10f82 0x85c0a3888b112a 0x38941ab80791706 0x1c0418a8049007a))) (q (q (w 0x134422186770676 0x542cc894b1a42 0x9c18b800b0026 0x22040d287290e56) (w 0x1c8401c81010612 0x16e4024400b800a 0x47c394836d0e56 0x1d24013899b13b2)) (q (w 0x6400480170016 0x2e15c8a2a8013 0x67a009c10d0099 0x5dc11085970b32) (w 0xef450c830f0436 0x1f944148b390776 0x1f343ea84f91542 0x70c6c88e471492)))) (q (q (q (w 0x2734053871b07b2 0x7fc1fb8251006e 0x640028a3d1402 0x5600489b106b2) (w 0x7fc01b84e11455 0x5e2e480190012 0x1c35182030b32 0x640598315139a)) (q (w 0x243c00a8005034e 0x255a00ac009018a 0x1a4c08287810036 0x1a3c36c86a30dae) (w 0x1ba427588a10e4a 0x1ee422a845708ba 0xb7c16e835f14fa 0x16bc1f8803b0352))) (q (q (w 0x243c50c855d002a 0x1451e8a0111ca 0x244d880c506b2 0xc404f801c802b) (w 0x30c00480e516d6 0x17240ff8037017e 0x7600c820b051a 0x1a8c19d81a30529)) (q (w 0x744ab8679000e 0x172435e84d50172 0x3144d8828d03aa 0x286400c80150416) (w 0x6400b40078012 0x5400c820b002f 0x24003800b000e 0x22b41fd40078032))))))) (q (q (q (q (q (w 0x6c027401d801a 0x2a843f2876517b6 0x1b6435186930d42 0x2a2c10187cd0fa6) (w 0x1c6c00e89570cf2 0x94401b89cd014e 0x2804472858503fe 0x5403180191362)) (q (w 0x1451e80fb0b5e 0x299c062800707e2 0x171a00dc0091432 0xa2c524857100be) (w 0x6c54587d51052 0x16bc07d83f11432 0x31400a820b000e 0x2451e8a671362))) (q (q (w 0xa22003c019000a 0x7fc2e480370186 0x5a00ac0b3051a 0x2c00c80150166) (w 0x2e0048019002a 0x4cc03f849505f9 0x4ac32482e3089e 0x70c52484f90a7e)) (q (w 0xdc4e6814307be 0xa6c1fb8251001a 0x37440ea81ff0176 0x1451e80df093e) (w 0x1c4d8890f14ce 0x3600580090032 0x83443c803706f5 0x46c19d86da802b)))) (q (q (q (w 0x12e407e80570462 0x5400b85df097e 0x3bc0068a190aba 0x28f406f890f0016) (w 0x3c4ab8a67000a 0x2e0048019000e 0x15c52484550021 0x11bc05d8a190006)) (q (w 0x82c06f849f1ba2 0x640c086a30592 0x1451e80130b5e 0x2c09789cd0e36) (w 0xe0048a67000e 0xb4416981290cd1 0xba4274870700ea 0x8c40608a4905d6))) (q (q (w 0x6e402b85410ae2 0x5c2ef84bf0972 0x22843e588250006 0x1c6c392889b114a) (w 0xb24351833b0b5e 0x6041058013139a 0x3c4ab800b025e 0x26c447280df000e)) (q (w 0x2451e8a670032 0x245338f8d000a 0xe00c80090e8a 0x100c06d40078082) (w 0x1406f8373079a 0x2e00381168013 0x1c7c6400d9432 0x404003c00b14ce))))) (q (q (q (w 0x2c6898006801f 0xaa4487808b0023 0x3c001800b0002 0x1c8c13d87848027) (w 0x1a5403981791292 0x73417482e7077e 0x144c03b86ed08ba 0x163c61a80c10a1a)) (q (w 0x15543f288290f92 0x343e687d50fa6 0x4407d85a70282 0x244e6834906b6) (w 0x2804472833b0026 0x3c11e8005147a 0x2c06280030002 0x1d12000c00b0f32))) (w 0x34c00080070016 0x16d80e70006 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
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
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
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
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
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
  intro h28 h56 h58 h63 h64 h92 h94 h100 h111 h117 h120 h122 h123 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478455 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3644,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z798,Z4097,Z798,Z798⟩,(R Z1577 u63 63),(R Z2487 u128 128)⟩,⟨⟨Z287,Z3840,Z287,Z287⟩,Z922,(R Z1813 u100 100),Z2682⟩,⟨⟨Z469,(R Z3948 u100 100),Z469,Z469⟩,(R Z1126 u94 94),Z2117,(R u57 Z3003 57)⟩,⟨⟨Z628,Z4020,Z628,Z628⟩,(R Z1309 u28 28),(R Z2273 u100 100),Z3385⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3707,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z840 65),Z4115,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1598,(R Z2565 u58 58)⟩,⟨⟨(R u71 Z330 71),Z3876,(R u71 Z330 71),(R u71 Z330 71)⟩,Z961,(R u101 Z1898 101),(R u56 Z2767 56)⟩,⟨⟨Z490,Z3966,Z490,Z490⟩,(R u71 Z1169 71),(R Z2167 u122 122),Z3158⟩,⟨⟨Z680,(R Z4038 u100 100),Z680,Z680⟩,(R Z1364 u28 28),Z2339,Z3458⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3753,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z877,(R Z4139 u63 63),Z877,Z877⟩,(R (R (R Z1658 u92 92) u94 94) u128 128),Z2618⟩,⟨⟨(R u71 Z368 71),Z3909,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1012,(R u101 Z1940 101),(R u56 Z2810 56)⟩,⟨⟨Z535,Z3984,Z535,Z535⟩,(R u56 Z1201 56),Z2223,(R u64 (R u56 Z3278 56) 64)⟩,⟨⟨(R u7 Z716 7),Z4055,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1484,Z2365,Z3515⟩⟩,⟨⟨⟨Z164,Z3789,Z164,Z164⟩,⟨Z901,Z4159,Z901,Z901⟩,Z1729,(R u56 Z2653 56)⟩,⟨⟨Z443,Z3928,Z443,Z443⟩,(R (R Z1073 u69 69) u117 117),Z2052,(R u57 Z2920 57)⟩,⟨⟨Z577,Z4001,Z577,Z577⟩,(R u57 Z1248 57),Z2240,Z3331⟩,⟨⟨Z765,Z4073,Z765,Z765⟩,Z1511,Z2381,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3652,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z802,(R Z4101 u63 63),Z802,Z802⟩,Z1583,(R u57 Z2497 57)⟩,⟨⟨(R Z298 u69 69),Z3855,(R Z298 u69 69),(R Z298 u69 69)⟩,Z935,Z1833,(R (R Z2699 u100 100) u120 120)⟩,⟨⟨Z476,Z3953,Z476,Z476⟩,(R u7 Z1135 7),Z2135,(R Z3024 u63 63)⟩,⟨⟨Z635,Z4025,Z635,Z635⟩,(R Z1313 u58 58),(R u37 Z2285 37),Z3401⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3713,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z849 65),Z4126,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1605,Z2571⟩,⟨⟨(R u7 Z335 7),Z3896,(R u7 Z335 7),(R u7 Z335 7)⟩,Z970,(R u37 Z1911 37),Z2771⟩,⟨⟨Z497,Z3971,Z497,Z497⟩,(R u71 Z1175 71),Z2189,(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128)⟩,⟨⟨Z691,Z4042,Z691,Z691⟩,Z1379,Z2345,Z3483⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3762,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z882,Z4144,Z882,Z882⟩,(R u37 (R u1 Z1677 1) 37),Z2626⟩,⟨⟨(R u1 Z389 1),Z3914,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1021 u92 92),(R u37 (R u7 Z1971 7) 37),(R (R Z2853 u117 117) u120 120)⟩,⟨⟨Z544,Z3988,Z544,Z544⟩,Z1213,Z2227,(R u64 (R u56 Z3282 56) 64)⟩,⟨⟨(R u7 Z725 7),Z4059,(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R Z1497 u94 94) u125 125),Z2369,Z3531⟩⟩,⟨⟨⟨Z184,Z3806,Z184,Z184⟩,⟨Z905,(R Z4166 u63 63),Z905,Z905⟩,Z1756,(R u56 Z2658 56)⟩,⟨⟨Z450,Z3935,Z450,Z450⟩,Z1098,(R u57 Z2067 57),(R u57 Z2924 57)⟩,⟨⟨Z585,Z4007,Z585,Z585⟩,(R u57 Z1254 57),Z2250,Z3338⟩,⟨⟨Z775,(R Z4078 u63 63),Z775,Z775⟩,Z1515,(R Z2406 u63 63),Z3601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3658,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z807,(R Z4106 u100 100),Z807,Z807⟩,Z1588,(R u121 Z2516 121)⟩,⟨⟨(R u7 Z315 7),Z3862,(R u7 Z315 7),(R u7 Z315 7)⟩,Z945,Z1843,(R u56 Z2754 56)⟩,⟨⟨Z480,Z3958,Z480,Z480⟩,(R u7 Z1143 7),(R Z2142 u58 58),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z652,Z4029,Z652,Z652⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),(R u101 Z2307 101),Z3433⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3721,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z864,(R Z4130 u63 63),Z864,Z864⟩,(R u64 Z1610 64),(R Z2588 u122 122)⟩,⟨⟨(R u7 Z342 7),Z3900,(R u7 Z342 7),(R u7 Z342 7)⟩,Z993,(R u101 Z1932 101),Z2798⟩,⟨⟨Z509,Z3975,Z509,Z509⟩,Z1187,Z2195,(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨(R Z701 u94 94),Z4047,(R Z701 u94 94),(R Z701 u94 94)⟩,(R (R Z1389 u92 92) u123 123),Z2349,Z3500⟩⟩,⟨⟨⟨Z156,Z3776,Z156,Z156⟩,⟨Z887,Z4148,Z887,Z887⟩,(R u101 (R u65 Z1703 65) 101),(R Z2642 u123 123)⟩,⟨⟨(R u65 Z418 65),Z3920,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1028,(R u101 (R u71 Z1997 71) 101),(R u56 Z2862 56)⟩,⟨⟨Z564,Z3992,Z564,Z564⟩,Z1225,Z2232,Z3319⟩,⟨⟨(R u71 Z742 71),(R Z4064 u63 63),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1503,Z2373,Z3566⟩⟩,⟨⟨⟨Z247,Z3826,Z247,Z247⟩,Z909,(R Z1760 u100 100),Z2662⟩,⟨⟨Z454,Z3939,Z454,Z454⟩,Z1106,(R u57 Z2080 57),(R u57 Z2928 57)⟩,⟨⟨(R Z596 u92 92),Z4011,(R Z596 u92 92),(R Z596 u92 92)⟩,(R u121 Z1271 121),Z2256,Z3352⟩,⟨⟨Z787,Z4085,Z787,Z787⟩,Z1519,(R u64 Z2451 64),Z3615⟩⟩⟩,⟨⟨⟨⟨Z35,Z3665,Z35,Z35⟩,⟨(R u1 Z814 1),(R Z4111 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1592,Z2541⟩,⟨⟨(R u71 Z320 71),Z3868,(R u71 Z320 71),(R u71 Z320 71)⟩,Z952,(R u37 Z1880 37),Z2760⟩,⟨⟨Z484,Z3962,Z484,Z484⟩,(R u71 Z1161 71),Z2158,(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨⟨Z675,Z4034,Z675,Z675⟩,Z1341,Z2329,Z3439⟩⟩,⟨⟨⟨Z87,Z3745,Z87,Z87⟩,⟨Z871,Z4134,Z871,Z871⟩,(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z2592 u122 122)⟩,⟨⟨(R u71 Z364 71),Z3905,(R u71 Z364 71),(R u71 Z364 71)⟩,Z999,(R u101 Z1936 101),(R (R Z2802 u117 117) u120 120)⟩,⟨⟨Z523,Z3980,Z523,Z523⟩,Z1194,(R (R Z2219 u111 111) u123 123),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨Z705,Z4051,Z705,Z705⟩,(R Z1393 u123 123),Z2358,Z3509⟩⟩,⟨⟨⟨Z160,Z3783,Z160,Z160⟩,⟨Z894,Z4153,Z894,Z894⟩,Z1724,(R u56 Z2648 56)⟩,⟨⟨(R u65 Z430 65),Z3924,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1050,(R u56 Z2023 56),(R u64 (R u56 Z2874 56) 64)⟩,⟨⟨(R Z571 u28 28),Z3997,(R Z571 u28 28),(R Z571 u28 28)⟩,(R u57 Z1239 57),Z2236,Z3325⟩,⟨⟨Z758,Z4069,Z758,Z758⟩,Z1507,Z2377,Z3572⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3830,(R Z269 u5 5),(R Z269 u5 5)⟩,Z917,Z1773,(R u56 Z2666 56)⟩,⟨⟨Z458,Z3943,Z458,Z458⟩,Z1114,(R u121 Z2102 121),(R u121 Z2944 121)⟩,⟨⟨Z602,(R Z4016 u63 63),Z602,Z602⟩,(R u121 Z1279 121),Z2265,Z3373⟩,⟨⟨Z794,Z4089,Z794,Z794⟩,Z1554,(R (R Z2482 u111 111) u128 128),Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3645,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z799,Z4098,Z799,Z799⟩,Z1580,Z2488⟩,⟨⟨Z290,Z3841,Z290,Z290⟩,Z924,(R Z1814 u100 100),Z2688⟩,⟨⟨Z470,Z3949,Z470,Z470⟩,(R Z1127 u94 94),Z2124,(R u57 Z3013 57)⟩,⟨⟨Z629,Z4021,Z629,Z629⟩,(R (R Z1310 u28 28) u58 58),(R Z2275 u100 100),Z3386⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3708,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z843 65),Z4116,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1600,(R Z2566 u58 58)⟩,⟨⟨(R u71 Z331 71),Z3877,(R u71 Z331 71),(R u71 Z331 71)⟩,Z964,(R (R u101 (R Z1904 u69 69) 101) u117 117),(R u56 Z2768 56)⟩,⟨⟨Z491,Z3967,Z491,Z491⟩,(R u71 Z1171 71),(R Z2168 u122 122),(R u64 Z3162 64)⟩,⟨⟨Z682,Z4039,Z682,Z682⟩,(R Z1365 u28 28),Z2340,Z3469⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3756,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z878,Z4140,Z878,Z878⟩,Z1659,Z2619⟩,⟨⟨(R u71 Z370 71),Z3910,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1017 u92 92),(R u101 Z1941 101),(R u56 Z2813 56)⟩,⟨⟨Z540,Z3985,Z540,Z540⟩,(R u56 Z1202 56),Z2224,(R u64 (R u56 Z3279 56) 64)⟩,⟨⟨(R u7 Z720 7),Z4056,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1485,Z2366,Z3524⟩⟩,⟨⟨⟨Z178,Z3791,Z178,Z178⟩,⟨Z902,Z4160,Z902,Z902⟩,Z1732,(R u56 Z2654 56)⟩,⟨⟨Z444,Z3930,Z444,Z444⟩,(R (R Z1075 u69 69) u117 117),(R (R Z2058 u100 100) u120 120),(R u57 Z2921 57)⟩,⟨⟨Z579,Z4002,Z579,Z579⟩,(R u57 Z1250 57),Z2241,Z3333⟩,⟨⟨Z769,Z4074,Z769,Z769⟩,Z1512,Z2383,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3653,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z803,(R Z4102 u63 63),Z803,Z803⟩,Z1584,(R u57 Z2499 57)⟩,⟨⟨(R u7 Z303 7),Z3858,(R u7 Z303 7),(R u7 Z303 7)⟩,Z938,Z1834,(R u37 Z2719 37)⟩,⟨⟨Z477,Z3954,Z477,Z477⟩,(R u7 Z1137 7),(R Z2138 u58 58),Z3052⟩,⟨⟨Z644,Z4026,Z644,Z644⟩,(R (R Z1314 u28 28) u58 58),(R u37 Z2290 37),Z3410⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3715,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z851 65),Z4127,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1606,Z2579⟩,⟨⟨(R u7 Z338 7),Z3897,(R u7 Z338 7),(R u7 Z338 7)⟩,Z973,(R u37 Z1912 37),Z2772⟩,⟨⟨Z499,Z3972,Z499,Z499⟩,Z1177,Z2191,(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128)⟩,⟨⟨Z696,Z4043,Z696,Z696⟩,Z1381,Z2346,Z3488⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3763,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z883,Z4145,Z883,Z883⟩,(R u37 (R u1 Z1678 1) 37),Z2627⟩,⟨⟨(R u1 Z398 1),(R Z3915 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1022 u92 92),(R u37 (R u7 Z1973 7) 37),(R (R Z2855 u117 117) u120 120)⟩,⟨⟨Z545,Z3989,Z545,Z545⟩,Z1219,Z2228,(R u64 (R u56 Z3284 56) 64)⟩,⟨⟨(R u71 Z733 71),Z4060,(R u71 Z733 71),(R u71 Z733 71)⟩,(R (R Z1498 u94 94) u125 125),Z2370,Z3534⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3820,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z906,(R Z4167 u63 63),Z906,Z906⟩,Z1757,(R u56 Z2659 56)⟩,⟨⟨Z451,Z3936,Z451,Z451⟩,Z1102,(R u57 Z2070 57),(R u57 Z2925 57)⟩,⟨⟨(R Z593 u92 92),Z4008,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u121 Z1265 121),Z2252,Z3339⟩,⟨⟨Z776,(R Z4079 u100 100),Z776,Z776⟩,Z1516,(R Z2408 u63 63),Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3660,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z808,(R Z4107 u100 100),Z808,Z808⟩,Z1589,(R u121 Z2523 121)⟩,⟨⟨(R u7 Z316 7),Z3863,(R u7 Z316 7),(R u7 Z316 7)⟩,Z947,Z1844,(R u56 Z2755 56)⟩,⟨⟨Z481,(R Z3959 u63 63),Z481,Z481⟩,(R u7 Z1146 7),(R Z2143 u58 58),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z661,Z4031,Z661,Z661⟩,(R (R Z1338 u92 92) u122 122),(R u101 Z2311 101),Z3434⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3722,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z865,(R Z4131 u63 63),Z865,Z865⟩,(R Z1627 u28 28),(R Z2589 u122 122)⟩,⟨⟨(R u7 Z343 7),Z3902,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z994 u28 28),(R u101 Z1933 101),Z2799⟩,⟨⟨Z512,Z3977,Z512,Z512⟩,(R u56 Z1189 56),Z2200,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R Z702 u94 94),Z4048,(R Z702 u94 94),(R Z702 u94 94)⟩,(R (R Z1390 u92 92) u123 123),Z2351,Z3501⟩⟩,⟨⟨⟨Z157,Z3778,Z157,Z157⟩,⟨Z889,Z4150,Z889,Z889⟩,(R u101 (R u65 Z1704 65) 101),(R Z2644 u123 123)⟩,⟨⟨(R u65 Z422 65),Z3921,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1032,(R u101 (R u71 Z2000 71) 101),(R u64 (R u56 Z2867 56) 64)⟩,⟨⟨(R Z567 u28 28),Z3993,(R Z567 u28 28),(R Z567 u28 28)⟩,(R Z1231 u120 120),Z2233,Z3321⟩,⟨⟨(R u71 Z745 71),Z4065,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1504,Z2374,Z3568⟩⟩,⟨⟨⟨Z261,Z3827,Z261,Z261⟩,Z910,(R Z1761 u100 100),Z2663⟩,⟨⟨Z455,Z3940,Z455,Z455⟩,Z1108,(R u121 Z2093 121),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R Z597 u92 92),Z4012,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u121 Z1274 121),Z2259,Z3353⟩,⟨⟨Z788,Z4086,Z788,Z788⟩,Z1520,Z2457,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3666,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z823 1),(R Z4112 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1594,Z2560⟩,⟨⟨(R u71 Z321 71),Z3873,(R u71 Z321 71),(R u71 Z321 71)⟩,Z954,(R u37 (R Z1888 u5 5) 37),(R u56 Z2764 56)⟩,⟨⟨Z485,Z3963,Z485,Z485⟩,(R u71 Z1163 71),Z2161,(R u57 Z3112 57)⟩,⟨⟨Z677,Z4035,Z677,Z677⟩,Z1358,Z2330,Z3445⟩⟩,⟨⟨⟨Z88,Z3746,Z88,Z88⟩,⟨Z873,Z4135,Z873,Z873⟩,(R (R (R Z1655 u92 92) u94 94) u128 128),Z2594⟩,⟨⟨(R u71 Z365 71),Z3906,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1000,(R u101 Z1937 101),(R (R Z2803 u117 117) u120 120)⟩,⟨⟨Z525,Z3981,Z525,Z525⟩,(R u56 Z1195 56),(R Z2220 u123 123),(R u64 (R u56 Z3275 56) 64)⟩,⟨⟨(R u7 Z710 7),Z4052,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1469,Z2359,Z3510⟩⟩,⟨⟨⟨Z161,Z3784,Z161,Z161⟩,⟨Z895,Z4155,Z895,Z895⟩,Z1726,Z2649⟩,⟨⟨(R u65 Z431 65),Z3925,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1051,(R u56 Z2028 56),(R u64 (R u56 Z2879 56) 64)⟩,⟨⟨(R Z572 u28 28),(R Z3998 u63 63),(R Z572 u28 28),(R Z572 u28 28)⟩,(R u57 Z1242 57),Z2237,Z3327⟩,⟨⟨Z759,Z4070,Z759,Z759⟩,Z1508,Z2378,Z3574⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3832,(R Z270 u5 5),(R Z270 u5 5)⟩,Z918,Z1787,Z2667⟩,⟨⟨Z459,Z3944,Z459,Z459⟩,Z1115,(R u121 Z2106 121),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z605,Z4017,Z605,Z605⟩,(R u121 Z1280 121),Z2268,Z3375⟩,⟨⟨Z795,Z4090,Z795,Z795⟩,Z1559,(R (R Z2484 u111 111) u128 128),Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3647,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z800,Z4099,Z800,Z800⟩,Z1581,(R u57 Z2490 57)⟩,⟨⟨Z291,Z3853,Z291,Z291⟩,Z926,Z1819,(R (R Z2694 u100 100) u120 120)⟩,⟨⟨Z472,Z3951,Z472,Z472⟩,(R Z1128 u94 94),Z2126,(R u57 Z3014 57)⟩,⟨⟨Z631,(R Z4022 u100 100),Z631,Z631⟩,(R (R Z1311 u28 28) u58 58),Z2276,Z3388⟩⟩,⟨⟨⟨Z61,Z3710,Z61,Z61⟩,⟨(R u65 Z845 65),Z4118,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1603,(R Z2567 u58 58)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3879,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z966,(R u37 Z1907 37),(R u56 Z2769 56)⟩,⟨⟨Z493,(R Z3968 u100 100),Z493,Z493⟩,(R u71 Z1172 71),(R Z2169 u122 122),(R Z3183 u58 58)⟩,⟨⟨Z683,Z4040,Z683,Z683⟩,(R Z1366 u28 28),Z2341,Z3477⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3757,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z879,Z4141,Z879,Z879⟩,(R u37 (R u1 Z1666 1) 37),Z2621⟩,⟨⟨Z386,Z3912,Z386,Z386⟩,(R Z1018 u92 92),Z1957,(R Z2832 u63 63)⟩,⟨⟨Z541,Z3986,Z541,Z541⟩,Z1209,Z2225,(R u64 Z3280 64)⟩,⟨⟨(R u7 Z722 7),Z4057,(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R Z1495 u94 94) u125 125),Z2367,Z3528⟩⟩,⟨⟨⟨Z179,Z3792,Z179,Z179⟩,⟨Z903,(R Z4161 u63 63),Z903,Z903⟩,Z1734,Z2655⟩,⟨⟨Z446,Z3933,Z446,Z446⟩,Z1076,(R (R Z2060 u100 100) u120 120),(R u57 Z2922 57)⟩,⟨⟨Z581,Z4004,Z581,Z581⟩,(R u57 Z1251 57),Z2242,Z3335⟩,⟨⟨Z770,Z4076,Z770,Z770⟩,Z1513,Z2389,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3654,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z804,(R Z4103 u100 100),Z804,Z804⟩,Z1585,(R u57 Z2503 57)⟩,⟨⟨(R u7 Z305 7),Z3859,(R u7 Z305 7),(R u7 Z305 7)⟩,Z940,Z1839,Z2722⟩,⟨⟨Z478,Z3955,Z478,Z478⟩,(R u7 Z1139 7),(R Z2140 u58 58),(R u64 Z3058 64)⟩,⟨⟨(R Z646 u69 69),Z4027,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1322,(R u37 Z2291 37),Z3427⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3716,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z856 65),Z4128,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1608,Z2580⟩,⟨⟨(R u7 Z339 7),Z3898,(R u7 Z339 7),(R u7 Z339 7)⟩,Z977,(R u37 Z1913 37),Z2796⟩,⟨⟨Z500,Z3973,Z500,Z500⟩,Z1182,Z2193,(R (R (R Z3208 u94 94) u125 125) u128 128)⟩,⟨⟨(R Z699 u94 94),Z4044,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1384,Z2347,Z3491⟩⟩,⟨⟨⟨Z141,Z3774,Z141,Z141⟩,⟨Z884,(R Z4146 u63 63),Z884,Z884⟩,(R u101 (R u65 Z1692 65) 101),Z2639⟩,⟨⟨Z410,(R Z3916 u100 100),Z410,Z410⟩,Z1023,(R u37 (R u7 Z1974 7) 37),(R (R Z2856 u117 117) u120 120)⟩,⟨⟨Z546,Z3990,Z546,Z546⟩,Z1220,Z2230,Z3317⟩,⟨⟨(R u71 Z736 71),Z4062,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1501,Z2371,Z3563⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3821,(R Z190 u100 100),(R Z190 u100 100)⟩,Z907,Z1758,(R u56 Z2660 56)⟩,⟨⟨Z452,(R Z3937 u63 63),Z452,Z452⟩,Z1103,(R u57 Z2074 57),(R u57 Z2926 57)⟩,⟨⟨Z594,Z4009,Z594,Z594⟩,(R u121 Z1268 121),Z2253,Z3341⟩,⟨⟨Z777,(R Z4080 u100 100),Z777,Z777⟩,Z1517,Z2435,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3661,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z809,(R Z4108 u100 100),Z809,Z809⟩,Z1590,(R u121 Z2529 121)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3864,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z948,(R u37 Z1873 37),(R u56 Z2757 56)⟩,⟨⟨Z482,Z3960,Z482,Z482⟩,(R u7 Z1148 7),Z2152,(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z665,Z4032,Z665,Z665⟩,(R (R Z1339 u94 94) u122 122),(R u101 Z2320 101),Z3436⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3724,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z866,Z4132,Z866,Z866⟩,Z1640,Z2590⟩,⟨⟨(R u71 Z362 71),Z3903,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z995 u28 28),(R u101 Z1934 101),(R (R Z2800 u117 117) u120 120)⟩,⟨⟨Z514,Z3978,Z514,Z514⟩,(R u56 Z1191 56),Z2205,(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨(R Z703 u94 94),(R Z4049 u63 63),(R Z703 u94 94),(R Z703 u94 94)⟩,(R (R Z1391 u92 92) u123 123),Z2353,Z3505⟩⟩,⟨⟨⟨Z158,Z3780,Z158,Z158⟩,⟨Z891,Z4151,Z891,Z891⟩,Z1712,(R Z2646 u123 123)⟩,⟨⟨(R u65 Z424 65),Z3922,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1038,Z2011,(R u64 (R u56 Z2868 56) 64)⟩,⟨⟨(R Z569 u28 28),Z3994,(R Z569 u28 28),(R Z569 u28 28)⟩,(R Z1233 u120 120),Z2234,Z3322⟩,⟨⟨(R u71 Z748 71),Z4066,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1505,Z2375,Z3569⟩⟩,⟨⟨⟨Z264,Z3828,Z264,Z264⟩,Z913,(R Z1762 u100 100),(R u56 Z2664 56)⟩,⟨⟨Z456,Z3941,Z456,Z456⟩,Z1109,(R u121 Z2096 121),(R u121 Z2942 121)⟩,⟨⟨(R Z598 u92 92),Z4014,(R Z598 u92 92),(R Z598 u92 92)⟩,(R u121 Z1276 121),Z2261,Z3357⟩,⟨⟨Z790,Z4087,Z790,Z790⟩,Z1524,Z2472,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3668,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z830 1),(R (R Z4113 u63 63) u100 100),(R u1 Z830 1),(R u1 Z830 1)⟩,Z1595,(R Z2562 u58 58)⟩,⟨⟨(R u71 Z327 71),Z3874,(R u71 Z327 71),(R u71 Z327 71)⟩,Z956,(R u101 Z1890 101),(R u56 Z2765 56)⟩,⟨⟨Z486,Z3964,Z486,Z486⟩,(R u71 Z1165 71),(R Z2164 u122 122),(R u57 Z3123 57)⟩,⟨⟨Z678,Z4036,Z678,Z678⟩,(R Z1362 u28 28),Z2335,Z3452⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3750,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z875,Z4137,Z875,Z875⟩,(R (R Z1656 u94 94) u128 128),Z2615⟩,⟨⟨(R u71 Z366 71),Z3907,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1002,(R u101 Z1938 101),Z2806⟩,⟨⟨Z526,Z3982,Z526,Z526⟩,(R u56 Z1197 56),(R (R Z2221 u111 111) u123 123),(R u64 Z3276 64)⟩,⟨⟨(R u7 Z713 7),(R Z4053 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1470,Z2361,Z3512⟩⟩,⟨⟨⟨Z162,Z3786,Z162,Z162⟩,⟨Z897,Z4156,Z897,Z897⟩,Z1727,Z2650⟩,⟨⟨Z440,Z3926,Z440,Z440⟩,Z1054,Z2029,(R u56 Z2882 56)⟩,⟨⟨Z573,Z3999,Z573,Z573⟩,(R u57 Z1244 57),Z2238,Z3328⟩,⟨⟨Z762,Z4071,Z762,Z762⟩,Z1509,Z2379,Z3575⟩⟩,⟨⟨⟨Z284,Z3833,Z284,Z284⟩,Z919,Z1788,Z2675⟩,⟨⟨Z460,Z3945,Z460,Z460⟩,(R Z1123 u94 94),(R u121 Z2109 121),(R u57 Z3001 57)⟩,⟨⟨Z609,Z4018,Z609,Z609⟩,Z1282,(R Z2270 u100 100),Z3382⟩,⟨⟨Z796,Z4091,Z796,Z796⟩,Z1564,(R (R Z2485 u111 111) u128 128),Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3651,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z801,Z4100,Z801,Z801⟩,Z1582,(R u57 Z2493 57)⟩,⟨⟨Z293,Z3854,Z293,Z293⟩,Z932,Z1822,(R (R Z2696 u100 100) u120 120)⟩,⟨⟨Z473,Z3952,Z473,Z473⟩,Z1129,Z2130,(R u57 Z3015 57)⟩,⟨⟨Z632,Z4024,Z632,Z632⟩,(R (R Z1312 u28 28) u58 58),(R u37 Z2278 37),Z3390⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3712,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z847 65),Z4120,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1604,Z2568⟩,⟨⟨Z334,Z3881,Z334,Z334⟩,Z969,(R u37 Z1910 37),Z2770⟩,⟨⟨Z496,Z3970,Z496,Z496⟩,(R u71 Z1174 71),Z2170,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z689,Z4041,Z689,Z689⟩,Z1378,Z2342,Z3479⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3759,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z880,Z4142,Z880,Z880⟩,(R u37 (R u1 Z1672 1) 37),Z2624⟩,⟨⟨Z387,Z3913,Z387,Z387⟩,(R Z1020 u92 92),(R u37 (R u7 Z1962 7) 37),Z2850⟩,⟨⟨Z543,(R Z3987 u100 100),Z543,Z543⟩,Z1210,Z2226,(R u64 (R u56 Z3281 56) 64)⟩,⟨⟨(R u7 Z723 7),Z4058,(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R Z1496 u94 94) u125 125),Z2368,Z3530⟩⟩,⟨⟨⟨Z181,Z3805,Z181,Z181⟩,⟨Z904,Z4165,Z904,Z904⟩,Z1755,Z2657⟩,⟨⟨Z447,Z3934,Z447,Z447⟩,Z1097,Z2064,(R u57 Z2923 57)⟩,⟨⟨Z583,(R Z4005 u100 100),Z583,Z583⟩,(R u57 Z1253 57),Z2243,Z3337⟩,⟨⟨Z771,Z4077,Z771,Z771⟩,Z1514,Z2395,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3656,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z806,(R Z4105 u100 100),Z806,Z806⟩,Z1586,Z2511⟩,⟨⟨(R u7 Z306 7),Z3861,(R u7 Z306 7),(R u7 Z306 7)⟩,Z943,Z1842,Z2753⟩,⟨⟨Z479,Z3957,Z479,Z479⟩,(R u7 Z1141 7),(R Z2141 u58 58),(R (R Z3076 u28 28) u58 58)⟩,⟨⟨(R Z651 u69 69),Z4028,(R Z651 u69 69),(R Z651 u69 69)⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2299,Z3432⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3718,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z859,Z4129,Z859,Z859⟩,Z1609,Z2583⟩,⟨⟨(R u7 Z341 7),Z3899,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z992 u28 28),(R u37 Z1914 37),Z2797⟩,⟨⟨Z503,Z3974,Z503,Z503⟩,Z1183,Z2194,(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨⟨Z700,Z4045,Z700,Z700⟩,(R Z1388 u92 92),Z2348,Z3495⟩⟩,⟨⟨⟨Z155,Z3775,Z155,Z155⟩,⟨Z885,Z4147,Z885,Z885⟩,(R u101 (R u65 Z1698 65) 101),(R Z2641 u123 123)⟩,⟨⟨(R u65 Z415 65),Z3919,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1025,(R u101 (R u71 Z1988 71) 101),(R u64 (R u56 Z2861 56) 64)⟩,⟨⟨Z547,Z3991,Z547,Z547⟩,Z1222,Z2231,Z3318⟩,⟨⟨(R u71 Z739 71),Z4063,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1502,Z2372,Z3564⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3823,(R Z191 u100 100),(R Z191 u100 100)⟩,Z908,(R Z1759 u100 100),Z2661⟩,⟨⟨Z453,(R Z3938 u63 63),Z453,Z453⟩,Z1105,(R u57 Z2076 57),(R u57 Z2927 57)⟩,⟨⟨(R Z595 u92 92),Z4010,(R Z595 u92 92),(R Z595 u92 92)⟩,(R u121 Z1270 121),Z2255,Z3351⟩,⟨⟨Z782,Z4083,Z782,Z782⟩,Z1518,Z2439,Z3614⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3663,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z810,(R Z4109 u100 100),Z810,Z810⟩,Z1591,(R Z2537 u117 117)⟩,⟨⟨(R u71 Z319 71),Z3866,(R u71 Z319 71),(R u71 Z319 71)⟩,Z950,(R u37 Z1879 37),Z2758⟩,⟨⟨Z483,Z3961,Z483,Z483⟩,(R u71 Z1158 71),Z2156,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z670,(R Z4033 u63 63),Z670,Z670⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R Z2325 u111 111) u125 125),Z3437⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3733,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z868,Z4133,Z868,Z868⟩,(R (R Z1653 u92 92) u94 94),(R Z2591 u122 122)⟩,⟨⟨(R u71 Z363 71),Z3904,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z996 u28 28),(R u101 Z1935 101),(R (R Z2801 u117 117) u120 120)⟩,⟨⟨Z522,(R Z3979 u63 63),Z522,Z522⟩,Z1193,(R (R Z2217 u111 111) u123 123),(R (R (R Z3262 u111 111) u123 123) u128 128)⟩,⟨⟨(R Z704 u94 94),Z4050,(R Z704 u94 94),(R Z704 u94 94)⟩,(R (R Z1392 u92 92) u123 123),Z2356,Z3508⟩⟩,⟨⟨⟨Z159,Z3782,Z159,Z159⟩,⟨Z892,(R Z4152 u63 63),Z892,Z892⟩,Z1723,Z2647⟩,⟨⟨(R u65 Z428 65),Z3923,(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1046 u5 5),Z2022,(R u64 (R u56 Z2870 56) 64)⟩,⟨⟨(R Z570 u28 28),Z3996,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1235,Z2235,Z3324⟩,⟨⟨(R Z754 u111 111),(R Z4067 u100 100),(R Z754 u111 111),(R Z754 u111 111)⟩,Z1506,Z2376,Z3570⟩⟩,⟨⟨⟨Z267,Z3829,Z267,Z267⟩,Z915,Z1765,(R u56 Z2665 56)⟩,⟨⟨Z457,Z3942,Z457,Z457⟩,Z1112,(R u121 Z2100 121),(R u121 Z2943 121)⟩,⟨⟨Z599,Z4015,Z599,Z599⟩,(R u121 Z1277 121),Z2262,Z3372⟩,⟨⟨Z791,Z4088,Z791,Z791⟩,Z1553,Z2474,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3670,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z833,Z4114,Z833,Z833⟩,Z1597,(R Z2563 u58 58)⟩,⟨⟨(R u71 Z328 71),Z3875,(R u71 Z328 71),(R u71 Z328 71)⟩,Z958,(R u101 Z1891 101),(R u56 Z2766 56)⟩,⟨⟨Z488,Z3965,Z488,Z488⟩,(R u71 Z1167 71),(R Z2166 u122 122),(R u57 Z3124 57)⟩,⟨⟨Z679,Z4037,Z679,Z679⟩,(R Z1363 u28 28),Z2336,Z3456⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3752,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z876,Z4138,Z876,Z876⟩,(R (R Z1657 u92 92) u128 128),Z2616⟩,⟨⟨(R u71 Z367 71),Z3908,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1009,(R u101 Z1939 101),(R u56 Z2807 56)⟩,⟨⟨Z529,Z3983,Z529,Z529⟩,(R u56 Z1200 56),(R (R Z2222 u111 111) u123 123),(R u64 Z3277 64)⟩,⟨⟨(R u7 Z714 7),Z4054,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1472,Z2362,Z3514⟩⟩,⟨⟨⟨Z163,Z3787,Z163,Z163⟩,⟨Z899,(R Z4157 u63 63),Z899,Z899⟩,Z1728,Z2651⟩,⟨⟨Z441,Z3927,Z441,Z441⟩,(R (R Z1072 u69 69) u117 117),(R u56 Z2030 56),(R u57 Z2919 57)⟩,⟨⟨Z576,Z4000,Z576,Z576⟩,(R u57 Z1245 57),Z2239,Z3330⟩,⟨⟨Z764,Z4072,Z764,Z764⟩,Z1510,Z2380,Z3577⟩⟩,⟨⟨⟨Z285,Z3839,Z285,Z285⟩,Z921,Z1791,Z2677⟩,⟨⟨Z467,Z3947,Z467,Z467⟩,Z1125,Z2112,(R u57 Z3002 57)⟩,⟨⟨(R Z621 u5 5),Z4019,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1288,(R Z2271 u100 100),Z3384⟩,⟨⟨Z797,Z4092,Z797,Z797⟩,Z1565,(R (R Z2486 u111 111) u128 128),Z3641⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
