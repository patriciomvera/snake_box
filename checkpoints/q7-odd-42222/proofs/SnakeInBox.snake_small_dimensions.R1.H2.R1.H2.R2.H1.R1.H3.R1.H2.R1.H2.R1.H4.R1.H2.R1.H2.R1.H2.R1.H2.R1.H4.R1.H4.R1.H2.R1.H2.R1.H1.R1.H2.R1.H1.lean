import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2369359 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391797) (lf 57349) (lf 57349)) (node (lf 53330676293649) (lf 15033983072) (lf 53330676293649) (lf 53330676293649)) (lf 35738222026805) (lf 53332689952801)) (node (node (lf 110512261177481) (lf 3228009) (lf 110512261177481) (lf 110512261177481)) (lf 125906229436549) (lf 1153027620096835744) (lf 7449976939)) (node (node (lf 29138736029715) (lf 1884167) (lf 29138736029715) (lf 29138736029715)) (lf 90673421238059478307602444) (lf 5436448837) (lf 13577312605488510992432)) (node (node (lf 32437539397651) (lf 105564659515436) (lf 32437539397651) (lf 32437539397651)) (lf 132504104607913) (lf 123709622509769) (lf 3350935))) (node (node (node (lf 1597603) (lf 3440961) (lf 1597603) (lf 1597603)) (node (lf 123708011454617) (lf 15436677192) (lf 123708011454617) (lf 123708011454617)) (lf 68723570810925) (lf 8302034753247350751392)) (node (node (lf 95118293049477) (lf 3482023) (lf 95118293049477) (lf 95118293049477)) (lf 1384489) (lf 117111747322053) (lf 62129722662989)) (node (node (lf 117108257235091) (lf 109961363914776) (lf 117108257235091) (lf 117108257235091)) (lf 1433647) (lf 8707854109071898083468) (lf 2072757)) (node (node (lf 85837127663781805736280084) (lf 12080144436) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12416622741) (lf 14832853147) (lf 3260687))) (node (node (node (lf 10000375941) (lf 3244363) (lf 10000375941) (lf 10000375941)) (node (lf 1351717) (lf 16913129596) (lf 1351717) (lf 1351717)) (lf 139101174472885) (lf 131407277777095)) (node (node (lf 1433745) (lf 3473789) (lf 1433745) (lf 1433745)) (lf 97318121808009) (lf 57729259970569) (lf 139104396091621)) (node (node (lf 1252017190627065862) (lf 10469531676) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 1071953480082866342) (lf 101553901350691461298487312) (lf 1153060608667254972)) (node (node (lf 8117414157133615890572) (lf 109963645616186) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 31339638497305) (lf 105181121531399715726917660) (lf 3490073))) (node (node (node (lf 22541666164741) (lf 3490139) (lf 22541666164741) (lf 22541666164741)) (node (lf 88255274414894044026257412) (lf 125359358771296) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 35738356260913) (lf 7584161865)) (node (node (lf 11879456905) (lf 12885426183) (lf 11879456905) (lf 11879456905)) (lf 102815948431523) (lf 745549) (lf 1648378493627121710)) (node (node (lf 10330428896601853558792) (lf 105564391079976) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 62126769446929) (lf 186923151433748) (lf 141304224555201)) (node (node (lf 14966579351) (lf 116561118134336) (lf 14966579351) (lf 14966579351)) (lf 106115288604825) (lf 9298167940976408625308) (lf 3227941)))) (node (node (node (node (lf 286727) (lf 3522869) (lf 286727) (lf 286727)) (node (lf 88521357631641) (lf 1884355) (lf 88521357631641) (lf 88521357631641)) (lf 33539064504365) (lf 1585320401457250336)) (node (node (lf 7379454317793297612932) (lf 3178861) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1368103) (lf 581699) (lf 16040960235)) (node (node (lf 15944596496389) (lf 16912449543) (lf 15944596496389) (lf 15944596496389)) (lf 103915460059301) (lf 7315497029) (lf 141303419363565)) (node (node (lf 102815008792731) (lf 11543371820) (lf 102815008792731) (lf 102815008792731)) (lf 8855301943827497320616) (lf 123709622493337) (lf 3514795))) (node (node (node (lf 1409359877) (lf 3178821) (lf 1409359877) (lf 1409359877)) (node (lf 8265006124671624773784) (lf 14227767375) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 95509714830349899516968988) (lf 9445746396616225063072)) (node (node (lf 918828891648401540) (lf 3408249) (lf 918828891648401540) (lf 918828891648401540)) (lf 57727112224777) (lf 125907571875973) (lf 62129722466349)) (node (node (lf 117108525703317) (lf 14362542104) (lf 117108525703317) (lf 117108525703317)) (lf 7449485359) (lf 778319) (lf 138553767657652)) (node (node (lf 88521223397517) (lf 13893009460) (lf 88521223397517) (lf 88521223397517)) (lf 846777897163456660) (lf 53332555817045) (lf 3391763))) (node (node (node (lf 13221798021) (lf 3178833) (lf 13221798021) (lf 13221798021)) (node (lf 55528357404707) (lf 123159530176596) (lf 55528357404707) (lf 55528357404707)) (lf 103915996946589) (lf 130857454854342)) (node (node (lf 1187857) (lf 10200743943) (lf 1187857) (lf 1187857)) (lf 8560118005452542083208) (lf 12101532530700077023240) (lf 139104396091565)) (node (node (lf 10671562903) (lf 13892812828) (lf 10671562903) (lf 10671562903)) (lf 62125695688749) (lf 123709085556881) (lf 17181958366)) (node (node (lf 4228128799) (lf 14362820666) (lf 4228128799) (lf 4228128799)) (lf 4362543145) (lf 139103053766813) (lf 3391773))) (node (node (node (lf 40134926016521) (lf 3277151) (lf 40134926016521) (lf 40134926016521)) (node (lf 99517413499043) (lf 17047486560) (lf 99517413499043) (lf 99517413499043)) (lf 35738221944865) (lf 13282160193960214593576)) (node (node (lf 14027202705) (lf 1105987) (lf 14027202705) (lf 14027202705)) (lf 129205167055019) (lf 876635) (lf 140203907735783)) (node (node (lf 101715631349911) (lf 11274936360) (lf 101715631349911) (lf 101715631349911)) (lf 106114751783085) (lf 990910679573102740) (lf 1157564759124213952)) (node (node (lf 35736342749213) (lf 15436611648) (lf 35736342749213) (lf 35736342749213)) (lf 1414164371881812010) (lf 123710025195735) (lf 3309863)))) (node (node (node (node (lf 1106053) (lf 3326269) (lf 1106053) (lf 1106053)) (node (lf 123708011454623) (lf 16913031292) (lf 123708011454623) (lf 123708011454623)) (lf 68723570860077) (lf 141302345490653)) (node (node (lf 9887797112474236461060) (lf 3211631) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 11342766243) (lf 55531042054213) (lf 1941613)) (node (node (lf 46730922074117) (lf 85772107743256) (lf 46730922074117) (lf 46730922074117)) (lf 103915728511141) (lf 14027432133) (lf 9445818464107210014928)) (node (node (lf 120409073885339) (lf 123156845821996) (lf 120409073885339) (lf 120409073885339)) (lf 31339638464533) (lf 977398781112287384) (lf 3227913))) (node (node (node (lf 2483134469) (lf 3211591) (lf 2483134469) (lf 2483134469)) (node (lf 2617548835) (lf 15034081376) (lf 2617548835) (lf 2617548835)) (lf 103916399665325) (lf 57731139018789)) (node (node (lf 647185) (lf 3506553) (lf 647185) (lf 647185)) (lf 89464347826477860678582280) (lf 1630279) (lf 110016382146554406048989228)) (node (node (lf 99516339626117) (lf 131951596797976) (lf 99516339626117) (lf 99516339626117)) (lf 7449468967) (lf 1827023) (lf 68726792364093)) (node (node (lf 121508719730843) (lf 125356405981236) (lf 121508719730843) (lf 121508719730843)) (lf 1507478) (lf 53332555767885) (lf 3211543))) (node (node (node (lf 188423) (lf 3342673) (lf 188423) (lf 188423)) (node (lf 55528357437477) (lf 138552693194836) (lf 55528357437477) (lf 55528357437477)) (lf 9298023808194401632412) (lf 130857387475110)) (node (node (lf 5435957257) (lf 11274616839) (lf 5435957257) (lf 5435957257)) (lf 32438747504683) (lf 119310502109321) (lf 139104127393965)) (node (node (lf 14429708439) (lf 125354795368476) (lf 14429708439) (lf 14429708439)) (lf 35737416605737) (lf 132505178546321) (lf 141304359002353)) (node (node (lf 4228112407) (lf 131953878499386) (lf 4228112407) (lf 4228112407)) (lf 12416622761) (lf 123709890863261) (lf 3211553))) (node (node (node (lf 79791760605864921497911300) (lf 3440993) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 95119098552453) (lf 17047519332) (lf 95119098552453) (lf 95119098552453)) (lf 11806208974138999439392) (lf 132506789404873)) (node (node (lf 1812127763) (lf 14227767303) (lf 1812127763) (lf 1812127763)) (lf 1417261) (lf 1794253) (lf 140203773452463)) (node (node (lf 6789122479188201341064) (lf 123156577386536) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 132504104607919) (lf 122060287959238) (lf 3195139)) (node (node (lf 18143888220177) (lf 13423370312) (lf 18143888220177) (lf 18143888220177)) (lf 1414164371814563866) (lf 140202833862815) (lf 3309867)))) (node (node (node (node (lf 1204359) (lf 3309887) (lf 1204359) (lf 1204359)) (node (lf 106113677893777) (lf 116561655005256) (lf 106113677893777) (lf 106113677893777)) (lf 68723839311925) (lf 141302345474265)) (node (node (lf 112709673787525) (lf 3342703) (lf 112709673787525) (lf 112709673787525)) (lf 11745419427) (lf 55531042021381) (lf 68726792478821)) (node (node (lf 83417800140907063963435012) (lf 102264782405656) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 8707709976289488486564) (lf 15906480325) (lf 9445818464106941382832)) (node (node (lf 981871590655615122) (lf 138550008840236) (lf 981871590655615122) (lf 981871590655615122)) (lf 1387139475112755220) (lf 6241869851) (lf 3326221))) (node (node (node (lf 4630814725) (lf 3457353) (lf 4630814725) (lf 4630814725)) (node (lf 11208532131) (lf 1884367) (lf 11208532131) (lf 11208532131)) (lf 139100906021037) (lf 13134568226422339960868)) (node (node (lf 647199) (lf 3375485) (lf 647199) (lf 647199)) (lf 101716705222823) (lf 8486430125394151096454) (lf 139104396091627)) (node (node (lf 7822230218758660702340) (lf 94568469331996) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 16040468655) (lf 62128917192777) (lf 1711436585126035516)) (node (node (lf 6936696433977169445004) (lf 17047126068) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1515577) (lf 53332555702301) (lf 3375385))) (node (node (node (lf 1237127) (lf 3490133) (lf 1237127) (lf 1237127)) (node (lf 55528894341157) (lf 1884374) (lf 55528894341157) (lf 55528894341157)) (lf 1432179870104141854) (lf 62129454227497)) (node (node (lf 82209907429036952849055752) (lf 12080021511) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 58827831894059) (lf 8560262138234951729288) (lf 9298240007367613317292)) (node (node (lf 18143619768329) (lf 17046929436) (lf 18143619768329) (lf 18143619768329)) (lf 62126769446957) (lf 1744981) (lf 141304358904001)) (node (node (lf 10805829783) (lf 13087801408) (lf 10805829783) (lf 10805829783)) (lf 12416524441) (lf 139103053652125) (lf 3391779))) (node (node (node (lf 92919001325701) (lf 3424613) (lf 92919001325701) (lf 92919001325701)) (node (lf 125905424130181) (lf 138554572243056) (lf 125905424130181) (lf 125905424130181)) (lf 141300197630113) (lf 132506789388457)) (node (node (lf 10403111059) (lf 15033171975) (lf 10403111059) (lf 10403111059)) (lf 90671650296583557193433100) (lf 1925315) (lf 62129722695729)) (node (node (lf 7969822190145161576584) (lf 138549740404776) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106114751766673) (lf 122060220711062) (lf 3285391)) (node (node (lf 53330676293661) (lf 14228676692) (lf 53330676293661) (lf 53330676293661)) (lf 103366643761306) (lf 8265145767599913156766) (lf 3260721))))) (node (node (node (node (node (lf 155653) (lf 3424565) (lf 155653) (lf 155653)) (node (lf 87045020344130017658339344) (lf 15301640259) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 35738222026797) (lf 53332555735073)) (node (node (lf 110512261243017) (lf 3309929) (lf 110512261243017) (lf 110512261243017)) (lf 8412526040113757855906) (lf 1153027619828400288) (lf 7315742763)) (node (node (lf 46730922074131) (lf 1884295) (lf 46730922074131) (lf 46730922074131)) (lf 97318390292645) (lf 6241787981) (lf 13577312605488510795824)) (node (node (lf 50031738707987) (lf 11543273516) (lf 50031738707987) (lf 50031738707987)) (lf 132503030800529) (lf 123709622509721) (lf 3416479))) (node (node (node (lf 873787397950718084) (lf 3506497) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 123708011454609) (lf 131954818023496) (lf 123708011454609) (lf 123708011454609)) (lf 68723570810909) (lf 9445746397716005191840)) (node (node (lf 112710479093893) (lf 3506545) (lf 112710479093893) (lf 112710479093893)) (lf 26940786663433) (lf 125907840344261) (lf 62129722662957)) (node (node (lf 99516339626131) (lf 10201194520) (lf 99516339626131) (lf 99516339626131)) (lf 3288719403) (lf 1695823) (lf 1876181)) (node (node (lf 85837127663781805736280076) (lf 13087703092) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 12685058213) (lf 14967070875) (lf 3293455))) (node (node (node (lf 11074117765) (lf 3260747) (lf 11074117765) (lf 11074117765)) (node (lf 24741763391523) (lf 2080847) (lf 24741763391523) (lf 24741763391523)) (lf 106115557073053) (lf 131407277777063)) (node (node (lf 1302663) (lf 3506557) (lf 1302663) (lf 1302663)) (lf 6789194545579406164104) (lf 12101532530700077023300) (lf 132507057823949)) (node (node (lf 87421443301523) (lf 13087506460) (lf 87421443301523) (lf 87421443301523)) (lf 1450033) (lf 123709085556937) (lf 141304358887647)) (node (node (lf 1302559) (lf 12482895930) (lf 1302559) (lf 1302559)) (lf 3825639465) (lf 123709890978005) (lf 3522841))) (node (node (node (lf 40133852209157) (lf 3244381) (lf 40133852209157) (lf 40133852209157)) (node (lf 95119098552483) (lf 15436873824) (lf 95119098552483) (lf 95119098552483)) (lf 35738356260897) (lf 7584161833)) (node (node (lf 14026940553) (lf 12886007872) (lf 14026940553) (lf 14026940553)) (lf 129204227498147) (lf 876621) (lf 132507192090855)) (node (node (lf 10330428900450345598984) (lf 11274838056) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 91882494582086001678942224) (lf 186922681532436) (lf 141303419248833)) (node (node (lf 999887088878043286) (lf 14362869824) (lf 999887088878043286) (lf 999887088878043286)) (lf 864792845361676440) (lf 1826911) (lf 3309861)))) (node (node (node (node (lf 286739) (lf 3359035) (lf 286739) (lf 286739)) (node (lf 106113677910173) (lf 16107044931) (lf 106113677910173) (lf 106113677910173)) (lf 33539064504349) (lf 1585320401323032608)) (node (node (lf 1155085) (lf 3195245) (lf 1155085) (lf 1155085)) (lf 25841275035683) (lf 1614019) (lf 15906726059)) (node (node (lf 29139004497941) (lf 16912539772) (lf 29139004497941) (lf 29139004497941)) (lf 95119232770189) (lf 5167947789) (lf 132507192107185)) (node (node (lf 120407194837147) (lf 13892943916) (lf 120407194837147) (lf 120407194837147)) (lf 8855234388183685070992) (lf 119311307448473) (lf 3547567))) (node (node (node (lf 2483101701) (lf 3195205) (lf 2483101701) (lf 2483101701)) (node (lf 8265006124671624741008) (lf 14228774996) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 106115557187765) (lf 1876069)) (node (node (lf 139271) (lf 3424633) (lf 139271) (lf 139271)) (lf 57727649128457) (lf 117111747289221) (lf 68726792429645)) (node (node (lf 99516071190661) (lf 123155503644696) (lf 99516071190661) (lf 99516071190661)) (lf 4228243499) (lf 909391) (lf 860217)) (node (node (lf 121506840682651) (lf 116560312827956) (lf 121506840682651) (lf 121506840682651)) (lf 12416508055) (lf 68725987057755) (lf 3178773))) (node (node (node (lf 7231862348606289805445) (lf 3211601) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 55528894275619) (lf 125358553464916) (lf 55528894275619) (lf 55528894275619)) (lf 139100905971885) (lf 130857454854310)) (node (node (lf 1140957193) (lf 10201653272) (lf 1140957193) (lf 1140957193)) (lf 8560118009301034123400) (lf 12101532530700077006856) (lf 132507057627309)) (node (node (lf 14429659287) (lf 116558702215196) (lf 14429659287) (lf 14429659287)) (lf 35737416622121) (lf 132505178579089) (lf 140754603065566)) (node (node (lf 2080595991) (lf 123157785346106) (lf 2080595991) (lf 2080595991)) (lf 4362543129) (lf 123709890928845) (lf 3490077))) (node (node (node (lf 40134926082057) (lf 3318163) (lf 40134926082057) (lf 40134926082057)) (node (lf 125905692565667) (lf 15436906596) (lf 125905692565667) (lf 125905692565667)) (lf 11806208975238779568176) (lf 132506789404901)) (node (node (lf 7674638256168252833928) (lf 1597575) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 129205167022243) (lf 12175328519692063703106) (lf 132507192058031)) (node (node (lf 88520954912905) (lf 13892911144) (lf 88520954912905) (lf 88520954912905)) (lf 132503030849709) (lf 122610110881991) (lf 1157563658807279808)) (node (node (lf 35736342749209) (lf 131954281152576) (lf 35736342749209) (lf 35736342749209)) (lf 1414164371881811994) (lf 140202833862875) (lf 3326247)))) (node (node (node (node (lf 1204357) (lf 3211583) (lf 1204357) (lf 1204357)) (node (lf 88521223381137) (lf 2080835) (lf 88521223381137) (lf 88521223381137)) (lf 68723570860061) (lf 123710025212065)) (node (node (lf 9887797121270329483268) (lf 3244399) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 127004935774371) (lf 46734143692805) (lf 62129722712165)) (node (node (lf 46732801155093) (lf 92369177608216) (lf 46732801155093) (lf 46732801155093)) (lf 97318390243469) (lf 14832771277) (lf 9445818464107210014896)) (node (node (lf 102815008776339) (lf 125355869110316) (lf 102815008776339) (lf 102815008776339)) (lf 33538661720085) (lf 1008925627771322520) (lf 3326217))) (node (node (node (lf 4630618117) (lf 3227975) (lf 4630618117) (lf 4630618117)) (node (lf 2885984291) (lf 15301640271) (lf 2885984291) (lf 2885984291)) (lf 103916399665309) (lf 59930162274341)) (node (node (lf 253959) (lf 3539321) (lf 253959) (lf 253959)) (lf 89464347826477860678565896) (lf 1468216364241534982) (lf 110016824881924623630434348)) (node (node (lf 117108525670533) (lf 138548666662936) (lf 117108525670533) (lf 117108525670533)) (lf 7449600047) (lf 1958095) (lf 208915598770268)) (node (node (lf 121506840682645) (lf 15436513332) (lf 121506840682645) (lf 121506840682645)) (lf 12349390998) (lf 68725987057749) (lf 3227927))) (node (node (node (lf 319495) (lf 3391829) (lf 319495) (lf 319495)) (node (lf 29139809902597) (lf 17047388244) (lf 29139809902597) (lf 29139809902597)) (lf 9298010295745849426076) (lf 1908841)) (node (node (lf 3288604689) (lf 11275395112) (lf 3288604689) (lf 3288604689)) (lf 32438613270563) (lf 8560262142083443769540) (lf 9298240007368016167116)) (node (node (lf 7895918115861830975622) (lf 15436316700) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 26941055115281) (lf 132506252353681) (lf 141304359002337)) (node (node (lf 6375596055) (lf 138550948364346) (lf 6375596055) (lf 6375596055)) (lf 12416622745) (lf 139103322218653) (lf 3277089))) (node (node (node (lf 84122371432581) (lf 3490145) (lf 84122371432581) (lf 84122371432581)) (node (lf 125905692598437) (lf 16108011632) (lf 125905692598437) (lf 125905692598437)) (lf 141300197728433) (lf 132506789404841)) (node (node (lf 1234000593027235859) (lf 14228185172) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 26941055131661) (lf 1925325) (lf 8855513644349823500462)) (node (node (lf 7969714099905612644488) (lf 125355600674856) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106114751766697) (lf 122060287959190) (lf 3227907)) (node (node (lf 35736342732825) (lf 1695811) (lf 35736342732825) (lf 35736342732825)) (lf 103366643761306) (lf 140202699612375) (lf 3326251)))) (node (node (node (node (lf 1335431) (lf 3326271) (lf 1335431) (lf 1335431)) (node (lf 123705863938193) (lf 14362935368) (lf 123705863938193) (lf 123705863938193)) (lf 35738221912093) (lf 141302345474257)) (node (node (lf 95118293082253) (lf 3408241) (lf 95118293082253) (lf 95118293082253)) (lf 15503515811) (lf 97926090784102505085681668) (lf 59930565189677)) (node (node (lf 83418980732527781374738436) (lf 105563317338136) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 8707709976289488486540) (lf 15906611405) (lf 9445818463007429755056)) (node (node (lf 981886983952621714) (lf 17047060524) (lf 981886983952621714) (lf 981886983952621714)) (lf 1387141674136010772) (lf 6376087579) (lf 3162383))) (node (node (node (lf 10000343173) (lf 3490121) (lf 10000343173) (lf 10000343173)) (node (lf 11476967587) (lf 16107044943) (lf 11476967587) (lf 11476967587)) (lf 139100906021021) (lf 1603338648727093284)) (node (node (lf 647215) (lf 3391869) (lf 647215) (lf 647215)) (lf 97318121824393) (lf 8486466157489704943750) (lf 132507057873069)) (node (node (lf 7822230220957683957892) (lf 98966515908636) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11745452199) (lf 62128917192721) (lf 1711436585126035516)) (node (node (lf 8117414157133615939732) (lf 105565599039546) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35737953542185) (lf 68725987057693) (lf 3408153))) (node (node (node (lf 1368199) (lf 3539285) (lf 1368199) (lf 1368199)) (node (lf 55528894275589) (lf 16107880560) (lf 55528894275589) (lf 55528894275589)) (lf 1432179320012783646) (lf 7047258185)) (node (node (lf 10805715085) (lf 12080701492) (lf 10805715085) (lf 10805715085)) (lf 58827831861283) (lf 8560262142083443769480) (lf 1957999)) (node (node (lf 18143619751945) (lf 94569274638376) (lf 18143619751945) (lf 18143619751945)) (lf 35737416572945) (lf 51132995510293) (lf 141304358772929)) (node (node (lf 14966595743) (lf 109964048269376) (lf 14966595743) (lf 14966595743)) (lf 106115288703145) (lf 9298167940976811344076) (lf 3424547))) (node (node (node (lf 110511187370117) (lf 3457381) (lf 110511187370117) (lf 110511187370117)) (node (lf 99517413499013) (lf 17047617648) (lf 99517413499013) (lf 99517413499013)) (lf 869298094524989600) (lf 132506789159081)) (node (node (lf 84672462880915) (lf 15033491552) (lf 84672462880915) (lf 84672462880915)) (lf 90673421238059478307651620) (lf 1925339) (lf 62129722499121)) (node (node (lf 7969822190145161560200) (lf 17047027752) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 132504104607917) (lf 123709622509781) (lf 3293443)) (node (node (lf 35736342700049) (lf 1753155) (lf 35736342700049) (lf 35736342700049)) (lf 103366643761306) (lf 9371954918371161129118) (lf 3309873))))) (node (node (node (node (node (lf 548869) (lf 3473717) (lf 548869) (lf 548869)) (node (lf 87046200935750735069642768) (lf 15302418532) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 35738222026781) (lf 1585320401457348688)) (node (node (lf 6198790635083801870468) (lf 3359083) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8412526037914533249156) (lf 1597507) (lf 7449960491)) (node (node (lf 46731190509587) (lf 16107044871) (lf 46731190509587) (lf 46731190509587)) (lf 97318390292621) (lf 7315529805) (lf 13577312605488242360368)) (node (node (lf 10404368998033204142098) (lf 13087637548) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 132504104607889) (lf 119311441666201) (lf 3449251))) (node (node (node (lf 1089541) (lf 3522881) (lf 1089541) (lf 1089541)) (node (lf 7084274890716363292816) (lf 138551887888456) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 68723570745373) (lf 9445746397716005126304)) (node (node (lf 112711552835717) (lf 3252619) (lf 112711552835717) (lf 112711552835717)) (lf 26940786647049) (lf 112713432342661) (lf 68727060930637)) (node (node (lf 86321931657349) (lf 13892780056) (lf 86321931657349) (lf 86321931657349)) (lf 3288719399) (lf 663631) (lf 1876149)) (node (node (lf 85837127663781805736230924) (lf 109963242962996) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 12685058197) (lf 122060556427418) (lf 3326223))) (node (node (node (lf 11074183301) (lf 3293515) (lf 11074183301) (lf 11074183301)) (node (lf 29139809902627) (lf 2080975) (lf 29139809902627) (lf 29139809902627)) (lf 139101174472877) (lf 128108608413863)) (node (node (lf 1433759) (lf 3539325) (lf 1433759) (lf 1433759)) (lf 8560118009301034123428) (lf 99135754491495030974873608) (lf 132507057823917)) (node (node (lf 10268893331) (lf 109961632350236) (lf 10268893331) (lf 10268893331)) (lf 26941189365801) (lf 114912724066449) (lf 140754603065566)) (node (node (lf 2214846491) (lf 13893058618) (lf 2214846491) (lf 2214846491)) (lf 3825639449) (lf 123709890977949) (lf 3195163))) (node (node (node (lf 22541666230281) (lf 3162463) (lf 22541666230281) (lf 22541666230281)) (node (lf 99517145063587) (lf 131956428636256) (lf 99517145063587) (lf 99517145063587)) (lf 35738356228129) (lf 62129453998121)) (node (node (lf 11879587985) (lf 548871) (lf 11879587985) (lf 11879587985)) (lf 129205167038635) (lf 745551) (lf 140203907735787)) (node (node (lf 10330428900450345582600) (lf 13087604776) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 91882494649641645491191824) (lf 1531274456545656852) (lf 1157564759124345056)) (node (node (lf 1318945) (lf 123158187999296) (lf 1318945) (lf 1318945)) (lf 1531963) (lf 53332690034719) (lf 3211559)))) (node (node (node (node (lf 548883) (lf 3178813) (lf 548883) (lf 548883)) (node (lf 123705863954589) (lf 16107724912) (lf 123705863954589) (lf 123705863954589)) (lf 68723570860085) (lf 123710025212121)) (node (node (lf 24740957921293) (lf 3244397) (lf 24740957921293) (lf 24740957921293)) (lf 1324083581899038726) (lf 1630403) (lf 16040943787)) (node (node (lf 46731190542357) (lf 2080775) (lf 46731190542357) (lf 46731190542357)) (lf 130303739125925) (lf 7315628109) (lf 141303419363561)) (node (node (lf 102814874558611) (lf 116559775957036) (lf 102814874558611) (lf 102814874558611)) (lf 8855301943827363070096) (lf 123709622395033) (lf 3178761))) (node (node (node (lf 4630585349) (lf 3227973) (lf 4630585349) (lf 4630585349)) (node (lf 8265006124671490523280) (lf 1753167) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 106115557187757) (lf 59930430971973)) (node (node (lf 253969) (lf 3449251) (lf 253969) (lf 253969)) (lf 89464347826477860678582308) (lf 125907840311429) (lf 68726792429613)) (node (node (lf 117108257235077) (lf 125354526933016) (lf 117108257235077) (lf 117108257235077)) (lf 7449468971) (lf 1712335) (lf 25233784888)) (node (node (lf 121506572230805) (lf 14362771508) (lf 121506572230805) (lf 121506572230805)) (lf 12349390998) (lf 68725718605909) (lf 3277077))) (node (node (node (lf 1105927) (lf 3244369) (lf 1105927) (lf 1105927)) (node (lf 29140078370853) (lf 15436775508) (lf 29140078370853) (lf 29140078370853)) (lf 139100905971869) (lf 127558852591782)) (node (node (lf 2214731785) (lf 10469212167) (lf 2214731785) (lf 2214731785)) (lf 8560118009301034107016) (lf 114912455614661) (lf 139104127590573)) (node (node (lf 10671546515) (lf 14362574876) (lf 10671546515) (lf 10671546515)) (lf 62125695688745) (lf 132506252353737) (lf 140754603065566)) (node (node (lf 4228112411) (lf 125356808634426) (lf 4228112411) (lf 4228112411)) (lf 3825541145) (lf 123709890928797) (lf 3522845))) (node (node (node (lf 79790579942186610048679940) (lf 3342687) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 125906229436579) (lf 131956697071716) (lf 125906229436579) (lf 125906229436579)) (lf 11806208975238779568160) (lf 128108608659657)) (node (node (lf 1204243) (lf 13422878792) (lf 1204243) (lf 1204243)) (lf 1053937981860438178) (lf 1695949) (lf 140203907735727)) (node (node (lf 101715631349909) (lf 116559507521576) (lf 101715631349909) (lf 101715631349909)) (lf 106114751783081) (lf 122610110881943) (lf 3162371)) (node (node (lf 53328528793625) (lf 138551351017536) (lf 53328528793625) (lf 53328528793625)) (lf 11584834534455803985946) (lf 140202833862871) (lf 3457321)))) (node (node (node (node (lf 1335429) (lf 3244351) (lf 1335429) (lf 1335429)) (node (lf 106113677893785) (lf 2080963) (lf 106113677893785) (lf 106113677893785)) (lf 35738221977645) (lf 123710025113761)) (node (node (lf 86321394720901) (lf 3285391) (lf 86321394720901) (lf 86321394720901)) (lf 11745435815) (lf 55530236715013) (lf 68727060930667)) (node (node (lf 46732801187861) (lf 94568200896536) (lf 46732801187861) (lf 46732801187861)) (lf 130304007577741) (lf 15906513101) (lf 8892402629997261095088)) (node (node (lf 120409073901723) (lf 15436447788) (lf 120409073901723) (lf 120409073901723)) (lf 1387141674337476644) (lf 1794139) (lf 3178765))) (node (node (node (lf 2483200005) (lf 3342663) (lf 2483200005) (lf 2483200005)) (node (lf 2886000675) (lf 15302516836) (lf 2886000675) (lf 2886000675)) (lf 139100906021045) (lf 1603340847951945796)) (node (node (lf 385031) (lf 3187075) (lf 385031) (lf 385031)) (lf 101716168335525) (lf 127008023060679) (lf 110016824868412175078228012)) (node (node (lf 117110136348821) (lf 17046896664) (lf 117110136348821) (lf 117110136348821)) (lf 11879702699) (lf 1712209) (lf 208915598770236)) (node (node (lf 121508719763613) (lf 131953475846196) (lf 121508719763613) (lf 121508719763613)) (lf 12349390998) (lf 53332555767837) (lf 3277079))) (node (node (node (lf 581639) (lf 3424597) (lf 581639) (lf 581639)) (node (lf 55528894308389) (lf 15034138720) (lf 55528894308389) (lf 55528894308389)) (lf 35738356244527) (lf 7584161893)) (node (node (lf 5436088337) (lf 11543085063) (lf 5436088337) (lf 5436088337)) (lf 58827831877675) (lf 7969930299079227113608) (lf 9298240007368016167084)) (node (node (lf 1253401) (lf 131951865233436) (lf 1253401) (lf 1253401)) (lf 62125695672361) (lf 8265082710607389065360) (lf 141304359002305)) (node (node (lf 6375858207) (lf 17047175226) (lf 6375858207) (lf 6375858207)) (lf 12953526441) (lf 121510330736797) (lf 3326241))) (node (node (node (lf 92918464454789) (lf 3514795) (lf 92918464454789) (lf 92918464454789)) (node (lf 99517145063557) (lf 16913318012) (lf 99517145063557) (lf 99517145063557)) (lf 106115288670369) (lf 128108608430249)) (node (node (lf 10134659219) (lf 1753095) (lf 10134659219) (lf 10134659219)) (lf 59926403964965) (lf 1794255) (lf 1974385)) (node (node (lf 7969822190145161576596) (lf 15436415016) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 97318390276241) (lf 118761685827734) (lf 3252619)) (node (node (lf 53328528777241) (lf 1597519) (lf 53328528777241) (lf 53328528777241)) (lf 12617998506) (lf 140202699612319) (lf 3522861)))) (node (node (node (node (lf 1335443) (lf 3350935) (lf 1335443) (lf 1335443)) (node (lf 123708011454621) (lf 123158724870216) (lf 123708011454621) (lf 123708011454621)) (lf 68723839311917) (lf 141302345474209)) (node (node (lf 112710479126669) (lf 3441009) (lf 112710479126669) (lf 112710479126669)) (lf 15503581351) (lf 97926681079912863791333380) (lf 68726792478765)) (node (node (lf 86321931657363) (lf 10201096216) (lf 86321931657363) (lf 86321931657363)) (lf 8707709974640019669132) (lf 14832738445) (lf 2072805)) (node (node (lf 1286173) (lf 102266661453876) (lf 1286173) (lf 1286173)) (lf 11363464596172608667668) (lf 1558297154291458074) (lf 3211535))) (node (node (node (lf 11074084997) (lf 3162443) (lf 11074084997) (lf 11074084997)) (node (lf 11476983971) (lf 16107823216) (lf 11476983971) (lf 11476983971)) (lf 106115557138605) (lf 13134568226422339960868)) (node (node (lf 9961593105864873607174) (lf 3416479) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 128104984289447) (lf 1646665) (lf 130307900350637)) (node (node (lf 1237015) (lf 102265050841116) (lf 1237015) (lf 1237015)) (lf 16040452267) (lf 101553310987325458780586000) (lf 17249050861)) (node (node (lf 8117414157133615939724) (lf 12482797626) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 35737953542169) (lf 68725718556749) (lf 3424537))) (node (node (node (lf 1630343) (lf 3391835) (lf 1630343) (lf 1630343)) (node (lf 88253503491431971867082756) (lf 16913186940) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1581121) (lf 7047258153)) (node (node (lf 11879456909) (lf 12482723847) (lf 11879456909) (lf 11879456909)) (lf 10994736874783114616866) (lf 8560262142083443753096) (lf 62129856929839)) (node (node (lf 84626873552489231146975240) (lf 98967321215016) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 62126769446953) (lf 186923151433796) (lf 141304224686305)) (node (node (lf 10671579287) (lf 12885549120) (lf 10671579287) (lf 10671579287)) (lf 106115288703129) (lf 9298167940976811344028) (lf 3457315))) (node (node (node (lf 92919001391241) (lf 3506533) (lf 92919001391241) (lf 92919001391241)) (node (lf 125906229502117) (lf 17047715964) (lf 125906229502117) (lf 125906229502117)) (lf 1153027620096901296) (lf 1080992018976014504)) (node (node (lf 1220629) (lf 15301640199) (lf 1220629) (lf 1220629)) (lf 90673421238059478307651596) (lf 1053962173398220994) (lf 62129454063665)) (node (node (lf 1269787) (lf 98967589650476) (lf 1269787) (lf 1269787)) (lf 132503030833297) (lf 119311441764553) (lf 3318163)) (node (node (lf 53328528744465) (lf 1753283) (lf 53328528744465) (lf 53328528744465)) (lf 12550750362) (lf 1843297) (lf 3326257))))) (node (node (node (node (node (lf 155655) (lf 3506485) (lf 155655) (lf 155655)) (node (lf 87046201075363972919820304) (lf 1884227) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 68723839311931) (lf 1585320401457348640)) (node (node (lf 7379382255801213173892) (lf 3457387) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8412526040113757855876) (lf 565315) (lf 1630363545496281130)) (node (node (lf 46732801122323) (lf 16107233392) (lf 46732801122323) (lf 46732801122323)) (lf 130304007577771) (lf 6241755205) (lf 13577312604388730732592)) (node (node (lf 87421711769747) (lf 109962706092076) (lf 87421711769747) (lf 87421711769747)) (lf 7084346957107568115856) (lf 123709622493385) (lf 3482023))) (node (node (node (lf 872488965) (lf 3547567) (lf 872488965) (lf 872488965)) (node (lf 8264866511433774596240) (lf 17047289928) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 95509714816837451367415836) (lf 9445746397715736690848)) (node (node (lf 112711552966797) (lf 3375481) (lf 112711552966797) (lf 112711552966797)) (lf 57727649128485) (lf 117111478853765) (lf 68727060930605)) (node (node (lf 99516339658901) (lf 116558433779736) (lf 99516339658901) (lf 99516339658901)) (lf 4228259887) (lf 647239) (lf 1745077)) (node (node (lf 88521223397525) (lf 12080242740) (lf 88521223397525) (lf 88521223397525)) (lf 12148056213) (lf 1810525) (lf 3490065))) (node (node (node (lf 13221666949) (lf 3342667) (lf 13221666949) (lf 13221666949)) (node (lf 55528088969251) (lf 14363033684) (lf 55528088969251) (lf 55528088969251)) (lf 139101174472861) (lf 131407143297191)) (node (node (lf 927837191354318982) (lf 3383707) (lf 927837191354318982) (lf 927837191354318982)) (lf 8560081976655523119240) (lf 12101532526851584983048) (lf 139104396091597)) (node (node (lf 118207768879251) (lf 10469629980) (lf 118207768879251) (lf 118207768879251)) (lf 35737416622125) (lf 132506252353741) (lf 17181958382)) (node (node (lf 2214846487) (lf 116560715481146) (lf 2214846487) (lf 2214846487)) (lf 35737953443865) (lf 121510733455517) (lf 3277083))) (node (node (node (lf 40133852274697) (lf 3211615) (lf 40133852274697) (lf 40133852274697)) (node (lf 125905424130211) (lf 138553498501216) (lf 125905424130211) (lf 125905424130211)) (lf 35738356162593) (lf 7047028777)) (node (node (lf 14027071633) (lf 1597447) (lf 14027071633) (lf 14027071633)) (lf 102816082649251) (lf 876623) (lf 132507192090799)) (node (node (lf 88520954929301) (lf 109962437656616) (lf 88520954929301) (lf 88520954929301)) (lf 97318524526761) (lf 1531274456545656852) (lf 1157564759124345024)) (node (node (lf 18144022470681) (lf 125357211287616) (lf 18144022470681) (lf 18144022470681)) (lf 34638710399019) (lf 1576312102422429726) (lf 3227943)))) (node (node (node (node (lf 9518817198302440767492) (lf 3195197) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 106113677910169) (lf 16912449603) (lf 106113677910169) (lf 106113677910169)) (lf 33539064438813) (lf 123710025212113)) (node (node (lf 24740957888517) (lf 3309933) (lf 24740957888517) (lf 24740957888517)) (lf 1324083581831888902) (lf 1613893) (lf 130857723322538)) (node (node (lf 29138736029701) (lf 2080903) (lf 29138736029701) (lf 29138736029701)) (lf 130303739125901) (lf 7315496973) (lf 141303419363505)) (node (node (lf 120407060603027) (lf 14362705964) (lf 120407060603027) (lf 120407060603027)) (lf 1482805) (lf 1008925627905638600) (lf 3211529))) (node (node (node (lf 1409392645) (lf 3342661) (lf 1409392645) (lf 1409392645)) (node (lf 1335331) (lf 15033172047) (lf 1335331) (lf 1335331)) (lf 106115557187741) (lf 59930430971941)) (node (node (lf 385041) (lf 3473785) (lf 385041) (lf 385041)) (lf 89464347826474012186542088) (lf 8412670170696942895236) (lf 68726792233005)) (node (node (lf 117110136316053) (lf 15436283928) (lf 117110136316053) (lf 117110136316053)) (lf 4228243495) (lf 1695943) (lf 2072701)) (node (node (lf 121506572230797) (lf 123157382692916) (lf 121506572230797) (lf 121506572230797)) (lf 1507494) (lf 68725718605853) (lf 3162391))) (node (node (node (lf 73735) (lf 3293521) (lf 73735) (lf 73735)) (node (lf 24741763391493) (lf 131955623329876) (lf 24741763391493) (lf 24741763391493)) (lf 139100905906333) (lf 1071984270166769830)) (node (node (lf 3288473609) (lf 10470088732) (lf 3288473609) (lf 3288473609)) (lf 1400875) (lf 110514274869385) (lf 130307497500845)) (node (node (lf 14429642899) (lf 123155772080156) (lf 14429642899) (lf 14429642899)) (lf 62126769446959) (lf 123709085524113) (lf 17114710238)) (node (node (lf 6375596059) (lf 15436562490) (lf 6375596059) (lf 6375596059)) (lf 12953526453) (lf 139103322218701) (lf 3178785))) (node (node (node (lf 79791760533807327459983364) (lf 3408225) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 99517413531813) (lf 138553766936676) (lf 99517413531813) (lf 99517413531813)) (lf 11806208975238511067168) (lf 128108608659625)) (node (node (lf 1812111379) (lf 1105999) (lf 1812111379) (lf 1812111379)) (lf 1053944579064422562) (lf 1679555) (lf 140203773485287)) (node (node (lf 119309428007061) (lf 14362673192) (lf 119309428007061) (lf 119309428007061)) (lf 132503030849705) (lf 122609976533143) (lf 3187075)) (node (node (lf 53330676293663) (lf 17047224384) (lf 53330676293663) (lf 53330676293663)) (lf 1414163272302936090) (lf 123710025162911) (lf 3522857)))) (node (node (node (node (lf 1597573) (lf 3277119) (lf 1597573) (lf 1597573)) (node (lf 123705863938201) (lf 13422420040) (lf 123705863938201) (lf 123705863938201)) (lf 35738221977629) (lf 141302345490593)) (node (node (lf 95117487743109) (lf 3309935) (lf 95117487743109) (lf 95117487743109)) (lf 15503532199) (lf 55531042086981) (lf 62129722712109)) (node (node (lf 46732801122309) (lf 98966247473176) (lf 46732801122309) (lf 46732801122309)) (lf 6936768500368374268044) (lf 14832738501) (lf 9445818464107209818288)) (node (node (lf 120409073868947) (lf 131952938975276) (lf 120409073868947) (lf 120409073868947)) (lf 1387141674337476628) (lf 6376104027) (lf 3195149))) (node (node (node (lf 4630683653) (lf 3408201) (lf 4630683653) (lf 4630683653)) (node (lf 1306066984232058915) (lf 1884239) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 103916399599773) (lf 1603340847951945764)) (node (node (lf 385055) (lf 3219847) (lf 385055) (lf 385055)) (lf 128104447402149) (lf 7896134315035445444742) (lf 132507057873125)) (node (node (lf 7822122132367603810436) (lf 92369446043676) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11879702695) (lf 62128917192781) (lf 208915598639164)) (node (node (lf 121508719730837) (lf 138550545711156) (lf 121508719730837) (lf 121508719730837)) (lf 1360022) (lf 68725987057741) (lf 3293463))) (node (node (node (lf 1122439) (lf 3473749) (lf 1122439) (lf 1122439)) (node (lf 55528088969221) (lf 15302574180) (lf 55528088969221) (lf 55528088969221)) (lf 35738356244511) (lf 62129454227529)) (node (node (lf 5436219409) (lf 11543830572) (lf 5436219409) (lf 5436219409)) (lf 32438747488291) (lf 8560226109437932765320) (lf 9298240007368015970476)) (node (node (lf 18143619768341) (lf 138548935098396) (lf 18143619768341) (lf 18143619768341)) (lf 35737416605713) (lf 8855378520966094717072) (lf 141304358904033)) (node (node (lf 10805829787) (lf 12885450816) (lf 10805829787) (lf 10805829787)) (lf 12953526425) (lf 139103053717661) (lf 3359011))) (node (node (node (lf 110510650499205) (lf 3391845) (lf 110510650499205) (lf 110510650499205)) (node (lf 125906229469349) (lf 2080998) (lf 125906229469349) (lf 125906229469349)) (lf 141300197695665) (lf 132506789388489)) (node (node (lf 10403094675) (lf 1753223) (lf 10403094675) (lf 10403094675)) (lf 59926672416805) (lf 1794243) (lf 62129856716849)) (node (node (lf 7969822186296669536392) (lf 131952670539816) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 132503030833321) (lf 999917878962077846) (lf 3260675)) (node (node (lf 35736342732817) (lf 14227767363) (lf 35736342732817) (lf 35736342732817)) (lf 12617998490) (lf 140202699579551) (lf 3178801)))) (node (node (node (node (lf 1597587) (lf 3408193) (lf 1597587) (lf 1597587)) (node (lf 106113677861009) (lf 125357748158536) (lf 106113677861009) (lf 106113677861009)) (lf 68723839311901) (lf 9445746397716005191888)) (node (node (lf 112711552868493) (lf 3457393) (lf 112711552868493) (lf 112711552868493)) (lf 8486285992611741450374) (lf 97926681115943859833552900) (lf 68727060930661)) (node (node (lf 99516071190675) (lf 13087473688) (lf 99516071190675) (lf 99516071190675)) (lf 8707709976289488437388) (lf 15906480269) (lf 2072789)) (node (node (lf 85837127537679366701088780) (lf 105565196386356) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 12416622757) (lf 14967087323) (lf 3244303))) (node (node (node (lf 13221568645) (lf 3195211) (lf 13221568645) (lf 13221568645)) (node (lf 93469629776035) (lf 16912449615) (lf 93469629776035) (lf 93469629776035)) (lf 106115557138589) (lf 1062977070777794724)) (node (node (lf 1302673) (lf 3441021) (lf 1302673) (lf 1302673)) (lf 128105521160359) (lf 57729796874309) (lf 139104127639725)) (node (node (lf 17044108140563) (lf 105563585773596) (lf 17044108140563) (lf 17044108140563)) (lf 16040452263) (lf 101553901283135817486237712) (lf 17249050845)) (node (node (lf 8117414155484147122316) (lf 13087752250) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 4362543157) (lf 68725718556701) (lf 3473689))) (node (node (node (lf 1122313) (lf 3440987) (lf 1122313) (lf 1122313)) (node (lf 88255274378863047984037892) (lf 2080982) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 35738356260921) (lf 57731139051561)) (node (node (lf 10805715081) (lf 12483354682) (lf 10805715081) (lf 10805715081)) (lf 102816082665643) (lf 647245) (lf 1648379043718479918)) (node (node (lf 10330428900450345598996) (lf 102265856147496) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 62125695639569) (lf 1531274456545656852) (lf 141304224686273)) (node (node (lf 14966579355) (lf 13893107776) (lf 14966579355) (lf 14966579355)) (lf 101716973658265) (lf 9298154428528259072156) (lf 3178789))) (node (node (node (lf 110511187435657) (lf 3539301) (lf 110511187435657) (lf 110511187435657)) (lf 125905692565637) (lf 1153027620096901280) (lf 1925227)) (node (node (lf 15944596496403) (lf 15301927012) (lf 15944596496403) (lf 15944596496403)) (lf 90673421238057828838834188) (lf 1679437) (lf 13577312605488510992464)) (node (node (lf 32437673631771) (lf 102266124582956) (lf 32437673631771) (lf 32437673631771)) (lf 106114751733905) (lf 119311441764505) (lf 3326211)) (node (node (lf 53330676293657) (lf 15033172035) (lf 53330676293657) (lf 53330676293657)) (lf 1548349) (lf 53332690051153) (lf 3375413))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29fe535865514e5 0x16e629b85b90c15 0x157227cc4f90045 0xa5c1654a818922) (w 0xa5c4b34a838ce6 0x1202542c65d1442 0x31a543c443043a 0x1fda544c21b041a)) (q (w 0x2002545c79b116a 0x2a3e4548a8d917a 0x22ec548c8bd1151 0x2a563c288029527) (w 0x210254bc4fb0bbd 0x3c2758773114a 0x2a6e45e88529533 0x21ea412c78b1049))) (q (q (w 0x2a7e4028a9d9142 0x1dd43b94aa18c6e 0x22dc3ce4773801e 0x1dd600780bd0ee2) (w 0x684047818102fe 0x22b4410408f834a 0x18920c0c8ab02ff 0x22f445d4aa38aa6)) (q (w 0x1cdc553c81f154b 0x22f440f4aa988da 0x2aa60ff8aa89557 0xc7c18d823b05dd) (w 0x2abe3c48858955b 0xe52558ca95117d 0x88c0634ab384aa 0xdec2404ab58422)))) (q (q (q (w 0x50e0a180fa956f 0x2ae621082590729 0xe5255dc09b01d5 0x16ec3034abd849a) (w 0x2f43c087a4957f 0xc7a3d2c8350f03 0x22d43c64ac18136 0x2b0e05e80710f36)) (q (w 0x201a562c5bf0e6d 0x18c42ae4ac7955e 0x1e144018855072a 0x1eea318c737117e) (w 0x2022400c801117a 0x171427e4ac98f16 0x7cc2384acb8ba2 0x192a567c351159b))) (q (q (w 0x22b44554ad18cde 0x2b561e3846e95a7 0x2b5e2da81f90c0d 0x21ba56ccaa51135) (w 0x2b7645d8adb917a 0x21d44394adf8c0e 0x2b86553847090e7 0x13ac3ce88b7107d)) (q (w 0x77c0cc4ae3817a 0x1ebe45a87ae95cb 0x2b9e390872714a1 0x2ba62c6822102f1) (w 0x26fe4df88df0045 0x8a575c8ad10f1 0x2aac3e449f993f2 0x2aae54d88a88f93))))) (q (q (q (q (w 0x265a576ca8d103d 0x27aa577c9810702 0x2bbe577837306ee 0x214a578caab0acd) (w 0x22dc3e24adb95b6 0x159a3d8c7b10f8b 0x12d432645678b6a 0x2bd60c0846e95e7)) (q (w 0x2bde305878510e1 0x21da3bec77d0f6d 0x2be644d87b7917a 0x21da57dc36d018d) (w 0x1e2c3e648779522 0x2a463c388048f9b 0x2bf61b682950595 0xeb257fc8751185))) (q (q (w 0xed2580c0230522 0x228442b4b03852a 0x2a7c31d4b0590f6 0x22844604b078732) (w 0x2c2e323874e9613 0x11c2586c2910045 0x12d42ba41818302 0x2c463748746961f)) (q (w 0x24a2589c6ed018d 0xb3258ac92f096a 0x25ba58bc26f06ee 0x11c258cc975096a) (w 0x10644cc4b1b95da 0x10644994b1d882a 0x2c865638562963f 0x2c8e20a840112fd)))) (q (q (q (w 0x2c962a6858d0c51 0x5ca2a1c5430c51 0x6240634b27842e 0x2cae131823e9653) (w 0x1d4c596c5ed0e91 0x1e0c4298562965f 0x2642598c471103e 0x274a599ca67083a)) (q (w 0x1e243e54b358806 0x2cde2f887488f97 0x13aa59cc43107ed 0x12d42bc483f907e) (w 0x2ca616f8b289677 0xfda59ec2df07e9 0x2cf40638b3f8312 0x2c9e2c68b269683))) (q (q (w 0xa4413183670585 0x5140a48023018e 0x21642b24b4380b2 0x21523c4c8070f12) (w 0x2d1e45f8b45915a 0x1e262d987890735 0xe525a4c6670e59 0x2d025a5c63b153e)) (q (w 0x196c5384b4d8136 0x44c1cb4b4f8e5a 0x131c06884c296a3 0x2d56340863496a7) (w 0x8a611480bf0459 0x1cd2116c8ad117d 0x168c3a74b579562 0x19d425b4b5987ee)))))) (q (q (q (q (q (w 0x14ec3834b5b8976 0x10041ca4b5d86c2 0x2d860a58b0e96bf 0x20f63b7883d09d5) (w 0x2d8e0728339018d 0x15ca5b2c4b50ae1 0xdc40634b678296 0x1ba43a24371870a)) (q (w 0x2dae14b864a96d3 0x254c4ac8b6d8dd2 0x1cb43298667126e 0x2dc625a864896df) (w 0x254c4a68b738dd2 0x2dbc4a2865312b2 0xa5c3264b6f8e5a 0x25144a684b516eb))) (q (q (w 0x198c330893712a6 0x25525bbc72d0ca6 0x31a5b7cb7716de 0x524063436f86de) (w 0x2de62f4857096ef 0x1d325bdc6b90e21 0x1ba438c83710be2 0x1d142f684b696fb)) (q (w 0x8a5bfc6e90c92 0x1eaa135c27f04d6 0x3c08d876d116a 0x1eae07280c68237) (w 0x2a4c39a41db83b6 0x1e8444a88169703 0x14f25c1c0bd08b6 0x1f3c424820500d6)))) (q (q (q (w 0xcbc05e879b0ede 0x1dbe06a82ad0566 0xdfc5c2c3e10905 0x16840cc4b87843e) (w 0x1a2c27e4b8981ee 0x10841ca4b8b8a36 0xa0c00a8286971b 0xa1e089839c8507)) (q (w 0x2dbc1ceca8f0729 0x7fc5708734971f 0x2e4e54783969723 0x2e5625a866d0c99) (w 0x13225cbc14b0765 0x2e6e3328b998a72 0x2e7621c82e50639 0x1ce25cfc4091579))) (q (q (w 0x1e164018785117e 0x1f020bfc17f0f79 0x2e8e4588ba190ea 0x2e9e3968ba582be) (w 0x1ac3968ba302c1 0x2eae0ee819a9753 0xbbe19d823d05dd 0x210a5d6c0a7063d)) (q (w 0x11aa3bcc4eb0ef2 0x93c15948438806 0x2e4e5c9872c975f 0x29da5d8c291075d) (w 0x1042904bb396c2 0x16145d94bb5894a 0x2ede08985629767 0xe625dcc0a70381))))) (q (q (q (q (w 0x2a3c5af4bbb8482 0x2a841ca4bbd8e5a 0x2f0610a81c0977f 0x7d45e1c06b02c9) (w 0x2f1e0a583b0978b 0x18da5e4c4910abd 0x3e45d54bcb8d46 0x57a5e6c1bf1757)) (q (w 0x195c31e4bcf83fe 0x52c2ba4bd18922 0x1e1c43d863a97a7 0x13aa5eac56310ae) (w 0x53c1d948419082 0x2f6629c860a97af 0x1e0e3c188530ac1 0x2d225e2c10d1789))) (q (q (w 0x15825edc3c90302 0x6043964bdd8b6a 0xeba5efc1f90303 0x1b445d64be1852e) (w 0x212445a879a97c7 0x2f9e29f8be5817a 0x5da3c3c7870fd9 0x29c18e4be98296)) (q (w 0x2fb61a88bda97d7 0x2fbe1e5835917bd 0x6023cec79d0179 0x1f0a5f8c3590796) (w 0x2a3c396478b8f16 0x1ef25f9c3990f87 0x1a7c39a47bd915a 0x2bfe57f87c097eb)))) (q (q (q (w 0x21ee31a8b0910f5 0x31a545ca8b0179 0xfca584c37906d2 0x2b643834bf78312) (w 0x9545384bf98e6a 0x2d1e5a3856097f7 0x2a443f64bfd8e72 0x2a4614483b28fdb)) (q (w 0xe5a5ffc5b314d1 0x16cc2b04c01881a 0x201c5dd82c49807 0x1f045d388750ca6) (w 0xa54581813d02be 0x44c0b247c1878a 0x10fc1d44bbb878a 0x1cb457b88aa980b))) (q (q (w 0x101c39a4af78a72 0x30262068736980f 0x1a7c5c0cb810e59 0x161c2b44c0b8caa) (w 0xf1449a4c0d8b9a 0x30462008396981f 0x20060b28801072d 0x304e0b1817f08e1)) (q (w 0x305612a86590565 0x29c260bc1131001 0x211c2754c198e4a 0x306e20c89ee908f) (w 0x30764ac841713dd 0x1cda60fc3db0751 0x2b1c2b04c218b76 0x212612c3971847))))))) (q (q (q (q (q (q (w 0x21606f803b02d6 0x19220b5c3d51605 0x22943c84b038dd2 0x13545ad84dc8f23) (w 0x309e336864896b7 0x30a645588ad1139 0x3a416c8a51059 0x7023b6c8b50eda)) (q (w 0x2d045a68c2b8426 0x30ae04d8c2a985b 0xbb2617c2e1047d 0x8b439b4c318d1a) (w 0xe5c61ac8031867 0x169c0898c22986f 0x44c61cc3c5072e 0x237c0634c3b8842))) (q (q (w 0x30fe14b83b2987b 0x25c41eb8c418296 0x1cb4531866314aa 0xa5c5ca4c4394ca) (w 0x22f44548c42988b 0x2994353873b1176 0x298a621c5a70842 0xf0c4b88a551882)) (q (w 0x310e3ac8c430772 0x31c623c1490761 0x312e1d782951893 0x1772626c3e1170e) (w 0x163a2eec5e109e2 0x5d40b885f70106 0x23ec62645e183c6 0x2e7a518cc431462)))) (q (q (q (w 0x11fc21789cb186a 0x177410a8c430842 0x25c41e1872f0ab2 0x1552518c5a71462) (w 0x1c4c38b86770a26 0x28c22aac0c70dda 0x30ec4f2892b07ae 0xf0c61a8abc8cef)) (q (w 0x30d41ca4a318842 0x310e29c8706986b 0x5c415d81b108f5 0x8540a483b50bc2) (w 0x1f451c80c68363 0xed40b8805b052e 0x2f8452c416b82d6 0x8540d8816b0296))) (q (q (w 0x176a2f0c72f0bba 0x146c36b8a3989f6 0xcfc32186f28daf 0x313e31f83af0e9e) (w 0x314645688550ab9 0x1a9c39d8c53917e 0x12a42c7817a98ab 0x1bcc14d802300e6)) (q (w 0x5140a4833f018e 0xebc3a780590296 0x1e2407e85590762 0x13d42cf8c4f091e) (w 0x1b5c2ed84fb09ee 0x15642ee821505e2 0x108461a83b90e5e 0x5242fc47898b4e))))) (q (q (q (q (w 0x145c62783b10296 0x1e2427684f109e6 0x1cbc2ac82f10dae 0x169c2108c350772) (w 0x313e13c896e8f13 0x315e27784f70bb5 0x51411c8c4f0045 0xec41d780590296)) (q (w 0x156462b85a71462 0x30d41dc87890e5e 0x19de2d384210cee 0x25dc4b986a70c6d) (w 0x21e41cd80fd0bc2 0x22fc41388ad1012 0xee45188737118a 0x17862d38421186a))) (q (q (w 0x1e2635686a714d9 0x30d433b872b0bc1 0x17862d384210ab2 0xa5c50f80830591) (w 0x29b43298a7f0cc2 0x1cb41c885608cef 0x215445d88bd1152 0x19dc1c8c8bf115a)) (q (w 0x1e244b9873b07c2 0x9641208a310842 0x30ce61988aa8cef 0x10bc1d782bd08f5) (w 0x1cec353897713a2 0x108432983911812 0x313e1c88736857b 0xb1262cc42f07ed)))) (q (q (q (w 0x2f843798339067e 0x167c3a78c5512ee 0x145c2ed84fb09ea 0xf5c15e863f091e) (w 0x8542f082410cee 0x169c51885dd0842 0x1cbc2ac82f10dae 0x18fc247855c857b)) (q (w 0x9641c8892d0ca6 0x22fc45688550482 0x24bc62289208bc3 0xec40a789288cef) (w 0x18fc13382790046 0x3156465855d091e 0x24ba62dc6550c6d 0x316c4968c550cde))) (q (q (w 0x21e42f08c350772 0x1cec45f88ad10aa 0xaf449889130d4e 0x169c5188c3b0842) (w 0x156417886d718ae 0x30fc4f442bd8e5e 0xee44f1814b0bc3 0x31144f146d78e5a)) (q (w 0x1b5c33089e913b6 0x22f44548a3112c2 0x1084353873b1176 0x279c12c8c5a8daf) (w 0x22fc45688790dae 0x246c4f586a70e76 0x30ec21085a7057a 0x194c5b689e8857b)))))) (q (q (q (q (q (w 0x22fc45688790c6e 0x279c12c86ad0e76 0x1b5e518842112c2 0x22b443c872b0c6d) (w 0x30d439d872b917e 0x21e621082590d5a 0x25cc47f8a351899 0x1d642d38a3110f2)) (q (w 0x120c0da847c90f3 0xe0412c8c350772 0x1d6443c8913125a 0x177461d84210dae) (w 0x169c518872f0ab2 0x167c3a541b5857a 0x155437686c30bb6 0x232c4928381018e))) (q (q (w 0x86410582151226 0x120a2aac7590bba 0x1d64489838107aa 0x14cc29687188daf) (w 0x1d641c08b848e97 0x28d61eb848290f3 0xdc45b6c3d7188d 0x21e44b588d3146a)) (q (w 0x28c43ac85550dae 0x155639785590b4e 0xf6436bcbe113d1 0x246c51ac96110f3) (w 0x28c415e81b50aaa 0x2a5a0dacc3b0b4e 0x1f407542bd89e6 0x16402b81788aab)))) (q (q (q (w 0x189c29885f1018e 0x21e643c891a952f 0x5145864b858eb6 0xf6403c83b1075e) (w 0x2c362f68b6680f3 0x31364f18b678b06 0x1d24307860d152d 0x8845c3848306da)) (q (w 0x2bea5c3c3d9189a 0x17c42418afb86fe 0x24941ea87490c26 0x2e145c3891b1196) (w 0x24a25c2c1b51876 0x1d6c5c3c7490bda 0x6d461d891b18ab 0xff400a82ec98b7))) (q (q (w 0x114c15e8b890276 0x5ec0bc81b701ea 0x17c419c8a9701c2 0x1d243a3860f0c1a) (w 0x1d6c110847f0906 0x1cbc1c782bd87ae 0x278a19cc2f10ab2 0x316c19c87490bda)) (q (w 0x202455e460d836a 0x1a9c39d88c5104e 0xf0c306875713d6 0x169c62d833912c2) (w 0x6d65c281b50842 0x134a19cc66712e9 0x2882306c48b091a 0x2b2c49b43398672))))) (q (q (q (q (w 0x14bc5bf460f92ca 0x192c581805b091a 0x2a5e374875b0cd6 0x2dfe02d805d0c9d) (w 0x2e1612c824d12e5 0x297c62dc3d7178d 0xed262fc1b518bb 0x144c2694c61827a)) (q (w 0x317c4f74c638a2e 0x6d60da8c3b126a 0x318c2ed859f0ae1 0x177261dc585096a) (w 0x13f262fc2150442 0x1c6438d851b0d12 0x319e14a83ae98cb 0x5c2634c3c31579))) (q (q (w 0x310452f4c6b828a 0x9cc31f4c4194ee 0x31c1b4848098db 0x1b9435d871698df) (w 0x31ce216848098e3 0x3ac28e809b0bbd 0x18363068c6498eb 0x176a55dc5511575)) (q (w 0xfda632c4ed09ea 0x2ca418d4c778b42 0x176c28e81b918f3 0x31ee63285dd18ee) (w 0x30ea116c22d1811 0x146c2ed4c7d8ce2 0x31ee63b8c7b18ff 0xfe2640c2551325)))) (q (q (q (w 0x82c0638c8385be 0x110c6328c7b0356 0x1a4418f4c7b8bba 0x30241c88c34990b) (w 0x1e82643c663081a 0x17c0b947a1912a 0x322e41e88289913 0x13b627684f50bbd)) (q (w 0x275227ac4b50aed 0x3002646c5a71812 0x22a44048b6f022a 0x22ec46288bd104e) (w 0x14b43134c8f9812 0x198c4b74c918a62 0x32563ad8b369927 0x325e29a86db0e09))) (q (q (w 0x108c64cc115186d 0x327637787469937 0x6e400f80170271 0xfe417283051596) (w 0x110c10e80c70312 0x9aa64fc37906d2 0x32860dc831f031a 0x328e3cd88b50f9d)) (q (w 0x1fe2101c0bd0406 0x328c05e47f9912a 0x329636d86fe9947 0x6ce10c81b318f5) (w 0x1d6c2168c9518dd 0x322664482b2992b 0xfda653c09b1559 0x103449e4ca98332)))))))) (q (q (q (q (q (q (q (w 0xf463a4cab8846 0xc7c011851318eb 0x2e2c0d5818d0bb6 0x31dc1be809b05c2) (w 0x10dc5a083f507ee 0x18fa656cc6518ae 0x32c62478caf8d8a 0x194c318855d13ce)) (q (w 0x103461a872d0482 0x215445d88bd1152 0x18c660488bf115a 0x2bbc03c8a8313d1) (w 0xf141e1891b12c2 0x32b44dd86310772 0x156462b81b50b4e 0x21564f588e30e5e))) (q (q (w 0x12a577cc75063d 0x2bbc1818c7581c2 0x176c01185170a26 0x6ac0d681af031a) (w 0x2d0463b82e11716 0x319462b83f507ee 0xb840114cad886e 0x15644718cac9967)) (q (w 0x30ec4ed4cad8e5e 0x19844f189e91236 0x30dc39681130ca6 0x22a420685590e5e) (w 0x169c60488bb117a 0x31c0a483b29877 0xf0c36b8960996b 0x32b44dd8c3b0772)))) (q (q (q (w 0x308c1cc46d790aa 0x3284577828490ab 0x8ec2898c5718f6 0x147428d831b175a) (w 0x8ee0d984430bb6 0xf5411d80fd10a9 0x2eb412081b308f6 0x176c28d85a7071e)) (q (w 0x1cbc2ac844318ee 0x8ee12a8a6c8367 0x31940d983791681 0xa1639785590886) (w 0x904577c11310a9 0xdec1eb8bad1196 0x16402d8907075a 0x31dc2ed851b050a))) (q (q (w 0x110c2d385590e5e 0x24d408987c0850b 0x308e3ac81e507aa 0x103461dc113186d) (w 0x275463dc93518af 0x274462b89309943 0xf5c650875918af 0x1d1a656c48108f6)) (q (w 0x32e63ac8cb78dda 0x82c65080c718ae 0x169c6568c5f0432 0x110c397855918ca) (w 0x193a656c6d7050a 0x240c3298cbb8dd2 0x302461a890f0722 0x17446f8907081a))))) (q (q (q (q (w 0x2db462b4c3580b6 0xdec1b48379018e 0x169c1428c35195a 0x1b5c397855918ca) (w 0x244c61180c6850b 0x317c10c820b1262 0x110c632847b08fa 0x15641dc83c50786)) (q (w 0x2a0c4814c238e5e 0x308c02b890711a6 0xa1436b83b90786 0xdec1b989769507) (w 0x1b5c14283c31506 0x24646438912850b 0x214e4298c029507 0x1cb44548c23917a))) (q (q (w 0x30dc206895f0cc6 0x2e4a541ca830226 0x30d620681130cc6 0x2a0c4e5892b12e2) (w 0x321e1ea83d718af 0x82c0638c6718ad 0x321c23d8c5f0432 0x156463285a70366)) (q (w 0xa1436b84430e5e 0x16c02c83b68367 0x31a0d9c1b3195b 0x864105891318ce) (w 0x1564632847b18be 0xee436b84430e5e 0x32f60d983c3078a 0x32f44658c5f08f5)))) (q (q (q (w 0x1cbc0d983b9078a 0x6ce36b84430ab2 0x32f648982551259 0x156463284431681) (w 0x315a65fc3790e5e 0x31c65f8c87188e 0x1cbc2ac8c650b4e 0x315e1bc836906e6)) (q (w 0x315a65fc05b076d 0x31244894c57995a 0xee41e283c311a6 0xdcc1b4837918ae) (w 0x319436b82850366 0x1cca0d9c5590e5e 0x1b943a342859526 0x8b611688028daf))) (q (q (w 0xfd262bc7570e8d 0x31144b04c6585ca 0x198c4f489e313b6 0x302c39689e70cc2) (w 0x22ec45e88a9081a 0x1bbc4f44c459812 0x27bc4f185ed0e9e 0x33064ef89d91596)) (q (w 0x6ca661c43718c9 0x31945654cc19982 0x331e48c891f198b 0xc7c18b8a151715) (w 0x2d344758aca9717 0x9045c589d518ca 0x169c663811310aa 0xf5c5228c7b0b8a)))))) (q (q (q (q (q (w 0x2a1c23d875b0772 0x2e2e221821d0b4e 0x5d261ec9c51879 0x5d60a481e3035a) (w 0x78e02c805b0759 0x327c4ea4cc7818e 0x184466380c302ea 0xe3c23f875b0c32)) (q (w 0x2e2c1b483790ab2 0x2752061c443043a 0xe3c0638c9f166e 0x30c1eb84770ab2) (w 0x30e5c5836906f2 0x30c4758cc511bd 0x52c2bb40c38886 0x29143ad87468aef))) (q (q (w 0x30e06188eb8a66 0x18444878175018d 0xf5c23f875b0c32 0x2e1c49a4175843a) (w 0x209c4048c010226 0x31ea59bcc09118a 0x244a59bcb370eb6 0x2cdc5c3c3c50786)) (q (w 0x30c47585a702ea 0x2e2c1b9836906f2 0x30e0d98cc10886 0x1cda0bac14b13c5) (w 0x45461c41b3968e 0x21e449f88eb8846 0x326c49f48798186 0x25841e185a70186)))) (q (q (q (w 0xe441cd487990f2 0x256451381150cc2 0x2314413880914f6 0x15c09d81708723) (w 0xe6e00c80590022 0x5ec04b81450275 0x4ee03e855502f2 0x52c5a1804716b5)) (q (w 0xe440418ae902f6 0x15641eb839b142a 0xe3c2ac813b071e 0x1d8c3ad847b07fe) (w 0x323a09dc3d70906 0x4ec4bd89d50786 0x1d6c30d8619191a 0xf5c23d8483085a))) (q (q (w 0x13b42ee85a718be 0x323a09dc72f0ab2 0x5e649a89d5078a 0xe4623d861d08f9) (w 0x1d6c24186130e91 0xf541c8842d02f2 0x1cbc2ac85dd0b4e 0x108c61b41798276)) (q (w 0x155649a89590226 0x32b455a84810eb6 0x146c28e831b05be 0xe4463b83b90bbe) (w 0x13b42ee85a7085a 0xe4609d872f0ab2 0x32ac6478c991279 0x5e41c88b870bbf))))) (q (q (q (q (w 0xc6a09dc13b0b4e 0xec20bcc51b0a3a 0x2db4063439187ae 0xde427683d70736) (w 0x1cbc09d836918be 0x15521cdc38f0ab2 0x11fc1dc8cad192a 0xde41cd842d0b4e)) (q (w 0x15642ee84ed0276 0x303c2aa46198e5e 0x186e0a883b08aab 0x11d61088475198d) (w 0x11d430c875b0aa9 0x17741b4837909da 0xe6c2d3872f0ab2 0xe6c5c385df0276))) (q (q (w 0x30c43c813b06e6 0xaec1d640c38b4e 0xdb4063814902e2 0x263a09dc3d706fe) (w 0x261c4cb899518fa 0x1cbc6278b490cc6 0x22ec45e88a90ab2 0x23144138809072a)) (q (w 0xaee1e185a71812 0xe3c15d82bd1335 0x317c09d895b07fe 0x235c4c5872f0ab2) (w 0x11fc21781b712fe 0x1cbc62f83d70906 0xffc61b42bd8ab2 0xfdc4bf439b8b4e)))) (q (q (q (w 0x12040d58c37081a 0x245408983c50736 0x22a21d6c5a7057a 0x194c23ac72d0f06) (w 0x176c28b851b0c7e 0x90408985590e5e 0xf1457782551326 0x2bc2276c5a7122a)) (q (w 0x384025872d091e 0x265c06380230cc6 0xfd41b8833505d6 0x6b40d78189031a) (w 0x31dc2768acb07ee 0x30dc120840d12fe 0x262c46b898515de 0x245408983c50736))) (q (q (w 0x6be1d685a7057a 0xdb423f820b198d 0x6bc4ad83d506fe 0x44c1e2839b075a) (w 0x6be4c582bd122a 0x163a15ec7591335 0xa5c0a582cb0cea 0x6c44ca816b02f6)) (q (w 0x256c15e876500f2 0xffc46b89850576 0x11ec217897f036e 0x1cbc2ac8c5f07ae) (w 0x1d6c4cd4079835e 0x1e60d7807902d7 0x86410587c1018d 0x6c61ea847b03ca))))))) (q (q (q (q (q (q (w 0x6c44ad816b09d9 0xffc206897f18ee 0x245408983c5186e 0x169c4c588d700f2) (w 0x5245804079835e 0x4ec063811d024a 0xbb209dc37f06da 0x176c19b823d09e6)) (q (w 0x25fc63b83af07ea 0x22ac45688bf1812 0xaf44cb86630e5a 0xf0c23985590e5e) (w 0x11e423b813b12b6 0x262c2d38079035e 0x6bc0b5898511ae 0x31c0c48c588277))) (q (q (w 0x13b44ad837f06da 0x25fc63b898b11ae 0xf140898c37081a 0x11cc2d3813b122a) (w 0x6bc0b581af00f2 0x263c62d898080f3 0x24e209dc1b50186 0x30c4c0807911d6)) (q (w 0x4ec48a4079836a 0x1e60da80c300f2 0x2aea061cb9513b5 0x4740a1413b80fe) (w 0xb8406380230312 0xc7c18c80a105be 0x10dc18f809b086e 0x6f459483168287)))) (q (q (q (w 0xc3c1fa416b886e 0x4740928cb2835f 0x10dc04d8c2b0636 0x10dc63c81bc8363) (w 0x6d418583f4836b 0x50e21b81430362 0x8c0d8c2e107e9 0x6d621b811d024a)) (q (w 0x6de1be836b018d 0xaee21b830507e9 0x8c15ec18d07ed 0xc6418f82e10142) (w 0x145407542cb886e 0x4e427e803b066b 0xc5c0c8818d0d16 0x10dc0b581c1037a))) (q (q (w 0x6be21b81ae82d7 0x6bc0dac1b50381 0x277c4ec80790286 0x326a0a1c43711c6) (w 0xeb649f839b8b7e 0xee40bac1750761 0x50e0a183ad08ef 0x277c21b82131681)) (q (w 0x16fc64c447991c6 0x50c23c83ac89db 0x31144f5414388ee 0xeda23cc5b30c62) (w 0x17b42b945559616 0x177e62689ee8b1f 0x50c4dd847913ca 0x50c1e18a348287))))) (q (q (q (q (w 0x18662f587488287 0x6f4022818d0271 0x16fc61b461d8382 0xf1408986318846) (w 0xb2c0d7816a8f83 0x13f40c883f282d7 0x5ac30e80a70616 0xec20b5c4371986)) (q (w 0x9ac1f183f3829e 0x18b44f3863f18da 0x1cd45db8691091e 0x21d44f188bf10b2) (w 0x200c4038653115a 0x26ec2068c011726 0xe3c3e0893f02d6 0x277c4ec80790ab2))) (q (q (w 0x246c1e2811311c6 0x37c5a0461d8286 0x13f401185190096 0xfdc0c8818d034e) (w 0xb2c0d7831705c2 0x277c4ec8aef0482 0x10dc30e83c511c6 0x246c3e0893f1986)) (q (w 0x86c5a041af8286 0x10dc0d785b313ca 0x24fc30e88e313be 0x6be0a1891b0f82) (w 0x17b4165c6f10e9d 0x2a244f789e313d2 0x6bc4dd847913ca 0x238c4ef87c1127e)))) (q (q (q (w 0x18740a1891b078a 0x276415d81b48287 0x238c0a18079086e 0xcdc1f183ae835f) (w 0xfd20dac0c706ce 0x6d40748521060e 0xe3c0d78139008e 0x6240c681c10ab2)) (q (w 0xaec0de819109fa 0x1e421b88e30286 0x6be4ec8cc313be 0x70215dc7571649) (w 0xc4413581bd01ee 0x18b44f3863f0626 0x1cd42b18691091e 0x22b443a88bf10b2))) (q (q (w 0xe5c3298803100e 0x177c48d81131726 0x276403c847913ca 0x26ec206814311c6) (w 0xdd462441af835e 0x246c135c96106ce 0x6bc1dc83c50786 0x6be0a188e313be)) (q (w 0xc4606381490bc1 0xeb41dc83c304d5 0x6bc49f87c11236 0x6be0a188e313be) (w 0xcdc1d78169076d 0x238c4ef8209018e 0x5a60a181af01ca 0xec41db82b907c5)))))) (q (q (q (q (q (w 0x5a407281b503b2 0x50c47189df071e 0xd9c1884169835e 0xeb41dc83c312c2) (w 0x5a449f87c11236 0x238c4ef81af01ca 0x16cc42a41438286 0x6be463880a82d3)) (q (w 0xc620dac5e30e9d 0x198c536426b85c6 0xf5c23d43118cba 0x11e60a18443075b) (w 0x30922efc3b908f5 0x178608985b3081a 0x272230ec771001d 0x2d340e04771896a))) (q (q (w 0x5ac00f80170272 0x110c03c8559071e 0x32820b5c4790286 0x16cc64347c197fe) (w 0x202e4e589d11007 0x200e49588031261 0x16cc4b8866314c9 0x200c0898c251726)) (q (w 0x1d641ea880b081a 0x110c3e0848108f6 0x1f060b584790286 0x110c401c7630901) (w 0x25ec61a8a7a9017 0x1d6c40589d5126a 0x11ec1ea87c10902 0x50c221847902d6)))) (q (q (q (w 0x14c43a78a4482d7 0x177c0b584798a66 0x1d3a0b5c1430886 0x202e38287c18db6) (w 0xeb23d0c7a10179 0x253a1d6c143085a 0x22f44ac875b10a6 0x2dbc48888a90226)) (q (w 0x10b424083ad02d6 0x24d21d6c39b0286 0x177c1d648538eb6 0x24421d6c143085a) (w 0x1d6c241811307ae 0x2564404894f1802 0x22cc64788270b66 0x32ac2768b6f127a))) (q (q (w 0x24dc5f0895289db 0x13b627683c30772 0x13b42df81150365 0x1d6424144ed9956) (w 0x20262a780c68bbf 0x50c0b583ad09d9 0x1d3464b86248287 0xeb63ad85f102d7)) (q (w 0x2e22276c5b31505 0x15c04241ad835a 0x215619e8c30810b 0x12e2044c0570111) (w 0x123425b44b9891a 0x12ee24684ba896f 0x12ba2fcc5310bf1 0x14c42fd44af8916))))) (q (q (q (q (w 0x1bce29986f28bf7 0x54a14fc05b053d 0x14b42ab415380b2 0x21e02b80868a5b) (w 0x2d8a0edc53103b5 0x1440a045338a66 0x150629285408283 0x12ca29ec5250a79)) (q (w 0x13c03644b380aa 0x1be027806e80db 0x126a038c04f00e1 0x121c24f449b890e) (w 0x155e29485e6893f 0x12722f3c52b0dc1 0x149429f449d890e 0xa36029828c8a7f))) (q (q (w 0x2a12147c053051d 0x14ac36f46e18cb6 0x21661ea8afc8dbf 0x2e7243cc3bf16bd) (w 0x19bc63648ab8d7e 0x183e4b5860e9177 0x2ea2475c04f1585 0x10dc5a64a35879a)) (q (w 0x2a1620d8bee9507 0x2df255ac66115ed 0x1d2c3064abb8eb6 0x1d2e1ec8c4a8c1b) (w 0x23a561c4371859 0x14943b7408f881e 0x1dfe3bf800e8edf 0x3a3bbc777001d)))) (q (q (q (w 0x1e7c05e400f8ef6 0x1e6e3cd80bc8ef7 0x36205ec7a30179 0x1ea407940d98f4e) (w 0x1e7e3ec823681e7 0x8da3d1c7dd046d 0x1f5c11b47a78fb6 0x13ae42284ea846f)) (q (w 0x16723d4c85d0b39 0x217c2ce47d790c2 0x1f6644386868b3b 0x8da343c8850d0d) (w 0x231c3434237918e 0x1f6e45088388d0f 0x1e8a3eec8a1113d 0x22843ec47a39142))) (q (q (w 0x20e643a883a8fb3 0x1f5a06cc87501b1 0x22f407947d790ea 0x1e7e45e879e81e7) (w 0x1e9a3d4c8bd0f51 0x209c3fa47a7915a 0x1fbe41387ee8feb 0x1e6a413c8b510c9)) (q (w 0x22dc3cb479b916a 0x203e45b880e8f2f 0x222a415c8b71055 0x22dc30e483b916e) (w 0x20fe45b883e8c3b 0x1eca419c8a51065 0x22943f047b3914a 0x1f9e45287e68fc3))))))))) (q (q (q (q (q (q (q (q (w 0x1dda422c8a51101 0x21ac4274777912a 0x3e435800e909f 0x13aa05ec86b0179) (w 0x20743c944eb90d6 0x1e6640e87988f27 0x1faa3eac81d0fa9 0x20743f947eb903a)) (q (w 0x1ff640e87fc8fe7 0x206a408c81d1021 0x20743bf481b903a 0x122e24580228eff) (w 0x8a277c4ef0045 0x12340114485890a 0x13de27b8022891b 0x8a40ec8e70045))) (q (q (w 0x27c4011485d93ea 0x21864c2802290bf 0x8a432c9650045 0x2814011486b942a) (w 0x22064a1802290eb 0x8a442ca090045 0x268c011488793fa 0x22564ec80229117)) (q (w 0x8a44fc91f0045 0x280401148a19422 0x8e5068022914b 0x13f200fc01f09f9) (w 0x8427e4017802e 0x149c24484b28043 0x12e629784b88967 0x12ea25bc52f096d)))) (q (q (q (w 0x23a424244bb8a5e 0x123602e848c890b 0x217227ec04d1039 0x23b442f481d91de) (w 0x217e46b886090bb 0x21aa430c8d310c9 0x23fc43a4865921e 0x21d6467888090d7)) (q (w 0x221a440c9031109 0x23cc4fc488591ee 0x222e46d888a910f 0x227a44ac8e31129) (w 0x242c450489f9196 0x229647d88a49143 0x28d2011c9070045 0x10dc5a048ad8cce))) (q (q (w 0x22de21b8c76916b 0x97a3b7c1c90edd 0x1dcc3ef88410d56 0x7c443425f8eda) (w 0xb841728017117b 0x65c27b48c79456 0x24dc12a8950832f 0x239e5fb80c691af)) (q (w 0x23b64b9869f12ed 0x10b41b4837911cd 0x23fe03a80ea91cf 0x241e53b829b10c9) (w 0x12a48fc19118b1 0x7a187c30f061a 0xdec401494398ca 0x11ec6238b089007))))) (q (q (q (q (w 0x1dd24b2c42d07ae 0x1a3a242c485103a 0x10dc56047758dde 0xd3c34a8ae2930b) (w 0x298432e89709347 0x16ec0fc81a093b3 0x27d6377864893e3 0x1c1a1c5c0bf0715)) (q (w 0x1e9425949f986b2 0xd5438347a58a4e 0x279c22089b093fb 0x280634886a30e82) (w 0x181a502c5e30e91 0x8445e4a098bc6 0x28360358b9a917b 0x2846010801f10e9))) (q (q (w 0x2856010801f137d 0x182a421c3511085 0x14e45e184cb0ab6 0x217a51ac06b0cca) (w 0x66a565c01f0042 0x2ba60e081bd0246 0x702578c53715c5 0x1f6c3df4af78262)) (q (w 0x7c00b88948f7f 0x5c44547db8042 0x2b2a57ec021003e 0x265c3638acb802e) (w 0x2341804b019316 0x184157408d86a6 0x1ac33282b29617 0x1940fe8164964b)))) (q (q (q (w 0x2cde36487409653 0x255a50ac0171429 0x124431d4b41821a 0x1b6c3804b438cbe) (w 0x16a42d88846969b 0x2d8e0868bdc96b7 0x17ee0a885fb0ae1 0x253a5b6ca9b16c5)) (q (w 0x26e25bec1ff03e6 0x11c40ff89af165a 0x2e2e12886369713 0x2f2257ec9a915f9) (w 0x20da5cec7bb1536 0x131c31d88378f6e 0x16d45ce8bc49753 0x20f44244b9d821a))) (q (q (w 0x2b1c5b14bc58a7e 0x17ee2fd857497bb 0x2fbe60884011635 0x5825fbc06b1829) (w 0x32025ffc051009e 0x5c5084c0f849a 0x1f6e4ef87da9423 0xa24616c13d076d)) (q (w 0xb5441e87949863 0x30d618082fb0122 0x1d1a61ccac90731 0x5c45e4c458db6) (w 0x31265768394917b 0x1482625c5810ae1 0x1a4c3804c4d891e 0x317e2d48560989f)))))) (q (q (q (q (q (w 0x1d1a636c6930c6d 0xa3a385c4810e16 0x5c09c47e78fce 0x7040de80f70316) (w 0x182209cc3151612 0x111c49b43158a7e 0x31ee222847e98f3 0x218263ec6911949)) (q (w 0x320600b8021003e 0xea2643c6a11081 0x25ac6404c8d84f6 0x18f424b883e9903) (w 0x90c1594c8f98da 0xd7c29d80d8992b 0x328c10340d980ca 0x158c283849c992f))) (q (q (w 0x32663cd88290ac2 0xd5411a842907dd 0x36264dc2b3055e 0x44c6084c9f83fa) (w 0x165e2cb85609943 0x328e0f581d302bd 0x32961ad81fb08dd 0x279a655c71d14e1)) (q (w 0x32ac3aa8cb38e3a 0x267a660c39904aa 0x29ea662c9b90eaa 0x27aa664c7550ebe) (w 0x198c66489ef0ea2 0x330454688a90e5a 0xaac5f74cc1998a 0x2fbe20081ff182e)))) (q (q (q (w 0x33261a5845508d5 0xc030814102c1 0x1e8441487b5093a 0x28ea001cbff0f36) (w 0x11b2665ca2f0eba 0xc666c1eb08ae 0x141c5f78cc91996 0x2e84557881f0ac6)) (q (w 0x2a3432e86670cc6 0x30445c98c25100e 0xec25f7c3cd0802 0x333e5d38ccb827a) (w 0x26bc4da81ff0cc6 0xf344dc87530ea2 0x7ec5d0816499a3 0x30445f7880700ca))) (q (q (w 0x330422e83e319a2 0x3e41d84bef879a 0x1e7430e822f1116 0x28422a845701b2) (w 0x6ec4be846f0116 0xffc20188250382 0x1cb40c088b31162 0x26d40ff866306ba)) (q (w 0x1d4c3a883e3135e 0x26e4662893b0eaa 0x44446c89a1134e 0x3f4089810d0206) (w 0x158a06cc3cd17de 0xd941564bef890e 0x158a11ac2d3046a 0x1812283c5610a0e))))) (q (q (q (q (w 0xaca660c5370b62 0x1c12662c0610072 0x14e41588cd18662 0x22cc3f7806b19a7) (w 0x33561a688af0fba 0x16c438385090abd 0x14a43044cd78a6e 0x11542374cd98a4a)) (q (w 0xfc266ec34b19b7 0x1dcc41f8cdf85b6 0x338629f884d1096 0x1c1c19886330559) (w 0x1c02671c34d0e0a 0xcbc19982ad0c66 0xa940b04ce5869a 0xfac34280f10e02))) (q (q (w 0x94430e842907d2 0x2ffc6368693048e 0x12740358b988853 0x20a440c84590852) (w 0x2f43ce87a5101a 0x1822214cbff0f36 0x21a429f8b998aae 0x33743cd87a11092)) (q (w 0x22c4412887319bb 0x21cc3044ce79166 0x212c41185570a7e 0x20a4415846f104e) (w 0xaac001849d08aa 0x594673872d0cba 0x209e0ff83cd1786 0x22c44388b4919b9)))) (q (q (q (w 0x209c5d087bd1046 0x1cb2411c1ff079a 0x2bd4396482795a6 0x127266ec66306ba) (w 0x1b345364ce7905a 0x2f444b85e699d3 0x140c280855e99d7 0x3372677c70719db)) (q (w 0x33c61e6845703d6 0x33ce292852b0e09 0x33d63a9875114c9 0x182a06cc72101b1) (w 0x17943034cf78a7e 0x33ee128830099f3 0x33f6028804f02c5 0xaca67fc06b055d))) (q (q (w 0x56c2374d0182b6 0x7bc66e4d038566 0x2102682c3c908ae 0x18743b9879d0dba) (w 0x48c098889e9a0f 0x342e2028bde9a13 0x3436156802b0561 0x245a3f3c7e70ef5)) (q (w 0x2b246088d0f8e42 0xf24331872d1166 0x8043ce4c119236 0x33240c082450c3a) (w 0x100443c8107022e 0x34146088721122e 0x1cb445988251592 0x24c41e4835d0cc6))))))) (q (q (q (q (q (q (w 0x1d4c3a8891b1256 0x232448e89350eaa 0x7e42364c119246 0x3646084d05880a) (w 0xf8c0898cce81b3 0x7fc3318721133a 0x1d4c3a889cb13a2 0x117448c83cd13aa)) (q (w 0x1940fd81649823 0x7b40e88ba69a23 0x48c09889be9a27 0x345e12386369a2b) (w 0x1b344e682550c6d 0x1d544ea46cd8d22 0x36606c8c111376 0x30461aa835d1301))) (q (q (w 0x2b2465087471371 0xf34331872d1166 0x346e12a83989a33 0x29c268ec99f13ce) (w 0x346268fc9b91a36 0x22bc3ee835d169a 0x34661e686630e5a 0x1202690cc450e01)) (q (w 0x1afc57e4d238686 0x3482692c97d0da2 0x1c02693c69106ba 0x348e3a386db1a46) (w 0x1c7468f8d271a3a 0x22cc56487410d22 0x198c39688af0fba 0x602693c721079a)))) (q (q (q (w 0x198c1e6835d03fe 0x34ae5b1893a9a53 0xd745c4cb891359 0x22cc5648b51104a) (w 0x34b61e686630e5a 0x11144be8a011715 0x1c744d88d2d133e 0x1c8469383ff16a2)) (q (w 0x22a43db88b31592 0x28061e686630e5a 0xffc2238d29133d 0x3464691899e9a4f) (w 0x24ec69387410d22 0x22bc3ee87211372 0x34661e686630e5a 0x1e7415982430c39))) (q (q (w 0x348e0c081fb02b6 0x2bf429a85eb0c49 0x1d1c36d86890dfe 0x1d040e086910a3e) (w 0x944680451f935e 0x267c608897d0302 0x147c1ff8447089e 0x26e449d871d1362)) (q (w 0x44c0868d190e42 0x22cc3f78a0101fa 0x198c39688af0fba 0x1c7468e451f879a) (w 0x28065b6881e8d13 0x2db64cb86c11325 0x7cc030850b1869 0x60415983010c76))))) (q (q (q (q (w 0x1654201835104a2 0x1b1c3648afd12fa 0x26d44d389b10d72 0x1fd43488ca11a22) (w 0x22cc564878b0fde 0x22a454d8bef0f6e 0x29b2180c3cd0e5a 0x1a2438589b51a36)) (q (w 0x22cc5648d1f0602 0x1d0439083cd0e5a 0x12d452b43018e3a 0x287c53586e90c92) (w 0x199c344ca6d14e2 0x1c7418086530cba 0x1c2e2a686248603 0x2e2261ac1f3199d))) (q (q (w 0x24ec227897d06a2 0x209422e83e3186a 0x1cb44598ac916a2 0x34aa5c4c3cd07fe) (w 0x2b245a888a91536 0x30d61e6872d1166 0x153431285ed1359 0x2d0c4d28c35135e)) (q (w 0x1114223897d04a2 0x1c744d88b891a3a 0x1edc5a889b9136a 0x1cb445988a91592) (w 0xc041ff8721079a 0x1b2467443018a3e 0x199c38e86889713 0x147c18086530cba)))) (q (q (q (w 0x1d1437489b28603 0x1ae43638afd0b46 0x1a264da87410376 0x210c1a884571a45) (w 0x113c4cf897d1992 0x24ec34483ff088e 0x26e446c89a1134e 0x22cc41287ef0e42)) (q (w 0x44c07e83cd0e5a 0x1a260888103021a 0x1c8461ac71d1361 0x44c344865d199f) (w 0x8a180c51f0602 0x28f40108017003e 0x1a2636486d10a3f 0x7c603281f102c9))) (q (q (w 0x189251ec13d1521 0xd4c1594a918a8e 0x1b34607863699d3 0x1c7439089cd133a) (w 0x602366c7410d22 0x304449e8d1983e6 0x1104225844d1376 0x346e1ff8663079a)) (q (w 0x267468ec1131725 0x1edc36683ff1a36 0xf34331872d1152 0x22a43db86cc9a37) (w 0x1b044e6865d0e5a 0x346c4e883cd0e82 0x24f41a88d188d83 0x112c22689bb12fe)))))) (q (q (q (q (q (w 0x1b361ff83cd0882 0x26745648255050d 0x197439686cd1166 0x1b041ff871d139a) (w 0xa1e06c8301079a 0x244409cc1390901 0x45448d86d10d7e 0x2e7c1cc8b5f122a)) (q (w 0x245c3a089251196 0x197412a8b871542 0x1c74390892d122e 0xe52180c7410d22) (w 0x18ac3908917197a 0x1c7449646c187fe 0x22cc56486c10d9b 0x197436646c18e5a))) (q (q (w 0x246c22089168d9b 0x1b3436083c90786 0x36414389190602 0xa1e57389aa81b3) (w 0x29245278d290802 0x1d543a9875113c2 0x1b0651588bc8603 0xc064e3830114a5)) (q (w 0x2ef2366c8a90e59 0x252a45ec255079a 0x28ac1ca840b0272 0x1b4435f89ab11e6) (w 0x27845508b9f131a 0x292c4d58255117a 0x249c1e6871d15ce 0x292a45ec7410d22)))) (q (q (q (w 0x2b3c4a548f38e3a 0x112c22689e1131a 0x252a225c3ff0882 0xe5c4c6810b089e) (w 0x2b2422589ab173e 0xffc39688b3104a 0x112e49383cd117a 0xc04225865d11e5)) (q (w 0x36606c89c7124e 0x2282180c4051a31 0x29040108017003e 0x323c198879c8897) (w 0x14f466848bd8e02 0x1a8441f884b0f3a 0xacc03288bd917a 0x2b3e6368b25055a))) (q (q (w 0x33aa5decbe50a79 0x60c0794cd18662 0x11bc681877302b2 0x21243cd84550516) (w 0x3344382853d109a 0xab4159806100ca 0x13841ae83cd164a 0x1f043804ceb89d2)) (q (w 0x40c2b14d1986ba 0x1a4c31988470efe 0x91c68c8d1b8d42 0x17ac5678d1984ae) (w 0x2b3e2fe835d0b2a 0x242468c85ed14b9 0x22a454d8a3f141e 0xf3439688af0fba))))) (q (q (q (q (w 0x1bd422e876b0ece 0x115419683f09a3f 0x21243b9879b0306 0x1ac032853d109a) (w 0x30b40b1418389c2 0xac41448cd103f6 0x242438087070306 0x229c0d78a3f141e)) (q (w 0x1f74459878b0fde 0xd741e6872d115e 0x336c3bd418399e2 0xa24158806502b6) (w 0x6ec3b98bab076e 0x18cc2b180fd0206 0x95c1238d1f0306 0xc0456789570bfa))) (q (q (w 0x11743b5876706ba 0x1f744e98cf10dea 0x22a454d87b7115e 0x1cb445988250fde) (w 0x283c51f8933079a 0x33ac45e41839212 0x2c9415682b300ca 0x28fc50789090306)) (q (w 0x1edc45987ef104a 0x1cb445787dd1152 0x24cc678835d079a 0x11743b585fd13a6) (w 0x17c457441838dea 0x31b42258d19014e 0x2b3c0c1867f09d2 0x1fbc51f8a0f1212)))) (q (q (q (w 0x22a43db8a9b1166 0x33c439688af0fba 0x1bd422e876b0ece 0xf341ae830112ae) (w 0x36449989d314a2 0x1d9e3928a6e8307 0xec20c1c0d90306 0x22f65d3813d079e)) (q (w 0x341c08185610c06 0x242438087070a6e 0x22a454d8a3f141e 0xf3439688af0fba) (w 0x91c68d87070a76 0x28fc507890904ae 0x22bc3ee88a91536 0xeba567c3cd0e5a))) (q (q (w 0xab41448d19879e 0x1cb445987ef159e 0xf3c23d4acf879a 0x290448581c31612) (w 0x347e44885e69a37 0x348e081813f174d 0x29f2693cd1b159d 0x255a695ca670eb6)) (q (w 0x317c5b180fd1772 0x1cb44548a9b1a4e 0x3c41f74d27879a 0x34be08181611a5b) (w 0x31b464786a1107d 0x323e2ab8cc08d43 0x33064588873107e 0x29d2698c7a51419)))))))) (q (q (q (q (q (q (q (w 0x16742f1874f0dde 0x3f44ab81bb02fa 0x16a462f844b16c6 0x2b4c6938acf0b2a) (w 0xf3439688a91536 0x158a567c75b14ce 0x95c2718b630852 0x6bc62f86a11982)) (q (w 0x2a6c459878b114e 0x22c441c88a90f6e 0xf3439688af0fba 0x326c0ad860a8853) (w 0x1a8431b85a90df6 0x1dcc0dd824702fa 0x434081811112ae 0x2034434842901fa))) (q (q (w 0x1e6c3d0877b0f3a 0x299c567834d06be 0x28fc50789090eb6 0x1fbc45381af13a6) (w 0x21cc45487b71166 0xe3c1e6872d1162 0x29f43928a6f13da 0x29440c189ed1a36)) (q (w 0x179a0c1c0d91266 0x1a8c128870118da 0x93c048442986aa 0x1a5c16a82fb05fa) (w 0x33ba16ac35509c6 0x30c415844e38d52 0x127403588ad0d2f 0x211c6758563049e)))) (q (q (q (w 0x34a454d87ef09c6 0x225c21488290f02 0x1edc45787dd017a 0x1e6c3ca82d51152) (w 0x7ec4128cc919e2 0x100c1aa83010302 0xf3439688b30fea 0x10a63518b8a85ab)) (q (w 0x1d9a271c6dd0e01 0x22a43db86a98852 0x60c4cc83cd0e5a 0x32620c1c0d91266) (w 0x20e44548a9b1a62 0xb643ec480d9162 0x18fc41e86db0d22 0x19b425a8829184e))) (q (q (w 0x203466a8a25093a 0x2edc52e8a75091e 0x90451f8a0f1212 0xe6412a8a6f04a6) (w 0x1e2c5948c5f1592 0x1f740898cd71166 0x1cb44548a9b115e 0x34ac4f642d9879a)) (q (w 0x32643d28b9a901b 0x242416c834d054a 0x2a6c4588839147e 0x9544068b291152) (w 0x2b24650839904a6 0x1cb4459878b0226 0x1a0c3804897879a 0x335c42083f10d0a))))) (q (q (q (q (w 0x2e9c15287730396 0x7b46898bbb1a46 0x9144068c5f112e 0x44c650839904a6) (w 0x283c4848183136e 0x229c0d789d3147e 0x2a6c4598ac90f16 0x1cb445787dd1152)) (q (w 0x36449983cd14a2 0x208c3ac89ec8307 0x141c2b18a7d0932 0x317c53c8a3f1212) (w 0x22cc3c58b29101b 0xf3439688a91536 0x299c3ab8a7c9047 0x2b3e53c8823112f))) (q (q (w 0x309e14480f9076d 0x8bc123879f1142 0x326e14782b09863 0x18743bd87e500ca) (w 0x26640508c310ee6 0x11bc201845507ce 0x1d644f681ff08e2 0x28fc507890914fa)) (q (w 0x7fc66d4cc1879a 0x1fbc4128cc099af 0xf3439688a91166 0x6ec0e081110206) (w 0x3f4499810d12ae 0x29e44998acf112e 0x33060fa8ba6959f 0x1d9a567cacf0ecd)))) (q (q (q (w 0x208e53c88971046 0xb6c66dc4970d65 0x30c431b8ceb8c76 0x2844448773048e) (w 0xd2c4cc879b0ef6 0x1d644f6835106b6 0x28fc507890914fa 0x1d9c4ab8a790f6e)) (q (w 0x4444ab81bb0382 0x208c07e810d0206 0xf3439688a9159e 0x1d6453e48239266) (w 0x26dc6508acf93da 0x1cb44598ac91046 0x208e53c8933079a 0x33be22b81eb08dd))) (q (q (w 0x1824030850319c1 0x2f0c0b281cb0c0e 0x344c5e78ca31a46 0x299c4f681ed18be) (w 0x242453e87570eb2 0x229c0d78a3f141e 0x22a454d88b30f16 0xf3439688b110e6)) (q (w 0xd02670c0ad14f2 0x29d416786ed053a 0x26c06383f114fa 0x33bc42183431332) (w 0x6bc4858a4108ae 0x1cb44598825114e 0x7040e18a79079a 0x4344ab81bb02fa)))))) (q (q (q (q (q (w 0x24cc4118ce101fa 0x274c0c18a79159e 0xac20c1c0d914a2 0x1dcc1a0c2b30462) (w 0x40c088815b1047 0x11243bd899905aa 0xc040c0895703f6 0x283c484835d1992)) (q (w 0x26dc3f78825147e 0x22cc56483ff16a2 0x2662421c3cd0e5a 0x210c4f6843d0d52) (w 0x2d444db88a90f6e 0x1cb44598ac907fe 0x7fc44b46a9879a 0x20343b348438302))) (q (q (w 0x1e2c1e68d11112e 0x29e44548a9b1166 0xd444cc84491682 0xffc5a889b71086) (w 0xf3439688b31592 0x29e456786a914f2 0x79c45e46a98d52 0x26dc21f8957021a)) (q (w 0x22cc56483ff16a2 0x33344f641e78e5a 0x60c1ff86a903ce 0x274c39688b3104a) (w 0x36449983cd14a2 0x2c0c25a8a5c8307 0x194c3338a2514fa 0x1aa653a866314f2)))) (q (q (q (w 0x12a0c1c0d90306 0x3b445081310142 0x9041db81410536 0x1a8409e805f0f6a) (w 0x5943d0879d0006 0x28d466b8c5f179e 0x20e43db882503fe 0x255c67888b110e6)) (q (w 0x1e2c688835d0602 0x158c2478a750a0e 0xb544cc88a91536 0x22cc5648ca1136e) (w 0x283c51f83cd0e5a 0x3344158480d9212 0x1c1c512868100d6 0x188c29a85810e0a))) (q (q (w 0x203453385ed0c4a 0x1fbc51f890914ba 0xd7467888af0fba 0x1cb4459878b1a22) (w 0xaca406ca7d079a 0xb52421c06104ae 0xb5651f8a0f1212 0x24cc4e9880d14f1)) (q (w 0x1dec6188772901b 0x34a466b8cdd07ce 0x283c4848c9f03fe 0x22c445483cd147e) (w 0xd7467888b3104a 0x188c2c0852c87cf 0xf9c53385ed0c4a 0x2664053809b0142))))) (q (q (q (q (w 0x255c45487b70852 0x22c53c835d0602 0xf343968a5d14fa 0x6ec0e0872514de) (w 0x203407e81030222 0x22cc5648ca1136e 0xd7418089570e5a 0x24cc4e983cd14f2)) (q (w 0x56c64a877287cf 0x1dec16a81030222 0x3324238899903f6 0x255c1f383ff0892) (w 0x29e4678835d0602 0x209451f8a0f1212 0x274c65089b70fde 0xf3439688b31592))) (q (q (w 0x19c45b842d59266 0xf9e2f6874c8603 0x17ac063809b15d1 0x143c04844298be2) (w 0x90c16982fb05f2 0xbe62f686248487 0x58a287cb1114e9 0x143c53e452d8d2e)) (q (w 0x364528818305aa 0xf3c21f847e85ab 0x2d8c4db8957101b 0x1cb44548a9b05b2) (w 0x17b40b542d9879a 0x22bc3ee82d914ce 0x5ae52e83cd0e5a 0xffc1e78b51136d)))) (q (q (q (w 0x26da16cc4810906 0x11fc4cc83cf173e 0x5ac0e181e71612 0x242c52082d90686) (w 0xf3439688b31592 0x79e1d68c6e82d7 0x29f21d6c3cf08fd 0x27b44998a5102d6)) (q (w 0x186c1b8416b94f2 0x29741e782d9112f 0x2eba16cc90b1482 0x1ba453a4a4180c2) (w 0x26641ff8ab6959f 0x24cc4db8b9f16a2 0x1cb44598ac905b2 0x5ac4f68933079a))) (q (q (w 0x36452889d305aa 0x36606c86a90306 0x32840b5c72112b9 0x22cc56489790307) (w 0x25ea16ac9130e5a 0xb5416cc9610eaa 0x1d444bd42d592f2 0xb541e582d88d53)) (q (w 0xb564b6891312f2 0x1cb44598ac90305 0x1b4435f81388307 0x102c3a0895b126e) (w 0x25745a883ff0812 0x25b448988d30e42 0x25e40c1896112d6 0x1cb44598ac905aa))))))) (q (q (q (q (q (w 0x5aa09cc96d1226 0x244c4bc8139078a 0x195438e89728273 0x1aa44bc897702d7) (w 0x1604311418392f2 0x25e40b5813885ab 0x25d20b5c0d912be 0x5ac4bb897b1622)) (q (w 0x3644af81390306 0x280c47e8ae28273 0x260c571416b9466 0x2b8a0c1c98911aa) (w 0x98216ccbff17de 0x14c118877b0fc2 0x4440ad82b10566 0x1a542d68cf305b2))) (q (q (w 0x1cd439b86a70d4a 0x2a6c55287dd1992 0x7ec41287ef0f16 0x60445988a9115e) (w 0xf343968c0b19e2 0x292a118c40706ba 0xf3460586a98e4a 0xe3c11887e1880e)) (q (w 0x2d0634f86a892d7 0x20fc09f86dd0f35 0x213442588490ee6 0x2ebe38387010a7a) (w 0x2ebc618c2a50c6d 0x2e9c0b2806100ca 0x1edc459878b1786 0x1cb445787dd1152)))) (q (q (q (w 0x1b7441f4c6f879a 0x32561038c970fa2 0x14f442680f30ee5 0x32540e381c5115a) (w 0x210c383870101aa 0x1f7445987ef1152 0x32561e6872d115e 0x325c0e38c3102c1)) (q (w 0x30c664a834d06be 0x20bc64ac49d0ac5 0xd3464c8d230efe 0x2fbc637482f975e) (w 0x22cc3c58cfd1536 0x1cb445487b71a2e 0x156c31a4c6f879a 0x1cb445487b718de))) (q (q (w 0x14ac37f4c6f879a 0x16f46378c998a4a 0x1a7c39985b30b5a 0x22bc3ee88a9154a) (w 0x14f2637c3cd0e5a 0x1d6c5384ca19092 0x1ccc2d98cd194c2 0x157c030849c99af)) (q (w 0x30c2670cbc302ca 0x22cc3c58bff17de 0x22a43db8d171536 0x1272618c3cd0e5a) (w 0x20a464a4cc5998a 0x22a454d882e992b 0x2f0c67e88af0fba 0x5940328061174e))))) (q (q (w 0xf3439688b30f16 0x7440e583f0905f 0xa94151823699df 0x1e6c424853d0e0e) (w 0xb6c3ec86dd19de 0x1f7445381af105e 0x2e9c5e18cfd115e 0x22cc3c5816500ca)) (q (w 0x32523ecc3cd0e5a 0x2a6c3ec882f907a 0x5940308bc31152 0xf3439688b30f16) (w 0xfb3 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,25577393796731455205518662774814461673645434634256),(7,14942159955973048942596),(11,1053962173398220933),(15,1053962173398220947),(16,1053962173398220963),(17,1080952980809744496),(54,9740061028098951421956),(55,9740205143287027277828),(56,9740205152083120300036),(60,995364242830393397),(66,92369782481033),(67,900803498022609028),(68,900812294652502148),(70,742796666782169733297973993489),(71,25942680003081725013854013281011702741382419578886),(94,14942214005766452543494),(97,69823915659910077955506240),(108,544757697216952384430357315625),(121,1878015339741216787),(141,1703885825068828578298268649308164),(156,66498742336053757865033852),(157,596747853952022052270171693201),(160,152834129715218),(161,435807185773713844138603446325),(169,963857191877664914),(180,37782510914144219571716116),(181,564532698138107373520033136656),(186,105565465550912),(188,8154384221869138354346),(191,2629913),(192,3837215534296473141280),(193,425883413369146834369548369936),(203,8080516166485946712196),(214,121506639339669),(215,3383611),(216,103366643785891),(217,563000536660934676),(218,17114710111),(219,8892258482369632387206),(237,1004400035360940166),(241,1507463),(243,2256025021392388113889595997606179379642097301940264042544),(248,84626873593023827017891857),(257,1582186419313723367543556622385158),(276,1008911880453062808),(278,1391681010508718133),(280,2535581006340544848174837641060377),(282,27771831772040319620840903130854653694159691735056),(283,1860009738398629923),(285,8855464037671833509925),(289,408383370660075618490297933772926430085124),(303,11419197076555677939049360733958707010131013451780),(309,71335294173751263376998563),(321,1026919682631073957),(322,207266331328604),(323,116556554731572),(326,161631296618535),(327,161631296610338),(335,1035923583082487970),(349,77077913344507013819007129),(350,103366643654803),(357,140203236507823),(362,77379554490089514464780448),(364,31060032041904160412696564435997506873484902563856),(375,128655344099495),(380,77380661308244735920046240),(384,1085498367583903945),(391,71636086715060426458071173),(392,131956697014313),(394,7140240110045289805714232455725072),(410,71636418769958504596865160),(412,126457260343401),(416,89464347826477860678557704),(439,72845381487569829492818054),(440,8892258491165993844870),(453,8855234388183685071007),(456,12953264278),(461,562996686424023069),(462,1697890048626040868),(470,1153027620096876704),(499,1153061708313141463),(505,14429913235),(532,23295191482364529195977744414300965562619775918214),(549,1135035763589218428),(570,468424944486121492),(571,105563384447033),(572,207),(578,26919828473276753842963664975991717892),(581,887298196832829572),(582,109412279795844),(589,11953868503918762827780),(590,11953940561512800755716),(591,11953940565911115702276),(599,1026937276696404100),(601,2670663),(603,117661167575174),(604,126457260597382),(605,126458200121478),(625,111225344855154133039448111),(629,14942340130748496445506),(630,3772944180076203926960980783202357),(631,923326993851793540),(634,8523395679932774949014),(635,986377388634980484),(636,1058434982672908420),(638,89070240825351),(643,186922681606164),(647,1153061709252796540),(655,1080992568060772464),(662,6004286520537031819954268152209416),(665,1076457628526428294),(670,12396644407632368042000),(671,12396716465226405969936),(672,12396716473473078755344),(673,77379554481080115515695264),(682,1148544913472282774),(683,192420910940190),(691,12544222866020157857812),(699,999917878962077849),(711,1148541614534877334),(715,1531276106215890964),(718,1891563526716874778),(732,12987016787980898795549),(750,1135030266232471708),(751,9408924951217289167008),(752,37782510914145869040623641),(755,201218077835310),(764,1008928926708973726),(765,9371954915622247915718),(774,5192893615759615162255549444726960),(775,8634089657919538003996),(780,140754602959067),(781,14429913247),(782,14499438098204019703812),(792,4612068855185596981268),(827,8449577152597792981016),(835,1860047126492176426),(836,9335119983066211524720),(843,89464347826477860678459400),(848,65305546110558776927524043133746167844),(852,116560380067924),(864,1053962173800874068),(870,27918139448),(875,140754603090155),(879,201218144985134),(880,109962370818149),(889,1080995317913796782),(901,77380144799411771899715744),(917,1715930838434521124),(933,927834442239705222),(947,138550612820068),(950,14351864145614343290884),(951,27038940060053916451888348754959870716608491257862),(952,1040442028197363770),(953,14647012050793696116740),(954,1148547663124029610),(955,14794586003383372529668),(956,14794766178158820032578),(957,14610172612439680614406),(958,3318039),(959,15089733908562725355524),(960,15089787958356128956422),(961,229254349103124),(962,1391681011582730300),(963,3481897),(964,1080989263283986477),(965,3547417),(968,3252489),(969,3350793),(971,3219725),(972,3350797),(973,14351918195407746891782),(974,14462598659850004201478),(975,1878024136908111907),(976,14794640053176776130566),(977,1914052933927075875),(978,319780864324141062),(979,1896038535417593891),(980,1878052727834763290),(981,7600855791170697281670),(983,3186967),(984,2318615),(985,3252503),(987,3416421),(990,3449113),(991,2695449),(992,17114579055),(993,20737491000),(994,3219739),(996,2629917),(997,3514653),(998,3547421),(1002,3350817),(1003,1932095923363209242),(1004,692768809166795424179917783500386031203328095743646048276),(1005,1053962173263904832),(1006,3481969),(1008,4300319008051476642992257610620953),(1011,23575750758599129364037638),(1013,3350823),(1014,2531625),(1015,3547433),(1017,3350827),(1018,3547437),(1020,3285297),(1022,3350833),(1024,18135953568264067204939784),(1025,8892344059559652204704),(1028,68009789020197737504948358),(1029,111230584243884722607489072),(1030,1153027619626942621),(1031,3219773),(1032,3350845),(1037,3350847),(1038,89070240825423),(1041,540417582215828345658828258443044537286660),(1042,3547457),(1043,28253683768),(1045,3219781),(1046,3252549),(1047,462801633311884275710295553594487633772548),(1049,3252551),(1051,2924873),(1052,3514697),(1053,3219821),(1054,14352044320389790793794),(1055,14499618272979467206722),(1056,14610298737421724516418),(1057,732891939054749633958316810245),(1058,3252585),(1059,15053020595190753755202),(1063,3318097),(1065,1157548812245598232),(1066,131403183644834),(1068,1044941228167471240),(1070,900808995714924616),(1071,774708206148550700),(1072,756693807639068712),(1074,139648849559684),(1077,1026909785281298532),(1081,3514721),(1082,729668911339962396),(1083,3088741),(1084,1387144423317872676),(1085,1715930838636208196),(1088,126454710026372),(1090,117658617004164),(1091,954852191243370580),(1093,810737003167514676),(1098,864780198695960640),(1099,72845713659580741343125638),(1103,729666712316706840),(1104,1134996176338190460),(1106,1008895386771816544),(1109,9335110950025413558412),(1110,328785314464317460),(1114,7600900826616946622598),(1115,995415926722896029),(1117,8707903660212067082409),(1118,58337348986165690257055764),(1123,65894279507321682803384404),(1131,8412471988114417819676),(1139,510089633756252594936701231238),(1141,193140408490553001469529890820),(1142,8855464068462991482920),(1145,139102448812116),(1151,62870636635070970534658181),(1155,139649185104004),(1167,120409476784285),(1185,65894058146393348984119443),(1202,62266800995634103197048966),(1205,4300319008051476733064250158030873),(1218,71333523232275341860118673),(1233,1393950400650569263106893410370587686361759750),(1247,837758600931737658),(1260,1026943871617933408),(1272,703187724824920070567139426324),(1274,1148547113166889158),(1276,111225344855152482161532973),(1278,111225344855152482161369129),(1280,1445708812404367385),(1282,17181958239),(1284,1585389670891225120),(1286,99136086609449551411879961),(1288,8634058124478226071580),(1290,8634058124478226317370),(1304,563000534513328169),(1306,479172076651863030898154118941608683765785),(1308,9298217482222181187788),(1310,12348350487),(1312,732891937394506636878170759173),(1343,131956832239721),(1344,1531279404817883209),(1345,7600900826616946598022),(1346,34155991763765506775162905),(1347,9445746381770133446813),(1348,8301962670360853979270),(1349,11252865191024542220294),(1350,3416373),(1351,3088693),(1352,77380144799411771899748512),(1353,3121529),(1354,3449141),(1355,77077913371533560996495553),(1356,2150158270771006118228631549427716),(1357,3416405),(1358,3481957),(1359,2924853),(1360,1391671665465532452),(1361,77380144799411771899379857),(1362,3416445),(1363,3121473),(1364,309514329666964401109491712025),(1365,3088725),(1366,584378427639960483573290868876),(1367,3514709),(1368,3121461),(1369,11363649245956555579433),(1370,4169401060404647886880),(1371,9445818439364976681120),(1372,11363757354887600840749),(1373,5172611206156332458233875595272326),(1374,11363464596172608741417),(1375,12987070831177568092189),(1376,71333560125763489279221905),(1377,544755883865138966982951075974),(1378,1711436583582269469),(1379,2793781),(1380,3547445),(1381,8634058124478226202668),(1382,96716463916146683407474713),(1383,1148556459619770492),(1384,1071983720276500646),(1385,3449209),(1386,96716463925149484145967129),(1387,12986944728738130567197),(1388,3121521),(1389,2892117),(1390,3121505),(1391,1715924790651093024),(1392,14056711751131564736544),(1393,2150158270771006118235229424582662),(1394,1004422574141300882),(1395,12147720276),(1396,4462669911486872444990746554245260),(1397,3449189),(1398,2629941),(1399,3394583746320766631961),(1400,153825244086824920865670534109678828388358),(1401,1044962121573015718),(1402,13909137799641399951392),(1403,66497856869815823421767813),(1404,3023205),(1405,7600927850414539522182),(1406,1053962173263806516),(1407,3121433),(1408,76473302901278404743397420),(1409,1148550411701772486),(1410,2924885),(1411,31435797858558812415623188),(1412,7600927850414807957638),(1413,732891937394475107832152924165),(1414,1148541614534877337),(1415,1040450275608436886),(1416,140754603090151),(1417,77077913407549709134987398),(1418,110514274500632),(1419,72846340749793457857699976),(1420,110514274631720),(1421,11400380604517389303840),(1422,1135001668459929653),(1423,9297843596031196307480),(1424,169880251301908),(1425,837764093053476917),(1426,732894658104826098746225098777),(1427,68009493651589786521206920),(1428,84628386293598462681448465),(1429,779216205366214819),(1430,140754602959063),(1431,140204712927447),(1432,210470360815795071778252128276),(1433,9298167914030587977789),(1434,9297996750854388424749),(1435,9445872508950931800237),(1436,102816485318810),(1437,1040453574143320214),(1438,103366643802285),(1439,103366643671197),(1440,7822234707512464875604),(1441,13134536690777708634148),(1442,3449173),(1443,209463139803156),(1444,206713085427753),(1445,31435797858561011640344612),(1446,13577880060690827116592),(1447,1693493113169453112),(1448,11363577188362517651481),(1449,12101532526851584983057),(1450,13134581738870691110980),(1451,169882935984188),(1452,1148548761561563323),(1453,123314344747336099095494722),(1454,111225344855152483302383633),(1455,11363487115820214427684),(1456,1040450275608436889),(1457,1531277205324406809),(1458,1040453574210543817),(1459,140202833797273),(1460,1153061708514517214),(1461,130857454854313),(1462,9335119948974236925996),(1463,206718655463452),(1464,1071984270166909129),(1465,9408924972660920344777),(1466,127558852591785),(1467,7600842268826271875206),(1468,1013430327178879174),(1469,77380587593335932066791632),(1470,1008892082800304153),(1471,130857454854279),(1472,563009334029025336),(1473,23576378033472625478598662),(1474,1026913077574344741),(1475,92369177747509),(1476,1139541009463378020),(1477,13134568226422339772457),(1478,11363757330148387823652),(1479,5755654397764904976412),(1480,309517654397435780977037541401),(1481,468407350353895444),(1482,1040457422434017446),(1483,118209849376921),(1484,106398385283837611307434014),(1485,99136086609449551411879944),(1486,250093207523047756379608817689),(1487,11363460092572981370921),(1488,3514649),(1489,3088665),(1490,13909097250749998612500),(1491,3837174986504583430164),(1492,31435797881084508140503048),(1493,119859250946199),(1494,71334187369106840803901597),(1495,151392094435635649900929718778388244780907361584835358469610586116),(1496,12349415587),(1497,139652406780057),(1498,71334740861516989435388037),(1499,1531270607113986073),(1500,66498484090646673965162644),(1501,10330559516384881221640),(1502,1947311891813782304172406491709446),(1503,32644834507258870775586852),(1504,66498041368780108373065868),(1505,84627500849882925092773908),(1506,2271892346101135253292025345753104),(1507,14429913241),(1508,12544240884268099248148),(1509,13134590744420476624932),(1510,544759510679549845812915896460),(1511,84628386334139105665007636),(1512,107598567396306945705582628),(1513,118761685827737),(1514,3837377677627759034388),(1515,118209849376915),(1516,12987016787981905764384),(1517,2693517401725944012832),(1518,1391665616875921433),(1519,31435650271097623081779229),(1520,15503655081),(1521,76472122102469014796402845),(1522,12433456811741953523718),(1523,2271830445472209030955562512285702),(1524,7969961814927749578888),(1525,71334187369105191335133341),(1526,2693517401725742686240),(1527,186922681524244),(1528,34155991619647569920262169),(1529,468405151129174036),(1530,1711436585461653564),(1531,6003873047657843363565381251047449),(1532,37783101313563759798091824),(1533,1144039653234778149),(1534,4612172457770383540244),(1535,1261038683667202055),(1536,11363757331797856657428),(1537,1531292599292960788),(1538,7121271974300132548756),(1539,1711436585125814331),(1540,1711436584052023349),(1541,563012082606768184),(1542,8301994210404001357972),(1543,1026915276597567525),(1544,864785694038827049),(1545,160950341060645181805954252808),(1546,732894659137843769623208861704),(1547,25691887528330433447272456),(1548,17047134308),(1549,1144019866857480245),(1550,1144019868937855029),(1551,7121289988698977632404),(1552,1711436584387575837),(1553,1878069770600488980),(1554,3394583748519991353364),(1555,10403078183),(1556,3088753),(1557,66497856833785376866992273),(1558,1359895),(1559,842268249215500451),(1560,692768809166806574552517048811956798988596374437953216532),(1561,207266331197500),(1562,139100301328436),(1563,4612100382582213353492),(1564,1950089428534067220),(1565,37782326446705681700921369),(1566,837765198806908986),(1567,127005942423702),(1568,139650326143129),(1569,111225344855152483302449200),(1570,17181958255),(1571,12349333657),(1572,1445688469493293092),(1573,1013431976379097286),(1574,8707854109071897624645),(1575,111225344864161332294623280),(1576,231453372358724),(1577,209463139803204),(1578,1148541612990857240),(1579,140203907727585),(1580,106115422724250),(1581,14429986969),(1582,17047232665),(1583,1531277205727518740),(1584,12349390871),(1585,8560284664479895593158),(1586,129205234262189),(1587,12349464745),(1588,1387141674136084521),(1589,6789122479188067115144),(1590,13134590746069945851940),(1591,309519165813126859624913567769),(1592,77380661380310575825158317),(1593,9445602263283522707616),(1594,59243896047190635223023749),(1595,121510733250747),(1596,9334921799940239065116),(1597,9445872482560236691616),(1598,13577880128860883583056),(1599,9298226489421435977940),(1600,1053962173263708200),(1601,846779546028318874),(1602,6936768500367971418221),(1603,980482667290292936154852999234),(1604,402930214835841725045671472385083341873188),(1605,11990861078954968186946),(1606,6936804533563640938629),(1607,871615572835525052887711981598),(1608,1153045214162182304),(1609,117659019386985),(1611,1947304459941199242945950717706246),(1612,1657386792527921231),(1613,6004321182858131810604714710810632),(1614,140754603040999),(1615,129661463554701342867070988),(1616,14315105791298161410064),(1617,84628312547162811229478932),(1618,96716463925153882192420881),(1619,4787228079226556281432398797971601),(1620,8043627195682251833490),(1621,17047724132),(1622,135),(1623,8892375604548789969060),(1624,8892375604547246391365),(1625,139101106634816),(1626,62266468895690132508770438),(1627,140754603090095),(1628,140203907358895),(1629,9408924972660920205478),(1630,8412471985915394564120),(1631,1228935),(1632,31435650230548181924626452),(1633,129205167038621),(1634,441055131074998500295708946842028263940121),(1635,927842689986314384),(1636,96716463916148333211934761),(1637,1507351),(1638,96716463916148333211803673),(1639,16979361844),(1640,1157550461512613984),(1641,500944827835635266165339582521501240598536),(1642,7646748226461208552894461410353177),(1643,940912111753383809914172637269),(1644,193520556695584),(1645,7383104138712895625479751568236588),(1646,4169256928722756640800),(1647,11585037197538547228698),(1648,3791567736222743791548801064851199639081394196),(1649,61150491679154695724429164441449652265),(1650,61150491679154695724379621547013693481),(1651,14647165196274395291652),(1652,732891937394493123879929782280),(1653,33253131950722045235819658856919021496438337339427),(1654,1531270607986597908),(1655,1414162721406181399),(1657,1657386792259280944),(1658,1157565308946219104),(1659,7140240110045289796707033200984080),(1660,12986944727639021322271),(1661,742796668294870305185462558732),(1662,1261038684137005063),(1663,732891938021731961982089986073),(1664,6003850751135798351288828107628565),(1665,435610613204176824845714217458476899311637),(1666,96717644530288698228932637),(1667,1260143204043290272890768723106387507726565380),(1668,6678451024144356253720),(1669,31435650271097073325965341),(1670,89464347826477860678582277),(1671,139098421887000),(1672,84627205701977745270145041),(1673,31435650262088223125872660),(1674,6863004036023486423098),(1675,13134568226422339739683),(1676,12953493670),(1678,3837305606289020592153),(1679,215511728996398),(1680,111230621285991657998450736),(1681,31435207508692062565507091),(1682,9335119974267567374380),(1686,11584825526705652424723),(1687,52177878119714913221970023885117218824)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2369359,get4 s2369359 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2369359 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fbc62f8c8b19c1 0x3256243855c9917 0xd3466a88291989 0x22cc3f78ae3107a) (w 0x1494294860499c3 0x157c62f8ce099e3 0x3254459878b17fe 0x21cc67888a91536)) (q (w 0x1a943994d1b9162 0x346a694c5bd1a4f 0x1e2c5948c8b03da 0x33c44548a9b1166) (w 0x11ea645c8b110e6 0x346e1e78c050626 0x322c07e8d2b8382 0x1a7c34a89511326))) (q (q (w 0x17f42d9876b0e66 0x2a9469486f50e5e 0x34c61e6872d1152 0x31bc39985ad1861) (w 0x34a44ee89e70d3e 0xf3439688a9154a 0x34a463787d89a67 0x1f7464c8a9b17de)) (q (w 0x2a9439985ad115e 0x1f661e6872d1152 0x16b43ec8c3119ad 0x22bc3ee87331932) (w 0x1cb44548aa51a52 0x15823eccd33079a 0x22a454d87d90e62 0x1f6620983cd0e5a)))) (q (q (q (w 0x279a618ccd113cd 0x18d466b4c6f8c6a 0x1edc399855b18de 0xf3439688a9154a) (w 0x326434f8c309933 0x104c3928d310fb2 0x22923ecc3ff0822 0x32664a781230262)) (q (w 0x20be0308bef105d 0x24e2618c7251861 0x30c2668c43f087a 0x1f6460587370b66) (w 0xf3439688a9154a 0x22f61e688bc8fb3 0x2064078845907e1 0x341c15280bd02c2))) (q (q (w 0x1bfc3838ce30d0a 0x18d445e81ed0c06 0x27dc4788c6d04ae 0x229c0d789e11452) (w 0x2ca445787dd0fde 0x1edc68b88b30f16 0x1a161e6872d1152 0x180c571834d0e0d)) (q (w 0x16ac34288bd03da 0x1f7459487330b6e 0x22a4457878b154a 0x23c41e6872d1166) (w 0x1a7c4f08a2913ee 0x11ec30d8b088d0b 0x29243ad8a52917b 0x1d3a342c9e10d0a))))) (q (q (q (q (w 0x1aa2618c5e30d1a 0x3f468d46858d0a 0x3f40e0898d1296 0x1044209894b0d0a) (w 0x1cd2342c9e107fe 0x1cb44548aa51682 0x25ac3ec8685079a 0x1d5c53846858272)) (q (w 0x13223ecca6d14c2 0x1e94424806b0a82 0x158c22b879b0006 0xf346888bff07d2) (w 0x25ae39287d88007 0x2d064a784491321 0x335e4aa8449132d 0x25aa671c44912b1))) (q (q (w 0x1d5c5214d078d32 0x11c2698ca2f1476 0x34de1ad8d3583f6 0x34e647c89ff15c5) (w 0x34ee4828a0b15c5 0x34f64868a1315c5 0x34dc69c8d3b0eae 0x16b46838ccd1a62)) (q (w 0x1cd439b85b30a1a 0x20941e684071992 0x341e4548aa51166 0x31be2ad872518dd) (w 0x34c64f2875713dd 0x2a943998d3f8b66 0x27ac1e6872d1152 0x18140f685569a83)))) (q (q (q (w 0x212c433853f0c16 0x317c5948bc9107e 0x22a454d88b30f16 0xf3439688b110e6) (w 0x116411a83f090cf 0x18743fd8819048e 0x11660d7879d017a 0x225437282e30d1d)) (q (w 0xb8e0c581870fb6 0x20fc035884b0a7d 0x182c0e985e502c6 0x229c22c81ed0c0e) (w 0x21cc459878b0fde 0x40c1e6872d1162 0x157222cc8670222 0x182c06b82b30c66))) (q (q (w 0xc8422c806503fa 0x29c0be82e3018e 0x7040dd809b0142 0x17f43b4886701fa) (w 0x22a454d88b30fde 0xf3439688b110e6 0x23844eb89dd13d6 0x34c434888e313be)) (q (w 0x1c944f386990d56 0x260449f8d410e62 0x1cbc1ff84110826 0x34fc39b42e393d6) (w 0x2a9468389eb05c6 0xb8e1e6872d1152 0x299422cc75914d1 0x1d8c3ad8a7a9793)))))) (q (q (q (q (q (w 0x1ccc5e4c5b31792 0xf3439688a9154a 0x34c61e684749a0f 0x3f44aa8d2b132d) (w 0x2564695899a9a7f 0x10441ff8d3f0eb2 0x223a69fc0fd0826 0x1ac63588d4189d6)) (q (w 0x350e05e87fb06c9 0x341c3988d3f1a61 0x11663b184589a0f 0xb8c6838bc90e6d) (w 0xf3439688a9154a 0x2f263ab8a5285c7 0x1a643544d079492 0x1cb44548aa50e6a))) (q (q (w 0x341a698c9e1080e 0x143469888470b56 0x34dc39a87370f02 0x27842038cc9199a) (w 0x209451489f711e2 0x1cb44548aa51166 0x1d645294d07879a 0xb8c5278d071a63)) (q (w 0x267a171c1390d0a 0x267a342c407081a 0x2b243428b510462 0x341e1e6872d1166) (w 0x34fe4d7875b1371 0x351e3998d458b66 0x1cb44548aa50d2a 0x35262068d07079a)))) (q (q (q (w 0x1cb44548aa51a8d 0x351e2068d07079a 0x20a40f68a350939 0x22cc3c5883d19c2) (w 0x28d645888731072 0x2bf42f186ef0e9d 0x26cc51a85950b3a 0x22a454d8ad30aba)) (q (w 0x4444d389a111b2 0x327c1e6872d1916 0x6ec04580a702fa 0x322c3b280fd0382) (w 0xf3439688b10bfa 0x5040b1459d8dea 0x1cc42ce8d3e946b 0x24ec6a48d470d3e))) (q (q (w 0x1044206841312fa 0x2a94694872f07fe 0x341c1e6872d1152 0x2d446a287368b3b) (w 0x22cc5648d070b3a 0xf3439688a9154a 0x1fec1b283408b3b 0x327e3ce80bd0c3a)) (q (w 0x1a144da87591371 0x26e2670c59d081a 0x26d42d989af0eae 0x16746708b510e6e) (w 0x22cc4548ac9154a 0x18722cec3cd0e5a 0xe543ce8ce1848a 0xd2c4128ac9199a))))) (q (q (q (q (w 0x22cc080810f06b6 0x7fc3968b930302 0x1a545c04d3f879a 0x351e20683cd1a8b) (w 0x29246a38bc9149d 0x28a44fb88f11a7e 0x34c45274bc9881a 0xf345e489e11a8a)) (q (w 0x43c6704bc9881a 0x30041ca879d0202 0x2b246648ccd1a6e 0x1cb2698c40d104a) (w 0x27846988d3f9166 0xfac19582dc9a63 0x1fc4420859907de 0x914286800f0ee6))) (q (q (w 0x302439a8101021e 0x2a945cf8c01072a 0x22cc45481af1592 0x1cb42ccc40d114e) (w 0x27dc51489ab1792 0xf34171859d11e2 0x1c9449642e38272 0x1cd43f8c69f0b3b)) (q (w 0x246c20388a9154a 0x24c43ab89349793 0x1cdc2d9892b1792 0x246c20388a9154a) (w 0x35162f685709793 0x24d434a87571261 0x16b43bf892b108e 0x45c12285b30a1a)))) (q (q (q (w 0x21e46048735020e 0x2b2455289171802 0x1cb445988a91792 0x247448d83c9080e) (w 0x24aa5e4c9231192 0x1ccc429c5b310a6 0x351e3f888a9154a 0x24c46a4c7591269)) (q (w 0x95c31d4d479a8e 0x35363db8d4b8932 0x353e1d7829b125d 0x104c4888d2b1a12) (w 0x1cb41dc8411122a 0x24b2684c3ff1a8e 0x354612082810c6e 0x53c07e889f0752))) (q (q (w 0x353c49583b11806 0xee449a89290eb6 0x22fc5758b450e5a 0x33ec4964d4f8e6a) (w 0x135c075866d0116 0x14e44908b1500ee 0x1d6c44f80c71256 0x53c0a8829d091e)) (q (w 0x157449a89290536 0x232c49783b1075e 0x35244988355124a 0x16fc1aa8bf90a6a) (w 0x10fc21e8911122a 0x1fd45a28d4f08e6 0xee439a88c5117e 0x1fc46a489310e5a))))))) (q (q (q (q (q (q (w 0x351c6a489311a12 0x214c604408b9792 0x2e1c39688a9154a 0x249c5e4808b122e) (w 0x158a045c13905c6 0x1b743c042e38922 0x212c42881eb107e 0xb8c5d7853d174e)) (q (w 0x1c1c54d878b1a22 0x210c45787dd0e02 0x345c45987ef06ba 0xf3439688a90f6e) (w 0x1dfc5aa884688e7 0x345c23981030ab6 0x1edc45987ef1086 0x1f741ae87011152))) (q (q (w 0x11ce1e6872d115e 0x11cc36ec7251399 0x17f44e189bd11ba 0x34a42d689191376) (w 0x1cb44548aa50e66 0x1bd43b58919079a 0xccc57144738e5e 0x214e14d864a90a3)) (q (w 0x29c4df818f1429 0x34540e081bb0142 0x2840e04b55938a 0x27525d7cd15137e) (w 0x2f262d989cb0eae 0x11cc4e88aa50e66 0x24641e6872d1152 0x11ce0458139138e)))) (q (q (q (w 0x178c4ea86e50e9d 0x211c2ca8a150f52 0x26f446e89c50efe 0x7fc5044cfb9386) (w 0x27543ab89cb0e9e 0x2ebc0c38c3d0dce 0x22a467d822f16aa 0xf3439688b110e6)) (q (w 0x271c08881031376 0x29c0dd817d0136 0x27443c180fd0382 0x273434f86990d56) (w 0x1cc449e897f0e4a 0x22a409c841f083a 0x24644e383cd0e5a 0x2826239808b1376))) (q (q (w 0x1a7c4e88bc90e6d 0xf3439688a9154a 0x271c09c8a090dba 0x2826239808b1232) (w 0x25fc0f984491279 0xffc1ae86a708e2 0x34245e489d09a13 0x11cc50483ff0e6e)) (q (w 0x22cc41281391376 0xf3439688a9154a 0x11ce0458919138e 0x28264e5875b13a9) (w 0x22a455287330b66 0x27525e4c3cd0e5a 0x1a7c36e4d098eb2 0x351c68489d09a8f))))) (q (q (q (q (w 0x271c09c84731792 0x2d42239c08b1232 0x1cb44598ac90832 0x13b45044bc9879a) (w 0x26ec1e68d0913a2 0x11cc4ce89191792 0x22e09c808b138e 0x34ca16ac5ed05a9)) (q (w 0x31bc2d984130e4a 0x2a9439a84070e66 0xf3439688a90f6e 0x1f6c0538ae888e7) (w 0x15e2504c5eb0be2 0x22b4264813d0962 0x15342c889db00d6 0x282431286230a6a))) (q (q (w 0xf3439688b11072 0x31c41b584288b23 0x1c944f3436b8c4a 0x1ac26584911413) (w 0xdac29a854d13b6 0x1cb445888390b22 0xdae47189df079a 0x31bc23989eb13de)) (q (w 0x16cc4c0893f13ca 0xffc20384110826 0x4e404587350e66 0x1cb44548aa50f6e) (w 0x1a7c5044473879a 0x8c61c782310b23 0x1a64637c72514c1 0x16b42d98a2f1a72)))) (q (q (q (w 0x6bc0014d098b7a 0x6ec0be83ee8007 0xc07e872512a2 0x6bc27386830d32) (w 0x16f42d985bf0e62 0x153417c8a2c9a67 0x2a6c2b18491142e 0x34e637483e685f3)) (q (w 0xf3439682f91151 0x3526392816a85f3 0x1e2c16c8a3b05f2 0x1cb44548a9b1166) (w 0x119c1f642f9879a 0x33f43f982b105ba 0x211c02780530012 0x1bb421443ed95c6))) (q (q (w 0x23a46a7c7490e8e 0x6ec0be83ed13e6 0x23344a08ae287db 0xfb669d83ed11d3) (w 0x23bc51d8d4f128d 0xbe407e83ed0a46 0x20e43c587ef1a66 0x16b42df82311162)) (q (w 0x33246668d090b7a 0x1cc445988251a6e 0x229c0d788a91536 0xfba17cc3cd0e5a) (w 0xe0018103030a 0x1e8434186990f8e 0x262446a818307db 0x16cc2df8731035e)))))) (q (q (q (q (q (w 0x23a2291c5bd0b5a 0x11244a388cd07da 0x3324666852305f2 0x209445381af1a6e) (w 0x22a454d88b30f16 0xf3439688b11072 0x16cc2df87310462 0x353a17cc5bd0b5a)) (q (w 0x24fc4f289810892 0xbe44ef88e313d6 0x16fc23982310116 0x34f217cc1390b66) (w 0x332469b85bd0b5a 0x1cb44598825199a 0x20946648d33079a 0x22c441c82310e62))) (q (q (w 0x22cc3c588a91536 0xf3439688a71486 0x3324666852319c6 0x1e2c41288a71a6e) (w 0x20e44548a9b1166 0x8c41e6872d1162 0xbe44f785bf0e62 0x207217cc13908e6)) (q (w 0x1f9a1f6c1230262 0x33346a4452380a6 0x22cc4128d371992 0x20ba3e3c3cd0e5a) (w 0x20be1e681651786 0x40c08882430ee5 0x1e041038345105e 0x211c3ea87991082)))) (q (q (q (w 0x7160e283ea8487 0xfa21f5c82f0392 0x1dcc16983ef039a 0x21041f581030222) (w 0x93c697877e85a7 0xd4c1a082b305ea 0x211c169824300ca 0x1f1c4ee89d711c2)) (q (w 0x16f417c86ad0d3a 0x1cc42df85b30b5a 0x1fbc3fa88a7035e 0x22a454d88b30f16) (w 0x4e423983cd0e5a 0xa2c16b823685f3 0x40c0888773048e 0xb5e54d8c950f06))) (q (q (w 0x27bc433836b13c9 0x1cb44548a9b192a 0xdae4f589dd079a 0x8d411b8c271129) (w 0x1dcc050822f048e 0x3f408181c10376 0x229c1b2884306d6 0x260447088b30fde)) (q (w 0x277442387fd1082 0x1cb44548a9b192a 0x34c1594235879a 0x1942af81650c66) (w 0xd040698a3486d7 0xdac08181110ee6 0xb5c11a80ad00ca 0x1fbc45388410f66))))) (q (q (q (q (w 0x2a6c64a88b30f16 0x27741e6872d1152 0x1b943a2423591c2 0x1ea42f189ef05af) (w 0x6ec053817d0fb6 0x16542b080fd0382 0x279c34c86ab046a 0x27ac49f89810e4a)) (q (w 0xffc20384110826 0x11cc11882f90e6e 0x2a9454d81390116 0x8c61e6872d1152) (w 0x254211ac34d09c5 0x1c944c942f98e4a 0x22b40e38bc286d7 0xffc1d643e9879a))) (q (q (w 0x22a4552873507d7 0x1272239c3cd0e5a 0x1f44414820707d2 0x2fbc41f883d105e) (w 0x138e3928a3287d3 0x18410381c702c1 0x1f441e6882f07d2 0xfa62b18bef107e)) (q (w 0x1ab43e3ccd10759 0x104c56247d588e6 0x2cc1038cfc9087 0xcc419482ac840f) (w 0x2a9442187d490cf 0x1f561e6872d1152 0xbd41278d2d0ee5 0x1941a082b302c2)))) (q (q (q (w 0x210441783e901a6 0x2ffc3f788a7035e 0x2a6c5f788b30f16 0x93e1e6872d1152) (w 0x1a74127880d128d 0x16cc2d685bd0f8e 0x210c239845d0e62 0xf3439688a9154a)) (q (w 0x22a454d85610faa 0x90a17ac3cd0e5a 0x1f441e6820705a6 0xd4c4114207907e) (w 0x210410380ab00ca 0x20344a040ab879a 0x81c27180aa840f 0x16b42de87c70d3a))) (q (q (w 0x229c0d787310b66 0x22cc3c587ef0fea 0x2a94421845d1536 0x40c1e6872d1152) (w 0x10443e342078222 0x1f5417a82070e6e 0x2a9411884731086 0x4e4045872d1152)) (q (w 0x34e45264207879a 0x8c65248a53148e 0x27dc34c8ae30b56 0x90e4788a290a1a) (w 0xb4e0988123110d 0x1cd439b82430d51 0x34dc66488a9154a 0x1cb44598825199a)))))))) (q (q (q (q (q (q (q (w 0xf344f08407149e 0x22c09c89e10fc2 0x10f41d64243840e 0x11cc353898d05eb) (w 0x1a7455b898c86a7 0x1cdc2dd894a87d3 0x2a941d683ff087e 0x8c41e6872d1152)) (q (w 0x81c1218353149e 0x1672103c08b0272 0x246c1e484071816 0x90e34c859c8463) (w 0x71622b81c508d9 0x24a41f381511625 0xa2449288cb076e 0x11c406682b1126a))) (q (q (w 0x232457180c906b6 0x247449583c91992 0x90c1e481c51246 0x229c0d782311262) (w 0x1cd445987ef104a 0x1cdc2de85ad0b66 0xf2439688a9154a 0x8c6493891b080e)) (q (w 0x90e1a1837903cd 0xd4e0e381d30c0d 0x3f42478d510095 0x3740708bfd0aba) (w 0x53c44f80c70b7e 0xec414d829d1222 0x186c1d7843f0906 0xee44978929075a)))) (q (q (q (w 0x2d145758ad30e5a 0x24944658735117e 0x1a9c17a891488e7 0x225c2ef42f588e6) (w 0x1cb41dc89351252 0x2442239c9251196 0x22a45528843101a 0xfac17a893108e6)) (q (w 0x22c1038231124e 0x1a6400142078272 0x1e7457187c50d06 0x16f469b8cc9199a) (w 0x269c4cf85b30b5a 0x1cdc39a88d91342 0x2a9441c8b511086 0x20943c58ac91536))) (q (q (w 0x22cc45488b1035e 0xf34683872d114e 0x34c44d540038d0a 0xc47889f71452) (w 0x9841564003879a 0x1db411f87df0512 0xc4c0c3888b045e 0x12041a18b09060a)) (q (w 0x4440e081bb0142 0x1a7c64580fd0206 0x1fbc2d987330d2a 0x268446c897d1166) (w 0x2a9469489a911b6 0x90c54342319152 0x8c44d782439372 0x25f41ff88af0fba))))) (q (q (q (q (w 0x24ec4d488db0822 0x22a45528843081a 0x26d2118c3cd0e5a 0x10344be8231156e) (w 0x81c00183ff0822 0x90a118c1390116 0x1f74353897d0886 0x26a446d8735115e)) (q (w 0x16cc4d788431276 0x2d444548aa50e6e 0xf3439688b31592 0x40c08880aa8487) (w 0x6bc356869d049e 0x1e2c3f787f5114e 0x1cd44218a9b1166 0x1cdc2de85ad0b66))) (q (q (w 0xf3439688a9154a 0x25f422188028157 0x26bc12189b50156 0x26844d3893b0b66) (w 0x210c1188b510e6e 0x22cc4548ac9154a 0xc22e83cd0e5a 0x2ae09c808b040e)) (q (w 0x2a94118c6950e69 0x1cb420688a90b32 0x28a44fb88f1079a 0xfa4221894a8487) (w 0x300439a898d0216 0x16645648aa5173e 0x293c39688b31152 0x28a44d5840d0486)))) (q (q (q (w 0xc05588f113ee 0x81c09c808b079a 0x1a5469c89308007 0x210449a8929125e) (w 0x16b42de87731256 0x41c08b82450b66 0x30041ca8c090e6a 0x22cc4548ac9154a)) (q (w 0x245c5c3840d0e5a 0x249c48e88c91246 0x22c09c82070006 0x27542f689c88007) (w 0x16cc4e586251396 0x2a9404581390e66 0xd7438385351152 0x1cb445787dd1376))) (q (q (w 0xc48c83cd138e 0x2ae00181391a8e 0x1c5a103c22f19f5 0x61c61e81b70dce) (w 0x5f41038b55175e 0x7040dd80a70136 0x1e0c07e81030222 0x1a4439289cd0d32)) (q (w 0x182c39985350a0a 0x271446f81ff0b66 0x22c443988a9154a 0xffc48c83cd0e5a) (w 0x10744bf841f127a 0xa641db42079376 0x17b42f8842902a6 0x1d2400e89c511be)))))) (q (q (q (q (q (w 0x90c36b8b548487 0x90e001893d0116 0x272c001897f13aa 0xffc4e3808b040e) (w 0x4e44dd841d083e 0x2ae00180ab13a2 0x2702103c09b0381 0x2aa127c9cd172a)) (q (w 0x1b72055c08b07d6 0x275412189d11816 0x1cdc2d989cb0b7e 0x1cb44548aa50156) (w 0x4e44e38919079a 0x33142b142438006 0x25fc35686dc84c3 0x2a9405587350486))) (q (q (w 0x24641e6872d1152 0x982121c0030272 0xcbc158806b02b6 0x20f40f5882915c6) (w 0x1a74356818108d6 0x90c224897f06a2 0x16fc2d685bd127a 0x237409c87370e6a)) (q (w 0x2a6c3f789c3137a 0x26ec69b88a9154a 0x271c39688b3104a 0xc48c83cd0156) (w 0x9861bc8ac08487 0xeb421f8ac51279 0x22c09c80ab0486 0x271c39688a9154a)))) (q (q (q (w 0x2ae0018919079a 0x13b44e581e713a9 0xd0c1bd837913a2 0x237c210897f0286) (w 0x1cb445787dd138a 0x24645e489bb079a 0x90e1e68b5083cf 0x267412183ff03cd)) (q (w 0x1cb44598ac90156 0xc4e38919079a 0x2822001c1390116 0x140429f408b880e) (w 0x7fc2d9860b0aba 0x79e3ab83e68157 0x1e6c42480ab13b2 0x34dc6648ccd0dd2))) (q (q (w 0x23f45358a7114ae 0x1c944f38a3314da 0x230c4128b4510e6 0x198c04588c5117e) (w 0xbd61e6865d0cce 0x1c421f4c72514d9 0x29ac4ec854d0dd2 0x22021f5c653143e)) (q (w 0x29c2214c9530246 0xfa44b5872507d6 0x1cdc39a85b30d22 0x199c331808b05ea) (w 0x2dcc531408b8cba 0x1d5c17aca55143a 0x2ac67e8be487d7 0x11ce69b8ccd03fe))))) (q (q (q (q (w 0xa276cb7313c5 0x295a045c1390116 0x29ac4ec8a711a72 0x287425a8a548b33) (w 0x154c19b83868dbb 0x1ba432587110e26 0x24d458a8b02870f 0x248449789310dcf)) (q (w 0x199c329808b0f8b 0x1cca3e3c0030cc6 0x1d6453847d598a6 0x197433183e90e4a) (w 0xfa600187c7075a 0x294c58184b5148d 0x1f1e5278a4d1432 0x198c333865307d2))) (q (q (w 0x332423943e98006 0x2d14462878b104a 0x230c4398cf1117e 0x27ba239c5b30e6e) (w 0x276c4f489eb09da 0x2d8c5b7843f08e6 0x1cdc45f8b4515a6 0x11ce1e683ff0b66)) (q (w 0x1232276c7d90b31 0x1c2c2f5801f002e 0x1adc29783e71436 0xe1c58188530d86) (w 0xb5452c43878dd2 0xbd41c3852f8672 0x128c00f43878ca6 0x134c371803f0916)))) (q (q (q (w 0xa6c32484db16f2 0x15342c08b95096a 0x243c5228a2714be 0x2d1c421459994ee) (w 0x166235bc10d0b7e 0x25144a9854d1576 0x25544a888cf1292 0x22c21f86b7129e)) (q (w 0x199c32e865308e6 0xfa409c80030cc6 0x199c37389208117 0x198c4988653125e) (w 0x194c04587c487d3 0x1f1c00186630cce 0xc33186670ca6 0x11ce25a8d448117))) (q (q (w 0x299452d86c38b02 0x103461b8a7b0b66 0x26d45118a730226 0x15341f38a1a8dcf) (w 0x1b1429786e90e22 0x194c1f582f5070e 0xf9e2cc8a68870f 0xe1e2768653070e)) (q (w 0x26cc4dc8b731359 0xce21f5c5e1134a 0xfac1c3452f952e 0xf3432986670dce) (w 0x2aea1c3c65d0cc6 0xb542988a5911ee 0x14bc3ac854d0e16 0x194c1f3865305ea))))))) (q (q (q (q (q (q (w 0x1b9c1f584ed070e 0x199c32e8653079a 0x22c3e383e90cc6 0x198c33386530272) (w 0x1dc4581408b8006 0x27044e789d113aa 0x194c33386630116 0x2b8439b40038006)) (q (w 0xe1e2d98aa88117 0x2c3a1f3c35d1599 0x4c421443e9829e 0xa0442f43eb92a6) (w 0x24ec221897c8853 0x2644221894e89db 0x14c607e8c028a5f 0x1cda2f0c43d08fd))) (q (q (w 0x2e2a373c5ad18a6 0x8b4121470b8d5a 0x1b94653422d881a 0x22fc5a28a808487) (w 0x1f162d987370ee3 0x95439a8ab10729 0x230439a47c78d3e 0x1f7e38586ad153a)) (q (w 0x1f861bd84430901 0x1c02401c7dd0e0d 0x2b8439d480d95b2 0x20be29a87149047) (w 0x2e2a44bc3d30765 0xa745bb469b8d36 0x23061eb83af0762 0x426030810902c9)))) (q (q (q (w 0x188c31485f11011 0x172c2a386289013 0x13762a684dc9197 0x2c1a467cb9d14dd) (w 0x1e5c3ce48df84aa 0x6840d281cd0126 0x23a6590839891c7 0xdba46fc3c111bd)) (q (w 0x8f4176436f8706 0xaf40d888a091ef 0xac01688e8924b 0xe6401c8bb68057) (w 0x5943dd8a8d1536 0x23da015c10f0056 0xef460b40398676 0x101c4ce48e983fe))) (q (q (w 0x7bc23648f78832 0x25ae1e88bb0928b 0x157246fc11311bd 0x2b524d4c635160a) (w 0x1a8c38049df83fe 0x28d6576839693e7 0x2a1e0fc811508e2 0x2a5e29c86650e09)) (q (w 0xb0a554c53b15e1 0x1322558c05f0686 0x2be431a4ab780be 0x2b363498c869577) (w 0x2b564ce82551399 0x182256dcadb0ab9 0x12445db4ae18a72 0x2bc6584847c95db))))) (q (q (q (q (w 0x11aa57cc29b076d 0x123c31a4b05883a 0xa16142872c960f 0x2c4e3998add0c09) (w 0x2afa3c1c78310dd 0x2b241ca4abf83ea 0x1e2c6308162962b 0x2b7e56f87369643)) (q (w 0xab24d1c9a30e69 0xd745aac65904aa 0xcbc0f58b8296ef 0xac469b847108d6) (w 0x2ebe24888de973f 0x2bc25e4c2411961 0x7641d84af18416 0x20943f78b9e97cb))) (q (q (w 0x18740808396973f 0x8042384c178f3a 0x16ac4204c2786b6 0x30f639b87350a1a) (w 0x130a629c5ab0e6d 0x15a241bc635106e 0x44430e4c618252 0x1a7c3804c878206)) (q (w 0x2a6264ac9cd1917 0x181a653c699048e 0x338e0ff8cb18b66 0x33ee3bc88690aad) (w 0x1cd2683c1ff08e1 0xddc3894d098d3a 0x34be37489ce9a5b 0x2c0a0c5c18b0b49)))) (q (q (q (w 0x2f942994d318cd6 0x2a2699c47f08fa 0x2a60dd81b90a3a 0x93a28ec20b018d) (w 0x257a127c6610caa 0x93e331824f052e 0x270414b866712bd 0x1ba43298b710c96)) (q (w 0x27244ea824f13a2 0x1b8c3254d39939e 0x34f63718b709a77 0x79a28ec2190a39) (w 0x9641b14d458dd2 0x354612587729a9f 0x2c426a7c2551a9d 0x12cc2624d538ea2))) (q (q (w 0xa5c1ec83ae898b 0x35c0ea877a9aab 0x355e193860b0c0e 0x18ec31b85090935) (w 0x356e32a83629ab3 0x18da6aec6f10e8d 0x20a424d4d5f90ee 0x169c3a04d618eda)) (q (w 0x1cda6b2c6911ac7 0x42c61b45af8b5e 0x359e2dd8423078a 0x35a60a5857f0ae9) (w 0xf841bf836d1969 0x32d62108c0a87c3 0x9643968a8f1719 0x2e3634c8734951f)))))) (q (q (q (q (q (w 0x35ae12a81010731 0x35ac1cc80371ac1 0x35be3ac847c9adb 0x15e2135c6bb04d5) (w 0x13dc442848d00b2 0x19d425a864e9ae3 0x1eae0eb87aa8c9f 0x35ce1ae83bb08d5)) (q (w 0x2b6c3024d758832 0x25264a48a1095b7 0x1932508ca8d0729 0x35de13c8267091a) (w 0x27b26bcc3bd08d9 0x2b7a6bdc423082e 0x42c4934d7d8b76 0x3841644d7f822a))) (q (q (w 0x197c5d742c9858a 0x36062d98736975f 0x18e087806302c9 0x360e094858b0ad1) (w 0x1a1a6c2c1dd02a5 0xb326c3caa90dee 0x7d456f4d898102 0x363622483a89b17)) (q (w 0x11ea3c1c7830c0d 0x26326c7c42f0a3a 0x25426c8c9e106b2 0x6ca6c9c86b0246) (w 0x2ff26cac10d0b7e 0x1d3a5fec10d0b7e 0x16d43c14d9790aa 0x5341d8478383f2)))) (q (q (q (w 0x31c0ee83f69b33 0xebc14a8d8f06fe 0x36121bfc42f0762 0x10444be4d8581f2) (w 0x10244cc4d8f881a 0x2612204cd8f136e 0x9c41664d8f86ea 0x1cea6cdc37500ea)) (q (w 0x1cda56ec60b15ba 0x7e456e4d9d954a 0x110c4c74add8b76 0x21ec39c4d9f929a) (w 0x25440988d9290f7 0x245c20c891a9b43 0x2e3461e4da39266 0x10dc0c681be9b4b))) (q (q (w 0x36a60a785789b4f 0x1d026d5c3ff15bd 0x31a6d6c4470bb2 0x21c42c4daf8c36) (w 0x17425b40878182 0x21c01e82c4896f 0x21e42c829506da 0x25721b6cb6312ad)) (q (w 0x19bc3264859878a 0x1a8c1a487009b63 0x36ce33a8af28693 0xa5c6d84db5852e) (w 0x15bc2b684d49b6f 0x14840d5819889ab 0xc0c18683f701d6 0x4c024803d0612))))) (q (q (q (q (w 0x1afc3a04309812e 0xf1c1f34db9889e 0x16cc20c8c3a87cf 0x361e37d8d869b77) (w 0x2914010801f10c9 0x125412d863a9b7b 0xfee17283fa84b7 0x1efe26487bf02c5)) (q (w 0xe52249c4930efd 0x85c60e47ed8fda 0xd741564c1d8442 0x370611e829e9b7f) (w 0x370e20c8cab14f9 0x291652280171b79 0x11c422a82010ef5 0x6344324dbd88d6))) (q (q (w 0x10dc0e081bb0142 0x12e602e84b89b8b 0x285225dc05d0975 0x262c56549c5938a) (w 0x28565c48b6c9317 0xb4a344c6bf0d11 0x334427642d3826a 0x2b2e3388d3c89db)) (q (w 0x2c0242cc3cd10b1 0x1543d24b018d12 0x986221826080ab 0x34423d2c41f13e1) (w 0xf1c69b49f1878e 0x2e262098c2096db 0x35da043c3d5010d 0xf046b54cd18cde)))) (q (q (q (w 0x34de2c28b609a23 0x337206cc2a101b1 0x10dc4924cdd8792 0x34f62438d60924b) (w 0xdfa56ec41f15b9 0x13f4242437f87aa 0x33563328cd4890b 0x2aa2404cc911011)) (q (w 0x110c5784aa98a4a 0x324632c8ce495e3 0x2a1a672c43d1a35 0x33646ab4a87882e) (w 0x355e2928d869a37 0x268a5cfc3c7173d 0x3041c649a386c2 0x13cc36c43898712))) (q (q (w 0x6442d2438d8daa 0x1aec371868e8dab 0x1aec225468f85ca 0x10dc1fb46d98d96) (w 0x30be1318c2e9ac3 0x35ae134827b1141 0x1dca6bbc7931069 0x1cb26c3c253048a)) (q (w 0x10645084dc78792 0x37262d58ae29423 0xe526e5c54b0611 0x221a6e6c255078e) (w 0x261417088c71b96 0x22d415e83f50322 0x271c21b8cad07ee 0x252c57181c308ae))))))))) (q (q (q (q (q (q (q (q (w 0x1a4435585bb0b56 0x22fc5c687350e6e 0x293c4c68dcd152a 0xd0c1a5835d06a2) (w 0x284440f8d0716da 0x27dc5158a2911e2 0x28ae12a8419078e 0x372e35585b70e75)) (q (w 0x1ed63d087b50281 0x373610c80950381 0xfda6e7c68b07e9 0xb7c18b4dd18322) (w 0x22fc5a28c029ba7 0x1b9453b4dd58e66 0x2a9439946e38dc6 0x7f403281629baf))) (q (q (w 0x376e050831e9bb3 0x157a6eec6b90e81 0x6440de4ddf8b66 0x8b62d9822c9bc3) (w 0x198c6f1caeb0c6d 0x379e3f2828e9bcb 0x345c1a684950c3a 0x1edc59282af0c7a)) (q (w 0x1cb445988a90fde 0x18d224ac66300d6 0x1582592c8a90f6e 0x44c2b04de98206) (w 0x28e62798a389bd7 0x25c44bc85b518f1 0x18f634f863c98f3 0x37b6536865f1445)))) (q (q (q (w 0x37b432c8665143d 0x1b4435f80209bdb 0x25c41ae8a649bdf 0xb8421b83f49be3) (w 0x26d41ae895c9be7 0x37de2e686209beb 0x8ee4bb823b1369 0x37e64d9825514d5)) (q (w 0x267a149c293185d 0x3282617c3c90786 0x1edc3664ca1907a 0x37f620c87c69bf7) (w 0x16cc3998c391189 0x50c4d74c398226 0x25b432e8a4a9bff 0x378e6f188be9c03))) (q (q (w 0x1cd2701c5a70e66 0x1a7c6f28e05917e 0x38262488bd49c0f 0x382e0db86cb0635) (w 0x26d44988dbb14c9 0x44c4964e0d949e 0x31242384e0f9496 0x38460a58a589893)) (q (w 0x2572709c1d102bd 0x25da70ac9b10cba 0x16cc4114e178622 0x355c37f4823883a) (w 0x17240104d578e02 0xd5c5714e198bb2 0x387655287349c37 0x376a70fc7590e99))))) (q (q (q (q (w 0x8043c04ddb84e2 0x1bc3c8877a9c43 0x174c21d87408ef7 0x38960a283b29c47) (w 0x361a713c41d0fbd 0x1f52714cc3d0202 0x1cd23eac4910d3e 0x1a9c39a4e2b883a)) (q (w 0xb7616e83ee9c5b 0x38be09880a1037d 0x972718c6a50e75 0x11c212ec00f0fc6) (w 0x305a3f1c20106c2 0x7fc5f84e338496 0x17542e3844a9c6b 0x50271bca5112ae))) (q (q (w 0x140c3044e398f66 0x1b1453c45038c0e 0x2c5250aca151332 0x28d41f34b1584aa) (w 0x38ee1e0810b082e 0x293a3f6c7ed0565 0xeac27a4e3d975e 0x153426943ab972a)) (q (w 0x12c426344d38ce2 0x6143d881409c7f 0x19645c5418581e2 0x38f451147b18d46) (w 0x2ebc5104b8b94da 0x2ebc52b4e3d94d6 0xe62720ca1b148e 0x95432c869f1542)))) (q (q (q (w 0x175434787da9c87 0x108449f89810b8e 0x34c6a14e458846 0x34e0b08165038e) (w 0x37640b181ed193d 0x2c6e58d8b50838f 0x15a2563cac715d9 0xb1c01f8c9f8076)) (q (w 0xef45e7403f84e2 0x92c12f4d438226 0x2b1c5a8425f971a 0x391e2478568958f) (w 0x24fa60dcc1b14f9 0x39266bd89570832 0x9fc725c4ad0c7d 0x4cc25585689c9b))) (q (q (w 0x393e3678e4c8957 0x2c744f684211301 0x5e402281c09ca3 0x18da729c0a7062e) (w 0x66a72ac2550d3e 0x66e0dc81c10b42 0x395e4cd842114f9 0x1f52725c6cf1c95)) (q (w 0x10644f447d58b66 0x11e45444e5994ea 0x31e23c80c69513 0x2a0a45ac4791169) (w 0x11e41b84a8388f2 0x2b0e23c8ac286e3 0x331a0dbc479036d 0x11e43a54cc788f2)))))) (q (q (q (q (q (w 0x259623c89648e97 0x239a010c4790041 0x11e458448e788f2 0x250e23c89429613) (w 0x5a00fc479003d 0x11e445e401788f2 0xdbe23c836e917b 0x1472460c4791181)) (q (w 0x11e4578451d88f2 0x36be23c8dae95e3 0xf821bfc47906fd 0x11e43d543e188f2) (w 0x37be23c8dee8f57 0x382a57dc47915f5 0x11e470c4e0b88f2 0x207c5528c3c88f3))) (q (q (w 0xd745c88d070d2a 0xd7412a8c48987b 0x30f270cca7914de 0x28cc47e8a030ee6) (w 0x40412a82450476 0xe3c1cb8395021e 0x29441ae8b1a987b 0x38a41cb4b1b94f2)) (q (w 0x1a5440f8a8d154a 0x27dc5c88d071892 0x36ec1ae8a2911e2 0xe3c0ff8b1b1c1a) (w 0x36ec4b64b1b82aa 0x2b8258dcb1b12f2 0x303c4ad4a05940a 0x1ebc3ca4b85970a)))) (q (q (q (w 0x2c6a3d7c0930282 0x23aa714c6f50bfa 0x11c472dc1d1064e 0x2f3c015846d0fc6) (w 0x2e8408981ff11d2 0x2d4454a8821100e 0x397e374864a9cbb 0x18fa730c3591a0d)) (q (w 0xdd445a4e638946 0x11b4508881e9ccb 0x25b45258a2b04aa 0x285c72e8a229457) (w 0x25621dec3bd1432 0x294a72eca690ba6 0x399e4bd8a71175e 0x3092734c1ed00a9))) (q (q (w 0x294c735c1130b66 0x39ac4f04e6d94fa 0x34cc3a34e6b93da 0x399e7338a269a67) (w 0x29bc5288ac71449 0x39be25c8570958f 0x10646dd81ff1455 0x39c637680c69457)) (q (w 0x39ce3a487470bee 0x17602c805d0ae9 0x32aa6eac5b31ba9 0x284453e4e758cba) (w 0x1974396871f1152 0x39de3918a7104aa 0x36ec5d38e7514f9 0x4f473b8a530226))))) (q (q (q (q (w 0x297c53b84b50aea 0x39d64f78a6903fe 0xd0c32286470e31 0x6045908a7b0a6a) (w 0x1da460d8a0d0992 0x294c2ba871f0962 0x20e40b18bbb027a 0x1ac45988b10f16)) (q (w 0x39d451386671b8e 0x29a40ff8a5f14ee 0x19745f9464593de 0x29f4655876984aa) (w 0x294c0898dbb1643 0x305a5f9ca5f0afa 0x35e41a5824503a2 0x306c0c0839516da))) (q (q (w 0x1e2c0b180630e3e 0x1ac45988251592 0x289c2c986671b8e 0x29a40ff864517e6) (w 0x290c509890d02aa 0x1284522406393de 0x160425a8acb09a6 0x2fce3918a708c8b)) (q (w 0x306c3228a7b0f8e 0x16045bc871f14fa 0x32ae52f8a77096a 0x198c3b48dc31725) (w 0x197446f4dc38226 0x134c38e848f14e2 0x29dc25a8dc314f6 0x29ea46fca5f0b02)))) (q (q (q (w 0x198c6e1ca710b32 0x306c5c987690ca6 0x32ac529811311be 0x2fea46fc9ef097a) (w 0x22cc56483950e46 0x289c38f8c1b1692 0x2e4a5fdc06311be 0x399c089871d1836)) (q (w 0x289c3338bfb14a6 0xf8c4bd806311be 0x602031c155071e 0x198c51148df8cc6) (w 0x10044af4bfb8cce 0xe54153872c9957 0x39d62538568854f 0x330c07e88a11c6e))) (q (q (w 0x1da42be8df3057a 0x2c745378a5d13a6 0x35ec72484190802 0x1b326bdc55907fe) (w 0x39e632e8e779422 0x39f652b8e7b84aa 0x29745b9c67116e5 0xaac6834e199c32)) (q (w 0x7fc5c98a351002 0x194c58183109cff 0x3a0e3388b029d03 0x1cb44598ac9187a) (w 0x386473e84b51d02 0x39e45354c3d83fe 0x38661c78a751bf2 0x38640318d7b1879))))))) (q (q (q (q (q (q (w 0x1e2c09e8162987b 0x1ac5a488b30762 0x2d2270cc419144a 0x29bc5128255073a) (w 0x39e673d8a1e873b 0x9140e88a03182d 0x33f40b18cd904aa 0x1e2c4398d79072a)) (q (w 0xd6c1a588251592 0x2d245ed88b31162 0x39fc0878e7900d6 0x7fc61e8e19073a) (w 0x305e0aa838f07c6 0x9543e1c7c30729 0x29844ec8419187b 0x1c8c38f8c1714ce))) (q (q (w 0x1d3c2b68568982f 0x27ac72286e90762 0x1034247869f1376 0x1edc1ca863b0c6e) (w 0x3f445988a91592 0x95432e87690e5a 0x27b44f389e913c6 0xe3c1f18723182e)) (q (w 0x305e38f806302aa 0x2a945088d511b49 0x22a408781011423 0x196c3968d519726) (w 0x25dc374830112ce 0x25bc39189731816 0x25e44b8841912ea 0x25844b4896311a2)))) (q (q (q (w 0xc06031871f182e 0x17642e488c707e9 0x305e4a5898d138e 0x34c246fc35d11bd) (w 0x291c5278d79896a 0x39e615584709c8b 0x44c4748b93146a 0xa245bb4e7b83fe)) (q (w 0xebc3f78a4f16ef 0x380439688b31aa6 0xc445d34e7d9496 0xec46a98e7f827a) (w 0xe3c1f18e7d0226 0x39f6031830102aa 0x29ac742c1130ed1 0x39f4744ca4d1d0f))) (q (q (w 0x39f60ff83010e3a 0x4f453c8663174d 0x12d408983b11a62 0x396470c8a5114ba) (w 0x5541c783e30832 0x132270cc30100c6 0xd0c41c86c5105e 0x2fb45ed88b1131a)) (q (w 0x2864333806b1692 0x1ba43358e450962 0x38a473d8a4d1a62 0xc040318e191636) (w 0x2942417ce7d03fe 0x20bc5158a6f1d0a 0x25e2417c3011cfa 0x2c6e6dd8a2b8e3a))))) (q (q (q (q (w 0x4f44bb8655174d 0x2c6c4b983b11aa6 0x25d40898dbb12f2 0xf8c0ff882f12da) (w 0xc040318155071e 0x1c743b489e6905f 0x392c3ed4b1b8226 0x330c44a81910ca6)) (q (w 0x37cc15e83f70e5a 0x26ec4c089e71152 0x108412082551536 0x300c1ff8e49081a) (w 0x2c6c4f68e6b02d2 0x20bc4f089610226 0x1da4530482f8602 0x292408989710e3a))) (q (q (w 0x198c17a8a649637 0x2e4c329866705eb 0x44c58d8a670832 0x20bc524897113ca) (w 0x1c42180c0630602 0x2942417c6e90ce2 0x2aca58dc71d0e46 0x2b245288a6f1af6)) (q (w 0x2ace331872d1166 0x1d4c596871f148d 0x18c58d8ab317db 0x2fdc5124ab38602) (w 0x2acc58d8bed14de 0x1fbc1ae830100c6 0x2ace331872d1166 0xac4029832f0fcd)))) (q (q (q (w 0x7240ad824500a7 0x6045c98b6d072a 0x33cc55984191aea 0x209456487ef0fba) (w 0x198c39688b3115e 0x1d5c53c47e786ba 0x1c8c5234ab38ea6 0x1c8c7228a4c9637)) (q (w 0x29646988a5a97db 0x1ba45274bf7896e 0x2da453c4d7b949a 0x2fdc2f6871d14ea) (w 0x296a5b4cab317da 0x386652c8bed9aa6 0x17b43a2871f1af5 0x11ca70cce191af7))) (q (q (w 0x29d452e84738b0e 0x38665598e1914a2 0x35ee6bd871f1c81 0x29d452e8d4514f1) (w 0x2acc5b48e191af6 0x2da63f3830100c6 0x296c527847314e5 0x95432e8bbe88e7)) (q (w 0x2c6c4178a570d22 0x11cc2a6875714b2 0x2b4c15384709af7 0x231445f88251592) (w 0x189c2d381e50e6e 0x35ec2f685810c3e 0x106423987570a9a 0xe54391823a854f)))))) (q (q (q (q (q (w 0x288c5a488b31592 0x22ca239c38f149e 0x2d2452b8627962a 0x293258aca1b17ee) (w 0x12e26bdc7231a8a 0x17b42bd85711a8a 0x380461e8a4a9c33 0x11cc58a8d7b1c32)) (q (w 0x1f9c5b48419054e 0x1ad2153c30100c6 0x14f42e0870709d2 0x20b44258863111a) (w 0xac2239ccc51056 0x11cc03588ad147a 0x27c46f58bb70a0e 0x1e2c3f78a9b0fba))) (q (q (w 0x22a44578419082a 0x1da43968b931166 0x44c1ae86631c76 0x7c00b888488e7) (w 0x1d1441785eb0d8e 0x1ba42a6885316f6 0x297452c8a5b0ce2 0x2cb403144e99566)) (q (w 0x11cc55984e90602 0xe3c1f185fd054e 0x1706031830102aa 0x29e235acbf71c81) (w 0x351453a47e78e3a 0x1ad43f3871d10c7 0x1ba471e47e78ab2 0x17b43f38b8b0e8a)))) (q (q (q (w 0x18c55985c10d6a 0x17f415384730ab2 0x5541c783e30602 0x1f9e2c08b648b83) (w 0x1d5c52d86c314e5 0x296c2a6882e8d87 0x39e4400482f94b2 0x1b0c16a882e911b)) (q (w 0x2fec6a2833885ab 0x22340f282d50d6a 0x2a5445f87350d22 0x28d45a88b930b4e) (w 0x11cc2e08419186e 0xf8c15385590226 0x17f40318155071e 0x391c26342a78602))) (q (q (w 0x22c449f88390b9a 0x22b45a480fd0216 0x4f44ed806b0cce 0x15c42b984b1096a) (w 0x278c2f689e90af6 0x17b43f389e885ab 0x332c456433993c6 0x2784089833913b6)) (q (w 0xe3c1f182a705aa 0xa9e180806302aa 0x25ca16ac72314d5 0x25e420c8c0b0e46) (w 0xce615389610e3e 0xce4239cd4512ed 0x18c153896f12ea 0x2cbc4bc43398602))))) (q (q (q (q (w 0xa9c180806312de 0x25bc58c8c4a8b83 0x259c33084728d6b 0x170420c8b930d6a) (w 0x17b419c896d0226 0xa9c4b0897512de 0x12aa031c0630602 0x39545f942a78baa)) (q (w 0x198c39688a90f6e 0x39d2180c71f14fa 0x171c3b4890701fa 0xfa42fd8a710c9a) (w 0x15f425a87230ce2 0x359c4ac8a5f14ee 0x29ec534871f14fa 0x30b40e343398602))) (q (q (w 0xacc1578289064a 0x2a3c12d8d11038f 0x1edc3918a7104aa 0x22a4564878b0fde) (w 0x199c0358b491166 0x29f41808339144e 0x2434031845d0e3e 0xc065348a431426)) (q (w 0xce65948e691785 0x1da2180c30114a5 0x11ce4a68a570216 0x7c01080171101) (w 0x17066a989548957 0x2840f28bab0371 0x38dc27c86071986 0x8bc2f185f30b4e)))) (q (q (q (w 0x2c3c2b883e90ad2 0x12f42be84b51ada 0x6744858909141e 0x123c12a839507fe) (w 0x12c4144864c8bf7 0x19f40358a0d055e 0x266428485fb144a 0x21cc3d8863b0c6e)) (q (w 0x2b243f787b71072 0x22cc45488b101fa 0x29d437a872d0ed2 0x29bc32e825514ba) (w 0x1ad63ac8b108bf7 0x17ec3b4810b12ad 0x29d453786b514f2 0x18c391871f14ce))) (q (q (w 0xce450645fb8602 0x20e4459878b19aa 0x169c60443399162 0x7c010848a8d87) (w 0x21ac1538016911b 0x27345c28df31986 0x1942153cc010732 0xa6c0108a358dde)) (q (w 0x28f625084a70916 0x18141c986fb1a01 0x169c39b87330c0e 0xa9c07e8a3d0ad2) (w 0xfa42b885e30be6 0x2b242be84b500ba 0x21cc55288b30fde 0x1edc72a8a571162)))))))) (q (q (q (q (q (q (w 0xa9e331872d1152 0xa2430e8245055d 0x43c080864d1062 0x283419c84b10966) (w 0xa9c33e8a1f00d6 0x20e472a88fd1406 0x22a445887ef0f6e 0x1bd4331872d1166)) (q (w 0xa9e2fd87230602 0x181251ec6b514b5 0x1aac398884b0a7e 0x37646ac86371056) (w 0x1e2c3db8873072a 0x22a4458810f1592 0x178c39687691166 0xc44536823b027a))) (q (q (w 0x12d45b98b0f0ae2 0x2c3e1c784bd0afa 0x4043c587ef038d 0x1da403588b3021e) (w 0x282c511872d151e 0x29b411d89051476 0x11741c786b51bda 0x71e51e8b0f00c6)) (q (w 0x1c8c1808063054e 0x32b428e42a78bf6 0x1d6465c87e1120b 0x22a43db8e5514e6) (w 0x1974547872d132a 0xc0403182a714d6 0x3952153c7230bf6 0x276435a8a651bf6)))) (q (q (q (w 0x18c1538a6314c2 0xa9e39185fb0602 0x254445487b71ca9 0x1f863318d670e5a) (w 0x253c53084230f8d 0x71c03147e18fc2 0x71c35a8a64838f 0xa9c3f0830100c6)) (q (w 0x254a0e3c5fb0e46 0x71c3f0ca631ace 0xa0e3c5fb054e 0x2152153c9c70d86) (w 0xfd444386c11c9e 0xa9c21782bd123e 0xa7414d89f50a3a 0x2e5425a8b7100b6))) (q (q (w 0x16dc39942a78cda 0x20c4415849f0a12 0x2834265810f0966 0x286403585390672) (w 0x18ac38e8a51054e 0x22a45528a4702aa 0x198c39688b11072 0x18c52686b5149e)) (q (w 0x172437786c0854f 0x1d543a08dad0e8e 0x18dc52883ff0d22 0x292c12a8e55072a) (w 0x1edc4598ac9054e 0x293c331872d1152 0xa9e0318a4d0d6a 0x42c528876911e5))))) (q (q (q (q (w 0x2924153894b1ace 0x287a0e3c301038e 0x29d2153c6670cba 0x235c5c743018fc2) (w 0xabc19280d2893f 0x2d22284c7ed01a7 0x44c59045fb8672 0x247c22546c3838e)) (q (w 0x18fc4cc80d90d9e 0x90412685a7091e 0x2a6c1cc8deb176e 0x1cb445988a91592) (w 0xa744fa86630a3a 0x1ad45ca84b514f2 0x19b438e8a5d1216 0x44c2ac806302aa))) (q (q (w 0x29d23f0c6c3038e 0x17ec53c4b0f8e3a 0x1f8438e8a250d6a 0x71c0898063161e) (w 0x1c7453345fb8d86 0x21aa2fdc5fb0fc3 0x1b446f7801f002e 0x37ac5c285a70e82)) (q (w 0x22a45648a9b0732 0x1bbc39685f31166 0x2dcc3a383110e92 0x71c089876914ae) (w 0x18da587c0630eaa 0x2abc54e8deb1aca 0x2c561cc8807100a 0x1b0c0318447161d)))) (q (q (q (w 0x1da45374b198bf6 0x71c0898b191643 0x95458a4b198bf6 0x29844ec8755088e) (w 0x71c089806314ce 0x2e2a58ac5fb0d86 0x1cb450f83390d6a 0x2c6419cc2a70ed2)) (q (w 0x17ec74381130ab2 0x2c5403181c70d86 0x289c3298e628bf7 0x2d243968a450d22) (w 0x22a448f8cc30e66 0x2a6c4ea8a71117e 0x10343b48241168a 0x5a42d98c031cae))) (q (q (w 0x44c2ac8a691cda 0xa6c0114b158e5e 0xaf451e8b73172a 0x26546f988809633) (w 0x18fc15e84a91632 0x1a4432986631a72 0x22fc45487330e5a 0x30945a28a9b07fe)) (q (w 0x300c1168241049a 0x2c5408981690b66 0x8b603181c70bf6 0x2c660c48b091bfd) (w 0xc2108c591322 0x16c331851d1726 0x2dc45ca8a650de2 0x298c52a866d16e6)))))) (q (q (q (q (q (w 0x15640aa838f045a 0x2c5422e80790226 0x16e03181c70bf6 0x1cb451086b517f5) (w 0x300c54d88a91692 0x7946568b18845b 0x272c4c88bc318b2 0x22cc20684210f16)) (q (w 0x28743338b491726 0x44c22e838f045a 0x17ec02d822d962a 0x1cb202dc063038e) (w 0x295c4548b730622 0x300c3b48e891536 0x17ec58a81130ab2 0x2c6602d8063038e))) (q (q (w 0x29845b98e4314c9 0x44c58c8a6314aa 0x18c0e385fb162a 0x18c2fd822d00b6) (w 0x1c741b6405b838e 0x1cb2116c8a91536 0x1e2c5dd83990552 0x7d45b1885b1592)) (q (w 0x71c089822d16de 0x84452422d80b6 0x1f82154c01f002e 0xffc5c9422d845a) (w 0x1b0c0e38113161e 0x2f741cc436d845a 0x2dcc188836c8bf7 0x8b4361805b08e6)))) (q (q (q (w 0x8b40e381131642 0x37e42fd895286db 0xce2239c113071e 0x44c2ac806306da) (w 0x16c11684730d86 0x11143a04339838e 0x169c4c8836d8d22 0x2a746f587b10c6e)) (q (w 0x29944038805155e 0x1d5412a8d530732 0x298c5338a6113b2 0x18c361822d0672) (w 0x2dba116c1c70226 0x44c6b38c031556 0xce4318894e8673 0x71c089805b045a))) (q (q (w 0x71e38e8a7c80b7 0x5c00f80211109 0xce65968a5c845b 0x1d1c30c86ef0459) (w 0xce2239c75b14b2 0x17ee0e3875b0e3a 0x18dc2d3836d1335 0x2a7453d8deb0f62)) (q (w 0x201c40284d3155e 0x12d42c08399091e 0x294c733811317aa 0x95432e8a5f0e3e) (w 0x29dc53e8a710ec2 0x1b0e031805b0bf6 0x1ec431b836d131d 0x44c1cc8805153a))))) (q (q (w 0x19742e7871f148e 0x295c2398a3d04aa 0x1d6c596875b14b2 0x17ec361875b0672) (w 0x22d219cc05b00c6 0x27540a1836d86f2 0x25642068e57043a 0x294c089839b1726)) (w 0x1d8c53d86630e46 0x17ee487872f08ba 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,66498742336053757865033769),(7,14942159955973048942596),(11,128657491853445),(15,128657491853459),(16,128657491853475),(17,1080952980809744496),(21,3136198723248962347013),(28,128654404575399),(31,4706063786954326470570747131904133),(41,402911603980520291103496082375683092905992),(42,39035750039568),(45,8264897980549160050713),(46,14497276039),(49,864783491190399001),(54,9740061028098951421956),(55,9740205143287027277828),(56,9740205152083120300036),(60,995364242830393397),(66,92369782481033),(67,8560190076241323565208),(68,900812294652502148),(69,37782326356633689153470496),(70,742796666782169733297973993489),(71,25942680003081725013854013281011702741382419578886),(84,465517444485211665817465389188),(85,479174071629701361171314466984464421691408),(94,14942214005766452543494),(97,69823915659910077955506240),(99,95668115996806),(105,1814684251491611372784014019468087121698873749021623648262),(108,66498742336049359281422377),(121,1878015339741216787),(132,84626873593025476553809925),(141,1703885825068828578298268649308164),(156,66498742336053757865033852),(157,596747853952022052270171693201),(160,152834129715218),(161,435807185773713844138603446325),(169,963857191877664914),(180,37782510914144219571716116),(181,564532698138107373520033136656),(186,105565465550912),(188,8154384221869138354346),(191,2629913),(192,3837215534296473141280),(193,425883413369146834369548369936),(194,405340461017030679),(197,999920078253449373),(203,8080516166485946712196),(205,465521675725584822268471689356),(214,121506639339669),(215,3383611),(216,103366643785891),(217,563000536660934676),(218,17114710111),(219,1085464828586475654),(226,96725650417215588662706207),(227,17047527548),(237,1004400035360940166),(241,1507463),(243,1148550412104376535),(248,84626873593023827017891857),(257,1582186419313723367543556622385158),(259,66497856833787026402869393),(276,1008911880453062808),(278,128657491935436),(280,1711436585461702716),(282,111225344855154133039439913),(283,1860009738398629923),(285,8855464075062946955301),(289,347128062100810513120981760993434669392017),(295,8523364138235863048250),(301,13134550210372683866117),(302,1338767792904755849467804898082820),(303,2329486768178546456955367847113366720056956203494960840708),(304,8707732492637753811089),(309,72846451448269549845381283),(321,1026919682631073957),(322,563009334029287480),(323,116556554731572),(326,161631296618535),(327,161631296610338),(329,1040434329870999715),(335,1035923583082487970),(339,125357748199465),(340,1053965472738410592),(349,77077913344507013819007129),(350,103366643654803),(356,8560118005452542083217),(357,140203236507823),(361,815240603533221972),(362,15436783716),(363,1153061708514549982),(364,31060032041904160412696564435997506873484902563856),(366,6369414459848786694577464793120794),(369,1531279404348022804),(375,128655344099495),(378,77077581298546858453958697),(380,99516272115740),(384,9298194964219680956441),(388,36225682133948456856493475803564220549),(391,71636086715060426458071173),(392,131956697014313),(394,7140240110045289805714232455725072),(410,71636418769958504596865160),(412,6198664485910085967897),(416,89464347826477860678557704),(420,111225344864159682825412653),(425,1585320401322631191),(437,99517345857580),(438,7121285482900595384454),(439,1085464828318040198),(440,1085473624947933318),(447,869297543762387078),(451,309514329408709984077557989401),(452,1080969475564863656),(453,8855234388183685071007),(454,1135039063399366828),(456,12953264278),(461,562996686424023069),(462,623990695950805801238838812713),(469,69823915691448472776024249),(470,1153027620096876704),(478,39881140239588785163145766921679732761),(496,7121240442505805373574),(499,96718234826097956214775833),(500,1040450275608436883),(501,1035927430970384412),(502,815240603533221967),(505,14429913235),(509,1058449279075852442),(516,1135006073687089211),(532,69217681669002059599462444),(549,1135035763589218428),(556,141303418986592),(569,1148541614400569537),(570,468424944486121492),(571,105563384447033),(572,1139539363417579677),(578,3286111874179291240596150509764612),(581,887298196832829572),(582,109412279795844),(585,1012660644502643295159494787078),(586,153825576474911411013626145938295130046470),(589,11953868503918762827780),(590,11953940561512800755716),(591,68914970526637160344756252),(597,128658297274572),(599,1026937276696404100),(601,2670663),(603,14362935495),(604,15436677319),(605,15436792007),(610,99143944953953997564706824),(617,72846304040972138493558980),(618,67405547480326508163293320),(622,72846340934460285912645768),(625,12147523663),(628,9408852905169263755376),(629,14942340130748496445506),(630,869298635421351964),(631,923326993851793540),(634,8523395679932774949014),(635,986377388634980484),(636,1058434982672908420),(638,89070240825351),(641,1585320401457225760),(643,186922681606164),(644,14865893388219280365846643512238566744468257915395304471986182),(647,1153061709252796540),(654,869290396399935622),(655,1080992568060772464),(657,2877899262524307783696),(662,6004286520537031819954268152209416),(663,8265010643660253265948),(664,1531305795311640661),(665,1076457628526428294),(670,12396644407632368042000),(671,12396716465226405969936),(672,12396716473473078755344),(673,77379554481080115515695264),(682,1148544913472282774),(683,192420910940190),(691,12544222866020157857812),(699,999917878962077849),(711,1148541614534877334),(712,7084364944564082810944),(715,1531276106215890964),(716,9372031484513367105608),(718,99516003680280),(727,1711436583984922653),(732,12987016787980898795549),(736,9408979015301658968092),(750,1135030266232471708),(751,9408924951217289167008),(752,9445602261634590810272),(755,201218077835310),(764,1008928926708973726),(765,42706601663674297132386166403399753753),(774,5192893615759615162255549444726960),(775,8634089657919538003996),(780,140754602959067),(781,14429913247),(782,14499438098204019703812),(787,13909299928128473702441),(792,4612068855185596981268),(798,107599010140684363212816420),(802,628946386261014152887699939529),(807,8781690628810659405990),(827,8449577152597792981016),(834,864790092890742843),(835,1860047126492176426),(836,1139541012483776624),(839,1085496718316232877),(843,89464347826477860678459400),(845,13134563722822712401961),(848,65305546110558776927524043133746167844),(852,116560380067924),(856,2271899778577775274351287710793772),(858,140203907670209),(859,562996686625153049),(864,1053962173800874068),(870,27918139448),(874,999920078253678749),(875,140754603090155),(876,9298244510966569345148),(878,1040454672580345928),(879,201218144985134),(880,109962370818149),(881,16175194347),(883,562999986905186364),(889,1080995317913796782),(901,13134644787616005070889),(917,1715930838434521124),(933,92919001383046),(947,138550612820068),(948,454894352247103508),(950,14351864145614343290884),(951,27038940060053916451888348754959870716608491257862),(952,1715926989540073545),(953,14647012050793696116740),(954,1148547663124029610),(955,14794586003383372529668),(956,14794766178158820032578),(957,1582206226354241226135316910358532),(958,3318039),(959,15089733908562725355524),(960,15089787958356128956422),(961,3579091735398232334356),(962,1391681011582730300),(963,3481897),(964,1080989263283986477),(965,3547417),(968,3252489),(969,3350793),(971,3219725),(972,3350797),(973,14351918195407746891782),(974,14462598659850004201478),(975,1878024136908111907),(976,14794640053176776130566),(977,1914052933927075875),(978,85838345315541998721253396),(979,1896038535417593891),(980,1878052727834763290),(981,797232802361991302),(983,188180185262301799816269766660),(984,1603343596529229865),(985,3252503),(986,23575750718060684598444038),(987,3416421),(990,3449113),(991,2109568691251538389290972765929480),(992,17114579055),(993,468407350353895460),(994,4612140935321771122748),(995,37783101282014371540017193),(996,2629917),(997,3514653),(998,3547421),(1002,4612194980717128228937),(1003,1932095923363209242),(1004,1157550456076796000),(1005,1053962173263904832),(1006,3481969),(1007,4612154448317998538793),(1009,96718234970215894344990737),(1011,1040455223880638665),(1013,3350823),(1014,257509664124927370043389673480),(1015,3547433),(1016,6678405970553278930968),(1017,3350827),(1018,3547437),(1020,3285297),(1022,3350833),(1024,18135953568264067204939784),(1025,15680241428791619616816),(1028,5192928275965058066074050271379590),(1029,111230584243884722607489072),(1030,14056927951404959334448),(1031,3219773),(1032,3350845),(1037,3350847),(1038,89070240825423),(1041,2535568624824531810044838058237984),(1042,3547457),(1043,28253683768),(1045,3219781),(1046,3252549),(1047,77380661357787080533024880),(1049,3252551),(1051,32644834507269867032854596),(1052,3514697),(1053,3219821),(1054,14352044320389790793794),(1055,14499618272979467206722),(1056,14610298737421724516418),(1057,1711436583582261277),(1058,3252585),(1059,15053020595190753755202),(1063,3318097),(1064,18445188599786478742658567536663199750),(1065,130857454854307),(1066,131403183644834),(1068,98967321255961),(1070,900808995714924616),(1071,774708206148550700),(1072,756693807639068712),(1073,9408974517204221091964),(1074,139648849559684),(1075,89464606297072073175277604),(1077,1026909785281298532),(1081,3514721),(1082,729668911339962396),(1083,3088741),(1084,1387144423317872676),(1085,37782916828106975731023932),(1088,126454710026372),(1090,117658617004164),(1091,954852191243370580),(1093,810737003167514676),(1094,8634058123378244501636),(1098,864780198695960640),(1099,99516943638678),(1103,729666712316706840),(1104,1134996176338190460),(1106,1008895386771816544),(1109,9335110950025413558412),(1110,328785314464317460),(1114,842268248611356806),(1115,995415926722896029),(1117,8707903660212067082409),(1118,64986884094276666653933702),(1120,1040437627063500934),(1123,65894279507321682803384404),(1125,77380144799408472895103136),(1127,41875306563652931907501831397092597785),(1131,8412471988114417819676),(1135,4169256927623245013024),(1137,212522434585259103273066868442397856799337966311882756),(1139,58337570675921678262050950),(1140,29319587364914252795289608),(1141,193140408490553001469529890820),(1142,8855464068462991482920),(1145,139102448812116),(1147,837768495126552637),(1151,62870636635070970534658181),(1154,106114550341789),(1155,139649185104004),(1167,120409476784285),(1170,9298001281398225272956),(1185,8043699253827991871635),(1186,96717644530288698296041503),(1188,1053962173263609884),(1202,7121285480700699680902),(1205,12148088995),(1218,71333523232275341860118673),(1221,1053962173263740972),(1233,4237311747681449916591401668566320081977720838),(1236,3984965149814021595204),(1247,837758600931737658),(1250,1053962173263855674),(1260,1026943871617933408),(1263,96717644530288697490612249),(1272,10330469437794794242065),(1273,111225344864159682825420845),(1274,1148547113166889158),(1276,111225344855152482161532973),(1278,111225344855152482161369129),(1280,1445708812404367385),(1282,106394918007533140561174560),(1284,105565263790144),(1286,99136086609449551411879961),(1288,38091780357001760177329290096496860306876041052164),(1290,8744788083430233243692),(1301,125905356685352),(1304,563000534513328169),(1306,1148547113099509926),(1308,1135036313747824852),(1310,1148544912935362672),(1312,732891937394506636878170759173),(1314,139653681987788),(1343,131956832239721),(1344,1531279404817883209),(1345,842268248611332230),(1346,34155991763765506775162905),(1347,29319587364912053772222493),(1348,1013405584475791494),(1349,11252865191024542220294),(1350,3416373),(1351,4612154448317730168877),(1352,77380144799411771899748512),(1353,3121529),(1354,3449141),(1355,111225344864155832655675433),(1356,2150158270771006118228631549427716),(1357,3416405),(1358,3481957),(1359,2924853),(1360,1391671665465532452),(1361,77380144799411771899379857),(1362,3416445),(1363,3121473),(1364,2292174757820739162940200003551238),(1365,3088725),(1366,584378427639960483573290868876),(1367,3514709),(1368,6789163018732611969033),(1369,1157565307067269232),(1370,4169401060404647886880),(1371,12101681162682389569606),(1372,11363757354887600840749),(1373,1661887643107762244),(1374,11363464596172608741417),(1375,12987070831177568067609),(1376,71333560125763489279221905),(1377,66497819940297229447889030),(1378,1711436583582269469),(1379,5111731784858582775924234306101273),(1380,3547445),(1381,1085496718316462281),(1382,119687825596956837415600194),(1383,1148556459619770492),(1384,1071983720276500646),(1385,3449209),(1386,8412553066102185599013),(1387,12986944728738130567197),(1388,3121521),(1389,3579091739247865626692),(1390,4612172460518827106333),(1391,4612122919274463854624),(1392,12987016787982039982112),(1393,2150158270771006118235229424582662),(1394,1004422574141300882),(1395,12147720276),(1396,4462669911486872444990746554245260),(1397,3449189),(1398,12544240880419003080729),(1399,3394583746320766631961),(1400,77378373727306169065906310),(1401,1044962121573015718),(1402,13909137799641399951392),(1403,66497856869815823421767813),(1404,15503483030),(1405,869292046204256390),(1406,1053962173263806516),(1407,3121433),(1408,9335119983066211024940),(1409,1148550411701772486),(1410,96718677547956825762431021),(1411,1603389776487841893),(1412,869292046472691846),(1413,732891937394475107832152924165),(1414,1148541614534877337),(1416,140754603090151),(1417,4612172460519766851664),(1419,72846340749793457857699976),(1421,15369683028),(1422,1135001668459929653),(1423,9297843596031196307480),(1425,837764093053476917),(1426,1697916440126726212),(1427,68009493651589786521206920),(1429,779216205366214819),(1430,140754602959063),(1431,140204712927447),(1432,210470360815795071778252128276),(1433,9298167914030587977789),(1434,9297996750854388424749),(1435,9445872508950931800237),(1436,102816485318810),(1437,1040453574143320214),(1438,103366643802285),(1439,103366643671197),(1440,8264992624863697272860),(1441,13134536690777708634148),(1442,3449173),(1443,209463139803156),(1444,206713085427753),(1445,31435797858561011640344612),(1446,13577880060690827116592),(1447,1693493113169453112),(1448,11363577188362517651481),(1449,12101532526851584983057),(1450,732894659137843769623208861734),(1451,169882935984188),(1452,1148548761561563323),(1453,123314344747336099095494722),(1454,111225344855152483302383633),(1455,11363487115820214427684),(1456,1040450275608436889),(1457,1531277205324406809),(1459,140202833797273),(1461,130857454854313),(1462,11806208974137992618001),(1463,206718655463452),(1464,1071984270166909129),(1466,127558852591785),(1467,732910980079333093466935042089),(1468,1013430327178879174),(1470,1008892082800304153),(1471,130857454854279),(1472,563009334029025336),(1473,23576378033472625478598662),(1474,1026915284315185189),(1475,92369177747509),(1476,1711436584387567645),(1478,1711436585059000380),(1480,309517654397435780977037541401),(1481,468407350353895444),(1482,1040457422434017446),(1483,118209849376921),(1484,106398385283837611307434014),(1485,99136086609449551411879944),(1486,250093207523047756379608817689),(1487,589386341053199522050877294794540381700102),(1488,3514649),(1489,3088665),(1490,13909097250749998612500),(1491,3837174986504583430164),(1492,31435797881084508140503048),(1493,119859250946199),(1494,71334187369106840803901597),(1495,3726625148993387438105),(1496,12349415587),(1497,139652406780057),(1498,71334740861516989435388037),(1499,1531270607113986073),(1500,66498484090646673965162644),(1501,10330559516384881221640),(1502,1947311891813782304172406491709446),(1503,32644834507258870775586852),(1504,66498041368780108373065868),(1505,84627500849882925092773908),(1506,2271892346101135253292025345753104),(1507,14429913241),(1508,8892375604547245613093),(1509,13134590744420476624932),(1510,544759510679549845812915896460),(1511,84628386334139105665007636),(1512,107598567396306945705582628),(1513,118761685827737),(1514,3837377677627759034388),(1515,118209849376915),(1516,12987016787981905764384),(1517,2693517401725944012832),(1519,31435650271097623081779229),(1520,15503655081),(1521,76472122102469014796402845),(1522,12349350047),(1523,2271830445472209030955562512285702),(1524,7969961814927749578888),(1525,71334187369105191335133341),(1526,1148557008704290928),(1527,186922681524244),(1528,34155991619647569920262169),(1530,1711436585461653564),(1531,1148543813423792240),(1532,37783101313563759798091824),(1533,131954817966121),(1534,4612172453920414867481),(1535,1261038683667202055),(1537,1531292599292960788),(1538,7121271974300132548756),(1539,1711436585125814331),(1541,563012082606768184),(1542,8301994210404001357972),(1543,1026915276597567525),(1544,864785694038827049),(1545,160950341060645181805954252808),(1546,732894659137843769623208861704),(1547,626464460852202337527035953180),(1548,17047134308),(1549,1144052856702607413),(1550,9371959387881564774453),(1551,7121289988698977632404),(1552,1711436584387575837),(1553,1878069770600488980),(1554,3394583748519991353364),(1555,96717644530287598515855377),(1556,3088753),(1557,66497856833785376866992273),(1558,1359895),(1559,105565196329001),(1560,140203504525407),(1561,207266331197500),(1562,139100301328436),(1564,309517654397525850770360270873),(1565,37782326446705681700921369),(1566,3837377663883058520105),(1567,127005942423702),(1568,139650326143129),(1569,111225344855152483302449200),(1570,17181958255),(1571,12349333657),(1572,19647258430257288647573536),(1574,8707854109071897624645),(1575,111225344864161332294623280),(1576,231453372358724),(1577,1711436584387829820),(1578,1148541612990857240),(1579,140203907727585),(1580,106115422724250),(1581,14429986969),(1582,17047232665),(1583,1531277205727518740),(1584,8117540287062857719961),(1585,8560284664479895593158),(1586,129205234262189),(1587,12349464745),(1588,1387141674136084521),(1589,6789122479188067115144),(1590,13134590746069945851940),(1591,123157449834592),(1592,77380661380310575825158317),(1593,9445602263283522707616),(1594,59243896047190635223023749),(1595,121510733250747),(1596,554655475244272701788058722344),(1597,9445872482560236691616),(1598,13577880128860883583056),(1599,9298226489421435977940),(1600,1053962173263708200),(1601,846779546028318874),(1602,6936768500367971418221),(1603,118780098020886115820675078),(1604,402930214835841725045671472385083341873188),(1605,111225787599531549473415216),(1606,6936804533563640938629),(1607,871615572835525052887711981598),(1608,7464659628802952618334504932991017),(1609,117659019386985),(1610,7464491291021391656483864497831984),(1611,1947304459941199242945950717706246),(1612,8264956585624875040796),(1613,6004321182858131810604714710810632),(1614,140754603040999),(1615,8117540287062857556101),(1616,2150173129678439523142843855552528),(1617,84628312547162811229478932),(1618,96716463925153882192420881),(1619,1393944954803470532306562123364968728857985028),(1620,8043627195682251833490),(1621,6862945435895573422120),(1622,135),(1623,8892375604548789969060),(1624,12987070831177568526368),(1625,139101106634816),(1626,4612194980714376503341),(1627,140754603090095),(1628,140203907358895),(1629,9408924972660920205478),(1630,8412471985915394564120),(1631,1228935),(1632,31435650230548181924626452),(1633,129205167038621),(1634,441055131074998500295708946842028263940121),(1635,101166747992208),(1636,96716463916148333211934761),(1638,96716463916148333211803673),(1639,16979361844),(1640,8523427179288354660498),(1641,500944827835635266165339582521501240598536),(1643,8855288435223476666396),(1644,193520556695584),(1645,7383104138712895625479751568236588),(1646,508942496181854240),(1647,11585037197538547228698),(1648,973040820109872077192202076164),(1649,106390084249006641368277017),(1650,58337349296971247539880077),(1651,14647165196274395291652),(1652,732891937394493123879929782280),(1653,33253131950722045235819658856919021496438337339427),(1654,1531270607986597908),(1655,1414162721406181399),(1656,193520556802127),(1657,1657386792259280944),(1658,1157565308946219104),(1659,7140240110045289796707033200984080),(1660,12986944727639021322271),(1661,32040039506528530462162974),(1662,1261038684137005063),(1663,732891938021731961982089986073),(1665,435610613204176824845714217458476899311637),(1666,96717644530288698228932637),(1667,96717644530287598515912729),(1668,1711436585058664493),(1669,31435650271097073325965341),(1670,89464347826477860678582277),(1671,139098421887000),(1673,31435650262088223125872660),(1674,6863004036023486423098),(1675,13134568226422339739683),(1676,12953493670),(1677,980554900165229981190756499462),(1678,3837305606289020592153),(1679,215511728996398),(1680,111230621285991657998450736),(1681,31435207508692062565507091),(1682,9335119974267567374380),(1683,1711436585461579853),(1684,1711436585461522509),(1685,544751954893154745179134206100),(1686,77380144857966264442003625),(1687,1148550412171165754),(1688,1148550411634647238),(1689,9445881489759759958150),(1690,96716463916146683407441937),(1691,127008023060633),(1692,12483108922),(1693,1085496718383702182),(1694,207996898847158477818741964804),(1695,28991881272),(1696,13466600604851732316226),(1697,84628386424216047893815318),(1698,1148550411634614487),(1699,6863004015679568191546),(1700,448166334445281627679515459600),(1701,13134550210373489074181),(1702,15385052987366054371333),(1703,752701397534941437366261555216),(1704,34438026267758556284264725366943627492487436902406),(1705,140204713058535),(1706,15503532185),(1707,37729114504546370134754643437672574383998300831750),(1709,752699281914739095717294702608),(1710,140754603008175),(1711,1697916440126726180),(1712,102815948316826),(1713,1153060608666992733),(1715,563003283292266521),(1716,118211795796121),(1717,9297974259800998035580),(1719,9408924951217557668016),(1720,999919524672323716),(1721,96718234826099057001668649),(1722,96718677764131257546350633),(1723,2679049),(1724,9408924972111030313161),(1726,4612122919272316141597),(1727,954846687443263509),(1728,1711436584387780668),(1729,8117526769666905841817),(1730,117658147291287),(1731,119988322805682997972582406),(1732,70125113957525223174865041),(1733,37782510954696407897055257),(1734,6789217065776431997076),(1735,71333523218762343954751633),(1736,7822284272946888998961),(1737,68915450169053607925415964),(1738,562996686692261913),(1739,1148539962314285218),(1740,12349333651),(1741,8560118007651766509701),(1742,229256563753020),(1743,963876435813302300),(1744,8412530538214551486492),(1745,9298023803244316696600),(1746,980563363679025502813004775484),(1747,66497819940297229112336524),(1748,122060220711059),(1749,6973432263148254756896),(1751,968375086632534150),(1752,1040457421292904614),(1753,1040449724912836774),(1754,127008023060649),(1755,127008962560169),(1756,9445872505652396794013),(1757,37782510914149167575506969),(1758,539060440290184792608500524669836495929350),(1759,732894659248564768110910160932),(1760,1035923583283822759),(1761,9371990948260577312840),(1762,628940037776913479627451900052),(1763,206715165876265),(1764,170158797699037393845380075860786378047494),(1765,14020088501504527933500),(1766,66498041368780108037496965),(1767,130307900014779),(1768,120409141239965),(1769,56826413396900891879309452),(1770,563009333559468052),(1771,229256563884124),(1773,71333560125763489614766213),(1774,9445872508951938695356),(1775,12544348973407935168532),(1776,66499000599488434414002316),(1777,1715930838636208164),(1778,15532667476201741557796),(1779,215507366371362),(1780,1531274456545304595),(1781,1531274456545533977),(1784,8855446054062535483441),(1785,102815948365981),(1786,8855247895676850700337),(1787,68010268680586249578479773),(1788,1035953270700711973),(1789,23958716472),(1790,37783101282017120319086633),(1792,1026937274548166740),(1793,8154023889913651175460),(1794,230905831325756),(1795,4612194980714644840484),(1796,3837377677628094578708),(1797,596749063320563530166000779398),(1798,4868332966093710704168247168081976),(1799,8412670144302153113621),(1800,15436292247),(1801,84627131914996503032307732),(1802,1026919682362122292),(1803,1080989266169692265),(1805,144294678971646624732516993322805295824902),(1806,229256563884092),(1807,1148550412104351937),(1808,1012664271464551554390421651462),(1809,9445872506202488266909),(1810,101166211080339),(1811,4612154448318334083113),(1813,1711436585125814317),(1814,1711436585461317677),(1815,66497856869822970247463045),(1816,14020088508101262155836),(1817,230482188799438625171626788975002548826226163200344068),(1818,34155991763765507781926937),(1819,9298212976966775767068),(1820,218255071567890),(1823,12101960385858816737288),(1825,37783101282012172315336724),(1828,1135012669683114037),(1830,8707908163812298432645),(1832,1135012670756855861),(1833,507612242114560930430376452229),(1835,1144052855360430133),(1836,1135033562819960885),(1837,1582206231492877007833734664232964),(1838,1144053408404865052),(1839,1148550411701772454),(1840,792315780876008606474164346905),(1842,6899879515820515369094),(1843,76775202215699647589425177),(1845,5111692164728896246187129850732569),(1847,1035949974583173320),(1848,9408924976504311513222),(1849,9445881516149850636422),(1851,4612154428526520868900),(1855,594280133199869500196091273236),(1856,9408879934463407890473),(1857,1148550411634417862)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2369359 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e542a7829d018d 0x395c66189d48d87 0x2e4c3f0c72f081a 0x395a42dc6670226) (w 0xc5c9842f167a 0x15242f78667018e 0x150c3148623144e 0x294c03c890f0e5e)) (q (w 0x2752587c21d08ba 0x103472b848106da 0xdb6487872f07fe 0x1b0c522885b144d) (w 0x18a431185ef0bd2 0x256452f8a77121e 0x289a2f7c1130c62 0x17bc42dc5811692))) (q (q (w 0x17be3918a5314be 0x22a42f7885b161d 0x8741b68b51151a 0x44c03c863112b2) (w 0x5542fd872314a6 0xce402d806308ba 0x161c2a1436d94be 0x2cb458d45438b96)) (q (w 0x2c244c745ef8eb6 0x10bc2108481195a 0x198c10e80031726 0x296451e894d0be2) (w 0x1d6c0aa8b2d0e92 0x17bc08986310ab2 0xce4031805b06da 0x11cc2e58a468bdf)))) (q (q (q (w 0x11742f78079165a 0x16c1b6875b0672 0x1f845a5436d80c6 0x42c2b48959091e) (w 0x34c159447381fa 0x2a74513870b00d6 0x20145658ba10f0e 0x390c1cc8a7b100e)) (q (w 0x29dc521890d08e6 0x34e52f865d04aa 0x15a424a84a1144d 0x1a7c72180fd0202) (w 0x284c486876314f6 0x11ce52f857b04aa 0x2e840f28bc3144d 0x29ec40388cb0c8a))) (q (q (w 0x95453b8e430732 0x18a22f7ca5f0af6 0x15a44ac8511043a 0x11cc2f780fd0216) (w 0x11ce52f857b148a 0x40424ac69f0929 0x24343b1876914f6 0x17be51382551426)) (q (w 0x187c0f285350f7d 0x289c03585ef0c46 0x15cc25884b5027a 0x34c23985e916f2) (w 0x197453b845d0af6 0x123c26940d394be 0x12d47218bd514f6 0x294c73381130b02))))) (q (q (q (q (w 0x95453b833900b6 0x297c1b68a710cba 0x289c035850888e7 0x19145d087870d5a) (w 0x29ec40388050f0a 0x42c2118e430732 0x17342e185a712b2 0x197452f847301a6)) (q (w 0x290c53b8a7104aa 0x16c031845d121a 0x28f2069c36d0672 0x28f2239ca591c86) (w 0x8742a18a1b092a 0x11cc0858101129a 0x295c64e8255045a 0x186447a89fb14b2))) (q (q (w 0x12563ad8b2d0eb6 0x295c523811308e5 0xdb419c8495165a 0x18c02d80d30eb6) (w 0x358a069ca2b00b7 0xe6463c8b850da2 0x1c7c4b681131bd6 0x22cc4548ac91536)) (q (w 0x34c4b986550e5a 0x1d244bb85f31902 0x25e43aa8d53193a 0x25ec031896f12ea) (w 0x98406340d380b6 0x62459e8691195a 0x257c4ad873318b2 0xffc2068421117e)))) (q (q (q (w 0x300c1208c25168a 0x18c08981690b66 0x25c40698d67126e 0x17546e6433980b6) (w 0x32b4063836d8266 0x37cc59e88611902 0xaf448f8c590312 0x10344ad895f1986)) (q (w 0x11ce6058cb507fe 0x25cc23986b512ed 0x24dc19c896d0e46 0x25d44b880d31ace) (w 0x34e02d897b00c6 0x25bc069875b1659 0x16e031805b12f6 0x1c8c5298dbb038d))) (q (q (w 0x1c7c53e406393de 0x2d3c32d8d5081a7 0x29c45218a13121a 0xce64f7841900c6) (w 0x19cc19c8af3144d 0x34c20c8c0b14f6 0x297c02d8a77052e 0x29a40318a7113de)) (q (w 0x16c6da8a5e81a7 0x2aac576433994ee 0x294c19c8a27169e 0x29a40318a7101a6) (w 0x34e1ea83ae80c7 0x11ce53b8339852e 0x3822031c06300b6 0x36141db44958cb6)))))) (q (q (q (q (q (w 0x142621d83f689a7 0x6fc0ec80db0455 0xd6462445438376 0x30b40af45ef84b2) (w 0x17ee1cb88071742 0x5040c2800b05b9 0x2b4067845b02ba 0x1fcc3fe881b06c6)) (q (w 0x1ab42d587b3108e 0x36945c683270a1a 0x11b439a87371842 0x2e8441088bf1a0e) (w 0x1ffc4038a95035e 0x7fc02d82a1072e 0xa54063400b8832 0x3ec06483b7030e))) (q (q (w 0x129c2458363029e 0x211c2b4822f0ffa 0x1ab42d385ab0ee6 0x36945c683270a1a) (w 0x341c23687350e6e 0x7fc1508821117e 0x1a0c1f7415d8afa 0x2e0c571818505bb)) (q (w 0x744193850d0b56 0x11b439a87371842 0x208445f815f1a0e 0x2a5403381af1742) (w 0xe5c40087ff100e 0x14220c2c41903fe 0x10044a689c909a6 0x1c7c52e44d3882e)))) (q (q (q (w 0x1d8e6da805a8c8b 0x1d8c3c2c71f14e9 0x198432a8a1e8ec7 0x1dac5028a248f7f) (w 0x1cb445888730e3e 0x1c7c53c47e18f7e 0x1d8c0ff87230fc2 0xaa2322c0630c8a)) (q (w 0x1c7c53347638322 0x196c51146458c8a 0x18d23f0c7bf14da 0xa5c26947f38df6) (w 0x1d3a269ca5914ba 0x19cc72f456f8ade 0x1e143ffc2970ffb 0x1916322805b00c6))) (q (q (w 0x1916322871f13d9 0x295c60587fd14b5 0x16c14b87231003 0x216e322841900c6) (w 0x1bec5368a0b04bd 0x33643a485e30c12 0x7fc68385ab19fa 0x298212fc7890832)) (q (w 0x1cdc12f8a651816 0x2a9443983950e6a 0x22c44128ac90f16 0x43c08088b31152) (w 0x1c8c3f08b930e5a 0x18c02d82a11b6a 0x1cbc3b5885b0832 0x17c263425f8c8a))))) (q (q (q (q (w 0x19cc5b5485b858e 0x18c12f86e900b6 0x1cb450888a884bf 0xb52465c4190cb6) (w 0x2e62502c4191816 0x353c2d580ad01ae 0x21cc23683271a36 0x21a446288c3104a)) (q (w 0x1dcc39a8b910ff6 0x92c317800f0eee 0x2a5456983950e5a 0x3f4087810102ba) (w 0x1c8c02e8a6b0016 0x240420c805b0afa 0x281452c8a37140e 0x232c16a400b83fe))) (q (q (w 0x28840c2810f0202 0x281c51b83010016 0x1cbc12f890114c6 0x311437f400b8c8a) (w 0x27ac3b5869f0a72 0x1cb445787dd0e5e 0x279c3fe89e50cb6 0xa5c6da89db0e46)) (q (w 0x191400589e913c6 0x16a005c06300b6 0x576005800f8672 0x97e1ea81e306fd) (w 0x265455c86ad16ad 0x1d641c0847d0886 0x273c2068c0b14e6 0x1c7c53a830104be)))) (q (q (q (w 0x5741ea872314d6 0x2e031805b0016 0x26120aec1890a11 0x231c16ac3750da2) (w 0x221c0c888b504e2 0xa4c15e83f7195a 0x252c4c689c707ea 0x278420b84150802)) (q (w 0x134c4f1437f87fe 0x1f846168ba68703 0x16c14b81ff0e3a 0x2bb465944d38226) (w 0x198439688a91536 0x134e26989eb13b6 0x102e4dd840b127d 0xa5c1bf8db309a5))) (q (q (w 0x16c39783810016 0xdfe0318d5302aa 0x134e4f08401138d 0x2942317c401137d) (w 0x2e9a322c9e10832 0x1d409e82c70ca6 0x24941db837504e2 0x100458e89d3116a)) (q (w 0x1dde08981ff1b76 0x1ccc1ba809b1909 0x26ec4c088bf116a 0x1a142108241168a) (w 0x27b40b485b31806 0xffc02d838f0eee 0x2c32281131c92 0x242c6dd88948eef))))))) (q (q (q (q (q (q (w 0x281600c80110036 0x1dda508c40113a5 0xdfc14b8645140a 0x5a1bfc00b00b6) (w 0x644138837517c6 0xfdc4408777916a 0x37cc63282bd195a 0x10044a98995139e)) (q (w 0x27a472c8417082a 0xdfe02d83ff06fe 0x2e0a502cdb5148d 0x11b45708a2b83aa) (w 0xd841a7882510e6 0x1cb40c088b31162 0xf9450283bd0cc2 0x23c4514805b0542))) (q (q (w 0x2c0318d53149e 0x38cc1ca4a0583fe 0x6bc4128ac9038a 0x229c4598361069e) (w 0x1cb40c088f3021e 0x27dc51486611726 0x2aae0ff800b11e2 0xa845558db30779)) (q (w 0x293c523805b052e 0xef2555c00b138e 0xef63308a4b172a 0x16c1508bf10bde) (w 0x7fc0058a4f148e 0x291c32a83bc8bdf 0x281455543bd949e 0x354c1bf800b13c2)))) (q (q (q (w 0x33c72d4a0580c6 0xac66c846d0982 0x23a46a18b9308e2 0x44c02d82a103fe) (w 0x2a5441088731742 0x2d444038aaf176e 0x198406189e68057 0x278c4f58b930caa)) (q (w 0xa5c50281130056 0x18c6a9837f00b6 0x1ba46058a4e8187 0x193e5ca864f1496) (w 0xd0c41c8ab7058d 0x1cb40c082731162 0x17bc1de8539131a 0x192c25886e9149e))) (q (q (w 0x232c525866f1b62 0x28640c2810f0202 0x28a44fb88f10c9e 0x7fc0158a51148e) (w 0xa8414b80c31cd6 0xdfc005806300b6 0x293401589e88187 0xae005837f0186)) (q (w 0x22d413882d5002d 0x319465688a50322 0x272c15e829307ee 0x10044a78a671322) (w 0xffc20b8419082a 0x2e5450e40c393ca 0x2e4c32a866114c2 0x44c06187fd14ca))))) (q (q (q (q (w 0x298c52a8a49052e 0x2c031805b0056 0x297420689c88057 0x406007802a8187) (w 0x43e00c80111101 0x273a0c2c7551a65 0x29d4180840d04be 0x2ec408783ff030a)) (q (w 0x111c0c2425f87aa 0x16cc2da8a7512a6 0x2ec4087825f184a 0x2934531811307aa) (w 0x18c005802b0202 0x1524522400b80b6 0x219413888ff1156 0x26c0de8191031a))) (q (q (w 0xa4c45a821b06ea 0x256472e899b13aa 0x27bc20b84150802 0xae1ff85fd121e) (w 0x102c20b84011279 0x1d4c596838080c7 0x16c0aa872f0056 0x10641c0402b8016)) (q (w 0x98c163410193c6 0x37dc01f80e3091a 0x19040638a8906ea 0x1d3c01fc5cd0de2) (w 0xa5c2b9814f02a2 0x1742f6857b0ae2 0x1524225410f8af6 0x1d41ba819101d6)))) (q (q (q (w 0x249445a83f70142 0xffc4f6840113a6 0x26ea12fce511c92 0x1a1420c81431cca) (w 0x1bbc3788a8904be 0x19142f6838f0e9e 0x97e7248e51021e 0x26ea131ca1113d9)) (q (w 0xe3c13186850832 0x404656825e84c7 0x16c0aa802b1836 0x2cbc72c402b8016) (w 0xac53b8a590016 0x29c45768a268057 0x201c557871d1b6a 0xac38f8a5316a2))) (q (q (w 0x291a080ca5f00b6 0x295c32a871f1a3a 0x354c5968a5b0e3a 0x97e00587530056) (w 0x402180c71d14ad 0x12c442d410184be 0x1cd45ba82410c66 0x266c3398377072a)) (q (w 0x29ec5648aa51072 0x22cc45488b1151e 0x29c45a7865b1816 0x36cc5138723052e) (w 0x97e52f805b052e 0x5840f58e391081 0x13042fd80ed1a12 0x22ec5138cd11336)))))) (q (q (q (q (q (w 0x18b45388b950c7e 0x2edc39a848f0d22 0x194c5d08aaf117e 0x201c54a85bd0b5a) (w 0x44c5a88c3b1726 0x29f452f825f14a6 0xac5098a4313de 0x97e080805b052e)) (q (w 0x29721bfc6731975 0x25521c0c05b1002 0x2e4c4cb810b021e 0x17b43a7410f951e) (w 0x40439183810016 0x16c12f802b052e 0xfc12c8998877b 0x42c5648957072a))) (q (q (w 0x29bc3968b931166 0x1ba43f0800b00b6 0xfc3c4899284b3 0x42c55289510e6a) (w 0x16c3968b931152 0xfe37487e10016 0x96401f8c0b021d 0x5441de86e90fc2)) (q (w 0x15cc2b8805d029e 0xe042f6857b1b6a 0x16c14b802b0016 0xfe391825f0202) (w 0x1ba44c786a714b5 0x18b452b8ad11176 0x2edc39a848f0d22 0x201c54a8aaf117e)))) (q (q (q (w 0x291c0898b511726 0x1f82087c05b14ba 0x383c5c9425983ce 0x44c527438182aa) (w 0xe061c08b931816 0x2b440f38ac704b2 0x16c005810f1b66 0xef63308b9284b3)) (q (w 0x28945288a790226 0x1a9c45d89868817 0x2edc39a848f0d22 0x201c54a8aaf117e) (w 0x17be02d8a1916a2 0x130c0ad86fb08e1 0x1a4431f848f098e 0x20e41ca87350482))) (q (q (w 0x22c44128ac9154a 0x1cb45c988b31152 0x16c33785ef0cc2 0x130461681608bdf) (w 0x201c5d08aaf176e 0x288c0898b511726 0x36c425885ef149e 0xe022f7c05b052e)) (q (w 0x1ba420585ef0fc2 0xa5c0878db304b2 0xef44f5410f80b6 0x2bb44f38ad10dd2) (w 0x201c6d98aaf13b6 0x27844f1811316a2 0x40412f803f021e 0xfe015805b052e))))) (q (q (q (q (w 0x22d2080c7530e89 0xb0438d410f9b1e 0x123c348863f09ba 0x187c2d385650e72) (w 0x1d5c33c85810a9a 0x1a9c6d48a730972 0x9cc13389951102 0x123c348863f04f2)) (q (w 0x2abc45f8bb70e6a 0x2e4c4038a950ca6 0x1c8c526811316a2 0xac02d871d14ea) (w 0x2c53b8a590bda 0x30344a94259807e 0x18d407e810b091e 0x22fc5648aeb072e))) (q (q (w 0x29fc5fa869f118a 0x964535802b14e6 0x15c425c871f14ea 0x29dc52c85ed0af6) (w 0x183212fc03f0016 0x15341b7861f0b86 0x54412f87570cf6 0x15c402e85730972)) (q (w 0x29642f6805b0af6 0x97e01f800b14ee 0x29d45c9862d0e69 0x2abc45f8bb7165e) (w 0x44c5a88807152a 0x964535825f149a 0xac01f8a5914ee 0x16c239802b8016)))) (q (q (q (w 0x3e007802a807f 0x1d6c0078b2d14b1 0x2e005802b007e 0x2a007c5f30e91) (w 0x84c45a400b878a 0x246a015c99b13aa 0x197c5a5403f963e 0x29bc51282550922)) (q (w 0xf6461f405b94a2 0x105c0fc8c4884b3 0x99e1ae8a9684bf 0x289213cc80d0e69) (w 0xb064b38a1f0f8e 0x31a1c0c05b12f1 0x524063407f80fe 0x78c1d783b1053a))) (q (q (w 0x29b45a18a22877b 0x12445a5440b949e 0xccc6e4447384aa 0xd40838ce089bb) (w 0x1d2a01ac397072a 0x10643e2439783c6 0x17be00b889e8acb 0x8122fdc29b0c99)) (q (w 0x1e8457187d30b5e 0x8c419781c90d4a 0x22fc1568d750e6a 0x2a5403487871042) (w 0xe543f68c49100a 0x10641ae83bb0016 0x8c469488408c1b 0x724648877a8c83)))))))) (q (q (q (q (q (q (q (w 0x2c6248d73019a 0x208440287dd0f0e 0x1fb45a58395152a 0x33632c835d0776) (w 0x4ee1be82130275 0x7143ce835b1b79 0x175c630464f9992 0xe5e1ec83968cbf)) (q (w 0x21aa342c2e50ee9 0x1d2e00b801f0042 0x1edc2b183930c75 0x84c063477b9536) (w 0x1f4e00f889e8f8b 0x1fb639b85ad0c81 0x34b2400c5f30e89 0x9545a148078ce6))) (q (q (w 0x87c10780c6901b 0x22ae28b85da90b7 0x1ec245dc5f30e9d 0xa5c1f048cb953e) (w 0xdc42fb874c87c3 0x2ecc49a48e98906 0x1322502ca5f0016 0x2a5c02f833300aa)) (q (w 0x20e43ee81731aea 0x3f40f78201104a 0x237c45988b1115e 0x289c5a485391726) (w 0x1c7460d8a7d140a 0x2c49a8a5f0296 0x198c4f7835d077e 0x2a946c387ec9423)))) (q (q (q (w 0x1cb45c988a9020e 0x289c306872314a6 0x1c7460d8a7d140a 0x290c509890d1422) (w 0x183633189ef077e 0x1fbc0b9805f1829 0x1cb43b488b301fa 0x2c49a8a5f0296)) (q (w 0x2ecc5134a058cc6 0x18345028a709423 0x18364f783bf06ba 0x281660d8d8114f9) (w 0x1c7450fc80d14e1 0x22a43db8aa5140a 0x294c5138a69151f 0x15fc2c285830e5a))) (q (q (w 0x9644bd86630c1a 0x2c49a8a5f0296 0x25ea306c9ef077e 0x1c8c5294a9f84b2) (w 0x2ade41388209557 0x157255cc6671b8d 0x2d144cd83951792 0x231445f8a311592)) (q (w 0x1c8c5298a050b66 0x27bc1df8c1b14fa 0x38fa563c66b0e3a 0x1cdc5e9805f0ab6) (w 0x3f4552883902e6 0x1cb45c988a91162 0x2c49a8a5f0296 0x1c7460d8a7d1556))))) (q (q (q (q (w 0x2b1c53485990cce 0x52c335825912f6 0xefc005893514be 0x16663068a7b13de) (w 0x289c4cd813b1169 0x21e45a1841513aa 0x2b243db8959072a 0x1da445988a9022a)) (q (w 0x24d438f8a530e5a 0x19741df890f0016 0x371a43cca7104aa 0x306c1ca8a8d1152) (w 0xefc32e825510f2 0x52c54f89ef14e2 0x21e6005893514be 0x29ea555cdf31b89))) (q (q (w 0x16662cc860d10f2 0x1cb2306c14b04b1 0x289c5348667151e 0x15fc2c2858314a6) (w 0xefc306897b0b32 0x297c005893513de 0x2c62e89348b33 0x48448383b28c1b)) (q (w 0x31ea090ca5f0296 0x18342cc47618ec2 0x1836619872c8b33 0xf0c20689078b66) (w 0x1c7460d4a8f8cce 0x2b2e4f783c311be 0x4860b6812d0241 0x7945638acb14f5)))) (q (q (q (w 0xaa096ca690b32 0x31244ac84150802 0x95453d835d04be 0x29a40968a7110f2) (w 0x794487800b126a 0xae4f783c30b32 0x294c08a8631038d 0x85c4ac83c30e46)) (q (w 0x2c49a85990056 0x184c0908568825b 0x48652f814b0ae6 0x48452984911421) (w 0x197412a8b4b091e 0xac60e812d14e2 0x1664005893514be 0xa741da402b8786))) (q (q (w 0x2812090c3d710b6 0x371c4548aa50e3a 0x27bc2c28a270cce 0x15fc529858314d2) (w 0x52c2cc81210056 0x2c49a890f14be 0x371c45487b7143e 0x16145298a270cce)) (q (w 0x4844f7802b0afe 0x243c52f814b0b32 0x52c54f800b126a 0xae005893514be) (w 0x33243f180350f39 0x4b61e18401038a 0x12c07481ad0a41 0x5c36784ad175a)))))) (q (q (q (q (q (w 0x10dc66183f70322 0x93402f8095122a 0xac4063889f0482 0xa2414e829b055a) (w 0x32b41d7861b029e 0x1fbc09689190762 0x22cc0d788251592 0x2a1c3968911114e)) (q (w 0x248c1e1835d0cc6 0x2c49488c9123a 0x34c42b783b081d3 0x249c07489310dd2) (w 0x24a4015892b0e46 0x1c8c493416d8016 0x163c0b641ad8016 0x71600589290056))) (q (q (w 0x136c0638077113d 0x2e54361829d0536 0x53c02c84b50cda 0x1c7401f41c782a2) (w 0x35403484c8876b 0x20c43e884b3040a 0xd46bf80d58392 0x20e45c988df1ae6)) (q (w 0x22cc45888251592 0x7140e389211692 0x232448e83c30cc6 0x5b42fe800b1252) (w 0x351449841c58ab2 0x5b40d683b5038a 0xe3c1f1891b0056 0x5b600589290542)))) (q (q (q (w 0x354c1d78b771261 0x2b243f78395007e 0xf8c48d83c30056 0x6b600582a1071e) (w 0x22cc32e83c30e59 0x24b41508cbd035a 0x29720b6c00b02da 0x19120e2c4190e3a)) (q (w 0x1545cd41c791e6 0x2a5c0b9833300be 0x7940f782011ae6 0x209441c87dd01fa) (w 0x22c44578b930302 0xd743318dc71166 0x14d426144ad8786 0x6dc247856f8e2a))) (q (q (w 0x9044c68691195e 0x19ac1ca8abd0e6a 0x2b2455288390dd2 0x22cc45488b1149e) (w 0x17dc3338dc7095a 0x2f4c2b98a190962 0x1c74528805d1a6e 0x1c8c524814b038e)) (q (w 0x5b41e1802b1636 0x1c8c4f041c78c56 0x7144f141c7838e 0x198c6578a5a838b) (w 0x1cb4120848f0ca6 0x2d1456983950aba 0x231445f898f1592 0x29742d98d811462))))) (q (q (q (q (w 0xf0c52a81c50e3a 0x1cc10981728b1f 0x24942ccc8b5024a 0x98c7248e511216) (w 0x52c20c871d0c27 0x18c60b681c70b1e 0x35cc679834100a5 0x20943f787dd00be)) (q (w 0x22cc45780fd02e6 0x2e4c0f281ef0402 0xd7433188df0e5a 0xcbc6f340538786) (w 0x35cc01a83410562 0x209456487ef00be 0x79445980fd02e6 0x198c46f872d1726))) (q (q (w 0x1c52197c3c306ba 0x6dc362817301c6 0x3f44c381e5018e 0x30945188adf053a) (w 0x289437485b30c96 0xac329866717f6 0x261445a40e38786 0x18740db864f13a6)) (q (w 0x28fc53c89570ee6 0x28544cc8a0f1212 0x2af46c08241048a 0x20945648aa5072a) (w 0x45c08a8107035e 0x2e4c45388b31152 0x178c2fb80e30e5a 0xf0c029805d0ae6)))) (q (q (q (w 0x34dc38e814b0c56 0x6dc2b740e38056 0x26442ad86910bee 0x2af439b87350ae6) (w 0x12c45648aa51072 0x22cc45488b116fe 0x2e4c374866b1a62 0xcbc3338a650e5a)) (q (w 0x28744ff88f914ce 0x18c438e8d3701c6 0x5b41e1802b0296 0x2b0a071c1c70b1e) (w 0x22a46568a9b0a62 0x392472880790e5a 0xf0c38e89ed04c6 0x5b469b89db0cce))) (q (q (w 0x1c7448389ec82e7 0x34dc4ed866702e6 0x71c2c780e313ca 0x2b0a071c16d0786) (w 0x4a42eb8173995a 0x10044a6898f1392 0x2fb20e3c417082a 0x197c4a6825f06ba)) (q (w 0xac0e38b4b091e 0x71e12a865d0786 0xf0c0e38e7714b9 0x71e12a865d14aa) (w 0x64412fc5d9002d 0xaf4442832f9586 0x37cc6328cad07ee 0x10544e48a5d131e))))))) (q (q (q (q (q (q (w 0xe545af83ff0832 0x454459894d1592 0x291c3b4872d01fa 0x295c32e8255038e) (w 0x71e071816d0786 0x2b0a298c71f1431 0x134c4c6876901fa 0xf0c38f8a4b182e)) (q (w 0xa241db44d387fe 0x134c4a88b550adf 0x99c33e86db16fe 0xf0c15086f506ba) (w 0x1f7445987ef0296 0xa9c2988dc7115e 0x105c20a84011a6e 0x32fc269453182da))) (q (q (w 0x100429885c10296 0x5b420b802b082a 0x134c38f8a4889a7 0x371a269c1c701c6) (w 0x1c7c298ca4b0c4e 0x134c69b82a70786 0x134e0e380e302da 0x4a46328e371585)) (q (w 0x39241318e511216 0xffc20c84170c8a 0x37f47418a4e8b83 0x12d46b48a4b14a2) (w 0xb022ebc3c30056 0xb061e182a1095a 0x1ac407782dd1399 0x23f4501811b1586)))) (q (q (q (w 0x169c2d585b71466 0x9546078253048a 0xe5455e87350e6e 0x22a40d78ac9154a) (w 0x2e4c1ce88a71166 0x2c094805d1b8e 0x52c16082a70786 0xf0c298405d833a)) (q (w 0x35f41ce42c1854e 0x15cc24f85e303f2 0xa842eb82c100ba 0x298202ec14b0786) (w 0xa8402e89d9187a 0x5b426985c10786 0x21aa02ec1c701c6 0x37cc65682bd0b32))) (q (q (w 0x288a16ec993139a 0xedc6a982891b7e 0x1edc16e82551686 0x1cb445988a90fde) (w 0xf0c0158d37054e 0x100420a83ff0296 0x1fbc6df8954873b 0x22cc32e8d530512)) (q (w 0x2dbc4a888d7076e 0x12b620b83c30542 0xe760a5802b073a 0x2b241ca8e830475) (w 0x12d4740872d1166 0xf0c150802b071e 0x235c22782dc8477 0x1dcc30e864f022a))))) (q (q (q (q (w 0x91451988fd1406 0xe5455e8255181e 0x22cc0d788251592 0x1cb408b8107114e) (w 0x14c11d82a71726 0xb760a583c30542 0x1b7474180cd14c9 0x2d2c2488499143a)) (q (w 0x28bc47c8a6104aa 0xac1ce82dd13b2 0x38c0b683c30542 0x184a16ec05d038e) (w 0x2a4c6c0439d8832 0xa9c483805a89a7 0x15641e180530476 0x1b7474140538296))) (q (q (w 0x2d2c248805b943a 0x29843e3825514ca 0xe7402989d914ce 0xf0c150802b0296) (w 0x1740e380e302da 0x1bec644405385ba 0x156c303860503ca 0x1edc3bd88730c6e)) (q (w 0x22a445880fd0fde 0x27ac39687691166 0x12d427a85e31d06 0x278c0a583c30056) (w 0x279c12a865d02da 0x17602989e501c6 0x12443bd88a91691 0x1c7c4f0805d13b6)))) (q (q (q (w 0x14c4f3865d0786 0x19741e187c301c6 0x38c02989e704aa 0xaf42cc889480bb) (w 0x98c7288df3195a 0x1743e183ff1c92 0x279c0a5865d04aa 0xf0c071805313c6)) (q (w 0x1b44116405382da 0x174c6dc8e230c32 0x1d4c4a6898f1392 0x10542008b0d00bb) (w 0x13a2071c02b082e 0x124424c8a1b019a 0x295c32e82551696 0x28b438f8a470e3a))) (q (q (w 0x1cbc1e1802b11ea 0x2c340b6805301c6 0x336029816d0056 0x38e52b865d1879) (w 0x71e20c83c30e46 0x296c1ae86630559 0xa2414e88090eae 0x1c1211dcb7f0c96)) (q (w 0x198c6b98c490ede 0x1b6c3748a5b06ba 0x1f743c388f50056 0xe5454a8821100a) (w 0x19b411d42dd8786 0x8ec5a48a1a8477 0x1cdc2d385bd05ba 0x2a343c388bf1152)))))) (q (q (q (q (q (w 0xac1ca8805152a 0xf0c1cd84190bfa 0x51408e8b268477 0x18fc25484cf091a) (w 0x1bbc4fa86bd10a6 0x17ac31042dd8cda 0x1b3c5fc822d0a6a 0x63c44244cf8d22)) (q (w 0x1334326829b0b4a 0x12a411685eb0c42 0x198c267863f0946 0x85c15d8a5b06ba) (w 0x8b215dc2dd0cda 0xb7415d85c50ba2 0x2a943b987ec8577 0x1cb45c988a9020e))) (q (q (w 0xaec50d8bf70cce 0x9341298245131e 0x23d4015823b0482 0x85c20c89fb145a) (w 0x71c523839b129a 0x20bc50d423b8786 0x2a8424887570d22 0x37f41ca8b4b14b6)) (q (w 0x8ec52b865d04aa 0x297420c81c7148e 0xe720e3c3c30056 0x2c340e3423b8296) (w 0x5b406680530056 0x33458689e2819b 0x14e015816d00a6 0x5c066c5d91855)))) (q (q (q (w 0x22140c880fd116a 0xfdc3b482bd195a 0x272452b8c651be6 0x10040e2894d131e) (w 0xf0c1ff8417082a 0x5b6005892913c6 0xf0c0b6871d01c5 0x1cdc26e826682db)) (q (w 0x1f7434a86a51ae6 0x7bc1008825154a 0x22cc45488af17f2 0x1cb429c835d11be) (w 0x162c50d8bf70cce 0xf0c015858f148e 0x23d4005892900a6 0x106452a89fb145a))) (q (q (w 0x38c4f1816d14ba 0xf0c0b68a5d0832 0x17452e40e393c6 0x106420b84150802) (w 0x199c1e1847280bb 0x35cc01a80d482db 0x4544128ac91072 0x2d245c988b31162)) (q (w 0x5b452b8bf711be 0x291c50d866700ba 0x38c2fe85890b1a 0x278c49488f513f6) (w 0x14c1e1802b0016 0x32f40d688b280bb 0x1b44726872d125a 0x24c400b86430cc6))))) (q (q (q (q (w 0xebc44f81910e9e 0xfdc0a7856d1aa6 0x24641d88c650362 0xf8c01f8911122a) (w 0xf0c150800b071e 0xac1ff805d00a6 0x3562008415082e 0x1fbc1ae856f0559)) (q (w 0x1614153872d1166 0x1740a583c300a6 0x354c20540e381aa 0x1edc2bf802b01c6) (w 0x1c74153872d1152 0x17402980d50b0a 0x5bc56140e38786 0xec42d3816f995a))) (q (q (w 0xe4c52589cd0ac2 0x12b40718255181e 0x15fc200802b0296 0xa9c39688a91536) (w 0x14c06a85850e3a 0x12a071c3c300ba 0x30ac28985170612 0x1cc0508125002e)) (q (w 0x249445a81890322 0x242c1fa8c6507ee 0x38c1318e511c92 0x3561ff841901aa) (w 0x32f432e81ad1a7d 0xf0c150800b125a 0x32b4197886a81c7 0x31940d883f7057a)))) (q (q (q (w 0x361c227864f139a 0x4540838035093e 0x23f45018a611496 0xe5412a8c0f1466) (w 0x22cc0d788251592 0x2e4c39680fd114e 0x38c2bf8585054e 0x17402983c30542)) (q (w 0x28720d6c71d01aa 0x15fc2c28a4902da 0x5b6005892b14c2 0x3a425a8e831261) (w 0x24ac39189270b26 0xac005838f07c6 0x3a602e80530542 0x99c11881ef10a1))) (q (q (w 0xf0c46f8d730fc6 0x22a455288b3104a 0x199c6e388af0fba 0x2b0c1f789c6838b) (w 0x1ba4335868316fe 0x3bc0e28a4f0d62 0x46c2d385ab0b6e 0x94c122898d1296)) (q (w 0x2af461087350e6e 0x6bc5648aa5072a 0x229c45988a901fa 0x28643338dc71726) (w 0x294451489f711e2 0xf0c015800b1492 0xccc5c1411b8c56 0x2424512812d04ce))))))))) (q (q (q (q (q (q (q (q (w 0x1f746c08cf3141e 0x35cc0d78ac9154a 0x229c45988a9115e 0x1cb455b81ef0402) (w 0xf0c1ae866311be 0x71e2b5874e838b 0x194c5fd8b030dd2 0x91602e80530056)) (q (w 0x29e437481c71a61 0x1cb44548aa51b02 0xf0c01581c5048a 0x1742bf85850236) (w 0x14c06a81ad01d2 0x130c5a98540838b 0x16b42ad86410966 0x361c418884b0a1a))) (q (q (w 0xe5401a87350e6e 0x41c5648aa51072 0x2e4c45988a91162 0x287433380359692) (w 0x28bc4ff88f914ce 0x15fc2c2811b038a 0x17402983c301d2 0xb02074c1ad01aa)) (q (w 0x16141c082a7120e 0x3a40b680e30afe 0xf0c15080d5035a 0x279a06ac05d00a6) (w 0x22a43db871d101a 0x15fc4f083c31692 0x2c48d858513b6 0x38e06a805d00a6)))) (q (q (q (w 0x26ec4c0816f0761 0xe6c5478a31127e 0x38c4f680790b66 0x16140a589e113b6) (w 0x35448d89e50afe 0x17402983c30016 0xfc01a893281ab 0x249c4908667165e)) (q (w 0x1604491891d1192 0x3542fe85830af6 0xac005805300ba 0x1ec418040358786) (w 0x263c55e8805153a 0x78c69983ff088a 0x2c51e892907ae 0xac01a87550786))) (q (q (w 0x5c01087d280a7 0x35604e81c080bb 0x35fc488851d0bb2 0x24b4063876901fa) (w 0x17438f871d195a 0x32743a4800f0bee 0x1d546ae83c30016 0x3e029802b006a)) (q (w 0xf5c071c1e30309 0xd41ff800f01d3 0x2e54490411b8056 0x1ec454b8289125a) (w 0x1e1c54e87dd055a 0x9341aa8abd100a 0x24c436d89150cc6 0x3c35a8747088a))))) (q (q (q (q (w 0x1d541e1800b1256 0x46c029802b006a 0x3c62d8034801f 0xdb4493400f80a6) (w 0x22d428e8b090286 0x32b402e8189113e 0x37cc66182bd167a 0x244448a891f18b2)) (q (w 0x103421184211232 0x249a029c45d07fe 0x24b408dc723120e 0x1ad449886630f8e) (w 0x24cc029892b0786 0x2c0158035001e 0x263c10a896480a7 0x30c2118421129a))) (q (q (w 0x3c62d80c394ba 0xd402983d703c6 0x1f1c3918a568287 0x50c01a802b147a) (w 0x5b61e1800f14ba 0x198c0b68907148d 0xd41e1802b147a 0x3c52e8a550286)) (q (w 0x3e029803518b6 0x30c23f814b0241 0x14e1eb81e307fe 0xffc1ca88cb131d) (w 0x88407482550ec2 0x296c4948a5707ae 0xf0c00586b5165a 0x3c015871d0eb6)))) (q (q (q (w 0x2d5c55e40c3806a 0x291c1cd8d9f0d4e 0x296c3e38a570e46 0x11fc02983c314ba) (w 0x31541eb82210d6a 0x2c00780c30eb6 0x1d6c59680350056 0x3e01a802b001e)) (q (w 0x32b42848777113d 0x24641498cc3057a 0x10542008911122a 0x1b201ac3ff082e) (w 0x130c26584b31aee 0x124429c84c480a7 0x1e340368db51242 0x92c3bf876d106a))) (q (q (w 0x2b2441c87e3072a 0x22c408b8107104a 0x19543968b931166 0x1c7c493871d125a) (w 0xac6a98931006a 0x24ac49488c9123a 0xefc005800f1226 0xd419c891a806b)) (q (w 0xd6007800b1226 0x30e0078d5512dd 0x33464040e9806a 0x21840c888b5024a) (w 0x330c15e8509195a 0x100449b895b12be 0x3361ff8417082a 0x14c248871f12d9)))))) (q (q (q (q (q (w 0x20e412d80cd0fc6 0x22a445888250f6e 0x259c29c872d1166 0x1c744b986551a6e) (w 0x25844bb8971077e 0x2c12c8d5315f2 0x3a40a5800f0056 0x316c4b74053806a)) (q (w 0x78c42d848307c2 0x14c3aa83d71aba 0xd6015800f006a 0x14e00580c31251) (w 0x1c8c5528d8112d9 0x302c39689731152 0x178c2aa40c38cc2 0x157439684bf0c0a))) (q (q (w 0x230c5a28ad310e6 0x25b46c085b3117e 0x25dc0a587231a62 0x106469b89670186) (w 0xac0058913077e 0x2d4c03640c3801e 0x36943198791098e 0x20e41ca825b0e6a)) (q (w 0x12c456487b7154a 0x35a445988a91162 0x159432d896d0e5a 0x34dc4b380c312e6) (w 0x258c4b4800b1226 0x30e20c83bf001e 0x52c061839112c1 0x2c489897912e2)))) (q (q (q (w 0x30e0298035001e 0x1ba449886610235 0xac5ca8ad11242 0xd400589331256) (w 0x1ff449840cd877e 0xefc066892d1816 0x2c499891b007e 0xa5c02980350056)) (q (w 0xf641d940358186 0xa5c02980350296 0x30c14b80d30186 0x30e0c680fa806b) (w 0x160c2b940cd828e 0x244c5b3896e81a7 0xd4007802b0016 0x19043c8806c81d3))) (q (q (w 0x156c2d684c716a6 0x22c455288390e6e 0x2e4c39681171152 0x1c744998723124e) (w 0x3c1da8db10962 0x19841df891d1246 0xa5c0298db31242 0x3e005891b01d2)) (q (w 0xd40298b2f0055 0x24cc01f8c0a80db 0xefc007892d00da 0x1d22007c00b1236) (w 0x3c498403f8eb6 0x17b401f8d450016 0x3e015803500a6 0x17b4007814b01a5))))) (q (q (q (q (w 0x3e01a802b00a6 0x37cc45a80c1053d 0xa24156824d132a 0x4b44e783b7195a) (w 0x6bc4128ac90fde 0x1cb44a988a71166 0x28dc5038901150e 0x2964005892f0296)) (q (w 0x25d4331835d077e 0x37f43c2402b801e 0xac526872314d6 0xae0078975077e) (w 0x9042478653195d 0x2b4c1ca855d0e5a 0x22fc4ca8ac9168a 0x16cc6c08a31118a))) (q (q (w 0x296438e8a750476 0x25d41df800b125e 0x1c8c526802b14e6 0x3602015c00f13d2) (w 0x2a9438e8a751cb2 0x16145108b491152 0x29643918a4d0056 0x25d41df800b125e)) (q (w 0x360a015c00f13d2 0x308439b89530b4e 0x2d2c54a848f117e 0x1c7c53a823b072a) (w 0x29642bf8d690972 0x27a41df800b125e 0x29ac32e838f1bf2 0xd600789750056)))) (q (q (q (w 0x37cc1db82df053d 0x10544e783f5132a 0x2b241ca8b5f07fe 0x1cb408a88b312a6) (w 0x197401a8a4d0ed2 0x25d40158a6b1bf2 0x2c497814b071e 0x3c4f483bf14b2)) (q (w 0x52c1ec83b08057 0x2964005892f0056 0x24bc0a58391001e 0xae0078a590016) (w 0x24bc01acb6714b1 0x298c53b800b007f 0x26e4005c00f0056 0xf402484d6801f))) (q (q (w 0x14e655895c8057 0x1b647b8263136d 0x1244069ca9b0ab9 0x41e317888a81d3) (w 0x2c8c4ce840312f9 0x257420c8978822b 0x26dc20e897c822f 0xf244ae411b963a)) (q (w 0x2844434121877e 0x50e6488b82825b 0x181c28185a9107d 0x5be1ff83a882db) (w 0x6161e4835108e1 0x6b60fc841f1af9 0xa7a0e2c27b1149 0x71e1db83f50676))))))) (q (q (q (q (q (q (w 0x267211dc4171271 0x8f41fa424580c6 0x15c03f424d876e 0x1fe12681c680af) (w 0x3702129c5c904bd 0xfd41d782598676 0x97e0db831e84b7 0x8243e242638d8a)) (q (w 0x1f410981708527 0x288432d8a6a82e3 0xb0643988b08577 0xb7613282751129) (w 0xc06092811d1149 0xcbe13282751149 0xce620284011275 0xd9c1b6c375018d))) (q (q (w 0x61620d81848703 0x2662122c4050489 0x10e44be43938862 0xe6e32982cc872b) (w 0x5de08f814502ed 0x6e402585a11155 0x2c121cec0a10382 0x7bc71043b386a2)) (q (w 0x33608e80cc876b 0x29e21f0cd410d65 0xa04440440b99ba 0x9ec435428184da) (w 0x1066686806e881b 0xfee0c683fb003d 0x108e226844f12f9 0x2cda226c12b1919)))) (q (q (q (w 0x14141f04473889e 0x2664203897e87c3 0x7e420f846c893f 0x7160e283a88947) (w 0x27e2254c0d70c15 0x12b632b86a30a72 0x12a262c0fd0751 0x25c02544cd894a)) (q (w 0x13760938d8c899f 0x13a60b28ab108dd 0x143630e878f00e1 0x182a037c06f0681) (w 0xd8a298c5b10a6e 0x17246f043639516 0x18603081648a6f 0x26122b2c54b0e29))) (q (q (w 0x386a2b5c8b506fa 0x1b1c3a0456d9a12 0x1b522bfc5d90adf 0x2044423458b8b92) (w 0x23ac0b2458f884e 0x6822ccc55b0932 0x170620d84710f92 0x37cc091813110c1)) (q (w 0x8a2ebc93712b6 0x338a309c1230262 0x4c4450462790e6 0x255c21983a88c5f) (w 0x228407e810d04ea 0x2ec409e814f179e 0x15ca318c3d10762 0x9fc1314641829e))))) (q (q (q (q (w 0x186088806084c7 0x25444c98df31b25 0x193e25285208c9b 0x58c32fc0510f69) (w 0x1b0e1e889788d7b 0x1702317c62f12ad 0x17060ff810d0b6a 0x64445a82d515f9)) (q (w 0xb561fb8c6511b6 0xec2367c1fb0f39 0x13dc0cc46dd828a 0xfdc1fa8149047a) (w 0x49c09583b1075e 0x1d8636e81e30752 0x256c13d826910c1 0x99413a885e8ed3))) (q (q (w 0x24523b4c76904de 0xe4a3b6c9190862 0x13ec6544393886a 0x1dbe632860e89f7) (w 0x13123bbc5ad0e6d 0x107c562477b8482 0x1e1613784dc8eff 0x27ca3c3c2651141)) (q (w 0x362406347b586b2 0x3ea3e1c67b06de 0xb1207dc14d030e 0x19ec1b787c3052a) (w 0x61e2e881c0829b 0x2a9c3bf47c5802e 0x1f4657f815e8f93 0x1f4e032806b1779)))) (q (q (q (w 0x222a3f6cdd10895 0x7040dd80a1031a 0x33b43e947fd9be6 0x18d2402c04f02b6) (w 0x2840114809890e 0x20360dd81c1031a 0x18be4ab81230c5d 0x2892417c3411935)) (q (w 0x1f443bf483596e2 0x1d023e8c1f3021a 0x1d02428c5d3089e 0x336a2e7c5cf0da2) (w 0x1b3a341c63b0d06 0x195c31a46cf83d6 0x1c42429c4910caf 0x171436a48798d22))) (q (q (w 0x71c6c28b388dab 0x16f43558732838f 0x23261a08c869157 0x2032465c07102c5) (w 0x17445dc480d9be6 0x37cc632862f0fda 0x245a46bc9570866 0xf7c3c2476d8eda)) (q (w 0x1c945d88da08f0b 0x10c413783d10752 0x7ec1b0846e91e7 0x328c2cb82d8920f) (w 0x7cc086815e8b2f 0x258e0fb8470923b 0x259602c8151018d 0x1c0438285050a79)))))) (q (q (q (q (q (w 0x25a633182b08a7b 0xe52127c24f139d 0x1f41614395886a 0x25fe33189128587) (w 0x1b236cc6c90db1 0x1124717406d88ba 0x281620f8c2093f3 0xfea508c57d16c1)) (q (w 0x67412243fb886e 0x5de1e98176848b 0x14da50ac3d30db9 0x4413145378876) (w 0x1d861e9876084c7 0xf82001c2a10005 0x10dc3fe43e18a4a 0x203621b880c8ffb))) (q (q (w 0x23a20f1c1e31179 0x13c3e948bd8eb2 0x5b666c816c8fa7 0xc2216ac44f05a9) (w 0x10742b64309817e 0x91622e82448adb 0x237a1e2c3c515dd 0x1a7c6f248df8792)) (q (w 0x1f4e29287d291d3 0xc2216ac72105a9 0xd1c2b6430989e2 0x26940a584f4868f) (w 0x24e22b6c9ad1366 0x30d250cc43b0872 0x18c49d4a1b8caa 0x287e3518cce80c7)))) (q (q (q (w 0x12e2061c14f0185 0xf441d844b98b02 0x28f61e88be09463 0x72e0e580f10cbd) (w 0xb5616a82711115 0x2262543c297076d 0x9d43c348998fd6 0x214636488508f0f)) (q (w 0x258a545c5d1002d 0x2a745a1496386b6 0x18cc2634a8d8482 0x2a3e6b58998898f) (w 0x70238dc6cb0e35 0x16cc56f4a938266 0x1e6c4248540952b 0x2a7e2d681b2953b))) (q (q (w 0x1e2c3f7869702c1 0x1abc34e884682c3 0x3c6078815e8d2f 0x2a8621984311271) (w 0x2a8449d843712f9 0x2ac600589aa954f 0x2f1a3c1c10d0f05 0x10cc4a64abd87a6)) (q (w 0x28f44af4ac39392 0x20c58b4ac5939e 0x2b1e51e8a4c8107 0x1b245808dd11271) (w 0x286650c8ddd0e82 0x26da565c5ad0ab9 0x12d44d64aed882e 0x21444be4aef9366))))) (q (q (q (q (w 0x1d2a428c75d1276 0x19ec0414af38ba2 0x1c946d1408387be 0x239441f467b88ba) (w 0x127c20e8b3491cb 0x2bb620f8aec893f 0x376a428c8511369 0x63401180110702)) (q (w 0x11ca1c0cdf30312 0x9ec12f4af98eba 0xfea12fc0110142 0x18d21fdcda7014e) (w 0x2b2e565863b194e 0x29406381951291 0x5324a4c011012e 0x174c57c414d87a2))) (q (q (w 0x7040538c8095f3 0x24dc4ad8dd11986 0x2c0e1e883a895ff 0xaf43c34b0584de) (w 0x25f2586c4330752 0x28f44ca4b0f8ffa 0x2c5e5508b15960a 0x234c45a4b1981fa)) (q (w 0x2062469c93712b6 0x304c22d81410efa 0x2c64469806506b6 0x1df608183e50192) (w 0x1cb240cc5bd1c61 0x22c44688b198cba 0x1c945d08a3d11fa 0x1df45c18cfd1202)))) (q (q (q (w 0x1d5c596477d87ca 0x26444cb898f1637 0x2a845828b1d9336 0x1a7c32a8634963f) (w 0xdae479836a9643 0x2c8434f855b0e75 0x1edc07e836b163e 0x86c57f4b1f954a)) (q (w 0x2a8449b88d312e2 0x1f645968a609643 0x2c8e3928a5714e2 0xa94155863b11be) (w 0x3f42d3855b1642 0x58c58f87b71b3a 0x1cb445988a90f16 0x2c8446f8b230cba))) (q (q (w 0x2c7e07e85a70b66 0x256c4b8876f1641 0x2b4c0b1872d0556 0x2b7c46288bf0f16) (w 0x2c5c5508b1f0e6e 0x1974591476f81fa 0x169c58fcb2111be 0x207c5528d810e6e)) (q (w 0x2c5c3b784710302 0x3f43be81d103aa 0x32458b88d28edf 0x304c6ad88f28efb) (w 0x13c46a88d1174e 0x1fe43be87a100a2 0x1de45c6836a809f 0x36745f787770b7a)))))))) (q (q (q (q (q (w 0x5943dd8a9b154a 0x8c4334436b819e 0x594423862d00ce 0x2a943de85bd0e6a) (w 0x20842438a9f0366 0x11c45988181103e 0x1212033c5d706d6 0x233409181311be6)) (q (w 0x4003800911aa 0x211402780670f42 0x116c40a88171036 0x2db2000c76f07ca) (w 0x23f2003c9f102fe 0x1445d3865d0e4a 0xf9400080071706 0x18b459140018ede))) (q (q (w 0x11c439a85630df2 0x2a6c5528c231042 0x57c5d387bb0f7a 0x63b7800103a2) (w 0x262ab84e10a7d 0x1cea027c5ad0fad 0x2e3457185bd0d56 0x2c5c58f40678eee)) (q (w 0x18b4392864c82ff 0x5fc07e81311662 0x360439a87370b4e 0x207c552818116de) (w 0xc9c238882115a6 0x1e82000c3cb0002 0x1eec67e8165019e 0x43422d88171b3a)))) (q (q (q (w 0x16fc045817f8b7e 0x22e1e587d103a2 0xc9c1b5c7c908e1 0x238a045c3cb0116) (w 0x157c06780270a16 0x1f345a28165034a 0x1dfc46288bf0f16 0x1f4402885bf021a)) (q (w 0x22c000402786d6 0x2394409400187ca 0x25ca028c45b1706 0x9241d4872507a2) (w 0xfd416782ff0482 0x255458d894e8117 0xf942198ac312b2 0x926048808a834b))) (q (q (w 0x210441e87730f2a 0x27ec58d8a0a85ff 0x1e22242c9ff1426 0x315c637464d8e4a) (w 0x1ab460c86ad0c9a 0x1dcc11788550e6a 0x6941fa84851082 0x40c0888d0905e2)) (q (w 0x1dbe2de85b30eee 0xbdc11b84930cd1 0x3cc2b1828d0d5a 0x1ee43dd8a9b0e6a) (w 0x220c3b7815f174e 0x13ac42382cf0fd2 0x1ddc0d2848507ea 0x7442de85b31a12))))) (q (q (q (w 0x16f402880b3039a 0x1cdc684877707ca 0x1dcc3cb824880a3 0x1a1c36f88931122) (w 0x2ce1fa82cf05fe 0x2a643d387eb0519 0x2cc34e82f70d2e 0x1432059c3f5059e)) (q (w 0x157428584c10116 0x121405985bd0d5e 0x338c01480fd0206 0x754027816302be) (w 0x2e0c21981cd03a2 0x21cc67e8b6f0e5a 0x1e2c3fa8b4515a6 0x22e446288bf1186))) (q (w 0xd641ab835100a2 0x57a014c00107ca 0x206c22d81d10ede 0x1ddc1f284850d2e) (w 0x1cdc6c086a719fa 0x208455287bd0e6a 0x40148471103e 0x53))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,254561286775778278231817815608456701542425),(1,8117522257818525302825),(3,2398346968101550194705),(4,866659581401112380290655043600),(5,53),(7,2080948),(11,128657491853445),(15,128657491853459),(16,128657491853475),(17,1080952980809744496),(19,1393912283874208536949307962291384909025222681),(20,17083318773900702968013222260445052084591769387033),(21,8560226109437932511365),(26,140203169423513),(28,128654404575399),(31,140203169423384),(41,6862999535716219199528),(42,39035750039568),(43,905319193217540233),(45,9408924972110693793864),(46,1053962173263577112),(48,84627943571740694122012677),(49,7084387492801674715164),(51,517249968955994447126829475691276783452166),(54,1135009372758876221),(55,402938189067800922036604726385014770630660),(56,9740205152083120300036),(60,995364242830393397),(63,1035931280938958998),(65,8892235966570518880409),(66,92369782481033),(67,8560190076241323565208),(68,900812294652502148),(70,742796666782169733297973993489),(71,25942680003081725013854013281011702741382419578886),(84,465517444485211665817465389188),(85,479174071629701361171314466984464421691408),(94,14942214005766452543494),(97,968376734759157907),(99,95668115996806),(102,968376734759198867),(105,229254349103172),(106,66498484090639526938181777),(108,66498742336049359281422377),(113,1148557006153941176),(116,1878056576125411401),(120,84626873552490330859929619),(125,87421711712403),(128,1148557009174143198),(131,56221692169610204904169533),(132,84626873593025476553809925),(135,71333523218762343954751622),(138,837768498280669245),(139,9297969753445880012840),(141,1135006073687121981),(144,98967321321529),(150,64079451742694310860136532),(156,66498742336053757865033852),(157,8892235962171398496401),(160,152834129715218),(161,33617838322724562584819472340093003545787228094470),(166,72845197038143491309551750),(169,963857191877664914),(174,139100771573917),(176,1072087508158700830000433758216),(180,37782510914144219571716116),(181,564532698138107373520033136656),(182,973127260261581627911116963872),(183,828761848245551165),(184,55616823408919120069165201),(185,8117409660680814141588),(186,105565465550912),(187,972877035583201416),(188,8154384221869138354346),(191,11418929429497183966837604027121335901669782954009),(192,3837215534296473141280),(193,425883413369146834369548369936),(194,11806208965891655467037),(195,68009641365157813406564492),(197,999920078253449373),(203,8080516166485946712196),(205,465521675725584822268471689356),(210,6973711532505848086556),(214,563003286044024861),(215,3383611),(216,103366643785891),(217,563000536660934676),(218,17114710111),(219,1085464828586475654),(226,4543725272290011680786977163198560),(227,4665484104003111759683314789925016),(229,351306061514465296),(237,1004400035360940166),(241,7932969249789632159904),(243,1148550412104376535),(248,84626873593023827017891857),(257,1582186419313723367543556622385158),(259,66497856833787026402869393),(276,1008911880453062808),(278,128657491935436),(280,1711436585461702716),(282,111225344855154133039439913),(283,1860009738398629923),(285,6346382558636177530924),(289,347128062100810513120981760993434669392017),(290,837768491099987997),(294,103366643703958),(295,968376182050201658),(297,1139539363417530501),(300,126455314186407),(301,1035931280939090088),(302,1338767792904755849467804898082820),(303,596758432495701573988391297157),(304,8707732492637753811089),(305,72846230087339015056490629),(307,111225344864155832655814697),(309,72846451448269549845381283),(316,37783101322573159686701104),(320,1035953820524650642),(321,1026919682631073957),(322,563009334029287480),(323,116556554731572),(327,161631296610338),(329,783714856385847430),(335,1035923583082487970),(339,125357748199465),(340,1053965472738410592),(349,126459139653737),(350,103366643654803),(352,3088737),(353,55617081717386495296479377),(356,8560118005452542083217),(357,140203236507823),(361,815240603533221972),(362,5131912673706610566786691219210292),(363,1153061708514549982),(364,31060032041904160412696564435997506873484902563856),(366,7084364968756828586048),(369,1531279404348022804),(375,128655344099495),(378,77077581298546858453958697),(380,99516272115740),(384,8264871014483444801632),(388,515045020690834944425465094277),(391,71636086715060426458071173),(392,131956697014313),(394,7140240110045289805714232455725072),(407,8264956589474239889504),(410,71636418769958504596865160),(412,810733699196231739),(416,89464347826477860678557704),(419,517249968732870609721648218416342255255558),(420,111225344864159682825412653),(425,1585320401322631191),(433,2271823009066154195719340926566406),(437,309510701893358855944174567453),(438,6530931123547442233478),(439,1085464828318040198),(440,1085473624947933318),(447,9408924972108949561510),(448,4868362669401356984623886083776624),(451,309514329408709984077557989401),(452,1080969475564863656),(453,8855234388183685071007),(454,1135039063399366828),(456,12953264278),(457,851283146057941036),(458,1139514622123343916),(459,11342651536),(461,6789194545579271716969),(462,343041848540524302536541294800240064397445),(469,69823915691448472776024249),(470,1153027620096876704),(473,96718677547956825762406441),(474,123616244075262640916799494),(478,127005942292624),(482,414377898519330841),(496,307042983687591156904517713964),(499,96718234826097956214775833),(500,1040450275608436883),(501,1035927430970384412),(502,815240603533221967),(505,14429913235),(509,66498963701488990584733843),(516,1135006073687089211),(517,76171181631359110674194464),(518,68915450218602001933156452),(524,402938189067800922036604726386664038072329),(529,1139514620110077996),(532,69217681669002059599462444),(549,1135035763589218428),(550,6936804533563640979589),(556,141303418986592),(569,9445872508950931677341),(570,468424944486121492),(571,105563384447033),(572,1139539363417579677),(578,7516979267),(581,887298196832829572),(582,109412279795844),(586,454910296507842580),(589,11953868503918762827780),(590,11953940561512800755716),(591,1135009372222005309),(593,96718677692073663508447261),(596,12986944727636202749969),(597,128658297274572),(598,111225344823623436009480237),(599,1026937276696404100),(601,2670663),(603,14362935495),(604,1035951623917723847),(605,15436792007),(610,846777897163456533),(611,812121612837171630009659727880),(614,61964864585039088589013125),(615,59243748473238045546578053),(617,1697925785505669180),(618,67405547480326508163293320),(622,6789217065776431997081),(625,12147523663),(628,3568500378591523195046537511979705503553101844),(629,14942340130748496445506),(630,869298635421351964),(631,923326993851793540),(634,8523395679932774949014),(635,986377388634980484),(636,1058434982672908420),(637,8670816494188376588434),(638,89070240825351),(641,1585320401457225760),(643,186922681606164),(644,139100771557530),(646,1460496911638618596537382763282436),(647,1153061709252796540),(654,869290396399935622),(655,1080992568060772464),(657,2877899262524307783696),(662,6004286520537031819954268152209416),(663,8265010643660253265948),(664,12987016787981436035104),(665,1076457628526428294),(667,9335038892430503157900),(670,7464758664006427647793953608433680),(671,12396716465226405969936),(672,12396716473473078755344),(673,4543804502870635766708869174321300),(682,1148544913472282774),(683,192420910940190),(690,72846562344937562689634449),(691,12544222866020157857812),(693,72846488337252447765635206),(694,8191327245212867690548),(695,9445872508950931939516),(699,999917878962077849),(703,9445872508949925167261),(709,1139532766213791901),(711,168797668089339633959954455854993203626012),(712,7084364944564082810944),(715,31060032041904991180193930008750158191016716435472),(716,209530101493944254376211976784746063499453823579267088),(718,99516003680280),(727,1711436583984922653),(732,12987016787980898795549),(736,1967604201008001366041118856396825),(743,9445872500153832145069),(747,56523960545025250742829084),(750,1135030266232471708),(751,9408924951217289167008),(752,9445602261634590810272),(755,201218077835310),(759,70730204146695338711990296),(764,1008928926708973726),(765,127558852591779),(774,563007134200463416),(775,8634089657919538003996),(777,8855252395984117997680),(780,140754602959067),(781,14429913247),(782,14499438098204019703812),(787,129661906276588252981370905),(791,9297974253752610160668),(792,3122447368146939191287044498849958487763910681),(798,107599010140684363212816420),(800,122060287959187),(802,9298113881829370470453),(806,1080963424760733741),(807,71334740861516989435314309),(811,13134590746619500109892),(815,2877899257575767162896),(827,8449577152597792981016),(829,9298190421031528144920),(833,495510279397994953927690667762144713728036),(834,9408902456312050704557),(836,1139541012483776624),(839,1085496718316232877),(845,13134563722822712401961),(848,65305546110558776927524043133746167844),(852,116560380067924),(856,2271899778577775274351287710793772),(858,140203907670209),(859,562996686625153049),(862,46524562019084328609541216470959259656),(864,1053962173800874068),(865,1135008823070654504),(870,27918139448),(871,118477608307068424572575750),(874,1013431976647418013),(875,140754603090155),(876,1085497816955330684),(878,12349284499),(880,109962370818149),(881,16175194347),(883,562999986905186364),(889,1080995317913796782),(901,13134644787616005070889),(909,77380144830929271703077037),(917,1715930838434521124),(933,1053967671761666148),(944,846779546430898329),(945,70730425507637967457575008),(947,138550612820068),(948,815242252061605928),(950,6973553838894898053144),(951,284366841877874376955125705715821358652267227940823046),(952,1715926989540073545),(953,14647012050793696116740),(954,1148547663124029610),(955,1711436583985127484),(957,846777897162416149),(959,1711436583582310429),(960,15089787958356128956422),(961,3579091735398232334361),(962,815246651652546713),(963,9297974257601974780028),(964,1080989263283986477),(965,3547417),(968,3252489),(969,3350793),(972,3350797),(973,14351918195407746891782),(974,14462598659850004201478),(975,1878024136908111907),(976,14794640053176776130566),(977,1914052933927075875),(978,85838345315541998721253396),(980,1878052727834763290),(981,797232802361991302),(983,188180185262301799816269766660),(984,1603343596529229865),(985,3252503),(986,111225344864159682825560109),(987,3416421),(990,3449113),(991,125357748265065),(992,17114579055),(993,596747854247174465997424017542),(994,4746640986165563165758628195041413),(995,37783101282014371540017193),(996,1445724205567451165),(997,3514653),(998,3547421),(1000,37782068102214456384364566),(1001,237708971094752496350132379657),(1002,4612194980717128228937),(1004,1157550456076796000),(1005,1053962173263904832),(1006,3481969),(1007,4612154448317998538793),(1008,131956697792617),(1009,96718234970215894344990737),(1011,1040455223880638665),(1014,76170960630785824703881340),(1015,3547433),(1016,6678405970553278930968),(1017,107598567378292546927624241),(1018,3547437),(1022,544750141209241382111973376052),(1023,140203907670185),(1024,1153061708313092311),(1025,15680241428791619616816),(1026,462799971472631115473171297037757012189193),(1027,77380144857966264374894761),(1028,1603340847951945795),(1029,111230584243884722607489072),(1030,594277716676922830830563393648),(1031,3219773),(1032,3350845),(1036,14020088508100792393788),(1037,3350847),(1038,89070240825423),(1041,2535568624824531810044838058237984),(1042,3547457),(1043,28253683768),(1045,3219781),(1046,3252549),(1047,732949363141861793286708338696),(1049,3252551),(1050,76171108330862845325443144),(1051,32644834507269867032854596),(1052,3514697),(1053,3219821),(1054,14352044320389790793794),(1055,14499618272979467206722),(1056,14610298737421724516418),(1057,1711436583582261277),(1059,15053020595190753755202),(1063,3318097),(1064,76472859936167973666258972),(1065,13134590746619500208201),(1066,131403183644834),(1068,98967321255961),(1069,869290396399902854),(1070,900808995714924616),(1071,774708206148550700),(1072,756693807639068712),(1073,9408974517204221091964),(1074,139648849559684),(1075,89464606297072073175277604),(1077,1026909785281298532),(1081,3514721),(1082,729668911339962396),(1083,3088741),(1084,9445818464106941382765),(1085,37782916828106975731023932),(1088,126454710026372),(1090,117658617004164),(1091,954852191243370580),(1093,810737003167514676),(1094,8634058123378244501636),(1098,864780198695960640),(1099,99516943638678),(1100,3006759),(1103,729666712316706840),(1104,1134996176338190460),(1106,1008895386771816544),(1109,1711436584656216141),(1110,328785314464317460),(1114,842268248611356806),(1115,995415926722896029),(1117,140203706245335),(1118,631422266597794280727182049414),(1120,1040437627063500934),(1123,65894279507321682803384404),(1124,4382499343115389951897737934063023050765434886),(1125,46528334586887711687078188408283201540),(1127,41875306563652931907501831397092597785),(1131,623989788777082511658656432156),(1135,508942496047636512),(1139,58337570675921678262050950),(1140,15532721522146049073188),(1141,193140408490553001469529890820),(1142,8855464068462991482920),(1147,837768495126552637),(1151,62870636635070970534658181),(1154,106114550341789),(1155,96718234826099056733003793),(1166,84627943612281336904228886),(1167,120409476784285),(1170,9298001281398225272956),(1185,8043699253827991871635),(1186,96717644530288698296041503),(1188,4746546889423840040759105162354716),(1201,96716463916146682937712657),(1202,118209178165392),(1204,89464679867871187450511368),(1205,12148088995),(1215,756688307866116120),(1218,71333523232275341860118673),(1221,1053962173263740972),(1233,4237311747681449916591401668566320081977720838),(1236,3984965149814021595204),(1247,837758600931737658),(1250,1053962173263855674),(1260,1026943871617933408),(1263,96717644530288697490612249),(1273,111225344864159682825420845),(1274,1148547113166889158),(1276,8117382639083049926789),(1278,111225344855152482161369129),(1280,1445708812404367385),(1282,1711436584387616797),(1284,105565263790144),(1286,99136086609449551411879961),(1288,1040449725718405273),(1290,12147957907),(1292,633901773564526864301530906652),(1293,1139509669355397172),(1295,1139472835446997037),(1301,28714866191681607038009350),(1304,12148088982),(1306,1148547113099509926),(1308,1135036313747824852),(1310,15503630505),(1312,732891937394506636878170759173),(1314,139653681987788),(1343,131956832239721),(1344,1531279404817883209),(1345,842268248611332230),(1346,34155991763765506775162905),(1347,15503532182),(1348,1013405584475791494),(1349,8634089657922894405765),(1350,15680475612122677059625),(1351,9297974255401676275756),(1352,77380144799411771899748512),(1353,66498779238544706290942085),(1354,4612122919273994092576),(1355,111225344864155832655675433),(1356,2150158270771006118228631549427716),(1357,3416405),(1358,2271867584580155762065474714730502),(1360,851283146057285660),(1361,77380144799411771899379857),(1362,3416445),(1363,851283137400242204),(1364,2292174757820739162940200003551238),(1365,76774906955189633609343124),(1366,584378427639960483573290868876),(1367,3514709),(1368,14228553812),(1369,1157565307067269232),(1370,4169401060404647886880),(1371,21542797368),(1372,206713085501481),(1373,1661887643107762244),(1374,14429888665),(1375,12987070831177568067609),(1376,71333560125763489279221905),(1378,102266728562728),(1379,116560380633172),(1380,3547445),(1381,266421884743309767549864571620832230993162666822909956),(1382,119687825596956837415600194),(1383,1148556459619770492),(1384,1071983720276500646),(1385,3449209),(1386,8412553066102185599013),(1387,12986944728738130567197),(1388,3121521),(1389,3579091739247865626692),(1390,4612172460518827106333),(1391,4612122919274463854624),(1392,12987016787982039982112),(1393,2150158270771006118235229424582662),(1394,1004422574141300882),(1395,12147720276),(1396,4462669911486872444990746554245260),(1397,3449189),(1398,1135006066506440733),(1399,110514274730036),(1400,77378373727306169065906310),(1401,70730573176184845100097636),(1402,13909137799641399951392),(1403,66497856869815823421767813),(1404,1139543211976794269),(1405,869292046204256390),(1406,1053962173263806516),(1407,4462595634781619689901744873340956),(1408,9335119983066211024940),(1409,846776247090708628),(1410,846776247359185044),(1411,1603389776487841893),(1412,869292046472691846),(1413,732891937394475107832152924165),(1414,623978303871115706040015028348),(1415,544750141209182833666945351724),(1416,140754603090151),(1417,4612172460519766851664),(1418,846776247090577452),(1420,206714964475945),(1422,94565516967980),(1425,99513319325792),(1426,1697916440126726212),(1429,779216205366214819),(1430,140754602959063),(1431,140204712927447),(1433,9298167914030587977789),(1436,102816485318810),(1437,1040453574143320214),(1438,103366643802285),(1439,103366643671197),(1440,8264992624863697272860),(1442,3449173),(1443,209463139803156),(1444,206713085427753),(1446,13577880060690827116592),(1452,1148548761561563323),(1453,123314344747336099095494722),(1454,111225344855152483302383633),(1457,1531277205324406809),(1462,11806208974137992618001),(1463,206718655463452),(1464,1071984270166909129),(1470,1008892082800304153),(1472,563009334029025336),(1473,23576378033472625478598662),(1475,92369177747509),(1476,1711436584387567645),(1478,1711436585059000380),(1480,309517654397435780977037541401),(1482,1040457422434017446),(1483,118209849376921),(1486,250093207523047756379608817689),(1487,589386341053199522050877294794540381700102),(1489,3088665),(1490,13909097250749998612500),(1491,3837174986504583430164),(1492,31435797881084508140503048),(1493,119859250946199),(1494,71334187369106840803901597),(1495,3726625148993387438105),(1496,12349415587),(1498,71334740861516989435388037),(1501,10330559516384881221640),(1503,32644834507258870775586852),(1504,66498041368780108373065868),(1505,84627500849882925092773908),(1506,2271892346101135253292025345753104),(1507,14429913241),(1509,13134590744420476624932),(1510,544759510679549845812915896460),(1512,107598567396306945705582628),(1514,3837377677627759034388),(1515,118209849376915),(1516,12987016787981905764384),(1517,2693517401725944012832),(1519,31435650271097623081779229),(1520,15503655081),(1522,12349350047),(1523,2271830445472209030955562512285702),(1524,7969961814927749578888),(1525,71334187369105191335133341),(1527,186922681524244),(1530,1711436585461653564),(1534,4612172453920414867481),(1535,1261038683667202055),(1537,1531292599292960788),(1538,7121271974300132548756),(1539,1711436585125814331),(1541,563012082606768184),(1544,864785694038827049),(1548,17047134308),(1551,7121289988698977632404),(1555,96717644530287598515855377),(1556,3088753),(1559,105565196329001),(1560,140203504525407),(1561,207266331197500),(1564,309517654397525850770360270873),(1568,139650326143129),(1569,111225344855152483302449200),(1571,12349333657),(1574,8707854109071897624645),(1575,111225344864161332294623280),(1576,231453372358724),(1577,1711436584387829820),(1579,140203907727585),(1581,14429986969),(1583,1531277205727518740),(1585,8560284664479895593158),(1586,129205234262189),(1587,12349464745),(1588,1387141674136084521),(1589,6789122479188067115144),(1590,13134590746069945851940),(1591,123157449834592),(1592,77380661380310575825158317),(1593,9445602263283522707616),(1594,59243896047190635223023749),(1595,121510733250747),(1597,9445872482560236691616),(1598,13577880128860883583056),(1599,9298226489421435977940),(1601,846779546028318874),(1603,118780098020886115820675078),(1605,111225787599531549473415216),(1606,6936804533563640938629),(1607,871615572835525052887711981598),(1609,117659019386985),(1610,7464491291021391656483864497831984),(1611,1947304459941199242945950717706246),(1612,8264956585624875040796),(1615,8117540287062857556101),(1616,2150173129678439523142843855552528),(1617,84628312547162811229478932),(1618,96716463925153882192420881),(1622,135),(1624,12987070831177568526368),(1627,140754603090095),(1628,140203907358895),(1632,31435650230548181924626452),(1633,129205167038621),(1634,441055131074998500295708946842028263940121),(1635,101166747992208),(1636,96716463916148333211934761),(1638,96716463916148333211803673),(1640,8523427179288354660498),(1641,500944827835635266165339582521501240598536),(1643,8855288435223476666396),(1644,193520556695584),(1646,508942496181854240),(1647,11585037197538547228698),(1649,106390084249006641368277017),(1650,58337349296971247539880077),(1651,14647165196274395291652),(1652,732891937394493123879929782280),(1653,33253131950722045235819658856919021496438337339427),(1655,1414162721406181399),(1656,193520556802127),(1658,1157565308946219104),(1659,7140240110045289796707033200984080),(1660,12986944727639021322271),(1661,32040039506528530462162974),(1662,1261038684137005063),(1663,732891938021731961982089986073),(1665,435610613204176824845714217458476899311637),(1666,96717644530288698228932637),(1667,96717644530287598515912729),(1668,1711436585058664493),(1669,31435650271097073325965341),(1671,139098421887000),(1673,31435650262088223125872660),(1674,6863004036023486423098),(1675,13134568226422339739683),(1676,12953493670),(1677,980554900165229981190756499462),(1679,215511728996398),(1680,111230621285991657998450736),(1681,31435207508692062565507091),(1682,9335119974267567374380),(1683,1711436585461579853),(1684,1711436585461522509),(1685,544751954893154745179134206100),(1687,1148550412171165754),(1688,1148550411634647238),(1689,9445881489759759958150),(1690,96716463916146683407441937),(1691,127008023060633),(1692,12483108922),(1693,1085496718383702182),(1694,207996898847158477818741964804),(1698,1148550411634614487),(1699,6863004015679568191546),(1700,448166334445281627679515459600),(1701,13134550210373489074181),(1702,15385052987366054371333),(1705,140204713058535),(1707,37729114504546370134754643437672574383998300831750),(1711,1697916440126726180),(1712,102815948316826),(1715,563003283292266521),(1717,9297974259800998035580),(1719,9408924951217557668016),(1720,999919524672323716),(1724,9408924972111030313161),(1728,1711436584387780668),(1730,117658147291287),(1733,37782510954696407897055257),(1736,7822284272946888998961),(1738,562996686692261913),(1739,1148539962314285218),(1740,12349333651),(1741,8560118007651766509701),(1742,229256563753020),(1744,8412530538214551486492),(1749,6973432263148254756896),(1751,968375086632534150),(1754,127008023060649),(1755,127008962560169),(1756,9445872505652396794013),(1761,9371990948260577312840),(1763,206715165876265),(1765,14020088501504527933500),(1767,130307900014779),(1768,120409141239965),(1769,56826413396900891879309452),(1770,563009333559468052),(1771,229256563884124),(1773,71333560125763489614766213),(1774,9445872508951938695356),(1775,12544348973407935168532),(1777,1715930838636208164),(1780,1531274456545304595),(1781,1531274456545533977),(1784,8855446054062535483441),(1785,102815948365981),(1786,8855247895676850700337),(1789,23958716472),(1792,1026937274548166740),(1793,8154023889913651175460),(1794,230905831325756),(1795,4612194980714644840484),(1797,596749063320563530166000779398),(1798,4868332966093710704168247168081976),(1800,15436292247),(1801,84627131914996503032307732),(1802,1026919682362122292),(1803,1080989266169692265),(1806,229256563884092),(1807,1148550412104351937),(1809,9445872506202488266909),(1810,101166211080339),(1811,4612154448318334083113),(1813,1711436585125814317),(1814,1711436585461317677),(1818,34155991763765507781926937),(1828,1135012669683114037),(1833,507612242114560930430376452229),(1840,792315780876008606474164346905),(1847,1035949974583173320),(1848,9408924976504311513222),(1849,9445881516149850636422),(1855,594280133199869500196091273236),(1857,1148550411634417862)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2369359 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x210401684c119cd 0x1dbc24281650ac6 0x1abc3568d090eee 0x1cd439b8d810d4e) (w 0x208454d8aa50f7a 0xc9c2388181103e 0x60008029016a 0x32c2014c6af0e75)) (q (w 0x1e2c4398cfd1456 0x5fa027c8c51186 0xf9419387d103a2 0x6000836b0002) (w 0x1d1a028c68d0071 0xf2c000408b90aa 0xbec01880908003 0x29c57b403185fa))) (q (q (w 0x291443280918ba2 0x6c41728dd1057a 0x2ce534899b12b2 0x2b8a014c5bd0051) (w 0x1f8205ac9fb11ea 0x193401840f38e4a 0x1ddc68488470f32 0x1fd454d8aa517de)) (q (w 0x3cc39688b31152 0x70431080fd0b02 0x13fc2e8809d0a92 0x215400d8021018e) (w 0x1d3c3ab833d0d1a 0xb3c17885ed165a 0xfdc0c48dd107ea 0x25c45a482f481e7)))) (q (q (q (w 0x1cb43298a63147a 0xc43568c6e82bf 0x342401488470f32 0x22a43fa8aa50eee) (w 0x3cc4ff815f1166 0x702079c3f5059e 0x1d1c09880950c22 0x215444280c70e9e)) (q (w 0x32b45c1824d0642 0x3cc47a8a551b0a 0xf940aa82bd0312 0x3ce1fa83f705e2) (w 0x5fe42387990061 0x1ddc68480290d4e 0x1d5c3fa8aa512aa 0x2dbc59688b31152))) (q (q (w 0x3cc5be8941129a 0x7ec0f581f303ca 0x4232846703fe 0x370a079c3f5059e) (w 0x25ec3318b490cba 0x1cb453b8653147a 0xc43568c188493 0x342401488470f32)) (q (w 0x22a43fa8aa50eee 0x284c53482491166 0x7cc1fa82cf01e6 0x119423381ff03f6) (w 0xa40bf40318002 0x1fd455287771a12 0x2e0c45988a90656 0x25044668b6f0d4e))))) (q (q (q (q (w 0xf940188433034a 0x7fc0fd81eb03e6 0xa6000846508ce 0x13f404d81310f89) (w 0xb9445a8dd1057a 0x235446688f90362 0xc655083f5009a 0x188407585810111)) (q (w 0x17442a4809d0712 0xebc4c5801507a2 0x31c028868d10aa 0x1bd42f68cad0e9e) (w 0x6244c88b1d131e 0x385c3158b22809b 0x183c2eb8afe81e7 0x1bcc51e80f30cc6))) (q (q (w 0x17b4596874f0eae 0x4c40c340f39542 0x20320bfc885045a 0x61e30980231516) (w 0x7020d2c7251b41 0x1a7c0d2872515e6 0x22bc3ee81870e02 0x2cb407987570e5a)) (q (w 0x32b445a809b02fe 0xaf40d883f505ca 0x2612079caa11ba2 0x9ec63f839d01c2) (w 0x3cc64c88a50382 0x6c465688b50136 0x1cbc6e882bd009a 0x3ce55083f507ee)))) (q (q (q (w 0x198c5cf806b0a79 0x20fc49b884b030f 0x1ddc1188819147a 0x2a943ee89550de6) (w 0x22a4457874f0eae 0xb942f68b2d1166 0x250449c894d16de 0x11740aa80f316fa)) (q (w 0xfd40fd83e50ab2 0x7cc0ff80311542 0x2d64572422d83ca 0xccc116428d8e9e) (w 0xf940188b830642 0x119423381fb03d6 0x7940f981ff0052 0x2a841fa80b30002))) (q (q (w 0x7940f981ff0052 0x6c54440018002 0x17b43a7833d10aa 0x1d3a014cb33131e) (w 0x1342f68031867a 0xfdc22e8029131e 0xa61ff8dd107ea 0x5fc07985ed0f81)) (q (w 0x1366568a891ba2 0xb7c65688b50136 0x55401481b105ca 0x107c397855908ba) (w 0xffc15e83f5083a 0x12c2528a1c8167 0x1fbc296805f00d6 0x276439688b30f16)))))) (q (q (q (q (q (w 0x9ec1d483d112e2 0x2294154809b0e4a 0xb9416f80c71932 0x2cc4c888fb0362) (w 0x107c6e882bd0312 0xffc1fa83f7083a 0x3ce34f82f88167 0x28f449b86630e02)) (q (w 0x1d5c36d86f312aa 0x1f742f68b2d0e9e 0xb7c4a68b6f115e 0x2cc49c894f05ca) (w 0x107c231846108be 0x41ff83f5083a 0x291454480908167 0xb7c6e882bd10ca))) (q (q (w 0x266c4ac81b105ca 0xfd4059890f14d2 0x420e841f07fe 0x21c432e88268123) (w 0xf444c98ce312b6 0x1d3c1d787250bc6 0x2ce1fa833d0676 0x1c5456986530e59)) (q (w 0x1dac3d580e710e2 0x28e42f181c119c6 0x1d1c09880951b9e 0x215442f82ed0e9e) (w 0x17f4397855908ba 0x2cc06382bd07ea 0x8b61fb8189195a 0x1ac0ea81430a7d)))) (q (q (q (w 0x58c5658cb10c16 0x1edc43987dd1096 0x321c3c587ef1536 0x22c445781030222) (w 0x1cb45d388b31152 0x256c39289930cba 0xebc09e84ff07a2 0x8f4175824d0042)) (q (w 0x31c064822d045e 0x23544c18cad0166 0x1074231845f07ca 0x37441fa80910b66) (w 0x41ff83f70312 0xb3e365825e8287 0x184a17ac0770999 0x19543708861029a))) (q (q (w 0xe9c09e8ba70cba 0xe840d283b1075e 0x53607e8131195a 0x6963b48b0310c1) (w 0x1d2426b870d0ed5 0x1ac2f1885d0e9e 0x1fbc439852d1962 0x1cb445988b10f16)) (q (w 0x37c07381a50cba 0x122c04d85db0382 0x21ac65688b509de 0x17f43978559091a) (w 0x1c940d882bd1ba2 0x1ccc1e888ec85ef 0x2a94569872d0622 0x178c671886f10e2))))) (q (q (q (q (w 0xea4167876b0e92 0x1c9417b827b002e 0x17f4397845d029a 0x62415e8dd10b66) (w 0xfd417281b107ee 0x117c1ff814305ef 0x107420f846308c2 0xc7a0a1c0910002)) (q (w 0x1fa17ec27b1292 0x21d407b80f9160a 0x1ba4384870f05fa 0x178c3a787490ed6) (w 0x2dbc45888731962 0x24e40d882e505be 0x117c397845d0286 0x17f420e841f08c6))) (q (q (w 0xffc1fa83f70122 0xbd451341438002 0x9ec1678a7b156a 0x291406381310142) (w 0x374415e818910ca 0x25640d882e505be 0xfd40a1890f1336 0x118c22f83ff07ee)) (q (w 0x16cc000841d083e 0x174406a40018122 0xbac0108a89018e 0x168c572409185ce) (w 0x1c0c70e889a81ab 0x50e20e83590d4e 0x26c1f687c51039 0x1a340638a890362)))) (q (q (q (w 0xfdc1fa8189067a 0x23bc2198dd1057a 0x1f2c461877e85eb 0x107c08685bf0342) (w 0x2ce44a3817d03e6 0x28ec0a1818305ea 0x17b4596874f0eae 0x2e4058852b0a4a)) (q (w 0x139c27284df0176 0x60a0a1ca43145a 0x118420e894705ee 0x2a946c08a0507fe) (w 0x28bc0ff8cd910de 0x2e405883cb0286 0x139c27284df0176 0x34d2000c0011486))) (q (q (w 0x8c440c8ae31346 0x22a44128aa50eee 0x2b8a0a1c3cb1166 0xf2c68483471a6a) (w 0x1d1c2f88e708307 0x2b120d0c7570e92 0x37a40a042f591be 0x1c04068873102c6)) (q (w 0x17b43a786db0e0a 0x1e2c54d87dd1392 0x1cb445988a9115e 0x27441b082f51a72) (w 0x7ec40a87b30342 0xf2c5c1845b0192 0x44e188dd195a 0x50617a89d081a3))))))) (q (q (q (q (q (q (w 0x22bc3ee87251929 0x118469c82f58e5a 0x1d3c4e886db0282 0x272459685ed0eae) (w 0x5061e580010392 0xbfe3ab8b2d1391 0x27241e5824f05e9 0xccc19382ff13a2)) (q (w 0x346000814101a2 0x207c43784a91a0d 0x7fc1e58b831b3a 0x2a946c041418b66) (w 0x93e1e58d07103e 0x504056804f1b01 0x7fc1e5824f064e 0x1d3c697876a809f))) (q (q (w 0x21cc67185e30e92 0x272c69c872d1162 0x4397845d01a2 0x1ba452c40ad8796) (w 0x3463ab8b2d0e8e 0x29cc51e87251c2d 0x28f43928a7e8283 0xc86392897285eb)) (q (w 0x50446f865505ea 0x50620383cb0e5a 0x184c0d2c14f0349 0xf445d88a311bb6) (w 0xc62195c9970542 0x2a243ec833d04fa 0x25dc1ad800300ce 0xd1c4cb8cd70656)))) (q (q (q (w 0x32b42ac8a0b12aa 0x9f63bb83430bfa 0x1e3432f84c31195 0x1224002800d090e) (w 0x237c37c86fb0f36 0x55413e83610286 0x2a94459878b0796 0x1a4445888391152)) (q (w 0x28ec60584e2800b 0x169c2de8cfd000a 0x2a9442187370e6a 0x50445988a90f16) (w 0xf2c59685ed0e9e 0x25ba002c0d1080e 0x296452d8a3d11be 0x3442038005001b))) (q (q (w 0x25dc5448002800b 0x5065398a3d0596 0x237c17a872511d9 0x1cd45b785a70282) (w 0x2b4c35b85ed0e6e 0x207c410800d154a 0x55400284710302 0x101c65683cb0ab2)) (q (w 0x174428f400581a2 0x29cc0a086ef0b8a 0x362ac89550e9e 0x5061e582f50e59) (w 0x302c39686630642 0x352213ec3cb080e 0x2a943bb82311032 0x302c13e82cb9152))))) (q (q (q (q (w 0xf2c0aa85ed001a 0x7cc0688407195a 0x324a006c00503f6 0xb2c1e5872d0282) (w 0x7ec0068a5b1816 0x101c1e580d1000a 0x12fc06b8be6800b 0x33f42ae860b0a02)) (q (w 0x1e2c5a288730a52 0x231445f88c315be 0x36040ff85b3049e 0x361e5872d02be) (w 0x28c46ed8c990349 0x253c15083d11762 0x31ba068cb411322 0x3444b8835b00ce))) (q (q (w 0x23e44ff8a2f0686 0x25c41bb80d08283 0x50423881e50006 0x27fc47c81831322) (w 0x16cc2de8691145e 0x1ddc39b87350b4e 0x22a44128aa51086 0x15640aa800d1166)) (q (w 0x34637a84070796 0x2ec41378c990751 0x16cc52a414187a2 0x344548aa50e6e) (w 0x3620386f501a2 0x57a068c1ff1529 0x27fc47c8a650286 0x1d242f180d1145e)))) (q (q (q (w 0x115c002800d0ed6 0x1174056840708aa 0x161e580010e5e 0x28c46ed814f10c9) (w 0x3622483d11762 0x25ec1ad80671831 0x290c4868343001a 0x101c39a86911426)) (q (w 0x2b64ea884312b2 0xc4bd83770019 0x1564056847103ca 0x1cdc2d3884312b2) (w 0x275420387350d22 0x16f40c1899b14be 0x2a9453d87770e6e 0x22cc4548143104a))) (q (q (w 0x290c48683cb02aa 0x364ea84071426 0x1e2c61382ab0d79 0x23144bd8103104a) (w 0x93c6c08a3d0366 0x29a453b81ff0b66 0x115c00682490e5a 0x290c4ea840708aa)) (q (w 0x600083cb000a 0x11c40b182ab0e59 0x22fc412878b15a6 0x2d2002c3cb118a) (w 0x2cb44d6400d945a 0xeaa056c0010eae 0x26c44d28be10b02 0x1cb432a86611366)))))) (q (q (q (q (q (w 0x268446c89a70286 0x152447f40b58002 0x86c04d8afd1116 0x31946f98dd1057a) (w 0x115c4ce8aa7116a 0x25f4013893b016a 0x119c19383591bea 0x26d44d388db0686)) (q (w 0x2bbc6db40278002 0x26cc4ae89b1134a 0x1cb433186550cc2 0x25f4139810e816b) (w 0x1cd44d886910d4e 0x22a455288db1816 0x61c4ae40d1816a 0x2bc22a899d01a2))) (q (q (w 0x24ec45787dd11b2 0x22cc412847103e6 0x2064118883f1096 0x2a943bb89a71342) (w 0x1b3c00080b51152 0x1ddc1188819107e 0x22a44128aa508e2 0x1b6c01380b51166)) (q (w 0x17f44d685ed0e9e 0x26d44d088d9134e 0x3aa013c001015a 0x11c01d8521060e) (w 0x222c2e885490ffa 0xaf46e88a8915fa 0x22d46328df30136 0x46c1fa893b167a)))) (q (q (q (w 0x1cbc1ff841f11ee 0xf2c013404791b6 0x384a013c001008e 0xf8c1d840ad8392) (w 0x2c01340d1950e 0x1b2c1848984804f 0x2bf41be888b0a96 0x22d46f98191031a)) (q (w 0xfd41fb893b18ca 0x13c1ff841f0236 0x269c46d872f133a 0x401389af11b2) (w 0x26cc374874e809f 0x13c2038adf0bc6 0x9c4d785b303fe 0x178c313404f8002))) (q (q (w 0x1dac05a87491162 0x11740aa804f1c1a 0x9c4d7872f0ab2 0x2292013c3cb0002) (w 0x1b2c15e8bad0612 0x37cc21b837d1c16 0x13e04e854b11f6 0x43e2a5837d0e35)) (q (w 0x4007800b004d 0x9e39089ac8003 0x2acc596814394ba 0x61e3908a668307) (w 0x696372857f15f9 0x289453a8d7914dd 0x344c45681b38cba 0x2f6c0d9424983a2))))) (q (q (q (q (w 0x2e0c19381b38302 0x24240ff80070492 0x1d41cd4007947e 0x22841b78ba70f0e) (w 0x186c663813d029e 0x1b0c6338a311762 0x32b4000800712f2 0x40c3872103fe)) (q (w 0x9266a989b2800f 0x1e0008007136e 0x2492127c3d11619 0xd444cc86d904be) (w 0x93c4bc865d0302 0x374459f872514de 0x7fc39089570866 0x6943a34181830e))) (q (q (w 0x24ec3a8843b1ba2 0x3f40868181136e 0x273a003c001000e 0x50c00389d31aa6) (w 0x1c844da40078002 0x40c1800714f2 0x6063908a5c800f 0x2cfc1d783a10121)) (q (w 0x255c42a80511ba2 0x237c0f281f311ae 0xcf43798a3d12f2 0x32b437a83f50d1a) (w 0x61e51e8a748123 0x93e46f81a592f2 0x244219895703e6 0x2cb42f687530e9e)))) (q (q (q (w 0x158a048c0010302 0x155c57088eb005a 0x1e844348c5f02ca 0xcf451e86f284e7) (w 0x237c3a389790d1a 0x9f637a845d0ed6 0x9f41fe42cb87ea 0xd644ab85c102fa)) (q (w 0x7fc16583930866 0x244390800114ce 0x1c844e94091800e 0x162a048c0010122) (w 0xaf416a427d8be6 0x2e0c0e8891d1276 0xe544be83270362 0x1e2c3f18e611a0e))) (q (q (w 0x257405a88b3104a 0x2cbc4d781ff11be 0x269c46c89ad133a 0x1c0008091136e) (w 0x2e9c3c384c4800f 0x1c9409e814f14fe 0x25e43618a31147a 0x2540cd409191be)) (q (w 0x53c450862f1b5e 0xf445d88c6702a2 0x66e4ab890b1462 0x197c03588c91159) (w 0x2a6c3ee8de90a7a 0x22cc45488af0fde 0x4e433185a70e5a 0x1e6c424819b12f2)))))))) (q (q (q (q (q (q (q (w 0x7cc0fd84670d9e 0x15640aa809103ca 0x2acc5078a3f1212 0x1d3c36d8b2d0eae) (w 0x452e8a670bda 0x187403583408123 0x1f745208de90a7a 0x22a445787ef1536)) (q (w 0x198c2d3872d1166 0x26640c389790272 0x255c3cd84491092 0x7cc0fd84670d9e) (w 0x1b6c048824f03ca 0x2cb42f68ab30e9e 0x24242ac815514ce 0x452e8a0f147e))) (q (q (w 0xc5c35d82ee8123 0x1c2445d41d1863e 0x9ac11e844b0632 0x74405080a71142) (w 0x2284348825e83a3 0x2e9c643822f1a2e 0x7441db813d02a2 0x197439688a90f6e)) (q (w 0x24246b5872514de 0x1e7a0a8c979141e 0x1edc68b82470d06 0x1cb45d388a9190e) (w 0xedc53782890cba 0x3b40a7865f0e4a 0x1e744cc888f02a2 0xd0c1ad8351017a)))) (q (q (q (w 0x242422b845507ca 0x29e452e8a0f147e 0x4e205ec00112f2 0x143a076c2290bba) (w 0x26640768449017a 0x61c4bc81b306a2 0x156422e815514f2 0x7fc2fe800114ba)) (q (w 0xf9422a84570122 0xf9404881ff049e 0x26dc003845708aa 0xbbc1db40918002) (w 0x196412882ac817b 0x2dbc5b1815e81db 0x21bc4388a9b15a6 0x58c08888ea82a3))) (q (q (w 0x6ce12489b482bf 0x155c32f815f18bd 0x57e55a86071bd2 0x2b8434985990c69) (w 0x2d6c38e85571362 0x286c436815f0b52 0x1edc43987e30f02 0x22c4412878b1536)) (q (w 0x237c05a88b31152 0x26844d781ff0366 0x2cbc39089a711b2 0x244003845708aa) (w 0x582003c091004e 0x2b3a013c15902ae 0x115c55440918002 0x2d6c408842708aa))))) (q (q (q (q (w 0x1ed438085a90d26 0x21cc3ee86070c12 0x195439688b1115e 0x1c94537809114f2) (w 0x1d1c53385e30db6 0x118c2308b2d0e92 0x283c51f8909000e 0x6740008a5d136e)) (q (w 0x196c41a8a7482af 0x1a6c21341598ca6 0x14fc425880f02da 0x25e4296806b00ca) (w 0x283c23083e50c62 0x18242818001136e 0x36c18f415f88c6 0x66c1378c6712ca))) (q (q (w 0x36e4bc86c31462 0x14b4035806517cd 0x115c36c81b701b6 0x57c4e9849f08aa) (w 0x1edc43985030c12 0x22c437a878b0fde 0x299c3b588b31152 0x178c2f685f70e5a)) (q (w 0x11743a788bb02b2 0x2424231846107fe 0x29bc0ce8a3f1216 0x1c52e81570e4a) (w 0xeba06dc001136e 0x70446b83a100a2 0x6744858a890ba2 0x57e34687ed067a)))) (q (q (q (w 0x2740af80910ed5 0x1a3419e87ed018e 0x242c22e83f5167e 0x14143e940918002) (w 0x1f7429687050e02 0x22cc457878b0fde 0x61c32a89790e5a 0x7420afc5fd1566)) (q (w 0xe841cf83b701f6 0x26c6d78965018e 0x1c3c37686e5155a 0x115c0af876b0e12) (w 0x2444e9849f08aa 0x1c9453780db0db6 0x11841ff845d02ae 0x26dc485800708c6))) (q (q (w 0x1e0a048c00114ba 0x2cb43a48a670bc6 0x2b5c53340db8002 0x1d3a07dc5e30bda) (w 0x3ee0a880fb159e 0x2e9c09e85550af1 0x1d5c32a874f0de6 0x43423181830bda)) (q (w 0xffc1fa82df05ca 0x106c4cc840513a6 0x2974048895701b6 0x26dc3928a6f000e) (w 0x3ec3b541518002 0x2444ab80db02a2 0x452e89b708ba 0x36e32e87668123)))))) (q (q (q (q (q (w 0x1ed207dc5351005 0x141c18a4151913a 0x1c8404841578aae 0x2bf42d3856e82bf) (w 0x1d1c2f1868d0c0e 0x2bf20c1c7510e92 0x169c2ec86071862 0x182c3498b5a8337)) (q (w 0x116c29d8b5d1036 0x2bf20e8c4631706 0x2a0c4d2888b0c9e 0x14e434881b11986) (w 0x1c14380897d0a6a 0x8f646d83330692 0x18d450f86930b1d 0x344c303855b0b52))) (q (q (w 0x1f7411e81d103aa 0x14c445488af0f6e 0x66c4da8655016a 0x268446c89a70306) (w 0x374415e83f5033a 0x44ce871d1362 0x118c4d68b2f135e 0x24400383ff08c2)) (q (w 0x2d40d9418382be 0x2440c1887115a6 0x1dd44d9418382be 0x1d1c060824283a3) (w 0x1d4473986c906fa 0x4f433f80bc8183 0x2f65d38c5f05b2 0xbbc0538bcd076d)))) (q (q (q (w 0x6d40b6423d95fa 0x3f411e867f0d1a 0x1e744d0819b017a 0x2faa05ec9a711b2) (w 0x19fc1208afd0da2 0x268462f82d90d42 0x66e4d388d90f3a 0x6fc0eb80e50455)) (q (w 0x1b4405381c10636 0x1afc0e841bf8bb2 0x66c07e81bf15fa 0x2a6c1f28155017a) (w 0x2f64d785310f6e 0x18240cdc6db0369 0x1b6c62741b58e0a 0x2f42ca88bb15c6))) (q (q (w 0x1f7429881b50a76 0x22c4457878b10e6 0x2d450d88b31152 0x1c744d880c1136a) (w 0xf9422a8457022a 0x118c230845d0306 0x268446c89a711b6 0x2444d68b2f135e)) (q (w 0x2f60af800707fe 0x14c401980cb0f5d 0x5940cf85671bd2 0x2a6c439891d015a) (w 0x22a4458878b0f9a 0x9244da80b51166 0x4342da83f702fa 0xce449d899d0836))))) (q (q (q (q (w 0x1c23183ff017a 0x2444d68b2f135e 0x1e00583cb02be 0x265c4bb86890701) (w 0x1a241c083f68067 0x2464cb80d100fe 0x31c3a3873d1309 0x32b437982b50572)) (q (w 0x3441d883b700fe 0xfd417283f70312 0x1d1c3a985f8815b 0x374405680510e9e) (w 0xf8c1db8295167e 0xf8a056c3f50762 0x2f61d883b7057e 0x3a060c75108e5))) (q (q (w 0x1c53e80cb8e42 0x1ddc4d140018002 0x174454840d19032 0x11ac0f580d082bf) (w 0x27457440d188da 0x2adc235417d8ba2 0x5f20c1c35d0cc6 0x41c3417d89e2)) (q (w 0x1714638844a833f 0x7462e28aa2836b 0x342121c00b1365 0x22cc4548825154a) (w 0x26d405a80d18002 0x2c4d388d91342 0x57c16b84aa849f 0x9ae00589ae82bf)))) (q (q (q (w 0x2c4db42b5833e 0x2bf414b8d3a8573 0x1ba438e88011c2a 0x1cb44d686531366) (w 0xafe236882115a6 0x298450e8baf12e1 0xb563e4846c8597 0xb662bc84b90ae5)) (q (w 0xb560f9800105a9 0x5aa177c8cf12f1 0x8c440c834f1816 0x1ddc0f581fb14e6) (w 0x2094552846d08d6 0x439688b31152 0x7440af416b94fe 0x1644b289531512))) (q (q (w 0x79c37685ed1a8a 0x351416c82d50eae 0x150426140598bda 0x20f441988490966) (w 0x11b45c681fb1082 0x16f44128aa51072 0x30cc45988a91162 0x124432d872d0dce)) (q (w 0x16c0afc19f0002 0x27fc5178a6114c6 0x1c9437a8059033e 0x29ac3f387be80b7) (w 0x280c51980d10e5a 0x1cb20e8ca6d11fa 0x57c51141e781a2 0x1f9c6058a0b1476))))))) (q (q (q (q (q (q (w 0x1c942f681d102d6 0x19540f3416b80b6 0x28bc47c8a6103a3 0x5ac0cf8a6513fe) (w 0x1cb202dc72500b6 0x29d456986e902b2 0x299c0ff846d1042 0x1c94537800110c6)) (q (w 0x5f20acc72100b6 0x18bc34586d305c2 0x9bc1d48317063e 0x299c4cc84490136) (w 0x7fc1a1835912ae 0x11b423581e503e6 0x36bc45980bf104a 0x25e4361872d18ce))) (q (q (w 0x56453c81830caa 0x1c9402d890b14de 0xad202dc0010e42 0x16c127805b00b2) (w 0x16c6a2824280b3 0x1cb4329871082b3 0x152c4d98ad30dd2 0xafc4108e730d8e)) (q (w 0x26dc0ff875108da 0x16c00088db135e 0x31a0acc15900b2 0x2c0ac416b996e) (w 0x1d0429a8c7c82b3 0x17b43a986250202 0x24ec4d785d30846 0x7940f981ff06b2)))) (q (q (q (w 0x20943ee846d08d6 0x195439688b3115e 0x26d44db871d1362 0x16c02c81590016) (w 0x1ba462b40598002 0x16452c819f14aa 0x16c0e88a5a80b7 0x26b40a1872514ae)) (q (w 0x16447a8a2d13f6 0x29ac39289b280b3 0x29d439089b280b7 0x16600580588203) (w 0x1620acc5931cdd 0xd2c03340598796 0x11b42358b6d03d6 0x22cc4548825154a))) (q (q (w 0x2434000865d0e5a 0x19e02c8a131486 0x57c0cfcdb5144d 0x284c5218a7714be) (w 0x29c402c806712f6 0x3c37a80590e4a 0x67a033c05914fa 0x1cb453b8a5f0cc2)) (q (w 0x29ec0c180d112f6 0x24340008a7d00ce 0x32c02c8a131486 0x12a02cc3cb00b2) (w 0x69c033c07504e2 0x376c28a851911fe 0x62405080c706ea 0x222c16f82e515fa))))) (q (q (q (q (w 0xaf41fa8dd107ee 0x376a03acdf311b6 0x13bc16f818906da 0x37cc15e83f507ee) (w 0x2c0435c899681a3 0x107442f415f8d12 0x64008801b1216 0x6601883f48023)) (q (w 0xa843c3841d0ed1 0x26dc02380588037 0x46c1ff80748063 0x365c1fa404780b2) (w 0x2ec40a985ed0307 0xf441d88b3f057a 0x54e02c83ff02aa 0xea20cfc7c30da5))) (q (q (w 0x9bc1e88be107d6 0x1641ff81531be6 0x13440444153833a 0x152431080eb0a42) (w 0xe241c685d1013a 0x543ab8021018e 0x60c3a482eb0312 0x2a241fa8dd107ee)) (q (w 0x17b40a140198032 0x440148019083a 0x1641ff845d02aa 0x460a985fd0e4a) (w 0x5540a684690099 0x17f40ce855908ba 0x6602c83ff167e 0xaf46f985ed02fd)))) (q (q (q (w 0xa6661805907fe 0x1d5c011835d1915 0xa43a787490db6 0x197439688af0fba) (w 0x174430780170e96 0x2a0c46b80190382 0x330c6568dd11512 0xbc46f982bd167a)) (q (w 0x1641ff81530022 0xea2008c725033a 0xf4400d8bb1029a 0xffc15e8b3f033a) (w 0x124429f401980b2 0x321c565860b1096 0x1edc6a688730206 0x22c45d384ff1536))) (q (q (w 0x1cb409e80211152 0x9341758cdd0192 0x256c063865d045e 0x260c4c48993045a) (w 0x107405985b311aa 0xffc59f83f50002 0x277a00dc1ff00b2 0x29bc1a8865d156e)) (q (w 0x6400d899912f2 0x1640008b3303fe 0x5040ff80188037 0x660ce805907fe) (w 0x1f743a3869f1699 0x22bc3b58df114ca 0x2764154872d009e 0x2202014c45d14c2)))))) (q (q (q (q (q (w 0x385c374870904be 0x178c37e874f0e92 0xaf459f8ce30c16 0x7fc6f9805907fe) (w 0x10344c2404d8b66 0x157439986910c5a 0x1344378a9b154a 0x16cc6f982bd0e5a)) (q (w 0xffc17882f70686 0x1360ff819d00b2 0x15ac374839f04b5 0x1d3c3a4876b0e12) (w 0x1341608ce2809f 0x22d46618b3f0052 0x6c00c804f0bc6 0xffc65687251ba2))) (q (q (w 0x102a014c45d00b2 0x24943f681ff059e 0x64014897914ce 0x32b46e8801b1986) (w 0x43928011167e 0x1b52008c05907fe 0x4401840198bd6 0xa600880468037)) (q (w 0x26d415e82631115 0x45c66e8b3f1506 0x6c4d781ff0052 0x46c46d87291be6) (w 0xffc00085590022 0x13a2008c00b00b2 0xea407e8d150522 0xffc000826f07a2)))) (q (q (q (w 0xbfc4e8401b80b2 0x6c4af8cdd0053 0x2094036849f0002 0x34e439688b30f16) (w 0x6e02c8011080e 0xf441d48bb11a29 0x351c014403184de 0x79400185a71bae)) (q (w 0x22a42ac81550036 0x34e4396803112be 0x441ff806d093e 0x197a00dc059080e) (w 0x1a6441f402986a6 0x1dcc3cd8d170bca 0x21344258849092e 0x338c03580ab0aba))) (q (q (w 0x37a400081ff19ba 0x58a023c34b0b66 0x2734023c0470052 0x1846f4834b0e4a) (w 0x272c0ff85b313be 0xc44af801b194a 0x1e2c54d87b710e6 0x22cc45488b1104a)) (q (w 0x26f44e18d390e5a 0xffc000840711ba 0x164008806d093e 0xea44b5862e8037) (w 0xffc018c26f07a2 0x44036849f033a 0x6d2026c01b00b2 0xdf42a980d902fa))))) (q (q (q (q (w 0x2acc0d080bf0436 0x131a027c90b14f2 0xcc4380853d0966 0x321c418884b0f3a) (w 0x1c941a082b114de 0x28fc23a815b1a06 0xd742fe8909141e 0x466e81fb03d6)) (q (w 0x20e445987ef104a 0x1cb445787dd1162 0x79406c85a70cc6 0x1344bc804f19ba) (w 0xffc000855902aa 0x6c02c806d093e 0x21240ab404d8022 0x21cc3d0879b10d2))) (q (q (w 0x22cc3c58bc31162 0x1cb44548a9b18be 0x1dcc66f816c809f 0x182429f884d1096) (w 0x348c1a98ca30b62 0x6bc66e81cb009e 0x32944588873114e 0x2094237834b00c2)) (q (w 0x22cc3c58bc30002 0x13e0ff8ba70e5a 0x8ac34882411581 0x70c09c86350c76) (w 0xa432f85a70ab6 0x33ac11b40898ab2 0x1e74444861d1a2e 0x156c31d40ab8f36)))) (q (q (q (w 0x1dcc16d87a28167 0x14fc31b884d07c2 0x182c2ae85e50a02 0x1ac05580b30c0e) (w 0x2ae08182a50546 0x29bc055808902c5 0xd2c02781030e4a 0x11bc65280610686)) (q (w 0x1e2c54d87b710e6 0x22a445888af104a 0x36c39688a71166 0x7fc018897919ba) (w 0x11740aa804d14ce 0xbc40ce83ff0002 0x28fc02c806d093e 0x6c4e98909141e))) (q (q (w 0x28f44a940118022 0x1d1c37481c68037 0xc60d88757165a 0x1a7c3528cc50abd) (w 0x201441587070e62 0x7ac1ae80590d9e 0x16f42d68ca0809b 0x1a7c6eb82350e0e)) (q (w 0x22b4026872512a2 0x251c466894102c2 0x1f744548a9b0fde 0x9c4128ca5115e) (w 0x255466e866306ba 0x22cc00d89370002 0x9e02c841f16de 0x1a7c3ce83310e01))))))))) (q (q (q (q (q (q (q (q (w 0xac41a08951190e 0x7ac013815b0e4a 0x255466e866306ba 0x25040aa85fd0062) (w 0x1f743f78947119a 0x6c49b8ca5115e 0x20941ff841d1272 0x16420f8b6f1166)) (q (w 0x3e443a40278002 0x1ba4384807f05fa 0x25542f1874f0e92 0x11bc66e8ce30686) (w 0x24dc0138b7d129e 0x319459c81b10036 0x22c44128873167a 0x2dbc49d89391166))) (q (q (w 0xffc000841f083a 0x61c4db401b80b2 0x19c42b280c6804f 0x28940ef89430db2) (w 0xbbc3a7828d16b2 0x255c48587250dd2 0x2804237834314ea 0x337453c803114ce)) (q (w 0x2cf459c802712f2 0x255c0f9841b1332 0x40aa801b136e 0x11740088e4907fe) (w 0x101c49e401b80b2 0x10144ab4027883e 0x4400d802713a6 0x6e390801180b2)))) (q (q (q (w 0x265a018c41515f9 0x57a026c9b5082a 0x646ee86c70062 0x1d441ff85d31c46) (w 0xc667e82728033 0xe64016824b0a19 0x4fc0e98ae10ac6 0x10544d740318062)) (q (w 0x6602680191322 0x105449d404f8d12 0x8ec4be407f8836 0x105c4aa407f80fe) (w 0x9240264089936a 0x262a055c2f1082a 0x28643a385d90dca 0x37440ce804d0ea2))) (q (q (w 0x9042b5404d87fe 0x176457e851f078a 0x44c73f40b38b4e 0x3044da80910066) (w 0x1c740268c650166 0x11740aa80ab02be 0x6c00883f7195a 0xce02c83ff1ba2)) (q (w 0x1361fb8d850159 0x10541ac8af50169 0x2ae005897c8123 0x16400d80330122) (w 0x1d44ae40918002 0xcc66e80910016 0x6c02c83ff0002 0x3e405e810e8067))))) (q (q (q (q (w 0x77c06a80c71286 0xfdc3a887490b46 0x250c06a4075967a 0x1d4c2e786190e92) (w 0x21cc1a982728123 0x2e9c1a7878b1536 0x241c45988a91162 0x16d405a8a1b08de)) (q (w 0x269c4d7810d1402 0x466e893b11b2 0x1d404480910016 0x11740aa803300fe) (w 0x1641ff83f7195a 0x1d02019c01b0022 0x640278c650166 0x6c656801119ea))) (q (q (w 0xffc6e8803303fe 0x15145da401980b2 0x1b4406881c10596 0xaa404d871d0bb2) (w 0x37cc63288b5114a 0x2cbc4d784151322 0x374400c86f5009a 0xffc22e8155057a)) (q (w 0x6c656801100b2 0x6601981ff03ca 0x645be809100fd 0xffc1fb801b0066) (w 0x274200cc01100b2 0x6744288af90802 0x26ba019c11505e2 0x37aa026c9cb0802)))) (q (q (q (w 0x11cc45485a71536 0x34e44e8872d0ea2 0x6400d8115133a 0x2bf2027c0590022) (w 0x11cc2ec85c90dae 0x13c20089b50ea2 0x4400c801b022a 0x2c4ce404f80b2)) (q (w 0x100430c8afc80eb 0x173c6dc807500ff 0x4541ff87530ba6 0x1c7401889cc8113) (w 0x11bc4838bbb069e 0x2b243c58a9b10e6 0x22cc45488b1104a 0x272c089872d174e))) (q (q (w 0x26744de89c31a72 0xc60008cdd11ba 0x1874350823319dd 0x1c4475878f027e) (w 0x2e9c0b28563005a 0x22cc3c588a7035e 0x1cb445487b71536 0x355c0e783f0805b)) (q (w 0x181c30582330dee 0x18d431b855b04ba 0x165401681030222 0xbc434886bf15fa) (w 0x6bc4d089a711b2 0x1f7445487b7114e 0x1cb44588873115e 0x2b614a83b68123)))))) (q (q (q (q (q (w 0x22c44398ae10059 0x1cb44548a9b18be 0x1a4c429802c8167 0x337462f80b30b2e) (w 0x22a43db8a9b0f16 0x22c44398531120e 0x22cc412846f069e 0x6fa016c0010e5a)) (q (w 0x62a059cafd047a 0x26c06340b58bea 0xcf459540bd955a 0x63c2d188bb1ae2) (w 0xa5405685431b0a 0x242056cddb017a 0x2d4056869110a6 0x236c0aa80b309e2))) (q (q (w 0x1c744d888a90f6e 0x2464d7872d0686 0x74c2ad87f30c11 0x2b62988ae306a6) (w 0x2b605685a90051 0x164c2f186411359 0x1c408384bd15c2 0x20f454c878d045e)) (q (w 0x26bc4d089a711b2 0x181c2f288ea80e3 0x58c03885a9156a 0x19fc35f8ddb015a) (w 0x4541ff855902aa 0x1edc3c58cdd00a6 0x21cc29889071152 0x11bc1a783431162)))) (q (q (q (w 0x439688b3104a 0x26bc01681110206 0x286c46c89a71342 0x1c601880590802) (w 0x2442ec85c915f9 0x26c401680fd00e2 0x11bc483834f0e3a 0x26bc39688b3104a)) (q (w 0x286c46c89a71342 0x14c04480310802 0x422e804f19ba 0x6c08a801107fe) (w 0x1892016c01900b2 0x1cb42f588af01f6 0x11a40f28d39138a 0x36e43a0869100fe))) (q (q (w 0x1d4c2e985cf0066 0x7fc026811507fe 0x4402c801b005a 0x91403140118032) (w 0x117400c80110036 0x12a008c3cb00b2 0xc5c34880e1160e 0x29143db82e5063a)) (q (w 0x1cb40c885d11152 0x86c32e81b91556 0x29c41e888b512f6 0x28409887250752) (w 0x243c15e886504f6 0x48c43240199be6 0xd2c023401b8262 0x21cc4ef8ca51bd2))))) (q (q (q (q (w 0x1e2c54d87b71a9a 0x22cc45488b1104a 0x2c144bd865d0e5a 0x16cc00d872514e2) (w 0x37cc00c8a6903fe 0xffc000841d1336 0x284c521890d00b2 0x1c8453e40018022)) (q (w 0x600880010033 0x44ac841f0031 0x62000c01100b2 0x16400089d5080e) (w 0xf2c008800f0022 0x4614b837e8003 0x5a016c69f1495 0x456340318d76))) (q (q (w 0xff2019c0011562 0x1a9c5c840478116 0x110c0dc404d86b2 0x13e14180450086) (w 0xb32029c239075d 0x244a02cc2770cf2 0x246a031c3cb0792 0x18e0318961079a)) (q (w 0x18da038c449040d 0x1ab439a407f8d5a 0x207c5528a048113 0xa407f81648117) (w 0x256c06b82ab000a 0x1e2c4398a3d0c16 0x28144ca88c51186 0x341c2dd81ff0e5a)))) (q (q (q (w 0x26241e5841f0116 0x16ec6198d6712fa 0x107c0458d07064e 0xbcc0d140058796) (w 0x21a42ab859b07de 0x1f3467e87a11706 0x14a40ea81af0f16 0x28140d688b9118a)) (q (w 0x16ec0ff800506ae 0x107c0458d07064e 0x212400440058796 0x1e843cd8b4910d2) (w 0x182c06b86fd06c6 0x7543c5887319fa 0x6b446288c30a52 0x16ec0ff872d140a))) (q (q (w 0x107c0458d07064e 0x30cc00282f10796 0x3b2002c41f0b76 0xd1417d400986aa) (w 0x1fd4046808f05a2 0x1ab439c88c50f9a 0x2bac3d84029881e 0x267a047c8bf011b)) (q (w 0x195431e40918016 0x7e420d8470815b 0x10dc641851c8167 0xb94473831a816b) (w 0x3060058916817b 0x1cea068c6990e65 0xfda06cc6a7084a 0x36e0b5874903be))))))) (q (q (q (q (q (q (w 0x2232076c00b1359 0x36207dc4a70942 0x51c2ba40ff8b76 0x2c393899e8207) (w 0x22ac2488aca820f 0x182c06b82b2821f 0x33da06bc1fd00ca 0x1dcc62f884d02b6)) (q (w 0xab4159828b1532 0x33ea08ac0d71bd2 0x1814305815b18be 0x22c443988a91536) (w 0x21343d18772822f 0xc9415781170a7e 0x22bc05b81150646 0x35c4548a9b1bd2))) (q (q (w 0x22cc3f788b110e6 0x33da05bc5b30e5a 0x1fec3cd884f03da 0x7b408b41158fee) (w 0x45e45888730c16 0x317c3cd815b19f1 0x45c29f8bc51092 0x2dc08a83650566)) (q (w 0x37a4565863301ae 0x1fbc54d87b710e6 0x1cb445988a91162 0x18c50485b30cba) (w 0x23844ee89d71236 0x41c4f089ed0542 0x2de005899f05e2 0x9ec12f82090739)))) (q (q (q (w 0x456093844900f6 0x285426e80531129 0x2dc08a811787a6 0x267c34881070bfa) (w 0x2de4f589db0016 0x126448d811117a9 0x267c0128257022e 0x197408389e10016)) (q (w 0x45435580b6822b 0x267c4f68a090d32 0x267c4f685910016 0x1c944cf40b78016) (w 0x2a3426e41158016 0x1cb454083b910ae 0x199c2d980e91152 0x35346f4810e822f))) (q (q (w 0x22a454d87b7154a 0x45c48d80630e5a 0x2dc333811513ce 0xa8447089dd13ae) (w 0x27842d9800b133e 0x282205bc9ed020e 0x27b405b89810d5a 0x27aa05bc00b133e)) (q (w 0x198c25a89e71a62 0x2d2439689db0cba 0x22fc4f489e315a6 0x43e2d989ef0e66) (w 0x41c4f082a100c6 0x43a08ac0b713da 0x27b408389e108ee 0x195a05bc115016e))))) (q (q (q (q (w 0xd453b410f8d3e 0x4563938242806b 0x61440f87b700fd 0x293203fc65d04a2) (w 0x298a08bc1150efe 0x7cc0fc892f006a 0x1c08a8a4c806b 0xd42368abd125e)) (q (w 0x2c53b8a591366 0x107c1e488c5104a 0x1edc3854007822e 0x4562c284ba806b) (w 0x45e21b80b50379 0x4e61fa842b0485 0x22020a0c0a11525 0xe5a0a1c27b04d2))) (q (q (w 0x51e1ec814502e2 0xf6414882c3072d 0x1dac3908242829b 0x47c0a6888082a7) (w 0x22020a6c3a70256 0xea41328275142a 0x25d41cb8383029a 0x449783d3000e)) (q (w 0x22020a6c38f0202 0x49c0a3826504ea 0x265450a8142828f 0x22a43db86370d5a) (w 0x25d41e4865d0e5a 0x49c1d48241028e 0x4043b5814d12a6 0x17f41c7872100b6)))) (q (q (q (w 0x27a4000892f07a6 0x197401a86cc828f 0x5341408a6a829b 0x26520a1c143132a) (w 0x1c0a689530892 0x55e1e4838f00b6 0x25d40a9875114ea 0x54e0a389e90bfa)) (q (w 0x254c51087711085 0x10c42248083139e 0xf4c02c8a6b0b66 0x1f0c5408a208107) (w 0x22fc5a283a31206 0x20c4ca86ad0e76 0x1dac1c1805914d6 0xffc2fe872f0b66))) (q (q (w 0x2fc1e98c67028e 0x4497839700fa 0xe3c080815313d2 0x1404584a280b3) (w 0x2932045c3cb000b 0x16602c81478e4e 0x114402380d50e91 0x123c34f887a808f)) (q (w 0x20c329806714e6 0x11c1ba8d9b012e 0x4ac1d48727149a 0x2ec453580591102) (w 0xe5c03e819d0e4a 0x107c2dd800712ea 0x1b744f48a7507a6 0x45426b404787a6)))))) (q (q (q (q (q (w 0x314431b848f0576 0x22fc29a82b715d6 0x5dc39d8add112e 0x220452686ad028a) (w 0x9d43938a6b132a 0x90413b826f04ca 0x25d41cb807d008e 0x27a420f85bb000e)) (q (w 0x38440b8400794ea 0x11e09383d3072e 0xf240a181570751 0x49c0238975142a) (w 0x27a41e9800712a6 0x40a3400794ea 0x1c844f48007125e 0x47c635400794ee))) (q (q (w 0x16620e8088808f 0x1c9c5268001007d 0x27a40038a6314ee 0x2af435b892e800f) (w 0xfe4e78727149a 0x301460f89530856 0x1c1e7838f0202 0x5640cf831e80cf)) (q (w 0x66406a82ed09e2 0xfcc1fb83f509f6 0x2bec23d82231762 0xfc1d889650c36) (w 0xe941f581310082 0x2ec414a888100ce 0x1c843938abd1206 0x34641c781010e4a)))) (q (q (q (w 0xfe00383cf07e6 0x29dc53987590e8d 0x3012020c4131816 0x1c1e7895307d6) (w 0x273c21583f480cf 0xa7c19f80670082 0x9641c7810100b6 0x25d41e680071a32)) (q (w 0x10655e892f007e 0x26540f282510051 0x29cc21e83710bbe 0x4dc60583a914ee) (w 0x67408685bf0826 0x28dc50389031202 0x186c1f98727149a 0x5449783cd079e))) (q (q (w 0x10409c89cf045e 0xfc12c8abd12ea 0x40402d80071a32 0x5344ca4029871e) (w 0x254c21f821903c6 0x10414c89650052 0x24bc01f8975079a 0xe3c080805b157a)) (q (w 0x1c1e783b11a32 0x25d41e681428053 0xa4029888104ea 0x2af4497810107e6) (w 0x296400383cf071e 0xa62088e2c800f 0x27f201fc03d01d5 0x16ac39940418d4e))))) (q (q (q (q (w 0xb7c0d4831a80b7 0x90a033c51d016a 0x69c05a4007800e 0x14ec1af870680fb) (w 0x2263aa87488107 0x7600e80d507ed 0x1d2400e885507e9 0x22642f3401d8e8e)) (q (w 0x40635a800681ab 0x1a08ac6e9000d 0x2e2443a411f946a 0x4de2d685608257) (w 0x1a09cc42b07ed 0x192400341438cd6 0x54e3258006828f 0x1a0abc651000d))) (q (q (w 0x19b400341598ce2 0x57e33a800682b7 0x1a0b0c66f000d 0xa5c003416b8ce6) (w 0x5c6377800682db 0x1a0bbc6f1000d 0x1bac003417d8c86 0x60e25a800682ff)) (q (w 0x1a0c3c29b000d 0xa74003418b8c8e 0x67e5ca8006831f 0x1a0d0c9f5000d) (w 0x230400341a787d2 0x6d66988006835b 0x1a0dfcb11000d 0x2dc400341c39aa6)))) (q (q (q (w 0x72e6688006838f 0x1a0e7cd37000d 0x1a3c00341d19676 0x79e6da800683ab) (w 0x1a0f5c4f5000d 0x3a0c00341f38bf6 0x81e403800683f7 0x1a104c685000d)) (q (w 0xef4003422b95a2 0x8be5088006845b 0x1a119cdb7000d 0x28f4003423997c2) (w 0x4600880068477 0x1c02003c7ff000d 0x1c9c445423d86aa 0x90e00088870016))) (q (q (w 0x31a122c57d0ae1 0x394c18f82df0612 0x2840c481ab1612 0x32b421b85130a36) (w 0xb60168a4e8493 0x31a125c00b1369 0x32b445a40c7995a 0x76e65681da849b)) (q (w 0x14ca127ccad06e1 0x32b40db4259995a 0x96e65684ee836f 0x13e212eccad11cd) (w 0x32b427b4263995a 0x9ce6568b0884cb 0x6b20cbccad032d 0x32b457841ad995a)))))))) (q (q (q (q (w 0xa066568dae84eb 0x2bea145ccad0f55 0x32b4705428d995a 0xa566568d328523) (w 0x216a14bccad1179 0x32b4149429b995a 0x3ee65680fa8527 0x2f205accad0169)) (q (w 0x32b408b40bd995a 0x19e6568066822f 0x1f206dccad01b5 0x394063407d995a) (w 0x11f423f833703b2 0xa7e1ec8238853b 0x11b2151c3d708fd 0x26ba155c45703d2))) (q (q (w 0xabe533800b0e42 0xac60058727135d 0x1d12159c14b14a9 0x60c08142b5822a) (w 0x83e107824e8207 0x62408b42b788fa 0xaee12e8273060a 0x8e215fc2e9018d)) (q (w 0xf4c1d842c387aa 0xace159800b135e 0x2762165cabd14a9 0xf340a642cd8e4a) (w 0x1a9c0468e0485a3 0x468c89e485ab 0x26bc39381871492 0xb66159892b0016)))) (w 0x44f283cf1809 0x2c4d782b31256 0x5db 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,5704785945),(1,8117522257818525302825),(2,4612122903329129078809),(3,17114734761),(4,89464680070537568997154854),(5,53),(6,64681442464492038264176656),(7,2080948),(8,140203907399849),(11,128657491853445),(12,17047134332),(13,1144013822027341973),(14,9445881487010913681564),(15,128657491853459),(16,128657491853475),(17,1080952980809744496),(19,837755300987019325),(20,1711436585461309485),(21,8560226109437932511365),(22,8855464092652247294036),(24,8892398116500149739653),(25,116559574474777),(26,15385147564608570368041),(28,128654404575399),(31,62870636617056572025176197),(32,111225787599528249327460393),(35,6789217058628868137096),(38,309519165554710299263505899545),(39,4624867288895605745295073609990277),(40,131403183644839),(41,12349382819),(42,39035750039568),(43,905319193217540233),(44,1711436584656052269),(45,1711436585126076507),(46,1053962173263577112),(48,84627943571740694122012677),(49,105564391800889),(51,584366036150313937223810293917),(54,1135009372758876221),(55,402938189067800922036604726385014770630660),(56,66497598579369994469146769),(58,12483723322),(60,995364242830393397),(62,7121285480700766822549),(63,37782658398018768581427229),(65,111225344855152483302187025),(66,92369782481033),(67,8560190076241323565208),(68,140204712902849),(69,563003284097572889),(70,1896077572308312105),(71,1715933587213492265),(72,12886376512),(84,465517444485211665817465389188),(85,12081004588),(86,13134644792563807584292),(89,96717644530285398955761693),(90,7121285480700766822554),(91,9298023790596242014249),(94,584378730055891841214181515404),(96,12080840728),(97,968376734759157907),(99,11678236816),(101,2081021),(102,968376734759198867),(104,1711436585059000412),(105,229254349103172),(106,162185415049262),(107,58492035665299827319150884659315023889),(108,14020088508101261893661),(109,9445881516148039049360),(113,1148557006153941176),(116,1878056576125411401),(118,1753268),(120,84626873552490330859929619),(121,6678423984951788412956),(125,1053962173867958469),(127,14020088508101597437981),(128,17114734785),(129,972895730502148243),(131,14295760960),(132,84626873593025476553809925),(135,13134644792563807625284),(138,17114734831),(139,66498041364285305107202188),(141,1135006073687121981),(143,140203504746662),(144,98967321321529),(149,940883397108625150524043042875),(150,64079451742694310860136532),(155,1531292598890307604),(156,106115422920858),(157,8892235962171398496401),(160,66498779238551853317988485),(161,16175145189),(163,15973810374),(166,563005482516979753),(168,126941380519149862096740397),(169,15973810342),(171,15973531814),(172,16175145161),(173,15638241481),(174,139100771573917),(175,15638012073),(176,15638241449),(180,37782510914144219571716116),(181,16175145129),(182,1384615),(183,828761848245551165),(184,17114718443),(185,8117409660680814141588),(186,105565465550912),(187,17114718383),(188,8154384221869138354346),(190,16040927399),(191,16175194287),(192,14362779772),(193,14430052551),(194,11806208965891655467037),(195,1368227),(197,16040648871),(199,1433767),(203,986391133604241540),(205,17113669727),(207,125908511432870),(208,140203505025222),(210,138550612820008),(211,118761685852307),(214,12953264272),(215,3383611),(216,103366643785891),(217,1148557005280903220),(218,140203907653830),(219,132503030833310),(223,17181958385),(225,17114833137),(226,4543725272290011680786977163198560),(227,130857454723273),(229,1031417234541813906),(231,14430052505),(232,122060220735638),(234,132506923262125),(237,122607426191521),(241,7932969249789632159904),(243,14430052521),(245,999917878962102422),(248,84626873593023827017891857),(249,15570878627),(253,140203907424454),(257,1582186419313723367543556622385158),(259,9445818464107209531561),(260,1148547663123669165),(263,1085473624947957913),(276,1008911880453062808),(277,130857253019814),(278,12349284496),(279,118211795820697),(280,1711436585461702716),(281,15369552041),(282,111225344855154133039439913),(283,1860009738398629923),(284,1507497),(285,1482921),(286,111225344864161882049978409),(289,729663412841750553),(290,999917329072070854),(292,547231461933678811951114969221),(293,16107602032),(294,102815948316816),(295,132504104607902),(297,1139539363417530501),(300,131403519107230),(301,112710814679172),(302,7121285482900595490973),(303,596758432495701573988391297157),(304,8707732492637753811089),(305,129203489095812),(306,120407396073604),(307,111225344864155832655814697),(309,15033860192),(313,106114751766686),(314,9445602261634053841053),(316,37783101322573159686701104),(318,9408979008708549238941),(320,118209849442448),(321,1026919682631073957),(322,563009334029287480),(323,116556554731572),(325,97318457319579),(326,106114751733918),(327,161631296610338),(328,72845344643623477803466892),(329,95668317429913),(330,1153061705292939448),(331,77077913403051059659079840),(333,106114550341785),(334,9445602263833815343255),(335,1384601),(337,1153027620096704665),(339,125357748199465),(340,1053965472738410592),(341,96716463916148333211803677),(343,15033401440),(344,15034130528),(345,15033639008),(346,140754603090142),(347,77380144655277889709940889),(348,16912908412),(349,8117436689976502100125),(350,103366643654803),(351,1058448728246173840),(352,3088737),(353,1581225),(356,8560118005452542083217),(357,123157450268768),(358,1008905833608454240),(359,596749063320599560612287324293),(360,563005481778749465),(361,815240603533221972),(362,4612194980714644873257),(363,1153061708514549982),(364,15033720928),(366,7084364968756828586048),(369,1531279404348022804),(374,8264880021682363564117),(380,99516272115740),(384,8264871014483444801632),(388,515045020690834944425465094277),(391,71636086715060426458071173),(392,131956697014313),(407,8264956589474239889504),(410,71636418769958504596865160),(452,1080969475564863656),(453,8855234388183685071007),(456,12953264278),(470,1153027620096876704),(473,96718677547956825762406441),(474,123616244075262640916799494),(499,96718234826097956214775833),(505,14429913235),(509,66498963701488990584733843),(516,1135006073687089211),(524,402938189067800922036604726386664038072329),(532,69217681669002059599462444),(550,6936804533563640979589),(556,141303418986592),(570,468424944486121492),(572,1139539363417579677),(586,454910296507842580),(589,11953868503918762827780),(590,11953940561512800755716),(593,96718677692073663508447261),(598,111225344823623436009480237),(599,1026937276696404100),(601,2670663),(603,14362935495),(615,59243748473238045546578053),(617,1697925785505669180),(618,67405547480326508163293320),(629,14942340130748496445506),(630,869298635421351964),(644,139100771557530),(657,2877899262524307783696),(663,8265010643660253265948),(667,9335038892430503157900),(672,12396716473473078755344),(694,8191327245212867690548),(699,999917878962077849),(718,99516003680280),(727,1711436583984922653),(732,12987016787980898795549),(750,1135030266232471708),(751,9408924951217289167008),(752,9445602261634590810272),(759,70730204146695338711990296),(764,1008928926708973726),(774,563007134200463416),(777,8855252395984117997680),(791,9297974253752610160668),(802,9298113881829370470453),(827,8449577152597792981016),(829,9298190421031528144920),(845,13134563722822712401961),(848,65305546110558776927524043133746167844),(852,116560380067924),(856,2271899778577775274351287710793772),(864,1053962173800874068),(870,27918139448),(881,16175194347),(901,13134644787616005070889),(917,1715930838434521124),(944,846779546430898329),(945,70730425507637967457575008),(948,815242252061605928),(950,6973553838894898053144),(953,14647012050793696116740),(955,1711436583985127484),(957,846777897162416149),(960,15089787958356128956422),(962,815246651652546713),(964,1080989263283986477),(965,3547417),(968,3252489),(969,3350793),(972,3350797),(973,14351918195407746891782),(974,14462598659850004201478),(976,14794640053176776130566),(978,85838345315541998721253396),(980,1878052727834763290),(984,1603343596529229865),(987,3416421),(995,37783101282014371540017193),(998,3547421),(1002,4612194980717128228937),(1005,1053962173263904832),(1006,3481969),(1007,4612154448317998538793),(1015,3547433),(1016,6678405970553278930968),(1024,1153061708313092311),(1028,1603340847951945795),(1029,111230584243884722607489072),(1036,14020088508100792393788),(1038,89070240825423),(1041,2535568624824531810044838058237984),(1042,3547457),(1045,3219781),(1046,3252549),(1047,732949363141861793286708338696),(1049,3252551),(1051,32644834507269867032854596),(1052,3514697),(1053,3219821),(1054,14352044320389790793794),(1056,14610298737421724516418),(1059,15053020595190753755202),(1066,131403183644834),(1068,98967321255961),(1071,774708206148550700),(1074,139648849559684),(1075,89464606297072073175277604),(1077,1026909785281298532),(1081,3514721),(1083,3088741),(1084,9445818464106941382765),(1091,954852191243370580),(1093,810737003167514676),(1098,864780198695960640),(1103,729666712316706840),(1106,1008895386771816544),(1109,1711436584656216141),(1110,328785314464317460),(1115,995415926722896029),(1123,65894279507321682803384404),(1135,508942496047636512),(1140,15532721522146049073188),(1147,837768495126552637),(1154,106114550341789),(1167,120409476784285),(1186,96717644530288698296041503),(1201,96716463916146682937712657),(1202,118209178165392),(1204,89464679867871187450511368),(1215,756688307866116120),(1236,3984965149814021595204),(1247,837758600931737658),(1273,111225344864159682825420845),(1276,8117382639083049926789),(1282,1711436584387616797),(1286,99136086609449551411879961),(1290,12147957907),(1314,139653681987788),(1344,1531279404817883209),(1346,34155991763765506775162905),(1351,9297974255401676275756),(1355,111225344864155832655675433),(1356,2150158270771006118228631549427716),(1357,3416405),(1358,2271867584580155762065474714730502),(1362,3416445),(1363,851283137400242204),(1364,2292174757820739162940200003551238),(1365,76774906955189633609343124),(1367,3514709),(1368,14228553812),(1370,4169401060404647886880),(1372,206713085501481),(1373,1661887643107762244),(1374,14429888665),(1375,12987070831177568067609),(1380,3547445),(1382,119687825596956837415600194),(1385,3449209),(1386,8412553066102185599013),(1387,12986944728738130567197),(1388,3121521),(1389,3579091739247865626692),(1391,4612122919274463854624),(1392,12987016787982039982112),(1393,2150158270771006118235229424582662),(1395,12147720276),(1397,3449189),(1398,1135006066506440733),(1399,110514274730036),(1406,1053962173263806516),(1413,732891937394475107832152924165),(1415,544750141209182833666945351724),(1417,4612172460519766851664),(1418,846776247090577452),(1420,206714964475945),(1426,1697916440126726212),(1436,102816485318810),(1438,103366643802285),(1439,103366643671197),(1440,8264992624863697272860),(1442,3449173),(1443,209463139803156),(1444,206713085427753),(1453,123314344747336099095494722),(1457,1531277205324406809),(1462,11806208974137992618001),(1463,206718655463452),(1472,563009334029025336),(1473,23576378033472625478598662),(1475,92369177747509),(1476,1711436584387567645),(1478,1711436585059000380),(1483,118209849376921),(1486,250093207523047756379608817689),(1489,3088665),(1490,13909097250749998612500),(1491,3837174986504583430164),(1492,31435797881084508140503048),(1493,119859250946199),(1503,32644834507258870775586852),(1504,66498041368780108373065868),(1506,2271892346101135253292025345753104),(1507,14429913241),(1509,13134590744420476624932),(1512,107598567396306945705582628),(1515,118209849376915),(1516,12987016787981905764384),(1519,31435650271097623081779229),(1522,12349350047),(1524,7969961814927749578888),(1530,1711436585461653564),(1534,4612172453920414867481),(1535,1261038683667202055),(1537,1531292599292960788),(1538,7121271974300132548756),(1539,1711436585125814331),(1541,563012082606768184),(1544,864785694038827049),(1548,17047134308),(1555,96717644530287598515855377),(1556,3088753),(1559,105565196329001),(1564,309517654397525850770360270873),(1568,139650326143129),(1569,111225344855152483302449200),(1571,12349333657),(1574,8707854109071897624645),(1577,1711436584387829820),(1581,14429986969),(1583,1531277205727518740),(1585,8560284664479895593158),(1586,129205234262189),(1587,12349464745),(1588,1387141674136084521),(1590,13134590746069945851940),(1591,123157449834592),(1593,9445602263283522707616),(1594,59243896047190635223023749),(1595,121510733250747),(1597,9445872482560236691616),(1599,9298226489421435977940),(1606,6936804533563640938629),(1607,871615572835525052887711981598),(1611,1947304459941199242945950717706246),(1612,8264956585624875040796),(1615,8117540287062857556101),(1628,140203907358895),(1632,31435650230548181924626452),(1633,129205167038621),(1636,96716463916148333211934761),(1638,96716463916148333211803673),(1641,500944827835635266165339582521501240598536),(1646,508942496181854240),(1650,58337349296971247539880077),(1652,732891937394493123879929782280),(1656,193520556802127),(1660,12986944727639021322271),(1662,1261038684137005063),(1663,732891938021731961982089986073),(1666,96717644530288698228932637),(1667,96717644530287598515912729),(1669,31435650271097073325965341),(1671,139098421887000),(1675,13134568226422339739683),(1676,12953493670),(1677,980554900165229981190756499462),(1679,215511728996398),(1680,111230621285991657998450736),(1682,9335119974267567374380),(1683,1711436585461579853),(1684,1711436585461522509),(1685,544751954893154745179134206100),(1694,207996898847158477818741964804),(1700,448166334445281627679515459600),(1701,13134550210373489074181),(1711,1697916440126726180),(1712,102815948316826),(1715,563003283292266521),(1719,9408924951217557668016),(1728,1711436584387780668),(1730,117658147291287),(1733,37782510954696407897055257),(1736,7822284272946888998961),(1738,562996686692261913),(1740,12349333651),(1742,229256563753020),(1744,8412530538214551486492),(1749,6973432263148254756896),(1763,206715165876265),(1765,14020088501504527933500),(1768,120409141239965),(1769,56826413396900891879309452),(1770,563009333559468052),(1771,229256563884124),(1775,12544348973407935168532),(1777,1715930838636208164),(1780,1531274456545304595),(1785,102815948365981),(1786,8855247895676850700337),(1789,23958716472),(1792,1026937274548166740),(1793,8154023889913651175460),(1795,4612194980714644840484),(1803,1080989266169692265),(1807,1148550412104351937),(1810,101166211080339),(1811,4612154448318334083113),(1813,1711436585125814317),(1818,34155991763765507781926937),(1833,507612242114560930430376452229)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2369359 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbb4177c7271491 0x253c64c800b135e 0xb6616c800b135e 0xac452485bf0509) (w 0xabc53289910d4e 0x1954637428585b2 0x299400589af050a 0x2c11d89ae850b)) (q (w 0xa141e6897105b3 0x1cd2142c2b31256 0x25c413b8a610e56 0x1a9c159892b079a) (w 0x2c4d78a651322 0xbb61428241055e 0x9dc396866312e1 0x302c45f8a6115a6))) (q (q (w 0x1a9c17682af0e6a 0xa141578a651322 0x347a13bc00b135e 0x16b4433869b0d42) (w 0x1ccc38087ef0f6e 0x22fc44e88b31152 0xf341aa808d0e5a 0x24ac1208a2f13fe)) (q (w 0x264435382850566 0xbb65328655055e 0x4e6197818d0271 0x4e44b882ed18dd) (w 0x104421289cb129e 0x24ac00089e504ee 0x2c4d789910566 0x26bc1778285055e)))) (q (q (q (w 0x61c68c41398016 0xa160808a6884ef 0x417741398272 0xacc495813913ca) (w 0x31a09cc00b135e 0x712159c37506ce 0xec468c81670532 0x10f423d829b142a)) (q (w 0x9ca0b3c9e50272 0x26bc4f28167188e 0xf341e183c91256 0xee416c89710272) (w 0x716333860c82cf 0x59c16c8971143a 0xf746b742ed855e 0x16fc6ce42ef86f6))) (q (q (w 0xb3439642f3855e 0x59c16c82f31152 0xbce08a81c6859b 0x292400582cd135d) (w 0x107c14289e4859b 0x1d8a142c2af059a 0x2f609c81b9017a 0xdec53487590901)) (q (w 0x24ac00089e50a5e 0x292409c82f1050a 0x465c89e4859b 0x253c166890514d2) (w 0x2924495800113ca 0xb3c15442cd850a 0x374466188a50312 0x4e46f982bd1672))))) (q (q (q (q (w 0x14bc1778a6885eb 0xa14135813905e2 0x2d0417a42ef859a 0x2c4d7813905e2) (w 0xbb217ac285129e 0x84c09d80710b4e 0x272c20383d3045a 0x2c4d7812705ea)) (q (w 0x253c16682ef13ca 0x4ee09c82af050a 0x292400082cb1255 0x24142d38d2a850b) (w 0x2a944a78c990e66 0x1cb460588a90826 0x3464530818f0d3e 0xabc0b382770e4a))) (q (q (w 0x25c409d8a650cc6 0xa144f2843d05b2 0xaa2142c26b0272 0x6240c880c7066a) (w 0x10b40e081170076 0x972154c1390142 0x92405e42cb8606 0xb6403381c1009e)) (q (w 0xb2c13d80a1085a 0x13e09c827f008a 0x2294027830d07e9 0x4e421681b1057a) (w 0x374a027c2851396 0x10b4105890504e6 0x10b412e8316817b 0xaa445b8c7e84bb)))) (q (q (q (w 0x2f4157872f060e 0x13c12e82df05ca 0x6c415e88a50142 0xa144e58139085a) (w 0x974130824c84bb 0xa144e58139009e 0x198c0b3872c809f 0xb644b8813b14ca)) (q (w 0x375c34f8c6e82cf 0x299413581671152 0x253c2df813b8276 0x13e1578a49009e) (w 0x1b340b3c69f1bad 0x4ee09d82ae84bb 0x253c6f9830102e5 0x4e409d85a70b7e))) (q (q (w 0x24ac15782851396 0x292402789e50002 0x50459e8904809f 0x13e158804e8273) (w 0x82209dc1911ac1 0x364452741418d7e 0x9862d98cf08413 0x8400f80171039)) (q (w 0xa162c3804e84d7 0x13a10ec21d009d 0x1d4c02742a98eb6 0xac63ae804e855f) (w 0x13a166c589009d 0x86c02742d98ba6 0x85e10b804e8437 0x13a176c5cd009d)))))) (q (q (q (q (q (w 0x174402742ef8eae 0xbde2e5804e85eb 0x13a17dc547009d 0x17ac02742fd8bda) (w 0xc062f8804e85ff 0x13a181c617009d 0x153c02743078a9a 0xc5630a804e861b)) (q (w 0x13a18cc58d009d 0x160c027431b8b02 0xc862bd804e863b 0x13a110c221009d) (w 0x171402743238b86 0xc9e2f4804e864b 0x13a108c211009d 0x88c027420d841a))) (q (q (w 0xcae314804e8447 0x13a197c61f009d 0x188402743358c46 0xce62fe85dc809f) (w 0x8a219ec5fd0bf1 0x17f43b542298bfa 0xd062fe85da867f 0x1d92113c5fd044d)) (q (w 0xf5423f43458bfa 0x40e2c28102868f 0xada155c4050555 0x107402642b787ae) (w 0xd2617e8744809b 0xd3e0058721134d 0xd4e4ee80011245 0xcba1abc2fd0019)))) (q (q (q (w 0x912073c33501ce 0x1c9c4d342458306 0xbdc197435b8016 0xb5c13542f785f6) (w 0x2c41ab8a4284d7 0x139426f80bb0172 0x195437f42d789ce 0x28fc29585250d3e)) (q (w 0x1a7c55d832f869e 0x35221abc34f147e 0x2ec05c80b11502 0x269c27384e509be) (w 0x21bc54d85b30016 0x28a41a78a3f04c2 0x2af4491436186b6 0x3415489dd0002))) (q (q (w 0x2c4d383611486 0x137c05d80b90162 0xd6c51484e709ca 0xaa42bb835286c3) (w 0xd6c514831b05ae 0x139400681831486 0x2c405d80b909be 0x7ec19f435389ce)) (q (w 0x340c18a43069e 0x2ec05c84df09ca 0x7ee1a984e70162 0x28ec392869f1465) (w 0x16cc58981fb0eb2 0x2c4d38a4306a6 0xd6c51485290a4a 0xd8450b834f147e))))) (q (q (q (q (w 0x2c39289a683f7 0x290c179800c86a7 0x137c05d80b90162 0x360ac84e709ca) (w 0x2c60c1831b0ae1 0x14a429285b315b5 0xd3c51f835b1452 0xb5c15a8a428173)) (q (w 0x56450b84910172 0x28cc0fd835b1452 0x21e441b40bb86a6 0x285c08a865b0922) (w 0x149c292800d1486 0x28cc0fd835b1452 0x9aa05dc0bb06a6 0x4540fd82fd1002))) (q (q (w 0x28b405d80b905f6 0x285c1ad8a290922 0x290c1a98a33001a 0x12440588a16801b) (w 0x28b413082d706ae 0xcbc32a88a310e6 0xd4c519800d1476 0xd6c514834f147e)) (q (w 0x2c61608606801b 0x2e639d824102dd 0x2ee48a80011301 0x11fa0b7c7211265) (w 0xadc15141fb84ea 0x316062838a84c3 0x12da115c16d0455 0x9ae119816d17ae)))) (q (q (q (w 0x210213ac00d1705 0x343cd42a3801a 0xb06006879c856f 0x1e0216bc00d0f41) (w 0x3442342f3801a 0xcbe006883c85f7 0x1ac21a7c00d09d5 0x345714353801a)) (q (w 0xd6e0068c9686af 0x80a1b0c00d16b5 0x341da4203801a 0xd960068a9c86c7) (w 0x2f121b3c00d1531 0x34566436b801a 0x36006852286db 0xa8a1b7c82b0935))) (q (q (w 0x1cb21b8c49b105a 0x141435943759abe 0xe063938a5286ff 0x34621c1c00b1372) (w 0x1c944dc4387831e 0x8741d6438b8016 0x2c64538438d887e 0x26e21c9c3cd0716)) (q (w 0x24d452f800b157a 0x2af452f43958726 0x7040c6812c872f 0x97a096cdf30376) (w 0x1b02018c2cf0062 0x2cf4145425f9986 0xc3c06f80c68517 0xc7c18b851905be))))))) (q (q (q (q (q (q (w 0x2840c4825f0516 0xfec443827b13f2 0x10dc1698dd1025a 0xeec3e340df9be6) (w 0x20604082c6825b 0x291a12fc2fd0e91 0x1e144d5428b972e 0xf2c1df896d124e)) (q (w 0xf3c23e42c78792 0xc7a187c43104e6 0xaf428d888704f6 0xec218bc43101be) (w 0xbf45234399873e 0x1d8449380050737 0x6341d4894b0772 0x2b9c18789e101ee))) (q (q (w 0x3de21883f703be 0xb4c18b851718e9 0x3dc0cc888701be 0xb7c063809f0362) (w 0xfd417286c103be 0x3de21883f70b46 0x9ec44380f90731 0xfdc0d8874301ee)) (q (w 0x2c439640f78862 0x23a445f87328163 0x3dc3a342d38d3e 0x88c06340f794a6) (w 0x3dc3a442238422 0xf3c0fd40f794a6 0x6fc52941fb8892 0x1aa218bca4f061f)))) (q (q (q (w 0x8ec4b643998caa 0x2b4c1cc8dc7073b 0xc5c2098735117e 0x3dc4e3872114a2) (w 0x11fc5f28272873f 0x278421e83cf08fa 0xb1c5c0439f873e 0x271c0fd89e1080e)) (q (w 0xe643908a5101ee 0x3de1cf894b062e 0x11f2163c1271781 0x251218bc21104e6) (w 0xddc162439988ae 0x9bc1e8816d02d6 0x3dc187802c84df 0x89a016cae70e4a))) (q (q (w 0xeb45f2847d01ca 0x67454289e1079e 0x292c32a802d131a 0x2412072c927149e) (w 0x38d207bc3ad070e 0x3dc4f042278806 0x249c072894b044e 0x292c32a802d131a)) (q (w 0x2af452340e5949e 0x1d12072c0e501ef 0x294c13c86db0736 0x292c32a86a315ce) (w 0x89e016898d0806 0x89a162c08d0739 0x293c01689e10412 0x844146422781ca))))) (q (q (q (q (w 0xdde1ed847d08fe 0x2b9c01488e9117d 0x26341bb896d04a2 0x293c0728227005a) (w 0xcc4b640e59496 0xf7c0b6828a844f 0x25b44f08227124e 0xa416288be844f)) (q (w 0x2634113844114a2 0x3945278a4b005a 0x294c44e8d2081cb 0x3941aa8227811a) (w 0x1954016898d0d46 0x9d2072ca4f1496 0x7dc1d987010666 0xf2440f889b03d2))) (q (q (w 0x1954351803500fe 0x252c4f08209073a 0x10d4219842b14a2 0x292c016898d11e2) (w 0x1fe07289c7149e 0x25b2072c74714a5 0x1a8c104823b044e 0x292c32a802d131a)) (q (w 0x964072402d949e 0xf3c23e847f17ca 0x1c94187807f005a 0x4b203fcab1005b) (w 0x1362072c9e10c8a 0x3102096c4db0a22 0x2e431b41e987be 0x7de16189ee8173)))) (q (q (q (w 0x24d40fb80010701 0x1e452941e983d2 0x14dc2e3807994fa 0x17542ec807883ef) (w 0x6c4dc81f7148a 0x27bc21681b9022e 0x7a4007401b9be6 0x95c585407992f6)) (q (w 0x95434f8c38822f 0xaf443241f78782 0x8266f9831f0142 0x37cc0c6824910c9) (w 0x19c22e801a844f 0x2912124c42d0596 0x922113c191044e 0x89c21683f90616))) (q (q (w 0xfe4182801a8493 0x10b422e82490412 0x291200dc227016a 0x6e00d851b123e) (w 0x29f409c81f714a5 0x29ec4dc8a7112f6 0x9ec13f82710da2 0x2f44328a450522)) (q (w 0x24d40c6819105be 0x75c03389050352 0x2aac10a80b5043a 0x6c15d8df3085a) (w 0x145407580c680cf 0x394c01d831f05be 0x6340c48865008a 0xee6f980a7037a)))))) (q (q (q (q (q (w 0x1f401d8dd11489 0x10b400d82bb00ce 0x120a00dc42d18ca 0x24fa01dc4590442) (w 0x1c9c4934067816e 0xa14183832a80fb 0x5b45cb8a5a816b 0x4ac4df40b787b2)) (q (w 0x4ae2cf833c817b 0x4e611082cd02f5 0x2f5a0bdc00b1275 0xa2471241a982da) (w 0x7de1e98c4683af 0x1692015c5510055 0x88c24141dd83ba 0xf3c060420988b2))) (q (q (w 0x2af44c7422787ae 0x9560fc8bd88493 0x14e454b819b0c09 0x25f412480ba8337) (w 0x9b613684288177 0x25f405d87271319 0x9d6393897c8177 0x263a05dc00b0175)) (q (w 0x25f213fc915178e 0x9d2124c00b0492 0x1d3213ac98d0016 0xa2e08a824f03c2) (w 0x362a148c6630c19 0xa2c3a682090bc6 0xa444cb8759022a 0x256c0c783cd1336)))) (q (q (q (w 0x16fc1ff823b075e 0x266413a838f09da 0x9fc1d880bb0e42 0x265c34f8dd48413) (w 0x2ec14a82a90eb2 0xea407e899b04ea 0x266410487251326 0x76406342098e42)) (q (w 0x82610480aa83b3 0x97a13fc3f3131d 0x2ec4cd825f8552 0x16145f4428b931e) (w 0x5a438e89988523 0x9044be82830226 0xaa089c95b079a 0x16cc169899702b2))) (q (q (w 0x9b44c987211332 0xec40c789650226 0x60c0f3895b075e 0x11401e8291122a) (w 0x9d41f9805310be 0x263c14582090482 0x199c1e68cfe8057 0x22b411c895a807b)) (q (w 0x261c13a84ed021a 0x4f412489150056 0x44e05d800b0762 0x264c3ac87d5132d) (w 0x26640898725053a 0x25f468c83b10e42 0x9d405d899b0016 0x9d2089c02b130e))))) (q (q (q (q (w 0x261c1048241092a 0x9fc136402b8056 0x824086802b1326 0x346414e84ed04ea) (w 0xe3c1d881130552 0x92448a402b8176 0xae4cd80ab0056 0x2ec01583cf0155)) (q (w 0x2ae0f68cf88057 0xcf205dc41912d1 0x245a089c5a303be 0xc842b8416980fa) (w 0x92611d817a8413 0xdaa136c4450055 0x16cc6eb40d781ae 0x24c3cc82fa84eb))) (q (q (w 0x9fe216802a8127 0x245a145c37b0055 0xa564d582918002 0xaa15dc5b30e65) (w 0x16dc69342c598f6 0x4ec6618afc8597 0xc6414282948277 0xa563538700850b)) (q (w 0x8a166c42517f9 0xd02011c613191a 0x1cea12dc25b04ca 0x106353804115b2) (w 0x2a2132c0011259 0x2a60dc827301ba 0xf2c48b829f0241 0x257217dc72d0243)))) (q (q (q (w 0x198433389b5000e 0x318c64f812c860b 0x69c57e80fb1116 0x15f42f981a103e6) (w 0xc144d2824515de 0xbec32989b901da 0x26940e7891681f7 0x3ec4d583050002)) (q (w 0x48439689b901da 0x1c1c19486fe81f7 0x686362802a825b 0x244a17dcaa51155) (w 0x6d4008892d0cba 0x8ac4894011926a 0x248432d8667125a 0x24d408a80110306))) (q (q (w 0x19dc49640119252 0x24c432a897f0cc2 0x12a008c9290022 0x17404c84a50742) (w 0xc6a02ec0770be6 0x1c843a48571067e 0xebc1db896500ba 0x5dc00589171a32)) (q (w 0x24a40c1811f0dea 0x24a40c18157126a 0x24a40a783b680bb 0x47e6fd87b08133) (w 0x227c02e827b0056 0x67c49680630022 0x24a411d89131a32 0x17604c800b122e)))))))) (q (q (q (q (q (q (q (w 0x2fd204cc08d02a1 0x2464552816f080e 0xac134823f05c2 0x7cc0ad892d0132) (w 0x60c0c381570db6 0x69c44f82771236 0x245c494823b1226 0x5ba0a8c0110016)) (q (w 0x54444d41b58d3e 0xd7449681b50e02 0x55c48d815b0db6 0x227c13b81f3030e) (w 0x244c0c18011034e 0x2c48b89290476 0x1f740da870082a3 0xd7439686db115e))) (q (q (w 0x61c48d806302ae 0x244c0c1801104ee 0x24a400589170476 0x1cb41dc83b082af) (w 0x1a7c39988bf15a6 0x53c39089330b66 0x245c0088157113e 0xc6c2be89270016)) (q (w 0x245c2ce892902a2 0x904267414f8016 0x18dc07e848f0056 0x2bac601855d0f62) (w 0x1a7c39988bf168a 0x24cc493892d0b66 0x245c39087270e4a 0x55e03b81518016)))) (q (q (q (w 0x4417e85f7018e 0x24d4494823b1226 0x1740c7800b122e 0x136a0d3c14f002a) (w 0x1d3c03b830d02fa 0x60c18d81eb12ca 0x55c4b2417d831e 0x440d3817d03a2)) (q (w 0x24d4494823b1226 0x1740c7800b122e 0x1c0202ec14f002a 0xd7445787dd0fe2) (w 0xaa4499891b1b8e 0x169c306414f855e 0x1d2436d814e82af 0x245c11d89130022))) (q (q (w 0x99a0a7c9350016 0x1bfa0becab91852 0x2140a841838fe2 0x10f413d81e30752) (w 0x227c11d89130022 0x245c1e783f304ee 0x5a2042c9290016 0xac35387330b66)) (q (w 0x60c44d8aa5010a 0x2241e782811266 0x53c29c817d1236 0x24d400886db02ee) (w 0x244c02e89211252 0x1d3c00589170476 0x2c6874085926a 0x245c3ea859c8113))))) (q (q (q (q (w 0x224499807d0016 0x174490808505fa 0x24a449a800b122e 0x2c393891680bb) (w 0x2160ac81c680fb 0x24b2044c2ef0691 0x16cc6c08a810cf6 0x2a6c55280890e5e)) (q (w 0x244c0088dc71152 0x4540428921000e 0x24a402e8931126a 0x36aa003c07d124e) (w 0x178c14e81e50b66 0x387c1d882970112 0x246c1e78d190eb2 0x24a403e8927000e))) (q (q (w 0x24c408a800b122e 0x245c0b7893500ba 0x90404040078016 0x1761aa89f28023) (w 0x26aa03ec1970331 0xf742f0402d805a 0x21616f802a8103 0x293c00080b71261)) (q (w 0x27ac00589b50e4e 0x53e18e8334816f 0x29b205bc2c3016d 0x2dc4bb872505a2) (w 0x5a601a88a882a3 0x366407c80a908f5 0x8c30989050026 0xec468c8277031e)))) (q (q (q (w 0x544015843d079e 0x8e527800113d6 0xec412f813d1981 0x25540868a5b14f6) (w 0x1c9418883cd0046 0x293c00089eb079e 0x29ea011c0b712ee 0x27ac22083cf01c6)) (q (w 0x19467440a98002 0x29e40548a4e81c7 0xf240a640238046 0x34e2d980d28153) (w 0x22a20a8cabd14b5 0x544498416f81a6 0x10f401540238046 0x5f6224802a82a3))) (q (q (w 0xaa0c1c4370055 0xde401541978886 0x6d613d802a834f 0xaa0e8c2690055) (w 0x10c401541e384e2 0x7ce21c802a83d7 0x114a115c6cb0055 0xc7c015423f85e2)) (q (w 0x99e178828284bf 0xaa134c6d10055 0x294015409f813e 0x29e053802a814b) (w 0xaa138c3730055 0xb840154277889e 0x286050802a84f7 0xaa141c6bf0055)))))) (q (q (q (q (q (w 0xda4015429785ca 0xb7e1be802a85a3 0xaa170c3130055 0x26c0154097812e) (w 0xb9659e802a8137 0xaa182cc650055 0xbc442a41b7836e 0xc36639802a8617)) (q (w 0xaa0bcc1790055 0x231c015427384e6 0xc4e1788c10861f 0xe218dcce50055) (w 0x2ce4015403985e2 0xc7e1788388863b 0xaa184c3090055 0x37cc01541b18362))) (q (q (w 0x5ce0b9802a8653 0x14208dc2f10235 0xb3c015405185e2 0x1c6038802a859f) (w 0xaa00ec2f10039 0x7540154207840e 0xace159802a83ab 0xaa195c44d0055)) (q (w 0xbc406241418282 0x936126802a818b 0xaa137c26f0055 0x7ec01540318062) (w 0xbc6178840883f7 0xaa06fc0df0055 0xc5c015401b8036 0x4ee09d802a862f)))) (q (q (q (w 0x279a015c0810055 0x90c44f408184ca 0x292a00bc01f002e 0x5444dd401f8102) (w 0x4142b0408183d6 0x5e0108016820b 0x26e2010c0b712ed 0x25640cb843f18d2)) (q (w 0x2b241ff87370b76 0xe544548aa51166 0x1e4121ca7d08f6 0x9962ef875f08b2) (w 0xd26499800114a1 0x2a6c08685bf0ac1 0x32c53e83931152 0x2c4dc81e912f6))) (q (q (w 0xda41c6895886d3 0x294c00089ef08b2 0x26e4393800b1372 0x5a41c943698016) (w 0x640f4897b0cba 0x26e460c800b1372 0xfcc43243738016 0xf3c60281d1036a)) (q (w 0x2d8c4f780fd12b2 0x1c9c5298001026e 0xe4c4548a9b14be 0x7a44bd80cb14fa) (w 0xdcc1b4800b1372 0x7a41ca897a86ef 0x3a412380d686f3 0x35e2d983cd0cba))))) (q (q (q (q (w 0xd9c06b83530e65 0x29f42d9860b1bd2 0xddc1c180cb00c2 0x25ec1e68a13121a) (w 0x22cc3f7878b03d2 0x21cc4548aa51536 0xda41b983791162 0x18637a800b1372)) (q (w 0x29f42d980d11831 0xde44548aa50196 0xe0400589b906d2 0x1cca06bc00b1372) (w 0x2a942db860b0a0a 0xde445888731152 0x18400589b906d2 0x2c4dc801901ae))) (q (q (w 0xf3c14582428033 0x1edc00589b90e16 0x79432e83931152 0x7fc4f780cb14fa) (w 0x6603c801906d2 0x6600c838b14e1 0xb1414d82d108f9 0x1f2030c3d704da)) (q (w 0x28540d8832b188e 0x24ec55383d3063a 0x11e1e9804680f3 0x1f6000829f1221) (w 0x80a065c72102f5 0x253206bc055141a 0x256408a84d30112 0x32c4ab8b6f12aa)))) (q (q (q (w 0x403c891081d3 0x197401a80e9004e 0x32c4ab8b6f1152 0x24ec49f872512a2) (w 0x12425740278016 0x1c54290825f02b2 0x8ac16f854b013e 0x255408089588093)) (q (w 0x2562013c027013f 0x6b41c2821f0bbe 0xf241e6893f1222 0x9e4aa80270772) (w 0x24dc04f807d127d 0xc041394027804e 0x7413a82a880fb 0x1a9c005893b0856))) (q (q (w 0x9c5528029127a 0x38aa00ec0cb12ae 0x7449f409f8d4e 0x32c4ab8959013e) (w 0x2dbc4548aa5004e 0x1d2403e830c803b 0x254203ec2a90446 0x1f42d9872502ce)) (q (w 0x255c01383f5010a 0x2dbc454893b0196 0x1f600e800b09da 0x2c49d80f30575) (w 0x9c5b788a9154a 0x24ea042c0cb12ae 0x255c013800b01e6 0x884015409f8196))))))) (q (q (q (q (q (q (w 0xf3c18b402b8552 0x156412489370006 0x21401582a909da 0x169c005893b003a) (w 0x2a9403e809f0e66 0x32c4ab8b6f1152 0x101c5fa82f88057 0x24ec0658957004e)) (q (w 0x2dbc4548aa50016 0x24f2013c02b127e 0x4488802700f2 0x2c4ac802b127e) (w 0x2af44a6401d803a 0x24da013c00b1276 0x9c48883cd0492 0x1c9c4a5401d803a))) (q (q (w 0x20ba00ec17b003a 0x58a013c0af00d2 0x104c39a402b83a6 0x195408a802080d3) (w 0x345c06a828e80f3 0x1edc00488670d36 0x94445988a90fde 0x49c18d40098d46)) (q (w 0x1ccc2d38003058e 0x7ec00d8345043a 0x29f41ca88a9154a 0x16fc6eb401b82a2) (w 0x1bd434f801b003a 0x19740b488a90ab2 0x2f200dca7d072a 0x346450a82e50532)))) (q (q (q (w 0x116413282150536 0x6449a832b04c2 0x54400d8a7b0516 0x2a941e7865d02d2) (w 0x306453e83951152 0x6e3328c428033 0x294c00083971269 0x641c0407d8e4e)) (q (w 0x7200cc1e912f6 0x1c8400c4085843a 0x6a00cc07d13de 0x7200dc3550d4e) (w 0x65c00e407d85da 0x2be094801c813f 0x72007c019001d 0x6fc0074019842e))) (q (q (w 0x25ba065c2b1017b 0x8400780790112 0x2f1c4b740798caa 0x1174044c0630772) (w 0x9045e5876881ab 0x3ce3a882b481d3 0xea080cabd12dd 0x404489403b849e)) (q (w 0x10fc4bc801d1b2a 0x4a61ff89610882 0x4a40008abd1225 0x1c9c4b6412992de) (w 0x59a094c12902cf 0x36020b4c9130002 0xf3c4b0417b8822 0x4d400e416982d2))))) (q (q (q (q (w 0x19e0338960826b 0x65e1a8831313d5 0x6fe4b0800112d9 0x278a0e9c00b12b9) (w 0x63c0ec41e9957a 0x26aa0ecc3af0762 0x1c5a085c10d0216 0xc9c0a741fb82fe)) (q (w 0x80e1a489ec829f 0x3a10bc2fd001d 0x8c125421d855e 0x8ae2038d80843f) (w 0x295a121c1c10039 0x2c4d88249957a 0x51e258814684c3 0x3802132c2ef001d))) (q (q (w 0x2c52147c72d04de 0x33c4b6816501fa 0x314c6e5835716da 0x1e2c5528d07171a) (w 0xa3c45988a9104a 0x27dc478845708aa 0x1400e817d03fe 0xf2c016800f05de)) (q (w 0x101c525800b1356 0x2084569828e819f 0xf2c20380cf08da 0x3c17781ff1356) (w 0x221a067c00b005a 0x374459f82bd0062 0xb3a018c32902fa 0xfdc44383410312)))) (q (q (q (w 0x37c0be82bd18ee 0xc44e341658652 0xbbc002801d019e 0xb44d583cb001e) (w 0xbd406f40058016 0x33e5528bf48063 0x8ec4b683e7103e 0x2c4d5801d083e)) (q (w 0xc418740df843e 0x7ac1fa80df1ba2 0xb422e833f1356 0x302a018c72f0016) (w 0x87c01889c7080e 0x161e58a4b000a 0xc600587211355 0x1d4403f40df94a2))) (q (q (w 0x1600280de851f 0x1406fc29f124d 0x1d440b289aa8533 0x1c20b2c02d05de) (w 0xf4c116821302ae 0x29442038ab1024e 0x3c4e3807f0ea2 0x2c0b240718792)) (q (w 0x14493800f00e2 0x1c614c896d1c02 0x16bc5c68dcb0125 0x107c2dd860c80ff) (w 0xb43a882ef14a2 0x3c038801d0016 0xa644b683c91c02 0x39407b89aa80e3)))))) (q (q (q (q (q (w 0x292c002892714a2 0x1c410f829912da 0xa1a002c03108ba 0x292c32a800b1c4e) (w 0xcc06f4031800a 0xc6018896d0067 0x2942038c28f001d 0x25b41e48071029a)) (q (w 0x292c018821f0066 0x10cc00e4005800a 0x143928ab08063 0xce0c1801c800b) (w 0xc22038c3bf0241 0x1cc09d804b0a26 0xca40b9888b0136 0x7406183f5049a))) (q (q (w 0x123c1ff88f7083a 0x15746c08a0501fa 0x22a454d8aa51806 0x2c076800701f6) (w 0x1ce00280010b66 0xa4c587814104a5 0x245c092800f05ca 0x24e21d80050002)) (q (w 0xfd4185873f0e8d 0x26dc21d8093002a 0xa7c13340c380e6 0x269403d84a50096) (w 0x2bf43a8821f095a 0xfd418582e90e8e 0x70438e82931362 0x5445787dd0186)))) (q (q (q (w 0x10ec07d80931ba2 0x245c0928073136e 0x5600780050002 0x14241fa8189057d) (w 0x54051809515fa 0x1cc4db843b1ba2 0x222c06689ac802b 0x400a891705d6)) (q (w 0x26dc21d83f5000a 0x9f4076404b80e6 0x26dc007804b15fa 0x12e063809d00e6) (w 0xfd415e82e71115 0x12a049c43b00f7 0x1cc4db809302ba 0x574063404b802a))) (q (q (w 0x3ac14f831e8127 0x24c22e86c70a2a 0xbac29b8afd0652 0xfd400a82bd1116) (w 0x448b82930096 0x1403989b70876 0x158c2a28c4c812b 0x1d4410f84ad134a)) (q (w 0x2a6c03989b70e82 0x3ec45787dd1152 0x276002800f1362 0x87c02b84ad1349) (w 0x3f404e86c7012a 0xbac23c8afd0382 0xfd415e888b0652 0x10ec07d88af0fba))))) (q (q (q (q (w 0xa4c29b89b1002a 0x245c04980bf0096 0x1cc4db80050002 0x1cc4db843b00f6) (w 0x1cc4db871d002a 0x1cc38e89b6802b 0x26dc0f982e48097 0x1cfc290407b80e6)) (q (w 0x2bf40528269094a 0xa5c0c981951116 0x26941fa83f70e92 0x2b5c2f1821f04aa) (w 0x16d40fc860b0a6a 0x22c44398015003a 0x6c403d80c701f6 0x26dc0f98005001e))) (q (q (w 0x1d4406d407b80e6 0x26dc0f9800f00f6 0x78c12f407b80e6 0x1d240074093812e) (w 0x2b5c04ec5e3012b 0x22c44398015003a 0x24a051c00501f6 0x1ba049c0bf0566)) (q (w 0x1a4c1b683670f22 0x66436d85950e02 0x25746fa83f70e9e 0x1c400980250126) (w 0x22cc3f788d91342 0x32407d88af0fba 0x26b2009c655017e 0x7cc0d8888b0206)))) (q (q (q (w 0x245c051873d0026 0x1ec4548a9b020a 0x26940fc85b91362 0x7cc079821f04aa) (w 0x178c000804b001e 0x21cc03989b715ae 0x742da80fb1162 0x87a009c005002a)) (q (w 0x4c059835901e6 0x7456b85e3001e 0x1cc4db8071002a 0x22c443988b3104a) (w 0x323a009c00501f6 0x5627088b110e6 0x26dc00a81c3043d 0xb5c43489b900e6))) (q (q (w 0x4c4ce83991992 0x3ec4598825184e 0x5646c8071000a 0x1ea401b80ef0231) (w 0x9654d8c5f0aba 0x26c43498d170019 0x2ec01283570e3a 0x1eb43db89a10336)) (q (w 0x236415b878d05ae 0x1a0438340258cc6 0xde30183610e0a 0x942f186011015) (w 0x237c3318bdf006e 0x540e1821f1bea 0xe646138cc905e6 0x268403880011372))))))))) (q (q (q (q (q (q (q (q (w 0x1cc4db88a911b2 0x21cc45987ef104a 0x3ec45787dd1162 0x2574009899d000a) (w 0x26b42c2856c802b 0x245c2f1819b134a 0x21cc45787dd0002 0x9600780fb1162)) (q (w 0x12e0f7845708dd 0x87c037c1c3001d 0x1403989b7004a 0x6cc007402592ba) (w 0x1bc6fa407b8cc6 0x9603989b7004a 0x70c10f8df51015 0x178c01285ff001e))) (q (q (w 0x1ec07d88af0fba 0x9603989b712ba 0x1e3468b800d0175 0x14ec55482b70d26) (w 0x1154231860915c2 0x130c33e8146801b 0x1b6c31980bb097a 0x1c1438388670662)) (q (w 0xdc301879306c6 0x26c40068cdd0402 0x268400085a90e3a 0x22a43db87ef11b2) (w 0x1f7445888731072 0x12c4ae807b115e 0x1c407d88b3104a 0x73c4d6400d8dea)))) (q (q (q (w 0x44d28917006f 0x22c443986050a72 0x37d44db800d01f6 0x9400781c3043e) (w 0x1403989b7002a 0x245c14f8013133a 0x3600580050002 0xf3c68c829d0761)) (q (w 0x5600080068027 0x2782012c2ff001d 0xf2406a4005800a 0x1be05b8e168097) (w 0x17203dc29f010d 0x197403c405d8cb2 0x21e243837080f3 0x8f2026c3cb0099))) (q (q (w 0x35c1ad40938cc6 0x2963aa800e8147 0x3a059c759001d 0x45400740bb8e86) (w 0x30e0bb800e817f 0x3a064c5f5001d 0xaa400740cd82e2 0x35e180800e81ab)) (q (w 0x3a06dc74d001d 0x1d3c00740df8e8e 0x3960c6801c801f 0x72079c1890039) (w 0x64400e41038356 0x4662ec801c822b 0x7209dc5d50039 0x49c00e40a7814e))))) (q (q (q (q (w 0x48e091801c824f 0x7208ec11d0039 0x111c00e4141887e 0x55e217801c828f) (w 0x720aec2150039 0x86400e41658426 0x4c6098801c82e3 0x72099c1330039)) (q (w 0x28400e4125824a 0x26e04d801c8143 0x720b9c20b0039 0xbd400e4177864a) (w 0x62616c801c8307 0x720c6c21b0039 0x9dc00e4191841a 0x5f60be801c8327))) (q (q (w 0x720cac1bb0039 0x6e400e419b837a 0x6660ce8198803b 0x8a20d5c19d0671) (w 0x67411f41b3833a 0x6760ce82248373 0x36a0ddc21713c5 0x22520ddc1bb017e)) (q (w 0x36a0dec1310246 0x178c06d41c18db6 0x44c04a41c38db6 0x6c601981b0839f) (w 0x6f60de809b0485 0x15ca0cdc09b0335 0x1cb20f1c321042e 0x124434f865b164a)))) (q (q (q (w 0x6a416e41ef93ce 0xffc55e83a900c6 0x22fc171873501fa 0x267c43e8aeb155e) (w 0xee400589e3021e 0x279c34f849103de 0x51c08c87408353 0x7760f081dc8233)) (q (w 0x37a05ec75f0179 0x30ba0f0c0bf0166 0x5c3ed41ef83d2 0x2fc13280de83e7) (w 0x82e10b80da8403 0x2972104c2170411 0x12444d4420d8416 0x93a016c00b005a))) (q (q (w 0x832109c0db01ae 0x83605f80cb04ca 0x297210ac501010d 0x12c3964219957a) (w 0x89610c82b88437 0x49605081250485 0xea2114c0d50905 0x3aa116c151151e)) (q (w 0x97a03bc0770a8a 0x25c28d8513007e 0x25e10b8094807f 0x3ae0848ba30e59) (w 0x2c2084c1270751 0x85c07640b183ea 0xcc07983f6847b 0x1174124801e847f)))))) (q (q (q (q (q (w 0xc1c05f8718803f 0x9261328653054e 0x7ee06381b703f5 0x76200fc727003d) (w 0x63c02b41d982ca 0x11e1e98e25008e 0xfd402bc051075d 0x279a018c031001e)) (q (w 0x31a126c01f0026 0x27456f424f82e2 0x5041ff85bb03ea 0x27600f89e7049a) (w 0xc4412480bf0425 0x92610b8a568427 0x2fc536878904f1 0xd0c12480db0db6))) (q (q (w 0x34640c782230452 0xffc109801f13ce 0x279c04e824d02a2 0x8ec4b9409d803e) (w 0x31a04ec09d031f 0x29b2109c3f701e6 0x279c2dd80d90166 0x5c412140d9803e)) (q (w 0x98c14083410086 0x361407c811509e6 0xec41fb80390676 0x5ec4e683f5075e) (w 0x3640a087271496 0xe6397801f13ce 0x2cc11d831112e5 0x27400f89e70e5a)))) (q (q (q (w 0x21ac1f98a568087 0x22a45528039036a 0x14c04e81550086 0x3660b8847a8073) (w 0xe407cc3cd031d 0x14c07a886a8073 0xe601c80450762 0x7d407c8ba50085)) (q (w 0xec407e813d1b42 0x7c4f38d19030e 0x1e241668a4a8087 0xea40a881410e4e) (w 0x7c4f380b30086 0x27406a8039013a 0x90a01cc01f13ce 0x1c5a021c13b014e))) (q (q (w 0xf3c01c4045862a 0xea01cc01f13ce 0x14e05980db01ae 0xe601c82611259) (w 0x4a029c0bf00a5 0xe45378441014a 0x28a00fc01f13ce 0x21cc41c8bd903fa)) (q (w 0x9601280948073 0x27606482730901 0xd1c06181db08f9 0x28e06f809507aa) (w 0x7e00f800b1361 0x25424080d704e5 0x9c41ea847a814f 0xfc13d825a81eb))))) (q (q (q (q (w 0x454072834102f2 0xfe04d8243003a 0x120c14680d70129 0x4ee0a581e281f3) (w 0x88a0a5c3d700a5 0x267a0bcc3d518ce 0x371a0bdc00b03d2 0x19744d28491164a)) (q (w 0x63e00f869f0016 0x19745e888771b8d 0x8fc06341b58d3e 0x6d44e081db85ca) (w 0x22fc1218c070136 0x1a7c16988e90b4e 0xf4c1d441b582fa 0x5f40da82498482))) (q (q (w 0x63e00f818f024e 0x6d607682170ad9 0x93618c84bd0016 0x94e0d880e51115) (w 0x156410f824d031d 0x272212ac01902f6 0x35c10b80c705ca 0x1c1c04d8535009e)) (q (w 0x22fc44e8243180e 0x197416988e90b4e 0x13e0be869f06ba 0x13a12dc17d03b5) (w 0x954093817d0492 0x6410f818f0632 0x80400f855902f6 0x1564087821e809f)))) (q (q (q (w 0x80400f84910f6e 0x259c32d872d1152 0x1da2087c04f003e 0xf4c0fb83a9008e) (w 0x640e9817d024e 0x3b2027c04f021e 0x14393810f8276 0x2a9402c404f809e)) (q (w 0x1e439680599152 0x13e00f817b009e 0x27b403cc7210121 0x63e10c89b68277) (w 0x1c8457e814f01d9 0x64c3a0828304d2 0x640c7821d0312 0x26da0a7c00b009e))) (q (q (w 0x1c840e941898e3e 0x2410d418f92f2 0x64e00f865d0132 0x29e2124c7270009) (w 0x53c02789ed0326 0x1b6c10580ec8327 0x156410f80790132 0x874390801f0cba)) (q (w 0x954087800484ab 0x53e0a781930e42 0x53a0c9c21714b9 0x13c0c7804f041a) (w 0x6c40de825a809f 0x3a0a7c17d0006 0x31c06180df0606 0x169c0a78191031a))))))) (q (q (q (q (q (q (w 0x156439688a91bae 0x9244cf869f0cba 0x7c4f5800b133e 0x9940dd414f809e) (w 0x53e03c89ed029e 0x66c121813304a5 0x8fc063809b031a 0x301c4ce803305ca)) (q (w 0x371c099c8a9154a 0x1f432e824b0d3e 0x5400287270016 0x66e00f804f029e) (w 0x2c0ddcae7136d 0x54002871f0336 0xeba0cdc04f029e 0x1fbc48b803d0512))) (q (q (w 0x7c32e8dc71166 0x1f413280b5134a 0x4f40f180ec837b 0x132a106c0fd115a) (w 0x3334355863306ca 0x2b545b68c071992 0x90c050825300da 0x1ac0de820d032a)) (q (w 0x1c7c03e80b5134a 0x236413286f5000a 0x22a455288b3104a 0x245c6e388b11072) (w 0x7c32e80150016 0x1a4402280da837b 0x5fc172899d180e 0x6440c681b7018e)))) (q (q (q (w 0x22a45528265037a 0x7c32e800b1b8e 0x12c410480ec808b 0x6f632e806b0992) (w 0xc1c0c8818d03f5 0xd940de89a5016a 0x332466686910d56 0xcc5b6899d180e)) (q (w 0x2a9441c804507fe 0x22cc45488b1104a 0x2c48b88d91b8e 0x54002807d0cba) (w 0xae413286f5003e 0x1c7c0cd872707c6 0x13c0a78015000a 0x116004872c802b))) (q (q (w 0x944474889d052a 0x2d60cb89eb0cba 0x132c419884d0a81 0x1fbc41c84b301c6) (w 0x21fc43e8ba90b7a 0x1ac2488639005a 0xb6356865d04a2 0x276c0ac81c713c5)) (q (w 0x1bd400280bf005a 0x246c05a810704ca 0x4ec027801f002a 0x3ec0048098805b) (w 0x2c00f865d0496 0x1c00080050e4e 0x26016804f002a 0x400480cb0375))))) (q (q (q (q (w 0xb405480070016 0x26027801f002a 0x2c0df872712b9 0x13c0048913002b) (w 0x12c0f480628013 0x240448009185e 0xb610e80968013 0x197412e820113d5)) (q (w 0x1b8c105404f8b7e 0xcd4073819c8113 0x2240f9832303ba 0x85c0f1832105ee) (w 0x24402782488113 0x27b2027c01f0012 0x13e048804f0e42 0x15e06f805707f9))) (q (q (w 0x13c1dc817500c5 0x16fc32e860c809f 0x7c0028099883e 0x2c01689b6816b) (w 0x13c00480ed016a 0x2d61dd8120805b 0x22016c04f005a 0x7c002804f0132)) (q (w 0x32c04b81808197 0x26452e40cb805a 0x32c10e801f157a 0xb4002804f0012) (w 0x4003804f0792 0x43c016c04f000a 0x32e66483568133 0x26601687270131)))) (q (q (q (w 0x38e20f80b51815 0x92c132808901d9 0x2c0c440e381c6 0x7c39380e301cf) (w 0x13c01680990012 0x107c0258c0a805b 0x13c1008020809f 0xb44b08009003e)) (q (w 0x74a004c02d031e 0x9bc048402d8252 0x2fc103404f93d6 0x4345a387328133) (w 0x267a071c69f0b7e 0x486004800b0476 0x76a084c17d0211 0xa7c003413b8066))) (q (q (w 0x4840028001029f 0x43c39381758012 0x3ea087c00702ea 0x26203ec07d0266) (w 0x1a4434f80b704ca 0x5d4004872700fa 0x1f6090800b003e 0x2c00f805901f5)) (q (w 0x5d4393807d0242 0x3ec06788a880b3 0x26b203ec41f0016 0x1f405b82650112) (w 0x164393800b02aa 0x43c00f81750012 0x1c9c4db40098242 0x1c7c0ba800b0012)))))) (q (q (q (q (q (w 0x88c240400982ea 0x1f60a8801280b3 0x15c01281450331 0x52c0dc80c50762) (w 0x8841eb848308fe 0x35c0e0405781aa 0x2261a182730e02 0x6b204cc0cd01bd)) (q (w 0x8841eb8229034e 0x27c24040cd8012 0x33400340cf810a 0x11fc1ff8e06819b) (w 0x2411080d5044e 0x35e00f80cd04a2 0x1ab421083c3177d 0x43e00f82510cba))) (q (q (w 0x11fc0a080531369 0x35406b810f07ae 0x14e06680090442 0x4e206bc42505a9) (w 0xec0708023025e 0xe4419b8149018e 0xf5c02b84831a32 0x35400f805301ae)) (q (w 0xee0048221019a 0xec1eb802d08fd 0x1c00480d50442 0xee1128006805b) (w 0x16fc12e402d805a 0x222029c3cd0cba 0xb9402c405781aa 0x33c034807504fe)))) (q (q (q (w 0x22bc55287dd00ae 0x1a7c03e872d1152 0x7c32e800901aa 0x8f2016c02d079a) (w 0x15e00480d500fa 0x1f400580bf1369 0x15c00480d501b6 0x1f40e9402d805a)) (q (w 0xb6016800901aa 0x17402bc6db01bd 0x94406a88e9113a 0x85c0f08a5a80b3) (w 0xb400f800900b2 0x34640c5820880bb 0x296c00589b50046 0x2fc06a80db00b2))) (q (q (w 0x2406a805d01b6 0x4a016c01f005a 0xb40e980598252 0x2540c9800901aa) (w 0x962016c00901aa 0x17623f847d0422 0xb41ea817901f1 0x1ba016c00901aa)) (q (w 0x3b2034c01f0caa 0x2406a806f812e 0x37a03ac009079e 0x17406f40898186) (w 0x17603a800901aa 0x35402e844100dd 0x22a2004c02d0012 0x196434f821b04ea))))) (q (q (q (q (w 0x4c4093889e805b 0x6c416f803f0246 0x281401fc17d04b6 0x1a4468b836680bb) (w 0x5643ed87150b2a 0x19744eb88e103aa 0x6dc06385510092 0x77c18e4049803e)) (q (w 0x2fc1728049001e 0x276c4dd80810046 0x4140688b890d3e 0xbec6eb84990922) (w 0x2a6c3db8aa5006a 0x24439688a902de 0x27b403381ab0b7e 0x7c32e8009000a))) (q (q (w 0x258448d81ef12c2 0x3402e8022806b 0x74402389be8093 0x107c19581270752) (w 0x1244e084d307fe 0xf4c0fb816f0922 0x22a4552822b0152 0x34016865d0e5a)) (q (w 0x134c20f803e808f 0x8ac01180471232 0x2a94006802d0152 0xfe32e872d1152) (w 0x11e55e81cf0639 0x90454781d70559 0x342c084404987a6 0xd7402389d30092)))) (q (q (q (w 0x22cc3f7821f067e 0x3410183d30e5a 0x1260f58760808f 0x3401f82190405) (w 0xd40028009003e 0x244c080800c807f 0x12c01a8009007e 0x1ab4411403f806a)) (q (w 0x107c306405d86a2 0x59409d406f82ca 0x31c0bf800e80eb 0x181c2f181f700de) (w 0x16cc39688b110e6 0x14842f7406f83ca 0x1c2408180e5022a 0xfdc04d848f012a))) (q (q (w 0x6c4069800f060a 0x6cc48c876d04b6 0x181c29a85e300de 0x2a94439822b0c16) (w 0x8c39688a91162 0x1cc1c7802d0cba 0x79400285b300ba 0x1760068008805b)) (q (w 0x1260248a15151d 0xdfa037c3d303b1 0x91c68b823705b6 0xebc3b9883b0512) (w 0x2f7c6648d1b0582 0x352c4b182ab0c16 0x16d42028d05020a 0x1bd402489d300de)))))))) (q (q (q (q (q (q (w 0x283c48481e5008e 0x2094453820307a6 0x22a43db8a9b1166 0x1439688b110e6) (w 0x6140ec40478cba 0x1cb44598825008e 0x80c02e83d30cba 0x794004801f005a)) (q (w 0xd40258035007e 0x25e40398008805b 0xb44b089130202 0xd60bd891a805b) (w 0xfdc021811515f9 0x2bc5538075060a 0x26b411789a4807f 0x11e05a814c8087))) (q (q (w 0x1fa021cab90085 0x7343d281a3005e 0x309c6e5834b06ae 0x128c2d780d108e2) (w 0xbe2dd81f9083e 0x314c664839906ad 0x26746138b8d1b96 0x2a94017803f00da)) (q (w 0x22cc45488250f9a 0x268446c80470086 0x2d4004801f0016 0xbe01a802d0182) (w 0xec01787270059 0xd608a83f6805f 0xb4393802f03a5 0x4dc0f8836a805b)))) (q (q (q (w 0x4345ce805305f6 0x34454d88b30f16 0x21cc30588a9154a 0x7d432e872d1162) (w 0x267c124802f8b76 0x275c0338d6700c6 0x7c01681550012 0x34410a8634807f)) (q (w 0x912021c05b0c16 0x26942a284a109aa 0x361402f806b002e 0x4f41fb8163022a) (w 0x2a9c09d83b1060a 0x5e1e3800b02aa 0x2e346e58ccd0195 0x1b44ce8b6d18a6))) (q (q (w 0x5541f189a1002e 0x2a400080050016 0x33f44548aa5104a 0x197439688b30f16) (w 0x7c39383c703fe 0xfc00080050012 0x22c0044017805a 0x5e016803f002e)) (q (w 0x2c4db800115cd 0x5400b802d13da 0x17403c8015805a 0x5e00a87210ab2) (w 0x5400b871f0009 0x3638f800c802b 0x14e457081c30dfd 0x276c0f389e2802f))))) (q (q (q (q (w 0x14027802d8352 0xfe4f68107002a 0x42023c14f0029 0x26941ba816d02be) (w 0x8fc09d82b3002e 0x21cc3ee8c07133a 0x22a445888af154a 0x195419f872701f6)) (q (w 0x1bd434f808b0796 0x140ff800b002a 0x2400f80470002 0x5b40a94011807e) (w 0x5e05b816b017e 0x922008c0150022 0xfc00589b70002 0x1e4000c0470022))) (q (q (w 0x24390800c8023 0x52000c0110002 0xb40024011853e 0x27b4005899f0e4e) (w 0x38d448b402d802a 0x134003403f8236 0x11c3938348808f 0x44016800b007e)) (q (w 0x7c00080090caa 0x34000c015002e 0x1e400087210012 0x51c23f40018002) (w 0x83c23f400d814a 0xa3406c401188fa 0x319c1fb80f30426 0x11f200ac15707aa)))) (q (q (q (w 0x5cc23f40178282 0x5041ed8017051a 0xcf4028800e802f 0x5741dc800c805b) (w 0x51c051895c801b 0x3448b403f814a 0x1a401f811f079a 0x400f80bd136a)) (q (w 0x784000400d8016 0x12040b9824e807f 0x22436d82950686 0x2672023c15701be) (w 0x22a45528029002a 0x8e200ac95d0e5a 0x26d403480150772 0x26dc000895d007e))) (q (q (w 0x1f7a00ac00b001a 0xa632e89b705e2 0x23444e80450125 0xb2022c65d0d5a) (w 0xd41d78c5b0292 0xf3448b83f50762 0x7844da80450772 0x54014899d02ae)) (q (w 0x2400f800d136e 0x2572006c00b0002 0x5600580010586 0x23444e80570125) (w 0x29405e89b50d46 0xa40a689b68053 0x2c00f8001002a 0x14e401b89a4805b)))))) (q (q (q (q (q (w 0x10942dd89b50082 0x245c01489b703c2 0xb400a865d079a 0x2400f800b001a) (w 0xa6390800d8002 0x162016c23b0019 0xb408040378166 0xfcc0744041801a)) (q (w 0x22fc07e8aeb0752 0x4a44b782bb1baa 0x1a4020816902ce 0x25e435680370042) (w 0x2400f8029005a 0x29e2014c00d0002 0xb6006803f0e42 0x10942dd8de30e6d))) (q (q (w 0xfe0a08012806f 0x3400080b3006e 0x1ab4014865d04a2 0xb6004802d003e) (w 0xb401bc7270045 0x16845d5402d801a 0x44c09581948083 0x3e23d800f018a)) (q (w 0x12600687210431 0x196400383cd023d 0x124016801f0052 0x7401880408093) (w 0x3c06e80bb0486 0x49c55e81ad08f6 0x4c37a82a102ba 0x400683b10282)))) (q (q (q (w 0xb402480450772 0x1c00f80090052 0xb40248045079a 0x3fa006c029003e) (w 0xb4024800d011e 0x36004801f0052 0x3e04e80c9049d 0x4052800d00c1)) (q (w 0x349408c8afc8027 0x29404f800e803b 0x3c005801c801f 0x29404a80990112) (w 0x3e15c800d0002 0x178c05e80690161 0x1c051809510b2 0x413680a50b6a))) (q (q (w 0x4c5588009001a 0x3e07382b9001e 0x4e00787210349 0x7600787210075) (w 0x2972014c1870c5d 0xf3c014822d07e6 0x43457340299a32 0x4f401481f5174e)) (q (w 0x741e683cf0762 0x3c39080130cba 0x340008009003e 0x3041eb8000801f) (w 0x2cc145847c8027 0x2f1c076401d813e 0x4c00589170053 0x31c0bf80de8027))))) (q (q (q (q (w 0xa2c240817302e2 0xb604f89b50166 0xc634f865506e9 0x90c0ca80a104a5) (w 0x5c463380c68077 0x27c1ea80f502e6 0x4006800b12ba 0xb041b786348083)) (q (w 0x7f4301812d008b 0xfc407780f08093 0x1c041b3832d0666 0x124022834d046a) (w 0x229c0d7803104ae 0x345c13a88b30f16 0x1f74041805b0f6e 0x1a7c39982cb115e))) (q (q (w 0xf3439688a9154a 0xa9401540318caa 0xae0f687070c12 0x3f42b4857d01d9) (w 0x123c69e813f174e 0x7b41ba82570c6a 0xb2c39985a70062 0x2a943db8d1704ea)) (q (w 0x19541e6872d1152 0x5c403b40458d3e 0x2bf412981a70136 0xd418283f70276) (w 0x27c4d28045133a 0x1cb445482751356 0x23644d0869f079a 0x18da01ac02d0caa)))) (q (q (q (w 0x22cc3c5869f0056 0x22c443988a90f6e 0xf3439688af0fba 0x4b402a85390caa) (w 0x20c01a8539141a 0x22c445788390fba 0x1a7c02083cd0e5a 0x34000802d0caa)) (q (w 0x3c0058013003e 0x2cc04a402b8012 0x1a7c55a8042805b 0x2afc2f1802d136a) (w 0x22c43db8aa510e6 0x3ac017872d1152 0x7d400a83cd0cba 0x2c4d0802b0b76))) (w 0x3c00080090026 0x13803e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,1867968),(1,8117522257818525302825),(2,14228652116),(3,1245208),(4,1867872),(5,53),(6,1867821),(7,1867900),(8,9445818439364976771225),(9,1867956),(11,1153027619627016220),(12,88520954478620),(13,111225787599524400567001129),(14,1085473625416761372),(15,1867876),(16,16107044904),(17,131955623895152),(18,17181663328),(19,732949363141938358878554365969),(20,12349505689),(24,170159960854673245767932135598588197806086),(25,103916398542876),(27,16107610224),(28,4783663668833422539379128173507769517903912966),(29,4462595634782062411759514439483420),(30,10920801276951391404057),(31,140750441848860),(33,34714633898392626761129963253317615254941494149124),(35,7464560617781499272414844684705820),(41,37783101282028114428534809),(45,1711436585126076507),(52,16107995241),(56,12080128057),(57,954862085438447681),(61,1044945077666177193),(62,140750441848876),(66,106113677393948),(67,32039855012065095822385156),(76,2097387),(83,9445602263832204148780),(85,12986944727639021314073),(86,13134644792563807584292),(89,17248952513),(92,63145550793219047768758518869863997532),(95,1974511),(106,17248559200),(113,4612194980716322463769),(117,31434137529981792866738181),(118,1753268),(123,116560380502100),(128,99517077856296),(132,6789217060827890548764),(133,954862078995406869),(139,732891939054749630109824786437),(141,1135006066506440749),(142,84122639949852),(145,99515802738716),(146,66497856775236381344890908),(147,99516071190556),(152,99515802624028),(154,117110136283164),(161,16175145189),(168,106115557138476),(173,15638241481),(174,106113677860892),(176,15638241449),(180,833265448141389864),(182,1384615),(187,121510732496924),(193,121509792972828),(207,125908511432870),(208,132507057823788),(216,102815276302364),(218,7969804171894535553076),(226,4612100389729307394089),(229,1031417234541813906),(240,1974465),(256,1974368),(271,16107864176),(280,1711436585461702716),(281,15369552041),(284,1507497),(285,1482921),(289,8117414157133011845148),(294,110512999440480),(309,1031434278180036755),(314,1878069771338784853),(319,106115557187628),(320,118209849442448),(322,8006792250477536354356),(325,132504104607788),(328,810731501515186228),(335,1384601),(337,1783483732595408962),(348,16912908412),(349,1711436585126076501),(352,1765436344710070278),(353,1581225),(356,8560118005452542083217),(368,97317853175852),(386,129205234262060),(407,1751958535203815490),(423,1824016129241743426),(462,116560379936808),(570,468424944486121492),(590,11953940561512800755716),(603,14362935495),(955,1711436583985127484),(957,846777897162416149),(965,3547417),(987,3416421),(1006,3481969),(1015,3547433),(1028,1603340847951945795),(1036,14020088508100792393788),(1042,3547457),(1045,3219781),(1046,3252549),(1047,732949363141861793286708338696),(1068,98967321255961),(1081,3514721),(1091,954852191243370580),(1093,810737003167514676),(1110,328785314464317460),(1135,508942496047636512),(1147,837768495126552637),(1357,3416405),(1362,3416445),(1368,14228553812),(1370,4169401060404647886880),(1397,3449189),(1398,1135006066506440733),(1406,1053962173263806516),(1413,732891937394475107832152924165),(1442,3449173),(1444,206713085427753),(1475,92369177747509),(1491,3837174986504583430164),(1516,12987016787981905764384),(1535,1261038683667202055),(1583,1531277205727518740),(1590,13134590746069945851940),(1641,500944827835635266165339582521501240598536),(1676,12953493670),(1684,1711436585461522509),(1775,12544348973407935168532),(1786,8855247895676850700337),(1793,8154023889913651175460)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2369359 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (q (w 0x4c003823b0201 0xdc059803e802b 0x11ea015c0130002 0x380c121402d85c2) (w 0x4240ae8241005a 0x1c0a883dd024e 0x5432e802b0d3e 0x340098001003e)) (q (w 0x2cc008402d801e 0xbe39380f68023 0x2bac2b0877b0c6d 0xd639988bf168a) (w 0x4401b869f005e 0x19742dd815107ba 0x240168015000e 0x34009801f001e))) (q (q (w 0x5c0b440078002 0x5a2008c0b3003a 0x16cc01a401587b6 0x5c393839c802f) (w 0x4403480210d3e 0x540068151003e 0x3c009800702aa 0x1f2008c0090002)) (q (w 0x38c1ce40158166 0x4439380150042 0x34009800f003e 0xc2008c0070002) (w 0x271c4568ba703da 0xf3c1d881b1027a 0x48c0988bff110e 0x22cc3c580fd026a)))) (q (q (q (w 0x1a7c13a87b71012 0x19741e6872d1152 0x31b401e8086802f 0x16dc1208117015a) (w 0x346405c83a90512 0x1edc45987ef079e 0x22a4552869f00b6 0x5c32e83cd0e5a)) (q (w 0x544015869f04ea 0x22a4000800d0026 0x197400783cd0e5a 0x1c0048011003e) (w 0x1c9c00a8022802f 0x14c5ec8042802b 0x7d407580150d3e 0x2a9443980170b76))) (q (q (w 0x1cb445488b10f6e 0x1c00883cd0cba 0x4006800f0026 0x26d2000c01f0012) (w 0xd7c41740078046 0x263f282c100ca 0x2006c62b0001 0x1c94000400f8e46)) (q (w 0x4e06a80248023 0x200ac71d0001 0x18fc00040178342 0x36006849c803b) (w 0x200fc1cb0001 0x67c00040218286 0x960ad80008047 0x2015c2330001))))) (q (q (q (q (w 0x9ac000402d82c2 0x35413f80a68003 0x5c1458712805f 0x5e05f80210166) (w 0x2bf2010c291133d 0x11a018c1770306 0x47444540358fba 0x6c4019803b024a)) (q (w 0x21645c389168067 0x7e00f82c8806f 0xee1dc8239006d 0x12dc1408001003d) (w 0xb4015807b07aa 0x3c558400182da 0x341448b0a803f 0x7441680230482))) (q (q (w 0x317c24782a3135a 0x268401284bd1bbe 0x22a454d88b30fde 0xd34004402b8e5a) (w 0x90419782ad0156 0xa2400e88291056 0x1574011848f001a 0x1a54015811101da)) (q (w 0x21cc69482bb0d22 0x22c43f78a9b154a 0x198c39688b31152 0x236448b895d136a) (w 0x78401284bd1342 0x2600585b30586 0xc4578035005d 0x2bf433181830e5a)))) (q (q (q (w 0x354007895d136a 0x2640058003810a 0x7c004801301aa 0x260f082c3006e) (w 0x7b401c834d19a5 0x117400b89b5156a 0x26ac2d9806b11b2 0x22cc3f788b1001e)) (q (w 0x199c39688af0fba 0x6c0f08006801b 0x1cb445787dd001a 0xa003c667001e) (w 0x4c10080d50132 0x245c4d2895d000e 0x2401d800b0002 0x257433184748003))) (q (q (w 0x78416189b5006e 0x245c007810b1356 0x2c00789ab0b7e 0x82000c2b90002) (w 0x3c00080050016 0x41eb80288003 0x1e14281b48007 0x260078073097a)) (q (w 0x1f3c3f480270409 0x20640e4832f069e 0x11ac46f82310eee 0x22cc3f788250cc6) (w 0x365a488a9154a 0x23dc18280310065 0x244d2800d07fe 0x1c44ae89a102aa)))))) (q (q (w 0x1cc1008df50032 0x2692004c29f001e 0x2408d800d000e 0x1c4100821f1bea) (w 0x26dc4cf895d00e6 0x3c00281551342 0x4001800b053e 0x9340e289a4800f)) (q (w 0x16fc0398aed00e2 0x144db899f12ba 0x1c005829f001e 0x5400880010006) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h59 h60 h64 h91 h95 h122
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have u51 := (R u60 (R u59 (R u57 Z3001 57) 59) 60)
  have u43 := (R u60 (R u59 (R u57 Z3002 57) 59) 60)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2369359 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3564,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z778,Z4090,Z778,Z778⟩,Z1501,Z2444⟩,⟨⟨Z186,Z3795,Z186,Z186⟩,Z910,(R Z1656 u95 95),(R u37 Z2703 37)⟩,⟨⟨Z443,(R Z3929 u51 51),Z443,Z443⟩,Z1102,(R u37 Z1906 37),(R Z2881 u64 64)⟩,⟨⟨Z605,Z4002,Z605,Z605⟩,Z1226,Z2254,Z3328⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3616,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z803,(R Z4109 u51 51),Z803,Z803⟩,Z1518,Z2483⟩,⟨⟨Z290,Z3830,Z290,Z290⟩,Z970,Z1749,Z2765⟩,⟨⟨Z470,Z3948,Z470,Z470⟩,Z1129,Z1957,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z675,Z4020,Z675,Z675⟩,(R u122 Z1330 122),(R u101 Z2311 101),Z3386⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3665,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z864,Z4129,Z864,Z864⟩,Z1539,Z2626⟩,⟨⟨(R u71 Z321 71),Z3877,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1008,Z1834,Z2790⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z3966,(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,(R Z1177 u95 95),Z2035,(R Z3208 u125 125)⟩,⟨⟨Z704,Z4053,Z704,Z704⟩,Z1408,Z2353,Z3437⟩⟩,⟨⟨⟨Z155,Z3739,Z155,Z155⟩,⟨Z889,Z4147,Z889,Z889⟩,Z1608,(R u60 Z2664 60)⟩,⟨⟨(R u71 Z366 71),Z3909,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1054,(R u37 Z1875 37),(R (R Z2832 u51 51) u63 63)⟩,⟨⟨(R Z570 u44 44),Z3984,(R Z570 u44 44),(R Z570 u44 44)⟩,Z1202,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3306⟩,⟨⟨(R u71 Z749 71),Z4070,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1437,Z2381,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3570,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z785,(R Z4094 u51 51),Z785,Z785⟩,Z1505,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z191,Z3810,Z191,Z191⟩,Z917,(R u37 (R u1 Z1672 1) 37),(R u101 Z2729 101)⟩,⟨⟨Z451,Z3935,Z451,Z451⟩,Z1107,(R u37 Z1911 37),Z2887⟩,⟨⟨Z628,Z4006,Z628,Z628⟩,Z1230,Z2262,Z3337⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3632,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z807,Z4114,Z807,Z807⟩,Z1526,Z2487⟩,⟨⟨(R Z296 u69 69),Z3859,(R Z296 u69 69),(R Z296 u69 69)⟩,Z986,Z1754,Z2769⟩,⟨⟨Z479,(R Z3952 u43 43),Z479,Z479⟩,(R u7 Z1139 7),(R u37 (R u7 Z1973 7) 37),(R (R u122 Z2998 122) u124 124)⟩,⟨⟨Z680,Z4024,Z680,Z680⟩,(R Z1335 u89 89),Z2330,Z3403⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3689,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z871,Z4133,Z871,Z871⟩,Z1543,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z334,Z3895,Z334,Z334⟩,Z1020,(R Z1843 u44 44),Z2794⟩,⟨⟨(R u91 Z525 91),Z3970,(R u91 Z525 91),(R u91 Z525 91)⟩,Z1186,Z2052,(R (R (R Z3260 u95 95) u123 123) u125 125)⟩,⟨⟨(R u7 Z713 7),(R Z4057 u43 43),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u60 Z1412 60),Z2365,Z3452⟩⟩,⟨⟨⟨Z160,Z3754,Z160,Z160⟩,⟨Z895,(R Z4152 u63 63),Z895,Z895⟩,Z1620,(R Z2670 u51 51)⟩,⟨⟨(R u71 Z370 71),Z3913,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1064,(R u37 Z1885 37),Z2837⟩,⟨⟨Z578,Z3988,Z578,Z578⟩,Z1210,(R Z2165 u105 105),(R Z3313 u124 124)⟩,⟨⟨Z761,(R Z4074 u51 51),Z761,Z761⟩,(R (R Z1469 u25 25) u61 61),Z2409,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3604,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z794,Z4100,Z794,Z794⟩,Z1509,Z2464⟩,⟨⟨(R Z269 u5 5),Z3820,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u91 Z945 91),Z1726,Z2753⟩,⟨⟨Z455,Z3939,Z455,Z455⟩,Z1113,(R u101 Z1932 101),Z2906⟩,⟨⟨Z635,Z4010,Z635,Z635⟩,Z1302,(R Z2273 u124 124),Z3353⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3644,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u1 Z814 1),Z4119,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1531,Z2557⟩,⟨⟨(R u7 Z306 7),Z3863,(R u7 Z306 7),(R u7 Z306 7)⟩,Z995,Z1765,Z2776⟩,⟨⟨Z483,Z3956,Z483,Z483⟩,(R u7 Z1148 7),(R u101 (R u71 Z1999 71) 101),Z3178⟩,⟨⟨Z688,Z4028,Z688,Z688⟩,(R (R (R u91 (R Z1390 u89 89) 91) u95 95) u123 123),Z2340,Z3424⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3696,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z877,Z4138,Z877,Z877⟩,Z1550,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u7 Z341 7),Z3899,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1025,Z1859,Z2799⟩,⟨⟨(R u91 Z538 91),Z3974,(R u91 Z538 91),(R u91 Z538 91)⟩,Z1193,Z2056,Z3292⟩,⟨⟨(R u7 Z722 7),Z4061,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u91 Z1422 91),Z2370,Z3470⟩⟩,⟨⟨⟨Z164,Z3760,Z164,Z164⟩,⟨Z902,(R Z4157 u63 63),Z902,Z902⟩,(R Z1632 u64 64),Z2679⟩,⟨⟨(R u1 Z398 1),Z3921,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1076,(R u101 Z1891 101),Z2850⟩,⟨⟨Z593,Z3992,Z593,Z593⟩,Z1217,(R (R Z2217 u105 105) u123 123),Z3319⟩,⟨⟨Z769,Z4080,Z769,Z769⟩,(R (R Z1473 u25 25) u61 61),Z2418,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3611,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z798,Z4105,Z798,Z798⟩,Z1513,Z2473⟩,⟨⟨Z286,Z3825,Z286,Z286⟩,(R u91 Z954 91),Z1732,Z2758⟩,⟨⟨Z461,Z3944,Z461,Z461⟩,Z1124,(R u101 Z1937 101),Z2910⟩,⟨⟨(R Z647 u69 69),Z4015,(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R Z1312 u25 25) u58 58),(R u37 Z2285 37),Z3380⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3656,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z840 65),(R Z4123 u51 51),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1535,(R Z2564 u49 49)⟩,⟨⟨(R u7 Z315 7),Z3873,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1001,Z1814,Z2781⟩,⟨⟨Z490,Z3961,Z490,Z490⟩,(R u71 Z1165 71),Z2028,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z699,(R Z4033 u63 63),Z699,Z699⟩,Z1394,Z2344,Z3432⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3713,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z882,(R (R Z4142 u43 43) u51 51),Z882,Z882⟩,(R (R Z1578 u27 27) u63 63),Z2660⟩,⟨⟨Z360,Z3903,Z360,Z360⟩,Z1038,Z1868,Z2805⟩,⟨⟨Z551,(R Z3979 u63 63),Z551,Z551⟩,Z1197,Z2117,Z3299⟩,⟨⟨(R u71 Z736 71),Z4066,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u91 Z1428 91),Z2375,Z3479⟩⟩,⟨⟨⟨Z181,Z3778,Z181,Z181⟩,⟨Z906,Z4163,Z906,Z906⟩,Z1652,Z2686⟩,⟨⟨(R u65 Z424 65),Z3925,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1097,(R u101 Z1899 101),Z2872⟩,⟨⟨Z597,Z3997,Z597,Z597⟩,Z1222,(R (R Z2222 u105 105) u123 123),Z3324⟩,⟨⟨Z774,Z4086,Z774,Z774⟩,(R (R Z1497 u95 95) u125 125),Z2430,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3566,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z779,Z4091,Z779,Z779⟩,Z1502,Z2450⟩,⟨⟨Z187,Z3799,Z187,Z187⟩,Z912,(R Z1657 u95 95),(R u37 Z2710 37)⟩,⟨⟨Z444,(R Z3930 u51 51),Z444,Z444⟩,Z1103,(R u37 Z1907 37),(R Z2883 u64 64)⟩,⟨⟨Z618,Z4003,Z618,Z618⟩,Z1227,Z2256,Z3331⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3618,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z804,Z4110,Z804,Z804⟩,Z1519,Z2484⟩,⟨⟨Z291,Z3831,Z291,Z291⟩,Z976,Z1750,Z2766⟩,⟨⟨Z472,Z3949,Z472,Z472⟩,(R u7 Z1132 7),Z1958,(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z676,Z4021,Z676,Z676⟩,(R u122 Z1332 122),(R u101 Z2317 101),Z3388⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3666,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z865,(R Z4130 u63 63),Z865,Z865⟩,Z1540,Z2627⟩,⟨⟨(R u71 Z327 71),Z3878,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1017,(R Z1839 u44 44),Z2791⟩,⟨⟨Z520,Z3967,Z520,Z520⟩,Z1182,Z2048,Z3245⟩,⟨⟨Z705,Z4054,Z705,Z705⟩,(R u60 Z1409 60),Z2356,Z3439⟩⟩,⟨⟨⟨Z156,Z3745,Z156,Z156⟩,⟨Z891,(R Z4148 u51 51),Z891,Z891⟩,Z1609,(R u60 Z2665 60)⟩,⟨⟨(R u71 Z367 71),Z3910,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1056,(R u37 Z1876 37),Z2833⟩,⟨⟨(R Z571 u44 44),Z3985,(R Z571 u44 44),(R Z571 u44 44)⟩,Z1205,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3310⟩,⟨⟨(R Z754 u95 95),(R Z4071 u43 43),(R Z754 u95 95),(R Z754 u95 95)⟩,(R Z1446 u124 124),Z2382,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3589,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z787,Z4095,Z787,Z787⟩,Z1506,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z247,Z3811,Z247,Z247⟩,Z918,(R u101 (R u65 Z1692 65) 101),(R u101 Z2736 101)⟩,⟨⟨Z452,Z3936,Z452,Z452⟩,Z1108,(R u37 Z1912 37),Z2889⟩,⟨⟨Z629,Z4007,Z629,Z629⟩,Z1231,Z2264,Z3339⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3633,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z809,Z4115,Z809,Z809⟩,Z1527,Z2541⟩,⟨⟨(R u7 Z303 7),Z3860,(R u7 Z303 7),(R u7 Z303 7)⟩,Z989,Z1756,Z2770⟩,⟨⟨Z480,Z3953,Z480,Z480⟩,(R u7 Z1143 7),(R u37 (R u7 Z1974 7) 37),(R u60 (R u59 Z3061 59) 60)⟩,⟨⟨Z682,Z4025,Z682,Z682⟩,(R u91 Z1375 91),Z2332,Z3412⟩⟩,⟨⟨⟨Z87,Z3690,Z87,Z87⟩,⟨Z873,Z4134,Z873,Z873⟩,Z1544,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u7 Z335 7),Z3896,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1021,(R Z1844 u44 44),Z2795⟩,⟨⟨(R u91 Z529 91),Z3971,(R u91 Z529 91),(R u91 Z529 91)⟩,Z1187,Z2053,(R (R Z3261 u95 95) u125 125)⟩,⟨⟨(R u7 Z716 7),Z4058,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u60 Z1413 60),Z2366,Z3456⟩⟩,⟨⟨⟨Z161,Z3756,Z161,Z161⟩,⟨Z897,(R Z4153 u51 51),Z897,Z897⟩,(R Z1628 u64 64),Z2674⟩,⟨⟨Z386,Z3914,Z386,Z386⟩,Z1067,(R u37 (R Z1888 u5 5) 37),Z2839⟩,⟨⟨Z583,Z3989,Z583,Z583⟩,Z1212,Z2201,(R Z3316 u124 124)⟩,⟨⟨Z764,Z4075,Z764,Z764⟩,(R (R Z1470 u25 25) u61 61),Z2411,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3608,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z795,(R Z4101 u63 63),Z795,Z795⟩,Z1510,Z2465⟩,⟨⟨(R Z270 u5 5),Z3821,(R Z270 u5 5),(R Z270 u5 5)⟩,Z947,Z1727,Z2754⟩,⟨⟨Z456,Z3940,Z456,Z456⟩,Z1114,(R u101 Z1933 101),Z2907⟩,⟨⟨Z637,Z4011,Z637,Z637⟩,Z1305,(R Z2275 u124 124),Z3359⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3645,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u1 Z817 1),Z4120,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1532,Z2560⟩,⟨⟨(R u7 Z311 7),Z3864,(R u7 Z311 7),(R u7 Z311 7)⟩,Z996,(R (R Z1791 u43 43) u51 51),Z2777⟩,⟨⟨Z484,Z3958,Z484,Z484⟩,(R u7 Z1149 7),(R u101 (R u71 Z2000 71) 101),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z691,(R Z4029 u51 51),Z691,Z691⟩,(R (R u91 (R Z1391 u89 89) 91) u123 123),Z2341,Z3425⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3708,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z878,(R Z4139 u63 63),Z878,Z878⟩,Z1551,Z2647⟩,⟨⟨(R u7 Z342 7),Z3900,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1028,Z1865,Z2800⟩,⟨⟨Z541,(R Z3975 u51 51),Z541,Z541⟩,Z1194,Z2057,Z3293⟩,⟨⟨(R u7 Z723 7),Z4063,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u91 Z1423 91),Z2371,Z3472⟩⟩,⟨⟨⟨Z178,Z3762,Z178,Z178⟩,⟨Z903,(R Z4158 u51 51),Z903,Z903⟩,Z1647,Z2680⟩,⟨⟨(R (R Z410 u25 25) u41 41),Z3922,(R (R Z410 u25 25) u41 41),(R (R Z410 u25 25) u41 41)⟩,Z1079,(R u101 Z1892 101),Z2855⟩,⟨⟨Z594,Z3993,Z594,Z594⟩,Z1219,(R (R Z2219 u105 105) u123 123),Z3321⟩,⟨⟨Z770,Z4082,Z770,Z770⟩,(R (R Z1494 u89 89) u95 95),Z2420,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3612,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z799,(R Z4106 u43 43),Z799,Z799⟩,Z1514,Z2475⟩,⟨⟨Z287,Z3827,Z287,Z287⟩,(R u91 Z958 91),Z1734,Z2760⟩,⟨⟨Z462,Z3945,Z462,Z462⟩,Z1126,(R u101 Z1939 101),Z2911⟩,⟨⟨(R Z651 u69 69),(R Z4016 u63 63),(R Z651 u69 69),(R Z651 u69 69)⟩,(R (R Z1313 u25 25) u58 58),(R u37 Z2291 37),Z3382⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3658,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z843 65),Z4124,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1536,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨(R u7 Z316 7),Z3874,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1002,Z1817,Z2783⟩,⟨⟨Z491,Z3962,Z491,Z491⟩,(R u71 Z1167 71),Z2031,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z701,Z4050,Z701,Z701⟩,Z1405,Z2345,Z3433⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3715,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z884,(R Z4143 u43 43),Z884,Z884⟩,(R (R Z1579 u27 27) u63 63),(R u60 Z2661 60)⟩,⟨⟨(R u71 Z362 71),Z3904,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1041,Z1869,Z2806⟩,⟨⟨Z557,Z3980,Z557,Z557⟩,Z1199,Z2135,Z3300⟩,⟨⟨(R u71 Z740 71),Z4067,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1431,Z2376,Z3481⟩⟩,⟨⟨⟨Z182,Z3780,Z182,Z182⟩,⟨Z907,(R Z4164 u63 63),Z907,Z907⟩,(R Z1653 u95 95),Z2692⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3926,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1098,(R u101 Z1901 101),Z2875⟩,⟨⟨Z598,(R Z3998 u63 63),Z598,Z598⟩,Z1223,Z2250,Z3325⟩,⟨⟨Z775,(R Z4087 u43 43),Z775,Z775⟩,(R (R Z1498 u89 89) u125 125),Z2432,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3568,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z780,Z4092,Z780,Z780⟩,Z1503,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z188,Z3801,Z188,Z188⟩,Z914,Z1659,(R u37 Z2716 37)⟩,⟨⟨Z447,Z3931,Z447,Z447⟩,Z1105,(R u37 Z1908 37),(R Z2884 u64 64)⟩,⟨⟨(R Z621 u5 5),Z4004,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1228,Z2258,Z3333⟩⟩,⟨⟨⟨Z35,Z3619,Z35,Z35⟩,⟨Z805,Z4112,Z805,Z805⟩,Z1520,Z2485⟩,⟨⟨Z292,Z3854,Z292,Z292⟩,Z982,Z1751,Z2767⟩,⟨⟨Z477,Z3950,Z477,Z477⟩,(R u7 Z1135 7),(R u37 (R u7 Z1962 7) 37),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z678,Z4022,Z678,Z678⟩,(R u122 Z1333 122),(R (R Z2325 u105 105) u125 125),Z3390⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3668,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z866,(R Z4131 u63 63),Z866,Z866⟩,Z1541,Z2630⟩,⟨⟨(R u71 Z330 71),Z3879,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1018,Z1841,Z2792⟩,⟨⟨(R u91 Z522 91),Z3968,(R u91 Z522 91),(R u91 Z522 91)⟩,Z1183,Z2050,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u7 Z707 7),Z4055,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u60 Z1410 60),Z2359,Z3443⟩⟩,⟨⟨⟨Z158,Z3750,Z158,Z158⟩,⟨Z892,Z4149,Z892,Z892⟩,Z1612,Z2666⟩,⟨⟨(R u71 Z368 71),Z3911,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1058,(R u37 Z1879 37),Z2834⟩,⟨⟨(R Z572 u44 44),Z3986,(R Z572 u44 44),(R Z572 u44 44)⟩,Z1206,(R (R Z2142 u41 41) u58 58),(R Z3311 u124 124)⟩,⟨⟨Z758,Z4072,Z758,Z758⟩,Z1447,Z2386,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3598,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z788,Z4096,Z788,Z788⟩,Z1507,Z2462⟩,⟨⟨Z261,Z3813,Z261,Z261⟩,(R (R Z942 u27 27) u51 51),(R u101 (R u65 Z1698 65) 101),(R u101 Z2742 101)⟩,⟨⟨Z453,(R Z3937 u63 63),Z453,Z453⟩,Z1109,(R u37 Z1913 37),Z2890⟩,⟨⟨Z631,Z4008,Z631,Z631⟩,Z1234,Z2267,Z3351⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3635,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z810,(R Z4116 u43 43),Z810,Z810⟩,Z1528,Z2553⟩,⟨⟨(R u7 Z304 7),Z3861,(R u7 Z304 7),(R u7 Z304 7)⟩,Z992,Z1757,Z2771⟩,⟨⟨Z481,Z3954,Z481,Z481⟩,(R u7 Z1145 7),(R u101 (R u71 Z1988 71) 101),(R (R u60 (R (R Z3078 u44 44) u58 58) 60) u64 64)⟩,⟨⟨Z685,(R Z4026 u43 43),Z685,Z685⟩,(R (R u91 (R Z1388 u89 89) 91) u95 95),Z2335,Z3417⟩⟩,⟨⟨⟨Z88,Z3691,Z88,Z88⟩,⟨Z875,(R Z4135 u51 51),Z875,Z875⟩,Z1545,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u7 Z339 7),Z3897,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1022,Z1845,Z2797⟩,⟨⟨(R u91 Z531 91),(R Z3972 u43 43),(R u91 Z531 91),(R u91 Z531 91)⟩,Z1189,Z2054,(R (R Z3262 u95 95) u123 123)⟩,⟨⟨(R u7 Z719 7),Z4059,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u60 Z1414 60),Z2368,Z3458⟩⟩,⟨⟨⟨Z162,Z3757,Z162,Z162⟩,⟨Z899,Z4154,Z899,Z899⟩,(R Z1629 u64 64),Z2676⟩,⟨⟨Z387,Z3916,Z387,Z387⟩,(R Z1072 u69 69),(R u101 Z1889 101),Z2841⟩,⟨⟨Z584,Z3990,Z584,Z584⟩,Z1213,Z2203,Z3317⟩,⟨⟨Z765,Z4077,Z765,Z765⟩,(R Z1471 u61 61),Z2414,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3609,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z796,(R Z4102 u63 63),Z796,Z796⟩,Z1511,Z2470⟩,⟨⟨Z284,Z3823,Z284,Z284⟩,(R u91 Z948 91),Z1728,Z2755⟩,⟨⟨Z459,Z3941,Z459,Z459⟩,Z1118,(R u101 Z1934 101),Z2908⟩,⟨⟨Z641,(R Z4012 u51 51),Z641,Z641⟩,(R (R Z1310 u25 25) u58 58),Z2276,Z3372⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3651,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u1 Z823 1),Z4121,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1533,(R (R Z2562 u49 49) u58 58)⟩,⟨⟨(R u7 Z312 7),Z3866,(R u7 Z312 7),(R u7 Z312 7)⟩,Z998,Z1799,Z2778⟩,⟨⟨Z485,(R Z3959 u63 63),Z485,Z485⟩,(R u71 Z1158 71),Z2011,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z694,Z4030,Z694,Z694⟩,(R (R (R u91 Z1392 91) u95 95) u123 123),Z2342,Z3427⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3710,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z879,(R Z4140 u43 43),Z879,Z879⟩,Z1555,(R u60 Z2658 60)⟩,⟨⟨(R u7 Z343 7),Z3901,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1032,Z1866,Z2801⟩,⟨⟨Z546,Z3976,Z546,Z546⟩,Z1195,Z2059,Z3294⟩,⟨⟨(R u7 Z725 7),(R Z4064 u63 63),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u91 Z1425 91),Z2373,Z3475⟩⟩,⟨⟨⟨Z179,Z3763,Z179,Z179⟩,⟨Z904,(R Z4160 u51 51),Z904,Z904⟩,Z1649,Z2683⟩,⟨⟨(R u65 Z415 65),(R Z3923 u43 43),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1083,(R u101 Z1895 101),Z2859⟩,⟨⟨Z595,(R Z3994 u51 51),Z595,Z595⟩,Z1220,(R (R Z2220 u105 105) u123 123),Z3322⟩,⟨⟨Z771,Z4083,Z771,Z771⟩,(R (R (R Z1495 u89 89) u95 95) u125 125),Z2424,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3613,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z800,Z4107,Z800,Z800⟩,Z1515,Z2477⟩,⟨⟨Z288,Z3828,Z288,Z288⟩,(R u91 Z961 91),Z1735,Z2762⟩,⟨⟨Z467,Z3946,Z467,Z467⟩,Z1127,(R u101 Z1940 101),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z652,Z4018,Z652,Z652⟩,(R Z1314 u58 58),(R (R Z2299 u41 41) u61 61),Z3384⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3661,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z849 65),Z4125,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1537,(R Z2567 u58 58)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3875,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1003,Z1818,Z2786⟩,⟨⟨Z493,Z3964,Z493,Z493⟩,(R u71 Z1171 71),Z2033,(R u122 Z3195 122)⟩,⟨⟨Z702,Z4051,Z702,Z702⟩,Z1406,Z2346,Z3434⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3735,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z885,(R Z4145 u43 43),Z885,Z885⟩,Z1606,(R u60 Z2662 60)⟩,⟨⟨(R u71 Z363 71),Z3907,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1046 u5 5),Z1870,Z2810⟩,⟨⟨Z567,Z3981,Z567,Z567⟩,Z1200,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3304⟩,⟨⟨(R u71 Z742 71),Z4068,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1432,Z2378,Z3483⟩⟩,⟨⟨⟨Z184,Z3782,Z184,Z184⟩,⟨Z908,(R Z4167 u63 63),Z908,Z908⟩,(R Z1654 u95 95),(R Z2699 u124 124)⟩,⟨⟨Z440,Z3927,Z440,Z440⟩,Z1100,(R u101 (R Z1904 u69 69) 101),Z2878⟩,⟨⟨Z599,Z3999,Z599,Z599⟩,Z1224,Z2251,Z3326⟩,⟨⟨Z776,(R Z4088 u43 43),Z776,Z776⟩,(R (R (R Z1499 u89 89) u95 95) u125 125),Z2435,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3569,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z782,(R Z4093 u51 51),Z782,Z782⟩,Z1504,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z189,Z3806,Z189,Z189⟩,Z916,(R u37 (R u1 Z1666 1) 37),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z450,Z3932,Z450,Z450⟩,Z1106,(R u37 Z1910 37),(R Z2885 u64 64)⟩,⟨⟨Z626,Z4005,Z626,Z626⟩,Z1229,Z2260,Z3335⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3620,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z806,(R Z4113 u63 63),Z806,Z806⟩,Z1525,Z2486⟩,⟨⟨Z293,Z3858,Z293,Z293⟩,Z983,Z1753,Z2768⟩,⟨⟨Z478,Z3951,Z478,Z478⟩,(R u7 Z1137 7),(R u37 (R u7 Z1971 7) 37),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z679,Z4023,Z679,Z679⟩,(R u122 Z1334 122),Z2329,Z3397⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3670,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z868,(R Z4132 u43 43),Z868,Z868⟩,Z1542,Z2639⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3881,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1019,(R Z1842 u44 44),Z2793⟩,⟨⟨Z523,Z3969,Z523,Z523⟩,Z1184,Z2051,(R (R (R Z3259 u95 95) u123 123) u125 125)⟩,⟨⟨(R u7 Z710 7),Z4056,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1411,Z2362,Z3446⟩⟩,⟨⟨⟨Z159,Z3752,Z159,Z159⟩,⟨Z894,Z4151,Z894,Z894⟩,Z1614,(R u60 Z2667 60)⟩,⟨⟨(R u71 Z369 71),Z3912,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1060,(R u37 Z1880 37),Z2836⟩,⟨⟨Z573,Z3987,Z573,Z573⟩,Z1209,(R (R Z2143 u44 44) u58 58),(R Z3312 u124 124)⟩,⟨⟨Z759,Z4073,Z759,Z759⟩,Z1449,(R (R Z2408 u43 43) u63 63),Z3501⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3599,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z790,Z4099,Z790,Z790⟩,Z1508,Z2463⟩,⟨⟨Z264,Z3816,Z264,Z264⟩,(R (R Z943 u27 27) u51 51),Z1712,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z454,(R Z3938 u63 63),Z454,Z454⟩,Z1112,(R u37 Z1915 37),Z2894⟩,⟨⟨Z632,(R Z4009 u43 43),Z632,Z632⟩,Z1288,(R Z2270 u124 124),Z3352⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3641,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z811,Z4118,Z811,Z811⟩,Z1529,Z2554⟩,⟨⟨(R u7 Z305 7),Z3862,(R u7 Z305 7),(R u7 Z305 7)⟩,Z994,Z1762,Z2773⟩,⟨⟨Z482,(R Z3955 u51 51),Z482,Z482⟩,(R u7 Z1146 7),(R u101 (R u71 Z1997 71) 101),Z3158⟩,⟨⟨Z687,Z4027,Z687,Z687⟩,(R (R (R u91 (R Z1389 u89 89) 91) u95 95) u123 123),Z2339,Z3422⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3694,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z876,Z4136,Z876,Z876⟩,Z1546,(R Z2645 u123 123)⟩,⟨⟨(R u7 Z340 7),Z3898,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1023,Z1848,Z2798⟩,⟨⟨(R u91 Z535 91),Z3973,(R u91 Z535 91),(R u91 Z535 91)⟩,Z1191,Z2055,(R (R (R Z3263 u95 95) u123 123) u125 125)⟩,⟨⟨(R u7 Z720 7),(R Z4060 u51 51),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u91 Z1421 91),Z2369,Z3469⟩⟩,⟨⟨⟨Z163,Z3759,Z163,Z163⟩,⟨Z901,Z4156,Z901,Z901⟩,(R Z1631 u64 64),Z2677⟩,⟨⟨(R u1 Z392 1),Z3919,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1075 u69 69),(R u101 Z1890 101),Z2843⟩,⟨⟨Z588,(R Z3991 u43 43),Z588,Z588⟩,Z1215,Z2214,Z3318⟩,⟨⟨Z768,(R Z4078 u63 63),Z768,Z768⟩,(R (R Z1472 u25 25) u61 61),Z2415,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3610,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z797,Z4103,Z797,Z797⟩,Z1512,Z2471⟩,⟨⟨Z285,Z3824,Z285,Z285⟩,(R u91 Z952 91),Z1729,Z2757⟩,⟨⟨Z460,Z3942,Z460,Z460⟩,Z1123,(R u101 Z1936 101),Z2909⟩,⟨⟨Z644,Z4013,Z644,Z644⟩,(R (R Z1311 u25 25) u58 58),(R u37 Z2278 37),Z3373⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3653,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z833 u25 25) u49 49),(R Z4122 u51 51),(R (R Z833 u25 25) u49 49),(R (R Z833 u25 25) u49 49)⟩,Z1534,(R (R Z2563 u49 49) u58 58)⟩,⟨⟨(R u7 Z314 7),Z3868,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1000,Z1813,Z2780⟩,⟨⟨Z488,Z3960,Z488,Z488⟩,(R u71 Z1161 71),Z2025,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z697,Z4032,Z697,Z697⟩,(R (R (R u91 (R Z1393 u89 89) 91) u95 95) u123 123),Z2343,Z3428⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3712,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z880,(R Z4141 u43 43),Z880,Z880⟩,Z1556,Z2659⟩,⟨⟨(R u7 Z344 7),Z3902,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1034,Z1867,Z2803⟩,⟨⟨Z547,Z3978,Z547,Z547⟩,Z1196,Z2060,Z3298⟩,⟨⟨(R u71 Z733 71),Z4065,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u91 Z1426 91),Z2374,Z3477⟩⟩,⟨⟨⟨Z180,Z3776,Z180,Z180⟩,⟨Z905,(R (R Z4161 u51 51) u63 63),Z905,Z905⟩,Z1650,Z2685⟩,⟨⟨(R u65 Z418 65),(R Z3924 u43 43),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1089,(R u101 Z1898 101),Z2869⟩,⟨⟨Z596,Z3995,Z596,Z596⟩,Z1221,(R Z2221 u123 123),Z3323⟩,⟨⟨Z772,Z4085,Z772,Z772⟩,(R (R (R Z1496 u89 89) u95 95) u125 125),Z2427,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3615,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z801,Z4108,Z801,Z801⟩,Z1516,Z2482⟩,⟨⟨Z289,Z3829,Z289,Z289⟩,Z966,Z1737,Z2764⟩,⟨⟨Z469,Z3947,Z469,Z469⟩,Z1128,(R u101 Z1941 101),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z674,Z4019,Z674,Z674⟩,(R u122 Z1329 122),(R u101 Z2304 101),Z3385⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3663,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z859 u89 89) u113 113),Z4128,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,Z1538,(R Z2590 u113 113)⟩,⟨⟨(R u71 Z320 71),Z3876,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1005,Z1830,Z2788⟩,⟨⟨Z494,Z3965,Z494,Z494⟩,(R u71 Z1174 71),Z2034,(R u122 Z3196 122)⟩,⟨⟨Z703,Z4052,Z703,Z703⟩,(R u60 Z1407 60),Z2348,Z3436⟩⟩,⟨⟨⟨Z141,Z3737,Z141,Z141⟩,⟨Z887,(R (R Z4146 u43 43) u63 63),Z887,Z887⟩,Z1607,Z2663⟩,⟨⟨(R u71 Z365 71),Z3908,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1051,(R u37 Z1873 37),(R (R Z2831 u51 51) u63 63)⟩,⟨⟨(R Z569 u44 44),Z3983,(R Z569 u44 44),(R Z569 u44 44)⟩,Z1201,(R (R Z2139 u41 41) u44 44),Z3305⟩,⟨⟨(R u71 Z746 71),Z4069,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1434,Z2380,Z3488⟩⟩,⟨⟨⟨Z185,Z3783,Z185,Z185⟩,Z909,(R Z1655 u95 95),Z2700⟩,⟨⟨Z441,Z3928,Z441,Z441⟩,Z1101,Z1905,(R Z2880 u64 64)⟩,⟨⟨Z602,Z4001,Z602,Z602⟩,Z1225,Z2253,Z3327⟩,⟨⟨Z777,Z4089,Z777,Z777⟩,Z1500,Z2437,Z3563⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
